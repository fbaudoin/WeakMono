import WeakMono.GasketCutoff
import WeakMono.KernelChaining
import WeakMono.ReversibleMoment

/-! The heat kernel and critical exponents on the concrete Sierpiński gasket. -/

open scoped Classical BigOperators NNReal ENNReal

noncomputable section

namespace WeakMono.Gasket

theorem graph_subGaussian : graph.SubGaussian volumeDimension walkDimension :=
  graph.subGaussian_of_resistance graph_connected graph_diagLB graph_edgeLB volumeDimension_pos
    resistanceExponent_pos graph_volGrowth ⟨2,by norm_num,unitLazy.mass_lower⟩
    graph_point_voltage_bound graph_ball_cutoff two_le_walkDimension

theorem volume_lt_walk : volumeDimension < walkDimension :=
  lt_add_of_pos_right _ resistanceExponent_pos

theorem walkDimension_sub_volume : walkDimension-volumeDimension=resistanceExponent := by
  unfold walkDimension
  ring

theorem graph_weakBE : graph.WeakBE walkDimension resistanceExponent := by
  have h := graph.wBE_strong_recurrence graph_connected graph_diagLB graph_subGaussian volume_lt_walk
  rwa [walkDimension_sub_volume] at h

private theorem outer_of_edge {m : ℕ} {x y : Vertex} (h : infiniteGraph.Adj x y)
    (hx : InCell m x) (hy : ¬ InCell m y) : (x : Cell)∈cornerSet (0,0) (2^m) := by
  obtain ⟨b,u,v,_,hu,hv,he,he'⟩ := edge_in_macro m h
  have H (z : Cell) : join m (0,0) z=z := by simp [DigitCells.join]
  have hb : (0,0)≠b := by
    intro hb
    subst b
    rw [H] at he'
    exact hy (he' ▸ hv)
  exact (overlap_corners hb hx hu ((H x).trans he.symm)).1

private def boundaryEmbed (m : ℕ) : ↥(cornerSet (0,0) (2^m)) ↪ Vertex :=
  ⟨fun x => ⟨x,⟨m,corner_mem_cell x.property⟩⟩,
    fun _ _ h => Subtype.ext (congrArg (fun x : Vertex => x.val) h)⟩

private def outerVertices (m : ℕ) := (cornerSet (0,0) (2^m)).attach.map (boundaryEmbed m)

private theorem mem_outerVertices (m : ℕ) (x : Vertex) :
    x∈outerVertices m ↔ (x : Cell)∈cornerSet (0,0) (2^m) := by
  rw [outerVertices,Finset.mem_map]
  constructor
  · rintro ⟨a,_,h⟩
    have he : (a : Cell)=(x : Cell) := congrArg (fun y : Vertex => y.val) h
    exact he ▸ a.property
  · intro hx
    let a : ↥(cornerSet (0,0) (2^m)) := ⟨x,hx⟩
    exact ⟨a,Finset.mem_attach _ _,Subtype.ext rfl⟩

theorem cell_perimeter_le (m : ℕ) : graph.Per (points m : Set Vertex)≤54 := by
  rw [graph.Per_eq_tsum]
  let F (x : Vertex) : ℝ≥0∞ :=
    ∑' y, if x∈points m ∧ y∉points m then (graph.c x y : ℝ≥0∞) else 0
  change (∑' x,F x)≤54
  have hzero (x : Vertex) (hx : x∉outerVertices m) : F x=0 := by
    apply tsum_eq_zero_iff.mpr
    intro y
    by_cases h : x∈points m ∧ y∉points m
    · rw [ite_eq_left h]
      have hxy : x≠y := fun e => h.2 (e ▸ h.1)
      have hn : ¬ infiniteGraph.Adj x y := fun he => hx ((mem_outerVertices m x).mpr
        (outer_of_edge he ((mem_points m x).mp h.1) (fun h' => h.2 ((mem_points m y).mpr h'))))
      rw [show graph.c x y=0 from unitLazy.c_of_not_adj hn hxy,ENNReal.coe_zero]
    · rw [ite_eq_right h]
  rw [tsum_eq_sum (s := outerVertices m) hzero]
  have hF (x : Vertex) : F x≤18 := by
    have h : F x≤graph.m x := by
      rw [graph.m_eq_tsum]
      exact tsum_le_tsum fun y => by dsimp only [F]; split_ifs <;> simp
    have hm := unitLazy.mass_upper degree_le_nine x
    have hm' : (graph.m x : ℝ) ≤ 18 := by norm_num at hm; exact hm
    exact h.trans (by exact_mod_cast hm')
  calc
    _ ≤ ∑ _x ∈ outerVertices m,(18 : ℝ≥0∞) := Finset.sum_le_sum fun x _ => hF x
    _ = ((outerVertices m).card : ℝ≥0∞)*18 := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ 54 := by
      have hcard : (outerVertices m).card≤3 := by
        rw [outerVertices,Finset.card_map,Finset.card_attach]
        exact cornerSet_card_le _ _
      exact (mul_le_mul_left (show ((outerVertices m).card : ℝ≥0∞)≤3 by exact_mod_cast hcard) 18).trans_eq (by norm_num)

theorem cell_mass_lower (m : ℕ) : 2*(3:ℝ)^m≤∑ x ∈ points m,(graph.m x : ℝ) := by
  have hsub : anchors m⊆rawPoints m := fun a ha =>
    (mem_rawPoints m a).mpr (inCell_anchor (DigitCells.mem_cells.mp ha))
  have hcard : 3^m≤(points m).card := by
    rw [points,Finset.card_map,Finset.card_attach,← anchors_card]
    exact Finset.card_le_card hsub
  calc
    _ ≤ 2*((points m).card : ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) (by norm_num)
    _ = ∑ _x ∈ points m,(2 : ℝ) := by simp [mul_comm]
    _ ≤ _ := Finset.sum_le_sum fun x _ => unitLazy.mass_lower x

/-- The matching upper bound on the mass of each expanding gasket cell. -/
theorem cell_mass_upper (m : ℕ) : ∑ x ∈ points m,(graph.m x:ℝ)≤54*(3:ℝ)^m := by
  have hc : ((points m).card:ℝ)≤3*(3:ℝ)^m := by
    exact_mod_cast (show (points m).card≤3*3^m by
      rw [points,Finset.card_map,Finset.card_attach]
      exact rawPoints_card_le m)
  calc
    _ ≤ ∑ _x ∈ points m,(18:ℝ) := Finset.sum_le_sum fun x _ => by
      have h := unitLazy.mass_upper degree_le_nine x
      norm_num at h
      exact h
    _ = ((points m).card:ℝ)*18 := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ (3*(3:ℝ)^m)*18 := mul_le_mul_of_nonneg_right hc (by norm_num)
    _ = _ := by ring

/-- Attainment of both critical exponents at p=1 on the gasket. -/
theorem graph_critical_one :
    PropP graph.m graph.heatK 1 (volumeDimension/walkDimension) ∧
      graph.critH 1=volumeDimension/walkDimension ∧ graph.BallAdmissible 1 volumeDimension ∧
      graph.critB 1=volumeDimension := by
  apply graph.critical_gasket_type_one graph_connected graph_diagLB graph_subGaussian points
  · intro K
    obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt K (by norm_num : (1:ℝ)<3)
    exact ⟨m,hm.le.trans ((by linarith [pow_nonneg (by norm_num : (0:ℝ)≤3) m] :
      (3:ℝ)^m≤2*3^m).trans (cell_mass_lower m))⟩
  · refine ⟨108,fun m => ?_⟩
    rw [graph.gradNorm_one_indicator]
    exact (mul_le_mul_right (cell_perimeter_le m) 2).trans_eq (by norm_num)

theorem graph_critical_two_and_limit :
    (WeakMonotone graph.m graph.heatK 2 (1/2) ∧ graph.critH 2 = 1/2) ∧
    (graph.BallAdmissible 2 (walkDimension/2) ∧ graph.critB 2 = ((walkDimension/2 : ℝ) : EReal)) ∧
    Filter.Tendsto graph.critH Filter.atTop (nhds (1/walkDimension)) ∧
    Filter.Tendsto graph.critB Filter.atTop (nhds 1) :=
  graph.critical_two_and_limit graph_connected graph_diagLB graph_subGaussian

theorem graph_critical_le_two {p : ℝ} (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) :
    PropP graph.m graph.heatK p (beta p resistanceExponent walkDimension) ∧ 1/2 ≤ graph.critH p ∧
      graph.critH p ≤ beta p resistanceExponent walkDimension ∧
      graph.critB p = ((walkDimension*graph.critH p : ℝ) : EReal) := by
  have hw : graph.WeakBE walkDimension (walkDimension-volumeDimension) := by
    rw [walkDimension_sub_volume]
    exact graph_weakBE
  have h := graph.critical_strongly_recurrent_le_two graph_connected graph_diagLB graph_subGaussian
    volume_lt_walk hw hp₁ hp₂ (fun _ => WeightedGraph.rieszThorin_finite)
  rwa [walkDimension_sub_volume] at h

theorem graph_critical_ge_two {p : ℝ} (hp : 2 ≤ p) :
    max (1/walkDimension) (beta p resistanceExponent walkDimension) ≤ graph.critH p ∧
      graph.critH p ≤ min (1/2) (sigma p volumeDimension/walkDimension) ∧
      graph.critB p = ((walkDimension*graph.critH p : ℝ) : EReal) := by
  have hw : graph.WeakBE walkDimension (walkDimension-volumeDimension) := by
    rw [walkDimension_sub_volume]
    exact graph_weakBE
  obtain ⟨hl,hu⟩ := graph.critical_strongly_recurrent_ge_two graph_connected graph_diagLB
    graph_subGaussian volume_lt_walk.le hw hp (fun h => WeightedGraph.npssBound_real h)
  rw [walkDimension_sub_volume] at hl
  exact ⟨hl,hu,graph.critB_eq_dw_mul_critH graph_connected graph_diagLB graph_subGaussian (by linarith)⟩

end WeakMono.Gasket
