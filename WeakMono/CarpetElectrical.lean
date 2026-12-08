import WeakMono.CarpetGraph
import WeakMono.Dirichlet

/-!
# Carpet energy on the weighted graph

The directed energy for the lazy random walk is twice the exhaustion energy
of the finite carpet networks. This transfers the resistance and cutoff
estimates to the operator used by the heat semigroup.
-/

open scoped BigOperators NNReal ENNReal Classical

noncomputable section

namespace WeakMono.Carpet

private abbrev Cell := ℕ × ℕ

private def extendCell (f : Vertex → ℝ) (x : Cell) : ℝ :=
  if h : ∃ n, Occupied n x then f ⟨x,h⟩ else 0

private theorem extendCell_val (f : Vertex → ℝ) (x : Vertex) : extendCell f x = f x := by
  simp [extendCell,x.property]

private theorem occupied_of_edge {n : ℕ} {e : Cell × Cell} (he : e ∈ edges n) :
    Occupied n e.1 ∧ Occupied n e.2 := ⟨(mem_edges.mp he).1,(mem_edges.mp he).2.1⟩

private def edgeEmb (n : ℕ) : ↥(edges n) ↪ Vertex × Vertex where
  toFun e := (⟨e.val.1,⟨n,(occupied_of_edge e.property).1⟩⟩,
    ⟨e.val.2,⟨n,(occupied_of_edge e.property).2⟩⟩)
  inj' := by
    intro a b h
    apply Subtype.ext
    exact congrArg (fun e : Vertex × Vertex => ((e.1 : Cell),(e.2 : Cell))) h

private def stageEdges (n : ℕ) : Finset (Vertex × Vertex) := (edges n).attach.map (edgeEmb n)

private theorem mem_stageEdges (n : ℕ) (e : Vertex × Vertex) :
    e ∈ stageEdges n ↔ ((e.1 : Cell),(e.2 : Cell)) ∈ edges n := by
  change e ∈ (edges n).attach.map (edgeEmb n) ↔ _
  rw [Finset.mem_map]
  constructor
  · rintro ⟨a,_,he⟩
    have he' : a.val = ((e.1 : Cell),(e.2 : Cell)) :=
      congrArg (fun z : Vertex × Vertex => ((z.1 : Cell),(z.2 : Cell))) he
    exact he' ▸ a.property
  · intro he
    let a : ↥(edges n) := ⟨_,he⟩
    exact ⟨a,Finset.mem_attach _ _,Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)⟩

private def isOriented (x y : Vertex) : Prop := ∃ n, ((x : Cell),(y : Cell)) ∈ edges n

private theorem isOriented_not_swap {x y : Vertex} (h : isOriented x y) : ¬ isOriented y x := by
  have hsum {a b : Vertex} (hab : isOriented a b) :
      (a : Cell).1+(a : Cell).2+1 = (b : Cell).1+(b : Cell).2 := by
    obtain ⟨n,hn⟩ := hab
    rcases (mem_edges.mp hn).2.2 with he | he <;> simp [he,east,north] <;> omega
  intro h'
  have he := hsum h
  have he' := hsum h'
  omega

private theorem isOriented_or_swap (x y : Vertex) :
    infiniteGraph.Adj x y ↔ isOriented x y ∨ isOriented y x := by
  constructor
  · rintro ⟨n,hn | hn⟩
    · exact Or.inl ⟨n,hn⟩
    · exact Or.inr ⟨n,hn⟩
  · rintro (⟨n,hn⟩ | ⟨n,hn⟩)
    · exact ⟨n,Or.inl hn⟩
    · exact ⟨n,Or.inr hn⟩

private def edgeTerm (f : Vertex → ℝ) (e : Vertex × Vertex) : ℝ≥0∞ :=
  if isOriented e.1 e.2 then ENNReal.ofReal ((f e.1-f e.2)^2) else 0

private theorem NH_eq_edgeTerm (f : Vertex → ℝ) :
    graph.NH 2 1 f ^ (2 : ℝ) = 2 * ∑' e : Vertex × Vertex, edgeTerm f e := by
  rw [graph.NH_one (by norm_num), WeightedGraph.gradNorm, ← ENNReal.rpow_mul]
  norm_num only [one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one]
  have he (x y : Vertex) :
      (graph.c x y : ℝ≥0∞) * ENNReal.ofReal |f x-f y|^(2 : ℝ) =
        edgeTerm f (x,y) + edgeTerm f (y,x) := by
    rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    by_cases hxy : x = y
    · subst y
      simp [edgeTerm]
    · rw [graph_c_of_ne x y hxy, isOriented_or_swap]
      by_cases h : isOriented x y
      · simp [edgeTerm,h,isOriented_not_swap h]
      · by_cases h' : isOriented y x
        · have hs : (f x-f y)^2 = (f y-f x)^2 := by ring
          simp [edgeTerm,h,h',hs]
        · simp [edgeTerm,h,h']
  simp_rw [he]
  rw [← tsum_prod' (f := fun e : Vertex × Vertex => edgeTerm f e + edgeTerm f (e.2,e.1)),
    tsum_add]
  have hswap : (∑' e : Vertex × Vertex, edgeTerm f (e.2,e.1)) = ∑' e, edgeTerm f e :=
    (Equiv.prodComm Vertex Vertex).tsum_eq (edgeTerm f)
  rw [hswap,two_mul]

private theorem sum_stage_edgeTerm (f : Vertex → ℝ) (n : ℕ) :
    ∑ e ∈ stageEdges n, edgeTerm f e = ENNReal.ofReal (energy (edges n) (extendCell f)) := by
  rw [stageEdges,Finset.sum_map,energy, ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  rw [← Finset.sum_attach (s := edges n)]
  apply Finset.sum_congr rfl
  intro e _
  have he : isOriented (edgeEmb n e).1 (edgeEmb n e).2 := ⟨n,e.property⟩
  rw [edgeTerm,ite_eq_left he]
  change ENNReal.ofReal ((f (edgeEmb n e).1-f (edgeEmb n e).2)^2) =
    ENNReal.ofReal ((extendCell f ((edgeEmb n e).1 : Cell)-extendCell f ((edgeEmb n e).2 : Cell))^2)
  rw [extendCell_val,extendCell_val]

/-- The directed energy on the weighted carpet counts each unoriented edge
once in each direction. -/
theorem graph_NH_energy (f : Vertex → ℝ) : graph.NH 2 1 f ^ (2 : ℝ) =
    2 * ⨆ n, ENNReal.ofReal (energy (edges n) (extendCell f)) := by
  rw [NH_eq_edgeTerm]
  congr 1
  refine le_antisymm ?_ (iSup_le fun n => (sum_stage_edgeTerm f n).symm.le.trans (sum_le_tsum _))
  rw [tsum_eq_iSup_sum]
  apply iSup_le
  intro S
  let T := S.filter (fun e : Vertex × Vertex => isOriented e.1 e.2)
  let lev (e : Vertex × Vertex) : ℕ := if he : isOriented e.1 e.2 then Nat.find he else 0
  let N := T.sup lev
  have hsub : T ⊆ stageEdges N := by
    intro e he
    obtain ⟨_,he'⟩ := Finset.mem_filter.mp he
    apply (mem_stageEdges N e).mpr
    have hl := Finset.le_sup (f := lev) he
    have hlev : lev e = Nat.find he' := dite_eq_left he'
    exact edges_monotone (hlev ▸ hl) (Nat.find_spec he')
  have hS : ∑ e ∈ S, edgeTerm f e = ∑ e ∈ T, edgeTerm f e := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro e he heT
    exact ite_eq_right (fun h => heT (Finset.mem_filter.mpr ⟨he,h⟩))
  rw [hS]
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)).trans ?_
  rw [sum_stage_edgeTerm]
  exact le_iSup (fun n => ENNReal.ofReal (energy (edges n) (extendCell f))) N

/-- The upper point-resistance estimate in terms of directed energy on the
same weighted graph as the heat kernel. -/
theorem graph_point_voltage_bound : ∃ C : ℝ, 0 < C ∧ ∀ (f : Vertex → ℝ) (x y : Vertex),
    ENNReal.ofReal ((f x-f y)^2) ≤
      ENNReal.ofReal (C * (graph.dist x y : ℝ)^crossingExponent) * (graph.NH 2 1 f ^ (2 : ℝ)) := by
  obtain ⟨C,hC,hpoint⟩ := exists_point_difference_sq_le_dist
  refine ⟨C,hC,fun f x y => ?_⟩
  by_cases hxy : x = y
  · subst y
    simp
  obtain ⟨n,hx⟩ := x.property
  obtain ⟨m,hy⟩ := y.property
  have hne : (x : Cell) ≠ y := fun h => hxy (Subtype.ext h)
  obtain ⟨N,_,hN⟩ := hpoint (occupied_mono (le_max_left n m) hx) (occupied_mono (le_max_right n m) hy) hne
  have h := hN (K := N) le_rfl (extendCell f)
  rw [extendCell_val,extendCell_val, ← graph_dist] at h
  have hr : 0 ≤ C*(graph.dist x y : ℝ)^crossingExponent := by positivity
  calc
    _ ≤ ENNReal.ofReal (C*(graph.dist x y : ℝ)^crossingExponent*energy (edges N) (extendCell f)) :=
      ENNReal.ofReal_le_ofReal h
    _ ≤ _ := by
      rw [ENNReal.ofReal_mul hr,graph_NH_energy]
      apply mul_le_mul_right
      have h₂ : (1 : ℝ≥0∞) ≤ 2 := by norm_num
      have hmul := mul_le_mul_left h₂ (⨆ k, ENNReal.ofReal (energy (edges k) (extendCell f)))
      rw [one_mul] at hmul
      exact (le_iSup (fun k => ENNReal.ofReal (energy (edges k) (extendCell f))) N).trans hmul

/-- A capacitor with value one at `y`, supported in the weighted triadic ball. -/
theorem graph_triadic_cutoff (y : Vertex) (k : ℕ) : ∃ f : Vertex → ℝ,
    f y = 1 ∧ (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧
    (∀ x, f x ≠ 0 → x ∈ graph.ballF (4*3^k) y) ∧
    graph.NH 2 1 f ^ (2 : ℝ) ≤ ENNReal.ofReal (40000 / crossingScale^k) := by
  obtain ⟨n,hy⟩ := y.property
  obtain ⟨F,hF,h01,hs,hE⟩ := exists_triadic_ball_cutoff hy k
  let f : Vertex → ℝ := fun x => F x
  refine ⟨f,hF,fun x => h01 x,?_,?_⟩
  · intro x hx
    apply (graph.mem_ballF graph_connected).mpr
    rw [graph_dist]
    exact le_of_not_gt fun hd => hx (hs x.property.choose_spec hd)
  · rw [graph_NH_energy]
    have he (j : ℕ) : energy (edges j) (extendCell f) = energy (edges j) F := by
      unfold energy
      apply Finset.sum_congr rfl
      intro e he
      have hp := occupied_of_edge he
      have h₁ : ∃ k, Occupied k e.1 := ⟨j,hp.1⟩
      have h₂ : ∃ k, Occupied k e.2 := ⟨j,hp.2⟩
      simp [drop,extendCell,h₁,h₂,f]
    simp_rw [he]
    have h : (⨆ j, ENNReal.ofReal (energy (edges j) F)) ≤ ENNReal.ofReal (20000/crossingScale^k) :=
      iSup_le fun j => ENNReal.ofReal_le_ofReal (hE j)
    calc
      _ ≤ 2 * ENNReal.ofReal (20000/crossingScale^k) := mul_le_mul_right h _
      _ = _ := by rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring

end WeakMono.Carpet

namespace WeakMono.Carpet

/-- The spatial regularity exponent of the carpet is strictly between zero
and one, and its dimension is the sum of the volume and resistance exponents. -/
noncomputable def walkDimension : ℝ := volumeDimension + crossingExponent

theorem walkDimension_sub_volume : walkDimension - volumeDimension = crossingExponent := by
  unfold walkDimension
  ring

theorem three_pow_walkDimension : (3 : ℝ)^walkDimension = 8*crossingScale := by
  have hd : (3 : ℝ)^volumeDimension = 8 := by
    unfold volumeDimension
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3),mul_comm,
      div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 3)).ne',Real.exp_log (by norm_num)]
  have hk : (3 : ℝ)^crossingExponent = crossingScale :=
    Real.rpow_logb (by norm_num) (by norm_num) crossingScale_pos
  rw [walkDimension,Real.rpow_add (by norm_num),hd,hk]

theorem two_le_walkDimension : 2 ≤ walkDimension := by
  apply (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 3)).mp
  rw [Real.rpow_two,three_pow_walkDimension]
  linarith [nine_eighths_le_crossingScale]

private theorem graph_singleton_cutoff (y : Vertex) (r : ℝ) (_hr : 0 ≤ r) :
    ∃ f : Vertex → ℝ, f y = 1 ∧ (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧
      (∀ x, f x ≠ 0 → x ∈ graph.ballF ⌊r⌋₊ y) ∧ graph.NH 2 1 f ^ (2 : ℝ) ≤ ENNReal.ofReal 8 := by
  let f : Vertex → ℝ := fun x => pointVoltage y x
  refine ⟨f,by simp [f,pointVoltage],?_,?_,?_⟩
  · intro x
    by_cases h : (x : Cell) = y <;> simp [f,pointVoltage,h]
  · intro x hx
    have he : (x : Cell) = y := by simpa [f,pointVoltage] using hx
    have hxy : x = y := Subtype.ext he
    subst x
    exact (graph.mem_ballF graph_connected).mpr (by simp [graph.dist_self'])
  · rw [graph_NH_energy]
    have he (n : ℕ) : energy (edges n) (extendCell f) = energy (edges n) (pointVoltage y) := by
      unfold energy
      apply Finset.sum_congr rfl
      intro e he
      have hp := occupied_of_edge he
      have h₁ : ∃ k, Occupied k e.1 := ⟨n,hp.1⟩
      have h₂ : ∃ k, Occupied k e.2 := ⟨n,hp.2⟩
      simp [drop,extendCell,h₁,h₂,f]
    simp_rw [he]
    have h : (⨆ n, ENNReal.ofReal (energy (edges n) (pointVoltage y))) ≤ ENNReal.ofReal 4 :=
      iSup_le fun n => ENNReal.ofReal_le_ofReal (energy_pointVoltage_le n y)
    exact (mul_le_mul_right h 2).trans_eq (by norm_num)

/-- At every radius at least one, there is a unit cutoff with energy of
order `r⁻ᵏ`. -/
theorem graph_ball_cutoff : ∃ C : ℝ, 0 < C ∧ ∀ (y : Vertex) (r : ℝ), 1 ≤ r →
    ∃ f : Vertex → ℝ, f y = 1 ∧ (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧
      (∀ x, f x ≠ 0 → x ∈ graph.ballF ⌊r⌋₊ y) ∧
      graph.NH 2 1 f ^ (2 : ℝ) ≤ ENNReal.ofReal (C * r^(-crossingExponent)) := by
  refine ⟨40000*(12 : ℝ)^crossingExponent,by positivity,?_⟩
  intro y r hr
  have hr' : 0 < r := by linarith
  have hκ := crossingExponent_pos_lt_one.1
  by_cases hsmall : r < 4
  · obtain ⟨f,hf,h01,hs,hE⟩ := graph_singleton_cutoff y r hr'.le
    refine ⟨f,hf,h01,hs,hE.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    have hpow : r^crossingExponent ≤ (12 : ℝ)^crossingExponent :=
      Real.rpow_le_rpow hr'.le (by linarith) hκ.le
    rw [Real.rpow_neg hr'.le, ← div_eq_mul_inv]
    exact (le_div_iff₀ (by positivity)).2 (by linarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 12) crossingExponent])
  · have hpow (k : ℕ) : (k : ℝ) ≤ (3 : ℝ)^k := by
      induction k with
      | zero => norm_num
      | succ k ih =>
        rw [pow_succ]
        push_cast
        linarith [one_le_pow₀ (n := k) (by norm_num : (1 : ℝ) ≤ 3)]
    have hex : ∃ k : ℕ, r < 12*(3 : ℝ)^k := by
      obtain ⟨k,hk⟩ := exists_nat_gt (r/12)
      exact ⟨k,by linarith [hpow k]⟩
    let k := Nat.find hex
    have hk : r < 12*(3 : ℝ)^k := Nat.find_spec hex
    have hkr : 4*(3 : ℝ)^k ≤ r := by
      rcases Nat.eq_zero_or_pos k with hz | hp
      · rw [hz,pow_zero]
        linarith
      · have hn := Nat.find_min hex (show k-1 < k by omega)
        have he : (3 : ℝ)^k = (3 : ℝ)^(k-1)*3 := by
          conv_lhs => rw [show k=k-1+1 by omega,pow_succ]
        rw [he]
        linarith [le_of_not_gt hn]
    have hs : 4*3^k ≤ ⌊r⌋₊ := Nat.le_floor (by exact_mod_cast hkr)
    obtain ⟨f,hf,h01,hB,hE⟩ := graph_triadic_cutoff y k
    refine ⟨f,hf,h01,fun x hx => (graph.mem_ballF graph_connected).mpr
      (((graph.mem_ballF graph_connected).mp (hB x hx)).trans hs),hE.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    have he : r^crossingExponent ≤ (12 : ℝ)^crossingExponent*crossingScale^k := by
      have h := Real.rpow_le_rpow hr'.le hk.le hκ.le
      rwa [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 12) (by positivity),
        ← crossingScale_pow_eq_sideLength_rpow] at h
    rw [Real.rpow_neg hr'.le, ← div_eq_mul_inv]
    refine (div_le_div_iff₀ (pow_pos crossingScale_pos _) (by positivity)).2 ?_
    linarith

end WeakMono.Carpet
