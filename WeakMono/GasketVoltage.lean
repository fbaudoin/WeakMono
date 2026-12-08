import WeakMono.GasketNetwork

/-! The point voltage bound on the infinite Sierpiński gasket. -/

open scoped Classical BigOperators NNReal ENNReal

noncomputable section

namespace WeakMono.Gasket

def Contains (m : ℕ) (b x : Cell) : Prop := ∃ u, InCell m u ∧ join m b u=x

private abbrev Nearby (m : ℕ) (x : Vertex) :=
  {b : Cell // b ∈ window (DigitCells.block 2 m x) ∧ ∃ n, Anchored n b}

private instance (m : ℕ) (x : Vertex) : Fintype (Nearby m x) := by
  let F (b : Nearby m x) : ↥(window (DigitCells.block 2 m x)) := ⟨b,b.property.1⟩
  exact Fintype.ofInjective F (fun a b h => Subtype.ext (congrArg (fun c => c.val) h))

private theorem nearby_card (m : ℕ) (x : Vertex) : Fintype.card (Nearby m x) ≤ 25 := by
  let F (b : Nearby m x) : ↥(window (DigitCells.block 2 m x)) := ⟨b,b.property.1⟩
  have h := Fintype.card_le_of_injective F (fun a b h => Subtype.ext (congrArg (fun c => c.val) h))
  exact h.trans (by simpa using window_card (DigitCells.block 2 m x))

private abbrev neighboring (m : ℕ) (x : Vertex) : SimpleGraph (Nearby m x) where
  Adj a b := a≠b ∧ ∃ z, Contains m a z ∧ Contains m b z
  symm := ⟨fun _ _ ⟨hne,z,ha,hb⟩ => ⟨hne.symm,z,hb,ha⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem cells_reachable_of_common {m : ℕ} {x : Vertex} {a b : Nearby m x} {z : Cell}
    (ha : Contains m a z) (hb : Contains m b z) : (neighboring m x).Reachable a b := by
  rcases eq_or_ne a b with rfl | h
  · exact SimpleGraph.Reachable.rfl
  · exact (show (neighboring m x).Adj a b from ⟨h,z,ha,hb⟩).reachable

private theorem cells_reachable_of_walk (m : ℕ) (x : Vertex) {u v : Vertex} (w : infiniteGraph.Walk u v)
    (hnear : ∀ z ∈ w.support, graph.dist x z≤2^m) {a b : Nearby m x}
    (ha : Contains m a u) (hb : Contains m b v) : (neighboring m x).Reachable a b := by
  induction w generalizing a with
  | nil => exact cells_reachable_of_common ha hb
  | @cons u z v h w ih =>
    obtain ⟨c,s,t,hc,hs,ht,he,he'⟩ := edge_in_macro m h
    let C : Nearby m x := ⟨c,coarse_mem_window (hnear u (SimpleGraph.Walk.start_mem_support _)) hs he,hc⟩
    have hu : Contains m C u := ⟨s,hs,he⟩
    have hz : Contains m C z := ⟨t,ht,he'⟩
    have hnear' : ∀ y ∈ w.support, graph.dist x y≤2^m := fun y hy =>
      hnear y (by simpa only [SimpleGraph.Walk.support_cons] using List.mem_cons_of_mem u hy)
    exact (cells_reachable_of_common ha hu).trans (ih hnear' hz hb)

private theorem osc_coarse (m : ℕ) (x : Vertex) (f : Cell → ℝ) (A : ℝ)
    (hA : ∀ a : Nearby m x, ∀ u v, Contains m a u → Contains m a v → |f u-f v| ≤ A)
    {a b : Nearby m x} (w : (neighboring m x).Walk a b) {u v : Cell}
    (hu : Contains m a u) (hv : Contains m b v) : |f u-f v| ≤ ((w.length : ℝ)+1)*A := by
  induction w generalizing u with
  | nil => simpa using hA _ u v hu hv
  | @cons a c b h w ih =>
    obtain ⟨_,z,haz,hcz⟩ := h
    have h₁ := hA _ _ _ hu haz
    have h₂ := ih hcz hv
    have ht := abs_add_le (f u-f z) (f z-f v)
    rw [sub_add_sub_cancel] at ht
    refine (ht.trans (add_le_add h₁ h₂)).trans_eq ?_
    simp only [SimpleGraph.Walk.length_cons,Nat.cast_succ]
    ring

private def extend (f : Vertex → ℝ) (x : Cell) : ℝ :=
  if h : ∃ n, InCell n x then f ⟨x,h⟩ else 0

@[simp] private theorem extend_val (f : Vertex → ℝ) (x : Vertex) : extend f x=f x := by
  unfold extend
  rw [dite_eq_left x.property]

private theorem energy_macro_le (m : ℕ) (f : Cell → ℝ) (a : Cell) (ha : ∃ n, Anchored n a) :
    ENNReal.ofReal (energy m (f ∘ join m a)) ≤ graph.NH 2 1 (fun v : Vertex => f v) ^ (2 : ℝ) := by
  obtain ⟨n,hn⟩ := ha
  have he : energy m (f ∘ join m a) ≤ energy (n+m) f := by
    rw [energy_split]
    exact Finset.single_le_sum (fun b _ => energy_nonneg _ _) (DigitCells.mem_cells.mpr hn)
  rw [graph_NH_energy,two_mul]
  exact ((ENNReal.ofReal_le_ofReal he).trans (le_iSup (fun k => ENNReal.ofReal (energy k f)) (n+m))).trans (le_add_right le_rfl)

private theorem graph_dist_to_walk_start {x y : Vertex} (w : infiniteGraph.Walk x y)
    {z : Vertex} (hz : z ∈ w.support) : graph.dist x z ≤ w.length := by
  change unitLazy.graph.dist x z ≤ w.length
  rw [unitLazy.dist_eq]
  exact (SimpleGraph.dist_le (w.takeUntil z hz)).trans (w.length_takeUntil_le_length hz)

/-- Point resistance grows at most as the power corresponding to the
factor 5/3 of the finite gasket. -/
theorem graph_point_voltage_bound : graph.PointVoltageBound resistanceExponent := by
  refine ⟨1000000,by norm_num,?_⟩
  intro f x y
  by_cases hxy : x=y
  · subst y
    simp
  let d := graph.dist x y
  have hd : 0 < d := Nat.pos_of_ne_zero (fun hn => hxy (graph_connected.dist_eq_zero_iff.mp hn))
  have hex : ∃ m : ℕ, d≤2^m := by
    obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt d (by decide : (1 : ℕ) < 2)
    exact ⟨m,hm.le⟩
  let m := Nat.find hex
  have hdm : d≤2^m := Nat.find_spec hex
  have hmd : 2^m≤2*d := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h,pow_zero]
      omega
    · have h' := Nat.find_min hex (show m-1<m by omega)
      have he : (2 : ℕ)^m=2^(m-1)*2 := by
        conv_lhs => rw [show m=m-1+1 by omega,pow_succ]
      rw [he]
      omega
  let E := graph.NH 2 1 f ^ (2 : ℝ)
  have hc : 0 < (1000000 : ℝ)*(d:ℝ)^resistanceExponent := by
    exact mul_pos (by norm_num) (Real.rpow_pos_of_pos (by exact_mod_cast hd) _)
  by_cases htop : E=⊤
  · change _ ≤ ENNReal.ofReal (1000000*(d:ℝ)^resistanceExponent)*E
    rw [htop,ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr hc)]
    exact le_top
  let e := E.toReal
  have hE : E=ENNReal.ofReal e := (ENNReal.ofReal_toReal htop).symm
  have he : 0 ≤ e := ENNReal.toReal_nonneg
  let g := extend f
  let A := 20*(√resistanceScale)^m*√e
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hLocal (b : Nearby m x) (u v : Cell) (hu : Contains m b u) (hv : Contains m b v) :
      |g u-g v| ≤ A := by
    obtain ⟨s,hs,hes⟩ := hu
    obtain ⟨t,ht,het⟩ := hv
    have hE' := energy_macro_le m g b b.property.2
    have hF : graph.NH 2 1 (fun v : Vertex => g v) ^ (2 : ℝ) = E := by
      simp only [g,extend_val,E]
    rw [hF,hE] at hE'
    have hEm := (ENNReal.ofReal_le_ofReal_iff he).mp hE'
    rw [← hes,← het]
    exact (oscillation_cell m (g ∘ join m b) hs ht).trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt hEm) (by positivity))
  obtain ⟨a,u,ha,hu,hax⟩ := exists_macro m x
  obtain ⟨b,v,hb,hv,hby⟩ := exists_macro m y
  let a' : Nearby m x := ⟨a,coarse_mem_window (by simp [graph.dist_self']) hu hax,ha⟩
  let b' : Nearby m x := ⟨b,coarse_mem_window hdm hv hby,hb⟩
  have hu' : Contains m a' x := ⟨u,hu,hax⟩
  have hv' : Contains m b' y := ⟨v,hv,hby⟩
  obtain ⟨w,hw⟩ := infinite_connected.exists_walk_length_eq_dist x y
  have hw' : w.length ≤ 2^m := hw.le.trans ((unitLazy.dist_eq x y).symm.le.trans hdm)
  have hR := cells_reachable_of_walk m x w (fun z hz => (graph_dist_to_walk_start w hz).trans hw') hu' hv'
  obtain ⟨p,hp⟩ := hR.exists_isPath
  have hp' : p.length+1≤25 := by have H := hp.length_lt; have hcard := nearby_card m x; omega
  have hp'' : (p.length : ℝ)+1≤25 := by exact_mod_cast hp'
  have hOsc := (osc_coarse m x g A hLocal p hu' hv').trans (mul_le_mul_of_nonneg_right hp'' hA)
  have hs : (f x-f y)^2 ≤ 250000 * resistanceScale^m * e := by
    have H := pow_le_pow_left₀ (abs_nonneg _) hOsc 2
    dsimp only [A,g] at H
    rw [extend_val,extend_val,sq_abs,mul_pow,mul_pow,mul_pow,← pow_mul,
      Nat.mul_comm m, pow_mul,Real.sq_sqrt resistanceScale_pos.le,Real.sq_sqrt he] at H
    nlinarith only [H]
  have hP : resistanceScale^m ≤ 2*(d:ℝ)^resistanceExponent := by
    have h := Real.rpow_le_rpow (by positivity : 0 ≤ (2:ℝ)^m)
      (by exact_mod_cast hmd : (2:ℝ)^m ≤ 2*(d:ℝ)) resistanceExponent_pos.le
    rw [← resistanceScale_pow_eq,Real.mul_rpow (by norm_num : (0:ℝ)≤2) (by positivity),
      two_pow_resistanceExponent] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by norm_num [resistanceScale]) (by positivity))
  change _ ≤ ENNReal.ofReal (1000000*(d:ℝ)^resistanceExponent)*E
  rw [hE,← ENNReal.ofReal_mul hc.le]
  refine ENNReal.ofReal_le_ofReal (hs.trans ?_)
  calc
    _ ≤ 250000*(2*(d:ℝ)^resistanceExponent)*e :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP (by norm_num)) he
    _ = 500000*(d:ℝ)^resistanceExponent*e := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg d) _)) he

end WeakMono.Gasket
