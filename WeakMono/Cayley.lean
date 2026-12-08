import WeakMono.Coupling

/-! Translation identities and energy bounds for the lazy Cayley walk. -/

open scoped Classical BigOperators NNReal ENNReal

noncomputable section

namespace WeakMono.Cayley

variable {Γ : Type} [Group Γ] [DecidableEq Γ]
variable (S : Finset Γ) (hS1 : (1 : Γ)∉S) (hSs : ∀ a∈S, a⁻¹∈S)

abbrev graph := WeightedGraph.cayley S hS1 hSs

variable (hne : S.Nonempty)

include hne in
theorem adj_iff {x y : Γ} : (graph S hS1 hSs).toSimpleGraph.Adj x y ↔ x⁻¹*y∈S := by
  let G := graph S hS1 hSs
  have hc : 0 < (1/(2*(S.card:ℝ≥0))) := by
    have h : (0:ℝ≥0)<S.card := by exact_mod_cast Finset.card_pos.mpr hne
    positivity
  change x≠y ∧ (if x=y then 1/2 else if x⁻¹*y∈S then 1/(2*S.card) else 0 : ℝ≥0)≠0 ↔ _
  by_cases h : x=y
  · subst y
    simp [hS1]
  · simp [h,hne.ne_empty]

include hne in
theorem graph_edgeLB : (graph S hS1 hSs).EdgeLB (1/(2*S.card)) := by
  have hc : (0:ℝ≥0)<S.card := by exact_mod_cast Finset.card_pos.mpr hne
  refine ⟨by positivity,?_⟩
  intro x y h
  have hS := (adj_iff S hS1 hSs hne).mp h
  rw [WeightedGraph.trans,WeightedGraph.cayley_m S hS1 hSs hne,div_one]
  change _ ≤ (if x=y then 1/2 else if x⁻¹*y∈S then 1/(2*S.card) else 0 : ℝ≥0)
  rw [ite_eq_right h.1,ite_eq_left hS]

include hne in
def leftIso (g : Γ) : (graph S hS1 hSs).toSimpleGraph ≃g (graph S hS1 hSs).toSimpleGraph where
  toEquiv := Equiv.mulLeft g
  map_rel_iff' := by
    intro x y
    simp only [adj_iff S hS1 hSs hne]
    change (g*x)⁻¹*(g*y)∈S ↔ _
    simp [mul_inv_rev,mul_assoc]

include hne in
theorem dist_left (g x y : Γ) :
    (graph S hS1 hSs).dist (g*x) (g*y)=(graph S hS1 hSs).dist x y :=
  (leftIso S hS1 hSs hne g).dist_eq x y

include hne in
theorem dist_eq_word (x y : Γ) : (graph S hS1 hSs).dist x y=(graph S hS1 hSs).dist 1 (x⁻¹*y) := by
  simpa using (dist_left S hS1 hSs hne x⁻¹ x y).symm

theorem conductance_left (g x y : Γ) :
    (graph S hS1 hSs).c (g*x) (g*y)=(graph S hS1 hSs).c x y := by
  simp only [graph,WeightedGraph.cayley,mul_left_cancel_iff,mul_inv_rev,mul_assoc,inv_mul_cancel_left]

include hne in
theorem trans_left (g x y : Γ) :
    (graph S hS1 hSs).trans (g*x) (g*y)=(graph S hS1 hSs).trans x y := by
  simp only [WeightedGraph.trans,WeightedGraph.cayley_m S hS1 hSs hne,div_one,
    conductance_left S hS1 hSs g x y]

include hne in
theorem transN_left (n : ℕ) (g x y : Γ) :
    (graph S hS1 hSs).transN n (g*x) (g*y)=(graph S hS1 hSs).transN n x y := by
  let G := graph S hS1 hSs
  induction n generalizing x y with
  | zero => simp [WeightedGraph.transN]
  | succ n ih =>
    have H (x y : Γ) := G.transN_succ_tsum n x y
    apply ENNReal.coe_injective
    change (G.transN (n+1) (g*x) (g*y):ℝ≥0∞)=(G.transN (n+1) x y:ℝ≥0∞)
    rw [H,H]
    let F (z : Γ) := (G.trans (g*x) z : ℝ≥0∞)*(G.transN n z (g*y) : ℝ≥0∞)
    change (∑' z,F z)=∑' z,(G.trans x z : ℝ≥0∞)*(G.transN n z y : ℝ≥0∞)
    rw [← (Equiv.mulLeft g).tsum_eq F]
    refine tsum_congr fun z => ?_
    change (G.trans (g*x) (g*z):ℝ≥0∞)*(G.transN n (g*z) (g*y):ℝ≥0∞)=_
    rw [trans_left S hS1 hSs hne,ih]

include hne in
theorem heat_eq_transN (n : ℕ) (x y : Γ) :
    (graph S hS1 hSs).heatKernel n x y=(graph S hS1 hSs).transN n x y := by
  simp only [WeightedGraph.heatKernel,WeightedGraph.cayley_m S hS1 hSs hne,div_one]

include hne in
theorem transN_symm (n : ℕ) (x y : Γ) :
    (graph S hS1 hSs).transN n x y=(graph S hS1 hSs).transN n y x := by
  rw [← heat_eq_transN S hS1 hSs hne,← heat_eq_transN S hS1 hSs hne,
    (graph S hS1 hSs).heatKernel_symm]

include hne in
theorem kernel_left_commute (n : ℕ) (t : Γ) (f : Γ → ℝ) :
    (graph S hS1 hSs).Pn n (fun z => f (t*z)) = fun x => (graph S hS1 hSs).Pn n f (t*x) := by
  let G := graph S hS1 hSs
  funext x
  rw [G.Pn_eq_sum,G.Pn_eq_sum]
  have hsum (u : Γ) (g : Γ → ℝ) :
      ∑ z ∈ G.reach n u,(G.transN n u z:ℝ)*g z = ∑' z,(G.transN n u z:ℝ)*g z := by
    symm
    exact tsum_eq_sum (s := G.reach n u) fun z hz => by
      rw [G.transN_eq_zero_of_not_mem_reach n u z hz,NNReal.coe_zero,zero_mul]
  rw [hsum,hsum]
  let F (z : Γ) := (G.transN n (t*x) z:ℝ)*f z
  rw [← (Equiv.mulLeft t).tsum_eq F]
  refine tsum_congr fun z => ?_
  change (G.transN n x z:ℝ)*f (t*z)=(G.transN n (t*x) (t*z):ℝ)*f (t*z)
  rw [transN_left S hS1 hSs hne]

private theorem sqSum_generator_le (a : Γ) (ha : a∈S) (f : Γ → ℝ) :
    (∑' z,ENNReal.ofReal ((f z-f (z*a))^2)) ≤
      ENNReal.ofReal (2*(S.card:ℝ)) * ((graph S hS1 hSs).NH 2 1 f ^ (2:ℝ)) := by
  let G := graph S hS1 hSs
  have hSc : 0 < (S.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨a,ha⟩
  rw [G.NH_one (by norm_num),WeightedGraph.gradNorm,← ENNReal.rpow_mul]
  norm_num only [show (1:ℝ)/2*2=1 by norm_num,ENNReal.rpow_one]
  simp_rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun z => ?_
  have hza : z≠z*a := by
    intro h
    have he : z*a=z*1 := h.symm.trans (mul_one z).symm
    exact hS1 ((mul_left_cancel he) ▸ ha)
  have hc : G.c z (z*a) = 1/(2*S.card) := by
    change (if z=z*a then 1/2 else if z⁻¹*(z*a)∈S then 1/(2*S.card) else 0 : ℝ≥0)=_
    simp [hza,ha]
  refine le_trans ?_ (le_tsum (fun y => ENNReal.ofReal (2*(S.card:ℝ)) *
    ((G.c z y:ℝ≥0∞)*ENNReal.ofReal |f z-f y|^(2:ℝ))) (z*a))
  rw [← mul_assoc,hc,ENNReal.rpow_two,← ENNReal.ofReal_pow (abs_nonneg _),sq_abs]
  have hmul : ENNReal.ofReal (2*(S.card:ℝ))*((1/(2*(S.card:ℝ≥0)) : ℝ≥0):ℝ≥0∞)=1 := by
    have hs' : (S.card:ℝ≥0)≠0 := by exact_mod_cast (Finset.card_pos.mpr ⟨a,ha⟩).ne'
    rw [ENNReal.coe_div (mul_ne_zero (by norm_num) hs'),ENNReal.coe_one,ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat,
      ENNReal.ofReal_natCast,ENNReal.coe_mul,ENNReal.coe_ofNat,ENNReal.coe_natCast]
    have hs : (S.card:ℝ≥0∞)≠0 := by exact_mod_cast (Finset.card_pos.mpr ⟨a,ha⟩).ne'
    rw [div_eq_mul_inv,one_mul]
    exact ENNReal.mul_inv_cancel (mul_ne_zero (by norm_num) hs) (by finiteness)
  rw [hmul,one_mul]

/-- Right translations by a word of length d cost at most d² times the
unit-step quadratic energy. -/
theorem sqSum_translate_le (hconn : (graph S hS1 hSs).Connected) (g : Γ) (f : Γ → ℝ) :
    (∑' z,ENNReal.ofReal ((f z-f (z*g))^2)) ≤
      ENNReal.ofReal (2*(S.card:ℝ)*((graph S hS1 hSs).dist 1 g:ℝ)^2) *
        ((graph S hS1 hSs).NH 2 1 f ^ (2:ℝ)) := by
  let G := graph S hS1 hSs
  let d := G.dist 1 g
  obtain ⟨w,hw⟩ := hconn.exists_walk_length_eq_dist 1 g
  have hw' : w.length=d := hw
  let u (z : Γ) (i : ℕ) := f (z*w.getVert i)
  have he (z : Γ) : (∑ i ∈ Finset.range d,(u z i-u z (i+1))) = f z-f (z*g) := by
    rw [Finset.sum_range_sub',← hw']
    simp [u,SimpleGraph.Walk.getVert_length]
  have hj (z : Γ) : (f z-f (z*g))^2 ≤
      (d:ℝ)*∑ i ∈ Finset.range d,(u z i-u z (i+1))^2 := by
    rw [← he z]
    have h := WeightedGraph.cs_aux (Finset.range d) (fun i => u z i-u z (i+1))
      (fun _ => 1) (fun i => (u z i-u z (i+1))^2) (fun _ => by norm_num)
      (fun _ => by positivity) (fun _ => by simp)
    simpa [nsmul_eq_mul] using h
  let E := G.NH 2 1 f ^ (2:ℝ)
  have hStep (i : ℕ) (hi : i∈Finset.range d) :
      ∑' z, ENNReal.ofReal ((u z i-u z (i+1))^2) ≤ ENNReal.ofReal (2*(S.card:ℝ))*E := by
    let a := (w.getVert i)⁻¹*w.getVert (i+1)
    have hA := w.adj_getVert_succ (by have h := Finset.mem_range.mp hi; omega : i<w.length)
    have hne : S.Nonempty := ⟨a,by
      have hb := hA.2
      change (if w.getVert i=w.getVert (i+1) then 1/2 else if a∈S then 1/(2*S.card) else 0 : ℝ≥0)≠0 at hb
      by_contra hn
      rw [ite_eq_right hA.1,ite_eq_right hn] at hb
      exact hb rfl⟩
    have ha := (adj_iff S hS1 hSs hne).mp hA
    let F (z : Γ) := ENNReal.ofReal ((f z-f (z*a))^2)
    have h : (∑' z,ENNReal.ofReal ((u z i-u z (i+1))^2))=∑' z,F z := by
      rw [← (Equiv.mulRight (w.getVert i)).tsum_eq F]
      exact tsum_congr fun z => by simp [u,F,a,mul_assoc]
    rw [h]
    exact sqSum_generator_le S hS1 hSs a ha f
  calc
    _ ≤ ∑' z, (d:ℝ≥0∞)*∑ i ∈ Finset.range d,ENNReal.ofReal ((u z i-u z (i+1))^2) := by
      refine tsum_le_tsum fun z => ?_
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (hj z)
    _ = (d:ℝ≥0∞)*∑ i ∈ Finset.range d,∑' z,ENNReal.ofReal ((u z i-u z (i+1))^2) := by
      rw [ENNReal.tsum_mul_left,Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
    _ ≤ (d:ℝ≥0∞)*∑ i ∈ Finset.range d,ENNReal.ofReal (2*(S.card:ℝ))*E :=
      mul_le_mul_right (Finset.sum_le_sum hStep) _
    _ = _ := by
      change _ = ENNReal.ofReal (2*(S.card:ℝ)*(d:ℝ)^2)*E
      rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,ENNReal.ofReal_mul (p := 2*(S.card:ℝ)) (by positivity),
        ENNReal.ofReal_pow (Nat.cast_nonneg d),ENNReal.ofReal_natCast]
      ring

end WeakMono.Cayley
