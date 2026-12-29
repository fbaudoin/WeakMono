import WeakMono.Basic.CriticalExponents

/-!
# Gaussian graphs and lazy Cayley graphs

The deduction of Theorem 8.1 from Gaussian estimates, and the definition of the lazy Cayley graph.
-/

open scoped ENNReal NNReal
open MeasureTheory

noncomputable section

namespace WeakMono

namespace WeightedGraph

section Gaussian

variable {V : Type} [DecidableEq V] (G : WeightedGraph V)

/-- Theorem 8.1, abstract form: under (LB), Gaussian estimates (SG_{D,2}) and
(wBE(1)), for every `1 ≤ p < ∞`: (WM_{p,1/2}), `α_p^H = 1/2`, `1` is ball-admissible and
`α_p^B = 1`. Theorem B covers `p ≤ 2` and Theorem A covers `p > 2`. For Cayley graphs both
estimates are proved in `WeakMono.CayleyLower` and `WeakMono.CayleyRegularity`. -/
theorem gaussian_WM [Nonempty V] (hconn : G.Connected) {ε : ℝ≥0} (hLB : G.DiagLB ε) {D : ℝ}
    (hSG : G.SubGaussian D 2) (hwBE : G.WeakBE 2 1) {p : ℝ} (hp : 1 ≤ p) :
    WeakMonotone G.m G.heatK p (1 / 2) ∧ G.critH p = 1 / 2 ∧ G.BallAdmissible p 1 ∧
      G.critB p = 1 := by
  have hp0 : 0 < p := by linarith
  have hWM : WeakMonotone G.m G.heatK p (1 / 2) := by
    rcases le_or_gt p 2 with hp2 | hp2
    · have h := G.heat_weakMonotone_beta hconn hLB hSG (le_refl 2) one_pos (by norm_num) hwBE
        hp hp2
      have e : beta p 1 2 = 1 / 2 := by
        unfold beta
        field_simp
        ring
      rwa [e] at h
    · have h := G.thmA_weakMonotone hp hLB
      rwa [min_eq_right hp2.le] at h
  have hlow : ∀ β : ℝ, 0 ≤ β → PropP G.m G.heatK p β → 1 / 2 ≤ β := fun β hβ hP =>
    G.inv_dw_le_of_propP hconn hLB hSG hp hβ hP
  have hB : G.BallAdmissible p 1 := by
    have h := (G.critical_comparison hconn hLB hSG hp (by norm_num : (0 : ℝ) ≤ 1 / 2)).mp
      hWM.propP
    rwa [show (2 : ℝ) * (1 / 2) = 1 by norm_num] at h
  refine ⟨hWM, le_antisymm (G.critH_le (by norm_num) hWM.propP)
    (G.le_critH (by norm_num) hWM.propP hlow), hB, le_antisymm (G.critB_le zero_le_one hB)
    (G.le_critB fun b _ hb => ?_)⟩
  simpa using EReal.coe_le_coe
    (G.one_le_of_ballAdmissible hconn hSG.1 (G.volGrowth_of_SG hLB hSG) hp hb)

/-- Group Sobolev inequality (Section 8.1): under the hypotheses of `gaussian_WM`,
`‖f‖_{pD/(D-p)} ≤ C ‖∇_p f‖_p` for `1 ≤ p < D`. -/
theorem gaussian_sobolev [Nonempty V] (hconn : G.Connected) {ε : ℝ≥0} (hLB : G.DiagLB ε)
    {D : ℝ} (hSG : G.SubGaussian D 2) (hwBE : G.WeakBE 2 1) {p : ℝ} (hp : 1 ≤ p) (hpD : p < D) :
    ∃ C : ℝ≥0, ∀ f : V → ℝ, MemEllp G.m p f →
      ellpNorm G.m (p * D / (D - p)) f ≤ C * G.gradNorm p f := by
  obtain ⟨hWM, -⟩ := G.gaussian_WM hconn hLB hSG hwBE hp
  obtain ⟨C, hC⟩ := G.sobolev_heat_p hLB hSG hp (by norm_num : (0 : ℝ) < 1 / 2)
    (by linarith : p * (1 / 2) < D / 2) hWM.propP
  have e : p * (D / 2) / (D / 2 - p * (1 / 2)) = p * D / (D - p) := by
    have : D - p ≠ 0 := by linarith
    field_simp
  rw [e] at hC
  exact ⟨C, hC⟩

/-- Group isoperimetric inequality: `m(A)^{(D-1)/D} ≤ C ‖∇_1 1_A‖_1 = 2C Per(A)` for `D > 1`. -/
theorem gaussian_isoperimetric {ε : ℝ≥0} (hLB : G.DiagLB ε) {D : ℝ} (hSG : G.SubGaussian D 2)
    (hwBE : G.WeakBE 2 1) (hD : 1 < D) :
    ∃ C : ℝ≥0, ∀ A : Finset V, ENNReal.ofReal ((∑ x ∈ A, (G.m x : ℝ)) ^ ((D - 1) / D)) ≤
      C * G.gradNorm 1 (fun x => if x ∈ A then 1 else 0) := by
  have h := G.isoperimetric_heat hLB hSG (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)
    (WeakBE.edgeSmoothing G (by norm_num) hwBE) (by linarith : (2 : ℝ) - 1 < D)
  have e : (D - 2 + 1) / D = (D - 1) / D := by ring_nf
  rw [e] at h
  exact h

end Gaussian

section Cayley

variable {Γ : Type} [Group Γ] [DecidableEq Γ]

/-- The lazy Cayley graph of Section 8.1: `c_{xx} = 1/2`, `c_{x,xa} = 1/(2|S|)` for
`a ∈ S`, so that `m ≡ 1` and `P f(x) = f(x)/2 + (2|S|)⁻¹ ∑_{a ∈ S} f(xa)`. -/
def cayley (S : Finset Γ) (hS1 : (1 : Γ) ∉ S) (hSs : ∀ a ∈ S, a⁻¹ ∈ S) :
    WeightedGraph Γ where
  c x y := if x = y then 1 / 2 else if x⁻¹ * y ∈ S then 1 / (2 * S.card) else 0
  symm x y := by
    by_cases h : x = y
    · subst h
      rfl
    rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
    have e : x⁻¹ * y ∈ S ↔ y⁻¹ * x ∈ S :=
      ⟨fun h => by simpa using hSs _ h, fun h => by simpa using hSs _ h⟩
    simp only [e]
  nbr x := insert x (S.image (x * ·))
  c_eq_zero x y hy := by
    rw [Finset.mem_insert, not_or] at hy
    have h1 : ¬ x = y := fun h => hy.1 h.symm
    have h2 : x⁻¹ * y ∉ S := fun h => hy.2 (Finset.mem_image.mpr ⟨x⁻¹ * y, h, by group⟩)
    simp [h1, h2]
  mass_pos x := by
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun y => if x = y then (1 / 2 : ℝ≥0)
      else if x⁻¹ * y ∈ S then 1 / (2 * S.card) else 0) (fun _ _ => zero_le)
      (Finset.mem_insert_self x _))
    simp

theorem cayley_m (S : Finset Γ) (hS1 : (1 : Γ) ∉ S) (hSs : ∀ a ∈ S, a⁻¹ ∈ S)
    (hne : S.Nonempty) (x : Γ) : (cayley S hS1 hSs).m x = 1 := by
  have hxnot : x ∉ S.image (x * ·) := by
    intro h
    obtain ⟨a, ha, hxa⟩ := Finset.mem_image.mp h
    have : a = 1 := by simpa using hxa
    exact hS1 (this ▸ ha)
  show ∑ y ∈ insert x (S.image (x * ·)), (if x = y then (1 / 2 : ℝ≥0)
    else if x⁻¹ * y ∈ S then 1 / (2 * S.card) else 0) = 1
  rw [Finset.sum_insert hxnot, ite_eq_left rfl]
  have hinj : Set.InjOn (x * ·) S := fun a _ b _ h => mul_left_cancel h
  rw [Finset.sum_image (fun a ha b hb h => hinj ha hb h)]
  have hterm : ∀ a ∈ S, (if x = x * a then (1 / 2 : ℝ≥0)
      else if x⁻¹ * (x * a) ∈ S then 1 / (2 * S.card) else 0) = 1 / (2 * S.card) := by
    intro a ha
    have hne1 : ¬ x = x * a := by
      intro h
      have : a = 1 := by
        have := congrArg (x⁻¹ * ·) h
        simpa using this.symm
      exact hS1 (this ▸ ha)
    rw [ite_eq_right hne1, ite_eq_left (by simpa using ha)]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have hc : (S.card : ℝ≥0) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hne).ne'
  field_simp
  norm_num

theorem cayley_DiagLB (S : Finset Γ) (hS1 : (1 : Γ) ∉ S) (hSs : ∀ a ∈ S, a⁻¹ ∈ S)
    (hne : S.Nonempty) : (cayley S hS1 hSs).DiagLB (1 / 2) := by
  refine ⟨by norm_num, fun x => ?_⟩
  unfold trans
  rw [cayley_m S hS1 hSs hne, div_one]
  show (1 / 2 : ℝ≥0) ≤ if x = x then 1 / 2 else _
  rw [ite_eq_left rfl]

/-- Theorem 8.1 for a connected lazy Cayley graph, deduced from the Gaussian heat kernel
and gradient estimates: `α_p^H = 1/2` and `α_p^B = 1`, attained, with (WM_{p,1/2}).
`Cayley.weakMonotone` derives both estimates from polynomial volume growth. -/
theorem cayley_WM (S : Finset Γ) (hS1 : (1 : Γ) ∉ S) (hSs : ∀ a ∈ S, a⁻¹ ∈ S)
    (hne : S.Nonempty) (hconn : (cayley S hS1 hSs).Connected) {D : ℝ}
    (hSG : (cayley S hS1 hSs).SubGaussian D 2) (hwBE : (cayley S hS1 hSs).WeakBE 2 1) {p : ℝ}
    (hp : 1 ≤ p) :
    WeakMonotone (cayley S hS1 hSs).m (cayley S hS1 hSs).heatK p (1 / 2) ∧
      (cayley S hS1 hSs).critH p = 1 / 2 ∧ (cayley S hS1 hSs).BallAdmissible p 1 ∧
      (cayley S hS1 hSs).critB p = 1 := by
  have : Nonempty Γ := ⟨1⟩
  exact (cayley S hS1 hSs).gaussian_WM hconn (cayley_DiagLB S hS1 hSs hne) hSG hwBE hp

end Cayley

end WeightedGraph
end WeakMono
