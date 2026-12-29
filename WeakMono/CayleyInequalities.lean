import WeakMono.CayleyRegularity
import WeakMono.Consequences
import WeakMono.AbstractGN

/-!
# Functional inequalities on groups of polynomial growth

The inequalities displayed after Theorem 8.1. The hypotheses are that the lazy Cayley graph is
connected, that is, `S` generates the group, and that it satisfies `(V_D)`. The vertex measure
is the counting measure (`cayley_m`).
-/

open scoped BigOperators NNReal ENNReal

noncomputable section

namespace WeakMono.Cayley

variable {Γ : Type} [Group Γ] [DecidableEq Γ]
variable (S : Finset Γ) (hS1 : (1 : Γ) ∉ S) (hSs : ∀ a ∈ S, a⁻¹ ∈ S)
variable (hne : S.Nonempty) (hconn : (graph S hS1 hSs).Connected) {D : ℝ} (hD : 1 ≤ D)
  (hV : (graph S hS1 hSs).VolGrowth D)

include hne hconn hD hV

/-- The Gagliardo–Nirenberg inequalities on a group of polynomial growth:
`‖f‖_a ≤ C ‖f‖_b^{1-θ} ‖∇_p f‖_p^θ` with `1/a = θ(1/p - 1/D) + (1-θ)/b`. Both exponents may
be infinite, except that `a < ∞` is required when `p = D > 1`. -/
theorem gagliardoNirenberg {p θ : ℝ} {a b : ℝ≥0∞} (hp : 1 ≤ p) (ha : 0 < a) (hb : 0 < b)
    (hθ : 0 < θ) (hθ₁ : θ ≤ 1)
    (hrel : 1 / a.toReal = θ * (1 / p - 1 / D) + (1 - θ) / b.toReal)
    (hc : p = D → 1 < p → a ≠ ⊤) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : Γ → ℝ, MemEllp (graph S hS1 hSs).m p f →
      normAtExponent (graph S hS1 hSs).m a f ≤
        C * normAtExponent (graph S hS1 hSs).m b f ^ (1 - θ) *
          (graph S hS1 hSs).gradNorm p f ^ θ := by
  have hD0 : 0 < D := by linarith
  have hp0 : 0 < p := by linarith
  have hSG := subGaussian S hS1 hSs hne hconn hD0 hV
  have hP := (weakMonotone S hS1 hSs hne hconn hD hV hp).1.propP
  obtain ⟨c₁, hc₁, hU⟩ := (graph S hS1 hSs).heatK_ultra hSG
  have := (graph S hS1 hSs).countable_of_connected hconn
  obtain ⟨C, hC, h⟩ := abstract_gagliardoNirenberg (graph S hS1 hSs).m
    (graph S hS1 hSs).heatK_isAveraging hp (by norm_num : (0 : ℝ) < 1 / 2)
    (by positivity : 0 < D / 2) hc₁ hU one_pos
    (fun x => by rw [WeightedGraph.cayley_m S hS1 hSs hne]; norm_num) hP ha hb hθ hθ₁
    (by rw [hrel]; congr 3; field_simp) (fun h => hc (by linarith))
  refine ⟨C, hC, fun f hf => ?_⟩
  have h' := h f hf
  rwa [show Nfun (graph S hS1 hSs).m (graph S hS1 hSs).heatK p 1 f =
    (graph S hS1 hSs).gradNorm p f from (graph S hS1 hSs).NH_one hp0 f] at h'

omit hD in
/-- The Sobolev inequality `‖f‖_{pD/(D-p)} ≤ C ‖∇_p f‖_p` for `1 ≤ p < D`. -/
theorem sobolev {p : ℝ} (hp : 1 ≤ p) (hpD : p < D) :
    ∃ C : ℝ≥0, ∀ f : Γ → ℝ, MemEllp (graph S hS1 hSs).m p f →
      ellpNorm (graph S hS1 hSs).m (p * D / (D - p)) f ≤ C * (graph S hS1 hSs).gradNorm p f := by
  have hD0 : 0 < D := by linarith
  have : Nonempty Γ := ⟨1⟩
  exact (graph S hS1 hSs).gaussian_sobolev hconn (WeightedGraph.cayley_DiagLB S hS1 hSs hne)
    (subGaussian S hS1 hSs hne hconn hD0 hV) (weakBE_one S hS1 hSs hne hconn hD0 hV) hp hpD

/-- The endpoint `D = 1` of the Sobolev inequality: `‖f‖_∞ ≤ C ‖∇_1 f‖_1` for `f ∈ ℓ¹`. -/
theorem sobolev_endpoint (hD1 : D = 1) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : Γ → ℝ, MemEllp (graph S hS1 hSs).m 1 f →
      supNorm f ≤ C * (graph S hS1 hSs).gradNorm 1 f := by
  obtain ⟨C, hC, h⟩ := gagliardoNirenberg S hS1 hSs hne hconn hD hV (p := 1) (θ := 1) (a := ⊤)
    (b := 1) le_rfl ENNReal.zero_lt_top one_pos one_pos le_rfl (by simp [hD1])
    (fun _ h => absurd h (lt_irrefl 1))
  refine ⟨C, hC, fun f hf => ?_⟩
  have h' := h f hf
  rwa [normAtExponent_top, sub_self, ENNReal.rpow_zero, mul_one, ENNReal.rpow_one] at h'

/-- The Nash inequality `‖f‖_2^{2+4/D} ≤ C 𝓔(f,f) ‖f‖_1^{4/D}` for `f ∈ ℓ¹`. -/
theorem nash :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : Γ → ℝ, MemEllp (graph S hS1 hSs).m 1 f →
      ellpNorm (graph S hS1 hSs).m 2 f ^ (2 + 4 / D) ≤
        C * (graph S hS1 hSs).electricalEnergy f *
          ellpNorm (graph S hS1 hSs).m 1 f ^ (4 / D) := by
  have hD0 : 0 < D := by linarith
  have hDne : D ≠ 0 := hD0.ne'
  have hD2 : D + 2 ≠ 0 := by positivity
  obtain ⟨C, hC, h⟩ := gagliardoNirenberg S hS1 hSs hne hconn hD hV (p := 2)
    (θ := D / (D + 2)) (a := 2) (b := 1) (by norm_num) (by norm_num) one_pos (by positivity)
    ((div_le_one (by positivity)).mpr (by linarith))
    (by rw [ENNReal.toReal_ofNat, ENNReal.toReal_one]; field_simp; ring)
    (fun _ _ => ENNReal.ofNat_ne_top)
  have he : 0 ≤ 2 + 4 / D := by positivity
  refine ⟨C ^ (2 + 4 / D) * 2, ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg he hC)
    (by norm_num), fun f hf => ?_⟩
  have hf2 : MemEllp (graph S hS1 hSs).m 2 f := memEllp_of_memEllp_one (m₀ := 1) (by norm_num)
    one_pos (fun x => by rw [WeightedGraph.cayley_m S hS1 hSs hne]; norm_num) hf
  have h' := ENNReal.rpow_le_rpow (h f hf2) he
  have n2 : normAtExponent (graph S hS1 hSs).m 2 f = ellpNorm (graph S hS1 hSs).m 2 f := by
    simp [normAtExponent]
  have n1 : normAtExponent (graph S hS1 hSs).m 1 f = ellpNorm (graph S hS1 hSs).m 1 f := by
    simp [normAtExponent]
  have e1 : (1 - D / (D + 2)) * (2 + 4 / D) = 4 / D := by field_simp; ring
  have e2 : D / (D + 2) * (2 + 4 / D) = 2 := by field_simp; ring
  rw [n2, n1, ENNReal.mul_rpow_of_nonneg _ _ he, ENNReal.mul_rpow_of_nonneg _ _ he,
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, e1, e2] at h'
  refine h'.trans_eq ?_
  have hE : (graph S hS1 hSs).gradNorm 2 f ^ (2 : ℝ) =
      2 * (graph S hS1 hSs).electricalEnergy f := by
    rw [WeightedGraph.electricalEnergy, (graph S hS1 hSs).NH_one (by norm_num), ← mul_assoc,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  rw [hE]
  ring

/-- The isoperimetric inequality `|A|^{(D-1)/D} ≤ C Per(A)` for finite nonempty sets. For
`D = 1` it is a uniform lower bound on the perimeter. -/
theorem isoperimetric :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ A : Finset Γ, A.Nonempty →
      ENNReal.ofReal ((A.card : ℝ) ^ ((D - 1) / D)) ≤
        C * (graph S hS1 hSs).Per (A : Set Γ) := by
  have hD0 : 0 < D := by linarith
  rcases hD.eq_or_lt with hD1 | hD1
  · obtain ⟨C, hC, h⟩ := sobolev_endpoint S hS1 hSs hne hconn hD hV hD1.symm
    refine ⟨C * 2, ENNReal.mul_ne_top hC (by norm_num), fun A hA => ?_⟩
    have hf : MemEllp (graph S hS1 hSs).m 1 (fun x => if x ∈ A then (1 : ℝ) else 0) :=
      memEllp_of_finsupp one_pos A (fun x hx => by by_contra h; simp [h] at hx)
    have h' := h _ hf
    rw [(graph S hS1 hSs).gradNorm_one_indicator A, ← mul_assoc] at h'
    refine le_trans ?_ h'
    obtain ⟨x, hx⟩ := hA
    rw [← hD1, sub_self, zero_div, Real.rpow_zero]
    simpa [hx, supNorm] using
      le_iSup (fun y => ENNReal.ofReal |if y ∈ A then (1 : ℝ) else 0|) x
  · obtain ⟨C, h⟩ := (graph S hS1 hSs).gaussian_isoperimetric
      (WeightedGraph.cayley_DiagLB S hS1 hSs hne) (subGaussian S hS1 hSs hne hconn hD0 hV)
      (weakBE_one S hS1 hSs hne hconn hD0 hV) hD1
    refine ⟨C * 2, ENNReal.mul_ne_top ENNReal.coe_ne_top (by norm_num), fun A _ => ?_⟩
    have h' := h A
    rw [(graph S hS1 hSs).gradNorm_one_indicator A, ← mul_assoc] at h'
    simpa [WeightedGraph.cayley_m S hS1 hSs hne] using h'

end WeakMono.Cayley
