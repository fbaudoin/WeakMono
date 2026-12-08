import WeakMono.Basic
import Mathlib.Analysis.Complex.Hadamard

/-!
# Finite weighted interpolation

The real matrix is complexified at its two endpoint bounds. A finite
analytic family of vectors then gives the weighted estimate from
Hadamard's three-lines theorem.
-/

open scoped BigOperators NNReal
open Set

namespace WeakMono.WeightedGraph

section Complexification

variable {X Y : Type} [Fintype X] [Fintype Y]

private noncomputable def complexify (T : (X → ℝ) →ₗ[ℝ] (Y → ℝ)) (z : X → ℂ) (y : Y) : ℂ :=
  (T (fun x => (z x).re) y : ℂ) + (T (fun x => (z x).im) y : ℂ) * Complex.I

omit [Fintype X] [Fintype Y] in
private theorem complexify_real (T : (X → ℝ) →ₗ[ℝ] (Y → ℝ)) (f : X → ℝ) (y : Y) :
    complexify T (fun x => (f x : ℂ)) y = (T f y : ℂ) := by
  simp [complexify, show (fun _ : X => (0 : ℝ)) = 0 from rfl]

omit [Fintype Y] in
private theorem complexify_matrix [DecidableEq X] (T : (X → ℝ) →ₗ[ℝ] (Y → ℝ)) (z : X → ℂ) (y : Y) :
    complexify T z y =
      ∑ x, (T (fun t => if t = x then (1 : ℝ) else 0) y : ℂ) * z x := by
  classical
  let e (x : X) (t : X) := if t = x then (1 : ℝ) else 0
  have hexpand (f : X → ℝ) : f = ∑ x, f x • e x := by
    funext t
    rw [Finset.sum_apply]
    simp [e, Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, eq_comm]
  have h (f : X → ℝ) : T f y = ∑ x, T (e x) y * f x := by
    conv_lhs => rw [hexpand f]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  apply Complex.ext
  · simp only [complexify, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, sub_self, add_zero, sub_zero,
      Complex.re_sum]
    exact h _
  · simp only [complexify, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, Complex.I_re, mul_one, zero_mul, mul_zero, add_zero, zero_add, Complex.im_sum]
    exact h _

private theorem complexify_L2 (T : (X → ℝ) →ₗ[ℝ] (Y → ℝ)) (μ : X → ℝ) (ν : Y → ℝ) (A : ℝ)
    (hA : ∀ h, ∑ y, T h y ^ 2 * ν y ≤ A ^ 2 * ∑ x, h x ^ 2 * μ x) (z : X → ℂ) :
    ∑ y, ‖complexify T z y‖ ^ 2 * ν y ≤ A ^ 2 * ∑ x, ‖z x‖ ^ 2 * μ x := by
  have h₁ := hA (fun x => (z x).re)
  have h₂ := hA (fun x => (z x).im)
  simp only [Complex.sq_norm, Complex.normSq_apply, ← pow_two]
  simp only [complexify, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero,
    mul_one, sub_self, zero_add, add_zero]
  simp only [add_mul, Finset.sum_add_distrib, mul_add]
  exact add_le_add h₁ h₂

omit [Fintype X] [Fintype Y] in
private theorem complexify_Linfty (T : (X → ℝ) →ₗ[ℝ] (Y → ℝ)) (ν : Y → ℝ) (B : ℝ)
    (hB : ∀ h M, 0 ≤ M → (∀ x, |h x| ≤ M) → ∀ y, 0 < ν y → |T h y| ≤ B * M)
    (z : X → ℂ) (hz : ∀ x, ‖z x‖ ≤ 1) (y : Y) (hy : 0 < ν y) :
    ‖complexify T z y‖ ≤ 2 * B := by
  have hre := hB (fun x => (z x).re) 1 zero_le_one
    (fun x => (Complex.abs_re_le_norm (z x)).trans (hz x)) y hy
  have him := hB (fun x => (z x).im) 1 zero_le_one
    (fun x => (Complex.abs_im_le_norm (z x)).trans (hz x)) y hy
  unfold complexify
  calc
    _ ≤ ‖(T (fun x => (z x).re) y : ℂ)‖ + ‖(T (fun x => (z x).im) y : ℂ) * Complex.I‖ :=
      norm_add_le _ _
    _ ≤ _ := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real]
      simp only [Real.norm_eq_abs]
      linarith

end Complexification

private noncomputable def testPower (x : ℝ) (z : ℂ) : ℂ :=
  if x = 0 then 0 else (x : ℂ) * Complex.exp ((z - 1) * (Real.log |x| : ℂ))

private theorem testPower_one (x : ℝ) : testPower x 1 = (x : ℂ) := by
  by_cases hx : x = 0 <;> simp [testPower, hx]

private theorem differentiable_testPower (x : ℝ) : Differentiable ℂ (testPower x) := by
  classical
  by_cases hx : x = 0
  · have hh : testPower x = fun _ => 0 := funext fun _ => ite_eq_left hx
    rw [hh]
    exact differentiable_const _
  · unfold testPower
    simp only [hx, ite_false]
    fun_prop

private theorem norm_testPower_of_ne_zero {x : ℝ} (hx : x ≠ 0) (z : ℂ) :
    ‖testPower x z‖ = |x| ^ z.re := by
  have hp : 0 < |x| := abs_pos.mpr hx
  rw [testPower, ite_eq_right hx, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
  simp only [Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero]
  rw [show (z.re - 1) * Real.log |x| = Real.log |x| * (z.re - 1) by ring,
    ← Real.rpow_def_of_pos hp]
  calc
    _ = |x| ^ (1 : ℝ) * |x| ^ (z.re - 1) := by rw [Real.rpow_one]
    _ = _ := by rw [← Real.rpow_add hp]; congr 1; ring

private theorem norm_testPower_eq_rpow (x : ℝ) (z : ℂ) (hz : 0 < z.re) :
    ‖testPower x z‖ = |x| ^ z.re := by
  by_cases hx : x = 0
  · simp [testPower,hx,Real.zero_rpow hz.ne']
  · exact norm_testPower_of_ne_zero hx z

private theorem norm_testPower_re_zero (x : ℝ) (z : ℂ) (hz : z.re = 0) :
    ‖testPower x z‖ ≤ 1 := by
  by_cases hx : x = 0
  · simp [testPower,hx]
  · rw [norm_testPower_of_ne_zero hx,hz,Real.rpow_zero]

private theorem testPower_mul_at_real (x t : ℝ) (ht : 0 < t + 1) :
    testPower x (t : ℂ) * (x : ℂ) = (|x| ^ (t + 1) : ℝ) := by
  by_cases hx : x = 0
  · simp [testPower,hx,Real.zero_rpow ht.ne']
  have hp : 0 < |x| := abs_pos.mpr hx
  have ht' : (((t : ℂ) - 1) * (Real.log |x| : ℂ)) = ((Real.log |x| * (t - 1) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [testPower, ite_eq_right hx, ht', ← Complex.ofReal_exp, ← Real.rpow_def_of_pos hp]
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  calc
    _ = |x| ^ (2 : ℝ) * |x| ^ (t - 1) := by
      rw [Real.rpow_two, sq_abs]
      ring
    _ = _ := by rw [← Real.rpow_add hp]; congr 1; ring


private theorem norm_testPower_le {q : ℝ} (x : ℝ) (z : ℂ)
    (hz0 : 0 ≤ z.re) (hzq : z.re ≤ q) : ‖testPower x z‖ ≤ max 1 (|x| ^ q) := by
  by_cases hx : x = 0
  · rw [testPower, ite_eq_left hx, norm_zero]
    exact zero_le_one.trans (le_max_left _ _)
  rw [norm_testPower_of_ne_zero hx]
  by_cases h : |x| ≤ 1
  · exact (Real.rpow_le_one (abs_nonneg _) h hz0).trans (le_max_left _ _)
  · exact (Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h) hzq).trans (le_max_right _ _)

private theorem weighted_cauchy {Y : Type} [Fintype Y] {ν : Y → ℝ} (hν : ∀ y, 0 ≤ ν y)
    (f g : Y → ℝ) :
    (∑ y, f y * g y * ν y) ≤
      Real.sqrt (∑ y, f y ^ 2 * ν y) * Real.sqrt (∑ y, g y ^ 2 * ν y) := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun y => f y * Real.sqrt (ν y)) (fun y => g y * Real.sqrt (ν y))
  have hprod :
      (∑ y, f y * Real.sqrt (ν y) * (g y * Real.sqrt (ν y))) = ∑ y, f y * g y * ν y := by
    refine Finset.sum_congr rfl fun y _ => ?_
    have he := Real.sq_sqrt (hν y)
    rw [pow_two] at he
    linear_combination f y * g y * he
  rw [hprod] at h
  simp only [mul_pow, Real.sq_sqrt (hν _)] at h
  exact h

set_option maxHeartbeats 800000 in
private theorem abs_pow_sub_mul_factor {S H A B q : ℝ} (hS : 0 < S) (hH : 0 ≤ H)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hq : 2 ≤ q)
    (h : S ≤ (A * Real.sqrt H * Real.sqrt S) ^ (2 / q) * (2 * B * S) ^ (1 - 2 / q)) :
    S ^ (1 / q) ≤ 2 * A ^ (2 / q) * B ^ (1 - 2 / q) * H ^ (1 / q) := by
  have hq₀ : 0 < q := by linarith
  have he₀ : 0 ≤ 1 - 2 / q := sub_nonneg.mpr ((div_le_iff₀ hq₀).2 (by simpa using hq))
  have he₁ : 1 - 2 / q ≤ 1 := sub_le_self _ (by positivity)
  have hhalf : (1 / 2 : ℝ) * (2 / q) = 1 / q := by ring
  have hrpow : ∀ {r : ℝ}, 0 ≤ r → (Real.sqrt r) ^ (2 / q) = r ^ (1 / q) := by
    intro r hr
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hr, hhalf]
  have hnorm :
      (A * Real.sqrt H * Real.sqrt S) ^ (2 / q) * (2 * B * S) ^ (1 - 2 / q) =
      (2 : ℝ) ^ (1 - 2 / q) * A ^ (2 / q) * B ^ (1 - 2 / q) * H ^ (1 / q) *
        S ^ (1 - 1 / q) := by
    rw [Real.mul_rpow (mul_nonneg hA (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _),
      Real.mul_rpow hA (Real.sqrt_nonneg _), hrpow hH, hrpow hS.le,
      Real.mul_rpow (mul_nonneg (by norm_num) hB) hS.le, Real.mul_rpow (by norm_num) hB]
    have he : S ^ (1 / q) * S ^ (1 - 2 / q) = S ^ (1 - 1 / q) := by
      rw [← Real.rpow_add hS]
      congr 1
      ring
    rw [← he]
    ring
  rw [hnorm] at h
  have hp := Real.rpow_pos_of_pos hS (1 - 1 / q)
  have hleft : S ^ (1 / q) * S ^ (1 - 1 / q) = S := by
    rw [← Real.rpow_add hS]
    ring_nf
    exact Real.rpow_one _
  have hmul := hleft.le.trans h
  refine ((mul_le_mul_iff_left₀ hp).mp hmul).trans ?_
  have htwo : (2 : ℝ) ^ (1 - 2 / q) ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) he₁
  gcongr


private noncomputable def inputExponent (q : ℝ) (z : ℂ) : ℂ := (q / 2 : ℝ) * (1 - z)
private noncomputable def outputExponent (q : ℝ) (z : ℂ) : ℂ := (q / 2 : ℝ) * (1 + z)

private theorem inputExponent_re (q : ℝ) (z : ℂ) :
    (inputExponent q z).re = q / 2 * (1 - z.re) := by
  simp [inputExponent,Complex.mul_re,Complex.sub_re]

private theorem outputExponent_re (q : ℝ) (z : ℂ) :
    (outputExponent q z).re = q / 2 * (1 + z.re) := by
  simp [outputExponent,Complex.mul_re,Complex.add_re]

private theorem norm_testPower_sq_of_re {x : ℝ} {z : ℂ} {q : ℝ} (hq : 0 < q)
    (hz : z.re = q / 2) : ‖testPower x z‖ ^ 2 = |x| ^ q := by
  rw [norm_testPower_eq_rpow x z (by rw [hz]; positivity), hz]
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (abs_nonneg _)]
  congr 1
  norm_num

set_option maxHeartbeats 1500000 in
/-- The finite weighted Riesz–Thorin estimate used in the paper. -/
theorem rieszThorin_finite : RieszThorinHyp := by
  intro X Y _ _ μ ν hμ hν T A B hA hB h₂ hInf q hq f
  classical
  let H := ∑ x, |f x| ^ q * μ x
  let S := ∑ y, |T f y| ^ q * ν y
  have hq₀ : 0 < q := by linarith
  have hH : 0 ≤ H := Finset.sum_nonneg fun x _ => mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hμ x)
  have hS : 0 ≤ S := Finset.sum_nonneg fun y _ => mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hν y)
  change S ^ (1 / q) ≤ 2 * A ^ (2 / q) * B ^ (1 - 2 / q) * H ^ (1 / q)
  by_cases hzero : S = 0
  · rw [hzero, Real.zero_rpow (by positivity : 1 / q ≠ 0)]
    positivity
  have hS₀ := lt_of_le_of_ne hS (Ne.symm hzero)
  let U := fun (z : ℂ) x => testPower (f x) (inputExponent q z)
  let V := fun (z : ℂ) y => testPower (T f y) (outputExponent q z)
  let F := fun z : ℂ => ∑ y, complexify T (U z) y * V z y * (ν y : ℂ)
  have hpair (z : ℂ) :
      ‖F z‖ ≤ ∑ y, ‖complexify T (U z) y‖ * ‖V z y‖ * ν y := by
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => by
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hν y), le_rfl])
  have hdiffU (x : X) : Differentiable ℂ (fun z => U z x) :=
    (differentiable_testPower _).comp (by unfold inputExponent; fun_prop)
  have hdiffV (y : Y) : Differentiable ℂ (fun z => V z y) :=
    (differentiable_testPower _).comp (by unfold outputExponent; fun_prop)
  have hdiffT (y : Y) : Differentiable ℂ (fun z => complexify T (U z) y) := by
    simp_rw [complexify_matrix]
    fun_prop (discharger := apply hdiffU)
  have hdiff : Differentiable ℂ F := by
    unfold F
    fun_prop (discharger := first | apply hdiffT | apply hdiffV)
  have hbounded : BddAbove ((norm ∘ F) '' Complex.HadamardThreeLines.verticalClosedStrip 0 1) := by
    let P x := max 1 (|f x| ^ q)
    let Q y := max 1 (|T f y| ^ q)
    let K y := ∑ x, |T (fun t => if t = x then (1 : ℝ) else 0) y| * P x
    have hP (x : X) : 0 ≤ P x := zero_le_one.trans (le_max_left _ _)
    have hQ (y : Y) : 0 ≤ Q y := zero_le_one.trans (le_max_left _ _)
    have hK (y : Y) : 0 ≤ K y := Finset.sum_nonneg fun x _ => mul_nonneg (abs_nonneg _) (hP x)
    refine ⟨∑ y, K y * Q y * ν y, ?_⟩
    rintro a ⟨z,hz,rfl⟩
    obtain ⟨hz₀,hz₁⟩ := hz
    have hU (x : X) : ‖U z x‖ ≤ P x := by
      apply norm_testPower_le
      · rw [inputExponent_re]
        exact mul_nonneg (by positivity) (sub_nonneg.mpr hz₁)
      · rw [inputExponent_re]
        have hprod := mul_le_mul_of_nonneg_left (show 1-z.re ≤ 2 by linarith)
          (show 0 ≤ q/2 by positivity)
        linarith
    have hV (y : Y) : ‖V z y‖ ≤ Q y := by
      apply norm_testPower_le
      · rw [outputExponent_re]
        exact mul_nonneg (by positivity) (by linarith)
      · rw [outputExponent_re]
        have hprod := mul_le_mul_of_nonneg_left (show 1+z.re ≤ 2 by linarith)
          (show 0 ≤ q/2 by positivity)
        linarith
    have hT (y : Y) : ‖complexify T (U z) y‖ ≤ K y := by
      rw [complexify_matrix]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hU x) (abs_nonneg _)
    exact (hpair z).trans (Finset.sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_right (mul_le_mul (hT y) (hV y) (norm_nonneg _) (hK y)) (hν y))
  have hleft (z : ℂ) (hz : z.re = 0) : ‖F z‖ ≤ A * Real.sqrt H * Real.sqrt S := by
    have hU (x : X) : ‖U z x‖ ^ 2 = |f x| ^ q :=
      norm_testPower_sq_of_re hq₀ (by simp [inputExponent_re,hz])
    have hV (y : Y) : ‖V z y‖ ^ 2 = |T f y| ^ q :=
      norm_testPower_sq_of_re hq₀ (by simp [outputExponent_re,hz])
    have hT := complexify_L2 T μ ν A h₂ (U z)
    simp only [hU] at hT
    have hc := weighted_cauchy hν (fun y => ‖complexify T (U z) y‖) (fun y => ‖V z y‖)
    simp only [hV] at hc
    refine (hpair z).trans (hc.trans ?_)
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    have heq : Real.sqrt (A ^ 2 * H) = A * Real.sqrt H := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hA]
    exact (Real.sqrt_le_sqrt hT).trans_eq heq
  have hright (z : ℂ) (hz : z.re = 1) : ‖F z‖ ≤ 2 * B * S := by
    have hU (x : X) : ‖U z x‖ ≤ 1 :=
      norm_testPower_re_zero _ _ (by simp [inputExponent_re,hz])
    have hzq : (outputExponent q z).re = q := by rw [outputExponent_re,hz]; ring
    have hV (y : Y) : ‖V z y‖ = |T f y| ^ q := by
      rw [norm_testPower_eq_rpow _ _ (by simpa [hzq] using hq₀),hzq]
    refine (hpair z).trans ?_
    unfold S
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro y _
    by_cases hν₀ : ν y = 0
    · simp [hν₀]
    · have hT := complexify_Linfty T ν B hInf (U z) hU y (lt_of_le_of_ne (hν y) (Ne.symm hν₀))
      rw [← mul_assoc, ← hV]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hT (norm_nonneg _)) (hν y)
  let θ : ℝ := 1 - 2 / q
  have hθ₀ : 0 ≤ θ := sub_nonneg.mpr ((div_le_iff₀ hq₀).2 (by simpa using hq))
  have hθ₁ : θ ≤ 1 := sub_le_self _ (by positivity)
  have hθ : (θ : ℂ) ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1 :=
    show 0 ≤ (θ : ℂ).re ∧ (θ : ℂ).re ≤ 1 from ⟨hθ₀,hθ₁⟩
  have hb₁ : inputExponent q (θ : ℂ) = 1 := by
    unfold inputExponent θ
    push_cast
    field_simp [hq₀.ne']
    ring
  have hb₂ : outputExponent q (θ : ℂ) = ((q - 1 : ℝ) : ℂ) := by
    unfold outputExponent θ
    push_cast
    field_simp [hq₀.ne']
    ring
  have hFθ : F (θ : ℂ) = (S : ℂ) := by
    have hU : U (θ : ℂ) = fun x => (f x : ℂ) := by
      funext x
      simp [U,hb₁,testPower_one]
    unfold F S
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro y _
    rw [hU,complexify_real]
    have htest := testPower_mul_at_real (T f y) (q-1) (by linarith : 0 < q-1+1)
    rw [sub_add_cancel] at htest
    simp only [V,hb₂,Complex.ofReal_mul]
    rw [mul_comm (T f y : ℂ),htest]
  have hinterp := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip₀₁'
    F hθ ⟨hdiff.differentiableOn, hdiff.continuous.continuousOn⟩ hbounded
    (fun z hz => hleft z hz) (fun z hz => hright z hz)
  rw [hFθ,Complex.norm_real,Real.norm_eq_abs, abs_of_nonneg hS, Complex.ofReal_re] at hinterp
  have hθsub : 1 - θ = 2 / q := by dsimp [θ]; ring
  rw [hθsub] at hinterp
  exact abs_pow_sub_mul_factor hS₀ hH hA hB hq hinterp

section Applications

variable {V : Type} [DecidableEq V] (G : WeightedGraph V)

/-- The one-scale assertion of Theorem B. -/
theorem thmB_propP_of_edgeSmoothing {dw κ : ℝ} (hdw : 2 ≤ dw) (hκ₀ : 0 < κ)
    (hκ : κ < dw) (hES : G.EdgeSmoothing (κ / dw)) {p : ℝ}
    (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) :
    PropP G.m G.heatK p (beta p κ dw) :=
  G.thmB_propP hdw hκ₀ hκ hES hp₁ hp₂ rieszThorin_finite

/-- The two-scale assertion of Theorem B. -/
theorem thmB_weakMonotone (hconn : G.Connected) {ε : ℝ≥0} (hLB : G.DiagLB ε)
    {df dw κ p : ℝ} (hSG : G.SubGaussian df dw) (hκ₀ : 0 < κ) (hκ : κ < dw)
    (hwBE : G.WeakBE dw κ) (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) :
    WeakMonotone G.m G.heatK p (beta p κ dw) :=
  G.heat_weakMonotone_beta hconn hLB hSG hSG.2.1 hκ₀ hκ hwBE hp₁ hp₂
    (fun _ => rieszThorin_finite)

end Applications

end WeakMono.WeightedGraph
