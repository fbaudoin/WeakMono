import WeakMono.Basic.BallHeatComparison
import WeakMono.Basic.BakryEmeryMonotonicity

/-!
# Cutoff functions and lower bounds for admissible exponents

Proposition 7.4 and the lower bounds in Theorem 7.5.
-/

open scoped ENNReal NNReal
open MeasureTheory

noncomputable section

namespace WeakMono

namespace WeightedGraph

variable {V : Type} (G : WeightedGraph V)

section BallHeat

variable [DecidableEq V]

/-! ### `α_p^B ≥ 1` (Theorem 7.5, lower half of `eq:critical-ball-bounds`) -/

theorem dist_le_one_of_c_ne_zero {x y : V} (h : G.c x y ≠ 0) : G.dist x y ≤ 1 := by
  by_cases hxy : x = y
  · subst hxy
    rw [G.dist_self']
    norm_num
  · exact ((SimpleGraph.dist_eq_one_iff_adj (G := G.toSimpleGraph)).mpr ⟨hxy, h⟩).le

/-- Tent function `f_R(x) = (1 - d(o,x)/R)_+`. -/
noncomputable def tent (o : V) (R : ℝ) (x : V) : ℝ := max 0 (1 - (G.dist o x : ℝ) / R)

omit [DecidableEq V] in
theorem tent_nonneg (o : V) (R : ℝ) (x : V) : 0 ≤ G.tent o R x := le_max_left _ _

omit [DecidableEq V] in
theorem tent_le_one (o : V) {R : ℝ} (hR : 0 < R) (x : V) : G.tent o R x ≤ 1 := by
  unfold tent
  have : 0 ≤ (G.dist o x : ℝ) / R := div_nonneg (Nat.cast_nonneg _) hR.le
  exact max_le zero_le_one (by linarith)

omit [DecidableEq V] in
theorem tent_eq_zero (o : V) {R : ℝ} (hR : 0 < R) {x : V} (h : R ≤ (G.dist o x : ℝ)) :
    G.tent o R x = 0 := by
  unfold tent
  have : 1 ≤ (G.dist o x : ℝ) / R := (one_le_div hR).mpr h
  exact max_eq_left (by linarith)

omit [DecidableEq V] in
theorem half_le_tent (o : V) {R : ℝ} (hR : 0 < R) {x : V} (h : (G.dist o x : ℝ) ≤ R / 2) :
    1 / 2 ≤ G.tent o R x := by
  unfold tent
  have : (G.dist o x : ℝ) / R ≤ 1 / 2 := by
    rw [div_le_iff₀ hR]
    linarith
  exact le_max_of_le_right (by linarith)

omit [DecidableEq V] in
theorem abs_tent_sub_le (hconn : G.Connected) (o : V) {R : ℝ} (hR : 0 < R) (x y : V) :
    |G.tent o R x - G.tent o R y| ≤ (G.dist x y : ℝ) / R := by
  have h1 : G.dist o y ≤ G.dist o x + G.dist x y := G.dist_triangle hconn o x y
  have h2 : G.dist o x ≤ G.dist o y + G.dist x y := by
    have := G.dist_triangle hconn o y x
    rwa [G.dist_comm' y x] at this
  have h1' : (G.dist o y : ℝ) ≤ G.dist o x + G.dist x y := by exact_mod_cast h1
  have h2' : (G.dist o x : ℝ) ≤ G.dist o y + G.dist x y := by exact_mod_cast h2
  have key : ∀ a b : ℝ, |max 0 (1 - a / R) - max 0 (1 - b / R)| ≤ |b - a| / R := fun a b => by
    calc |max 0 (1 - a / R) - max 0 (1 - b / R)| ≤ |(1 - a / R) - (1 - b / R)| := by
          rw [max_comm 0 (1 - a / R), max_comm 0 (1 - b / R)]
          exact abs_max_sub_max_le_abs _ _ _
      _ = |b - a| / R := by
          rw [show (1 - a / R) - (1 - b / R) = (b - a) / R by ring, abs_div, abs_of_pos hR]
  have hd : |(G.dist o y : ℝ) - G.dist o x| ≤ G.dist x y := by
    rw [abs_le]
    constructor <;> linarith
  calc |G.tent o R x - G.tent o R y| ≤ |(G.dist o y : ℝ) - G.dist o x| / R := key _ _
    _ ≤ (G.dist x y : ℝ) / R := div_le_div_of_nonneg_right hd hR.le

/-- `‖∇_p f_R‖_p^p ≤ 2 R^{-p} V(o,R)`. -/
theorem gradNorm_tent_le (hconn : G.Connected) {p : ℝ} (hp : 0 < p) (o : V) {R : ℝ}
    (hR : 0 < R) :
    G.gradNorm p (G.tent o R) ^ p ≤ ENNReal.ofReal (R ^ (-p)) * (2 * G.Vol o R) := by
  have hpow : G.gradNorm p (G.tent o R) ^ p = ∑' x, ∑' y, (G.c x y : ℝ≥0∞) *
      ENNReal.ofReal |G.tent o R x - G.tent o R y| ^ p := by
    rw [gradNorm, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]
  set ind : V → ℝ≥0∞ := fun z => if (G.dist o z : ℝ) ≤ R then 1 else 0 with hind
  have hpt : ∀ x y, (G.c x y : ℝ≥0∞) * ENNReal.ofReal |G.tent o R x - G.tent o R y| ^ p ≤
      ENNReal.ofReal (R ^ (-p)) * ((G.c x y : ℝ≥0∞) * ind x + (G.c x y : ℝ≥0∞) * ind y) := by
    intro x y
    by_cases hc : G.c x y = 0
    · simp [hc]
    have hd := G.dist_le_one_of_c_ne_zero hc
    have hΔ : |G.tent o R x - G.tent o R y| ≤ 1 / R :=
      calc _ ≤ (G.dist x y : ℝ) / R := G.abs_tent_sub_le hconn o hR x y
        _ ≤ 1 / R := div_le_div_of_nonneg_right (by exact_mod_cast hd) hR.le
    have hΔp : ENNReal.ofReal |G.tent o R x - G.tent o R y| ^ p ≤ ENNReal.ofReal (R ^ (-p)) := by
      rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
      apply ENNReal.ofReal_le_ofReal
      calc |G.tent o R x - G.tent o R y| ^ p ≤ (1 / R) ^ p :=
            Real.rpow_le_rpow (abs_nonneg _) hΔ hp.le
        _ = R ^ (-p) := by rw [one_div, Real.inv_rpow hR.le, Real.rpow_neg hR.le]
    have hbase : (G.c x y : ℝ≥0∞) * ENNReal.ofReal |G.tent o R x - G.tent o R y| ^ p ≤
        ENNReal.ofReal (R ^ (-p)) * (G.c x y : ℝ≥0∞) := by
      rw [mul_comm (ENNReal.ofReal (R ^ (-p)))]
      exact mul_le_mul_of_nonneg_left hΔp (zero_le)
    by_cases hx : (G.dist o x : ℝ) ≤ R
    · have h1 : ind x = 1 := by simp [hind, hx]
      refine hbase.trans (mul_le_mul_of_nonneg_left ?_ (zero_le))
      rw [h1, mul_one]
      exact le_self_add
    by_cases hy : (G.dist o y : ℝ) ≤ R
    · have h1 : ind y = 1 := by simp [hind, hy]
      refine hbase.trans (mul_le_mul_of_nonneg_left ?_ (zero_le))
      rw [h1, mul_one]
      exact le_add_self
    push Not at hx hy
    rw [G.tent_eq_zero o hR hx.le, G.tent_eq_zero o hR hy.le, sub_self, abs_zero,
      ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hp, mul_zero]
    exact zero_le
  have hsum1 : ∑' x, ∑' y, (G.c x y : ℝ≥0∞) * ind x = G.Vol o R := by
    rw [G.Vol_eq_tsum]
    refine tsum_congr fun x => ?_
    rw [ENNReal.tsum_mul_right, ← G.m_eq_tsum]
    simp only [hind]
    split_ifs <;> simp
  have hsum2 : ∑' x, ∑' y, (G.c x y : ℝ≥0∞) * ind y = G.Vol o R := by
    rw [tsum_comm, ← hsum1]
    exact tsum_congr fun y => tsum_congr fun x => by rw [G.symm x y]
  rw [hpow]
  calc ∑' x, ∑' y, (G.c x y : ℝ≥0∞) * ENNReal.ofReal |G.tent o R x - G.tent o R y| ^ p
      ≤ ∑' x, ∑' y, ENNReal.ofReal (R ^ (-p)) *
          ((G.c x y : ℝ≥0∞) * ind x + (G.c x y : ℝ≥0∞) * ind y) :=
        tsum_le_tsum fun x => tsum_le_tsum fun y => hpt x y
    _ = ENNReal.ofReal (R ^ (-p)) * (2 * G.Vol o R) := by
        simp_rw [ENNReal.tsum_mul_left, tsum_add, hsum1, hsum2, two_mul]

omit [DecidableEq V] in
theorem memEllp_tent {df : ℝ} (hV : G.VolGrowth df) {p : ℝ} (hp : 0 < p) (o : V) {R : ℝ}
    (hR : 1 ≤ R) : MemEllp G.m p (G.tent o R) := by
  obtain ⟨cV, CV, hcV, hVol⟩ := hV
  have hR0 : 0 < R := by linarith
  unfold MemEllp ellpNorm
  apply ENNReal.rpow_lt_top_of_nonneg (one_div_pos.mpr hp).le
  refine ne_top_of_le_ne_top (ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top) (hVol o R hR).2) ?_
  rw [G.Vol_eq_tsum]
  refine tsum_le_tsum fun x => ?_
  by_cases hx : (G.dist o x : ℝ) ≤ R
  · rw [ite_eq_left hx]
    have h1 : ENNReal.ofReal |G.tent o R x| ^ p ≤ 1 := by
      apply ENNReal.rpow_le_one _ hp.le
      rw [ENNReal.ofReal_le_one, abs_of_nonneg (G.tent_nonneg o R x)]
      exact G.tent_le_one o hR0 x
    calc ENNReal.ofReal |G.tent o R x| ^ p * (G.m x : ℝ≥0∞) ≤ 1 * (G.m x : ℝ≥0∞) :=
          mul_le_mul_of_nonneg_right h1 (zero_le)
      _ = _ := one_mul _
  · push Not at hx
    rw [ite_eq_right (not_le.mpr hx), G.tent_eq_zero o hR0 hx.le, abs_zero, ENNReal.ofReal_zero,
      ENNReal.zero_rpow_of_pos hp, zero_mul]

omit [DecidableEq V] in
/-- `ℬ_{p,AR}(f_R)^p ≥ (2·2^p)^{-1} V(o,R/2)` under (V_{d_f}). -/
theorem Bfun_tent_lower {df : ℝ} (hdf : 0 < df) (hV : G.VolGrowth df) {p : ℝ} (hp : 0 < p) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (o : V) (R : ℝ), 2 ≤ R →
      (2 * ENNReal.ofReal (2 ^ p))⁻¹ * G.Vol o (R / 2) ≤ G.Bfun p (A * R) (G.tent o R) ^ p := by
  obtain ⟨cV, CV, hcV, hVol⟩ := hV
  have hcV' : (0 : ℝ) < cV := by exact_mod_cast hcV
  set A : ℝ := max 1 ((2 * (CV : ℝ) / cV) ^ (1 / df)) with hA
  have hA1 : 1 ≤ A := le_max_left _ _
  have hA0 : 0 < A := by linarith
  have hAdf : 2 * (CV : ℝ) ≤ cV * A ^ df := by
    have h1 : (2 * (CV : ℝ) / cV) ≤ A ^ df := by
      calc 2 * (CV : ℝ) / cV = ((2 * (CV : ℝ) / cV) ^ (1 / df)) ^ df := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hdf.ne', Real.rpow_one]
        _ ≤ A ^ df := Real.rpow_le_rpow (by positivity) (le_max_right _ _) hdf.le
    rw [div_le_iff₀ hcV'] at h1
    linarith
  refine ⟨A, hA1, fun o R hR => ?_⟩
  have hR0 : 0 < R := by linarith
  have hAR1 : 1 ≤ A * R := by nlinarith
  set K : ℝ≥0∞ := ENNReal.ofReal (2 ^ p) with hK
  have hK0 : K ≠ 0 := by
    rw [hK]
    exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hKt : K ≠ ⊤ := ENNReal.ofReal_ne_top
  have hVoR : ∀ x, 2 * G.Vol o R ≤ G.Vol x (A * R) := by
    intro x
    have h1 := (hVol o R (by linarith)).2
    have h2 := (hVol x (A * R) hAR1).1
    calc 2 * G.Vol o R ≤ 2 * ((CV : ℝ≥0∞) * ENNReal.ofReal (R ^ df)) := by gcongr
      _ = ENNReal.ofReal (2 * (CV : ℝ) * R ^ df) := by
          rw [ENNReal.ofReal_mul (p := 2 * (CV : ℝ)) (by positivity),
            ENNReal.ofReal_mul (p := 2) (by norm_num), ENNReal.ofReal_ofNat,
            ENNReal.ofReal_coe_nnreal]
          ring
      _ ≤ ENNReal.ofReal ((cV : ℝ) * (A * R) ^ df) := by
          apply ENNReal.ofReal_le_ofReal
          rw [Real.mul_rpow hA0.le hR0.le, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right hAdf (by positivity)
      _ = (cV : ℝ≥0∞) * ENNReal.ofReal ((A * R) ^ df) := by
          rw [ENNReal.ofReal_mul (p := (cV : ℝ)) (by positivity), ENNReal.ofReal_coe_nnreal]
      _ ≤ G.Vol x (A * R) := h2
  have hS : ∀ x, (G.dist o x : ℝ) ≤ R / 2 →
      (2 * K)⁻¹ * (G.m x : ℝ≥0∞) ≤ (G.m x : ℝ≥0∞) / G.Vol x (A * R) *
        ∑' y, (if (G.dist x y : ℝ) ≤ A * R then
          ENNReal.ofReal |G.tent o R x - G.tent o R y| ^ p * (G.m y : ℝ≥0∞) else 0) := by
    intro x hx
    set S := ∑' y, (if (G.dist x y : ℝ) ≤ A * R then
      ENNReal.ofReal |G.tent o R x - G.tent o R y| ^ p * (G.m y : ℝ≥0∞) else 0) with hSdef
    set W := G.Vol x (A * R) with hW
    have hW0 : W ≠ 0 := by
      have h2 := (hVol x (A * R) hAR1).1
      have : 0 < (cV : ℝ≥0∞) * ENNReal.ofReal ((A * R) ^ df) :=
        ENNReal.mul_pos (by exact_mod_cast hcV.ne') (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      exact (lt_of_lt_of_le this h2).ne'
    have hWt : W ≠ ⊤ := ne_top_of_le_ne_top
      (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top) (hVol x (A * R) hAR1).2
    have hsplit : W ≤ G.Vol o R + K * S := by
      rw [hW, G.Vol_eq_tsum, G.Vol_eq_tsum, hSdef, ← ENNReal.tsum_mul_left, ← tsum_add]
      refine tsum_le_tsum fun y => ?_
      by_cases hxy : (G.dist x y : ℝ) ≤ A * R
      · rw [ite_eq_left hxy, ite_eq_left hxy]
        by_cases hoy : (G.dist o y : ℝ) ≤ R
        · rw [ite_eq_left hoy]
          exact le_self_add
        · rw [ite_eq_right hoy, zero_add]
          push Not at hoy
          have hty : G.tent o R y = 0 := G.tent_eq_zero o hR0 hoy.le
          have htx := G.half_le_tent o hR0 hx
          have hge : ENNReal.ofReal (1 / 2) ^ p ≤
              ENNReal.ofReal |G.tent o R x - G.tent o R y| ^ p := by
            apply ENNReal.rpow_le_rpow _ hp.le
            apply ENNReal.ofReal_le_ofReal
            rw [hty, sub_zero, abs_of_nonneg (G.tent_nonneg o R x)]
            exact htx
          have hKh : K * ENNReal.ofReal (1 / 2) ^ p = 1 := by
            rw [hK, ENNReal.ofReal_rpow_of_nonneg (by norm_num) hp.le,
              ← ENNReal.ofReal_mul (p := 2 ^ p) (by positivity),
              ← Real.mul_rpow (x := 2) (y := 1 / 2) (by norm_num) (by norm_num)]
            norm_num
          calc (G.m y : ℝ≥0∞) = K * ENNReal.ofReal (1 / 2) ^ p * G.m y := by rw [hKh, one_mul]
            _ ≤ K * (ENNReal.ofReal |G.tent o R x - G.tent o R y| ^ p * G.m y) := by
                rw [mul_assoc]
                gcongr
      · rw [ite_eq_right hxy, ite_eq_right hxy, mul_zero]
        exact zero_le
    have h2W : W + W ≤ W + 2 * K * S := by
      calc W + W = 2 * W := (two_mul W).symm
        _ ≤ 2 * (G.Vol o R + K * S) := by gcongr
        _ = 2 * G.Vol o R + 2 * K * S := by ring
        _ ≤ W + 2 * K * S := by
            gcongr ?_ + _
            exact hVoR x
    have hWS : W ≤ 2 * K * S := (ENNReal.add_le_add_iff_left hWt).mp h2W
    have h2K0 : 2 * K ≠ 0 := mul_ne_zero two_ne_zero hK0
    have h2Kt : 2 * K ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) hKt
    have hSlow : (2 * K)⁻¹ * W ≤ S := by
      calc (2 * K)⁻¹ * W ≤ (2 * K)⁻¹ * (2 * K * S) := by gcongr
        _ = S := by rw [← mul_assoc, ENNReal.inv_mul_cancel h2K0 h2Kt, one_mul]
    have e : (G.m x : ℝ≥0∞) / W * ((2 * K)⁻¹ * W) = (2 * K)⁻¹ * G.m x := by
      rw [div_eq_mul_inv]
      calc (G.m x : ℝ≥0∞) * W⁻¹ * ((2 * K)⁻¹ * W) = (2 * K)⁻¹ * G.m x * (W⁻¹ * W) := by ring
        _ = _ := by rw [ENNReal.inv_mul_cancel hW0 hWt, mul_one]
    calc (2 * K)⁻¹ * (G.m x : ℝ≥0∞) = G.m x / W * ((2 * K)⁻¹ * W) := e.symm
      _ ≤ G.m x / W * S := by gcongr
  rw [G.Bfun_rpow p (A * R) hp, G.Vol_eq_tsum, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun x => ?_
  by_cases hx : (G.dist o x : ℝ) ≤ R / 2
  · rw [ite_eq_left hx]
    exact hS x hx
  · rw [ite_eq_right hx, mul_zero]
    exact zero_le

/-- Theorem 7.5, lower half of `eq:critical-ball-bounds`: under (V_{d_f}),
every admissible exponent of the ball averaged functionals satisfies `α ≥ 1`. -/
theorem one_le_of_ballAdmissible [Nonempty V] (hconn : G.Connected) {df : ℝ} (hdf : 0 < df)
    (hV : G.VolGrowth df) {p α : ℝ} (hp : 1 ≤ p) (hA : G.BallAdmissible p α) : 1 ≤ α := by
  have hp0 : 0 < p := by linarith
  obtain ⟨A, hA1, hlow⟩ := G.Bfun_tent_lower hdf hV hp0
  have hV' := hV
  obtain ⟨cV, CV, hcV, hVol⟩ := hV
  obtain ⟨C, hC⟩ := hA
  obtain ⟨o⟩ := ‹Nonempty V›
  have hcV' : (0 : ℝ) < cV := by exact_mod_cast hcV
  have hA0 : 0 < A := by linarith
  by_contra hα
  push Not at hα
  set Kr : ℝ := 2 * 2 ^ p with hKr
  have hKr0 : 0 < Kr := by positivity
  have key : ∀ R : ℝ, 2 ≤ R → (cV : ℝ) * (R / 2) ^ df / Kr ≤
      ((C : ℝ) * (A * R) ^ α) ^ p * (R ^ (-p) * (2 * ((CV : ℝ) * R ^ df))) := by
    intro R hR
    have hR0 : 0 < R := by linarith
    have hAR0 : 0 ≤ A * R := by positivity
    have hARα : 0 ≤ (A * R) ^ α := Real.rpow_nonneg hAR0 _
    have hCx : 0 ≤ (C : ℝ) * (A * R) ^ α := mul_nonneg C.2 hARα
    have hmem : MemEllp G.m p (G.tent o R) := G.memEllp_tent hV' hp0 o (by linarith)
    have hB := hC (G.tent o R) hmem (A * R) (by nlinarith)
    have hBp := ENNReal.rpow_le_rpow hB hp0.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le] at hBp
    have hg := G.gradNorm_tent_le hconn hp0 o hR0
    have hl := hlow o R hR
    have hv1 := (hVol o (R / 2) (by linarith)).1
    have hv2 := (hVol o R (by linarith)).2
    have chain : ENNReal.ofReal ((cV : ℝ) * (R / 2) ^ df / Kr) ≤
        ENNReal.ofReal (((C : ℝ) * (A * R) ^ α) ^ p * (R ^ (-p) * (2 * ((CV : ℝ) * R ^ df)))) := by
      calc ENNReal.ofReal ((cV : ℝ) * (R / 2) ^ df / Kr)
          = (2 * ENNReal.ofReal (2 ^ p))⁻¹ * ((cV : ℝ≥0∞) * ENNReal.ofReal ((R / 2) ^ df)) := by
            rw [ENNReal.ofReal_div_of_pos hKr0, hKr, ENNReal.ofReal_mul (p := 2) (by norm_num),
              ENNReal.ofReal_ofNat, ENNReal.ofReal_mul (p := (cV : ℝ)) (by positivity),
              ENNReal.ofReal_coe_nnreal, ENNReal.div_eq_inv_mul]
        _ ≤ (2 * ENNReal.ofReal (2 ^ p))⁻¹ * G.Vol o (R / 2) := by gcongr
        _ ≤ G.Bfun p (A * R) (G.tent o R) ^ p := hl
        _ ≤ ((C : ℝ≥0∞) * ENNReal.ofReal ((A * R) ^ α)) ^ p * G.gradNorm p (G.tent o R) ^ p := hBp
        _ ≤ ((C : ℝ≥0∞) * ENNReal.ofReal ((A * R) ^ α)) ^ p *
              (ENNReal.ofReal (R ^ (-p)) * (2 * G.Vol o R)) := by gcongr
        _ ≤ ((C : ℝ≥0∞) * ENNReal.ofReal ((A * R) ^ α)) ^ p *
              (ENNReal.ofReal (R ^ (-p)) * (2 * ((CV : ℝ≥0∞) * ENNReal.ofReal (R ^ df)))) := by
            gcongr
        _ = ENNReal.ofReal (((C : ℝ) * (A * R) ^ α) ^ p *
              (R ^ (-p) * (2 * ((CV : ℝ) * R ^ df)))) := by
            rw [ENNReal.ofReal_mul (p := ((C : ℝ) * (A * R) ^ α) ^ p) (Real.rpow_nonneg hCx _),
              ENNReal.ofReal_mul (p := R ^ (-p)) (Real.rpow_nonneg hR0.le _),
              ENNReal.ofReal_mul (p := 2) (by norm_num),
              ENNReal.ofReal_mul (p := (CV : ℝ)) (by positivity),
              ← ENNReal.ofReal_rpow_of_nonneg hCx hp0.le,
              ENNReal.ofReal_mul (p := (C : ℝ)) (by positivity),
              ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_ofNat]
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp chain
  set c₁ : ℝ := (cV : ℝ) / (2 ^ df * Kr) with hc₁
  set c₂ : ℝ := 2 * (C : ℝ) ^ p * A ^ (α * p) * CV with hc₂
  have hc₁0 : 0 < c₁ := by positivity
  have hy : 0 < p - α * p := by nlinarith
  have key' : ∀ R : ℝ, 2 ≤ R → c₁ ≤ c₂ * R ^ (-(p - α * p)) := by
    intro R hR
    have hR0 : 0 < R := by linarith
    have h := key R hR
    have h2df : (2 : ℝ) ^ df ≠ 0 := by positivity
    have hKr' : Kr ≠ 0 := hKr0.ne'
    have eL : (cV : ℝ) * (R / 2) ^ df / Kr = c₁ * R ^ df := by
      rw [hc₁, Real.div_rpow hR0.le (by norm_num : (0 : ℝ) ≤ 2)]
      field_simp
    have eR : ((C : ℝ) * (A * R) ^ α) ^ p * (R ^ (-p) * (2 * ((CV : ℝ) * R ^ df))) =
        c₂ * R ^ (-(p - α * p)) * R ^ df := by
      rw [Real.mul_rpow (NNReal.coe_nonneg C) (Real.rpow_nonneg (by positivity) _),
        ← Real.rpow_mul (by positivity),
        Real.mul_rpow hA0.le hR0.le, show -(p - α * p) = α * p + -p by ring,
        Real.rpow_add hR0, hc₂]
      ring
    rw [eL, eR] at h
    exact le_of_mul_le_mul_right h (Real.rpow_pos_of_pos hR0 _)
  have ht := (tendsto_rpow_neg_atTop hy).const_mul c₂
  rw [mul_zero] at ht
  obtain ⟨R, hR2, hRlt⟩ := ((Filter.eventually_ge_atTop (2 : ℝ)).and
    (ht.eventually (gt_mem_nhds hc₁0))).exists
  linarith [key' R hR2]

/-! ### Proposition 7.4, converse half: cutoff functions bound `α_p^B` from below -/

/-- If `f` is supported in `S` and `V(x,r) ≥ 2 m(S)` for all `x`, then
`ℬ_{p,r}(f)^p ≥ ‖f‖_p^p / 2`. -/
theorem Bfun_lower_of_support {p r : ℝ} (hp : 0 < p) (f : V → ℝ) (S : Finset V)
    (hS : ∀ x, f x ≠ 0 → x ∈ S) (hVol : ∀ x, 2 * ∑ y ∈ S, (G.m y : ℝ≥0∞) ≤ G.Vol x r)
    (hVt : ∀ x, G.Vol x r ≠ ⊤) :
    2⁻¹ * ∑ x ∈ S, ENNReal.ofReal |f x| ^ p * (G.m x : ℝ≥0∞) ≤ G.Bfun p r f ^ p := by
  rw [G.Bfun_rpow p r hp, Finset.mul_sum]
  refine le_trans ?_ (sum_le_tsum S)
  refine Finset.sum_le_sum fun x hx => ?_
  set W := G.Vol x r with hW
  set W' := ∑' y, (if (G.dist x y : ℝ) ≤ r ∧ y ∉ S then (G.m y : ℝ≥0∞) else 0) with hW'
  have hsplit : W ≤ ∑ y ∈ S, (G.m y : ℝ≥0∞) + W' := by
    rw [hW, G.Vol_eq_tsum, hW']
    calc ∑' y, (if (G.dist x y : ℝ) ≤ r then (G.m y : ℝ≥0∞) else 0)
        ≤ ∑' y, ((if y ∈ S then (G.m y : ℝ≥0∞) else 0) +
            (if (G.dist x y : ℝ) ≤ r ∧ y ∉ S then (G.m y : ℝ≥0∞) else 0)) :=
          tsum_le_tsum fun y => by
            by_cases h1 : (G.dist x y : ℝ) ≤ r <;> by_cases h2 : y ∈ S <;> simp [h1, h2]
      _ = ∑ y ∈ S, (G.m y : ℝ≥0∞) + W' := by
          rw [tsum_add, tsum_eq_sum (s := S) (fun y hy => by simp [hy])]
          congr 1
          exact Finset.sum_congr rfl fun y hy => by simp [hy]
  have hW0 : W ≠ 0 := by
    intro h0
    have := hVol x
    rw [← hW, h0, nonpos_iff_eq_zero, mul_eq_zero] at this
    rcases this with h | h
    · exact two_ne_zero h
    · have hpos : (G.m x : ℝ≥0∞) ≠ 0 := by exact_mod_cast (G.m_pos x).ne'
      exact hpos (Finset.sum_eq_zero_iff.mp h x hx)
  have hWt : W ≠ ⊤ := hVt x
  have hW2 : W ≤ 2 * W' := by
    have h1 : W + W ≤ W + 2 * W' := by
      calc W + W = 2 * W := (two_mul W).symm
        _ ≤ 2 * (∑ y ∈ S, (G.m y : ℝ≥0∞) + W') := by gcongr
        _ = 2 * ∑ y ∈ S, (G.m y : ℝ≥0∞) + 2 * W' := by ring
        _ ≤ W + 2 * W' := by
            gcongr ?_ + _
            exact hVol x
    exact (ENNReal.add_le_add_iff_left hWt).mp h1
  have hinner : ENNReal.ofReal |f x| ^ p * W' ≤ ∑' y, (if (G.dist x y : ℝ) ≤ r then
      ENNReal.ofReal |f x - f y| ^ p * (G.m y : ℝ≥0∞) else 0) := by
    rw [hW', ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun y => ?_
    by_cases h : (G.dist x y : ℝ) ≤ r ∧ y ∉ S
    · rw [ite_eq_left h, ite_eq_left h.1]
      have hfy : f y = 0 := by
        by_contra h'
        exact h.2 (hS y h')
      rw [hfy, sub_zero]
    · rw [ite_eq_right h, mul_zero]
      exact zero_le
  calc 2⁻¹ * (ENNReal.ofReal |f x| ^ p * (G.m x : ℝ≥0∞))
      = (G.m x : ℝ≥0∞) / W * (ENNReal.ofReal |f x| ^ p * (2⁻¹ * W)) := by
        rw [div_eq_mul_inv]
        calc 2⁻¹ * (ENNReal.ofReal |f x| ^ p * (G.m x : ℝ≥0∞))
            = 2⁻¹ * (ENNReal.ofReal |f x| ^ p * (G.m x : ℝ≥0∞)) * (W⁻¹ * W) := by
              rw [ENNReal.inv_mul_cancel hW0 hWt, mul_one]
          _ = _ := by ring
    _ ≤ (G.m x : ℝ≥0∞) / W * (ENNReal.ofReal |f x| ^ p * W') := by
        gcongr
        calc 2⁻¹ * W ≤ 2⁻¹ * (2 * W') := by gcongr
          _ = W' := by rw [← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top,
              one_mul]
    _ ≤ _ := by gcongr

/-- Proposition 7.4, converse half: under (V_{d_f}), if for arbitrarily large `R`
there are finitely supported `f` with `m(supp f) ≤ C R^{d_f}`, `‖f‖_p^p ≥ c R^{d_f}` and
`‖∇_p f‖_p ≤ C R^{d_f/p - σ}`, then every ball-admissible exponent satisfies `α ≥ σ`. -/
theorem le_of_ballAdmissible_of_cutoffs {df : ℝ} (hdf : 0 < df) (hV : G.VolGrowth df)
    {p σ α : ℝ} (hp : 1 ≤ p) (hA : G.BallAdmissible p α) {c Cc : ℝ} (hc : 0 < c) (hCc : 0 < Cc)
    (hcut : ∀ K : ℝ, ∃ R : ℝ, K ≤ R ∧ 1 ≤ R ∧ ∃ (f : V → ℝ) (S : Finset V),
      (∀ x, f x ≠ 0 → x ∈ S) ∧ ∑ x ∈ S, (G.m x : ℝ) ≤ Cc * R ^ df ∧
      c * R ^ df ≤ ∑ x ∈ S, |f x| ^ p * (G.m x : ℝ) ∧
      G.gradNorm p f ≤ ENNReal.ofReal (Cc * R ^ (df / p - σ))) :
    σ ≤ α := by
  have hp0 : 0 < p := by linarith
  obtain ⟨cV, CV, hcV, hVol⟩ := hV
  have hcV' : (0 : ℝ) < cV := by exact_mod_cast hcV
  obtain ⟨CA, hCA⟩ := hA
  set D : ℝ := max 1 ((2 * Cc / cV) ^ (1 / df)) with hD
  have hD1 : 1 ≤ D := le_max_left _ _
  have hD0 : 0 < D := by linarith
  have hDdf : 2 * Cc ≤ cV * D ^ df := by
    have h1 : 2 * Cc / cV ≤ D ^ df := by
      calc 2 * Cc / cV = ((2 * Cc / cV) ^ (1 / df)) ^ df := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hdf.ne', Real.rpow_one]
        _ ≤ D ^ df := Real.rpow_le_rpow (by positivity) (le_max_right _ _) hdf.le
    rw [div_le_iff₀ hcV'] at h1
    linarith
  by_contra hlt
  push Not at hlt
  set e := p * (σ - α) with he
  have he0 : 0 < e := by rw [he]; nlinarith
  set K : ℝ := 2 * (CA : ℝ) ^ p * D ^ (α * p) * Cc ^ p / c with hK
  have hK0 : 0 ≤ K := by positivity
  obtain ⟨R, hRK, hR1, f, S, hS, hSm, hfp, hgrad⟩ := hcut ((K + 1) ^ (1 / e))
  have hR0 : 0 < R := by linarith
  have hDR1 : 1 ≤ D * R := by nlinarith
  -- volume condition
  have hVolS : ∀ x, 2 * ∑ y ∈ S, (G.m y : ℝ≥0∞) ≤ G.Vol x (D * R) := by
    intro x
    have h2 := (hVol x (D * R) hDR1).1
    have eS : ∑ y ∈ S, (G.m y : ℝ≥0∞) = ENNReal.ofReal (∑ y ∈ S, (G.m y : ℝ)) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
      simp_rw [ENNReal.ofReal_coe_nnreal]
    refine le_trans ?_ h2
    rw [eS, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (p := 2) (by norm_num),
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [Real.mul_rpow hD0.le hR0.le, ← mul_assoc]
    calc 2 * ∑ y ∈ S, (G.m y : ℝ) ≤ 2 * (Cc * R ^ df) := by linarith
      _ = 2 * Cc * R ^ df := by ring
      _ ≤ (cV : ℝ) * D ^ df * R ^ df := mul_le_mul_of_nonneg_right hDdf (by positivity)
  have hVt : ∀ x, G.Vol x (D * R) ≠ ⊤ := fun x =>
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top)
      (hVol x (D * R) hDR1).2
  have hlow := G.Bfun_lower_of_support hp0 f S hS hVolS hVt
  have hmem : MemEllp G.m p f := by
    unfold MemEllp ellpNorm
    apply ENNReal.rpow_lt_top_of_nonneg (one_div_pos.mpr hp0).le
    rw [tsum_eq_sum (s := S) (fun x hx => by
      have : f x = 0 := by
        by_contra h
        exact hx (hS x h)
      simp [this, ENNReal.zero_rpow_of_pos hp0])]
    exact (ENNReal.sum_lt_top.mpr fun x _ => ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg hp0.le ENNReal.ofReal_ne_top) ENNReal.coe_lt_top).ne
  have hup := ENNReal.rpow_le_rpow (hCA f hmem (D * R) hDR1) hp0.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le] at hup
  have hgp := ENNReal.rpow_le_rpow hgrad hp0.le
  have hDRα : 0 ≤ (D * R) ^ α := Real.rpow_nonneg (by positivity) _
  have chain : ENNReal.ofReal (2⁻¹ * (c * R ^ df)) ≤
      ENNReal.ofReal (((CA : ℝ) * (D * R) ^ α) ^ p * (Cc * R ^ (df / p - σ)) ^ p) := by
    calc ENNReal.ofReal (2⁻¹ * (c * R ^ df))
        ≤ ENNReal.ofReal (2⁻¹ * ∑ x ∈ S, |f x| ^ p * (G.m x : ℝ)) :=
          ENNReal.ofReal_le_ofReal (by linarith)
      _ = 2⁻¹ * ∑ x ∈ S, ENNReal.ofReal |f x| ^ p * (G.m x : ℝ≥0∞) := by
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_inv_of_pos two_pos,
            ENNReal.ofReal_ofNat, ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
          congr 1
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) _), ENNReal.ofReal_coe_nnreal,
            ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
      _ ≤ G.Bfun p (D * R) f ^ p := hlow
      _ ≤ ((CA : ℝ≥0∞) * ENNReal.ofReal ((D * R) ^ α)) ^ p * G.gradNorm p f ^ p := hup
      _ ≤ ((CA : ℝ≥0∞) * ENNReal.ofReal ((D * R) ^ α)) ^ p *
            ENNReal.ofReal (Cc * R ^ (df / p - σ)) ^ p := by gcongr
      _ = _ := by
          rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg CA),
            ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (NNReal.coe_nonneg CA) hDRα) hp0.le,
            ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le,
            ← ENNReal.ofReal_mul (Real.rpow_nonneg (mul_nonneg (NNReal.coe_nonneg CA) hDRα) _)]
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp chain
  -- simplify the right-hand side
  have eR : ((CA : ℝ) * (D * R) ^ α) ^ p * (Cc * R ^ (df / p - σ)) ^ p =
      (CA : ℝ) ^ p * D ^ (α * p) * Cc ^ p * (R ^ df * R ^ (-e)) := by
    rw [Real.mul_rpow (NNReal.coe_nonneg CA) hDRα, ← Real.rpow_mul (by positivity),
      Real.mul_rpow hD0.le hR0.le, Real.mul_rpow hCc.le (Real.rpow_nonneg hR0.le _),
      ← Real.rpow_mul hR0.le]
    have hexp : R ^ (α * p) * R ^ ((df / p - σ) * p) = R ^ df * R ^ (-e) := by
      rw [← Real.rpow_add hR0, ← Real.rpow_add hR0]
      congr 1
      rw [he]
      field_simp
      ring
    calc (CA : ℝ) ^ p * (D ^ (α * p) * R ^ (α * p)) * (Cc ^ p * R ^ ((df / p - σ) * p))
        = (CA : ℝ) ^ p * D ^ (α * p) * Cc ^ p * (R ^ (α * p) * R ^ ((df / p - σ) * p)) := by ring
      _ = _ := by rw [hexp]
  rw [eR] at hreal
  have hRdf : 0 < R ^ df := Real.rpow_pos_of_pos hR0 _
  have h3 : c / 2 ≤ (CA : ℝ) ^ p * D ^ (α * p) * Cc ^ p * R ^ (-e) := by
    have : 2⁻¹ * (c * R ^ df) = (c / 2) * R ^ df := by ring
    rw [this] at hreal
    have h4 : (c / 2) * R ^ df ≤ ((CA : ℝ) ^ p * D ^ (α * p) * Cc ^ p * R ^ (-e)) * R ^ df := by
      linarith [hreal]
    exact le_of_mul_le_mul_right h4 hRdf
  have hRe : K + 1 ≤ R ^ e := by
    calc K + 1 = ((K + 1) ^ (1 / e)) ^ e := by
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel he0.ne', Real.rpow_one]
      _ ≤ R ^ e := Real.rpow_le_rpow (by positivity) hRK he0.le
  have hRe' : R ^ (-e) = (R ^ e)⁻¹ := Real.rpow_neg hR0.le _
  rw [hRe'] at h3
  have hpos : 0 < R ^ e := by linarith
  have h5 : c / 2 * R ^ e ≤ (CA : ℝ) ^ p * D ^ (α * p) * Cc ^ p := by
    calc c / 2 * R ^ e ≤ (CA : ℝ) ^ p * D ^ (α * p) * Cc ^ p * (R ^ e)⁻¹ * R ^ e :=
          mul_le_mul_of_nonneg_right h3 hpos.le
      _ = (CA : ℝ) ^ p * D ^ (α * p) * Cc ^ p := by
          rw [mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one]
  have hK' : (CA : ℝ) ^ p * D ^ (α * p) * Cc ^ p = K * c / 2 := by
    rw [hK]
    field_simp
  rw [hK'] at h5
  nlinarith

/-- Theorem 7.5: under (LB) and (SG(d_f,d_w)), every admissible exponent
`α ≥ 0` of the heat kernel functionals satisfies `α ≥ 1/d_w`. -/
theorem inv_dw_le_of_propP [Nonempty V] (hconn : G.Connected) {ε : ℝ≥0} (hLB : G.DiagLB ε)
    {df dw : ℝ} (hSG : G.SubGaussian df dw) {p α : ℝ} (hp : 1 ≤ p) (hα : 0 ≤ α)
    (hP : PropP G.m G.heatK p α) : 1 / dw ≤ α := by
  have hdw0 : 0 < dw := by linarith [hSG.2.1]
  have hB := (G.critical_comparison hconn hLB hSG hp hα).mp hP
  have h1 := G.one_le_of_ballAdmissible hconn hSG.1 (G.volGrowth_of_SG hLB hSG) hp hB
  rw [div_le_iff₀ hdw0]
  linarith

/-! ### Heat semigroup cutoffs and the lower bounds in Theorem 7.5 -/

omit [DecidableEq V] in
theorem Pn_affine (k : ℕ) (g : V → ℝ) (a c : ℝ) (x : V) :
    G.Pn k (fun z => a * g z + c) x = a * G.Pn k g x + c := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [Pn]
    rw [Finset.sum_congr rfl (fun z _ => by rw [ih z])]
    calc ∑ z ∈ G.nbr x, (G.trans x z : ℝ) * (a * G.Pn k g z + c)
        = a * ∑ z ∈ G.nbr x, (G.trans x z : ℝ) * G.Pn k g z +
            c * ∑ z ∈ G.nbr x, (G.trans x z : ℝ) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun z _ => by ring
      _ = _ := by rw [G.sum_trans_nbr, mul_one]

omit [DecidableEq V] in
theorem Pn_sub_const (k : ℕ) (g : V → ℝ) (c : ℝ) (x : V) :
    G.Pn k (fun z => g z - c) x = G.Pn k g x - c := by
  have e : (fun z => g z - c) = fun z => 1 * g z + -c := by funext z; ring
  rw [e, G.Pn_affine]
  ring

omit [DecidableEq V] in
theorem Pn_const_sub (k : ℕ) (g : V → ℝ) (c : ℝ) (x : V) :
    G.Pn k (fun z => c - g z) x = c - G.Pn k g x := by
  have e : (fun z => c - g z) = fun z => -1 * g z + c := by funext z; ring
  rw [e, G.Pn_affine]
  ring

/-- Sharpness from cutoff functions (the argument of the Vicsek example, Section 8.3):
under (LB) and (SG_{d_f,d_w}), if cutoff functions as in Proposition 7.4 exist with
`σ = σ_p = 1 + (d_f - 1)/p`, then `α_p^H = σ_p/d_w`, attained, with (WM_{p,σ_p/d_w}). -/
theorem critical_of_cutoffs [Nonempty V] (hconn : G.Connected) {ε : ℝ≥0} (hLB : G.DiagLB ε)
    {df dw : ℝ} (hSG : G.SubGaussian df dw) {p : ℝ} (hp : 1 ≤ p) {c Cc : ℝ} (hc : 0 < c)
    (hCc : 0 < Cc)
    (hcut : ∀ K : ℝ, ∃ R : ℝ, K ≤ R ∧ 1 ≤ R ∧ ∃ (f : V → ℝ) (S : Finset V),
      (∀ x, f x ≠ 0 → x ∈ S) ∧ ∑ x ∈ S, (G.m x : ℝ) ≤ Cc * R ^ df ∧
      c * R ^ df ≤ ∑ x ∈ S, |f x| ^ p * (G.m x : ℝ) ∧
      G.gradNorm p f ≤ ENNReal.ofReal (Cc * R ^ (df / p - sigma p df))) :
    WeakMonotone G.m G.heatK p (sigma p df / dw) ∧
      ∀ α : ℝ, 0 ≤ α → PropP G.m G.heatK p α → sigma p df / dw ≤ α := by
  have hdw0 : 0 < dw := by linarith [hSG.2.1]
  refine ⟨G.heat_weakMonotone_sigma hconn hLB hSG hp, fun α hα hP => ?_⟩
  have hB := (G.critical_comparison hconn hLB hSG hp hα).mp hP
  have h := G.le_of_ballAdmissible_of_cutoffs hSG.1 (G.volGrowth_of_SG hLB hSG) hp hB hc hCc hcut
  rw [div_le_iff₀ hdw0]
  linarith

omit [DecidableEq V] in
theorem gradNorm_le_of_abs_le {p : ℝ} (hp : 0 < p) {u v : V → ℝ}
    (h : ∀ x y, |u x - u y| ≤ |v x - v y|) : G.gradNorm p u ≤ G.gradNorm p v := by
  unfold gradNorm
  apply ENNReal.rpow_le_rpow _ (by positivity)
  refine tsum_le_tsum fun x => tsum_le_tsum fun y => ?_
  exact mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (h x y)) hp.le)
    (by positivity)

/-- The test functions of the heat kernel lower bounds in Theorem 7.5:
`h_R = (P^n 1_{B(o,N_1)} - 1/4)_+` with `n = ⌈R^{d_w}⌉`. Under (LB), (SG) and the edge smoothing
`|P^n f(x) - P^n f(y)| ≤ C n^{-θ} ‖f‖_∞` on edges (`θ = 0` always holds; `θ = κ/d_w` under
(wBE(κ))): `h_R ≥ 1/2` on `B(o,R)`, `supp h_R ⊂ S` with `m(S) ≲ R^{d_f}`,
`‖∇₂ h_R‖₂² ≲ R^{d_f - d_w}` (energy decay) and `|h_R(x) - h_R(y)| ≲ R^{-d_w θ}` on edges. -/
theorem heat_cutoff_localized_uniform {df dw c₁ c₂ c₃ c₄ : ℝ} (hdf : 0 < df) (hdw : 2 ≤ dw)
    (h1 : 0 < c₁) (h2 : 0 < c₂) (h3 : 0 < c₃) (h4 : 0 < c₄) {ε : ℝ≥0} (hε' : 0 < ε) {θ : ℝ}
    (hθ : 0 ≤ θ) (CE : ℝ) :
    ∃ C c L : ℝ, 0 < C ∧ 0 < c ∧ 1 ≤ L ∧ ∀ (V : Type) [DecidableEq V] (G : WeightedGraph V),
      G.Connected → G.DiagLB ε → G.SubGaussianWith df dw c₁ c₂ c₃ c₄ → G.EdgeSmoothingWith θ CE →
      ∀ (o : V) (R : ℝ), 1 ≤ R → ∃ (h : V → ℝ) (S : Finset V),
      (∀ x, h x ≠ 0 → x ∈ S) ∧ S ⊆ G.ballF ⌊L*R⌋₊ o ∧ G.ballF ⌊R⌋₊ o ⊆ S ∧ ∑ x ∈ S, (G.m x : ℝ) ≤ C * R ^ df ∧
      c * R ^ df ≤ G.VB ⌊R⌋₊ o ∧ (∀ x ∈ G.ballF ⌊R⌋₊ o, 1 / 2 ≤ h x) ∧ (∀ x, 0 ≤ h x) ∧
      G.gradNorm 2 h ^ (2 : ℝ) ≤ ENNReal.ofReal (C * R ^ (df - dw)) ∧
      ∀ x y, G.c x y ≠ 0 → |h x - h y| ≤ C * R ^ (-(dw * θ)) := by
  obtain ⟨D, hD0, htail'⟩ := tail_uniform hdf hdw h1 h2 h3 h4
  obtain ⟨cV, hcV, hVolL⟩ := vol_lower_uniform hdf hdw h1 h2 h3 h4 hε'
  obtain ⟨CV, hVolU⟩ := vol_upper_uniform hdf hdw h3 h4
  have hdw0 : 0 < dw := by linarith
  have hε : (0 : ℝ) < ε := by exact_mod_cast hε'
  set K : ℝ := max 1 (4 * D) with hKdef
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK0 : 0 < K := by linarith
  have hDK : D / K ≤ 1 / 4 := by
    rw [div_le_iff₀ hK0]
    have := le_max_right 1 (4 * D)
    linarith
  set A : ℝ := (CV : ℝ) * (4 + 4 * K) ^ df with hA
  have hA0 : 0 ≤ A := by positivity
  set C : ℝ := max 1 (max A (max (A / ε) (max CE 0))) with hC
  have hC1 : 1 ≤ C := le_max_left _ _
  have hCA : A ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
  have hCAe : A / ε ≤ C :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  have hCE' : max CE 0 ≤ C :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
  have hcV' : (0 : ℝ) < cV := by exact_mod_cast hcV
  refine ⟨C, cV, 4+4*K, by linarith, hcV', by linarith, ?_⟩
  intro V _ G hconn hLB hSG hCE o R hR
  have htail := htail' V G hSG
  have hVol (x : V) (r : ℝ) (hr : 1 ≤ r) := And.intro (hVolL V G hLB hSG x r hr)
    (hVolU V G c₁ c₂ hSG x r hr)
  have hR0 : 0 < R := by linarith
  have hRdw : 1 ≤ R ^ dw := Real.one_le_rpow hR hdw0.le
  set n := ⌈R ^ dw⌉₊ with hn
  have hn_ge : R ^ dw ≤ n := Nat.le_ceil _
  have hn1 : 1 ≤ n := by
    have : (1 : ℝ) ≤ n := hRdw.trans hn_ge
    exact_mod_cast this
  have hn_le : (n : ℝ) ≤ 2 * R ^ dw := by
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ R ^ dw)
    rw [← hn] at this
    linarith
  have hn0 : (0 : ℝ) < n := by linarith
  set ρ := (n : ℝ) ^ (1 / dw) with hρ
  have hρ0 : 0 < ρ := Real.rpow_pos_of_pos hn0 _
  have hRρ : R ≤ ρ := by
    calc R = (R ^ dw) ^ (1 / dw) := by
          rw [← Real.rpow_mul hR0.le, mul_one_div_cancel hdw0.ne', Real.rpow_one]
      _ ≤ ρ := Real.rpow_le_rpow (by positivity) hn_ge (by positivity)
  have hρR : ρ ≤ 2 * R := by
    calc ρ ≤ (2 * R ^ dw) ^ (1 / dw) := Real.rpow_le_rpow hn0.le hn_le (by positivity)
      _ = 2 ^ (1 / dw) * R := by
          rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hR0.le,
            mul_one_div_cancel hdw0.ne', Real.rpow_one]
      _ ≤ 2 * R := by
          apply mul_le_mul_of_nonneg_right _ hR0.le
          calc (2 : ℝ) ^ (1 / dw) ≤ 2 ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by rw [div_le_one hdw0]; linarith)
            _ = 2 := Real.rpow_one 2
  set r := K * ρ with hr
  have hr1 : 1 ≤ r := by nlinarith
  have hr0 : 0 < r := by linarith
  have hrR : r ≤ 2 * K * R := by nlinarith
  have htl : ∀ x, ∑' y, (if r < (G.dist x y : ℝ) then (G.transN n x y : ℝ≥0∞) else 0) ≤
      ENNReal.ofReal (D / K) := htail K hK1 n hn1 r hr1 le_rfl (by nlinarith)
  set N1 : ℕ := ⌈R⌉₊ + ⌈r⌉₊ with hN1
  set N2 : ℕ := N1 + ⌈r⌉₊ with hN2
  set B := G.ballF N1 o with hB
  set S := G.ballF N2 o with hS
  set f : V → ℝ := fun y => if y ∈ B then 1 else 0 with hf
  set g := G.Pn n f with hg
  set h : V → ℝ := fun x => max (g x - 1 / 4) 0 with hh
  have hf01 : ∀ y, 0 ≤ f y ∧ f y ≤ 1 := fun y => by
    simp only [hf]
    split_ifs <;> norm_num
  have hfabs : ∀ z, |f z| ≤ 1 := fun z => by
    rw [abs_le]
    constructor <;> linarith [(hf01 z).1, (hf01 z).2]
  have hfar : ∀ u : V → ℝ, (∀ y, 0 ≤ u y ∧ u y ≤ 1) → ∀ x,
      (∀ y, u y ≠ 0 → r < (G.dist x y : ℝ)) → G.Pn n u x ≤ 1 / 4 := by
    intro u hu x hx
    rw [G.Pn_eq_sum]
    have hle : ∑ y ∈ G.reach n x, (G.transN n x y : ℝ) * u y ≤
        ∑ y ∈ G.reach n x,
          (if r < (G.dist x y : ℝ) then (G.transN n x y : ℝ≥0∞) else 0).toReal := by
      refine Finset.sum_le_sum fun y _ => ?_
      by_cases huy : u y = 0
      · rw [huy, mul_zero]
        exact ENNReal.toReal_nonneg
      · rw [ite_eq_left (hx y huy), ENNReal.coe_toReal]
        exact mul_le_of_le_one_right (by positivity) (hu y).2
    have hfin : ∀ y ∈ G.reach n x,
        (if r < (G.dist x y : ℝ) then (G.transN n x y : ℝ≥0∞) else 0) ≠ ⊤ := fun y _ => by
      split_ifs <;> simp
    rw [← ENNReal.toReal_sum hfin] at hle
    have hsum_le : ∑ y ∈ G.reach n x,
        (if r < (G.dist x y : ℝ) then (G.transN n x y : ℝ≥0∞) else 0) ≤ ENNReal.ofReal (D / K) :=
      (sum_le_tsum _).trans (htl x)
    have := ENNReal.toReal_le_of_le_ofReal (by positivity) hsum_le
    linarith
  have hfc : ⌊R⌋₊ ≤ ⌈R⌉₊ := Nat.floor_le_ceil R
  have hcr : r ≤ (⌈r⌉₊ : ℝ) := Nat.le_ceil r
  have hnear : ∀ x ∈ G.ballF ⌊R⌋₊ o, 3 / 4 ≤ g x := by
    intro x hx
    have hdx : G.dist o x ≤ ⌊R⌋₊ := (G.mem_ballF hconn).mp hx
    have h1 := hfar (fun y => 1 - f y)
      (fun y => ⟨by linarith [(hf01 y).2], by linarith [(hf01 y).1]⟩) x (by
        intro y hy
        have hyB : y ∉ B := fun hyB => hy (by simp [hf, hyB])
        have hdy : N1 < G.dist o y := by
          by_contra hcon
          exact hyB ((G.mem_ballF hconn).mpr (by omega))
        have htri := G.dist_triangle hconn o x y
        have hxy : ⌈r⌉₊ + 1 ≤ G.dist x y := by omega
        have : ((⌈r⌉₊ + 1 : ℕ) : ℝ) ≤ G.dist x y := by exact_mod_cast hxy
        push_cast at this
        linarith)
    rw [G.Pn_const_sub n f 1 x] at h1
    linarith
  have hfarS : ∀ x, x ∉ S → g x ≤ 1 / 4 := by
    intro x hx
    have hdx : N2 < G.dist o x := by
      by_contra hcon
      exact hx ((G.mem_ballF hconn).mpr (by omega))
    refine hfar f hf01 x (fun y hy => ?_)
    have hyB : y ∈ B := by
      by_contra hyB
      exact hy (by simp [hf, hyB])
    have hdy : G.dist o y ≤ N1 := (G.mem_ballF hconn).mp hyB
    have htri := G.dist_triangle hconn o y x
    rw [G.dist_comm' y x] at htri
    have hxy : ⌈r⌉₊ + 1 ≤ G.dist x y := by omega
    have : ((⌈r⌉₊ + 1 : ℕ) : ℝ) ≤ G.dist x y := by exact_mod_cast hxy
    push_cast at this
    linarith
  have hsupp : ∀ x, h x ≠ 0 → x ∈ S := by
    intro x hx
    by_contra hxS
    apply hx
    have := hfarS x hxS
    simp only [hh]
    exact max_eq_right (by linarith)
  have hinner_sub : G.ballF ⌊R⌋₊ o ⊆ S := fun x hx =>
    (G.mem_ballF hconn).mpr (by have := (G.mem_ballF hconn).mp hx; omega)
  have hVB : ∀ N : ℕ, 1 ≤ N → G.VB N o ≤ CV * (N : ℝ) ^ df := by
    intro N hN
    have h1 := (hVol o N (by exact_mod_cast hN)).2
    rw [G.Vol_eq_ofReal_VB hconn, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (by positivity)] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
  have hceR : 1 ≤ ⌈R⌉₊ := by
    have : (1 : ℝ) ≤ ⌈R⌉₊ := hR.trans (Nat.le_ceil R)
    exact_mod_cast this
  have a1 := Nat.ceil_lt_add_one hR0.le
  have a2 := Nat.ceil_lt_add_one hr0.le
  have hN1R : (N1 : ℝ) ≤ (4 + 4 * K) * R := by
    have e : (N1 : ℝ) = ⌈R⌉₊ + ⌈r⌉₊ := by rw [hN1]; push_cast; ring
    nlinarith
  have hN2R : (N2 : ℝ) ≤ (4 + 4 * K) * R := by
    have e : (N2 : ℝ) = ⌈R⌉₊ + ⌈r⌉₊ + ⌈r⌉₊ := by rw [hN2, hN1]; push_cast; ring
    nlinarith
  have hpowN : ∀ N : ℕ, (N : ℝ) ≤ (4 + 4 * K) * R →
      (N : ℝ) ^ df ≤ (4 + 4 * K) ^ df * R ^ df := fun N hN => by
    rw [← Real.mul_rpow (by positivity) hR0.le]
    exact Real.rpow_le_rpow (by positivity) hN hdf.le
  have hmS : ∑ x ∈ S, (G.m x : ℝ) ≤ C * R ^ df :=
    calc ∑ x ∈ S, (G.m x : ℝ) = G.VB N2 o := rfl
      _ ≤ CV * (N2 : ℝ) ^ df := hVB N2 (by omega)
      _ ≤ CV * ((4 + 4 * K) ^ df * R ^ df) :=
          mul_le_mul_of_nonneg_left (hpowN N2 hN2R) (by positivity)
      _ = A * R ^ df := by rw [hA]; ring
      _ ≤ C * R ^ df := mul_le_mul_of_nonneg_right hCA (by positivity)
  have hmB : G.VB N1 o ≤ A * R ^ df :=
    calc G.VB N1 o ≤ CV * (N1 : ℝ) ^ df := hVB N1 (by omega)
      _ ≤ CV * ((4 + 4 * K) ^ df * R ^ df) :=
          mul_le_mul_of_nonneg_left (hpowN N1 hN1R) (by positivity)
      _ = A * R ^ df := by rw [hA]; ring
  have hinner : (cV : ℝ) * R ^ df ≤ G.VB ⌊R⌋₊ o := by
    have h1 := (hVol o R hR).1
    have e : G.Vol o R = G.Vol o (⌊R⌋₊ : ℝ) := by
      rw [G.Vol_eq_tsum, G.Vol_eq_tsum]
      refine tsum_congr fun y => ?_
      by_cases hy : (G.dist o y : ℝ) ≤ R
      · rw [ite_eq_left hy, ite_eq_left (show ((G.dist o y : ℕ) : ℝ) ≤ (⌊R⌋₊ : ℝ) by
          exact_mod_cast Nat.le_floor hy)]
      · rw [ite_eq_right hy, ite_eq_right (fun h' => hy (h'.trans (Nat.floor_le hR0.le)))]
    rw [e, G.Vol_eq_ofReal_VB hconn, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (by positivity)] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (G.VB_pos hconn _ _).le).mp h1
  have hhalf : ∀ x ∈ G.ballF ⌊R⌋₊ o, 1 / 2 ≤ h x := fun x hx => by
    have := hnear x hx
    simp only [hh]
    exact le_max_of_le_left (by linarith)
  have hh0 : ∀ x, 0 ≤ h x := fun x => le_max_right _ _
  have hlip : ∀ x y, |h x - h y| ≤ |g x - g y| := by
    intro x y
    have := abs_max_sub_max_le_abs (g x - 1 / 4) (g y - 1 / 4) 0
    simp only [hh]
    calc |max (g x - 1 / 4) 0 - max (g y - 1 / 4) 0| ≤ |g x - 1 / 4 - (g y - 1 / 4)| := this
      _ = |g x - g y| := by congr 1; ring
  have hEg := G.energy_decay hLB f B (fun x hx => by
    by_contra hxB
    exact hx (by simp [hf, hxB])) n
  have hfB : ∑ x ∈ B, f x ^ 2 * (G.m x : ℝ) = G.VB N1 o := by
    simp only [VB]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hxB : x ∈ B := hx
    simp [hf, hxB]
  have hgradg : G.gradNorm 2 g ^ (2 : ℝ) ≤ ENNReal.ofReal (C * R ^ (df - dw)) := by
    rw [hfB] at hEg
    have hnne : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    refine (ENNReal.mul_le_mul_iff_right hnne (ENNReal.natCast_ne_top n)).mp (hEg.trans ?_)
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
    apply ENNReal.ofReal_le_ofReal
    have h2 : R ^ df = R ^ dw * R ^ (df - dw) := by
      rw [← Real.rpow_add hR0]
      ring_nf
    calc G.VB N1 o / ε ≤ A * R ^ df / ε := by gcongr
      _ = A / ε * R ^ (df - dw) * R ^ dw := by rw [h2]; ring
      _ ≤ C * R ^ (df - dw) * n := by gcongr
      _ = n * (C * R ^ (df - dw)) := by ring
  have hgradh : G.gradNorm 2 h ^ (2 : ℝ) ≤ ENNReal.ofReal (C * R ^ (df - dw)) :=
    (ENNReal.rpow_le_rpow (G.gradNorm_le_of_abs_le (by norm_num) hlip) (by norm_num)).trans
      hgradg
  have hedge : ∀ x y, G.c x y ≠ 0 → |h x - h y| ≤ C * R ^ (-(dw * θ)) := by
    intro x y hc
    have hRθ : 0 ≤ R ^ (-(dw * θ)) := by positivity
    by_cases hxy : x = y
    · subst hxy
      simp only [sub_self, abs_zero]
      positivity
    have hadj : G.toSimpleGraph.Adj x y := ⟨hxy, hc⟩
    have h1 := hCE f 1 hfabs n hn1 x y hadj
    have hnθ : (n : ℝ) ^ (-θ) ≤ R ^ (-(dw * θ)) := by
      calc (n : ℝ) ^ (-θ) ≤ (R ^ dw) ^ (-θ) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hn_ge (by linarith)
        _ = R ^ (-(dw * θ)) := by
            rw [← Real.rpow_mul hR0.le]
            congr 1
            ring
    calc |h x - h y| ≤ |g x - g y| := hlip x y
      _ ≤ CE * (n : ℝ) ^ (-θ) * 1 := h1
      _ ≤ max CE 0 * (n : ℝ) ^ (-θ) := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ max CE 0 * R ^ (-(dw * θ)) := mul_le_mul_of_nonneg_left hnθ (le_max_right _ _)
      _ ≤ C * R ^ (-(dw * θ)) := mul_le_mul_of_nonneg_right hCE' hRθ
  have houter : S ⊆ G.ballF ⌊(4+4*K)*R⌋₊ o := by
    intro x hx
    apply (G.mem_ballF hconn).mpr
    exact ((G.mem_ballF hconn).mp hx).trans (Nat.le_floor hN2R)
  exact ⟨h, S, hsupp, houter, hinner_sub, hmS, hinner, hhalf, hh0, hgradh, hedge⟩

/-- The heat cutoffs on a fixed graph, with supports in a multiple of the ball. -/
theorem heat_cutoff_localized (hconn : G.Connected) {ε : ℝ≥0} (hLB : G.DiagLB ε) {df dw : ℝ}
    (hSG : G.SubGaussian df dw) {θ : ℝ} (hθ : 0 ≤ θ) (hES : G.EdgeSmoothing θ) :
    ∃ C c L : ℝ, 0 < C ∧ 0 < c ∧ 1 ≤ L ∧ ∀ (o : V) (R : ℝ), 1 ≤ R → ∃ (h : V → ℝ) (S : Finset V),
      (∀ x, h x ≠ 0 → x ∈ S) ∧ S ⊆ G.ballF ⌊L*R⌋₊ o ∧ G.ballF ⌊R⌋₊ o ⊆ S ∧ ∑ x ∈ S, (G.m x : ℝ) ≤ C * R ^ df ∧
      c * R ^ df ≤ G.VB ⌊R⌋₊ o ∧ (∀ x ∈ G.ballF ⌊R⌋₊ o, 1 / 2 ≤ h x) ∧ (∀ x, 0 ≤ h x) ∧
      G.gradNorm 2 h ^ (2 : ℝ) ≤ ENNReal.ofReal (C * R ^ (df - dw)) ∧
      ∀ x y, G.c x y ≠ 0 → |h x - h y| ≤ C * R ^ (-(dw * θ)) := by
  obtain ⟨hdf, hdw, c₁, c₂, c₃, c₄, h1, h2, h3, h4, h⟩ := hSG
  obtain ⟨CE, hE⟩ := hES
  obtain ⟨C, c, L, hC, hc, hL, H⟩ :=
    heat_cutoff_localized_uniform hdf hdw h1 h2 h3 h4 hLB.1 hθ CE
  exact ⟨C, c, L, hC, hc, hL, H V G hconn hLB h hE⟩

theorem heat_cutoff_all_centers (hconn : G.Connected) {ε : ℝ≥0} (hLB : G.DiagLB ε) {df dw : ℝ}
    (hSG : G.SubGaussian df dw) {θ : ℝ} (hθ : 0 ≤ θ) (hES : G.EdgeSmoothing θ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (o : V) (R : ℝ), 1 ≤ R → ∃ (h : V → ℝ) (S : Finset V),
      (∀ x, h x ≠ 0 → x ∈ S) ∧ G.ballF ⌊R⌋₊ o ⊆ S ∧ ∑ x ∈ S, (G.m x : ℝ) ≤ C * R ^ df ∧
      c * R ^ df ≤ G.VB ⌊R⌋₊ o ∧ (∀ x ∈ G.ballF ⌊R⌋₊ o, 1 / 2 ≤ h x) ∧ (∀ x, 0 ≤ h x) ∧
      G.gradNorm 2 h ^ (2 : ℝ) ≤ ENNReal.ofReal (C * R ^ (df - dw)) ∧
      ∀ x y, G.c x y ≠ 0 → |h x - h y| ≤ C * R ^ (-(dw * θ)) := by
  obtain ⟨C,c,L,hC,hc,hL,h⟩ := G.heat_cutoff_localized hconn hLB hSG hθ hES
  refine ⟨C,c,hC,hc,fun o R hR => ?_⟩
  obtain ⟨f,S,hs,_,hi,hm,hv,hf,hp,hE,hES⟩ := h o R hR
  exact ⟨f,S,hs,hi,hm,hv,hf,hp,hE,hES⟩

/-- The heat cutoff centered at a specified vertex. -/
theorem heat_cutoff (hconn : G.Connected) {ε : ℝ≥0} (hLB : G.DiagLB ε) {df dw : ℝ}
    (hSG : G.SubGaussian df dw) {θ : ℝ} (hθ : 0 ≤ θ) (hES : G.EdgeSmoothing θ) (o : V) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ R : ℝ, 1 ≤ R → ∃ (h : V → ℝ) (S : Finset V),
      (∀ x, h x ≠ 0 → x ∈ S) ∧ G.ballF ⌊R⌋₊ o ⊆ S ∧ ∑ x ∈ S, (G.m x : ℝ) ≤ C * R ^ df ∧
      c * R ^ df ≤ G.VB ⌊R⌋₊ o ∧ (∀ x ∈ G.ballF ⌊R⌋₊ o, 1 / 2 ≤ h x) ∧ (∀ x, 0 ≤ h x) ∧
      G.gradNorm 2 h ^ (2 : ℝ) ≤ ENNReal.ofReal (C * R ^ (df - dw)) ∧
      ∀ x y, G.c x y ≠ 0 → |h x - h y| ≤ C * R ^ (-(dw * θ)) := by
  obtain ⟨C,c,hC,hc,h⟩ := G.heat_cutoff_all_centers hconn hLB hSG hθ hES
  exact ⟨C,c,hC,hc,h o⟩

omit [DecidableEq V] in
/-- `|∇ u| ≤ M` on edges and `p ≥ 2` give `‖∇_p u‖_p^p ≤ M^{p-2} ‖∇₂ u‖₂²`. -/
theorem gradNorm_rpow_le_of_edge {p : ℝ} (hp : 2 ≤ p) {u : V → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hedge : ∀ x y, G.c x y ≠ 0 → |u x - u y| ≤ M) :
    G.gradNorm p u ^ p ≤ ENNReal.ofReal (M ^ (p - 2)) * G.gradNorm 2 u ^ (2 : ℝ) := by
  have hp0 : 0 < p := by linarith
  have hpow : ∀ q : ℝ, 0 < q → G.gradNorm q u ^ q =
      ∑' x, ∑' y, (G.c x y : ℝ≥0∞) * ENNReal.ofReal |u x - u y| ^ q := fun q hq => by
    rw [gradNorm, ← ENNReal.rpow_mul, one_div_mul_cancel hq.ne', ENNReal.rpow_one]
  rw [hpow p hp0, hpow 2 (by norm_num), ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun x => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun y => ?_
  by_cases hc : G.c x y = 0
  · simp [hc]
  have ha := hedge x y hc
  set a := |u x - u y| with ha_def
  have ha0 : 0 ≤ a := abs_nonneg _
  have hreal : a ^ p ≤ M ^ (p - 2) * a ^ (2 : ℝ) := by
    have e : a ^ p = a ^ (p - 2) * a ^ (2 : ℝ) := by
      rw [← Real.rpow_add' ha0 ((by linarith : (0 : ℝ) < p - 2 + 2).ne'),
        show p - 2 + 2 = p by ring]
    rw [e]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ha0 ha (by linarith)) (by positivity)
  rw [ENNReal.ofReal_rpow_of_nonneg ha0 hp0.le, ENNReal.ofReal_rpow_of_nonneg ha0 (by norm_num)]
  calc (G.c x y : ℝ≥0∞) * ENNReal.ofReal (a ^ p)
      ≤ (G.c x y : ℝ≥0∞) * ENNReal.ofReal (M ^ (p - 2) * a ^ (2 : ℝ)) :=
        mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hreal) (by positivity)
    _ = _ := by
        rw [ENNReal.ofReal_mul (by positivity)]
        ring

/-- Lower bound in Theorem 7.5 for `p ≥ 2`: under (LB), (SG_{d_f,d_w}) and edge
smoothing with exponent `θ ≥ 0`, every admissible heat kernel exponent satisfies
`α ≥ (1 + (p-2)θ)/p`. -/
theorem heat_lower_of_edgeSmoothing [Nonempty V] (hconn : G.Connected) {ε : ℝ≥0}
    (hLB : G.DiagLB ε) {df dw : ℝ} (hSG : G.SubGaussian df dw) {θ : ℝ} (hθ : 0 ≤ θ)
    (hES : G.EdgeSmoothing θ) {p : ℝ} (hp : 2 ≤ p) {α : ℝ} (hα : 0 ≤ α)
    (hP : PropP G.m G.heatK p α) : (1 + (p - 2) * θ) / p ≤ α := by
  have hp1 : 1 ≤ p := by linarith
  have hp0 : 0 < p := by linarith
  have hdw0 : 0 < dw := by linarith [hSG.2.1]
  have hdf : 0 < df := hSG.1
  obtain ⟨o⟩ := ‹Nonempty V›
  obtain ⟨C, c, hC, hc, hcut⟩ := G.heat_cutoff hconn hLB hSG hθ hES o
  set σ := (dw + (p - 2) * (dw * θ)) / p with hσ
  have hpσ : p * σ = dw + (p - 2) * (dw * θ) := by rw [hσ]; field_simp
  set Cc := max C 1 with hCc
  have hCc1 : 1 ≤ Cc := le_max_right _ _
  have hCCc : C ≤ Cc := le_max_left _ _
  have hB := (G.critical_comparison hconn hLB hSG hp1 hα).mp hP
  have key : σ ≤ dw * α := by
    refine G.le_of_ballAdmissible_of_cutoffs hdf (G.volGrowth_of_SG hLB hSG) hp1 hB
      (c := c * (1 / 2) ^ p) (Cc := Cc) (by positivity) (by linarith) (fun K => ?_)
    set R := max K 1 with hR
    have hR1 : 1 ≤ R := le_max_right _ _
    have hR0 : 0 < R := by linarith
    obtain ⟨h, S, hsupp, hsub, hmS, hinner, hhalf, hh0, hgrad, hedge⟩ := hcut R hR1
    refine ⟨R, le_max_left _ _, hR1, h, S, hsupp, ?_, ?_, ?_⟩
    · exact hmS.trans (mul_le_mul_of_nonneg_right hCCc (by positivity))
    · calc c * (1 / 2) ^ p * R ^ df = (1 / 2) ^ p * (c * R ^ df) := by ring
        _ ≤ (1 / 2) ^ p * G.VB ⌊R⌋₊ o := mul_le_mul_of_nonneg_left hinner (by positivity)
        _ = ∑ x ∈ G.ballF ⌊R⌋₊ o, (1 / 2) ^ p * (G.m x : ℝ) := by rw [VB, Finset.mul_sum]
        _ ≤ ∑ x ∈ G.ballF ⌊R⌋₊ o, |h x| ^ p * (G.m x : ℝ) := Finset.sum_le_sum fun x hx => by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            apply Real.rpow_le_rpow (by norm_num) _ hp0.le
            rw [abs_of_nonneg (hh0 x)]
            exact hhalf x hx
        _ ≤ ∑ x ∈ S, |h x| ^ p * (G.m x : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => by positivity)
    · set M := C * R ^ (-(dw * θ)) with hM
      have hM0 : 0 ≤ M := by positivity
      have h1 := G.gradNorm_rpow_le_of_edge hp hM0 hedge
      have h2 : G.gradNorm p h ^ p ≤ ENNReal.ofReal (M ^ (p - 2) * (C * R ^ (df - dw))) := by
        rw [ENNReal.ofReal_mul (by positivity)]
        exact h1.trans (mul_le_mul_of_nonneg_left hgrad (by positivity))
      have hY0 : 0 ≤ Cc * R ^ (df / p - σ) := by positivity
      rw [← ENNReal.rpow_le_rpow_iff hp0, ENNReal.ofReal_rpow_of_nonneg hY0 hp0.le]
      refine h2.trans (ENNReal.ofReal_le_ofReal ?_)
      have hCp : C ^ (p - 2) * C = C ^ (p - 1) := by
        rw [← Real.rpow_add_one hC.ne']
        ring_nf
      have e1 : M ^ (p - 2) * (C * R ^ (df - dw)) = C ^ (p - 1) * R ^ (df - p * σ) := by
        rw [hM, Real.mul_rpow hC.le (by positivity), ← Real.rpow_mul hR0.le, hpσ]
        calc C ^ (p - 2) * R ^ (-(dw * θ) * (p - 2)) * (C * R ^ (df - dw))
            = (C ^ (p - 2) * C) * (R ^ (-(dw * θ) * (p - 2)) * R ^ (df - dw)) := by ring
          _ = C ^ (p - 1) * R ^ (df - (dw + (p - 2) * (dw * θ))) := by
              rw [hCp, ← Real.rpow_add hR0]
              congr 2
              ring
      have e2 : (Cc * R ^ (df / p - σ)) ^ p = Cc ^ p * R ^ (df - p * σ) := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hR0.le]
        congr 2
        rw [sub_mul, div_mul_cancel₀ df hp0.ne']
        ring
      rw [e1, e2]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      calc C ^ (p - 1) ≤ Cc ^ (p - 1) := Real.rpow_le_rpow hC.le hCCc (by linarith)
        _ ≤ Cc ^ p := Real.rpow_le_rpow_of_exponent_le hCc1 (by linarith)
  have h1 : p * σ ≤ p * (dw * α) := mul_le_mul_of_nonneg_left key hp0.le
  rw [hpσ] at h1
  rw [div_le_iff₀ hp0]
  have h2 : dw * (1 + (p - 2) * θ) ≤ dw * (α * p) := by linarith
  exact le_of_mul_le_mul_left h2 hdw0

omit [DecidableEq V] in
theorem edgeSmoothingWith_zero : G.EdgeSmoothingWith 0 2 := by
  intro f M hM n _ x y _
  have h1 := G.abs_Pn_le n f M hM x
  have h2 := G.abs_Pn_le n f M hM y
  rw [neg_zero, Real.rpow_zero, mul_one]
  calc |G.Pn n f x - G.Pn n f y| ≤ |G.Pn n f x| + |G.Pn n f y| := abs_sub _ _
    _ ≤ 2 * M := by linarith

omit [DecidableEq V] in
theorem edgeSmoothing_zero : G.EdgeSmoothing 0 := ⟨2, G.edgeSmoothingWith_zero⟩

/-- `eq:critical-heat-bounds`, lower bound `α_p^H ≥ 1/p` for `p ≥ 2`. -/
theorem heat_lower_inv_p [Nonempty V] (hconn : G.Connected) {ε : ℝ≥0} (hLB : G.DiagLB ε)
    {df dw : ℝ} (hSG : G.SubGaussian df dw) {p : ℝ} (hp : 2 ≤ p) {α : ℝ} (hα : 0 ≤ α)
    (hP : PropP G.m G.heatK p α) : 1 / p ≤ α := by
  have h := G.heat_lower_of_edgeSmoothing hconn hLB hSG le_rfl G.edgeSmoothing_zero hp hα hP
  simpa using h

/-- Theorem 7.5(iii): under (wBE(κ)), `α_p^H ≥ β_p(κ)` for `p ≥ 2`. -/
theorem heat_lower_beta [Nonempty V] (hconn : G.Connected) {ε : ℝ≥0} (hLB : G.DiagLB ε)
    {df dw : ℝ} (hSG : G.SubGaussian df dw) {κ : ℝ} (hκ : 0 ≤ κ) (hwBE : G.WeakBE dw κ)
    {p : ℝ} (hp : 2 ≤ p) {α : ℝ} (hα : 0 ≤ α) (hP : PropP G.m G.heatK p α) :
    beta p κ dw ≤ α := by
  have hdw0 : 0 < dw := by linarith [hSG.2.1]
  have hp0 : 0 < p := by linarith
  have h := G.heat_lower_of_edgeSmoothing hconn hLB hSG (div_nonneg hκ hdw0.le)
    (WeakBE.edgeSmoothing G hdw0 hwBE) hp hα hP
  have e : beta p κ dw = (1 + (p - 2) * (κ / dw)) / p := by
    unfold beta
    field_simp
  rw [e]
  exact h

/-- Corollary 7.6 (heat part): under (LB), (SG_{d_f,d_w}) with `d_w = d_f + 1`
and (wBE(1)), for `p ≥ 2`, `α_p^H = σ_p/d_w = (d_f+p-1)/(p d_w)`, attained with weak
monotonicity. (wBE(1) is supplied by Theorem 5.3, see
`critical_dw_df_one_of_poisson`.) -/
theorem critical_dw_df_one [Nonempty V] (hconn : G.Connected) {ε : ℝ≥0} (hLB : G.DiagLB ε)
    {df dw : ℝ} (hSG : G.SubGaussian df dw) (hdfw : dw = df + 1) (hwBE : G.WeakBE dw 1)
    {p : ℝ} (hp : 2 ≤ p) :
    WeakMonotone G.m G.heatK p (sigma p df / dw) ∧
      ∀ α : ℝ, 0 ≤ α → PropP G.m G.heatK p α → sigma p df / dw ≤ α := by
  have hp1 : 1 ≤ p := by linarith
  have hp0 : 0 < p := by linarith
  have hdw0 : 0 < dw := by linarith [hSG.2.1]
  refine ⟨G.heat_weakMonotone_sigma hconn hLB hSG hp1, fun α hα hP => ?_⟩
  have h := G.heat_lower_beta hconn hLB hSG zero_le_one hwBE hp hα hP
  have e : sigma p df / dw = beta p 1 dw := by
    unfold sigma beta
    rw [hdfw]
    have hd1 : df + 1 ≠ 0 := (by linarith [hSG.1] : (0 : ℝ) < df + 1).ne'
    field_simp
    ring
  rw [e]
  exact h

/-- Corollary 7.6 (ball part): `α_p^B = σ_p = (d_f + p - 1)/p`, attained. -/
theorem critical_dw_df_one_ball [Nonempty V] (hconn : G.Connected) {ε : ℝ≥0}
    (hLB : G.DiagLB ε) {df dw : ℝ} (hSG : G.SubGaussian df dw) (hdfw : dw = df + 1)
    (hwBE : G.WeakBE dw 1) {p : ℝ} (hp : 2 ≤ p) :
    G.BallAdmissible p (sigma p df) ∧
      ∀ a : ℝ, 0 ≤ a → G.BallAdmissible p a → sigma p df ≤ a := by
  have hp1 : 1 ≤ p := by linarith
  have hp0 : 0 < p := by linarith
  have hdw0 : 0 < dw := by linarith [hSG.2.1]
  obtain ⟨hWM, hmin⟩ := G.critical_dw_df_one hconn hLB hSG hdfw hwBE hp
  have hσ0 : 0 ≤ sigma p df := by
    unfold sigma
    have : 0 ≤ (df - 1) / p ∨ (df - 1) / p < 0 := le_or_gt _ _
    have hdf : 0 < df := hSG.1
    have : -1 < (df - 1) / p := by
      rw [lt_div_iff₀ hp0]
      linarith
    linarith
  constructor
  · have h := (G.critical_comparison hconn hLB hSG hp1 (div_nonneg hσ0 hdw0.le)).mp hWM.propP
    rwa [mul_div_cancel₀ _ hdw0.ne'] at h
  · intro a ha hA
    have hA' : G.BallAdmissible p (dw * (a / dw)) := by rwa [mul_div_cancel₀ _ hdw0.ne']
    have h := hmin (a / dw) (div_nonneg ha hdw0.le)
      ((G.critical_comparison hconn hLB hSG hp1 (div_nonneg ha hdw0.le)).mpr hA')
    exact (div_le_div_iff_of_pos_right hdw0).mp h

/-- Corollary 7.6 with (wBE(1)) obtained from Theorem 5.3
(local Poisson estimate and temporal regularity as hypotheses). -/
theorem critical_dw_df_one_of_poisson [Nonempty V] (hconn : G.Connected) {ε : ℝ≥0}
    (hLB : G.DiagLB ε) {df dw : ℝ} (hSG : G.SubGaussian df dw) (hdfw : dw = df + 1)
    (hPo : G.LocalPoissonEst dw df) (hT : G.TemporalReg) {p : ℝ} (hp : 2 ≤ p) :
    WeakMonotone G.m G.heatK p (sigma p df / dw) ∧
      ∀ α : ℝ, 0 ≤ α → PropP G.m G.heatK p α → sigma p df / dw ≤ α := by
  have hdw0 : 0 < dw := by linarith [hSG.2.1]
  have h1 : dw - df = 1 := by linarith
  have hw := G.wBE_of_poisson hdw0 (by linarith) hPo hT
  rw [h1] at hw
  exact G.critical_dw_df_one hconn hLB hSG hdfw hw hp

end BallHeat

end WeightedGraph

end WeakMono
