import WeakMono.Basic.FiniteReduction

/-!
# Comparison of exponents for different `p`

Proposition 7.3 for abstract averaging kernels.
-/

open scoped ENNReal NNReal
open MeasureTheory

noncomputable section

namespace WeakMono

/-! ## Proposition 7.3: `P(p,α) ⇒ P(q, pα/q)` and `(WM_{p,α}) ⇒ (WM_{q,pα/q})`

The phase identity with exponent `p` against `t^{-1-q} dt`, `0 < q < p`, written with
`cos(tf)`, `sin(tf)` instead of `e^{itf}`. -/

section PComparison

/-- Profile `(2(1 - cos u))^{p/2} / u^{1+q}`. -/
noncomputable def phaseH (p q u : ℝ) : ℝ := (2 * (1 - Real.cos u)) ^ (p / 2) / u ^ (1 + q)

theorem phaseH_nonneg {p q u : ℝ} (hu : 0 ≤ u) : 0 ≤ phaseH p q u := by
  unfold phaseH
  apply div_nonneg
  · exact Real.rpow_nonneg (by linarith [Real.cos_le_one u]) _
  · exact Real.rpow_nonneg hu _

theorem phaseH_integrableOn {p q : ℝ} (hq0 : 0 < q) (hqp : q < p) :
    MeasureTheory.IntegrableOn (phaseH p q) (Set.Ioi 0) := by
  have hp0 : 0 < p := by linarith
  have hcont : ContinuousOn (phaseH p q) (Set.Ioi 0) := by
    unfold phaseH
    refine ContinuousOn.div ?_
      (ContinuousOn.rpow_const continuousOn_id fun x _ => Or.inr (by linarith))
      (fun x hx => (Real.rpow_pos_of_pos hx _).ne')
    exact (Continuous.rpow_const (continuous_const.mul (continuous_const.sub Real.continuous_cos))
      fun x => Or.inr (by linarith)).continuousOn
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine MeasureTheory.IntegrableOn.union ?_ ?_
  · have hI : MeasureTheory.IntegrableOn (fun u : ℝ => u ^ (p - 1 - q)) (Set.Ioc 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))
    refine hI.mono' ((hcont.mono Set.Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc)
      ?_
    refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mpr
      (Filter.Eventually.of_forall fun u hu => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (phaseH_nonneg hu.1.le)]
    unfold phaseH
    rw [div_le_iff₀ (Real.rpow_pos_of_pos hu.1 _)]
    have hb0 : 0 ≤ 2 * (1 - Real.cos u) := by linarith [Real.cos_le_one u]
    calc (2 * (1 - Real.cos u)) ^ (p / 2) ≤ (u ^ 2) ^ (p / 2) :=
          Real.rpow_le_rpow hb0 (by linarith [Real.one_sub_sq_div_two_le_cos (x := u)])
            (by linarith)
      _ = u ^ (p - 1 - q) * u ^ (1 + q) := by
          rw [← Real.rpow_two, ← Real.rpow_mul hu.1.le, ← Real.rpow_add hu.1]
          congr 1
          ring
  · have hI : MeasureTheory.IntegrableOn (fun u : ℝ => (4 : ℝ) ^ (p / 2) * u ^ (-1 - q))
        (Set.Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul _
    refine hI.mono' ((hcont.mono (Set.Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable
      measurableSet_Ioi) ?_
    refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioi).mpr
      (Filter.Eventually.of_forall fun u hu => ?_)
    have hu0 : (0 : ℝ) < u := lt_trans zero_lt_one hu
    rw [Real.norm_eq_abs, abs_of_nonneg (phaseH_nonneg hu0.le)]
    unfold phaseH
    rw [div_le_iff₀ (Real.rpow_pos_of_pos hu0 _)]
    have hb0 : 0 ≤ 2 * (1 - Real.cos u) := by linarith [Real.cos_le_one u]
    calc (2 * (1 - Real.cos u)) ^ (p / 2) ≤ (4 : ℝ) ^ (p / 2) :=
          Real.rpow_le_rpow hb0 (by linarith [Real.neg_one_le_cos u]) (by linarith)
      _ = (4 : ℝ) ^ (p / 2) * u ^ (-1 - q) * u ^ (1 + q) := by
          rw [mul_assoc, ← Real.rpow_add hu0, show -1 - q + (1 + q) = (0 : ℝ) by ring,
            Real.rpow_zero, mul_one]

theorem phaseH_integral_pos {p q : ℝ} (hq0 : 0 < q) (hqp : q < p) :
    0 < ∫ u in Set.Ioi 0, phaseH p q u := by
  have hp0 : 0 < p := by linarith
  have hI := phaseH_integrableOn hq0 hqp
  have hpi2 : (0 : ℝ) < Real.pi / 2 := by positivity
  have hsub : Set.Ioc (Real.pi / 2) Real.pi ⊆ Set.Ioi 0 := fun u hu => lt_trans hpi2 hu.1
  have hlow : ∀ u ∈ Set.Ioc (Real.pi / 2) Real.pi, 1 / Real.pi ^ (1 + q) ≤ phaseH p q u := by
    intro u hu
    have hu0 : 0 < u := lt_trans hpi2 hu.1
    have hcos : Real.cos u ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le hu.1.le (by linarith [hu.2, Real.pi_pos])
    have hb : 1 ≤ (2 * (1 - Real.cos u)) ^ (p / 2) := Real.one_le_rpow (by linarith) (by linarith)
    unfold phaseH
    calc 1 / Real.pi ^ (1 + q) ≤ 1 / u ^ (1 + q) :=
          div_le_div_of_nonneg_left (by norm_num) (Real.rpow_pos_of_pos hu0 _)
            (Real.rpow_le_rpow hu0.le hu.2 (by linarith))
      _ ≤ (2 * (1 - Real.cos u)) ^ (p / 2) / u ^ (1 + q) :=
          div_le_div_of_nonneg_right hb (Real.rpow_nonneg hu0.le _)
  have hlen : 0 < Real.pi - Real.pi / 2 := by linarith [Real.pi_pos]
  calc 0 < (Real.pi - Real.pi / 2) * (1 / Real.pi ^ (1 + q)) :=
        mul_pos hlen (div_pos one_pos (Real.rpow_pos_of_pos Real.pi_pos _))
    _ = ∫ u in Set.Ioc (Real.pi / 2) Real.pi, 1 / Real.pi ^ (1 + q) := by
        rw [MeasureTheory.setIntegral_const, Real.volume_real_Ioc_of_le (by linarith [Real.pi_pos]),
          smul_eq_mul]
    _ ≤ ∫ u in Set.Ioc (Real.pi / 2) Real.pi, phaseH p q u :=
        MeasureTheory.setIntegral_mono_on continuous_const.integrableOn_Ioc (hI.mono_set hsub)
          measurableSet_Ioc hlow
    _ ≤ ∫ u in Set.Ioi 0, phaseH p q u :=
        MeasureTheory.setIntegral_mono_set hI
          ((MeasureTheory.ae_restrict_iff' measurableSet_Ioi).mpr
            (Filter.Eventually.of_forall fun u hu => phaseH_nonneg (le_of_lt hu)))
          hsub.eventuallyLE

/-- Phase identity `∫_0^∞ |e^{ita} - e^{itb}|^p t^{-1-q} dt = c_{p,q} |a-b|^q`, `0 < q < p`. -/
theorem phaseH_identity {p q : ℝ} (hq0 : 0 < q) (hqp : q < p) :
    ∃ c : ℝ, 0 < c ∧ ∀ a b : ℝ,
      ∫ t in Set.Ioi (0 : ℝ),
        ((Real.cos (t * a) - Real.cos (t * b)) ^ 2 +
          (Real.sin (t * a) - Real.sin (t * b)) ^ 2) ^ (p / 2) / t ^ (1 + q)
        = c * |a - b| ^ q := by
  have hp0 : 0 < p := by linarith
  refine ⟨∫ u in Set.Ioi 0, phaseH p q u, phaseH_integral_pos hq0 hqp, fun a b => ?_⟩
  have htrig : ∀ t : ℝ, (Real.cos (t * a) - Real.cos (t * b)) ^ 2 +
      (Real.sin (t * a) - Real.sin (t * b)) ^ 2 = 2 * (1 - Real.cos (|a - b| * t)) := by
    intro t
    have hc : Real.cos (|a - b| * t) = Real.cos (t * a - t * b) := by
      rcases abs_choice (a - b) with h | h <;> rw [h]
      · rw [show (a - b) * t = t * a - t * b by ring]
      · rw [show -(a - b) * t = -(t * a - t * b) by ring, Real.cos_neg]
    rw [hc, Real.cos_sub]
    linear_combination Real.sin_sq_add_cos_sq (t * a) + Real.sin_sq_add_cos_sq (t * b)
  by_cases hab : a = b
  · subst hab
    simp [Real.zero_rpow hq0.ne', Real.zero_rpow (div_pos hp0 two_pos).ne']
  have hd0 : 0 < |a - b| := abs_pos.mpr (sub_ne_zero.mpr hab)
  have hdp : |a - b| ^ (1 + q) ≠ 0 := (Real.rpow_pos_of_pos hd0 _).ne'
  calc ∫ t in Set.Ioi (0 : ℝ), ((Real.cos (t * a) - Real.cos (t * b)) ^ 2 +
        (Real.sin (t * a) - Real.sin (t * b)) ^ 2) ^ (p / 2) / t ^ (1 + q)
      = ∫ t in Set.Ioi (0 : ℝ), |a - b| ^ (1 + q) * phaseH p q (|a - b| * t) := by
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
        have ht0 : (0 : ℝ) < t := ht
        rw [htrig]
        unfold phaseH
        rw [Real.mul_rpow hd0.le ht0.le, ← mul_div_assoc, mul_div_mul_left _ _ hdp]
    _ = |a - b| ^ (1 + q) * ∫ t in Set.Ioi (0 : ℝ), phaseH p q (|a - b| * t) :=
        MeasureTheory.integral_const_mul _ _
    _ = |a - b| ^ (1 + q) * (|a - b|⁻¹ * ∫ u in Set.Ioi 0, phaseH p q u) := by
        rw [MeasureTheory.integral_comp_mul_left_Ioi (phaseH p q) 0 hd0, mul_zero, smul_eq_mul]
    _ = (∫ u in Set.Ioi 0, phaseH p q u) * |a - b| ^ q := by
        rw [Real.rpow_add hd0, Real.rpow_one]
        field_simp

theorem phaseH_lintegral {p q : ℝ} (hq0 : 0 < q) (hqp : q < p) : ∃ c : ℝ, 0 < c ∧ ∀ a b : ℝ,
    ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (((Real.cos (t * a) - Real.cos (t * b)) ^ 2 +
      (Real.sin (t * a) - Real.sin (t * b)) ^ 2) ^ (p / 2) / t ^ (1 + q)) =
        ENNReal.ofReal c * ENNReal.ofReal |a - b| ^ q := by
  obtain ⟨c, hc, hphase⟩ := phaseH_identity hq0 hqp
  refine ⟨c, hc, fun a b => ?_⟩
  by_cases hab : a = b
  · subst hab
    have hp0 : 0 < p := by linarith
    simp [ENNReal.zero_rpow_of_pos hq0, Real.zero_rpow (div_pos hp0 two_pos).ne']
  have hnn : 0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))] fun t : ℝ =>
      ((Real.cos (t * a) - Real.cos (t * b)) ^ 2 +
        (Real.sin (t * a) - Real.sin (t * b)) ^ 2) ^ (p / 2) / t ^ (1 + q) :=
    (MeasureTheory.ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun t ht =>
      div_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (le_of_lt ht) _))
  have hint : MeasureTheory.IntegrableOn (fun t : ℝ =>
      ((Real.cos (t * a) - Real.cos (t * b)) ^ 2 +
        (Real.sin (t * a) - Real.sin (t * b)) ^ 2) ^ (p / 2) / t ^ (1 + q)) (Set.Ioi 0) := by
    by_contra hni
    have h0 := MeasureTheory.integral_undef hni
    rw [hphase a b] at h0
    have : 0 < c * |a - b| ^ q :=
      mul_pos hc (Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hab)) _)
    linarith
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint hnn, hphase a b,
    ENNReal.ofReal_mul hc.le, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0.le]

theorem sq_add_sq_rpow_le {a b p : ℝ} (hp : 0 ≤ p) :
    (a ^ 2 + b ^ 2) ^ (p / 2) ≤ 2 ^ (p / 2) * (|a| ^ p + |b| ^ p) := by
  have hM0 : 0 ≤ max |a| |b| := le_max_of_le_left (abs_nonneg a)
  have hM : a ^ 2 + b ^ 2 ≤ 2 * (max |a| |b|) ^ 2 := by
    have h1 : a ^ 2 ≤ (max |a| |b|) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) 2
    have h2 : b ^ 2 ≤ (max |a| |b|) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) 2
    linarith
  have e : ((max |a| |b|) ^ 2) ^ (p / 2) = (max |a| |b|) ^ p := by
    rw [← Real.rpow_two, ← Real.rpow_mul hM0]
    congr 1
    ring
  calc (a ^ 2 + b ^ 2) ^ (p / 2) ≤ (2 * (max |a| |b|) ^ 2) ^ (p / 2) :=
        Real.rpow_le_rpow (by positivity) hM (by linarith)
    _ = 2 ^ (p / 2) * (max |a| |b|) ^ p := by
        rw [Real.mul_rpow (by norm_num) (by positivity), e]
    _ ≤ 2 ^ (p / 2) * (|a| ^ p + |b| ^ p) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rcases max_choice |a| |b| with h | h <;> rw [h] <;>
          linarith [Real.rpow_nonneg (abs_nonneg a) p, Real.rpow_nonneg (abs_nonneg b) p]

theorem abs_rpow_le_sq_add_sq {a b p : ℝ} (hp : 0 ≤ p) : |a| ^ p ≤ (a ^ 2 + b ^ 2) ^ (p / 2) := by
  calc |a| ^ p = (|a| ^ 2) ^ (p / 2) := by
        rw [← Real.rpow_two, ← Real.rpow_mul (abs_nonneg a)]
        congr 1
        ring
    _ = (a ^ 2) ^ (p / 2) := by rw [sq_abs]
    _ ≤ (a ^ 2 + b ^ 2) ^ (p / 2) :=
        Real.rpow_le_rpow (sq_nonneg _) (by nlinarith [sq_nonneg b]) (by linarith)

theorem abs_cos_sub_one_le (θ : ℝ) : |Real.cos θ - 1| ≤ |θ| := by
  rw [abs_sub_comm, abs_of_nonneg (by linarith [Real.cos_le_one θ])]
  have h1 := Real.one_sub_sq_div_two_le_cos (x := θ)
  have h2 := Real.neg_one_le_cos θ
  rcases le_or_gt |θ| 2 with h | h
  · have hs : θ ^ 2 = |θ| ^ 2 := (sq_abs θ).symm
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (abs_nonneg θ)]
  · linarith

variable {V : Type} (m : V → ℝ≥0)

/-- If `|g| ≤ 2` and `|g| ≤ C|f|` with `f ∈ ℓ^q`, `q ≤ p`, then `g ∈ ℓ^p`. -/
theorem memEllp_of_le {p q : ℝ} (hq0 : 0 < q) (hqp : q ≤ p) {f g : V → ℝ}
    (hf : MemEllp m q f) {C : ℝ} (hC : 0 ≤ C) (hg2 : ∀ x, |g x| ≤ 2)
    (hgf : ∀ x, |g x| ≤ C * |f x|) : MemEllp m p g := by
  have hp0 : 0 < p := by linarith
  unfold MemEllp ellpNorm at *
  have hfin : ∑' x, ENNReal.ofReal |f x| ^ q * (m x : ℝ≥0∞) < ⊤ := by
    have := hf
    rwa [ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.mpr hq0)] at this
  apply ENNReal.rpow_lt_top_of_nonneg (one_div_pos.mpr hp0).le
  refine ne_of_lt (lt_of_le_of_lt (tsum_le_tsum fun x => ?_)
    (?_ : ∑' x, ENNReal.ofReal (2 ^ (p - q) * C ^ q) *
      (ENNReal.ofReal |f x| ^ q * (m x : ℝ≥0∞)) < ⊤))
  · rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (zero_le)
    rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0.le,
      ← ENNReal.ofReal_mul (p := 2 ^ (p - q) * C ^ q)
        (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hC _))]
    apply ENNReal.ofReal_le_ofReal
    have hgx := abs_nonneg (g x)
    calc |g x| ^ p = |g x| ^ (p - q) * |g x| ^ q := by
          rw [← Real.rpow_add' hgx (by linarith), sub_add_cancel]
      _ ≤ 2 ^ (p - q) * (C * |f x|) ^ q :=
          mul_le_mul (Real.rpow_le_rpow hgx (hg2 x) (by linarith))
            (Real.rpow_le_rpow hgx (hgf x) hq0.le) (Real.rpow_nonneg hgx _)
            (Real.rpow_nonneg (by norm_num) _)
      _ = 2 ^ (p - q) * C ^ q * |f x| ^ q := by
          rw [Real.mul_rpow hC (abs_nonneg _)]
          ring
  · rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin

theorem Nfun_rpow_eq' (k : ℕ → V → V → ℝ≥0∞) {r : ℝ} (hr : 0 < r) (n : ℕ) (g : V → ℝ) :
    Nfun m k r n g ^ r = ∑' x, ∑' y, ENNReal.ofReal |g x - g y| ^ r *
      (k n x y * (m x : ℝ≥0∞) * (m y : ℝ≥0∞)) := by
  rw [Nfun, ← ENNReal.rpow_mul, one_div_mul_cancel hr.ne', ENNReal.rpow_one]

/-- `|e^{ita} - e^{itb}|^p` in real form. -/
noncomputable def phaseB (p : ℝ) (f : V → ℝ) (t : ℝ) (x y : V) : ℝ :=
  ((Real.cos (t * f x) - Real.cos (t * f y)) ^ 2 +
    (Real.sin (t * f x) - Real.sin (t * f y)) ^ 2) ^ (p / 2)

/-- Transfer of a functional inequality from exponent `p` to exponent `q < p`
(proof of Proposition 7.3): if `L 𝒩_{p,j}^p ≤ K 𝒩_{p,l}^p` on `ℓ^p`, then
`L 𝒩_{q,j}^q ≤ 2^{p/2}·2·K 𝒩_{q,l}^q` on `ℓ^q`. -/
theorem Nfun_transfer [Countable V] (k : ℕ → V → V → ℝ≥0∞) {p q : ℝ} (hq0 : 0 < q)
    (hqp : q < p) (j l : ℕ) {L K : ℝ≥0∞} (hL : L ≠ ⊤) (hK : K ≠ ⊤)
    (h : ∀ g : V → ℝ, MemEllp m p g → L * Nfun m k p j g ^ p ≤ K * Nfun m k p l g ^ p)
    (f : V → ℝ) (hf : MemEllp m q f) :
    L * Nfun m k q j f ^ q ≤ ENNReal.ofReal (2 ^ (p / 2)) * 2 * K * Nfun m k q l f ^ q := by
  have hp0 : 0 < p := by linarith
  obtain ⟨c, hc, hphase⟩ := phaseH_lintegral hq0 hqp
  have hph : ∀ x y, ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (phaseB p f t x y / t ^ (1 + q)) =
      ENNReal.ofReal c * ENNReal.ofReal |f x - f y| ^ q := fun x y => hphase (f x) (f y)
  have hB0 : ∀ t x y, 0 ≤ phaseB p f t x y := fun t x y => Real.rpow_nonneg (by positivity) _
  have hmeas : ∀ x y, Measurable fun t : ℝ => ENNReal.ofReal (phaseB p f t x y / t ^ (1 + q)) :=
    fun x y => Measurable.ennreal_ofReal (by unfold phaseB; fun_prop)
  set Φ : ℕ → ℝ → ℝ≥0∞ := fun n t => ∑' x, ∑' y, ENNReal.ofReal (phaseB p f t x y) * (k n x y * (m x : ℝ≥0∞) * (m y : ℝ≥0∞))
    with hΦ
  have hrep : ∀ n, ENNReal.ofReal c * Nfun m k q n f ^ q =
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal ((t ^ (1 + q))⁻¹) * Φ n t := by
    intro n
    rw [Nfun_rpow_eq' m k hq0, ← ENNReal.tsum_mul_left]
    calc ∑' x, ENNReal.ofReal c * ∑' y, ENNReal.ofReal |f x - f y| ^ q *
          (k n x y * (m x : ℝ≥0∞) * (m y : ℝ≥0∞))
        = ∑' x, ∑' y, (∫⁻ t in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (phaseB p f t x y / t ^ (1 + q))) * (k n x y * (m x : ℝ≥0∞) * (m y : ℝ≥0∞)) := by
          refine tsum_congr fun x => ?_
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun y => ?_
          rw [hph x y]
          ring
      _ = ∑' x, ∑' y, ∫⁻ t in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (phaseB p f t x y / t ^ (1 + q)) * (k n x y * (m x : ℝ≥0∞) * (m y : ℝ≥0∞)) := by
          refine tsum_congr fun x => tsum_congr fun y => ?_
          rw [MeasureTheory.lintegral_mul_const _ (hmeas x y)]
      _ = ∫⁻ t in Set.Ioi (0 : ℝ), ∑' x, ∑' y,
            ENNReal.ofReal (phaseB p f t x y / t ^ (1 + q)) * (k n x y * (m x : ℝ≥0∞) * (m y : ℝ≥0∞)) := by
          rw [MeasureTheory.lintegral_tsum (fun x =>
            (Measurable.tsum fun y => (hmeas x y).mul_const _).aemeasurable)]
          refine tsum_congr fun x => ?_
          rw [MeasureTheory.lintegral_tsum (fun y => ((hmeas x y).mul_const _).aemeasurable)]
      _ = _ := by
          refine MeasureTheory.lintegral_congr fun t => ?_
          simp only [hΦ]
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun x => ?_
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun y => ?_
          rw [div_eq_mul_inv, ENNReal.ofReal_mul (hB0 t x y)]
          ring
  set κ : ℝ≥0∞ := ENNReal.ofReal (2 ^ (p / 2)) with hκ
  set u : ℝ → V → ℝ := fun t x => Real.cos (t * f x) - 1 with hu
  set v : ℝ → V → ℝ := fun t x => Real.sin (t * f x) with hv
  have hmu : ∀ t, MemEllp m p (u t) := fun t =>
    memEllp_of_le m hq0 hqp.le hf (abs_nonneg t)
      (fun x => abs_le.mpr ⟨by linarith [Real.neg_one_le_cos (t * f x)],
        by linarith [Real.cos_le_one (t * f x)]⟩)
      (fun x => (abs_cos_sub_one_le _).trans_eq (abs_mul _ _))
  have hmv : ∀ t, MemEllp m p (v t) := fun t =>
    memEllp_of_le m hq0 hqp.le hf (abs_nonneg t)
      (fun x => (Real.abs_sin_le_one _).trans (by norm_num))
      (fun x => (Real.abs_sin_le_abs (x := t * f x)).trans_eq (abs_mul _ _))
  have hdu : ∀ t x y, |u t x - u t y| = |Real.cos (t * f x) - Real.cos (t * f y)| := by
    intro t x y
    simp only [hu, sub_sub_sub_cancel_right]
  have hdv : ∀ t x y, |v t x - v t y| = |Real.sin (t * f x) - Real.sin (t * f y)| :=
    fun t x y => rfl
  have hpt1 : ∀ t x y, ENNReal.ofReal (phaseB p f t x y) ≤
      κ * (ENNReal.ofReal |u t x - u t y| ^ p + ENNReal.ofReal |v t x - v t y| ^ p) := by
    intro t x y
    rw [hdu, hdv, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le,
      ← ENNReal.ofReal_add (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _),
      hκ, ← ENNReal.ofReal_mul (p := 2 ^ (p / 2)) (Real.rpow_nonneg (by norm_num) _)]
    exact ENNReal.ofReal_le_ofReal (sq_add_sq_rpow_le hp0.le)
  have hpt2 : ∀ t x y,
      ENNReal.ofReal |u t x - u t y| ^ p + ENNReal.ofReal |v t x - v t y| ^ p ≤
        2 * ENNReal.ofReal (phaseB p f t x y) := by
    intro t x y
    rw [hdu, hdv, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le,
      ← ENNReal.ofReal_add (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _),
      ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (p := 2) (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    have h1 := abs_rpow_le_sq_add_sq (a := Real.cos (t * f x) - Real.cos (t * f y))
      (b := Real.sin (t * f x) - Real.sin (t * f y)) hp0.le
    have h2 := abs_rpow_le_sq_add_sq (a := Real.sin (t * f x) - Real.sin (t * f y))
      (b := Real.cos (t * f x) - Real.cos (t * f y)) hp0.le
    rw [add_comm ((Real.sin (t * f x) - Real.sin (t * f y)) ^ 2)] at h2
    simp only [phaseB]
    linarith
  have hsplit : ∀ n t, ∑' x, ∑' y, (κ * (ENNReal.ofReal |u t x - u t y| ^ p +
      ENNReal.ofReal |v t x - v t y| ^ p)) * (k n x y * (m x : ℝ≥0∞) * (m y : ℝ≥0∞)) =
      κ * (Nfun m k p n (u t) ^ p + Nfun m k p n (v t) ^ p) := by
    intro n t
    rw [Nfun_rpow_eq' m k hp0, Nfun_rpow_eq' m k hp0]
    have e : ∀ x y, (κ * (ENNReal.ofReal |u t x - u t y| ^ p +
        ENNReal.ofReal |v t x - v t y| ^ p)) * (k n x y * (m x : ℝ≥0∞) * (m y : ℝ≥0∞)) =
        κ * (ENNReal.ofReal |u t x - u t y| ^ p * (k n x y * (m x : ℝ≥0∞) * (m y : ℝ≥0∞))) +
          κ * (ENNReal.ofReal |v t x - v t y| ^ p * (k n x y * (m x : ℝ≥0∞) * (m y : ℝ≥0∞))) := fun x y => by ring
    simp_rw [e, tsum_add, ENNReal.tsum_mul_left]
    rw [mul_add]
  have hsplit2 : ∀ n t, Nfun m k p n (u t) ^ p + Nfun m k p n (v t) ^ p ≤ 2 * Φ n t := by
    intro n t
    rw [Nfun_rpow_eq' m k hp0, Nfun_rpow_eq' m k hp0, ← tsum_add]
    simp only [hΦ]
    rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun x => ?_
    rw [← tsum_add, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun y => ?_
    calc ENNReal.ofReal |u t x - u t y| ^ p * (k n x y * (m x : ℝ≥0∞) * (m y : ℝ≥0∞)) +
          ENNReal.ofReal |v t x - v t y| ^ p * (k n x y * (m x : ℝ≥0∞) * (m y : ℝ≥0∞))
        = (ENNReal.ofReal |u t x - u t y| ^ p + ENNReal.ofReal |v t x - v t y| ^ p) *
            (k n x y * (m x : ℝ≥0∞) * (m y : ℝ≥0∞)) := by rw [add_mul]
      _ ≤ (2 * ENNReal.ofReal (phaseB p f t x y)) * (k n x y * (m x : ℝ≥0∞) * (m y : ℝ≥0∞)) :=
          mul_le_mul_of_nonneg_right (hpt2 t x y) (zero_le)
      _ = 2 * (ENNReal.ofReal (phaseB p f t x y) * (k n x y * (m x : ℝ≥0∞) * (m y : ℝ≥0∞))) := by ring
  have hcomb : ∀ t, L * Φ j t ≤ κ * 2 * K * Φ l t := by
    intro t
    have hΦj : Φ j t ≤ κ * (Nfun m k p j (u t) ^ p + Nfun m k p j (v t) ^ p) := by
      rw [← hsplit j t]
      simp only [hΦ]
      exact tsum_le_tsum fun x => tsum_le_tsum fun y =>
        mul_le_mul_of_nonneg_right (hpt1 t x y) (zero_le)
    calc L * Φ j t ≤ L * (κ * (Nfun m k p j (u t) ^ p + Nfun m k p j (v t) ^ p)) :=
          mul_le_mul_of_nonneg_left hΦj (zero_le)
      _ = κ * (L * Nfun m k p j (u t) ^ p + L * Nfun m k p j (v t) ^ p) := by ring
      _ ≤ κ * (K * Nfun m k p l (u t) ^ p + K * Nfun m k p l (v t) ^ p) := by
          gcongr κ * (?_ + ?_)
          exacts [h _ (hmu t), h _ (hmv t)]
      _ = κ * K * (Nfun m k p l (u t) ^ p + Nfun m k p l (v t) ^ p) := by ring
      _ ≤ κ * K * (2 * Φ l t) := mul_le_mul_of_nonneg_left (hsplit2 l t) (zero_le)
      _ = κ * 2 * K * Φ l t := by ring
  have h0 : ENNReal.ofReal c ≠ 0 := by simpa using hc
  have hD : κ * 2 * K ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by norm_num)) hK
  rw [← ENNReal.mul_le_mul_iff_right h0 ENNReal.ofReal_ne_top]
  calc ENNReal.ofReal c * (L * Nfun m k q j f ^ q)
      = L * (ENNReal.ofReal c * Nfun m k q j f ^ q) := by ring
    _ = ∫⁻ t in Set.Ioi (0 : ℝ), L * (ENNReal.ofReal ((t ^ (1 + q))⁻¹) * Φ j t) := by
        rw [hrep j, MeasureTheory.lintegral_const_mul' _ _ hL]
    _ ≤ ∫⁻ t in Set.Ioi (0 : ℝ), κ * 2 * K * (ENNReal.ofReal ((t ^ (1 + q))⁻¹) * Φ l t) := by
        refine MeasureTheory.lintegral_mono fun t => ?_
        calc L * (ENNReal.ofReal ((t ^ (1 + q))⁻¹) * Φ j t)
            = ENNReal.ofReal ((t ^ (1 + q))⁻¹) * (L * Φ j t) := by ring
          _ ≤ ENNReal.ofReal ((t ^ (1 + q))⁻¹) * (κ * 2 * K * Φ l t) :=
              mul_le_mul_of_nonneg_left (hcomb t) (zero_le)
          _ = κ * 2 * K * (ENNReal.ofReal ((t ^ (1 + q))⁻¹) * Φ l t) := by ring
    _ = κ * 2 * K * (ENNReal.ofReal c * Nfun m k q l f ^ q) := by
        rw [MeasureTheory.lintegral_const_mul' _ _ hD, hrep l]
    _ = ENNReal.ofReal c * (κ * 2 * K * Nfun m k q l f ^ q) := by ring

/-- Proposition 7.3, `eq:P-p-comparison`: `P(p,α) ⇒ P(q, pα/q)` for
`1 ≤ q < p`, for any averaging kernel. -/
theorem propP_p_comparison [Countable V] (k : ℕ → V → V → ℝ≥0∞) {p q α : ℝ} (hq1 : 1 ≤ q)
    (hqp : q < p) (hP : PropP m k p α) : PropP m k q (p * α / q) := by
  obtain ⟨C, hC⟩ := hP
  have hq0 : 0 < q := by linarith
  have hp0 : 0 < p := by linarith
  have hq' : 0 ≤ 1 / q := (one_div_pos.mpr hq0).le
  have hroot : ∀ x : ℝ≥0∞, (x ^ q) ^ (1 / q) = x := fun x => by
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one]
  set κ : ℝ≥0∞ := ENNReal.ofReal (2 ^ (p / 2)) * 2 with hκ
  have hκt : κ ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by norm_num)
  have hfin : (κ * (C : ℝ≥0∞) ^ p) ^ (1 / q) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hq'
      (ENNReal.mul_ne_top hκt (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.coe_ne_top))
  refine ⟨((κ * (C : ℝ≥0∞) ^ p) ^ (1 / q)).toNNReal, fun f hf r hr => ?_⟩
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hrα : (r : ℝ≥0∞) ^ α ≠ ⊤ := by
    rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_rpow_of_pos hr0]
    exact ENNReal.ofReal_ne_top
  set K := ((C : ℝ≥0∞) * (r : ℝ≥0∞) ^ α) ^ p with hK
  have hKt : K ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hp0.le (ENNReal.mul_ne_top ENNReal.coe_ne_top hrα)
  have htr := Nfun_transfer m k hq0 hqp r 1 ENNReal.one_ne_top hKt (fun g hg => by
      rw [one_mul]
      calc Nfun m k p r g ^ p ≤ ((C : ℝ≥0∞) * (r : ℝ≥0∞) ^ α * Nfun m k p 1 g) ^ p :=
            ENNReal.rpow_le_rpow (hC g hg r hr) hp0.le
        _ = K * Nfun m k p 1 g ^ p := by rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le]) f hf
  rw [one_mul, ← hκ] at htr
  have eK : K = (C : ℝ≥0∞) ^ p * (r : ℝ≥0∞) ^ (α * p) := by
    rw [hK, ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul]
  rw [ENNReal.coe_toNNReal hfin]
  calc Nfun m k q r f = (Nfun m k q r f ^ q) ^ (1 / q) := (hroot _).symm
    _ ≤ (κ * K * Nfun m k q 1 f ^ q) ^ (1 / q) := ENNReal.rpow_le_rpow htr hq'
    _ = (κ * (C : ℝ≥0∞) ^ p) ^ (1 / q) * (r : ℝ≥0∞) ^ (p * α / q) * Nfun m k q 1 f := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hq', hroot, eK, ← mul_assoc,
          ENNReal.mul_rpow_of_nonneg _ _ hq', ← ENNReal.rpow_mul,
          show α * p * (1 / q) = p * α / q by ring]

/-- Proposition 7.3, `eq:WM-p-comparison`: `(WM_{p,α}) ⇒ (WM_{q,pα/q})` for
`1 ≤ q < p`, for any averaging kernel. -/
theorem weakMonotone_p_comparison [Countable V] (k : ℕ → V → V → ℝ≥0∞) {p q α : ℝ}
    (hq1 : 1 ≤ q) (hqp : q < p) (hW : WeakMonotone m k p α) :
    WeakMonotone m k q (p * α / q) := by
  obtain ⟨C, hC⟩ := hW
  have hq0 : 0 < q := by linarith
  have hp0 : 0 < p := by linarith
  have hq' : 0 ≤ 1 / q := (one_div_pos.mpr hq0).le
  have hroot : ∀ x : ℝ≥0∞, (x ^ q) ^ (1 / q) = x := fun x => by
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one]
  set κ : ℝ≥0∞ := ENNReal.ofReal (2 ^ (p / 2)) * 2 with hκ
  have hκt : κ ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by norm_num)
  have hfin : (κ * (C : ℝ≥0∞) ^ p) ^ (1 / q) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hq'
      (ENNReal.mul_ne_top hκt (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.coe_ne_top))
  refine ⟨((κ * (C : ℝ≥0∞) ^ p) ^ (1 / q)).toNNReal, fun f hf r s hs hsr => ?_⟩
  have hfinr : ∀ a : ℕ, 1 ≤ a → ∀ β : ℝ, (a : ℝ≥0∞) ^ β ≠ ⊤ := fun a ha β => by
    rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_rpow_of_pos (by exact_mod_cast ha)]
    exact ENNReal.ofReal_ne_top
  set L := ((s : ℝ≥0∞) ^ α) ^ p with hL
  set K := ((C : ℝ≥0∞) * (r : ℝ≥0∞) ^ α) ^ p with hK
  have hLt : L ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp0.le (hfinr s hs α)
  have hKt : K ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp0.le
    (ENNReal.mul_ne_top ENNReal.coe_ne_top (hfinr r (le_trans hs hsr) α))
  have htr := Nfun_transfer m k hq0 hqp r s hLt hKt (fun g hg => by
      calc L * Nfun m k p r g ^ p = ((s : ℝ≥0∞) ^ α * Nfun m k p r g) ^ p := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
        _ ≤ ((C : ℝ≥0∞) * (r : ℝ≥0∞) ^ α * Nfun m k p s g) ^ p :=
            ENNReal.rpow_le_rpow (hC g hg r s hs hsr) hp0.le
        _ = K * Nfun m k p s g ^ p := by rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le]) f hf
  rw [← hκ] at htr
  have eK : K = (C : ℝ≥0∞) ^ p * (r : ℝ≥0∞) ^ (α * p) := by
    rw [hK, ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul]
  have eL : L ^ (1 / q) = (s : ℝ≥0∞) ^ (p * α / q) := by
    rw [hL, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, show α * (p * (1 / q)) = p * α / q by ring]
  rw [ENNReal.coe_toNNReal hfin]
  have h1 : (L * Nfun m k q r f ^ q) ^ (1 / q) = (s : ℝ≥0∞) ^ (p * α / q) * Nfun m k q r f := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq', hroot, eL]
  calc (s : ℝ≥0∞) ^ (p * α / q) * Nfun m k q r f = (L * Nfun m k q r f ^ q) ^ (1 / q) := h1.symm
    _ ≤ (κ * K * Nfun m k q s f ^ q) ^ (1 / q) := ENNReal.rpow_le_rpow htr hq'
    _ = (κ * (C : ℝ≥0∞) ^ p) ^ (1 / q) * (r : ℝ≥0∞) ^ (p * α / q) * Nfun m k q s f := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hq', hroot, eK, ← mul_assoc,
          ENNReal.mul_rpow_of_nonneg _ _ hq', ← ENNReal.rpow_mul,
          show α * p * (1 / q) = p * α / q by ring]

end PComparison

end WeakMono
