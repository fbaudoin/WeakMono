import WeakMono.Basic.KernelPerimeterAndNash
import WeakMono.Basic.ExponentComparison
import WeakMono.Basic.TensorBalls

/-!
# Ball averaging kernels

Proposition 7.3 and the set criterion of Proposition 7.8 for ball averages.
-/

open scoped ENNReal NNReal
open MeasureTheory

noncomputable section

namespace WeakMono

namespace WeightedGraph

section GapsGraph

variable {V : Type} [DecidableEq V] (G : WeightedGraph V)

theorem Per_eq_tsum (A : Finset V) :
    G.Per (A : Set V) = ∑' x, ∑' y, if x ∈ A ∧ y ∉ A then (G.c x y : ℝ≥0∞) else 0 := by
  unfold Per
  rw [tsum_subtype (A : Set V) (fun x => ∑' y : ↥((A : Set V)ᶜ), (G.c x y : ℝ≥0∞))]
  refine tsum_congr fun x => ?_
  simp only [Set.indicator_apply]
  rw [tsum_subtype ((A : Set V)ᶜ) (fun y => (G.c x y : ℝ≥0∞))]
  by_cases hx : x ∈ A
  · simp only [Finset.mem_coe, hx, ite_true, true_and]
    refine tsum_congr fun y => ?_
    simp [Set.indicator_apply]
  · simp [hx]

/-- `‖∇_1 1_A‖_1 = 2 Per(A)` (Section 4.1, before `eq:heat-kernel-perimeter-comparison`). -/
theorem gradNorm_one_indicator (A : Finset V) :
    G.gradNorm 1 (fun x => if x ∈ A then 1 else 0) = 2 * G.Per (A : Set V) := by
  rw [gradNorm, div_one, ENNReal.rpow_one, G.Per_eq_tsum A]
  simp only [ENNReal.rpow_one]
  have e : ∀ x y, (G.c x y : ℝ≥0∞) *
      ENNReal.ofReal |(if x ∈ A then (1 : ℝ) else 0) - (if y ∈ A then 1 else 0)| =
      ENNReal.ofReal |(if x ∈ A then (1 : ℝ) else 0) - (if y ∈ A then 1 else 0)| *
        (G.c x y : ℝ≥0∞) := fun x y => mul_comm _ _
  rw [tsum_congr fun x => tsum_congr fun y => e x y, tsum_abs_indicator_sub A,
    ← ENNReal.tsum_mul_left]
  refine tsum_congr fun x => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun y => ?_
  split_ifs
  · rw [G.symm y x, two_mul]
  · simp

/-- `𝒩^H_{1,n}(1_A) = 2 ∑_{x ∈ A} P^n 1_{A^c}(x) m(x)` (proof of Proposition 7.8),
with `P^n 1_{A^c}(x) = ∑_{y ∉ A} π_n(x,y)`. -/
theorem NH_one_indicator_eq (A : Finset V) (n : ℕ) :
    G.NH 1 n (fun x => if x ∈ A then 1 else 0) =
      2 * ∑' x, ∑' y, if x ∈ A ∧ y ∉ A then (G.transN n x y : ℝ≥0∞) * G.m x else 0 := by
  rw [NH, Nfun_one_indicator, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun x => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun y => ?_
  split_ifs
  · have h1 := G.heatK_mul_m_mul_m n x y
    have h2 := G.heatK_mul_m_mul_m n y x
    have h3 := G.m_mul_transN n x y
    calc (G.heatK n x y + G.heatK n y x) * (G.m x : ℝ≥0∞) * (G.m y : ℝ≥0∞)
        = G.heatK n x y * (G.m x : ℝ≥0∞) * (G.m y : ℝ≥0∞) +
            G.heatK n y x * (G.m y : ℝ≥0∞) * (G.m x : ℝ≥0∞) := by ring
      _ = (G.transN n x y : ℝ≥0∞) * G.m x + (G.transN n y x : ℝ≥0∞) * G.m y := by rw [h1, h2]
      _ = 2 * ((G.transN n x y : ℝ≥0∞) * G.m x) := by
          rw [mul_comm (G.transN n y x : ℝ≥0∞), ← h3]
          ring
  · simp

/-- Proposition 7.8, first assertion, in the paper's form: under `inf m > 0`,
`α` is admissible for the heat kernel functionals at `p = 1` iff
`∑_{x ∈ A} P^n 1_{A^c}(x) m(x) ≤ C n^α Per(A)` uniformly over `n ≥ 1` and finite `A`. -/
theorem propP_one_iff_perimeter [Countable V] {α : ℝ} {m₀ : ℝ} (hm₀ : 0 < m₀)
    (hm : ∀ x, m₀ ≤ (G.m x : ℝ)) :
    PropP G.m G.heatK 1 α ↔ ∃ C : ℝ≥0, ∀ n : ℕ, 1 ≤ n → ∀ A : Finset V,
      ∑' x, ∑' y, (if x ∈ A ∧ y ∉ A then (G.transN n x y : ℝ≥0∞) * G.m x else 0) ≤
        C * (n : ℝ≥0∞) ^ α * G.Per (A : Set V) := by
  rw [propP_one_iff_sets (m := G.m) G.heatK hm₀ hm]
  have key : ∀ (n : ℕ) (A : Finset V) (C : ℝ≥0),
      (Nfun G.m G.heatK 1 n (fun x => if x ∈ A then 1 else 0) ≤
        C * (n : ℝ≥0∞) ^ α * Nfun G.m G.heatK 1 1 (fun x => if x ∈ A then 1 else 0)) ↔
      (∑' x, ∑' y, (if x ∈ A ∧ y ∉ A then (G.transN n x y : ℝ≥0∞) * G.m x else 0) ≤
        C * (n : ℝ≥0∞) ^ α * G.Per (A : Set V)) := by
    intro n A C
    have e1 : Nfun G.m G.heatK 1 n (fun x => if x ∈ A then 1 else 0) =
        2 * ∑' x, ∑' y, (if x ∈ A ∧ y ∉ A then (G.transN n x y : ℝ≥0∞) * G.m x else 0) :=
      G.NH_one_indicator_eq A n
    have e2 : Nfun G.m G.heatK 1 1 (fun x => if x ∈ A then 1 else 0) = 2 * G.Per (A : Set V) := by
      rw [← G.gradNorm_one_indicator A, ← G.NH_one one_pos]
      rfl
    rw [e1, e2, show (C : ℝ≥0∞) * (n : ℝ≥0∞) ^ α * (2 * G.Per (A : Set V)) =
      2 * ((C : ℝ≥0∞) * (n : ℝ≥0∞) ^ α * G.Per (A : Set V)) by ring]
    exact ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)
  constructor
  · rintro ⟨C, hC⟩
    exact ⟨C, fun n hn A => (key n A C).mp (hC n hn A)⟩
  · rintro ⟨C, hC⟩
    exact ⟨C, fun n hn A => (key n A C).mpr (hC n hn A)⟩

/-- `eq:strongly-recurrent-supported` at `p = 1`: `‖f‖_1 ≤ C m(Ω) ‖∇_1 f‖_1` for
`supp f ⊆ Ω` finite (from the `L¹` Sobolev inequality). -/
theorem supported_heat_sr_one [Countable V] {ε : ℝ≥0} (hLB : G.DiagLB ε) {df dw : ℝ}
    (hSG : G.SubGaussian df dw) (hdfw : df < dw) (hES : G.EdgeSmoothing ((dw - df) / dw)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : V → ℝ) (F : Finset V), (∀ y, f y ≠ 0 → y ∈ F) →
      G.gradNorm 1 f ≠ ⊤ →
      ∑ y ∈ F, |f y| * (G.m y : ℝ) ≤ C * (∑ y ∈ F, (G.m y : ℝ)) * (G.gradNorm 1 f).toReal := by
  obtain ⟨C, hC⟩ := G.linfty_sobolev_heat hLB hSG hdfw hES
  refine ⟨C, C.2, fun f F hF hg => ?_⟩
  have hf : MemEllp G.m 1 f := memEllp_of_finsupp (m := G.m) one_pos F hF
  have hpt : ∀ y, |f y| ≤ C * (G.gradNorm 1 f).toReal := fun y => by
    have h := hC f hf y
    have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hg) h
    rwa [ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_mul, ENNReal.coe_toReal] at h'
  calc ∑ y ∈ F, |f y| * (G.m y : ℝ) ≤ ∑ y ∈ F, C * (G.gradNorm 1 f).toReal * (G.m y : ℝ) :=
        Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (hpt y) (by positivity)
    _ = C * (∑ y ∈ F, (G.m y : ℝ)) * (G.gradNorm 1 f).toReal := by
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun y _ => by ring

/-- The ball averaging kernel at radius `r` (index `0`), paired with the one-step heat kernel
(index `1`), so that `ℬ_{p,r} = 𝒩_{p,0}` and `‖∇_p ·‖_p = 𝒩_{p,1}` for one kernel family. -/
noncomputable def ballK (r : ℝ) : ℕ → V → V → ℝ≥0∞ := fun n x y =>
  if n = 0 then (if (G.dist x y : ℝ) ≤ r then (G.Vol x r)⁻¹ else 0) else G.heatK n x y

theorem Bfun_eq_Nfun_ballK {p : ℝ} (hp : 0 < p) (r : ℝ) (f : V → ℝ) :
    G.Bfun p r f = Nfun G.m (G.ballK r) p 0 f := by
  have e : G.Bfun p r f ^ p = ∑' x, ∑' y, ENNReal.ofReal |f x - f y| ^ p *
      (G.ballK r 0 x y * (G.m x : ℝ≥0∞) * (G.m y : ℝ≥0∞)) := by
    rw [G.Bfun_rpow_ballW hp]
    refine tsum_congr fun x => tsum_congr fun y => ?_
    simp only [ballW, ballK, ite_true]
    split_ifs
    · rw [div_eq_mul_inv]
      ring
    · simp
  rw [Nfun, ← e, ← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]

theorem gradNorm_eq_Nfun_ballK {p : ℝ} (hp : 0 < p) (r : ℝ) (f : V → ℝ) :
    G.gradNorm p f = Nfun G.m (G.ballK r) p 1 f := by
  rw [← G.NH_one hp]
  rfl

/-- Proposition 7.3 for the ball averaged functionals: admissibility of `α` at
`p` implies admissibility of `pα/q` at `q`, for `1 ≤ q < p`. -/
theorem ballAdmissible_p_comparison [Countable V] {p q α : ℝ} (hq1 : 1 ≤ q) (hqp : q < p)
    (hB : G.BallAdmissible p α) : G.BallAdmissible q (p * α / q) := by
  obtain ⟨C, hC⟩ := hB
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
  have hr0 : 0 < r := by linarith
  set K := ((C : ℝ≥0∞) * ENNReal.ofReal (r ^ α)) ^ p with hK
  have hKt : K ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hp0.le (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top)
  have htr := Nfun_transfer (m := G.m) (G.ballK r) hq0 hqp 0 1 ENNReal.one_ne_top hKt
    (fun g hg => by
      rw [one_mul, ← G.Bfun_eq_Nfun_ballK hp0, ← G.gradNorm_eq_Nfun_ballK hp0]
      calc G.Bfun p r g ^ p ≤ ((C : ℝ≥0∞) * ENNReal.ofReal (r ^ α) * G.gradNorm p g) ^ p :=
            ENNReal.rpow_le_rpow (hC g hg r hr) hp0.le
        _ = K * G.gradNorm p g ^ p := by rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le]) f hf
  rw [one_mul, ← hκ, ← G.Bfun_eq_Nfun_ballK hq0, ← G.gradNorm_eq_Nfun_ballK hq0] at htr
  have eK : K = (C : ℝ≥0∞) ^ p * ENNReal.ofReal (r ^ α) ^ p := by
    rw [hK, ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
  have er : (ENNReal.ofReal (r ^ α) ^ p) ^ (1 / q) = ENNReal.ofReal (r ^ (p * α / q)) := by
    rw [← ENNReal.rpow_mul, ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hr0.le _)
      (by positivity), ← Real.rpow_mul hr0.le, show α * (p * (1 / q)) = p * α / q by ring]
  rw [ENNReal.coe_toNNReal hfin]
  calc G.Bfun q r f = (G.Bfun q r f ^ q) ^ (1 / q) := (hroot _).symm
    _ ≤ (κ * K * G.gradNorm q f ^ q) ^ (1 / q) := ENNReal.rpow_le_rpow htr hq'
    _ = (κ * (C : ℝ≥0∞) ^ p) ^ (1 / q) * (ENNReal.ofReal (r ^ α) ^ p) ^ (1 / q) *
          G.gradNorm q f := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hq', hroot, eK, ← mul_assoc,
          ENNReal.mul_rpow_of_nonneg _ _ hq']
    _ = (κ * (C : ℝ≥0∞) ^ p) ^ (1 / q) * ENNReal.ofReal (r ^ (p * α / q)) * G.gradNorm q f := by
        rw [er]

/-- `eq:critical-p-comparison` (ball half), including empty admissibility. -/
theorem critB_p_comparison [Countable V] {p q : ℝ} (hq1 : 1 ≤ q) (hqp : q < p) :
    (q : EReal) * G.critB q ≤ (p : EReal) * G.critB p := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  by_cases hne : ∃ a : ℝ, 0 ≤ a ∧ G.BallAdmissible p a
  · obtain ⟨a, ha, hA⟩ := hne
    have hneQ : ∃ b : ℝ, 0 ≤ b ∧ G.BallAdmissible q b :=
      ⟨p * a / q, by positivity, G.ballAdmissible_p_comparison hq1 hqp hA⟩
    rw [G.critB_eq_coe_critBReal ⟨a, ha, hA⟩, G.critB_eq_coe_critBReal hneQ,
      ← EReal.coe_mul, ← EReal.coe_mul, EReal.coe_le_coe_iff]
    have h : q * G.critBReal q / p ≤ G.critBReal p := by
      refine le_csInf ⟨a, ha, hA⟩ fun b hb => ?_
      have h1 : G.critBReal q ≤ p * b / q :=
        csInf_le ⟨0, fun _ hc => hc.1⟩
          ⟨div_nonneg (mul_nonneg hp0.le hb.1) hq0.le, G.ballAdmissible_p_comparison hq1 hqp hb.2⟩
      rw [div_le_iff₀ hp0]
      rw [le_div_iff₀ hq0] at h1
      linarith
    rwa [div_le_iff₀ hp0, mul_comm (G.critBReal p)] at h
  · rw [G.critB_eq_top_of_no_admissible hne, EReal.coe_mul_top_of_pos hp0]
    exact le_top

/-- `eq:critical-p-comparison` (heat half): `q α_q^H ≤ p α_p^H`. -/
theorem critH_p_comparison [Countable V] {p q : ℝ} (hq1 : 1 ≤ q) (hqp : q < p) :
    q * G.critH q ≤ p * G.critH p := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have h : q * G.critH q / p ≤ G.critH p := by
    refine G.le_critH zero_le_one (G.heat_propP_one (by linarith)) fun b hb hB => ?_
    have h1 := G.critH_le (by positivity) (propP_p_comparison (m := G.m) G.heatK hq1 hqp hB)
    rw [div_le_iff₀ hp0]
    rw [le_div_iff₀ hq0] at h1
    linarith
  rw [div_le_iff₀ hp0] at h
  linarith

/-- Proposition 7.8, ball half: under `inf m > 0`, `α` is admissible for the ball
averaged functionals at `p = 1` iff `ℬ_{1,r}(1_A) ≤ C r^α Per(A)` for `r ≥ 1` and finite `A`. -/
theorem ballAdmissible_one_iff_perimeter [Countable V] {α m₀ : ℝ} (hm₀ : 0 < m₀)
    (hm : ∀ x, m₀ ≤ (G.m x : ℝ)) :
    G.BallAdmissible 1 α ↔ ∃ C : ℝ≥0, ∀ r : ℝ, 1 ≤ r → ∀ A : Finset V,
      G.Bfun 1 r (fun x => if x ∈ A then 1 else 0) ≤
        C * ENNReal.ofReal (r ^ α) * G.Per (A : Set V) := by
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨2 * C, fun r hr A => ?_⟩
    have hA : MemEllp G.m 1 (fun x => if x ∈ A then (1 : ℝ) else 0) :=
      memEllp_of_finsupp (m := G.m) one_pos A (fun y hy => by by_contra h; exact hy (by simp [h]))
    calc G.Bfun 1 r (fun x => if x ∈ A then 1 else 0)
        ≤ C * ENNReal.ofReal (r ^ α) * G.gradNorm 1 (fun x => if x ∈ A then 1 else 0) :=
          hC _ hA r hr
      _ = ((2 * C : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (r ^ α) * G.Per (A : Set V) := by
          rw [G.gradNorm_one_indicator A]
          push_cast
          ring
  · rintro ⟨C, hC⟩
    refine ⟨2 * C, fun f hf r hr => ?_⟩
    have hsets : ∀ A : Finset V,
        Nfun G.m (G.ballK r) 1 0 (fun x => if x ∈ A then 1 else 0) ≤
          (C * ENNReal.ofReal (r ^ α)) * Nfun G.m (G.ballK r) 1 1
            (fun x => if x ∈ A then 1 else 0) := by
      intro A
      rw [← G.Bfun_eq_Nfun_ballK one_pos, ← G.gradNorm_eq_Nfun_ballK one_pos,
        G.gradNorm_one_indicator A]
      calc G.Bfun 1 r (fun x => if x ∈ A then 1 else 0)
          ≤ C * ENNReal.ofReal (r ^ α) * G.Per (A : Set V) := hC r hr A
        _ ≤ C * ENNReal.ofReal (r ^ α) * (2 * G.Per (A : Set V)) :=
            mul_le_mul_of_nonneg_left (le_mul_of_one_le_left zero_le (by norm_num)) zero_le
    have h := Nfun_one_le_of_sets (m := G.m) (G.ballK r) 0 1
      (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top) hm₀ hm hsets f hf
    rw [← G.Bfun_eq_Nfun_ballK one_pos, ← G.gradNorm_eq_Nfun_ballK one_pos] at h
    calc G.Bfun 1 r f ≤ 2 * (C * ENNReal.ofReal (r ^ α)) * G.gradNorm 1 f := h
      _ = ((2 * C : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (r ^ α) * G.gradNorm 1 f := by
          push_cast
          ring

end GapsGraph

end WeightedGraph
end WeakMono
