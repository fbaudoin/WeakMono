import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.Monotone

/-!
# Averaging kernels

Section 2.1 of the paper: weighted `ℓ^p` norms, averaging kernels, the functionals `𝒩_{p,n}`,
property `P(p,α)`, weak monotonicity and the pseudo-Poincaré inequality.

Labels such as `eq:wBE` in the docstrings refer to the TeX source in `manuscript/`.
-/

open scoped ENNReal NNReal
open MeasureTheory

noncomputable section

namespace WeakMono

/-! ## Section 2: abstract averaging kernels on `(V, m)` -/

section Abstract

variable {V : Type} (m : V → ℝ≥0)

/-- `‖f‖_p = (∑_x |f(x)|^p m(x))^{1/p} ∈ [0, ∞]`. -/
def ellpNorm (p : ℝ) (f : V → ℝ) : ℝ≥0∞ :=
  (∑' x, ENNReal.ofReal |f x| ^ p * (m x : ℝ≥0∞)) ^ (1 / p)

/-- `f ∈ ℓ^p(V, m)`. -/
def MemEllp (p : ℝ) (f : V → ℝ) : Prop := ellpNorm m p f < ∞

/-- Normalization `eq:averaging-normalization`: `∑_y k_n(x,y) m(y) = 1`. -/
def IsAveraging (k : ℕ → V → V → ℝ≥0∞) : Prop :=
  ∀ n x, ∑' y, k n x y * (m y : ℝ≥0∞) = 1

/-- Averaging operator `eq:averaging-operator`: `K_n f(x) = ∑_y k_n(x,y) f(y) m(y)`. -/
def Kop (k : ℕ → V → V → ℝ≥0∞) (n : ℕ) (f : V → ℝ) (x : V) : ℝ :=
  ∑' y, (k n x y).toReal * f y * (m y : ℝ)

/-- Definition 2.1: `𝒩_{p,n}(f)`. -/
def Nfun (k : ℕ → V → V → ℝ≥0∞) (p : ℝ) (n : ℕ) (f : V → ℝ) : ℝ≥0∞ :=
  (∑' x, ∑' y, ENNReal.ofReal |f x - f y| ^ p *
      (k n x y * (m x : ℝ≥0∞) * (m y : ℝ≥0∞))) ^ (1 / p)

/-- Definition 2.1: `‖f‖_{p,α} = sup_{n ≥ 1} n^{-α} 𝒩_{p,n}(f)`. -/
def besov (k : ℕ → V → V → ℝ≥0∞) (p α : ℝ) (f : V → ℝ) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (_ : 1 ≤ n), ((n : ℝ≥0∞) ^ α)⁻¹ * Nfun m k p n f

/-- Definition 2.4: property `P(p, α)`, written without negative powers:
`𝒩_{p,r}(f) ≤ C r^α 𝒩_{p,1}(f)`. -/
def PropP (k : ℕ → V → V → ℝ≥0∞) (p α : ℝ) : Prop :=
  ∃ C : ℝ≥0, ∀ f : V → ℝ, MemEllp m p f → ∀ r : ℕ, 1 ≤ r →
    Nfun m k p r f ≤ C * (r : ℝ≥0∞) ^ α * Nfun m k p 1 f

/-- Definition 2.5: `(WM_{p,α})`, written as
`s^α 𝒩_{p,r}(f) ≤ C r^α 𝒩_{p,s}(f)` for `1 ≤ s ≤ r`. -/
def WeakMonotone (k : ℕ → V → V → ℝ≥0∞) (p α : ℝ) : Prop :=
  ∃ C : ℝ≥0, ∀ f : V → ℝ, MemEllp m p f → ∀ r s : ℕ, 1 ≤ s → s ≤ r →
    (s : ℝ≥0∞) ^ α * Nfun m k p r f ≤ C * (r : ℝ≥0∞) ^ α * Nfun m k p s f

/-- `P(p, α)` with its constant displayed. -/
def PropPWith (k : ℕ → V → V → ℝ≥0∞) (p α : ℝ) (C : ℝ≥0) : Prop :=
  ∀ f : V → ℝ, MemEllp m p f → ∀ r : ℕ, 1 ≤ r →
    Nfun m k p r f ≤ C * (r : ℝ≥0∞) ^ α * Nfun m k p 1 f

/-- `(WM_{p,α})` with its constant displayed. -/
def WeakMonotoneWith (k : ℕ → V → V → ℝ≥0∞) (p α : ℝ) (C : ℝ≥0) : Prop :=
  ∀ f : V → ℝ, MemEllp m p f → ∀ r s : ℕ, 1 ≤ s → s ≤ r →
    (s : ℝ≥0∞) ^ α * Nfun m k p r f ≤ C * (r : ℝ≥0∞) ^ α * Nfun m k p s f

theorem propP_iff_exists_with (k : ℕ → V → V → ℝ≥0∞) (p α : ℝ) :
    PropP m k p α ↔ ∃ C : ℝ≥0, PropPWith m k p α C := Iff.rfl

theorem weakMonotone_iff_exists_with (k : ℕ → V → V → ℝ≥0∞) (p α : ℝ) :
    WeakMonotone m k p α ↔ ∃ C : ℝ≥0, WeakMonotoneWith m k p α C := Iff.rfl

variable {m}

/-- `(WM_{p,α}) ⇒ P(p,α)`: take `s = 1`. -/
theorem WeakMonotone.propP {k : ℕ → V → V → ℝ≥0∞} {p α : ℝ}
    (h : WeakMonotone m k p α) : PropP m k p α := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C, fun f hf r hr => ?_⟩
  simpa using hC f hf r 1 le_rfl hr

/-- `P(p, α)` is monotone in `α`. -/
theorem PropP.mono {k : ℕ → V → V → ℝ≥0∞} {p α β : ℝ}
    (h : PropP m k p α) (hαβ : α ≤ β) : PropP m k p β := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C, fun f hf r hr => (hC f hf r hr).trans ?_⟩
  have h1 : (1 : ℝ≥0∞) ≤ r := by exact_mod_cast hr
  have hr' : (r : ℝ≥0∞) ^ α ≤ (r : ℝ≥0∞) ^ β := ENNReal.rpow_le_rpow_of_exponent_le h1 hαβ
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr' zero_le) zero_le

/-- Jensen's inequality for finite sums with total weight at most one. -/
theorem jensen_finset_sub {ι : Type*} (s : Finset ι) (w g : ι → ℝ≥0∞)
    (hw : ∑ i ∈ s, w i ≤ 1) {p : ℝ} (hp : 1 ≤ p) :
    (∑ i ∈ s, w i * g i) ^ p ≤ ∑ i ∈ s, w i * g i ^ p := by
  have hp0 : 0 < p := by linarith
  let w' : Option ι → ℝ≥0∞ := fun o => o.elim (1 - ∑ i ∈ s, w i) w
  let g' : Option ι → ℝ≥0∞ := fun o => o.elim 0 g
  have hsum : ∑ o ∈ s.insertNone, w' o = 1 := by
    rw [Finset.sum_insertNone]
    exact tsub_add_cancel_of_le hw
  have h := ENNReal.rpow_arith_mean_le_arith_mean_rpow (s := s.insertNone) w' g' hsum hp
  rw [Finset.sum_insertNone, Finset.sum_insertNone] at h
  simpa [w', g', ENNReal.zero_rpow_of_pos hp0] using h

/-- Jensen's inequality for series with total weight at most one. -/
theorem jensen_tsum {ι : Type*} (w g : ι → ℝ≥0∞) (hw : ∑' i, w i ≤ 1) {p : ℝ} (hp : 1 ≤ p) :
    (∑' i, w i * g i) ^ p ≤ ∑' i, w i * g i ^ p := by
  have hp0 : 0 < p := by linarith
  have hq : 0 ≤ 1 / p := (one_div_pos.mpr hp0).le
  have key : ∀ s : Finset ι, ∑ i ∈ s, w i * g i ≤ (∑' i, w i * g i ^ p) ^ (1 / p) := by
    intro s
    have hws : ∑ i ∈ s, w i ≤ 1 := (sum_le_tsum s).trans hw
    have h1 := jensen_finset_sub s w g hws hp
    have h2 : ∑ i ∈ s, w i * g i ^ p ≤ ∑' i, w i * g i ^ p := sum_le_tsum s
    calc ∑ i ∈ s, w i * g i = ((∑ i ∈ s, w i * g i) ^ p) ^ (1 / p) := by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
      _ ≤ (∑' i, w i * g i ^ p) ^ (1 / p) := ENNReal.rpow_le_rpow (h1.trans h2) hq
  rw [tsum_eq_iSup_sum]
  calc (⨆ s : Finset ι, ∑ i ∈ s, w i * g i) ^ p ≤ ((∑' i, w i * g i ^ p) ^ (1 / p)) ^ p :=
        ENNReal.rpow_le_rpow (iSup_le key) hp0.le
    _ = _ := by rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]

/-- Lemma 2.3 (i), well-definedness of `K_n f`: if `𝒩_{p,n}(f) < ∞` and
`m(x) > 0`, the series `K_n f(x) = ∑_y k_n(x,y) f(y) m(y)` converges absolutely. -/
theorem Kop_abs_lt_top {k : ℕ → V → V → ℝ≥0∞} (hk : IsAveraging m k) {p : ℝ} (hp : 1 ≤ p)
    (n : ℕ) (f : V → ℝ) (hN : Nfun m k p n f < ⊤) (x : V) (hx : m x ≠ 0) :
    ∑' y, k n x y * ENNReal.ofReal |f y| * (m y : ℝ≥0∞) < ⊤ := by
  have hp0 : 0 < p := by linarith
  obtain ⟨w, hw⟩ : ∃ w : V → ℝ≥0∞, ∀ y, w y = k n x y * (m y : ℝ≥0∞) := ⟨_, fun _ => rfl⟩
  have hw1 : ∑' y, w y = 1 := by
    simp_rw [hw]
    exact hk n x
  have hNp : Nfun m k p n f ^ p < ⊤ := ENNReal.rpow_lt_top_of_nonneg hp0.le hN.ne
  have hrow : (m x : ℝ≥0∞) * ∑' y, ENNReal.ofReal |f x - f y| ^ p * w y ≤
      Nfun m k p n f ^ p := by
    rw [Nfun, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
    calc (m x : ℝ≥0∞) * ∑' y, ENNReal.ofReal |f x - f y| ^ p * w y
        = ∑' y, ENNReal.ofReal |f x - f y| ^ p *
            (k n x y * (m x : ℝ≥0∞) * (m y : ℝ≥0∞)) := by
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun y => ?_
          rw [hw]
          ring
      _ ≤ _ := le_tsum (f := fun x' => ∑' y, ENNReal.ofReal |f x' - f y| ^ p *
            (k n x' y * (m x' : ℝ≥0∞) * (m y : ℝ≥0∞))) x
  have hIfin : ∑' y, ENNReal.ofReal |f x - f y| ^ p * w y < ⊤ := by
    have h1 := lt_of_le_of_lt hrow hNp
    by_contra hcon
    rw [not_lt, top_le_iff] at hcon
    rw [hcon, ENNReal.mul_top (ENNReal.coe_ne_zero.mpr hx)] at h1
    exact lt_irrefl _ h1
  have hJ : (∑' y, w y * ENNReal.ofReal |f x - f y|) ^ p ≤
      ∑' y, ENNReal.ofReal |f x - f y| ^ p * w y :=
    (jensen_tsum w (fun y => ENNReal.ofReal |f x - f y|) hw1.le hp).trans
      (le_of_eq (tsum_congr fun y => mul_comm _ _))
  have hJfin : ∑' y, w y * ENNReal.ofReal |f x - f y| < ⊤ := by
    by_contra hcon
    rw [not_lt, top_le_iff] at hcon
    rw [hcon, ENNReal.top_rpow_of_pos hp0] at hJ
    exact lt_irrefl _ (lt_of_le_of_lt hJ hIfin)
  calc ∑' y, k n x y * ENNReal.ofReal |f y| * (m y : ℝ≥0∞)
      = ∑' y, w y * ENNReal.ofReal |f y| := tsum_congr fun y => by rw [hw]; ring
    _ ≤ ∑' y, (w y * ENNReal.ofReal |f x| + w y * ENNReal.ofReal |f x - f y|) :=
        tsum_le_tsum fun y => by
          rw [← mul_add, ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
          refine mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal ?_) zero_le
          have := abs_sub_abs_le_abs_sub (f y) (f x)
          rw [abs_sub_comm (f y) (f x)] at this
          linarith
    _ = ENNReal.ofReal |f x| + ∑' y, w y * ENNReal.ofReal |f x - f y| := by
        rw [tsum_add, ENNReal.tsum_mul_right, hw1, one_mul]
    _ < ⊤ := ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, hJfin⟩

/-- Lemma 2.3 (i): under `𝒩_{p,n}(f) < ∞` and `m(x) > 0`, the real series
defining `K_n f(x)` is (absolutely) summable, so `Kop` is the paper's `K_n f(x)`. -/
theorem Kop_summable {k : ℕ → V → V → ℝ≥0∞} (hk : IsAveraging m k) {p : ℝ} (hp : 1 ≤ p)
    (n : ℕ) (f : V → ℝ) (hN : Nfun m k p n f < ⊤) (x : V) (hx : m x ≠ 0) :
    Summable fun y => |(k n x y).toReal * f y * (m y : ℝ)| := by
  have hs := ENNReal.summable_toReal (Kop_abs_lt_top hk hp n f hN x hx).ne
  refine hs.congr fun y => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _),
    ENNReal.coe_toReal, abs_mul, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg,
    abs_of_nonneg (NNReal.coe_nonneg _)]

/-- Lemma 2.3(i), pseudo-Poincaré: `‖f - K_n f‖_p ≤ 𝒩_{p,n}(f)`. -/
theorem ellpNorm_sub_Kop_le {k : ℕ → V → V → ℝ≥0∞} (hk : IsAveraging m k)
    {p : ℝ} (hp : 1 ≤ p) (n : ℕ) (f : V → ℝ) (hN : Nfun m k p n f < ∞) :
    ellpNorm m p (f - Kop m k n f) ≤ Nfun m k p n f := by
  have hp0 : 0 < p := by linarith
  have hq : 0 ≤ 1 / p := (one_div_pos.mpr hp0).le
  obtain ⟨w, hw⟩ : ∃ w : V → V → ℝ≥0∞, ∀ x y, w x y = k n x y * (m y : ℝ≥0∞) :=
    ⟨_, fun _ _ => rfl⟩
  have hw1 : ∀ x, ∑' y, w x y = 1 := fun x => by
    simp_rw [hw]
    exact hk n x
  have hwfin : ∀ x y, w x y ≠ ⊤ := fun x y =>
    ne_top_of_le_ne_top ENNReal.one_ne_top ((le_tsum (f := w x) y).trans (hw1 x).le)
  have key : ∀ x, ENNReal.ofReal |f x - Kop m k n f x| ^ p ≤
      ∑' y, ENNReal.ofReal |f x - f y| ^ p * w x y := by
    intro x
    by_cases hItop : ∑' y, ENNReal.ofReal |f x - f y| ^ p * w x y = ⊤
    · rw [hItop]
      exact le_top
    have hJp : (∑' y, w x y * ENNReal.ofReal |f x - f y|) ^ p ≤
        ∑' y, ENNReal.ofReal |f x - f y| ^ p * w x y := by
      calc (∑' y, w x y * ENNReal.ofReal |f x - f y|) ^ p
          ≤ ∑' y, w x y * ENNReal.ofReal |f x - f y| ^ p :=
            jensen_tsum (w x) (fun y => ENNReal.ofReal |f x - f y|) (hw1 x).le hp
        _ = _ := tsum_congr fun y => mul_comm _ _
    have hJtop : ∑' y, w x y * ENNReal.ofReal |f x - f y| ≠ ⊤ := by
      intro h
      rw [h, ENNReal.top_rpow_of_pos hp0] at hJp
      exact hItop (top_le_iff.mp hJp)
    have hwr0 : ∀ y, 0 ≤ (w x y).toReal := fun y => ENNReal.toReal_nonneg
    have hsum1 : Summable fun y => (w x y).toReal :=
      ENNReal.summable_toReal (by rw [hw1 x]; exact ENNReal.one_ne_top)
    have hsumJ : Summable fun y => (w x y).toReal * |f x - f y| := by
      refine (ENNReal.summable_toReal hJtop).congr fun y => ?_
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]
    have hnorm : Summable fun y => ‖(w x y).toReal * (f x - f y)‖ :=
      hsumJ.congr fun y => by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hwr0 y)]
    have hsumD : Summable fun y => (w x y).toReal * (f x - f y) := hnorm.of_norm
    have hsumF : Summable fun y => (w x y).toReal * f y :=
      ((hsum1.mul_right (f x)).sub hsumD).congr fun y => by ring
    have hK : Kop m k n f x = ∑' y, (w x y).toReal * f y := by
      simp only [Kop]
      refine tsum_congr fun y => ?_
      rw [hw, ENNReal.toReal_mul, ENNReal.coe_toReal]
      ring
    have htot : ∑' y, (w x y).toReal = 1 := by
      rw [← ENNReal.tsum_toReal_eq (hwfin x), hw1 x, ENNReal.toReal_one]
    have hdiff : f x - Kop m k n f x = ∑' y, (w x y).toReal * (f x - f y) := by
      rw [hK]
      have e1 : ∑' y, (w x y).toReal * (f x - f y) =
          ∑' y, (w x y).toReal * f x - ∑' y, (w x y).toReal * f y := by
        rw [← (hsum1.mul_right (f x)).tsum_sub hsumF]
        exact tsum_congr fun y => by ring
      rw [e1, tsum_mul_right, htot, one_mul]
    have hreal : |f x - Kop m k n f x| ≤ ∑' y, (w x y).toReal * |f x - f y| := by
      rw [hdiff, ← Real.norm_eq_abs]
      calc ‖∑' y, (w x y).toReal * (f x - f y)‖ ≤ ∑' y, ‖(w x y).toReal * (f x - f y)‖ :=
            norm_tsum_le_tsum_norm hnorm
        _ = ∑' y, (w x y).toReal * |f x - f y| :=
            tsum_congr fun y => by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hwr0 y)]
    have hofReal : ENNReal.ofReal (∑' y, (w x y).toReal * |f x - f y|) =
        ∑' y, w x y * ENNReal.ofReal |f x - f y| := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun y => mul_nonneg (hwr0 y) (abs_nonneg _)) hsumJ]
      refine tsum_congr fun y => ?_
      rw [ENNReal.ofReal_mul (hwr0 y), ENNReal.ofReal_toReal (hwfin x y)]
    calc ENNReal.ofReal |f x - Kop m k n f x| ^ p
        ≤ (∑' y, w x y * ENNReal.ofReal |f x - f y|) ^ p := by
          apply ENNReal.rpow_le_rpow _ hp0.le
          rw [← hofReal]
          exact ENNReal.ofReal_le_ofReal hreal
      _ ≤ _ := hJp
  unfold ellpNorm Nfun
  apply ENNReal.rpow_le_rpow _ hq
  refine tsum_le_tsum fun x => ?_
  calc ENNReal.ofReal |(f - Kop m k n f) x| ^ p * (m x : ℝ≥0∞)
      ≤ (∑' y, ENNReal.ofReal |f x - f y| ^ p * w x y) * (m x : ℝ≥0∞) :=
        mul_le_mul_of_nonneg_right (key x) zero_le
    _ = ∑' y, ENNReal.ofReal |f x - f y| ^ p * (k n x y * (m x : ℝ≥0∞) * (m y : ℝ≥0∞)) := by
        rw [← ENNReal.tsum_mul_right]
        refine tsum_congr fun y => ?_
        rw [hw]
        ring

/-- Lemma 2.3(ii), normal contraction. The hypothesis `Φ 0 = 0` of the
paper only serves to keep `Φ ∘ f ∈ ℓ^p`; the inequality itself does not need it. -/
theorem Nfun_comp_le (k : ℕ → V → V → ℝ≥0∞) {p : ℝ} (hp : 0 < p)
    {Φ : ℝ → ℝ} {L : ℝ≥0} (hΦ : LipschitzWith L Φ) (n : ℕ) (f : V → ℝ) :
    Nfun m k p n (Φ ∘ f) ≤ L * Nfun m k p n f := by
  unfold Nfun
  have hp' : 0 ≤ 1 / p := by positivity
  have key : ∀ x y, ENNReal.ofReal |Φ (f x) - Φ (f y)| ^ p ≤
      (L : ℝ≥0∞) ^ p * ENNReal.ofReal |f x - f y| ^ p := by
    intro x y
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hp.le]
    apply ENNReal.rpow_le_rpow _ hp.le
    have h := hΦ.dist_le_mul (f x) (f y)
    rw [Real.dist_eq, Real.dist_eq] at h
    calc ENNReal.ofReal |Φ (f x) - Φ (f y)| ≤ ENNReal.ofReal ((L : ℝ) * |f x - f y|) :=
          ENNReal.ofReal_le_ofReal h
      _ = (L : ℝ≥0∞) * ENNReal.ofReal |f x - f y| := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_coe_nnreal]
  calc (∑' x, ∑' y, ENNReal.ofReal |(Φ ∘ f) x - (Φ ∘ f) y| ^ p *
          (k n x y * (m x : ℝ≥0∞) * (m y : ℝ≥0∞))) ^ (1 / p)
      ≤ (∑' x, ∑' y, (L : ℝ≥0∞) ^ p * (ENNReal.ofReal |f x - f y| ^ p *
          (k n x y * (m x : ℝ≥0∞) * (m y : ℝ≥0∞)))) ^ (1 / p) := by
        apply ENNReal.rpow_le_rpow _ hp'
        refine tsum_le_tsum fun x => tsum_le_tsum fun y => ?_
        exact (mul_le_mul_of_nonneg_right (key x y) zero_le).trans_eq (mul_assoc _ _ _)
    _ = (L : ℝ≥0∞) * (∑' x, ∑' y, ENNReal.ofReal |f x - f y| ^ p *
          (k n x y * (m x : ℝ≥0∞) * (m y : ℝ≥0∞))) ^ (1 / p) := by
        simp_rw [ENNReal.tsum_mul_left]
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp', ← ENNReal.rpow_mul,
          mul_one_div_cancel hp.ne', ENNReal.rpow_one]

/-- `|1_{t < g x} - 1_{t < g y}| = 1_{[min, max)}(t)`. -/
theorem ofReal_abs_indicator_sub (g : V → ℝ) (t : ℝ) (x y : V) :
    ENNReal.ofReal |Set.indicator {z | t < g z} (fun _ => (1 : ℝ)) x -
        Set.indicator {z | t < g z} (fun _ => (1 : ℝ)) y| =
      (Set.Ico (min (g x) (g y)) (max (g x) (g y))).indicator (fun _ => (1 : ℝ≥0∞)) t := by
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, Set.mem_Ico, min_le_iff, lt_max_iff]
  by_cases ha : t < g x <;> by_cases hb : t < g y
  · simp [ha, hb, not_le.mpr ha, not_le.mpr hb]
  · simp [ha, hb, not_lt.mp hb]
  · simp [ha, hb, not_lt.mp ha]
  · simp [ha, hb, not_lt.mp ha, not_lt.mp hb]

/-- `∫_0^∞ 1_{[min(a,b), max(a,b))}(t) dt = |a - b|` for `a, b ≥ 0`. -/
theorem lintegral_Ioi_indicator_Ico {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∫⁻ t in Set.Ioi (0 : ℝ), (Set.Ico (min a b) (max a b)).indicator (fun _ => (1 : ℝ≥0∞)) t =
      ENNReal.ofReal |a - b| := by
  rw [lintegral_indicator_const measurableSet_Ico, one_mul,
    Measure.restrict_apply measurableSet_Ico]
  have hm : 0 ≤ min a b := le_min ha hb
  apply le_antisymm
  · calc volume (Set.Ico (min a b) (max a b) ∩ Set.Ioi 0)
        ≤ volume (Set.Ico (min a b) (max a b)) := measure_mono Set.inter_subset_left
      _ = ENNReal.ofReal |a - b| := by rw [Real.volume_Ico, max_sub_min_eq_abs']
  · calc ENNReal.ofReal |a - b| = volume (Set.Ioo (min a b) (max a b)) := by
          rw [Real.volume_Ioo, max_sub_min_eq_abs']
      _ ≤ volume (Set.Ico (min a b) (max a b) ∩ Set.Ioi 0) :=
          measure_mono fun t ht => ⟨⟨ht.1.le, ht.2⟩, lt_of_le_of_lt hm ht.1⟩

/-- Layer-cake identity at `p = 1` (proof of Corollary 2.10):
`𝒩_{1,n}(f) = ∫_0^∞ 𝒩_{1,n}(1_{f>t}) dt` for `f ≥ 0`. -/
theorem Nfun_one_coarea [Countable V] (k : ℕ → V → V → ℝ≥0∞) (n : ℕ) {f : V → ℝ}
    (hf : 0 ≤ f) :
    Nfun m k 1 n f =
      ∫⁻ t in Set.Ioi (0 : ℝ),
        Nfun m k 1 n (Set.indicator {x | t < f x} (fun _ => (1 : ℝ))) := by
  simp only [Nfun, div_one, ENNReal.rpow_one]
  simp_rw [ofReal_abs_indicator_sub f]
  have hmeas : ∀ x y, Measurable fun t : ℝ =>
      (Set.Ico (min (f x) (f y)) (max (f x) (f y))).indicator (fun _ => (1 : ℝ≥0∞)) t *
        (k n x y * (m x : ℝ≥0∞) * (m y : ℝ≥0∞)) :=
    fun x y => (measurable_const.indicator measurableSet_Ico).mul_const _
  rw [lintegral_tsum fun x => (Measurable.tsum fun y => hmeas x y).aemeasurable]
  congr 1; ext x
  rw [lintegral_tsum fun y => (hmeas x y).aemeasurable]
  congr 1; ext y
  rw [lintegral_mul_const _ (measurable_const.indicator measurableSet_Ico),
    lintegral_Ioi_indicator_Ico (hf x) (hf y)]

/-- Finitely supported approximation in `ℓ^p` (truncation to a finite set). -/
theorem exists_fin_approx {p : ℝ} (hp : 0 < p) {f : V → ℝ} (hf : MemEllp m p f) {δ : ℝ≥0∞}
    (hδ : 0 < δ) : ∃ g : V → ℝ, (Function.support g).Finite ∧
      ellpNorm m p (f - g) ≤ δ ∧ ellpNorm m p (g - f) ≤ δ := by
  classical
  have hq : 0 < 1 / p := one_div_pos.mpr hp
  by_cases hδtop : δ = ⊤
  · refine ⟨0, by simp, ?_, ?_⟩ <;> rw [hδtop] <;> exact le_top
  obtain ⟨F, hF⟩ : ∃ F : V → ℝ≥0∞, ∀ x, F x = ENNReal.ofReal |f x| ^ p * (m x : ℝ≥0∞) :=
    ⟨_, fun _ => rfl⟩
  have hA : ∑' x, F x < ⊤ := by
    have h := (ENNReal.rpow_lt_top_iff_of_pos hq).mp hf
    simp_rw [hF]
    exact h
  have hη : 0 < δ ^ p := ENNReal.rpow_pos hδ hδtop
  obtain ⟨S, hS⟩ : ∃ S : Finset V, ∑' x, (if x ∈ S then 0 else F x) ≤ δ ^ p := by
    by_cases hA0 : ∑' x, F x = 0
    · refine ⟨∅, ?_⟩
      simp only [Finset.notMem_empty, ite_false]
      rw [hA0]
      exact zero_le
    have hlt : ∑' x, F x - δ ^ p < ∑' x, F x := ENNReal.sub_lt_self hA.ne hA0 hη.ne'
    obtain ⟨S, hS⟩ := lt_iSup_iff.mp (hlt.trans_eq tsum_eq_iSup_sum)
    refine ⟨S, ?_⟩
    have hsplit : ∑' x, F x = ∑ x ∈ S, F x + ∑' x, (if x ∈ S then 0 else F x) := by
      have e1 : ∑' x, F x = ∑' x, (if x ∈ S then F x else 0) +
          ∑' x, (if x ∈ S then 0 else F x) := by
        rw [← tsum_add]
        exact tsum_congr fun x => by split_ifs <;> simp
      rw [e1, tsum_eq_sum (s := S) (fun x hx => ite_eq_right hx)]
      congr 1
      exact Finset.sum_congr rfl fun x hx => ite_eq_left hx
    have h1 : ∑' x, F x ≤ ∑ x ∈ S, F x + δ ^ p := tsub_le_iff_right.mp hS.le
    rw [hsplit] at h1
    have hfin : ∑ x ∈ S, F x ≠ ⊤ := ne_top_of_le_ne_top hA.ne (sum_le_tsum S)
    exact (ENNReal.add_le_add_iff_left hfin).mp h1
  have hroot : (δ ^ p) ^ (1 / p) = δ := by
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]
  refine ⟨fun x => if x ∈ S then f x else 0, ?_, ?_, ?_⟩
  · refine S.finite_toSet.subset fun x hx => ?_
    by_contra h
    exact hx (by simp only [Finset.mem_coe] at h; simp [h])
  · have e : ∀ x, ENNReal.ofReal |(f - fun x => if x ∈ S then f x else 0) x| ^ p *
        (m x : ℝ≥0∞) = if x ∈ S then 0 else F x := by
      intro x
      by_cases hx : x ∈ S <;> simp [hx, hF, ENNReal.zero_rpow_of_pos hp]
    unfold ellpNorm
    simp_rw [e]
    exact (ENNReal.rpow_le_rpow hS hq.le).trans_eq hroot
  · have e : ∀ x, ENNReal.ofReal |((fun x => if x ∈ S then f x else 0) - f) x| ^ p *
        (m x : ℝ≥0∞) = if x ∈ S then 0 else F x := by
      intro x
      by_cases hx : x ∈ S <;> simp [hx, hF, ENNReal.zero_rpow_of_pos hp, abs_neg]
    unfold ellpNorm
    simp_rw [e]
    exact (ENNReal.rpow_le_rpow hS hq.le).trans_eq hroot

/-- Truncations `f 1_{S'}` approximate `f` in `ℓ^p` uniformly over all `S' ⊇ S`. -/
theorem exists_trunc_approx [DecidableEq V] {p : ℝ} (hp : 0 < p) {f : V → ℝ} (hf : MemEllp m p f)
    {δ : ℝ≥0∞} (hδ : 0 < δ) : ∃ S : Finset V, ∀ S' : Finset V, S ⊆ S' →
      ellpNorm m p ((fun x => if x ∈ S' then f x else 0) - f) ≤ δ := by
  have hq : 0 < 1 / p := one_div_pos.mpr hp
  by_cases hδtop : δ = ⊤
  · exact ⟨∅, fun _ _ => by rw [hδtop]; exact le_top⟩
  obtain ⟨F, hF⟩ : ∃ F : V → ℝ≥0∞, ∀ x, F x = ENNReal.ofReal |f x| ^ p * (m x : ℝ≥0∞) :=
    ⟨_, fun _ => rfl⟩
  have hA : ∑' x, F x < ⊤ := by
    have h := (ENNReal.rpow_lt_top_iff_of_pos hq).mp hf
    simp_rw [hF]
    exact h
  have hη : 0 < δ ^ p := ENNReal.rpow_pos hδ hδtop
  obtain ⟨S, hS⟩ : ∃ S : Finset V, ∑' x, (if x ∈ S then 0 else F x) ≤ δ ^ p := by
    by_cases hA0 : ∑' x, F x = 0
    · refine ⟨∅, ?_⟩
      simp only [Finset.notMem_empty, ite_false]
      rw [hA0]
      exact zero_le
    have hlt : ∑' x, F x - δ ^ p < ∑' x, F x := ENNReal.sub_lt_self hA.ne hA0 hη.ne'
    obtain ⟨S, hS⟩ := lt_iSup_iff.mp (hlt.trans_eq tsum_eq_iSup_sum)
    refine ⟨S, ?_⟩
    have hsplit : ∑' x, F x = ∑ x ∈ S, F x + ∑' x, (if x ∈ S then 0 else F x) := by
      have e1 : ∑' x, F x = ∑' x, (if x ∈ S then F x else 0) +
          ∑' x, (if x ∈ S then 0 else F x) := by
        rw [← tsum_add]
        exact tsum_congr fun x => by split_ifs <;> simp
      rw [e1, tsum_eq_sum (s := S) (fun x hx => ite_eq_right hx)]
      congr 1
      exact Finset.sum_congr rfl fun x hx => ite_eq_left hx
    have h1 : ∑' x, F x ≤ ∑ x ∈ S, F x + δ ^ p := tsub_le_iff_right.mp hS.le
    rw [hsplit] at h1
    have hfin : ∑ x ∈ S, F x ≠ ⊤ := ne_top_of_le_ne_top hA.ne (sum_le_tsum S)
    exact (ENNReal.add_le_add_iff_left hfin).mp h1
  have hroot : (δ ^ p) ^ (1 / p) = δ := by
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]
  refine ⟨S, fun S' hSS' => ?_⟩
  have e : ∀ x, ENNReal.ofReal |((fun x => if x ∈ S' then f x else 0) - f) x| ^ p *
      (m x : ℝ≥0∞) = if x ∈ S' then 0 else F x := by
    intro x
    by_cases hx : x ∈ S' <;> simp [hx, hF, ENNReal.zero_rpow_of_pos hp, abs_neg]
  have hmono : ∑' x, (if x ∈ S' then 0 else F x) ≤ ∑' x, (if x ∈ S then 0 else F x) :=
    tsum_le_tsum fun x => by
      by_cases hx : x ∈ S'
      · rw [ite_eq_left hx]
        exact zero_le
      · rw [ite_eq_right hx, ite_eq_right (fun h => hx (hSS' h))]
  unfold ellpNorm
  simp_rw [e]
  exact (ENNReal.rpow_le_rpow (hmono.trans hS) hq.le).trans_eq hroot

end Abstract

/-- Minkowski's inequality for series in `[0, ∞]`. -/
theorem tsum_Lp_add_le {ι : Type*} {p : ℝ} (hp : 1 ≤ p) (f g : ι → ℝ≥0∞) :
    (∑' i, (f i + g i) ^ p) ^ (1 / p) ≤
      (∑' i, f i ^ p) ^ (1 / p) + (∑' i, g i ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  have hq : 0 ≤ 1 / p := (one_div_pos.mpr hp0).le
  set B := (∑' i, f i ^ p) ^ (1 / p) + (∑' i, g i ^ p) ^ (1 / p)
  have key : ∑' i, (f i + g i) ^ p ≤ B ^ p := by
    rw [tsum_eq_iSup_sum]
    refine iSup_le fun s => ?_
    have h := ENNReal.Lp_add_le (s := s) (f := f) (g := g) hp
    have hs1 : (∑ i ∈ s, f i ^ p) ^ (1 / p) ≤ (∑' i, f i ^ p) ^ (1 / p) :=
      ENNReal.rpow_le_rpow (sum_le_tsum s) hq
    have hs2 : (∑ i ∈ s, g i ^ p) ^ (1 / p) ≤ (∑' i, g i ^ p) ^ (1 / p) :=
      ENNReal.rpow_le_rpow (sum_le_tsum s) hq
    have h' : (∑ i ∈ s, (f i + g i) ^ p) ^ (1 / p) ≤ B := h.trans (add_le_add hs1 hs2)
    calc ∑ i ∈ s, (f i + g i) ^ p = ((∑ i ∈ s, (f i + g i) ^ p) ^ (1 / p)) ^ p := by
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
      _ ≤ B ^ p := ENNReal.rpow_le_rpow h' hp0.le
  calc (∑' i, (f i + g i) ^ p) ^ (1 / p) ≤ (B ^ p) ^ (1 / p) := ENNReal.rpow_le_rpow key hq
    _ = B := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]

/-- Triple series as a series over `V × V × V`. -/
theorem tsum_tsum_tsum_eq {V : Type*} (F : V → V → V → ℝ≥0∞) :
    ∑' x, ∑' y, ∑' z, F x y z = ∑' q : V × V × V, F q.1 q.2.1 q.2.2 := by
  have e1 : ∀ x, ∑' y, ∑' z, F x y z = ∑' yz : V × V, F x yz.1 yz.2 :=
    fun x => (tsum_prod (f := fun y z => F x y z)).symm
  simp_rw [e1]
  exact (tsum_prod (f := fun x (yz : V × V) => F x yz.1 yz.2)).symm

theorem abs_sub_le_abs_add_abs' (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  simpa using abs_sub_le a 0 b

theorem abs_add_le' (a b : ℝ) : |a + b| ≤ |a| + |b| := by
  simpa using abs_sub_le a 0 (-b)

/-- `(1-θ) ∑_{i<m} (i+1)^{-θ} ≤ m^{1-θ}` for `0 ≤ θ < 1` (Bernoulli's inequality). -/
theorem sum_range_rpow_neg_le {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1) (m : ℕ) :
    (1 - θ) * ∑ i ∈ Finset.range m, ((i : ℝ) + 1) ^ (-θ) ≤ (m : ℝ) ^ (1 - θ) := by
  have ha : 0 < 1 - θ := by linarith
  induction m with
  | zero =>
    simp only [Finset.sum_range_zero, mul_zero, Nat.cast_zero]
    exact Real.rpow_nonneg le_rfl _
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add]
    have hx0 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hs : -1 ≤ -1 / ((m : ℝ) + 1) := by
      rw [le_div_iff₀ hx0]
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
    have hb := rpow_one_add_le_one_add_mul_self hs ha.le (by linarith)
    have hm : ((m : ℝ) + 1) * (1 + -1 / ((m : ℝ) + 1)) = m := by
      field_simp
      ring
    have hnn : (0 : ℝ) ≤ 1 + -1 / ((m : ℝ) + 1) := by linarith
    have key : (m : ℝ) ^ (1 - θ) ≤
        ((m : ℝ) + 1) ^ (1 - θ) - (1 - θ) * ((m : ℝ) + 1) ^ (-θ) := by
      calc (m : ℝ) ^ (1 - θ)
          = ((m : ℝ) + 1) ^ (1 - θ) * (1 + -1 / ((m : ℝ) + 1)) ^ (1 - θ) := by
            rw [← Real.mul_rpow hx0.le hnn, hm]
        _ ≤ ((m : ℝ) + 1) ^ (1 - θ) * (1 + (1 - θ) * (-1 / ((m : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left hb (by positivity)
        _ = ((m : ℝ) + 1) ^ (1 - θ) -
              (1 - θ) * (((m : ℝ) + 1) ^ (1 - θ) / ((m : ℝ) + 1)) := by ring
        _ = _ := by rw [← Real.rpow_sub_one hx0.ne', show (1 - θ - 1 : ℝ) = -θ by ring]
    push_cast
    linarith

/-- Summation step in the proof of Lemma 4.11: a sequence with
`|f 0| ≤ 2M` and `|f (k+1)| ≤ C (k+1)^{-θ} M` has `|∑_{k ≤ m} f k| ≤ (2 + C/(1-θ)) (m+1)^{1-θ} M`. -/
theorem abs_sum_le_of_bounds {θ C M : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hC0 : 0 ≤ C)
    (hM0 : 0 ≤ M) (m : ℕ) (f : ℕ → ℝ) (h0 : |f 0| ≤ 2 * M)
    (hk : ∀ k ∈ Finset.range m, |f (k + 1)| ≤ C * ((k : ℝ) + 1) ^ (-θ) * M) :
    |∑ k ∈ Finset.range (m + 1), f k| ≤ (2 + C / (1 - θ)) * ((m + 1 : ℕ) : ℝ) ^ (1 - θ) * M := by
  have ha : 0 < 1 - θ := by linarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hn1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ (1 - θ) :=
    Real.one_le_rpow (by push_cast; linarith) ha.le
  have hS := sum_range_rpow_neg_le hθ0 hθ1 m
  have hmn : (m : ℝ) ^ (1 - θ) ≤ ((m + 1 : ℕ) : ℝ) ^ (1 - θ) :=
    Real.rpow_le_rpow hm0 (by push_cast; linarith) ha.le
  have hS' : ∑ i ∈ Finset.range m, ((i : ℝ) + 1) ^ (-θ) ≤
      ((m + 1 : ℕ) : ℝ) ^ (1 - θ) / (1 - θ) := by
    rw [le_div_iff₀ ha]
    exact (mul_comm _ _).trans_le (hS.trans hmn)
  rw [Finset.sum_range_succ']
  calc |∑ k ∈ Finset.range m, f (k + 1) + f 0|
      ≤ ∑ k ∈ Finset.range m, |f (k + 1)| + |f 0| :=
        (abs_add_le' _ _).trans (add_le_add (Finset.abs_sum_le_sum_abs _ _) le_rfl)
    _ ≤ ∑ k ∈ Finset.range m, C * ((k : ℝ) + 1) ^ (-θ) * M + 2 * M :=
        add_le_add (Finset.sum_le_sum hk) h0
    _ = C * M * ∑ k ∈ Finset.range m, ((k : ℝ) + 1) ^ (-θ) + 2 * M := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]
        ring
    _ ≤ C * M * (((m + 1 : ℕ) : ℝ) ^ (1 - θ) / (1 - θ)) +
          2 * M * ((m + 1 : ℕ) : ℝ) ^ (1 - θ) :=
        add_le_add (mul_le_mul_of_nonneg_left hS' (mul_nonneg hC0 hM0))
          (le_mul_of_one_le_right (by linarith) hn1)
    _ = (2 + C / (1 - θ)) * ((m + 1 : ℕ) : ℝ) ^ (1 - θ) * M := by ring

theorem sum5_comm {V : Type*} (S T : Finset V) (K : Finset ℕ) (g : V → V → ℕ → V → V → ℝ) :
    ∑ u ∈ S, ∑ v ∈ S, ∑ k ∈ K, ∑ a ∈ T, ∑ b ∈ T, g u v k a b =
      ∑ k ∈ K, ∑ a ∈ T, ∑ b ∈ T, ∑ u ∈ S, ∑ v ∈ S, g u v k a b := by
  calc ∑ u ∈ S, ∑ v ∈ S, ∑ k ∈ K, ∑ a ∈ T, ∑ b ∈ T, g u v k a b
      = ∑ u ∈ S, ∑ k ∈ K, ∑ v ∈ S, ∑ a ∈ T, ∑ b ∈ T, g u v k a b :=
        Finset.sum_congr rfl fun u _ => Finset.sum_comm
    _ = ∑ k ∈ K, ∑ u ∈ S, ∑ v ∈ S, ∑ a ∈ T, ∑ b ∈ T, g u v k a b := Finset.sum_comm
    _ = ∑ k ∈ K, ∑ u ∈ S, ∑ a ∈ T, ∑ v ∈ S, ∑ b ∈ T, g u v k a b :=
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun u _ => Finset.sum_comm
    _ = ∑ k ∈ K, ∑ u ∈ S, ∑ a ∈ T, ∑ b ∈ T, ∑ v ∈ S, g u v k a b :=
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun u _ =>
          Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ k ∈ K, ∑ a ∈ T, ∑ u ∈ S, ∑ b ∈ T, ∑ v ∈ S, g u v k a b :=
        Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ = ∑ k ∈ K, ∑ a ∈ T, ∑ b ∈ T, ∑ u ∈ S, ∑ v ∈ S, g u v k a b :=
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm

theorem tsum_tsum_eq_prod {V : Type*} (F : V → V → ℝ≥0∞) :
    ∑' x, ∑' y, F x y = ∑' q : V × V, F q.1 q.2 := tsum_prod.symm

/-- `β_p(κ) = 1/p + (1 - 2/p) κ/d_w`, `eq:beta-p`. -/
def beta (p κ dw : ℝ) : ℝ := 1 / p + (1 - 2 / p) * (κ / dw)

/-- `σ_p = 1 + (d_f - 1)/p`, `eq:sigma-p`. -/
def sigma (p df : ℝ) : ℝ := 1 + (df - 1) / p

/-- Weighted Jensen: `|∑ w c / ∑ w|^p ≤ ∑ w |c|^p / ∑ w`. -/
theorem jensen_avg {ι : Type*} (s : Finset ι) (w c : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hW : 0 < ∑ i ∈ s, w i) {p : ℝ} (hp : 1 ≤ p) :
    |(∑ i ∈ s, w i * c i) / ∑ i ∈ s, w i| ^ p ≤ (∑ i ∈ s, w i * |c i| ^ p) / ∑ i ∈ s, w i := by
  set W := ∑ i ∈ s, w i with hWdef
  have hp0 : 0 ≤ p := by linarith
  have h1 : |(∑ i ∈ s, w i * c i) / W| ≤ ∑ i ∈ s, w i / W * |c i| := by
    rw [abs_div, abs_of_pos hW]
    calc |∑ i ∈ s, w i * c i| / W ≤ (∑ i ∈ s, |w i * c i|) / W :=
          div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hW.le
      _ = ∑ i ∈ s, w i / W * |c i| := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [abs_mul, abs_of_nonneg (hw i hi)]
          ring
  have h2 := Real.rpow_arith_mean_le_arith_mean_rpow s (fun i => w i / W) (fun i => |c i|)
    (fun i hi => div_nonneg (hw i hi) hW.le)
    (by rw [← Finset.sum_div, div_self hW.ne']) (fun i _ => abs_nonneg _) hp
  calc |(∑ i ∈ s, w i * c i) / W| ^ p ≤ (∑ i ∈ s, w i / W * |c i|) ^ p :=
        Real.rpow_le_rpow (abs_nonneg _) h1 hp0
    _ ≤ ∑ i ∈ s, w i / W * |c i| ^ p := h2
    _ = (∑ i ∈ s, w i * |c i| ^ p) / W := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ => by ring

end WeakMono
