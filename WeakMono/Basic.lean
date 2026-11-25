import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Weak monotonicity on weighted graphs — formalization skeleton

Companion to the blueprint `blueprint/src/content.tex` for
P. Alonso Ruiz, F. Baudoin, L. Chen,
*Weak monotonicity, critical exponents, and Gagliardo–Nirenberg inequalities
on weighted graphs*.

STATUS (2026-11-05, 21:40): compiles with no `sorry` and no `axiom`.
* Theorem A (`thmA_weakMonotone`, `thmA_propP`): all `p ≥ 1`; for `p > 2` under the
  external hypothesis `NPSSBound p` (T3).
* Theorem B, first part (`thmB_propP`): `1 ≤ p ≤ 2`, under the external hypothesis
  `RieszThorinHyp` (T3; not used for `p = 1`).
* Theorem D (`ball_weakMonotone`): proved, no external input.
Added 2026-11-05 evening (see `PROGRESS.md` for the full list):
* Theorem B, second part (`heat_weakMonotone_beta`): (LB)+(SG)+(wBE(κ)) ⇒ (WM_{p,β_p(κ)}).
* Theorem C (`thmC_weakMonotone`), with the local Poisson estimate and temporal regularity
  as hypotheses (`LocalPoissonEst`, `TemporalReg`).
* Positive-spectrum monotonicity for lazy walks (`heat_weakMonotone_lazy`).
* `P(p,α) ⇒ P(q,pα/q)` and the WM analogue (`propP_p_comparison`, `weakMonotone_p_comparison`).
* Critical comparison and bounds (`critical_comparison`, `one_le_of_ballAdmissible`,
  `inv_dw_le_of_propP`).
* Sobolev and Gagliardo–Nirenberg inequalities for `pα < δ` on `ℓ^p` (`sobolev_of_P`,
  `gn_of_P`, `sobolev_of_WM`; heat kernels: `sobolev_heat_p`, `gn_heat_p`, `sobolev_heat_WM`),
  and the `L¹` Sobolev/isoperimetric inequalities (`sobolev_heat`, `isoperimetric_heat`).
`#print axioms` at the end of the file confirms that only `propext`, `Classical.choice`,
`Quot.sound` are used. See `PROGRESS.md`.

Tier tags, as in the blueprint:
* `[T1]` elementary / discrete: a first target.
* `[T2]` needs analytic infrastructure (spectral theorem, interpolation, …).
* `[T3]` external theorem from the literature: entered as a `Prop`-valued
  hypothesis that the relevant theorems assume, never as an `axiom`.

Design choices:
* All functionals (`ℓ^p` norms, `𝒩_{p,n}`, `ℬ_{p,r}`, perimeters) take values
  in `ℝ≥0∞`, as in the paper ("values in `[0,∞]`"). Then `tsum` needs no
  summability side conditions and Tonelli is `ENNReal.tsum_comm`.
* Local finiteness is a field `nbr : V → Finset V`, so the transition
  operator and its powers are finite sums.
* Constants are existentially quantified *before* the functions and scales:
  `∃ C, ∀ f r s, …`.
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

/-- `def:averaging-functional`: `𝒩_{p,n}(f)`. -/
def Nfun (k : ℕ → V → V → ℝ≥0∞) (p : ℝ) (n : ℕ) (f : V → ℝ) : ℝ≥0∞ :=
  (∑' x, ∑' y, ENNReal.ofReal |f x - f y| ^ p *
      (k n x y * (m x : ℝ≥0∞) * (m y : ℝ≥0∞))) ^ (1 / p)

/-- `def:averaging-functional`: `‖f‖_{p,α} = sup_{n ≥ 1} n^{-α} 𝒩_{p,n}(f)`. -/
def besov (k : ℕ → V → V → ℝ≥0∞) (p α : ℝ) (f : V → ℝ) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (_ : 1 ≤ n), ((n : ℝ≥0∞) ^ α)⁻¹ * Nfun m k p n f

/-- `def:P`: property `P(p, α)`, written without negative powers:
`𝒩_{p,r}(f) ≤ C r^α 𝒩_{p,1}(f)`. -/
def PropP (k : ℕ → V → V → ℝ≥0∞) (p α : ℝ) : Prop :=
  ∃ C : ℝ≥0, ∀ f : V → ℝ, MemEllp m p f → ∀ r : ℕ, 1 ≤ r →
    Nfun m k p r f ≤ C * (r : ℝ≥0∞) ^ α * Nfun m k p 1 f

/-- `def:WM`: `(WM_{p,α})`, written as
`s^α 𝒩_{p,r}(f) ≤ C r^α 𝒩_{p,s}(f)` for `1 ≤ s ≤ r`. -/
def WeakMonotone (k : ℕ → V → V → ℝ≥0∞) (p α : ℝ) : Prop :=
  ∃ C : ℝ≥0, ∀ f : V → ℝ, MemEllp m p f → ∀ r s : ℕ, 1 ≤ s → s ≤ r →
    (s : ℝ≥0∞) ^ α * Nfun m k p r f ≤ C * (r : ℝ≥0∞) ^ α * Nfun m k p s f

variable {m}

/-- [T1] `(WM_{p,α}) ⇒ P(p,α)`: take `s = 1`. -/
theorem WeakMonotone.propP {k : ℕ → V → V → ℝ≥0∞} {p α : ℝ}
    (h : WeakMonotone m k p α) : PropP m k p α := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C, fun f hf r hr => ?_⟩
  simpa using hC f hf r 1 le_rfl hr

/-- [T1] `P(p, α)` is monotone in `α`. -/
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
    have hws : ∑ i ∈ s, w i ≤ 1 := (ENNReal.sum_le_tsum s).trans hw
    have h1 := jensen_finset_sub s w g hws hp
    have h2 : ∑ i ∈ s, w i * g i ^ p ≤ ∑' i, w i * g i ^ p := ENNReal.sum_le_tsum s
    calc ∑ i ∈ s, w i * g i = ((∑ i ∈ s, w i * g i) ^ p) ^ (1 / p) := by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
      _ ≤ (∑' i, w i * g i ^ p) ^ (1 / p) := ENNReal.rpow_le_rpow (h1.trans h2) hq
  rw [ENNReal.tsum_eq_iSup_sum]
  calc (⨆ s : Finset ι, ∑ i ∈ s, w i * g i) ^ p ≤ ((∑' i, w i * g i ^ p) ^ (1 / p)) ^ p :=
        ENNReal.rpow_le_rpow (iSup_le key) hp0.le
    _ = _ := by rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]

/-- `lem:abstract-pseudo-Poincare` (i), well-definedness of `K_n f`: if `𝒩_{p,n}(f) < ∞` and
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
      _ ≤ _ := ENNReal.le_tsum (f := fun x' => ∑' y, ENNReal.ofReal |f x' - f y| ^ p *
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
        ENNReal.tsum_le_tsum fun y => by
          rw [← mul_add, ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
          refine mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal ?_) zero_le
          have := abs_sub_abs_le_abs_sub (f y) (f x)
          rw [abs_sub_comm (f y) (f x)] at this
          linarith
    _ = ENNReal.ofReal |f x| + ∑' y, w y * ENNReal.ofReal |f x - f y| := by
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, hw1, one_mul]
    _ < ⊤ := ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, hJfin⟩

/-- `lem:abstract-pseudo-Poincare` (i): under `𝒩_{p,n}(f) < ∞` and `m(x) > 0`, the real series
defining `K_n f(x)` is (absolutely) summable, so `Kop` is the paper's `K_n f(x)`. -/
theorem Kop_summable {k : ℕ → V → V → ℝ≥0∞} (hk : IsAveraging m k) {p : ℝ} (hp : 1 ≤ p)
    (n : ℕ) (f : V → ℝ) (hN : Nfun m k p n f < ⊤) (x : V) (hx : m x ≠ 0) :
    Summable fun y => |(k n x y).toReal * f y * (m y : ℝ)| := by
  have hs := ENNReal.summable_toReal (Kop_abs_lt_top hk hp n f hN x hx).ne
  refine hs.congr fun y => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _),
    ENNReal.coe_toReal, abs_mul, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg,
    abs_of_nonneg (NNReal.coe_nonneg _)]

/-- [T1] `lem:abstract-pseudo-Poincare`(i), pseudo-Poincaré: `‖f - K_n f‖_p ≤ 𝒩_{p,n}(f)`. -/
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
    ne_top_of_le_ne_top ENNReal.one_ne_top ((ENNReal.le_tsum (f := w x) y).trans (hw1 x).le)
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

/-- [T1] `lem:abstract-pseudo-Poincare`(ii), normal contraction. The hypothesis `Φ 0 = 0` of the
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
  simp only [Set.indicator_apply, Set.mem_setOf_eq, Set.mem_Ico, min_le_iff, lt_max_iff]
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

/-- [T1] Layer-cake identity at `p = 1` (proof of `cor:kernel-isoperimetry`):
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
  rw [lintegral_tsum fun x => (Measurable.ennreal_tsum fun y => hmeas x y).aemeasurable]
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
      simp only [Finset.notMem_empty, if_false]
      rw [hA0]
      exact zero_le
    have hlt : ∑' x, F x - δ ^ p < ∑' x, F x := ENNReal.sub_lt_self hA.ne hA0 hη.ne'
    obtain ⟨S, hS⟩ := lt_iSup_iff.mp (hlt.trans_eq ENNReal.tsum_eq_iSup_sum)
    refine ⟨S, ?_⟩
    have hsplit : ∑' x, F x = ∑ x ∈ S, F x + ∑' x, (if x ∈ S then 0 else F x) := by
      have e1 : ∑' x, F x = ∑' x, (if x ∈ S then F x else 0) +
          ∑' x, (if x ∈ S then 0 else F x) := by
        rw [← ENNReal.tsum_add]
        exact tsum_congr fun x => by split_ifs <;> simp
      rw [e1, tsum_eq_sum (s := S) (fun x hx => if_neg hx)]
      congr 1
      exact Finset.sum_congr rfl fun x hx => if_pos hx
    have h1 : ∑' x, F x ≤ ∑ x ∈ S, F x + δ ^ p := tsub_le_iff_right.mp hS.le
    rw [hsplit] at h1
    have hfin : ∑ x ∈ S, F x ≠ ⊤ := ne_top_of_le_ne_top hA.ne (ENNReal.sum_le_tsum S)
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
      simp only [Finset.notMem_empty, if_false]
      rw [hA0]
      exact zero_le
    have hlt : ∑' x, F x - δ ^ p < ∑' x, F x := ENNReal.sub_lt_self hA.ne hA0 hη.ne'
    obtain ⟨S, hS⟩ := lt_iSup_iff.mp (hlt.trans_eq ENNReal.tsum_eq_iSup_sum)
    refine ⟨S, ?_⟩
    have hsplit : ∑' x, F x = ∑ x ∈ S, F x + ∑' x, (if x ∈ S then 0 else F x) := by
      have e1 : ∑' x, F x = ∑' x, (if x ∈ S then F x else 0) +
          ∑' x, (if x ∈ S then 0 else F x) := by
        rw [← ENNReal.tsum_add]
        exact tsum_congr fun x => by split_ifs <;> simp
      rw [e1, tsum_eq_sum (s := S) (fun x hx => if_neg hx)]
      congr 1
      exact Finset.sum_congr rfl fun x hx => if_pos hx
    have h1 : ∑' x, F x ≤ ∑ x ∈ S, F x + δ ^ p := tsub_le_iff_right.mp hS.le
    rw [hsplit] at h1
    have hfin : ∑ x ∈ S, F x ≠ ⊤ := ne_top_of_le_ne_top hA.ne (ENNReal.sum_le_tsum S)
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
      · rw [if_pos hx]
        exact zero_le
      · rw [if_neg hx, if_neg (fun h => hx (hSS' h))]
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
    rw [ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun s => ?_
    have h := ENNReal.Lp_add_le (s := s) (f := f) (g := g) hp
    have hs1 : (∑ i ∈ s, f i ^ p) ^ (1 / p) ≤ (∑' i, f i ^ p) ^ (1 / p) :=
      ENNReal.rpow_le_rpow (ENNReal.sum_le_tsum s) hq
    have hs2 : (∑ i ∈ s, g i ^ p) ^ (1 / p) ≤ (∑' i, g i ^ p) ^ (1 / p) :=
      ENNReal.rpow_le_rpow (ENNReal.sum_le_tsum s) hq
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
    fun x => (ENNReal.tsum_prod (f := fun y z => F x y z)).symm
  simp_rw [e1]
  exact (ENNReal.tsum_prod (f := fun x (yz : V × V) => F x yz.1 yz.2)).symm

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

/-- Summation step in the proof of `lem:Linfinity-bridge`: a sequence with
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
    ∑' x, ∑' y, F x y = ∑' q : V × V, F q.1 q.2 := ENNReal.tsum_prod.symm

/-- `β_p(κ) = 1/p + (1 - 2/p) κ/d_w`, `eq:beta-p`. -/
def beta (p κ dw : ℝ) : ℝ := 1 / p + (1 - 2 / p) * (κ / dw)

/-- `σ_p = 1 + (d_f - 1)/p`, `eq:sigma-p`. -/
def sigma (p df : ℝ) : ℝ := 1 + (df - 1) / p

/-! ## Section 3: weighted graphs -/

/-- A locally finite weighted graph with symmetric conductances; loops allowed.
`nbr x` is a finite set containing every `y` with `c x y ≠ 0`. -/
structure WeightedGraph (V : Type) where
  c : V → V → ℝ≥0
  symm : ∀ x y, c x y = c y x
  nbr : V → Finset V
  c_eq_zero : ∀ x y, y ∉ nbr x → c x y = 0
  mass_pos : ∀ x, 0 < ∑ y ∈ nbr x, c x y

namespace WeightedGraph

variable {V : Type} (G : WeightedGraph V)

/-- Vertex measure `E:def_conductance_measure`: `m(x) = ∑_y c_{xy}`. -/
def m (x : V) : ℝ≥0 := ∑ y ∈ G.nbr x, G.c x y

theorem m_pos (x : V) : 0 < G.m x := G.mass_pos x

/-- [T1] `m(x) = ∑'_y c_{xy}` (the finite sum is the full sum). -/
theorem m_eq_tsum (x : V) : (G.m x : ℝ≥0∞) = ∑' y, (G.c x y : ℝ≥0∞) := by
  rw [tsum_eq_sum (s := G.nbr x) (fun y hy => by simp [G.c_eq_zero x y hy])]
  simp [m]

/-- Transition probability `eq:transition`: `π(x,y) = c_{xy}/m(x)`. -/
def trans (x y : V) : ℝ≥0 := G.c x y / G.m x

/-- Underlying simple graph: `x ~ y` iff `x ≠ y` and `c_{xy} > 0`. -/
def toSimpleGraph : SimpleGraph V where
  Adj x y := x ≠ y ∧ G.c x y ≠ 0
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun h' => h.2 (by rw [G.symm]; exact h')⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The paper's standing assumption. -/
def Connected : Prop := G.toSimpleGraph.Connected

/-- Graph distance (edges have length one). -/
def dist (x y : V) : ℕ := G.toSimpleGraph.dist x y

/-- Closed ball `B(x,r) = {y : d(x,y) ≤ r}`. -/
def ball (x : V) (r : ℝ) : Set V := {y | (G.dist x y : ℝ) ≤ r}

/-- `V(x,r) = m(B(x,r))`. -/
def Vol (x : V) (r : ℝ) : ℝ≥0∞ :=
  ∑' y, (G.ball x r).indicator (fun y => (G.m y : ℝ≥0∞)) y

/-- `‖∇_p f‖_p = (∑_{x,y} c_{xy} |f(x) - f(y)|^p)^{1/p}`, `eq:gradient-edge-identity`. -/
def gradNorm (p : ℝ) (f : V → ℝ) : ℝ≥0∞ :=
  (∑' x, ∑' y, (G.c x y : ℝ≥0∞) * ENNReal.ofReal |f x - f y| ^ p) ^ (1 / p)

/-- Weighted edge perimeter `eq:graph-perimeter`: `Per(A) = ∑_{x ∈ A, y ∉ A} c_{xy}`. -/
def Per (A : Set V) : ℝ≥0∞ := ∑' (x : A) (y : ↥Aᶜ), (G.c x y : ℝ≥0∞)

/-! ### Assumptions (`def:weight-assumptions`, `def:volume-growth`, `def:sub-gaussian`, `def:wBE`) -/

/-- `(p₀)`. -/
def EdgeLB (ε : ℝ≥0) : Prop :=
  0 < ε ∧ ∀ x y, G.toSimpleGraph.Adj x y → ε ≤ G.trans x y

/-- `(LB)`. -/
def DiagLB (ε : ℝ≥0) : Prop := 0 < ε ∧ ∀ x, ε ≤ G.trans x x

/-- `(V_{d_f})`. -/
def VolGrowth (df : ℝ) : Prop :=
  ∃ cV CV : ℝ≥0, 0 < cV ∧ ∀ x (r : ℝ), 1 ≤ r →
    (cV : ℝ≥0∞) * ENNReal.ofReal (r ^ df) ≤ G.Vol x r ∧
    G.Vol x r ≤ (CV : ℝ≥0∞) * ENNReal.ofReal (r ^ df)

section Kernels

variable [DecidableEq V]

/-- `n`-step transition probabilities `π_n(x,y)`. -/
def transN : ℕ → V → V → ℝ≥0
  | 0, x, y => if x = y then 1 else 0
  | n + 1, x, y => ∑ z ∈ G.nbr x, G.trans x z * transN n z y

/-- Heat kernel `eq:heat-kernel`: `p_n(x,y) = π_n(x,y)/m(y)`. -/
def heatKernel (n : ℕ) (x y : V) : ℝ≥0 := G.transN n x y / G.m y

/-- The heat kernel as an `ℝ≥0∞`-valued kernel family for Section 2. -/
def heatK : ℕ → V → V → ℝ≥0∞ := fun n x y => (G.heatKernel n x y : ℝ≥0∞)

/-- `P^n f`. -/
def Pn : ℕ → (V → ℝ) → V → ℝ
  | 0, f => f
  | n + 1, f => fun x => ∑ z ∈ G.nbr x, (G.trans x z : ℝ) * Pn n f z

/-- Heat kernel functional `eq:Npn`: `𝒩^H_{p,n}`. -/
def NH (p : ℝ) (n : ℕ) (f : V → ℝ) : ℝ≥0∞ := Nfun G.m G.heatK p n f

/-- `(SG_{d_f,d_w})`, `def:sub-gaussian` (with `d_f > 0`, `d_w ≥ 2` built in). -/
def SubGaussian (df dw : ℝ) : Prop :=
  0 < df ∧ 2 ≤ dw ∧
  ∃ c₁ c₂ c₃ c₄ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧ 0 < c₄ ∧
    (∀ n : ℕ, 1 ≤ n → ∀ x y,
      (G.heatKernel n x y : ℝ) ≤ c₁ * (n : ℝ) ^ (-(df / dw)) *
        Real.exp (-c₂ * ((G.dist x y : ℝ) / (n : ℝ) ^ (1 / dw)) ^ (dw / (dw - 1)))) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ x y, G.dist x y ≤ n →
      c₃ * (n : ℝ) ^ (-(df / dw)) *
        Real.exp (-c₄ * ((G.dist x y : ℝ) / (n : ℝ) ^ (1 / dw)) ^ (dw / (dw - 1)))
        ≤ (G.heatKernel n x y : ℝ) + G.heatKernel (n + 1) x y)

/-- `(wBE(κ))`, `def:wBE`, with `‖f‖_∞ ≤ M` in place of the sup norm. -/
def WeakBE (dw κ : ℝ) : Prop :=
  ∃ C : ℝ, ∀ (f : V → ℝ) (M : ℝ), (∀ x, |f x| ≤ M) → ∀ n : ℕ, 1 ≤ n → ∀ x y,
    |G.Pn n f x - G.Pn n f y| ≤
      C * min 1 (((G.dist x y : ℝ) / (n : ℝ) ^ (1 / dw)) ^ κ) * M

/-- Hypothesis `eq:edge-smoothing` of `thm:HK-P-wBE`, with `θ = κ/d_w`. -/
def EdgeSmoothing (θ : ℝ) : Prop :=
  ∃ C : ℝ, ∀ (f : V → ℝ) (M : ℝ), (∀ x, |f x| ≤ M) → ∀ n : ℕ, 1 ≤ n →
    ∀ x y, G.toSimpleGraph.Adj x y →
      |G.Pn n f x - G.Pn n f y| ≤ C * (n : ℝ) ^ (-θ) * M

/-! ### Basic heat kernel facts [T1] -/

/-- `m(x) π(x,y) = c_{xy}`. -/
theorem m_mul_trans (x y : V) : G.m x * G.trans x y = G.c x y := by
  have hx : G.m x ≠ 0 := (G.mass_pos x).ne'
  simp only [trans]
  field_simp

/-- `∑_y π(x,y) = 1`. -/
theorem tsum_trans (x : V) : ∑' y, (G.trans x y : ℝ≥0∞) = 1 := by
  have hx : (G.m x : ℝ≥0∞) ≠ 0 := by exact_mod_cast (G.mass_pos x).ne'
  have h : ∀ y, (G.trans x y : ℝ≥0∞) = G.c x y / G.m x := fun y => by
    rw [trans, ENNReal.coe_div (G.m_pos x).ne']
  simp_rw [h, div_eq_mul_inv, ENNReal.tsum_mul_right, ← m_eq_tsum]
  exact ENNReal.mul_inv_cancel hx ENNReal.coe_ne_top

/-- `π(x,y) ≤ 1`. -/
theorem trans_le_one (x y : V) : G.trans x y ≤ 1 := by
  have h : (G.trans x y : ℝ≥0∞) ≤ 1 :=
    (ENNReal.le_tsum (f := fun y => (G.trans x y : ℝ≥0∞)) y).trans_eq (G.tsum_trans x)
  exact_mod_cast h

/-- `π_1 = π`. -/
theorem transN_one (x y : V) : G.transN 1 x y = G.trans x y := by
  by_cases h : y ∈ G.nbr x
  · simp [transN, h]
  · simp [transN, h, trans, G.c_eq_zero x y h]

/-- `π_{n+1}(x,y) = ∑_z π(x,z) π_n(z,y)`, as a full sum. -/
theorem transN_succ_tsum (n : ℕ) (x y : V) :
    (G.transN (n + 1) x y : ℝ≥0∞) = ∑' z, (G.trans x z : ℝ≥0∞) * G.transN n z y := by
  rw [tsum_eq_sum (s := G.nbr x) (fun z hz => by simp [trans, G.c_eq_zero x z hz])]
  simp [transN]

/-- Chapman–Kolmogorov for transition probabilities. -/
theorem transN_add (a b : ℕ) (x y : V) :
    (G.transN (a + b) x y : ℝ≥0∞) = ∑' z, (G.transN a x z : ℝ≥0∞) * G.transN b z y := by
  induction a generalizing x with
  | zero =>
    rw [zero_add, tsum_eq_single x (fun z hz => by simp [transN, Ne.symm hz])]
    simp [transN]
  | succ a ih =>
    rw [Nat.add_right_comm, G.transN_succ_tsum (a + b)]
    simp_rw [ih, G.transN_succ_tsum a, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
    rw [ENNReal.tsum_comm]
    simp_rw [mul_assoc]

/-- `∑_y π_n(x,y) = 1`. -/
theorem tsum_transN (n : ℕ) (x : V) : ∑' y, (G.transN n x y : ℝ≥0∞) = 1 := by
  induction n generalizing x with
  | zero =>
    rw [tsum_eq_single x (fun y hy => by simp [transN, Ne.symm hy])]
    simp [transN]
  | succ n ih =>
    simp_rw [G.transN_succ_tsum n]
    rw [ENNReal.tsum_comm]
    simp_rw [ENNReal.tsum_mul_left, ih, mul_one]
    exact G.tsum_trans x

/-- Reversibility: `m(x) π_n(x,y) = m(y) π_n(y,x)`. -/
theorem m_mul_transN (n : ℕ) (x y : V) :
    (G.m x : ℝ≥0∞) * G.transN n x y = G.m y * G.transN n y x := by
  induction n generalizing x y with
  | zero =>
    by_cases h : x = y
    · subst h; rfl
    · simp [transN, h, Ne.symm h]
  | succ n ih =>
    have h1 : ∀ z w, (G.m z : ℝ≥0∞) * G.transN 1 z w = G.m w * G.transN 1 w z := by
      intro z w
      rw [transN_one, transN_one, ← ENNReal.coe_mul, ← ENNReal.coe_mul, m_mul_trans,
        m_mul_trans, G.symm]
    calc (G.m x : ℝ≥0∞) * G.transN (n + 1) x y
        = ∑' z, ((G.m x : ℝ≥0∞) * G.transN n x z) * G.transN 1 z y := by
          rw [G.transN_add n 1 x y, ← ENNReal.tsum_mul_left]
          simp_rw [mul_assoc]
      _ = ∑' z, (G.transN n z x : ℝ≥0∞) * ((G.m z : ℝ≥0∞) * G.transN 1 z y) := by
          congr 1; ext z; rw [ih x z]; ring
      _ = ∑' z, (G.m y : ℝ≥0∞) * (G.transN 1 y z * G.transN n z x) := by
          congr 1; ext z; rw [h1 z y]; ring
      _ = (G.m y : ℝ≥0∞) * G.transN (n + 1) y x := by
          rw [ENNReal.tsum_mul_left, G.transN_succ_tsum n y x]
          simp_rw [transN_one]

/-- A finite set containing the support of `π_k(x, ·)`. -/
def reach : ℕ → V → Finset V
  | 0, x => {x}
  | k + 1, x => (G.nbr x).biUnion fun z => reach k z

theorem transN_eq_zero_of_not_mem_reach :
    ∀ (k : ℕ) (x y : V), y ∉ G.reach k x → G.transN k x y = 0
  | 0, x, y, h => by
    simp only [reach, Finset.mem_singleton] at h
    simp [transN, Ne.symm h]
  | k + 1, x, y, h => by
    simp only [transN]
    apply Finset.sum_eq_zero
    intro z hz
    have hy : y ∉ G.reach k z := fun hy => h (by
      rw [reach]
      exact Finset.mem_biUnion.mpr ⟨z, hz, hy⟩)
    rw [transN_eq_zero_of_not_mem_reach k z y hy, mul_zero]

theorem sum_trans_nbr (x : V) : ∑ z ∈ G.nbr x, (G.trans x z : ℝ) = 1 := by
  have h : ∑ z ∈ G.nbr x, G.trans x z = 1 := by
    simp only [trans]
    rw [← Finset.sum_div]
    exact div_self (G.m_pos x).ne'
  exact_mod_cast h

/-- `P^k` is an `ℓ^∞` contraction. -/
theorem abs_Pn_le (k : ℕ) (g : V → ℝ) (M : ℝ) (hg : ∀ z, |g z| ≤ M) (x : V) :
    |G.Pn k g x| ≤ M := by
  induction k generalizing x with
  | zero => exact hg x
  | succ k ih =>
    simp only [Pn]
    calc |∑ z ∈ G.nbr x, (G.trans x z : ℝ) * G.Pn k g z|
        ≤ ∑ z ∈ G.nbr x, |(G.trans x z : ℝ) * G.Pn k g z| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ z ∈ G.nbr x, (G.trans x z : ℝ) * M := Finset.sum_le_sum fun z _ => by
          rw [abs_mul, abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left (ih z) (by positivity)
      _ = M := by rw [← Finset.sum_mul, G.sum_trans_nbr, one_mul]

/-- `P^k g(x) = ∑_y π_k(x,y) g(y)`, as a finite sum. -/
theorem Pn_eq_sum (k : ℕ) (g : V → ℝ) (x : V) :
    G.Pn k g x = ∑ y ∈ G.reach k x, (G.transN k x y : ℝ) * g y := by
  induction k generalizing x with
  | zero => simp [Pn, reach, transN]
  | succ k ih =>
    have hsub : ∀ z ∈ G.nbr x, ∑ y ∈ G.reach k z, (G.transN k z y : ℝ) * g y =
        ∑ y ∈ G.reach (k + 1) x, (G.transN k z y : ℝ) * g y := by
      intro z hz
      apply Finset.sum_subset
      · intro y hy
        rw [reach]
        exact Finset.mem_biUnion.mpr ⟨z, hz, hy⟩
      · intro y _ hy
        rw [G.transN_eq_zero_of_not_mem_reach k z y hy]
        simp
    calc G.Pn (k + 1) g x = ∑ z ∈ G.nbr x, (G.trans x z : ℝ) *
          ∑ y ∈ G.reach (k + 1) x, (G.transN k z y : ℝ) * g y := by
          simp only [Pn]
          refine Finset.sum_congr rfl fun z hz => ?_
          rw [ih, hsub z hz]
      _ = ∑ y ∈ G.reach (k + 1) x, ∑ z ∈ G.nbr x,
            (G.trans x z : ℝ) * ((G.transN k z y : ℝ) * g y) := by
          simp_rw [Finset.mul_sum]
          exact Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun y _ => ?_
          simp only [transN]
          push_cast
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun z _ => by ring

/-- `∑_{y} π_k(x,y) = 1`, as a finite real sum. -/
theorem sum_reach_transN (k : ℕ) (x : V) : ∑ y ∈ G.reach k x, (G.transN k x y : ℝ) = 1 := by
  have h := G.tsum_transN k x
  rw [tsum_eq_sum (s := G.reach k x)
    (fun y hy => by simp [G.transN_eq_zero_of_not_mem_reach k x y hy])] at h
  have h' : ∑ y ∈ G.reach k x, G.transN k x y = 1 := by exact_mod_cast h
  exact_mod_cast h'

theorem transN_ne_zero_mem {j : ℕ} {x y : V} (h : G.transN j x y ≠ 0) : y ∈ G.reach j x := by
  by_contra hy
  exact h (G.transN_eq_zero_of_not_mem_reach j x y hy)

theorem transN_eq_zero_symm {j : ℕ} {x y : V} (h : G.transN j x y = 0) :
    G.transN j y x = 0 := by
  have e := G.m_mul_transN j x y
  rw [h, ENNReal.coe_zero, mul_zero, eq_comm, mul_eq_zero] at e
  rcases e with e | e
  · exact absurd (by exact_mod_cast e) (G.m_pos y).ne'
  · exact_mod_cast e

theorem mem_reach_symm {j : ℕ} {x y : V} (h : G.transN j x y ≠ 0) : x ∈ G.reach j y :=
  G.transN_ne_zero_mem fun h0 => h (G.transN_eq_zero_symm h0)

theorem mem_reach_add : ∀ (i j : ℕ) (x y z : V), y ∈ G.reach i x → z ∈ G.reach j y →
    z ∈ G.reach (i + j) x
  | 0, j, x, y, z, hy, hz => by
    simp only [reach, Finset.mem_singleton] at hy
    subst hy
    simpa using hz
  | i + 1, j, x, y, z, hy, hz => by
    rw [reach] at hy
    obtain ⟨w, hw, hyw⟩ := Finset.mem_biUnion.mp hy
    have h := mem_reach_add i j w y z hyw hz
    rw [show i + 1 + j = (i + j) + 1 by omega, reach]
    exact Finset.mem_biUnion.mpr ⟨w, hw, h⟩

/-- Vertices reachable in at most `N` steps. -/
def reachUpTo (N : ℕ) (x : V) : Finset V := (Finset.range (N + 1)).biUnion fun j => G.reach j x

theorem mem_reachUpTo {N j : ℕ} {x y : V} (hj : j ≤ N) (hy : y ∈ G.reach j x) :
    y ∈ G.reachUpTo N x :=
  Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr (by omega), hy⟩

theorem self_mem_reachUpTo (N : ℕ) (x : V) : x ∈ G.reachUpTo N x :=
  G.mem_reachUpTo (Nat.zero_le N) (by simp [reach])

/-- Chapman–Kolmogorov as a finite real sum. -/
theorem transN_add_sum (i j : ℕ) (x y : V) :
    (G.transN (i + j) x y : ℝ) = ∑ z ∈ G.reach i x, (G.transN i x z : ℝ) * G.transN j z y := by
  have h := G.transN_add i j x y
  rw [tsum_eq_sum (s := G.reach i x)
    (fun z hz => by simp [G.transN_eq_zero_of_not_mem_reach i x z hz])] at h
  have h' : G.transN (i + j) x y = ∑ z ∈ G.reach i x, G.transN i x z * G.transN j z y := by
    exact_mod_cast h
  rw [h']
  push_cast
  rfl

/-- Chapman–Kolmogorov over any finite set outside of which the summand vanishes. -/
theorem sum_eq_transN_add (i j : ℕ) (x y : V) (S : Finset V)
    (h : ∀ z ∉ S, (G.transN i x z : ℝ) * G.transN j z y = 0) :
    ∑ z ∈ S, (G.transN i x z : ℝ) * G.transN j z y = G.transN (i + j) x y := by
  rw [G.transN_add_sum i j x y]
  have e1 : ∑ z ∈ S, (G.transN i x z : ℝ) * G.transN j z y =
      ∑ z ∈ S ∪ G.reach i x, (G.transN i x z : ℝ) * G.transN j z y :=
    Finset.sum_subset Finset.subset_union_left (fun z _ hz => h z hz)
  have e2 : ∑ z ∈ G.reach i x, (G.transN i x z : ℝ) * G.transN j z y =
      ∑ z ∈ S ∪ G.reach i x, (G.transN i x z : ℝ) * G.transN j z y :=
    Finset.sum_subset Finset.subset_union_right
      (fun z _ hz => by rw [G.transN_eq_zero_of_not_mem_reach i x z hz]; simp)
  rw [e1, e2]

/-- Reversibility in `ℝ`. -/
theorem m_mul_transN_real (j : ℕ) (x y : V) :
    (G.m x : ℝ) * G.transN j x y = G.m y * G.transN j y x := by
  have e := G.m_mul_transN j x y
  have e' : G.m x * G.transN j x y = G.m y * G.transN j y x := by exact_mod_cast e
  exact_mod_cast e'

/-- `p_k(x,y) m(y) = π_k(x,y)`. -/
theorem heatKernel_mul_m (k : ℕ) (x y : V) : G.heatKernel k x y * G.m y = G.transN k x y := by
  simp only [heatKernel]
  exact div_mul_cancel₀ _ (G.m_pos y).ne'

theorem heatK_isAveraging : IsAveraging G.m G.heatK := by
  intro n x
  have h : ∀ y, G.heatK n x y * (G.m y : ℝ≥0∞) = G.transN n x y := fun y => by
    simp only [heatK, heatKernel]
    rw [ENNReal.coe_div (G.m_pos y).ne', ENNReal.div_mul_cancel _ ENNReal.coe_ne_top]
    exact_mod_cast (G.mass_pos y).ne'
  simp_rw [h]
  exact G.tsum_transN n x

theorem heatKernel_symm (n : ℕ) (x y : V) :
    G.heatKernel n x y = G.heatKernel n y x := by
  have h := G.m_mul_transN n x y
  norm_cast at h
  have hx : G.m x ≠ 0 := (G.mass_pos x).ne'
  have hy : G.m y ≠ 0 := (G.mass_pos y).ne'
  simp only [heatKernel]
  rw [div_eq_div_iff hy hx, mul_comm (G.transN n x y), mul_comm (G.transN n y x)]
  exact h

/-- Chapman–Kolmogorov `eq:kernel-properties`. -/
theorem heatK_add (n k : ℕ) (x y : V) :
    G.heatK (n + k) x y = ∑' z, G.heatK n x z * G.heatK k z y * (G.m z : ℝ≥0∞) := by
  simp only [heatK, heatKernel]
  have key : ∀ z, ((G.transN n x z / G.m z : ℝ≥0) : ℝ≥0∞) *
      ((G.transN k z y / G.m y : ℝ≥0) : ℝ≥0∞) * (G.m z : ℝ≥0∞) =
      (G.transN n x z : ℝ≥0∞) * G.transN k z y * (G.m y : ℝ≥0∞)⁻¹ := by
    intro z
    have hz : (G.m z : ℝ≥0∞) ≠ 0 := by exact_mod_cast (G.m_pos z).ne'
    rw [ENNReal.coe_div (G.m_pos z).ne', ENNReal.coe_div (G.m_pos y).ne', div_eq_mul_inv,
      div_eq_mul_inv]
    calc (G.transN n x z : ℝ≥0∞) * (G.m z : ℝ≥0∞)⁻¹ * (G.transN k z y * (G.m y : ℝ≥0∞)⁻¹) *
          G.m z
        = G.transN n x z * G.transN k z y * (G.m y : ℝ≥0∞)⁻¹ *
            ((G.m z : ℝ≥0∞)⁻¹ * G.m z) := by ring
      _ = _ := by rw [ENNReal.inv_mul_cancel hz ENNReal.coe_ne_top, mul_one]
  simp_rw [key]
  rw [ENNReal.tsum_mul_right, ← G.transN_add, ENNReal.coe_div (G.m_pos y).ne', div_eq_mul_inv]

/-- `p_1(x,y) m(x) m(y) = c_{xy}`. -/
theorem heatKernel_one_mul_m (x y : V) :
    G.heatKernel 1 x y * G.m x * G.m y = G.c x y := by
  have hx : G.m x ≠ 0 := (G.mass_pos x).ne'
  have hy : G.m y ≠ 0 := (G.mass_pos y).ne'
  simp only [heatKernel, transN_one, trans]
  field_simp

/-- `eq:intro-gradient`: `𝒩^H_{p,1}(f) = ‖∇_p f‖_p`. -/
theorem NH_one {p : ℝ} (hp : 0 < p) (f : V → ℝ) : G.NH p 1 f = G.gradNorm p f := by
  simp only [NH, Nfun, gradNorm]
  congr 1
  refine tsum_congr fun x => tsum_congr fun y => ?_
  have h : G.heatK 1 x y * (G.m x : ℝ≥0∞) * G.m y = G.c x y := by
    simp only [heatK]
    rw [← ENNReal.coe_mul, ← ENNReal.coe_mul, heatKernel_one_mul_m]
  rw [h, mul_comm]

/-- `eq:basic-upper`: `𝒩^H_{p,n}(f) ≤ 2 ‖f‖_p`. -/
theorem NH_le_two_ellpNorm {p : ℝ} (hp : 1 ≤ p) (n : ℕ) (f : V → ℝ) :
    G.NH p n f ≤ 2 * ellpNorm G.m p f := by
  have hp0 : 0 < p := by linarith
  have hnorm : ∀ x, ∑' y, G.heatK n x y * (G.m y : ℝ≥0∞) = 1 := G.heatK_isAveraging n
  have hsym : ∀ x y, G.heatK n x y = G.heatK n y x := fun x y => by
    simp only [heatK]
    rw [heatKernel_symm]
  set A := ∑' x, ENNReal.ofReal |f x| ^ p * (G.m x : ℝ≥0∞) with hA
  have h1 : ∀ x y, ENNReal.ofReal |f x - f y| ^ p ≤
      2 ^ (p - 1) * (ENNReal.ofReal |f x| ^ p + ENNReal.ofReal |f y| ^ p) := by
    intro x y
    refine le_trans ?_ (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp)
    apply ENNReal.rpow_le_rpow _ hp0.le
    rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    simpa using abs_sub_le (f x) 0 (f y)
  have h2 : ∑' x, ∑' y, ENNReal.ofReal |f x| ^ p *
      (G.heatK n x y * (G.m x : ℝ≥0∞) * (G.m y : ℝ≥0∞)) = A := by
    rw [hA]
    congr 1; ext x
    calc ∑' y, ENNReal.ofReal |f x| ^ p * (G.heatK n x y * (G.m x : ℝ≥0∞) * (G.m y : ℝ≥0∞))
        = ENNReal.ofReal |f x| ^ p * G.m x * ∑' y, G.heatK n x y * (G.m y : ℝ≥0∞) := by
          rw [← ENNReal.tsum_mul_left]
          congr 1; ext y; ring
      _ = _ := by rw [hnorm, mul_one]
  have h3 : ∑' x, ∑' y, ENNReal.ofReal |f y| ^ p *
      (G.heatK n x y * (G.m x : ℝ≥0∞) * (G.m y : ℝ≥0∞)) = A := by
    rw [ENNReal.tsum_comm, hA]
    congr 1; ext y
    calc ∑' x, ENNReal.ofReal |f y| ^ p * (G.heatK n x y * (G.m x : ℝ≥0∞) * (G.m y : ℝ≥0∞))
        = ENNReal.ofReal |f y| ^ p * G.m y * ∑' x, G.heatK n y x * (G.m x : ℝ≥0∞) := by
          rw [← ENNReal.tsum_mul_left]
          congr 1; ext x; rw [hsym x y]; ring
      _ = _ := by rw [hnorm, mul_one]
  have h4 : ∑' x, ∑' y, ENNReal.ofReal |f x - f y| ^ p *
      (G.heatK n x y * (G.m x : ℝ≥0∞) * (G.m y : ℝ≥0∞)) ≤ 2 ^ (p - 1) * (A + A) := by
    calc _ ≤ ∑' x, ∑' y, 2 ^ (p - 1) *
          (ENNReal.ofReal |f x| ^ p * (G.heatK n x y * (G.m x : ℝ≥0∞) * (G.m y : ℝ≥0∞)) +
            ENNReal.ofReal |f y| ^ p * (G.heatK n x y * (G.m x : ℝ≥0∞) * (G.m y : ℝ≥0∞))) := by
          refine tsum_le_tsum fun x => tsum_le_tsum fun y => ?_
          calc ENNReal.ofReal |f x - f y| ^ p * (G.heatK n x y * (G.m x : ℝ≥0∞) * (G.m y : ℝ≥0∞))
              ≤ (2 ^ (p - 1) * (ENNReal.ofReal |f x| ^ p + ENNReal.ofReal |f y| ^ p)) *
                  (G.heatK n x y * (G.m x : ℝ≥0∞) * (G.m y : ℝ≥0∞)) :=
                mul_le_mul_of_nonneg_right (h1 x y) zero_le
            _ = _ := by ring
      _ = 2 ^ (p - 1) * (A + A) := by
          simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_add, h2, h3]
  have h5 : (2 : ℝ≥0∞) ^ (p - 1) * (A + A) = 2 ^ p * A := by
    rw [← two_mul, ← mul_assoc]
    congr 1
    conv_rhs => rw [show p = (p - 1) + 1 by ring]
    rw [ENNReal.rpow_add _ _ two_ne_zero ENNReal.ofNat_ne_top, ENNReal.rpow_one]
  have hq : 0 ≤ 1 / p := (one_div_pos.mpr hp0).le
  simp only [NH, Nfun, ellpNorm]
  calc _ ≤ ((2 : ℝ≥0∞) ^ p * A) ^ (1 / p) := ENNReal.rpow_le_rpow (h4.trans_eq h5) hq
    _ = 2 * A ^ (1 / p) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hq, ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne',
          ENNReal.rpow_one]

/-- Under `(LB)`: `p_{n+1}(x,y) ≥ ε p_n(x,y)`. -/
theorem heatKernel_succ_ge {ε : ℝ≥0} (hLB : G.DiagLB ε) (n : ℕ) (x y : V) :
    ε * G.heatKernel n x y ≤ G.heatKernel (n + 1) x y := by
  have h : (ε : ℝ≥0∞) * G.transN n x y ≤ G.transN (n + 1) x y := by
    rw [G.transN_add n 1 x y]
    calc (ε : ℝ≥0∞) * G.transN n x y = G.transN n x y * ε := mul_comm _ _
      _ ≤ G.transN n x y * G.transN 1 y y := by
          gcongr
          rw [transN_one]
          exact_mod_cast hLB.2 y
      _ ≤ ∑' z, (G.transN n x z : ℝ≥0∞) * G.transN 1 z y :=
          ENNReal.le_tsum (f := fun z => (G.transN n x z : ℝ≥0∞) * G.transN 1 z y) y
  have h' : ε * G.transN n x y ≤ G.transN (n + 1) x y := by exact_mod_cast h
  simp only [heatKernel]
  rw [← mul_div_assoc]
  gcongr

/-! ### `lem:time-subadditivity`: comparison at different times [T1] -/

/-- `𝒩^H_{p,n}(f)^p` as a double series. -/
theorem NH_rpow_eq {p : ℝ} (hp : 0 < p) (n : ℕ) (f : V → ℝ) :
    G.NH p n f ^ p = ∑' x, ∑' y, ENNReal.ofReal |f x - f y| ^ p *
      (G.heatK n x y * (G.m x : ℝ≥0∞) * (G.m y : ℝ≥0∞)) := by
  simp only [NH, Nfun]
  rw [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]

/-- `lem:time-subadditivity`(i): `𝒩_{p,l+n} ≤ 𝒩_{p,l} + 𝒩_{p,n}`. -/
theorem NH_add_le {p : ℝ} (hp : 1 ≤ p) (l n : ℕ) (f : V → ℝ) :
    G.NH p (l + n) f ≤ G.NH p l f + G.NH p n f := by
  have hp0 : 0 < p := by linarith
  have hq : 0 ≤ 1 / p := (one_div_pos.mpr hp0).le
  have hsyml : ∀ x z, G.heatK l x z = G.heatK l z x := fun x z => by
    simp only [heatK]
    rw [heatKernel_symm]
  have hpow : ∀ c w : ℝ≥0∞, (c * w ^ (1 / p)) ^ p = c ^ p * w := fun c w => by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
      ENNReal.rpow_one]
  let W : V → V → V → ℝ≥0∞ := fun x y z =>
    G.heatK l x z * G.heatK n z y * (G.m x : ℝ≥0∞) * (G.m y : ℝ≥0∞) * (G.m z : ℝ≥0∞)
  let a : V → V → V → ℝ≥0∞ := fun x y z => ENNReal.ofReal |f x - f z| * W x y z ^ (1 / p)
  let b : V → V → V → ℝ≥0∞ := fun x y z => ENNReal.ofReal |f z - f y| * W x y z ^ (1 / p)
  have hS : G.NH p (l + n) f ^ p =
      ∑' x, ∑' y, ∑' z, ENNReal.ofReal |f x - f y| ^ p * W x y z := by
    rw [G.NH_rpow_eq hp0]
    congr 1; ext x; congr 1; ext y
    rw [G.heatK_add l n x y, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_right,
      ← ENNReal.tsum_mul_left]
    congr 1; ext z
    simp only [W]
    ring
  have hle : ∀ x y z, ENNReal.ofReal |f x - f y| ^ p * W x y z ≤ (a x y z + b x y z) ^ p := by
    intro x y z
    have e : a x y z + b x y z =
        (ENNReal.ofReal |f x - f z| + ENNReal.ofReal |f z - f y|) * W x y z ^ (1 / p) := by
      simp only [a, b]
      ring
    rw [e, hpow]
    have h : ENNReal.ofReal |f x - f y| ≤ ENNReal.ofReal |f x - f z| + ENNReal.ofReal |f z - f y| := by
      rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (abs_sub_le _ _ _)
    exact mul_le_mul_of_nonneg_right (ENNReal.rpow_le_rpow h hp0.le) zero_le
  have hA : ∑' x, ∑' y, ∑' z, a x y z ^ p = G.NH p l f ^ p := by
    rw [G.NH_rpow_eq hp0]
    congr 1; ext x
    rw [ENNReal.tsum_comm]
    congr 1; ext z
    simp only [a, hpow, W]
    calc ∑' y, ENNReal.ofReal |f x - f z| ^ p * (G.heatK l x z * G.heatK n z y *
          (G.m x : ℝ≥0∞) * (G.m y : ℝ≥0∞) * (G.m z : ℝ≥0∞))
        = ENNReal.ofReal |f x - f z| ^ p * (G.heatK l x z * (G.m x : ℝ≥0∞) * (G.m z : ℝ≥0∞)) *
            ∑' y, G.heatK n z y * (G.m y : ℝ≥0∞) := by
          rw [← ENNReal.tsum_mul_left]
          congr 1; ext y; ring
      _ = _ := by rw [G.heatK_isAveraging n z, mul_one]
  have hB : ∑' x, ∑' y, ∑' z, b x y z ^ p = G.NH p n f ^ p := by
    have e1 : ∑' x, ∑' y, ∑' z, b x y z ^ p = ∑' z, ∑' y, ∑' x, b x y z ^ p := by
      calc _ = ∑' x, ∑' z, ∑' y, b x y z ^ p := by
            congr 1; ext x; exact ENNReal.tsum_comm
        _ = ∑' z, ∑' x, ∑' y, b x y z ^ p := ENNReal.tsum_comm
        _ = _ := by congr 1; ext z; exact ENNReal.tsum_comm
    rw [e1, G.NH_rpow_eq hp0]
    congr 1; ext z; congr 1; ext y
    simp only [b, hpow, W]
    calc ∑' x, ENNReal.ofReal |f z - f y| ^ p * (G.heatK l x z * G.heatK n z y *
          (G.m x : ℝ≥0∞) * (G.m y : ℝ≥0∞) * (G.m z : ℝ≥0∞))
        = ENNReal.ofReal |f z - f y| ^ p * (G.heatK n z y * (G.m z : ℝ≥0∞) * (G.m y : ℝ≥0∞)) *
            ∑' x, G.heatK l z x * (G.m x : ℝ≥0∞) := by
          rw [← ENNReal.tsum_mul_left]
          congr 1; ext x; rw [hsyml x z]; ring
      _ = _ := by rw [G.heatK_isAveraging l z, mul_one]
  calc G.NH p (l + n) f = (G.NH p (l + n) f ^ p) ^ (1 / p) := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
    _ ≤ (∑' x, ∑' y, ∑' z, (a x y z + b x y z) ^ p) ^ (1 / p) := by
        rw [hS]
        apply ENNReal.rpow_le_rpow _ hq
        exact tsum_le_tsum fun x => tsum_le_tsum fun y => tsum_le_tsum fun z => hle x y z
    _ ≤ (∑' x, ∑' y, ∑' z, a x y z ^ p) ^ (1 / p) + (∑' x, ∑' y, ∑' z, b x y z ^ p) ^ (1 / p) := by
        rw [tsum_tsum_tsum_eq (fun x y z => (a x y z + b x y z) ^ p),
          tsum_tsum_tsum_eq (fun x y z => a x y z ^ p), tsum_tsum_tsum_eq (fun x y z => b x y z ^ p)]
        exact tsum_Lp_add_le hp _ _
    _ = G.NH p l f + G.NH p n f := by
        rw [hA, hB, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne',
          ENNReal.rpow_one, ENNReal.rpow_one]

/-- `𝒩_{p,0} = 0`. -/
theorem NH_zero {p : ℝ} (hp : 0 < p) (f : V → ℝ) : G.NH p 0 f = 0 := by
  simp only [NH, Nfun]
  have h : ∀ x y, ENNReal.ofReal |f x - f y| ^ p *
      (G.heatK 0 x y * (G.m x : ℝ≥0∞) * (G.m y : ℝ≥0∞)) = 0 := by
    intro x y
    by_cases hxy : x = y
    · subst hxy
      simp [ENNReal.zero_rpow_of_pos hp]
    · simp [heatK, heatKernel, transN, hxy]
  simp [h, hp]

/-- Triangle inequality for a coupling with prescribed marginals; this is the
common core of `lem:time-subadditivity` (i) and (ii). -/
theorem NH_le_of_coupling {p : ℝ} (hp : 1 ≤ p) (f : V → ℝ) {N L M : ℕ}
    (W : V → V → V → ℝ≥0∞)
    (hz : ∀ x y, ∑' z, W x y z = G.heatK N x y * (G.m x : ℝ≥0∞) * (G.m y : ℝ≥0∞))
    (hy : ∀ x z, ∑' y, W x y z = G.heatK L x z * (G.m x : ℝ≥0∞) * (G.m z : ℝ≥0∞))
    (hx : ∀ y z, ∑' x, W x y z = G.heatK M z y * (G.m z : ℝ≥0∞) * (G.m y : ℝ≥0∞)) :
    G.NH p N f ≤ G.NH p L f + G.NH p M f := by
  have hp0 : 0 < p := by linarith
  have hq : 0 ≤ 1 / p := (one_div_pos.mpr hp0).le
  have hpow : ∀ c w : ℝ≥0∞, (c * w ^ (1 / p)) ^ p = c ^ p * w := fun c w => by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
      ENNReal.rpow_one]
  let a : V → V → V → ℝ≥0∞ := fun x y z => ENNReal.ofReal |f x - f z| * W x y z ^ (1 / p)
  let b : V → V → V → ℝ≥0∞ := fun x y z => ENNReal.ofReal |f z - f y| * W x y z ^ (1 / p)
  have hS : G.NH p N f ^ p = ∑' x, ∑' y, ∑' z, ENNReal.ofReal |f x - f y| ^ p * W x y z := by
    rw [G.NH_rpow_eq hp0]
    congr 1; ext x; congr 1; ext y
    rw [← hz x y, ENNReal.tsum_mul_left]
  have hle : ∀ x y z, ENNReal.ofReal |f x - f y| ^ p * W x y z ≤ (a x y z + b x y z) ^ p := by
    intro x y z
    have e : a x y z + b x y z =
        (ENNReal.ofReal |f x - f z| + ENNReal.ofReal |f z - f y|) * W x y z ^ (1 / p) := by
      simp only [a, b]
      ring
    rw [e, hpow]
    have h : ENNReal.ofReal |f x - f y| ≤
        ENNReal.ofReal |f x - f z| + ENNReal.ofReal |f z - f y| := by
      rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (abs_sub_le _ _ _)
    exact mul_le_mul_of_nonneg_right (ENNReal.rpow_le_rpow h hp0.le) zero_le
  have hA : ∑' x, ∑' y, ∑' z, a x y z ^ p = G.NH p L f ^ p := by
    rw [G.NH_rpow_eq hp0]
    congr 1; ext x
    rw [ENNReal.tsum_comm]
    congr 1; ext z
    simp only [a, hpow]
    rw [ENNReal.tsum_mul_left, hy x z]
  have hB : ∑' x, ∑' y, ∑' z, b x y z ^ p = G.NH p M f ^ p := by
    have e1 : ∑' x, ∑' y, ∑' z, b x y z ^ p = ∑' z, ∑' y, ∑' x, b x y z ^ p := by
      calc _ = ∑' x, ∑' z, ∑' y, b x y z ^ p := by
            congr 1; ext x; exact ENNReal.tsum_comm
        _ = ∑' z, ∑' x, ∑' y, b x y z ^ p := ENNReal.tsum_comm
        _ = _ := by congr 1; ext z; exact ENNReal.tsum_comm
    rw [e1, G.NH_rpow_eq hp0]
    congr 1; ext z; congr 1; ext y
    simp only [b, hpow]
    rw [ENNReal.tsum_mul_left, hx y z]
  calc G.NH p N f = (G.NH p N f ^ p) ^ (1 / p) := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
    _ ≤ (∑' x, ∑' y, ∑' z, (a x y z + b x y z) ^ p) ^ (1 / p) := by
        rw [hS]
        apply ENNReal.rpow_le_rpow _ hq
        exact tsum_le_tsum fun x => tsum_le_tsum fun y => tsum_le_tsum fun z => hle x y z
    _ ≤ (∑' x, ∑' y, ∑' z, a x y z ^ p) ^ (1 / p) +
          (∑' x, ∑' y, ∑' z, b x y z ^ p) ^ (1 / p) := by
        rw [tsum_tsum_tsum_eq (fun x y z => (a x y z + b x y z) ^ p),
          tsum_tsum_tsum_eq (fun x y z => a x y z ^ p),
          tsum_tsum_tsum_eq (fun x y z => b x y z ^ p)]
        exact tsum_Lp_add_le hp _ _
    _ = G.NH p L f + G.NH p M f := by
        rw [hA, hB, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne',
          ENNReal.rpow_one, ENNReal.rpow_one]

/-- Under `(LB)`: `ε^{1/p} 𝒩_{p,r} ≤ 𝒩_{p,r+1}`. -/
theorem NH_succ_ge {p : ℝ} (hp : 0 < p) {ε : ℝ≥0} (hLB : G.DiagLB ε) (r : ℕ) (f : V → ℝ) :
    (ε : ℝ≥0∞) ^ (1 / p) * G.NH p r f ≤ G.NH p (r + 1) f := by
  have hq : 0 ≤ 1 / p := (one_div_pos.mpr hp).le
  have key : (ε : ℝ≥0∞) * G.NH p r f ^ p ≤ G.NH p (r + 1) f ^ p := by
    rw [G.NH_rpow_eq hp, G.NH_rpow_eq hp, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun x => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun y => ?_
    have h : (ε : ℝ≥0∞) * G.heatK r x y ≤ G.heatK (r + 1) x y := by
      simp only [heatK]
      exact_mod_cast G.heatKernel_succ_ge hLB r x y
    calc (ε : ℝ≥0∞) * (ENNReal.ofReal |f x - f y| ^ p *
          (G.heatK r x y * (G.m x : ℝ≥0∞) * (G.m y : ℝ≥0∞)))
        = ENNReal.ofReal |f x - f y| ^ p *
          ((ε : ℝ≥0∞) * G.heatK r x y * (G.m x : ℝ≥0∞) * (G.m y : ℝ≥0∞)) := by ring
      _ ≤ ENNReal.ofReal |f x - f y| ^ p *
          (G.heatK (r + 1) x y * (G.m x : ℝ≥0∞) * (G.m y : ℝ≥0∞)) := by gcongr
  calc (ε : ℝ≥0∞) ^ (1 / p) * G.NH p r f = ((ε : ℝ≥0∞) * G.NH p r f ^ p) ^ (1 / p) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hq, ← ENNReal.rpow_mul, mul_one_div_cancel hp.ne',
          ENNReal.rpow_one]
    _ ≤ (G.NH p (r + 1) f ^ p) ^ (1 / p) := ENNReal.rpow_le_rpow key hq
    _ = G.NH p (r + 1) f := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]

/-- Consequence of `lem:time-subadditivity`(i): `𝒩_{p,An} ≤ A 𝒩_{p,n}`. -/
theorem NH_mul_le {p : ℝ} (hp : 1 ≤ p) (A n : ℕ) (f : V → ℝ) :
    G.NH p (A * n) f ≤ A * G.NH p n f := by
  have hp0 : 0 < p := by linarith
  induction A with
  | zero => simp [G.NH_zero hp0]
  | succ A ih =>
    rw [Nat.succ_mul]
    calc G.NH p (A * n + n) f ≤ G.NH p (A * n) f + G.NH p n f := G.NH_add_le hp _ _ f
      _ ≤ A * G.NH p n f + G.NH p n f := by gcongr
      _ = ((A + 1 : ℕ) : ℝ≥0∞) * G.NH p n f := by push_cast; ring

/-- `lem:time-subadditivity`(ii): `𝒩_{p,2k} ≤ 2 𝒩_{p,s}` for `1 ≤ k ≤ s`. -/
theorem NH_two_mul_le {p : ℝ} (hp : 1 ≤ p) {k s : ℕ} (hk : 1 ≤ k) (hks : k ≤ s)
    (f : V → ℝ) : G.NH p (2 * k) f ≤ 2 * G.NH p s f := by
  obtain ⟨j, rfl⟩ : ∃ j, s = k + j := ⟨s - k, by omega⟩
  have hsym : ∀ i x y, G.heatK i x y = G.heatK i y x := fun i x y => by
    simp only [heatK]
    rw [heatKernel_symm]
  have hnorm' : ∀ i t, ∑' z, G.heatK i z t * (G.m z : ℝ≥0∞) = 1 := fun i t => by
    rw [← G.heatK_isAveraging i t]
    congr 1; ext z; rw [hsym i z t]
  let W : V → V → V → ℝ≥0∞ := fun x y z => ∑' t, G.heatK k x t * G.heatK k y t *
    G.heatK j z t * (G.m t : ℝ≥0∞) * (G.m z : ℝ≥0∞) * (G.m x : ℝ≥0∞) * (G.m y : ℝ≥0∞)
  have h := G.NH_le_of_coupling hp f (N := 2 * k) (L := k + j) (M := k + j) W ?_ ?_ ?_
  · exact h.trans_eq (two_mul _).symm
  · intro x y
    simp only [W]
    rw [ENNReal.tsum_comm]
    have e : ∀ t, ∑' z, G.heatK k x t * G.heatK k y t * G.heatK j z t * (G.m t : ℝ≥0∞) *
        (G.m z : ℝ≥0∞) * (G.m x : ℝ≥0∞) * (G.m y : ℝ≥0∞) =
        G.heatK k x t * G.heatK k y t * (G.m t : ℝ≥0∞) * (G.m x : ℝ≥0∞) * (G.m y : ℝ≥0∞) := by
      intro t
      calc _ = G.heatK k x t * G.heatK k y t * (G.m t : ℝ≥0∞) * (G.m x : ℝ≥0∞) *
            (G.m y : ℝ≥0∞) * ∑' z, G.heatK j z t * (G.m z : ℝ≥0∞) := by
            rw [← ENNReal.tsum_mul_left]
            congr 1; ext z; ring
        _ = _ := by rw [hnorm' j t, mul_one]
    simp_rw [e]
    rw [two_mul, G.heatK_add k k x y, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_right]
    congr 1; ext t
    rw [hsym k t y] <;> ring
  · intro x z
    simp only [W]
    rw [ENNReal.tsum_comm]
    have e : ∀ t, ∑' y, G.heatK k x t * G.heatK k y t * G.heatK j z t * (G.m t : ℝ≥0∞) *
        (G.m z : ℝ≥0∞) * (G.m x : ℝ≥0∞) * (G.m y : ℝ≥0∞) =
        G.heatK k x t * G.heatK j z t * (G.m t : ℝ≥0∞) * (G.m x : ℝ≥0∞) * (G.m z : ℝ≥0∞) := by
      intro t
      calc _ = G.heatK k x t * G.heatK j z t * (G.m t : ℝ≥0∞) * (G.m x : ℝ≥0∞) *
            (G.m z : ℝ≥0∞) * ∑' y, G.heatK k y t * (G.m y : ℝ≥0∞) := by
            rw [← ENNReal.tsum_mul_left]
            congr 1; ext y; ring
        _ = _ := by rw [hnorm' k t, mul_one]
    simp_rw [e]
    rw [G.heatK_add k j x z, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_right]
    congr 1; ext t
    rw [hsym j t z] <;> ring
  · intro y z
    simp only [W]
    rw [ENNReal.tsum_comm]
    have e : ∀ t, ∑' x, G.heatK k x t * G.heatK k y t * G.heatK j z t * (G.m t : ℝ≥0∞) *
        (G.m z : ℝ≥0∞) * (G.m x : ℝ≥0∞) * (G.m y : ℝ≥0∞) =
        G.heatK k y t * G.heatK j z t * (G.m t : ℝ≥0∞) * (G.m z : ℝ≥0∞) * (G.m y : ℝ≥0∞) := by
      intro t
      calc _ = G.heatK k y t * G.heatK j z t * (G.m t : ℝ≥0∞) * (G.m z : ℝ≥0∞) *
            (G.m y : ℝ≥0∞) * ∑' x, G.heatK k x t * (G.m x : ℝ≥0∞) := by
            rw [← ENNReal.tsum_mul_left]
            congr 1; ext x; ring
        _ = _ := by rw [hnorm' k t, mul_one]
    simp_rw [e]
    rw [add_comm k j, G.heatK_add j k z y, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_right]
    congr 1; ext t
    rw [hsym k t y] <;> ring

/-- `lem:time-subadditivity`(iii), written as `ε^{1/p} 𝒩_{p,r} ≤ 2 𝒩_{p,s}` for `1 ≤ r ≤ s`. -/
theorem NH_le_of_le {p : ℝ} (hp : 1 ≤ p) {ε : ℝ≥0} (hLB : G.DiagLB ε)
    {r s : ℕ} (hr : 1 ≤ r) (hrs : r ≤ s) (f : V → ℝ) :
    (ε : ℝ≥0∞) ^ (1 / p) * G.NH p r f ≤ 2 * G.NH p s f := by
  have hp0 : 0 < p := by linarith
  rcases Nat.even_or_odd r with ⟨k, hk⟩ | ⟨k, hk⟩
  · have h2 := G.NH_two_mul_le hp (k := k) (s := s) (by omega) (by omega) f
    rw [show r = 2 * k by omega]
    rcases isEmpty_or_nonempty V with hV | ⟨⟨x0⟩⟩
    · have h0 : G.NH p (2 * k) f = 0 := by
        simp [NH, Nfun, hp0]
      rw [h0, mul_zero]
      exact zero_le
    · have hε : (ε : ℝ≥0∞) ≤ 1 := by
        exact_mod_cast (hLB.2 x0).trans (G.trans_le_one x0 x0)
      have hε' : (ε : ℝ≥0∞) ^ (1 / p) ≤ 1 :=
        ENNReal.rpow_le_one hε (one_div_pos.mpr hp0).le
      calc (ε : ℝ≥0∞) ^ (1 / p) * G.NH p (2 * k) f ≤ 1 * G.NH p (2 * k) f :=
            mul_le_mul_of_nonneg_right hε' zero_le
        _ = G.NH p (2 * k) f := one_mul _
        _ ≤ 2 * G.NH p s f := h2
  · have h1 := G.NH_succ_ge hp0 hLB r f
    have h2 := G.NH_two_mul_le hp (k := k + 1) (s := s) (by omega) (by omega) f
    rw [show 2 * (k + 1) = r + 1 by omega] at h2
    exact h1.trans h2

/-! ### The restricted graph -/

theorem mem_reach_one_of_c_ne_zero {z y : V} (h : G.c z y ≠ 0) : y ∈ G.reach 1 z := by
  have hy : y ∈ G.nbr z := by
    by_contra hn
    exact h (G.c_eq_zero z y hn)
  rw [reach]
  exact Finset.mem_biUnion.mpr ⟨y, hy, by simp [reach]⟩

theorem heatK_mul_m_mul_m (j : ℕ) (x y : V) :
    G.heatK j x y * (G.m x : ℝ≥0∞) * (G.m y : ℝ≥0∞) = (G.transN j x y : ℝ≥0∞) * G.m x := by
  have e : G.heatKernel j x y * G.m y = G.transN j x y := G.heatKernel_mul_m j x y
  simp only [heatK]
  rw [mul_right_comm, ← ENNReal.coe_mul, e]

/-- Conductances of the restriction to `D`; the exit mass is moved to the diagonal. -/
def restrictC (D : Finset V) (a b : {x // x ∈ D}) : ℝ≥0 :=
  if (a : V) = b then G.c a a + ∑ z ∈ (G.nbr a).filter (fun z => z ∉ D), G.c a z else G.c a b

theorem sum_restrictC (D : Finset V) (a : {x // x ∈ D}) :
    ∑ b : {x // x ∈ D}, G.restrictC D a b = G.m a := by
  calc ∑ b : {x // x ∈ D}, G.restrictC D a b
      = ∑ z ∈ D, (if (a : V) = z then
          G.c a a + ∑ w ∈ (G.nbr a).filter (fun w => w ∉ D), G.c a w else G.c a z) :=
        Finset.sum_coe_sort D (fun z => if (a : V) = z then
          G.c a a + ∑ w ∈ (G.nbr a).filter (fun w => w ∉ D), G.c a w else G.c a z)
    _ = ∑ z ∈ D, (G.c a z + if (a : V) = z then
          ∑ w ∈ (G.nbr a).filter (fun w => w ∉ D), G.c a w else 0) := by
        refine Finset.sum_congr rfl fun z _ => ?_
        split_ifs with h
        · rw [h]
        · simp
    _ = ∑ z ∈ D, G.c a z + ∑ w ∈ (G.nbr a).filter (fun w => w ∉ D), G.c a w := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos a.2]
    _ = ∑ z ∈ (G.nbr a).filter (fun w => w ∈ D), G.c a z +
          ∑ w ∈ (G.nbr a).filter (fun w => w ∉ D), G.c a w := by
        congr 1
        symm
        refine Finset.sum_subset (fun z hz => (Finset.mem_filter.mp hz).2) (fun z hzD hz => ?_)
        apply G.c_eq_zero
        intro hn
        exact hz (Finset.mem_filter.mpr ⟨hn, hzD⟩)
    _ = G.m a := Finset.sum_filter_add_sum_filter_not _ _ _

/-- The weighted graph on `D` used in the finite reduction. -/
def restrict (D : Finset V) : WeightedGraph {x // x ∈ D} where
  c := G.restrictC D
  symm a b := by
    unfold restrictC
    by_cases h : (a : V) = b
    · have hab : a = b := Subtype.ext h
      subst hab
      rfl
    · rw [if_neg h, if_neg (Ne.symm h), G.symm]
  nbr _ := Finset.univ
  c_eq_zero _ _ h := absurd (Finset.mem_univ _) h
  mass_pos a := by
    rw [G.sum_restrictC D a]
    exact G.m_pos a

theorem restrict_m (D : Finset V) (a : {x // x ∈ D}) : (G.restrict D).m a = G.m a :=
  G.sum_restrictC D a

/-- All neighbours of `x` lie in `D`. -/
def Good (D : Finset V) (x : V) : Prop := ∀ y, G.c x y ≠ 0 → y ∈ D

theorem restrict_trans_of_good (D : Finset V) {a : {x // x ∈ D}} (hg : G.Good D a)
    (b : {x // x ∈ D}) : (G.restrict D).trans a b = G.trans a b := by
  simp only [trans, restrict_m]
  congr 1
  show G.restrictC D a b = G.c a b
  unfold restrictC
  split_ifs with h
  · have hE : ∑ z ∈ (G.nbr a).filter (fun z => z ∉ D), G.c a z = 0 :=
      Finset.sum_eq_zero fun z hz => by
        by_contra hc
        exact (Finset.mem_filter.mp hz).2 (hg z hc)
    rw [hE, add_zero, h]
  · rfl

/-- The restricted kernel agrees with `π_j` along paths through good vertices. -/
theorem restrict_transN_of_good (D : Finset V) :
    ∀ (j : ℕ) (a : {x // x ∈ D}), (∀ i < j, ∀ z ∈ G.reach i a, G.Good D z) →
      ∀ b : {x // x ∈ D}, (G.restrict D).transN j a b = G.transN j a b
  | 0, a, _, b => by
    simp only [transN]
    by_cases h : a = b
    · subst h
      simp
    · rw [if_neg h, if_neg (fun h' => h (Subtype.ext h'))]
  | j + 1, a, hg, b => by
    have hga : G.Good D a := hg 0 (Nat.succ_pos j) a (by simp [reach])
    have step : ∀ z : {x // x ∈ D}, (G.restrict D).trans a z * (G.restrict D).transN j z b =
        G.trans a z * G.transN j z b := by
      intro z
      rw [G.restrict_trans_of_good D hga z]
      by_cases hz : G.trans a z = 0
      · rw [hz, zero_mul, zero_mul]
      · have hz1 : (z : V) ∈ G.reach 1 a :=
          G.mem_reach_one_of_c_ne_zero (fun hc => hz (by simp [trans, hc]))
        rw [restrict_transN_of_good D j z (fun i hi w hw =>
          hg (1 + i) (by omega) w (G.mem_reach_add 1 i a z w hz1 hw)) b]
    calc (G.restrict D).transN (j + 1) a b
        = ∑ z : {x // x ∈ D}, (G.restrict D).trans a z * (G.restrict D).transN j z b := rfl
      _ = ∑ z : {x // x ∈ D}, G.trans a z * G.transN j z b :=
          Finset.sum_congr rfl fun z _ => step z
      _ = ∑ z ∈ D, G.trans a z * G.transN j z b :=
          Finset.sum_coe_sort D (fun z => G.trans a z * G.transN j z b)
      _ = ∑ z ∈ D ∪ G.nbr a, G.trans a z * G.transN j z b :=
          Finset.sum_subset Finset.subset_union_left (fun z _ hz => by
            have hc : G.c a z = 0 := by
              by_contra hc
              exact hz (hga z hc)
            simp [trans, hc])
      _ = ∑ z ∈ G.nbr a, G.trans a z * G.transN j z b :=
          (Finset.sum_subset Finset.subset_union_right (fun z _ hz => by
            simp [trans, G.c_eq_zero a z hz])).symm
      _ = G.transN (j + 1) a b := rfl

/-! ### Finite reduction (from the proof of `lem:heat-p-ge-two-multiples`) [T1]

For finitely supported `f` and a time horizon `N`, every `𝒩_{p,j}(f)`, `j ≤ N`,
is computed on a finite weighted graph obtained by collapsing the exit
transitions from `D_f = {d(·, supp f) ≤ N + 1}` into holding.
This turns every `ℓ²`-spectral argument into finite-dimensional linear algebra
(`Matrix.IsHermitian.spectral_theorem`). The restriction does not decrease
holding probabilities, so `(LB)` and `π(x,x) ≥ 1/2` pass to it. -/
theorem exists_finite_restriction (f : V → ℝ) (hf : (Function.support f).Finite)
    (N : ℕ) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (G' : WeightedGraph W) (ι : W → V),
      Function.Injective ι ∧
      (Function.support f ⊆ Set.range ι) ∧
      (∀ w, G'.m w = G.m (ι w)) ∧
      (∀ w w', w ≠ w' → G'.c w w' = G.c (ι w) (ι w')) ∧
      (∀ w, G.trans (ι w) (ι w) ≤ G'.trans w w) ∧
      ∀ p : ℝ, 0 < p → ∀ j ≤ N, G'.NH p j (f ∘ ι) = G.NH p j f := by
  set F : Finset V := hf.toFinset with hF
  have hFmem : ∀ x, f x ≠ 0 → x ∈ F := fun x hx => by
    rw [hF, Set.Finite.mem_toFinset]
    exact hx
  set D : Finset V := F.biUnion (G.reachUpTo (N + 1)) with hD
  have hFD : ∀ x ∈ F, x ∈ D := fun x hx => Finset.mem_biUnion.mpr ⟨x, hx, G.self_mem_reachUpTo _ x⟩
  refine ⟨{x // x ∈ D}, inferInstance, inferInstance, G.restrict D, Subtype.val,
    Subtype.val_injective, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact ⟨⟨x, hFD x (hFmem x hx)⟩, rfl⟩
  · intro w
    exact G.restrict_m D w
  · intro w w' hww
    show G.restrictC D w w' = _
    unfold restrictC
    rw [if_neg (fun h => hww (Subtype.ext h))]
  · intro w
    simp only [trans, restrict_m]
    gcongr
    show G.c w w ≤ G.restrictC D w w
    unfold restrictC
    rw [if_pos rfl]
    exact le_self_add
  · intro p hp j hj
    have hgood : ∀ a : {x // x ∈ D}, (a : V) ∈ F → ∀ i < j, ∀ z ∈ G.reach i a, G.Good D z := by
      intro a ha i hi z hz y hy
      have h1 := G.mem_reach_add i 1 a z y hz (G.mem_reach_one_of_c_ne_zero hy)
      exact Finset.mem_biUnion.mpr ⟨a, ha, G.mem_reachUpTo (by omega) h1⟩
    have hagree : ∀ a b : {x // x ∈ D}, (a : V) ∈ F →
        (G.restrict D).transN j a b = G.transN j a b :=
      fun a b ha => G.restrict_transN_of_good D j a (hgood a ha) b
    have hterm : ∀ a b : {x // x ∈ D}, ENNReal.ofReal |f a - f b| ^ p *
        (((G.restrict D).transN j a b : ℝ≥0∞) * (G.m a : ℝ≥0∞)) =
        ENNReal.ofReal |f a - f b| ^ p * ((G.transN j a b : ℝ≥0∞) * (G.m a : ℝ≥0∞)) := by
      intro a b
      by_cases hab : f a = f b
      · simp [hab, ENNReal.zero_rpow_of_pos hp]
      by_cases ha : (a : V) ∈ F
      · rw [hagree a b ha]
      · have hfa : f a = 0 := by
          by_contra h
          exact ha (hFmem a h)
        have hb : (b : V) ∈ F := hFmem b (fun h => hab (by rw [hfa, h]))
        have e1 := (G.restrict D).m_mul_transN j a b
        have e2 := G.m_mul_transN j a b
        rw [restrict_m, restrict_m] at e1
        rw [mul_comm ((G.restrict D).transN j a b : ℝ≥0∞), e1, mul_comm (G.transN j a b : ℝ≥0∞),
          e2, hagree b a hb]
    have hzero : ∀ x y, (x ∉ D ∨ y ∉ D) →
        ENNReal.ofReal |f x - f y| ^ p * ((G.transN j x y : ℝ≥0∞) * G.m x) = 0 := by
      intro x y hxy
      by_cases hab : f x = f y
      · simp [hab, ENNReal.zero_rpow_of_pos hp]
      by_cases ht : G.transN j x y = 0
      · simp [ht]
      exfalso
      by_cases hx : f x = 0
      · have hyF : y ∈ F := hFmem y (fun h => hab (by rw [hx, h]))
        have hxD : x ∈ D :=
          Finset.mem_biUnion.mpr ⟨y, hyF, G.mem_reachUpTo (by omega) (G.mem_reach_symm ht)⟩
        rcases hxy with h | h
        · exact h hxD
        · exact h (hFD y hyF)
      · have hxF : x ∈ F := hFmem x hx
        have hyD : y ∈ D :=
          Finset.mem_biUnion.mpr ⟨x, hxF, G.mem_reachUpTo (by omega) (G.transN_ne_zero_mem ht)⟩
        rcases hxy with h | h
        · exact h (hFD x hxF)
        · exact h hyD
    unfold NH Nfun
    congr 1
    simp_rw [WeightedGraph.heatK_mul_m_mul_m, restrict_m, Function.comp_apply]
    rw [tsum_eq_sum (s := D)
      (fun x hx => (tsum_congr fun y => hzero x y (Or.inl hx)).trans tsum_zero)]
    simp_rw [tsum_fintype]
    rw [← Finset.sum_coe_sort D]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [tsum_eq_sum (s := D) (fun y hy => hzero a y (Or.inr hy)), ← Finset.sum_coe_sort D]
    exact Finset.sum_congr rfl fun b _ => hterm a b

theorem mem_reachUpTo_trans {a b : ℕ} {x z w : V} (hz : z ∈ G.reachUpTo a x)
    (hw : w ∈ G.reachUpTo b z) : w ∈ G.reachUpTo (a + b) x := by
  obtain ⟨i, hi, hz'⟩ := Finset.mem_biUnion.mp hz
  obtain ⟨j, hj, hw'⟩ := Finset.mem_biUnion.mp hw
  rw [Finset.mem_range] at hi hj
  exact G.mem_reachUpTo (by omega) (G.mem_reach_add i j x z w hz' hw')

theorem mem_reachUpTo_mono {a b : ℕ} (hab : a ≤ b) {x w : V} (hw : w ∈ G.reachUpTo a x) :
    w ∈ G.reachUpTo b x := by
  obtain ⟨i, hi, hw'⟩ := Finset.mem_biUnion.mp hw
  rw [Finset.mem_range] at hi
  exact G.mem_reachUpTo (by omega) hw'

theorem restrict_trans_self_ge (D : Finset V) (w : {x // x ∈ D}) :
    G.trans w w ≤ (G.restrict D).trans w w := by
  simp only [trans, restrict_m]
  gcongr
  show G.c w w ≤ G.restrictC D w w
  unfold restrictC
  rw [if_pos rfl]
  exact le_self_add

/-- The finite reduction for an arbitrary `D` containing the `(N+1)`-neighbourhood of the
support. -/
theorem restrict_NH_eq (D : Finset V) (f : V → ℝ) (F : Finset V)
    (hFmem : ∀ x, f x ≠ 0 → x ∈ F) (N : ℕ) (hD : ∀ x ∈ F, ∀ y ∈ G.reachUpTo (N + 1) x, y ∈ D)
    (p : ℝ) (hp : 0 < p) (j : ℕ) (hj : j ≤ N) :
    (G.restrict D).NH p j (f ∘ Subtype.val) = G.NH p j f := by
  have hFD : ∀ x ∈ F, x ∈ D := fun x hx => hD x hx _ (G.self_mem_reachUpTo _ x)
  have hgood : ∀ a : {x // x ∈ D}, (a : V) ∈ F → ∀ i < j, ∀ z ∈ G.reach i a, G.Good D z := by
    intro a ha i hi z hz y hy
    have h1 := G.mem_reach_add i 1 a z y hz (G.mem_reach_one_of_c_ne_zero hy)
    exact hD a ha _ (G.mem_reachUpTo (by omega) h1)
  have hagree : ∀ a b : {x // x ∈ D}, (a : V) ∈ F →
      (G.restrict D).transN j a b = G.transN j a b :=
    fun a b ha => G.restrict_transN_of_good D j a (hgood a ha) b
  have hterm : ∀ a b : {x // x ∈ D}, ENNReal.ofReal |f a - f b| ^ p *
      (((G.restrict D).transN j a b : ℝ≥0∞) * (G.m a : ℝ≥0∞)) =
      ENNReal.ofReal |f a - f b| ^ p * ((G.transN j a b : ℝ≥0∞) * (G.m a : ℝ≥0∞)) := by
    intro a b
    by_cases hab : f a = f b
    · simp [hab, ENNReal.zero_rpow_of_pos hp]
    by_cases ha : (a : V) ∈ F
    · rw [hagree a b ha]
    · have hfa : f a = 0 := by
        by_contra h
        exact ha (hFmem a h)
      have hb : (b : V) ∈ F := hFmem b (fun h => hab (by rw [hfa, h]))
      have e1 := (G.restrict D).m_mul_transN j a b
      have e2 := G.m_mul_transN j a b
      rw [restrict_m, restrict_m] at e1
      rw [mul_comm ((G.restrict D).transN j a b : ℝ≥0∞), e1, mul_comm (G.transN j a b : ℝ≥0∞),
        e2, hagree b a hb]
  have hzero : ∀ x y, (x ∉ D ∨ y ∉ D) →
      ENNReal.ofReal |f x - f y| ^ p * ((G.transN j x y : ℝ≥0∞) * G.m x) = 0 := by
    intro x y hxy
    by_cases hab : f x = f y
    · simp [hab, ENNReal.zero_rpow_of_pos hp]
    by_cases ht : G.transN j x y = 0
    · simp [ht]
    exfalso
    by_cases hx : f x = 0
    · have hyF : y ∈ F := hFmem y (fun h => hab (by rw [hx, h]))
      have hxD : x ∈ D :=
        hD y hyF _ (G.mem_reachUpTo (by omega) (G.mem_reach_symm ht))
      rcases hxy with h | h
      · exact h hxD
      · exact h (hFD y hyF)
    · have hxF : x ∈ F := hFmem x hx
      have hyD : y ∈ D :=
        hD x hxF _ (G.mem_reachUpTo (by omega) (G.transN_ne_zero_mem ht))
      rcases hxy with h | h
      · exact h (hFD x hxF)
      · exact h hyD
  unfold NH Nfun
  congr 1
  simp_rw [WeightedGraph.heatK_mul_m_mul_m, restrict_m, Function.comp_apply]
  rw [tsum_eq_sum (s := D)
    (fun x hx => (tsum_congr fun y => hzero x y (Or.inl hx)).trans tsum_zero)]
  simp_rw [tsum_fintype]
  rw [← Finset.sum_coe_sort D]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [tsum_eq_sum (s := D) (fun y hy => hzero a y (Or.inr hy)), ← Finset.sum_coe_sort D]
  exact Finset.sum_congr rfl fun b _ => hterm a b

/-! ### Section 4.1: weak monotonicity under `(LB)` -/

/-- Minkowski's inequality for `𝒩_{p,n}`: `𝒩_{p,n}(f + g) ≤ 𝒩_{p,n}(f) + 𝒩_{p,n}(g)`. -/
theorem NH_add_fun_le {p : ℝ} (hp : 1 ≤ p) (n : ℕ) (f g : V → ℝ) :
    G.NH p n (f + g) ≤ G.NH p n f + G.NH p n g := by
  have hp0 : 0 < p := by linarith
  have hq : 0 ≤ 1 / p := (one_div_pos.mpr hp0).le
  have hpow : ∀ c w : ℝ≥0∞, (c * w ^ (1 / p)) ^ p = c ^ p * w := fun c w => by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
      ENNReal.rpow_one]
  obtain ⟨w, hw⟩ : ∃ w : V → V → ℝ≥0∞,
      ∀ x y, w x y = G.heatK n x y * (G.m x : ℝ≥0∞) * (G.m y : ℝ≥0∞) := ⟨_, fun _ _ => rfl⟩
  have hle : ∀ x y, ENNReal.ofReal |(f + g) x - (f + g) y| ^ p * w x y ≤
      (ENNReal.ofReal |f x - f y| * w x y ^ (1 / p) +
        ENNReal.ofReal |g x - g y| * w x y ^ (1 / p)) ^ p := by
    intro x y
    rw [← add_mul, hpow]
    apply mul_le_mul_of_nonneg_right _ zero_le
    apply ENNReal.rpow_le_rpow _ hp0.le
    rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    calc |(f + g) x - (f + g) y| = |(f x - f y) + (g x - g y)| := by
          simp only [Pi.add_apply]
          congr 1
          ring
      _ ≤ _ := abs_add_le' _ _
  unfold NH Nfun
  simp_rw [← hw]
  calc (∑' x, ∑' y, ENNReal.ofReal |(f + g) x - (f + g) y| ^ p * w x y) ^ (1 / p)
      ≤ (∑' x, ∑' y, (ENNReal.ofReal |f x - f y| * w x y ^ (1 / p) +
          ENNReal.ofReal |g x - g y| * w x y ^ (1 / p)) ^ p) ^ (1 / p) :=
        ENNReal.rpow_le_rpow (tsum_le_tsum fun x => tsum_le_tsum fun y => hle x y) hq
    _ ≤ (∑' x, ∑' y, (ENNReal.ofReal |f x - f y| * w x y ^ (1 / p)) ^ p) ^ (1 / p) +
        (∑' x, ∑' y, (ENNReal.ofReal |g x - g y| * w x y ^ (1 / p)) ^ p) ^ (1 / p) := by
        rw [tsum_tsum_eq_prod (fun x y => (ENNReal.ofReal |f x - f y| * w x y ^ (1 / p) +
            ENNReal.ofReal |g x - g y| * w x y ^ (1 / p)) ^ p),
          tsum_tsum_eq_prod (fun x y => (ENNReal.ofReal |f x - f y| * w x y ^ (1 / p)) ^ p),
          tsum_tsum_eq_prod (fun x y => (ENNReal.ofReal |g x - g y| * w x y ^ (1 / p)) ^ p)]
        exact tsum_Lp_add_le hp _ _
    _ = _ := by simp_rw [hpow]

section PowGraph

variable {W : Type} [Fintype W] [DecidableEq W] (G' : WeightedGraph W)

theorem sum_transN_univ (k : ℕ) (x : W) : ∑ y, G'.transN k x y = 1 := by
  have h := G'.tsum_transN k x
  rw [tsum_fintype] at h
  exact_mod_cast h

theorem m_mul_transN_nnreal (k : ℕ) (x y : W) :
    G'.m x * G'.transN k x y = G'.m y * G'.transN k y x := by
  have h := G'.m_mul_transN k x y
  exact_mod_cast h

/-- The `s`-step graph `c^{(s)}_{xy} = m(x) π_s(x,y)` of a finite weighted graph. -/
def powGraph (s : ℕ) : WeightedGraph W where
  c x y := G'.m x * G'.transN s x y
  symm x y := G'.m_mul_transN_nnreal s x y
  nbr _ := Finset.univ
  c_eq_zero _ _ h := absurd (Finset.mem_univ _) h
  mass_pos x := by
    rw [← Finset.mul_sum, G'.sum_transN_univ s x, mul_one]
    exact G'.m_pos x

theorem powGraph_m (s : ℕ) (x : W) : (G'.powGraph s).m x = G'.m x := by
  show ∑ y ∈ Finset.univ, G'.m x * G'.transN s x y = _
  rw [← Finset.mul_sum, G'.sum_transN_univ s x, mul_one]

theorem powGraph_trans (s : ℕ) (x y : W) : (G'.powGraph s).trans x y = G'.transN s x y := by
  have hx : G'.m x ≠ 0 := (G'.m_pos x).ne'
  simp only [trans, powGraph_m]
  show G'.m x * G'.transN s x y / G'.m x = _
  field_simp

theorem powGraph_transN (s : ℕ) :
    ∀ (k : ℕ) (x y : W), (G'.powGraph s).transN k x y = G'.transN (k * s) x y
  | 0, x, y => by simp [transN]
  | k + 1, x, y => by
    have hck := G'.sum_eq_transN_add s (k * s) x y Finset.univ
      (fun z hz => absurd (Finset.mem_univ z) hz)
    have h : ((G'.powGraph s).transN (k + 1) x y : ℝ) =
        ∑ z, (G'.transN s x z : ℝ) * G'.transN (k * s) z y := by
      show ((∑ z ∈ Finset.univ, (G'.powGraph s).trans x z * (G'.powGraph s).transN k z y : ℝ≥0) : ℝ)
        = _
      push_cast
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [powGraph_trans, powGraph_transN s k z y]
    rw [show (k + 1) * s = s + k * s by ring]
    exact_mod_cast h.trans hck

theorem powGraph_NH (s k : ℕ) (p : ℝ) (g : W → ℝ) :
    (G'.powGraph s).NH p k g = G'.NH p (k * s) g := by
  unfold NH Nfun
  simp_rw [WeightedGraph.heatK_mul_m_mul_m, powGraph_m, powGraph_transN]

end PowGraph

/-- Averages of a nonincreasing sequence are nonincreasing:
`s ∑_{j<r} d_j ≤ r ∑_{j<s} d_j` for `s ≤ r`. -/
theorem avg_antitone_aux (d : ℕ → ℝ) (hd : ∀ j, d (j + 1) ≤ d j) {s r : ℕ} (hsr : s ≤ r) :
    (s : ℝ) * ∑ j ∈ Finset.range r, d j ≤ r * ∑ j ∈ Finset.range s, d j := by
  have hanti : Antitone d := antitone_nat_of_succ_le hd
  induction r, hsr using Nat.le_induction with
  | base => exact le_refl _
  | succ r hsr ih =>
    rw [Finset.sum_range_succ]
    have hsd : (s : ℝ) * d r ≤ ∑ j ∈ Finset.range s, d j := by
      calc (s : ℝ) * d r = ∑ j ∈ Finset.range s, d r := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ j ∈ Finset.range s, d j := Finset.sum_le_sum fun j hj =>
            hanti (by have := Finset.mem_range.mp hj; omega)
    push_cast
    linarith

section QuadForm

variable {W : Type} [Fintype W] [DecidableEq W] (H : WeightedGraph W)

/-- `P^k u(x) = ∑_y π_k(x,y) u(y)` on a finite graph. -/
def Pf (k : ℕ) (u : W → ℝ) (x : W) : ℝ := ∑ y, (H.transN k x y : ℝ) * u y

/-- `⟨u, v⟩ = ∑_x u(x) v(x) m(x)`. -/
def ip (u v : W → ℝ) : ℝ := ∑ x, u x * v x * (H.m x : ℝ)

theorem sum_transN_univ_real (k : ℕ) (x : W) : ∑ y, (H.transN k x y : ℝ) = 1 := by
  have h := H.sum_transN_univ k x
  exact_mod_cast h

theorem Pf_zero (u : W → ℝ) : H.Pf 0 u = u := by
  funext x
  simp only [Pf, transN]
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hy
    simp [Ne.symm hy]
  · intro h
    exact absurd (Finset.mem_univ x) h

theorem Pf_comp (j k : ℕ) (u : W → ℝ) : H.Pf j (H.Pf k u) = H.Pf (j + k) u := by
  funext x
  simp only [Pf, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← H.sum_eq_transN_add j k x y Finset.univ (fun z hz => absurd (Finset.mem_univ z) hz),
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun z _ => by ring

theorem Pf_sub (k : ℕ) (u v : W → ℝ) : H.Pf k (u - v) = H.Pf k u - H.Pf k v := by
  funext x
  simp only [Pf, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem ip_sub_left (u v w : W → ℝ) : H.ip (u - v) w = H.ip u w - H.ip v w := by
  simp only [ip, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem ip_sub_right (u v w : W → ℝ) : H.ip u (v - w) = H.ip u v - H.ip u w := by
  simp only [ip, Pi.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]

theorem ip_self_nonneg (u : W → ℝ) : 0 ≤ H.ip u u :=
  Finset.sum_nonneg fun x _ => mul_nonneg (mul_self_nonneg _) (H.m x).2

/-- Self-adjointness of `P^k` in `ℓ²(m)` (reversibility). -/
theorem ip_Pf_left (k : ℕ) (u v : W → ℝ) : H.ip (H.Pf k u) v = H.ip u (H.Pf k v) := by
  simp only [ip, Pf, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  have h := H.m_mul_transN_real k x y
  linear_combination (u y * v x) * h

theorem sum_t_m_sq_left (k : ℕ) (u : W → ℝ) :
    ∑ x, ∑ y, (H.transN k x y : ℝ) * H.m x * u x ^ 2 = H.ip u u := by
  simp only [ip]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_mul, ← Finset.sum_mul, H.sum_transN_univ_real k x]
  ring

theorem sum_t_m_sq_right (k : ℕ) (u : W → ℝ) :
    ∑ x, ∑ y, (H.transN k x y : ℝ) * H.m x * u y ^ 2 = H.ip u u := by
  rw [Finset.sum_comm]
  simp only [ip]
  refine Finset.sum_congr rfl fun y _ => ?_
  calc ∑ x, (H.transN k x y : ℝ) * H.m x * u y ^ 2
      = ∑ x, (H.transN k y x : ℝ) * H.m y * u y ^ 2 :=
        Finset.sum_congr rfl fun x _ => by
          rw [mul_comm (H.transN k x y : ℝ), H.m_mul_transN_real]
          ring
    _ = u y * u y * H.m y := by
        rw [← Finset.sum_mul, ← Finset.sum_mul, H.sum_transN_univ_real k y]
        ring

theorem sum_t_m_cross (k : ℕ) (u v : W → ℝ) :
    ∑ x, ∑ y, (H.transN k x y : ℝ) * H.m x * (u x * v y) = H.ip (H.Pf k v) u := by
  simp only [ip, Pf]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun y _ => by ring

theorem sum_t_m_add_sq (k : ℕ) (u : W → ℝ) :
    ∑ x, ∑ y, (H.transN k x y : ℝ) * H.m x * (u x + u y) ^ 2 =
      2 * H.ip u u + 2 * H.ip (H.Pf k u) u := by
  have e : ∀ x y, (H.transN k x y : ℝ) * H.m x * (u x + u y) ^ 2 =
      (H.transN k x y : ℝ) * H.m x * u x ^ 2 + (H.transN k x y : ℝ) * H.m x * u y ^ 2 +
        2 * ((H.transN k x y : ℝ) * H.m x * (u x * u y)) := fun x y => by ring
  simp_rw [e, Finset.sum_add_distrib, ← Finset.mul_sum, H.sum_t_m_sq_left, H.sum_t_m_sq_right,
    H.sum_t_m_cross]
  ring

theorem sum_t_m_sub_sq (k : ℕ) (u : W → ℝ) :
    ∑ x, ∑ y, (H.transN k x y : ℝ) * H.m x * (u x - u y) ^ 2 =
      2 * H.ip u u - 2 * H.ip (H.Pf k u) u := by
  have e : ∀ x y, (H.transN k x y : ℝ) * H.m x * (u x - u y) ^ 2 =
      (H.transN k x y : ℝ) * H.m x * u x ^ 2 + (H.transN k x y : ℝ) * H.m x * u y ^ 2 -
        2 * ((H.transN k x y : ℝ) * H.m x * (u x * u y)) := fun x y => by ring
  simp_rw [e, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    H.sum_t_m_sq_left, H.sum_t_m_sq_right, H.sum_t_m_cross]
  ring

/-- `⟨(I + P^k) u, u⟩ ≥ 0`. -/
theorem ip_add_Pf_nonneg (k : ℕ) (u : W → ℝ) : 0 ≤ H.ip u u + H.ip (H.Pf k u) u := by
  have h := H.sum_t_m_add_sq k u
  have hnn : 0 ≤ ∑ x, ∑ y, (H.transN k x y : ℝ) * H.m x * (u x + u y) ^ 2 :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => by positivity
  linarith

theorem ip_Pf_two_mul (i : ℕ) (h : W → ℝ) :
    H.ip (H.Pf (2 * i) h) h = H.ip (H.Pf i h) (H.Pf i h) := by
  rw [two_mul, ← H.Pf_comp, H.ip_Pf_left]

theorem pair_nonneg (i : ℕ) (h : W → ℝ) :
    0 ≤ H.ip (H.Pf (2 * i) h) h + H.ip (H.Pf (2 * i + 1) h) h := by
  have e : H.ip (H.Pf (2 * i + 1) h) h = H.ip (H.Pf 1 (H.Pf i h)) (H.Pf i h) := by
    rw [show 2 * i + 1 = i + (1 + i) by ring, ← H.Pf_comp, H.ip_Pf_left, H.Pf_comp]
  rw [H.ip_Pf_two_mul, e]
  exact H.ip_add_Pf_nonneg 1 (H.Pf i h)

/-- `∑_{j<n} ⟨P^j h, h⟩ ≥ 0` (pairing even and odd powers). -/
theorem sum_ip_Pf_nonneg (h : W → ℝ) (n : ℕ) :
    0 ≤ ∑ j ∈ Finset.range n, H.ip (H.Pf j h) h := by
  have heven : ∀ i, 0 ≤ ∑ j ∈ Finset.range (2 * i), H.ip (H.Pf j h) h := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [show 2 * (i + 1) = 2 * i + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ]
      have := H.pair_nonneg i h
      linarith
  rcases Nat.even_or_odd' n with ⟨i, rfl | rfl⟩
  · exact heven i
  · rw [Finset.sum_range_succ]
    have h1 := H.ip_Pf_two_mul i h
    have h2 := H.ip_self_nonneg (H.Pf i h)
    have h3 := heven i
    linarith

theorem quad_step (g : W → ℝ) (k : ℕ) :
    H.ip (H.Pf k g) g - H.ip (H.Pf (k + 1) g) g ≤ H.ip g g - H.ip (H.Pf 1 g) g := by
  obtain ⟨h, hh⟩ : ∃ h : W → ℝ, h = g - H.Pf 1 g := ⟨_, rfl⟩
  have hterm : ∀ j, H.ip (H.Pf j h) h = H.ip (H.Pf j h) g - H.ip (H.Pf (j + 1) h) g := by
    intro j
    calc H.ip (H.Pf j h) h = H.ip (H.Pf j h) (g - H.Pf 1 g) := by rw [← hh]
      _ = H.ip (H.Pf j h) g - H.ip (H.Pf j h) (H.Pf 1 g) := H.ip_sub_right _ _ _
      _ = H.ip (H.Pf j h) g - H.ip (H.Pf (j + 1) h) g := by
          rw [← H.ip_Pf_left, H.Pf_comp, add_comm 1 j]
  have htel : ∑ j ∈ Finset.range k, H.ip (H.Pf j h) h =
      H.ip (H.Pf 0 h) g - H.ip (H.Pf k h) g := by
    rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_range_sub']
  have hnn := H.sum_ip_Pf_nonneg h k
  rw [htel, H.Pf_zero, hh, H.Pf_sub, H.ip_sub_left, H.ip_sub_left, H.Pf_comp k 1] at hnn
  linarith

theorem quad_main (g : W → ℝ) (n : ℕ) :
    H.ip g g - H.ip (H.Pf n g) g ≤ n * (H.ip g g - H.ip (H.Pf 1 g) g) := by
  have htel : H.ip g g - H.ip (H.Pf n g) g =
      ∑ k ∈ Finset.range n, (H.ip (H.Pf k g) g - H.ip (H.Pf (k + 1) g) g) := by
    rw [Finset.sum_range_sub', H.Pf_zero]
  rw [htel]
  calc _ ≤ ∑ k ∈ Finset.range n, (H.ip g g - H.ip (H.Pf 1 g) g) :=
        Finset.sum_le_sum fun k _ => H.quad_step g k
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem NH_two_sq (k : ℕ) (g : W → ℝ) :
    H.NH 2 k g ^ (2 : ℝ) =
      ENNReal.ofReal (∑ x, ∑ y, (H.transN k x y : ℝ) * H.m x * (g x - g y) ^ 2) := by
  rw [H.NH_rpow_eq (by norm_num : (0 : ℝ) < 2)]
  simp_rw [WeightedGraph.heatK_mul_m_mul_m, tsum_fintype]
  rw [ENNReal.ofReal_sum_of_nonneg (fun x _ => Finset.sum_nonneg fun y _ => by positivity)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun y _ => by positivity)]
  refine Finset.sum_congr rfl fun y _ => ?_
  have e1 : ENNReal.ofReal |g x - g y| ^ (2 : ℝ) = ENNReal.ofReal ((g x - g y) ^ 2) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num), Real.rpow_two, sq_abs]
  rw [e1, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]
  ring

/-- `𝒩_{2,n}² ≤ n 𝒩_{2,1}²` on a finite graph. -/
theorem NH_two_sq_le (n : ℕ) (g : W → ℝ) : H.NH 2 n g ^ (2 : ℝ) ≤ n * H.NH 2 1 g ^ (2 : ℝ) := by
  rw [H.NH_two_sq, H.NH_two_sq, H.sum_t_m_sub_sq, H.sum_t_m_sub_sq, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
  apply ENNReal.ofReal_le_ofReal
  have := H.quad_main g n
  linarith

/-! ### `L²` bridge bound on finite graphs (`lem:L2-bridge`, `s = 1`) [T2]

A Lyons–Zheng type argument written without path measures: `PhiB` and `QB` are the
first and second moments of `∑_{k<n} G(X_k, X_{k+1})` along paths from `a` to `b`,
defined by first-step recursion. Then `Φ_n² ≤ π_n Q_n` (Cauchy–Schwarz), and for
antisymmetric `G`, `∑ m Q_n ≤ n ‖G‖²_{ν_1}` because the cross terms are
`-2 ∑_{k<j} ⟨P^k dG, dG⟩ ≤ 0`. -/

theorem cs_aux {ι : Type*} (s : Finset ι) (α w β : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hβ : ∀ i, 0 ≤ β i) (h : ∀ i, α i ^ 2 ≤ w i * β i) :
    (∑ i ∈ s, α i) ^ 2 ≤ (∑ i ∈ s, w i) * ∑ i ∈ s, β i := by
  have h1 : ∀ i, |α i| ≤ Real.sqrt (w i) * Real.sqrt (β i) := by
    intro i
    rw [← Real.sqrt_mul (hw i), ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (h i)
  have h2 : |∑ i ∈ s, α i| ≤ ∑ i ∈ s, Real.sqrt (w i) * Real.sqrt (β i) :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => h1 i)
  have h3 := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (w i))
    (fun i => Real.sqrt (β i))
  have e1 : ∀ i, Real.sqrt (w i) ^ 2 = w i := fun i => Real.sq_sqrt (hw i)
  have e2 : ∀ i, Real.sqrt (β i) ^ 2 = β i := fun i => Real.sq_sqrt (hβ i)
  simp only [e1, e2] at h3
  calc (∑ i ∈ s, α i) ^ 2 = |∑ i ∈ s, α i| ^ 2 := (sq_abs _).symm
    _ ≤ (∑ i ∈ s, Real.sqrt (w i) * Real.sqrt (β i)) ^ 2 := by gcongr
    _ ≤ _ := h3

theorem transN_add_univ (i j : ℕ) (x y : W) :
    (H.transN (i + j) x y : ℝ) = ∑ z, (H.transN i x z : ℝ) * H.transN j z y := by
  rw [H.transN_add_sum i j x y]
  exact Finset.sum_subset (Finset.subset_univ _) (fun z _ hz => by
    simp [H.transN_eq_zero_of_not_mem_reach i x z hz])

/-- `T_{n,1}` on a finite graph. -/
def TB (n : ℕ) (J : W → W → ℝ) (u v : W) : ℝ :=
  ∑ k ∈ Finset.range n, ∑ a, ∑ b, (H.transN k u a : ℝ) * H.transN (n - 1 - k) v b * J a b

theorem TB_antisymm (n : ℕ) (J : W → W → ℝ) (hJ : ∀ a b, J b a = -J a b) (u v : W) :
    H.TB n J v u = -H.TB n J u v := by
  set S : ℕ → ℝ := fun k => ∑ a, ∑ b, (H.transN k v a : ℝ) * H.transN (n - 1 - k) u b * J a b
    with hS
  have e : H.TB n J v u = ∑ k ∈ Finset.range n, S k := rfl
  rw [e, ← Finset.sum_range_reflect S n]
  unfold TB
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : n - 1 - (n - 1 - k) = k := by
    have := Finset.mem_range.mp hk
    omega
  simp only [hS, hk']
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hJ]
  ring

/-- First moment of `∑_k G(X_k, X_{k+1})` on `n`-step paths from `a` to `b`. -/
def PhiB (Gf : W → W → ℝ) : ℕ → W → W → ℝ
  | 0, _, _ => 0
  | n + 1, a, b => ∑ c, (H.transN 1 a c : ℝ) * (Gf a c * H.transN n c b + PhiB Gf n c b)

/-- Second moment of `∑_k G(X_k, X_{k+1})` on `n`-step paths from `a` to `b`. -/
def QB (Gf : W → W → ℝ) : ℕ → W → W → ℝ
  | 0, _, _ => 0
  | n + 1, a, b => ∑ c, (H.transN 1 a c : ℝ) *
      (Gf a c ^ 2 * H.transN n c b + 2 * Gf a c * H.PhiB Gf n c b + QB Gf n c b)

/-- Divergence `dG(a) = ∑_c π(a,c) G(a,c)`. -/
def dB (Gf : W → W → ℝ) (a : W) : ℝ := ∑ c, (H.transN 1 a c : ℝ) * Gf a c

/-- `‖G‖²_{L²(ν_1)}`. -/
def nB1 (Gf : W → W → ℝ) : ℝ := ∑ a, ∑ c, (H.m a : ℝ) * H.transN 1 a c * Gf a c ^ 2

/-- `∑_{a,b} m(a) Q_n(a,b)`. -/
def EB (Gf : W → W → ℝ) (n : ℕ) : ℝ := ∑ a, ∑ b, (H.m a : ℝ) * H.QB Gf n a b

theorem sum3_aux (A : W → ℝ) (B R : W → W → ℝ) :
    ∑ u, ∑ v, (∑ c, A c * B c u) * R u v = ∑ c, A c * ∑ u, ∑ v, B c u * R u v := by
  simp only [Finset.sum_mul, Finset.mul_sum]
  calc ∑ u, ∑ v, ∑ c, A c * B c u * R u v = ∑ u, ∑ c, ∑ v, A c * B c u * R u v :=
        Finset.sum_congr rfl fun u _ => Finset.sum_comm
    _ = ∑ c, ∑ u, ∑ v, A c * B c u * R u v := Finset.sum_comm
    _ = ∑ c, ∑ u, ∑ v, A c * (B c u * R u v) := by simp only [mul_assoc]

theorem PhiB_eq (Gf : W → W → ℝ) (n : ℕ) (a b : W) :
    H.PhiB Gf n a b = ∑ k ∈ Finset.range n, ∑ u, ∑ v,
      (H.transN k a u : ℝ) * H.transN 1 u v * H.transN (n - 1 - k) v b * Gf u v := by
  induction n generalizing a b with
  | zero => simp [PhiB]
  | succ n ih =>
    rw [Finset.sum_range_succ']
    have h0 : ∑ u, ∑ v, (H.transN 0 a u : ℝ) * H.transN 1 u v *
        H.transN (n + 1 - 1 - 0) v b * Gf u v =
        ∑ c, (H.transN 1 a c : ℝ) * (Gf a c * H.transN n c b) := by
      rw [Finset.sum_eq_single a (fun u _ hu => by simp [transN, Ne.symm hu]) (by simp)]
      refine Finset.sum_congr rfl fun c _ => ?_
      have e0 : (H.transN 0 a a : ℝ) = 1 := by simp [transN]
      rw [e0, show n + 1 - 1 - 0 = n by omega]
      ring
    have hk : ∀ k ∈ Finset.range n, ∑ u, ∑ v, (H.transN (k + 1) a u : ℝ) * H.transN 1 u v *
        H.transN (n + 1 - 1 - (k + 1)) v b * Gf u v =
        ∑ c, (H.transN 1 a c : ℝ) * ∑ u, ∑ v, (H.transN k c u : ℝ) * H.transN 1 u v *
          H.transN (n - 1 - k) v b * Gf u v := by
      intro k _
      have e : n + 1 - 1 - (k + 1) = n - 1 - k := by omega
      calc ∑ u, ∑ v, (H.transN (k + 1) a u : ℝ) * H.transN 1 u v *
            H.transN (n + 1 - 1 - (k + 1)) v b * Gf u v
          = ∑ u, ∑ v, (∑ c, (H.transN 1 a c : ℝ) * H.transN k c u) *
              ((H.transN 1 u v : ℝ) * H.transN (n - 1 - k) v b * Gf u v) := by
            refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
            rw [e, show k + 1 = 1 + k by ring, H.transN_add_univ 1 k]
            ring
        _ = ∑ c, (H.transN 1 a c : ℝ) * ∑ u, ∑ v, (H.transN k c u : ℝ) *
              ((H.transN 1 u v : ℝ) * H.transN (n - 1 - k) v b * Gf u v) :=
            sum3_aux (fun c => (H.transN 1 a c : ℝ)) (fun c u => (H.transN k c u : ℝ))
              (fun u v => (H.transN 1 u v : ℝ) * H.transN (n - 1 - k) v b * Gf u v)
        _ = _ := by simp only [mul_assoc]
    simp only [PhiB, ih]
    rw [Finset.sum_congr rfl hk, h0]
    conv_rhs => rw [Finset.sum_comm (s := Finset.range n) (t := Finset.univ)]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.mul_sum]
    ring

theorem PhiB_sq_le (Gf : W → W → ℝ) (n : ℕ) (a b : W) :
    H.PhiB Gf n a b ^ 2 ≤ (H.transN n a b : ℝ) * H.QB Gf n a b ∧ 0 ≤ H.QB Gf n a b := by
  induction n generalizing a b with
  | zero => simp [PhiB, QB]
  | succ n ih =>
    have hw : ∀ c, 0 ≤ (H.transN 1 a c : ℝ) * H.transN n c b := fun c => by positivity
    have hβ : ∀ c, 0 ≤ (H.transN 1 a c : ℝ) * (Gf a c ^ 2 * H.transN n c b +
        2 * Gf a c * H.PhiB Gf n c b + H.QB Gf n c b) := by
      intro c
      apply mul_nonneg (by positivity)
      obtain ⟨h1, h2⟩ := ih c b
      by_cases ht : (H.transN n c b : ℝ) = 0
      · have hP : H.PhiB Gf n c b = 0 := by
          rw [ht, zero_mul] at h1
          exact pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm h1 (sq_nonneg _))
        rw [hP, ht]
        simpa using h2
      · have htp : 0 < (H.transN n c b : ℝ) := lt_of_le_of_ne (by positivity) (Ne.symm ht)
        have : 0 ≤ (H.transN n c b : ℝ) * (Gf a c ^ 2 * H.transN n c b +
            2 * Gf a c * H.PhiB Gf n c b + H.QB Gf n c b) := by
          nlinarith [sq_nonneg (Gf a c * H.transN n c b + H.PhiB Gf n c b)]
        exact (mul_nonneg_iff_of_pos_left htp).mp this
    have hsum : ∑ c, (H.transN 1 a c : ℝ) * H.transN n c b = H.transN (n + 1) a b := by
      rw [show n + 1 = 1 + n by ring, H.transN_add_univ]
    refine ⟨?_, ?_⟩
    · have key := cs_aux Finset.univ
        (fun c => (H.transN 1 a c : ℝ) * (Gf a c * H.transN n c b + H.PhiB Gf n c b))
        (fun c => (H.transN 1 a c : ℝ) * H.transN n c b)
        (fun c => (H.transN 1 a c : ℝ) * (Gf a c ^ 2 * H.transN n c b +
          2 * Gf a c * H.PhiB Gf n c b + H.QB Gf n c b)) hw hβ (fun c => by
            obtain ⟨h1, _⟩ := ih c b
            have e : (H.transN 1 a c : ℝ) * H.transN n c b * ((H.transN 1 a c : ℝ) *
                (Gf a c ^ 2 * H.transN n c b + 2 * Gf a c * H.PhiB Gf n c b + H.QB Gf n c b)) -
                ((H.transN 1 a c : ℝ) * (Gf a c * H.transN n c b + H.PhiB Gf n c b)) ^ 2 =
                (H.transN 1 a c : ℝ) ^ 2 * ((H.transN n c b : ℝ) * H.QB Gf n c b -
                  H.PhiB Gf n c b ^ 2) := by ring
            have : 0 ≤ (H.transN 1 a c : ℝ) ^ 2 * ((H.transN n c b : ℝ) * H.QB Gf n c b -
                H.PhiB Gf n c b ^ 2) := mul_nonneg (sq_nonneg _) (by linarith)
            linarith)
      rw [hsum] at key
      simpa only [PhiB, QB] using key
    · simp only [QB]
      exact Finset.sum_nonneg fun c _ => hβ c

theorem Pf_sum_fun {ι : Type*} (j : ℕ) (s : Finset ι) (F : ι → W → ℝ) :
    H.Pf j (∑ k ∈ s, F k) = ∑ k ∈ s, H.Pf j (F k) := by
  funext x
  simp only [Pf, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

theorem ip_sum_left {ι : Type*} (s : Finset ι) (F : ι → W → ℝ) (v : W → ℝ) :
    H.ip (∑ k ∈ s, F k) v = ∑ k ∈ s, H.ip (F k) v := by
  simp only [ip, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

theorem sum_PhiB_succ (Gf : W → W → ℝ) (n : ℕ) :
    (fun a => ∑ b, H.PhiB Gf (n + 1) a b) =
      H.dB Gf + H.Pf 1 (fun c => ∑ b, H.PhiB Gf n c b) := by
  funext a
  simp only [PhiB, dB, Pf, Pi.add_apply]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, H.sum_transN_univ_real]
  ring

theorem sum_PhiB_fun (Gf : W → W → ℝ) (n : ℕ) :
    (fun a => ∑ b, H.PhiB Gf n a b) = ∑ k ∈ Finset.range n, H.Pf k (H.dB Gf) := by
  induction n with
  | zero =>
    funext a
    simp [PhiB]
  | succ n ih =>
    rw [H.sum_PhiB_succ, ih, Finset.sum_range_succ', H.Pf_zero, H.Pf_sum_fun]
    simp only [H.Pf_comp]
    rw [add_comm]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by rw [Nat.add_comm]

theorem sum_QB_succ (Gf : W → W → ℝ) (n : ℕ) (a : W) :
    ∑ b, H.QB Gf (n + 1) a b = ∑ c, (H.transN 1 a c : ℝ) *
      (Gf a c ^ 2 + 2 * (Gf a c * ∑ b, H.PhiB Gf n c b) + ∑ b, H.QB Gf n c b) := by
  simp only [QB]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, H.sum_transN_univ_real,
    ← Finset.mul_sum]
  ring

theorem EB_succ (Gf : W → W → ℝ) (hG : ∀ a b, Gf b a = -Gf a b) (n : ℕ) :
    H.EB Gf (n + 1) = H.nB1 Gf - 2 * H.ip (fun c => ∑ b, H.PhiB Gf n c b) (H.dB Gf) +
      H.EB Gf n := by
  have hrev : ∀ F : W → W → ℝ, ∑ a, ∑ c, (H.m a : ℝ) * H.transN 1 a c * F a c =
      ∑ c, (H.m c : ℝ) * ∑ a, (H.transN 1 c a : ℝ) * F a c := by
    intro F
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [H.m_mul_transN_real 1 a c]
    ring
  have hB : ∀ φ : W → ℝ, ∑ a, ∑ c, (H.m a : ℝ) * H.transN 1 a c * (2 * (Gf a c * φ c)) =
      -2 * H.ip φ (H.dB Gf) := by
    intro φ
    rw [hrev]
    simp only [ip, dB, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => ?_
    rw [hG c a]
    ring
  have hC : ∀ q : W → ℝ, ∑ a, ∑ c, (H.m a : ℝ) * H.transN 1 a c * q c =
      ∑ c, (H.m c : ℝ) * q c := by
    intro q
    rw [hrev]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.sum_mul, H.sum_transN_univ_real, one_mul]
  have hE : H.EB Gf n = ∑ c, (H.m c : ℝ) * ∑ b, H.QB Gf n c b := by
    simp only [EB, Finset.mul_sum]
  have hmain : H.EB Gf (n + 1) = ∑ a, ∑ c, (H.m a : ℝ) * H.transN 1 a c *
      (Gf a c ^ 2 + 2 * (Gf a c * ∑ b, H.PhiB Gf n c b) + ∑ b, H.QB Gf n c b) := by
    unfold EB
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.mul_sum, H.sum_QB_succ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    ring
  have hsplit : ∑ a, ∑ c, (H.m a : ℝ) * H.transN 1 a c *
      (Gf a c ^ 2 + 2 * (Gf a c * ∑ b, H.PhiB Gf n c b) + ∑ b, H.QB Gf n c b) =
      H.nB1 Gf + ∑ a, ∑ c, (H.m a : ℝ) * H.transN 1 a c *
        (2 * (Gf a c * ∑ b, H.PhiB Gf n c b)) +
      ∑ a, ∑ c, (H.m a : ℝ) * H.transN 1 a c * ∑ b, H.QB Gf n c b := by
    unfold nB1
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    ring
  rw [hmain, hsplit, hB (fun c => ∑ b, H.PhiB Gf n c b), hC (fun c => ∑ b, H.QB Gf n c b), hE]
  ring

theorem EB_le (Gf : W → W → ℝ) (hG : ∀ a b, Gf b a = -Gf a b) (n : ℕ) :
    H.EB Gf n ≤ n * H.nB1 Gf := by
  induction n with
  | zero => simp [EB, QB]
  | succ n ih =>
    rw [H.EB_succ Gf hG n]
    have h1 : H.ip (fun c => ∑ b, H.PhiB Gf n c b) (H.dB Gf) =
        ∑ k ∈ Finset.range n, H.ip (H.Pf k (H.dB Gf)) (H.dB Gf) := by
      rw [H.sum_PhiB_fun, H.ip_sum_left]
    have h2 := H.sum_ip_Pf_nonneg (H.dB Gf) n
    push_cast
    linarith

theorem pair_TB (n : ℕ) (J Gf : W → W → ℝ) :
    ∑ u, ∑ v, (H.m u : ℝ) * H.transN 1 u v * Gf u v * H.TB n J u v =
      ∑ a, ∑ b, (H.m a : ℝ) * J a b * H.PhiB Gf n a b := by
  calc ∑ u, ∑ v, (H.m u : ℝ) * H.transN 1 u v * Gf u v * H.TB n J u v
      = ∑ k ∈ Finset.range n, ∑ a, ∑ b, ∑ u, ∑ v,
          (H.m u : ℝ) * H.transN 1 u v * Gf u v *
            ((H.transN k u a : ℝ) * H.transN (n - 1 - k) v b * J a b) := by
        simp only [TB, Finset.mul_sum]
        exact sum5_comm _ _ _ _
    _ = ∑ k ∈ Finset.range n, ∑ a, ∑ b, ∑ u, ∑ v, (H.m a : ℝ) * J a b *
          ((H.transN k a u : ℝ) * H.transN 1 u v * H.transN (n - 1 - k) v b * Gf u v) := by
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ =>
          Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun u _ =>
            Finset.sum_congr rfl fun v _ => ?_
        have h := H.m_mul_transN_real k u a
        linear_combination ((H.transN 1 u v : ℝ) * Gf u v * H.transN (n - 1 - k) v b * J a b) * h
    _ = ∑ a, ∑ k ∈ Finset.range n, ∑ b, ∑ u, ∑ v, (H.m a : ℝ) * J a b *
          ((H.transN k a u : ℝ) * H.transN 1 u v * H.transN (n - 1 - k) v b * Gf u v) :=
        Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ k ∈ Finset.range n, ∑ u, ∑ v, (H.m a : ℝ) * J a b *
          ((H.transN k a u : ℝ) * H.transN 1 u v * H.transN (n - 1 - k) v b * Gf u v) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = _ := by simp only [PhiB_eq, Finset.mul_sum]

/-- [T2] `lem:L2-bridge` at `s = 1` on a finite graph:
`‖T_{n,1} J‖²_{L²(ν_1)} ≤ n ‖J‖²_{L²(ν_n)}` for antisymmetric `J`. -/
theorem bridge_L2_fin (n : ℕ) (J : W → W → ℝ) (hJ : ∀ a b, J b a = -J a b) :
    ∑ u, ∑ v, (H.m u : ℝ) * H.transN 1 u v * H.TB n J u v ^ 2 ≤
      n * ∑ a, ∑ b, (H.m a : ℝ) * H.transN n a b * J a b ^ 2 := by
  have hG : ∀ a b, H.TB n J b a = -H.TB n J a b := fun a b => H.TB_antisymm n J hJ a b
  have hS0 : 0 ≤ H.nB1 (H.TB n J) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  have hA0 : 0 ≤ ∑ a, ∑ b, (H.m a : ℝ) * H.transN n a b * J a b ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  have hpair : H.nB1 (H.TB n J) =
      ∑ a, ∑ b, (H.m a : ℝ) * J a b * H.PhiB (H.TB n J) n a b := by
    rw [← H.pair_TB n J (H.TB n J)]
    unfold nB1
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
  have hcs : H.nB1 (H.TB n J) ^ 2 ≤
      (∑ a, ∑ b, (H.m a : ℝ) * H.transN n a b * J a b ^ 2) * H.EB (H.TB n J) n := by
    rw [hpair]
    have key := cs_aux (Finset.univ : Finset (W × W))
      (fun p => (H.m p.1 : ℝ) * J p.1 p.2 * H.PhiB (H.TB n J) n p.1 p.2)
      (fun p => (H.m p.1 : ℝ) * H.transN n p.1 p.2 * J p.1 p.2 ^ 2)
      (fun p => (H.m p.1 : ℝ) * H.QB (H.TB n J) n p.1 p.2)
      (fun p => by positivity)
      (fun p => mul_nonneg (by positivity) (H.PhiB_sq_le (H.TB n J) n p.1 p.2).2)
      (fun p => by
        have h := (H.PhiB_sq_le (H.TB n J) n p.1 p.2).1
        have e : ((H.m p.1 : ℝ) * J p.1 p.2 * H.PhiB (H.TB n J) n p.1 p.2) ^ 2 =
            ((H.m p.1 : ℝ) ^ 2 * J p.1 p.2 ^ 2) * H.PhiB (H.TB n J) n p.1 p.2 ^ 2 := by ring
        rw [e]
        calc _ ≤ ((H.m p.1 : ℝ) ^ 2 * J p.1 p.2 ^ 2) *
              ((H.transN n p.1 p.2 : ℝ) * H.QB (H.TB n J) n p.1 p.2) :=
              mul_le_mul_of_nonneg_left h (by positivity)
          _ = _ := by ring)
    simp only [Fintype.sum_prod_type] at key
    exact key
  have hE := H.EB_le (H.TB n J) hG n
  have h3 : H.nB1 (H.TB n J) ^ 2 ≤
      (∑ a, ∑ b, (H.m a : ℝ) * H.transN n a b * J a b ^ 2) * (n * H.nB1 (H.TB n J)) :=
    hcs.trans (mul_le_mul_of_nonneg_left hE hA0)
  show H.nB1 (H.TB n J) ≤ _
  rcases hS0.eq_or_lt with h | h
  · rw [← h]
    exact mul_nonneg (Nat.cast_nonneg n) hA0
  · nlinarith

/-! ### Positive spectrum (lazy walks): `prop:positive-spectrum-monotonicity` -/

/-- `⟨P u, u⟩ ≥ 0` when `π(x,x) ≥ 1/2`. -/
theorem ip_Pf_one_nonneg (hlazy : ∀ x, (1 / 2 : ℝ≥0) ≤ H.trans x x) (u : W → ℝ) :
    0 ≤ H.ip (H.Pf 1 u) u := by
  have h := H.sum_t_m_add_sq 1 u
  have hdiag : ∑ x, (H.transN 1 x x : ℝ) * H.m x * (u x + u x) ^ 2 ≤
      ∑ x, ∑ y, (H.transN 1 x y : ℝ) * H.m x * (u x + u y) ^ 2 :=
    Finset.sum_le_sum fun x _ => Finset.single_le_sum
      (f := fun y => (H.transN 1 x y : ℝ) * H.m x * (u x + u y) ^ 2)
      (fun y _ => by positivity) (Finset.mem_univ x)
  have hlow : 2 * H.ip u u ≤ ∑ x, (H.transN 1 x x : ℝ) * H.m x * (u x + u x) ^ 2 := by
    simp only [ip, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have ht : (1 / 2 : ℝ) ≤ H.transN 1 x x := by
      rw [H.transN_one]
      exact_mod_cast hlazy x
    have hm : 0 ≤ (H.m x : ℝ) := (H.m x).2
    nlinarith [mul_nonneg (sub_nonneg.mpr ht) (mul_nonneg hm (sq_nonneg (u x)))]
  linarith

theorem ip_Pf_nonneg_lazy (hlazy : ∀ x, (1 / 2 : ℝ≥0) ≤ H.trans x x) (j : ℕ) (h : W → ℝ) :
    0 ≤ H.ip (H.Pf j h) h := by
  rcases Nat.even_or_odd' j with ⟨i, rfl | rfl⟩
  · rw [H.ip_Pf_two_mul]
    exact H.ip_self_nonneg _
  · have e : H.ip (H.Pf (2 * i + 1) h) h = H.ip (H.Pf 1 (H.Pf i h)) (H.Pf i h) := by
      rw [show 2 * i + 1 = i + (1 + i) by ring, ← H.Pf_comp, H.ip_Pf_left, H.Pf_comp]
    rw [e]
    exact H.ip_Pf_one_nonneg hlazy _

/-- The increments `⟨P^j g, g⟩ - ⟨P^{j+1} g, g⟩` are nonincreasing for a lazy walk. -/
theorem incr_antitone (hlazy : ∀ x, (1 / 2 : ℝ≥0) ≤ H.trans x x) (g : W → ℝ) (j : ℕ) :
    H.ip (H.Pf (j + 1) g) g - H.ip (H.Pf (j + 1 + 1) g) g ≤
      H.ip (H.Pf j g) g - H.ip (H.Pf (j + 1) g) g := by
  have hnn := H.ip_Pf_nonneg_lazy hlazy j (g - H.Pf 1 g)
  have e1 : H.ip (H.Pf j g) (H.Pf 1 g) = H.ip (H.Pf (j + 1) g) g := by
    rw [← H.ip_Pf_left, H.Pf_comp, add_comm 1 j]
  have e2 : H.ip (H.Pf (j + 1) g) (H.Pf 1 g) = H.ip (H.Pf (j + 1 + 1) g) g := by
    rw [← H.ip_Pf_left, H.Pf_comp, show 1 + (j + 1) = j + 1 + 1 by ring]
  rw [H.Pf_sub, H.Pf_comp j 1, H.ip_sub_left, H.ip_sub_right, H.ip_sub_right, e1, e2] at hnn
  linarith

theorem quad_lazy (hlazy : ∀ x, (1 / 2 : ℝ≥0) ≤ H.trans x x) (g : W → ℝ) {s r : ℕ}
    (hsr : s ≤ r) :
    (s : ℝ) * (H.ip g g - H.ip (H.Pf r g) g) ≤ r * (H.ip g g - H.ip (H.Pf s g) g) := by
  have htel : ∀ n, H.ip g g - H.ip (H.Pf n g) g =
      ∑ k ∈ Finset.range n, (H.ip (H.Pf k g) g - H.ip (H.Pf (k + 1) g) g) := by
    intro n
    rw [Finset.sum_range_sub', H.Pf_zero]
  rw [htel r, htel s]
  exact avg_antitone_aux (fun k => H.ip (H.Pf k g) g - H.ip (H.Pf (k + 1) g) g)
    (fun j => H.incr_antitone hlazy g j) hsr

/-- `s 𝒩_{2,r}² ≤ r 𝒩_{2,s}²` for `s ≤ r` on a finite lazy graph. -/
theorem NH_two_sq_lazy (hlazy : ∀ x, (1 / 2 : ℝ≥0) ≤ H.trans x x) (g : W → ℝ) {s r : ℕ}
    (hsr : s ≤ r) :
    (s : ℝ≥0∞) * H.NH 2 r g ^ (2 : ℝ) ≤ r * H.NH 2 s g ^ (2 : ℝ) := by
  rw [H.NH_two_sq, H.NH_two_sq, H.sum_t_m_sub_sq, H.sum_t_m_sub_sq, ← ENNReal.ofReal_natCast s,
    ← ENNReal.ofReal_natCast r, ← ENNReal.ofReal_mul (Nat.cast_nonneg s),
    ← ENNReal.ofReal_mul (Nat.cast_nonneg r)]
  apply ENNReal.ofReal_le_ofReal
  have := H.quad_lazy hlazy g hsr
  linarith

theorem ip_comm (u v : W → ℝ) : H.ip u v = H.ip v u := by
  simp only [ip]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- `‖P u - ε u‖² ≤ (1-ε)² ‖u‖²` under `π(x,x) ≥ ε`, written as
`⟨Pu, Pu⟩ ≤ 2ε ⟨Pu, u⟩ + (1 - 2ε) ⟨u, u⟩`. -/
theorem ip_P1_P1_le {ε : ℝ≥0} (hLB : ∀ x, ε ≤ H.trans x x) (u : W → ℝ) :
    H.ip (H.Pf 1 u) (H.Pf 1 u) ≤
      2 * ε * H.ip (H.Pf 1 u) u + (1 - 2 * ε) * H.ip u u := by
  rcases isEmpty_or_nonempty W with hW | ⟨⟨x₀⟩⟩
  · simp [ip, Finset.univ_eq_empty]
  set r : W → W → ℝ := fun x y => (H.transN 1 x y : ℝ) - if x = y then (ε : ℝ) else 0 with hr
  have hr0 : ∀ x y, 0 ≤ r x y := by
    intro x y
    simp only [hr]
    split_ifs with h
    · subst h
      rw [H.transN_one]
      have := hLB x
      rw [sub_nonneg]
      exact_mod_cast this
    · simp
  have hrsum : ∀ x, ∑ y, r x y = 1 - ε := by
    intro x
    simp only [hr, Finset.sum_sub_distrib, H.sum_transN_univ_real 1 x, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  have hrsym : ∀ x y, (H.m x : ℝ) * r x y = H.m y * r y x := by
    intro x y
    simp only [hr, mul_sub]
    rw [H.m_mul_transN_real 1 x y]
    by_cases h : x = y
    · subst h; rfl
    · rw [if_neg h, if_neg (Ne.symm h)]
      simp
  have hPr : ∀ x, H.Pf 1 u x - ε * u x = ∑ y, r x y * u y := by
    intro x
    simp only [Pf, hr, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  have hcs : ∀ x, (∑ y, r x y * u y) ^ 2 ≤ (1 - ε) * ∑ y, r x y * u y ^ 2 := by
    intro x
    rw [← hrsum x]
    exact cs_aux Finset.univ (fun y => r x y * u y) (r x) (fun y => r x y * u y ^ 2)
      (hr0 x) (fun y => mul_nonneg (hr0 x y) (sq_nonneg _)) (fun y => by
        rw [mul_pow, sq (r x y)]
        exact le_of_eq (by ring))
  have hε1 : (0 : ℝ) ≤ 1 - ε := by
    rw [← hrsum x₀]
    exact Finset.sum_nonneg fun y _ => hr0 x₀ y
  have hmain : ∑ x, (H.Pf 1 u x - ε * u x) ^ 2 * (H.m x : ℝ) ≤ (1 - ε) ^ 2 * H.ip u u := by
    calc ∑ x, (H.Pf 1 u x - ε * u x) ^ 2 * (H.m x : ℝ)
        ≤ ∑ x, (1 - ε) * (∑ y, r x y * u y ^ 2) * (H.m x : ℝ) :=
          Finset.sum_le_sum fun x _ => by
            rw [hPr x]
            exact mul_le_mul_of_nonneg_right (hcs x) (by positivity)
      _ = (1 - ε) * ∑ y, u y ^ 2 * ∑ x, (H.m x : ℝ) * r x y := by
          rw [Finset.mul_sum]
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring
      _ = (1 - ε) * ∑ y, u y ^ 2 * ((H.m y : ℝ) * (1 - ε)) := by
          congr 1
          refine Finset.sum_congr rfl fun y _ => ?_
          congr 1
          simp_rw [hrsym _ y]
          rw [← Finset.mul_sum, hrsum y]
      _ = (1 - ε) ^ 2 * H.ip u u := by
          simp only [ip, Finset.mul_sum]
          exact Finset.sum_congr rfl fun y _ => by ring
  have hexp : ∑ x, (H.Pf 1 u x - ε * u x) ^ 2 * (H.m x : ℝ) =
      H.ip (H.Pf 1 u) (H.Pf 1 u) - 2 * ε * H.ip (H.Pf 1 u) u + ε ^ 2 * H.ip u u := by
    simp only [ip, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [hexp] at hmain
  nlinarith

/-- Energy decay under `(LB)` on a finite graph: `N ‖∇₂ P^N g‖₂² ≤ ε⁻¹ ‖g‖₂²`
(the spectral bound `sup (1-λ)λ^{2N} ≤ C/N` of the proof of `thm:critical-bounds`, done
with quadratic forms). -/
theorem energy_decay_fin {ε : ℝ≥0} (hε : 0 < ε) (hLB : ∀ x, ε ≤ H.trans x x) (g : W → ℝ)
    (N : ℕ) :
    (N : ℝ) * (H.ip (H.Pf N g) (H.Pf N g) - H.ip (H.Pf 1 (H.Pf N g)) (H.Pf N g)) ≤
      H.ip g g / (2 * ε) := by
  have hε0 : (0 : ℝ) < ε := by exact_mod_cast hε
  set b : ℕ → ℝ := fun j => H.ip (H.Pf j g) (H.Pf j g) - H.ip (H.Pf 1 (H.Pf j g)) (H.Pf j g)
    with hb
  set c : ℕ → ℝ := fun j => H.ip (H.Pf 1 (H.Pf j g)) (H.Pf j g) -
    H.ip (H.Pf 1 (H.Pf j g)) (H.Pf 1 (H.Pf j g)) with hc
  have hsucc : ∀ j, H.Pf 1 (H.Pf j g) = H.Pf (j + 1) g := fun j => by
    rw [H.Pf_comp, add_comm]
  -- `c_j ≥ -(1-2ε) b_j`
  have hcb : ∀ j, 2 * ε * b j ≤ b j + c j := by
    intro j
    have := H.ip_P1_P1_le hLB (H.Pf j g)
    simp only [hb, hc]
    linarith
  -- `b` is nonincreasing
  have hanti : ∀ j, b (j + 1) ≤ b j := by
    intro j
    set u := H.Pf j g with hu
    have hnn := H.ip_add_Pf_nonneg 1 (u - H.Pf 1 u)
    have e1 : H.ip (H.Pf 1 (H.Pf 1 u)) u = H.ip (H.Pf 1 u) (H.Pf 1 u) := H.ip_Pf_left 1 _ _
    have e2 : H.ip u (H.Pf 1 u) = H.ip (H.Pf 1 u) u := H.ip_comm _ _
    have e3 : H.ip (H.Pf 1 u) (H.Pf 1 (H.Pf 1 u)) = H.ip (H.Pf 1 (H.Pf 1 u)) (H.Pf 1 u) :=
      H.ip_comm _ _
    simp only [H.Pf_sub, H.ip_sub_left, H.ip_sub_right] at hnn
    rw [e1, e2] at hnn
    simp only [hb]
    rw [← hsucc j]
    linarith
  have hb0 : ∀ j, 0 ≤ b j := by
    intro j
    have h := H.sum_t_m_sub_sq 1 (H.Pf j g)
    have hnn : 0 ≤ ∑ x, ∑ y, (H.transN 1 x y : ℝ) * H.m x * (H.Pf j g x - H.Pf j g y) ^ 2 :=
      Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => by positivity
    simp only [hb]
    linarith
  have htel : ∀ M, ∑ j ∈ Finset.range M, (b j + c j) =
      H.ip g g - H.ip (H.Pf M g) (H.Pf M g) := by
    intro M
    have e : ∀ j, b j + c j = H.ip (H.Pf j g) (H.Pf j g) - H.ip (H.Pf (j + 1) g) (H.Pf (j + 1) g) :=
      fun j => by simp only [hb, hc]; rw [hsucc j]; ring
    simp_rw [e]
    rw [Finset.sum_range_sub', H.Pf_zero]
  have hsum : 2 * ε * ∑ j ∈ Finset.range N, b j ≤ H.ip g g := by
    rw [Finset.mul_sum]
    calc ∑ j ∈ Finset.range N, 2 * ε * b j ≤ ∑ j ∈ Finset.range N, (b j + c j) :=
          Finset.sum_le_sum fun j _ => hcb j
      _ = H.ip g g - H.ip (H.Pf N g) (H.Pf N g) := htel N
      _ ≤ H.ip g g := by linarith [H.ip_self_nonneg (H.Pf N g)]
  have hanti2 : ∀ j k, b (j + k) ≤ b j := by
    intro j k
    induction k with
    | zero => simp
    | succ k ih => rw [← add_assoc]; exact (hanti (j + k)).trans ih
  have hanti' : ∀ j ≤ N, b N ≤ b j := by
    intro j hj
    have := hanti2 j (N - j)
    rwa [Nat.add_sub_cancel' hj] at this
  have hNb : (N : ℝ) * b N ≤ ∑ j ∈ Finset.range N, b j := by
    calc (N : ℝ) * b N = ∑ j ∈ Finset.range N, b N := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun j hj => hanti' j (Finset.mem_range.mp hj).le
  show (N : ℝ) * b N ≤ _
  rw [le_div_iff₀ (by positivity)]
  nlinarith

theorem energy_decay_fin_NH {ε : ℝ≥0} (hε : 0 < ε) (hLB : ∀ x, ε ≤ H.trans x x) (g : W → ℝ)
    (N : ℕ) :
    (N : ℝ≥0∞) * H.NH 2 1 (H.Pf N g) ^ (2 : ℝ) ≤ ENNReal.ofReal (H.ip g g / ε) := by
  have hε0 : (0 : ℝ) < ε := by exact_mod_cast hε
  rw [H.NH_two_sq, H.sum_t_m_sub_sq, ← ENNReal.ofReal_natCast N,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
  apply ENNReal.ofReal_le_ofReal
  have h := H.energy_decay_fin hε hLB g N
  have e : H.ip g g / ε = 2 * (H.ip g g / (2 * ε)) := by field_simp
  rw [e]
  nlinarith

end QuadForm

theorem restrict_transN_eq_of_mem (D F : Finset V) (N : ℕ)
    (hD : ∀ x ∈ F, ∀ y ∈ G.reachUpTo (N + 1) x, y ∈ D) {j : ℕ} (hj : j ≤ N)
    (a b : {x // x ∈ D}) (hb : (b : V) ∈ F) :
    (G.restrict D).transN j a b = G.transN j a b := by
  have hgood : ∀ i < j, ∀ z ∈ G.reach i b, G.Good D z := by
    intro i hi z hz y hy
    have h1 := G.mem_reach_add i 1 b z y hz (G.mem_reach_one_of_c_ne_zero hy)
    exact hD b hb _ (G.mem_reachUpTo (by omega) h1)
  have hba := G.restrict_transN_of_good D j b hgood a
  have e1 := (G.restrict D).m_mul_transN_real j a b
  have e2 := G.m_mul_transN_real j a b
  rw [restrict_m, restrict_m, hba] at e1
  have hma : (0 : ℝ) < G.m a := by exact_mod_cast G.m_pos a
  have h3 : (G.m a : ℝ) * (G.restrict D).transN j a b = G.m a * G.transN j a b := by
    rw [e1, e2]
  exact_mod_cast mul_left_cancel₀ hma.ne' h3

theorem restrict_Pf_eq (D F : Finset V) (N : ℕ)
    (hD : ∀ x ∈ F, ∀ y ∈ G.reachUpTo (N + 1) x, y ∈ D) (f : V → ℝ)
    (hFmem : ∀ x, f x ≠ 0 → x ∈ F) {j : ℕ} (hj : j ≤ N) (a : {x // x ∈ D}) :
    (G.restrict D).Pf j (f ∘ Subtype.val) a = G.Pn j f a := by
  have hFD : ∀ x ∈ F, x ∈ D := fun x hx => hD x hx _ (G.self_mem_reachUpTo _ x)
  have h1 : (G.restrict D).Pf j (f ∘ Subtype.val) a = ∑ y ∈ D, (G.transN j a y : ℝ) * f y := by
    unfold Pf
    rw [← Finset.sum_coe_sort D (fun y => (G.transN j a y : ℝ) * f y)]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : f b = 0
    · simp [hb]
    · rw [G.restrict_transN_eq_of_mem D F N hD hj a b (hFmem b hb)]
      rfl
  rw [h1, G.Pn_eq_sum]
  have hA := Finset.sum_subset (Finset.subset_union_left : D ⊆ D ∪ G.reach j a)
    (f := fun y => (G.transN j a y : ℝ) * f y) (fun y _ hy => by
      have : f y = 0 := by
        by_contra h
        exact hy (hFD y (hFmem y h))
      simp [this])
  have hB := Finset.sum_subset (Finset.subset_union_right : G.reach j a ⊆ D ∪ G.reach j a)
    (f := fun y => (G.transN j a y : ℝ) * f y) (fun y _ hy => by
      rw [G.transN_eq_zero_of_not_mem_reach j a y hy]
      simp)
  exact hA.trans hB.symm

theorem Pn_ne_zero_mem (f : V → ℝ) (F : Finset V) (hFmem : ∀ x, f x ≠ 0 → x ∈ F) (j : ℕ)
    (x : V) (h : G.Pn j f x ≠ 0) : ∃ y ∈ F, x ∈ G.reachUpTo j y := by
  rw [G.Pn_eq_sum] at h
  obtain ⟨y, _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have ht : G.transN j x y ≠ 0 := fun h0 => hne (by simp [h0])
  have hf : f y ≠ 0 := fun h0 => hne (by simp [h0])
  exact ⟨y, hFmem y hf, G.mem_reachUpTo le_rfl (G.mem_reach_symm ht)⟩

/-- [T1] Energy decay under (LB): `n ‖∇₂ P^n f‖₂² ≤ ε⁻¹ ‖f‖₂²` for finitely supported `f`
(proof of `thm:critical-heat-bounds`, lower bounds). -/
theorem energy_decay {ε : ℝ≥0} (hLB : G.DiagLB ε) (f : V → ℝ) (F : Finset V)
    (hFmem : ∀ x, f x ≠ 0 → x ∈ F) (n : ℕ) :
    (n : ℝ≥0∞) * G.gradNorm 2 (G.Pn n f) ^ (2 : ℝ) ≤
      ENNReal.ofReal ((∑ x ∈ F, f x ^ 2 * (G.m x : ℝ)) / ε) := by
  obtain ⟨hε, hεx⟩ := hLB
  set D : Finset V := F.biUnion (G.reachUpTo (n + 2)) with hDdef
  have hD1 : ∀ x ∈ F, ∀ y ∈ G.reachUpTo (n + 1) x, y ∈ D := fun x hx y hy =>
    Finset.mem_biUnion.mpr ⟨x, hx, G.mem_reachUpTo_mono (by omega) hy⟩
  have hFD : F ⊆ D := fun x hx => hD1 x hx _ (G.self_mem_reachUpTo _ x)
  set U : Finset V := F.biUnion (G.reachUpTo n) with hU
  have hUmem : ∀ x, G.Pn n f x ≠ 0 → x ∈ U := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := G.Pn_ne_zero_mem f F hFmem n x hx
    exact Finset.mem_biUnion.mpr ⟨y, hy, hxy⟩
  have hD2 : ∀ z ∈ U, ∀ w ∈ G.reachUpTo (1 + 1) z, w ∈ D := by
    intro z hz w hw
    obtain ⟨x, hx, hzx⟩ := Finset.mem_biUnion.mp hz
    exact Finset.mem_biUnion.mpr ⟨x, hx, G.mem_reachUpTo_mono (by omega)
      (G.mem_reachUpTo_trans hzx hw)⟩
  have hgrad : G.gradNorm 2 (G.Pn n f) = (G.restrict D).NH 2 1 (G.Pn n f ∘ Subtype.val) := by
    rw [← G.NH_one (by norm_num : (0 : ℝ) < 2)]
    exact (G.restrict_NH_eq D (G.Pn n f) U hUmem 1 hD2 2 (by norm_num) 1 le_rfl).symm
  have hPf : G.Pn n f ∘ Subtype.val = (G.restrict D).Pf n (f ∘ Subtype.val) := by
    funext a
    exact (G.restrict_Pf_eq D F n hD1 f hFmem le_rfl a).symm
  have hLB' : ∀ w, ε ≤ (G.restrict D).trans w w := fun w =>
    (hεx w).trans (G.restrict_trans_self_ge D w)
  have hip : (G.restrict D).ip (f ∘ Subtype.val) (f ∘ Subtype.val) =
      ∑ x ∈ F, f x ^ 2 * (G.m x : ℝ) := by
    unfold ip
    simp only [Function.comp_apply, restrict_m]
    calc ∑ a : {x // x ∈ D}, f a * f a * (G.m a : ℝ) = ∑ x ∈ D, f x * f x * (G.m x : ℝ) :=
          Finset.sum_coe_sort D (fun x => f x * f x * (G.m x : ℝ))
      _ = ∑ x ∈ F, f x * f x * (G.m x : ℝ) :=
          (Finset.sum_subset hFD (fun x _ hx => by
            have : f x = 0 := by
              by_contra h
              exact hx (hFmem x h)
            simp [this])).symm
      _ = _ := Finset.sum_congr rfl fun x _ => by ring
  have h := (G.restrict D).energy_decay_fin_NH hε hLB' (f ∘ Subtype.val) n
  rw [← hPf, ← hgrad, hip] at h
  exact h

/-- `𝒩_{2,ns}² ≤ n 𝒩_{2,s}²` for finitely supported `f`. -/
theorem NH_two_mul_fin (f : V → ℝ) (hf : (Function.support f).Finite) (n s : ℕ) :
    G.NH 2 (n * s) f ^ (2 : ℝ) ≤ n * G.NH 2 s f ^ (2 : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [zero_mul, G.NH_zero (by norm_num)]
    simp
  obtain ⟨W, hW, hWd, G', ι, _, _, _, _, _, hNH⟩ := G.exists_finite_restriction f hf (n * s)
  have h1 := hNH 2 (by norm_num) (n * s) le_rfl
  have h2 := hNH 2 (by norm_num) s (Nat.le_mul_of_pos_left s hn)
  have h3 := (G'.powGraph s).NH_two_sq_le n (f ∘ ι)
  rw [G'.powGraph_NH, G'.powGraph_NH, one_mul, h1, h2] at h3
  exact h3

/-- Density: an inequality `𝒩_{p,j} ≤ K 𝒩_{p,k}` for finitely supported functions extends to
`ℓ^p`. -/
theorem NH_le_of_fin {p : ℝ} (hp : 1 ≤ p) {K : ℝ≥0∞} (hK : K ≠ ⊤) (j k : ℕ)
    (h : ∀ g : V → ℝ, (Function.support g).Finite → G.NH p j g ≤ K * G.NH p k g)
    (f : V → ℝ) (hf : MemEllp G.m p f) : G.NH p j f ≤ K * G.NH p k f := by
  have hp0 : 0 < p := by linarith
  have hsplit : ∀ (i : ℕ) (u v : V → ℝ),
      G.NH p i u ≤ G.NH p i v + 2 * ellpNorm G.m p (u - v) := by
    intro i u v
    calc G.NH p i u = G.NH p i (v + (u - v)) := by
          congr 1
          ext x
          simp
      _ ≤ G.NH p i v + G.NH p i (u - v) := G.NH_add_fun_le hp i v (u - v)
      _ ≤ _ := add_le_add le_rfl (G.NH_le_two_ellpNorm hp i (u - v))
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  have hctop : 2 * K + 2 ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by norm_num) hK, by norm_num⟩
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ≥0∞, δ = (ε : ℝ≥0∞) / (2 * K + 2) := ⟨_, rfl⟩
  have hδ : 0 < δ := by
    rw [hδdef]
    exact ENNReal.div_pos (by exact_mod_cast hε.ne') hctop
  obtain ⟨g, hg, hfg, hgf⟩ := exists_fin_approx hp0 hf hδ
  have h1 := hsplit j f g
  have h2 := h g hg
  have h3 := hsplit k g f
  have h2δ : ∀ u v : V → ℝ, ellpNorm G.m p (u - v) ≤ δ → 2 * ellpNorm G.m p (u - v) ≤ 2 * δ :=
    fun u v hh => mul_le_mul_of_nonneg_left hh zero_le
  calc G.NH p j f ≤ G.NH p j g + 2 * δ := h1.trans (add_le_add le_rfl (h2δ f g hfg))
    _ ≤ K * G.NH p k g + 2 * δ := add_le_add h2 le_rfl
    _ ≤ K * (G.NH p k f + 2 * δ) + 2 * δ :=
        add_le_add (mul_le_mul_of_nonneg_left (h3.trans (add_le_add le_rfl (h2δ g f hgf)))
          zero_le) le_rfl
    _ = K * G.NH p k f + (2 * K + 2) * δ := by ring
    _ ≤ K * G.NH p k f + ε := by
        rw [hδdef]
        exact add_le_add le_rfl ENNReal.mul_div_le

/-- `prop:l2-identity` at `p = 2`: `𝒩_{2,ns}² ≤ n 𝒩_{2,s}²` on `ℓ²`. -/
theorem NH_two_mul (n s : ℕ) (f : V → ℝ) (hf : MemEllp G.m 2 f) :
    G.NH 2 (n * s) f ^ (2 : ℝ) ≤ n * G.NH 2 s f ^ (2 : ℝ) := by
  have hroot : ∀ x : ℝ≥0∞, (x ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = x := fun x => by
    rw [← ENNReal.rpow_mul]
    norm_num
  have hsq : ((n : ℝ≥0∞) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = n := by
    rw [← ENNReal.rpow_mul]
    norm_num
  have hKtop : (n : ℝ≥0∞) ^ (1 / 2 : ℝ) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.natCast_ne_top n)
  have key := G.NH_le_of_fin (by norm_num : (1 : ℝ) ≤ 2) hKtop (n * s) s (fun g hg => by
    have h := G.NH_two_mul_fin g hg n s
    calc G.NH 2 (n * s) g = (G.NH 2 (n * s) g ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := (hroot _).symm
      _ ≤ ((n : ℝ≥0∞) * G.NH 2 s g ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
          ENNReal.rpow_le_rpow h (by norm_num)
      _ = (n : ℝ≥0∞) ^ (1 / 2 : ℝ) * G.NH 2 s g := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), hroot]) f hf
  calc G.NH 2 (n * s) f ^ (2 : ℝ) ≤ ((n : ℝ≥0∞) ^ (1 / 2 : ℝ) * G.NH 2 s f) ^ (2 : ℝ) :=
        ENNReal.rpow_le_rpow key (by norm_num)
    _ = n * G.NH 2 s f ^ (2 : ℝ) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), hsq]

/-- `G_p(u) = 2(1 - cos u)/u^{1+p}`, the profile in the phase identity. -/
def phaseG (p u : ℝ) : ℝ := 2 * (1 - Real.cos u) / u ^ (1 + p)

theorem phaseG_nonneg {p u : ℝ} (hu : 0 ≤ u) : 0 ≤ phaseG p u := by
  unfold phaseG
  apply div_nonneg
  · linarith [Real.cos_le_one u]
  · exact Real.rpow_nonneg hu _

theorem phaseG_integrableOn {p : ℝ} (hp0 : 0 < p) (hp : p < 2) :
    IntegrableOn (phaseG p) (Set.Ioi 0) := by
  have hcont : ContinuousOn (phaseG p) (Set.Ioi 0) := by
    unfold phaseG
    exact ContinuousOn.div
      (continuous_const.mul (continuous_const.sub Real.continuous_cos)).continuousOn
      (ContinuousOn.rpow_const continuousOn_id fun x _ => Or.inr (by linarith))
      (fun x hx => (Real.rpow_pos_of_pos hx _).ne')
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · have hI : IntegrableOn (fun u : ℝ => u ^ (1 - p)) (Set.Ioc 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))
    refine hI.mono' ((hcont.mono Set.Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc)
      ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun u hu => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (phaseG_nonneg hu.1.le)]
    unfold phaseG
    rw [div_le_iff₀ (Real.rpow_pos_of_pos hu.1 _)]
    calc 2 * (1 - Real.cos u) ≤ u ^ 2 := by linarith [Real.one_sub_sq_div_two_le_cos (x := u)]
      _ = u ^ (1 - p) * u ^ (1 + p) := by
          rw [← Real.rpow_add hu.1, show 1 - p + (1 + p) = (2 : ℝ) by ring, Real.rpow_two]
  · have hI : IntegrableOn (fun u : ℝ => 4 * u ^ (-1 - p)) (Set.Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul 4
    refine hI.mono' ((hcont.mono (Set.Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable
      measurableSet_Ioi) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun u hu => ?_)
    have hu0 : (0 : ℝ) < u := lt_trans zero_lt_one hu
    rw [Real.norm_eq_abs, abs_of_nonneg (phaseG_nonneg hu0.le)]
    unfold phaseG
    rw [div_le_iff₀ (Real.rpow_pos_of_pos hu0 _)]
    calc 2 * (1 - Real.cos u) ≤ 4 := by linarith [Real.neg_one_le_cos u]
      _ = 4 * u ^ (-1 - p) * u ^ (1 + p) := by
          rw [mul_assoc, ← Real.rpow_add hu0, show -1 - p + (1 + p) = (0 : ℝ) by ring,
            Real.rpow_zero, mul_one]

theorem phaseG_integral_pos {p : ℝ} (hp0 : 0 < p) (hp : p < 2) :
    0 < ∫ u in Set.Ioi 0, phaseG p u := by
  have hI := phaseG_integrableOn hp0 hp
  have hpi2 : (0 : ℝ) < Real.pi / 2 := by positivity
  have hsub : Set.Ioc (Real.pi / 2) Real.pi ⊆ Set.Ioi 0 := fun u hu => lt_trans hpi2 hu.1
  have hlow : ∀ u ∈ Set.Ioc (Real.pi / 2) Real.pi, 2 / Real.pi ^ (1 + p) ≤ phaseG p u := by
    intro u hu
    have hu0 : 0 < u := lt_trans hpi2 hu.1
    have hcos : Real.cos u ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le hu.1.le (by linarith [hu.2, Real.pi_pos])
    unfold phaseG
    calc 2 / Real.pi ^ (1 + p) ≤ 2 / u ^ (1 + p) :=
          div_le_div_of_nonneg_left (by norm_num) (Real.rpow_pos_of_pos hu0 _)
            (Real.rpow_le_rpow hu0.le hu.2 (by linarith))
      _ ≤ 2 * (1 - Real.cos u) / u ^ (1 + p) :=
          div_le_div_of_nonneg_right (by linarith) (Real.rpow_nonneg hu0.le _)
  have hlen : 0 < Real.pi - Real.pi / 2 := by linarith [Real.pi_pos]
  calc 0 < (Real.pi - Real.pi / 2) * (2 / Real.pi ^ (1 + p)) :=
        mul_pos hlen (div_pos two_pos (Real.rpow_pos_of_pos Real.pi_pos _))
    _ = ∫ u in Set.Ioc (Real.pi / 2) Real.pi, 2 / Real.pi ^ (1 + p) := by
        rw [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith [Real.pi_pos]),
          smul_eq_mul]
    _ ≤ ∫ u in Set.Ioc (Real.pi / 2) Real.pi, phaseG p u :=
        setIntegral_mono_on continuous_const.integrableOn_Ioc (hI.mono_set hsub)
          measurableSet_Ioc hlow
    _ ≤ ∫ u in Set.Ioi 0, phaseG p u :=
        setIntegral_mono_set hI
          ((ae_restrict_iff' measurableSet_Ioi).mpr
            (Filter.Eventually.of_forall fun u hu => phaseG_nonneg (le_of_lt hu)))
          hsub.eventuallyLE

/-- [T2] Real form of the phase identity `eq:phase-quadratic-identity`: for `0 < p < 2`,
`∫_0^∞ [(cos ta - cos tb)² + (sin ta - sin tb)²] t^{-1-p} dt = c_p |a-b|^p`.
Using `cos(tf)`, `sin(tf)` avoids complex-valued functionals. -/
theorem phase_identity {p : ℝ} (hp0 : 0 < p) (hp : p < 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ a b : ℝ,
      ∫ t in Set.Ioi (0 : ℝ),
        ((Real.cos (t * a) - Real.cos (t * b)) ^ 2 +
          (Real.sin (t * a) - Real.sin (t * b)) ^ 2) / t ^ (1 + p)
        = c * |a - b| ^ p := by
  refine ⟨∫ u in Set.Ioi 0, phaseG p u, phaseG_integral_pos hp0 hp, fun a b => ?_⟩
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
    simp [Real.zero_rpow hp0.ne']
  have hd0 : 0 < |a - b| := abs_pos.mpr (sub_ne_zero.mpr hab)
  have hdp : |a - b| ^ (1 + p) ≠ 0 := (Real.rpow_pos_of_pos hd0 _).ne'
  calc ∫ t in Set.Ioi (0 : ℝ), ((Real.cos (t * a) - Real.cos (t * b)) ^ 2 +
        (Real.sin (t * a) - Real.sin (t * b)) ^ 2) / t ^ (1 + p)
      = ∫ t in Set.Ioi (0 : ℝ), |a - b| ^ (1 + p) * phaseG p (|a - b| * t) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
        have ht0 : (0 : ℝ) < t := ht
        rw [htrig]
        unfold phaseG
        rw [Real.mul_rpow hd0.le ht0.le, ← mul_div_assoc, mul_div_mul_left _ _ hdp]
    _ = |a - b| ^ (1 + p) * ∫ t in Set.Ioi (0 : ℝ), phaseG p (|a - b| * t) :=
        integral_const_mul _ _
    _ = |a - b| ^ (1 + p) * (|a - b|⁻¹ * ∫ u in Set.Ioi 0, phaseG p u) := by
        rw [integral_comp_mul_left_Ioi (phaseG p) 0 hd0, mul_zero, smul_eq_mul]
    _ = (∫ u in Set.Ioi 0, phaseG p u) * |a - b| ^ p := by
        rw [Real.rpow_add hd0, Real.rpow_one]
        field_simp

/-- The phase identity in `[0, ∞]`-valued form. -/
theorem phase_lintegral {p : ℝ} (hp0 : 0 < p) (hp : p < 2) : ∃ c : ℝ, 0 < c ∧ ∀ a b : ℝ,
    ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (((Real.cos (t * a) - Real.cos (t * b)) ^ 2 +
      (Real.sin (t * a) - Real.sin (t * b)) ^ 2) / t ^ (1 + p)) =
        ENNReal.ofReal c * ENNReal.ofReal |a - b| ^ p := by
  obtain ⟨c, hc, hphase⟩ := phase_identity hp0 hp
  refine ⟨c, hc, fun a b => ?_⟩
  by_cases hab : a = b
  · subst hab
    simp [ENNReal.zero_rpow_of_pos hp0]
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] fun t : ℝ =>
      ((Real.cos (t * a) - Real.cos (t * b)) ^ 2 + (Real.sin (t * a) - Real.sin (t * b)) ^ 2) /
        t ^ (1 + p) :=
    (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun t ht =>
      div_nonneg (by positivity) (Real.rpow_nonneg (le_of_lt ht) _))
  have hint : IntegrableOn (fun t : ℝ =>
      ((Real.cos (t * a) - Real.cos (t * b)) ^ 2 + (Real.sin (t * a) - Real.sin (t * b)) ^ 2) /
        t ^ (1 + p)) (Set.Ioi 0) := by
    by_contra hni
    have h0 := integral_undef hni
    rw [hphase a b] at h0
    have : 0 < c * |a - b| ^ p :=
      mul_pos hc (Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hab)) _)
    linarith
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, hphase a b, ENNReal.ofReal_mul hc.le,
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]

/-- `𝒩_{p,n}^p ≤ n 𝒩_{p,1}^p` on a finite graph, `0 < p < 2`. -/
theorem NH_rpow_lt_two_finite {W : Type} [Fintype W] [DecidableEq W] (H : WeightedGraph W)
    {p : ℝ} (hp0 : 0 < p) (hp : p < 2) (n : ℕ) (g : W → ℝ) :
    H.NH p n g ^ p ≤ n * H.NH p 1 g ^ p := by
  obtain ⟨c, hc, hphase⟩ := phase_lintegral hp0 hp
  have hmeas : ∀ x y, Measurable fun t : ℝ => ENNReal.ofReal
      (((Real.cos (t * g x) - Real.cos (t * g y)) ^ 2 +
        (Real.sin (t * g x) - Real.sin (t * g y)) ^ 2) / t ^ (1 + p)) :=
    fun x y => Measurable.ennreal_ofReal (by fun_prop)
  have hrep : ∀ j : ℕ, ENNReal.ofReal c * H.NH p j g ^ p =
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal ((t ^ (1 + p))⁻¹) *
        (H.NH 2 j (fun x => Real.cos (t * g x)) ^ (2 : ℝ) +
          H.NH 2 j (fun x => Real.sin (t * g x)) ^ (2 : ℝ)) := by
    intro j
    rw [H.NH_rpow_eq hp0]
    simp_rw [H.NH_rpow_eq (by norm_num : (0 : ℝ) < 2), tsum_fintype]
    have hinner : ∀ t : ℝ, ENNReal.ofReal ((t ^ (1 + p))⁻¹) *
        (∑ x, ∑ y, ENNReal.ofReal |Real.cos (t * g x) - Real.cos (t * g y)| ^ (2 : ℝ) *
            (H.heatK j x y * (H.m x : ℝ≥0∞) * (H.m y : ℝ≥0∞)) +
          ∑ x, ∑ y, ENNReal.ofReal |Real.sin (t * g x) - Real.sin (t * g y)| ^ (2 : ℝ) *
            (H.heatK j x y * (H.m x : ℝ≥0∞) * (H.m y : ℝ≥0∞))) =
        ∑ x, ∑ y, ENNReal.ofReal (((Real.cos (t * g x) - Real.cos (t * g y)) ^ 2 +
          (Real.sin (t * g x) - Real.sin (t * g y)) ^ 2) / t ^ (1 + p)) *
            (H.heatK j x y * (H.m x : ℝ≥0∞) * (H.m y : ℝ≥0∞)) := by
      intro t
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num), Real.rpow_two, Real.rpow_two,
        sq_abs, sq_abs, div_eq_mul_inv, ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_add (by positivity) (by positivity)]
      ring
    calc ENNReal.ofReal c * ∑ x, ∑ y, ENNReal.ofReal |g x - g y| ^ p *
          (H.heatK j x y * (H.m x : ℝ≥0∞) * (H.m y : ℝ≥0∞))
        = ∑ x, ∑ y, (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal
            (((Real.cos (t * g x) - Real.cos (t * g y)) ^ 2 +
              (Real.sin (t * g x) - Real.sin (t * g y)) ^ 2) / t ^ (1 + p))) *
            (H.heatK j x y * (H.m x : ℝ≥0∞) * (H.m y : ℝ≥0∞)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [hphase (g x) (g y)]
          ring
      _ = ∫⁻ t in Set.Ioi (0 : ℝ), ∑ x, ∑ y, ENNReal.ofReal
            (((Real.cos (t * g x) - Real.cos (t * g y)) ^ 2 +
              (Real.sin (t * g x) - Real.sin (t * g y)) ^ 2) / t ^ (1 + p)) *
            (H.heatK j x y * (H.m x : ℝ≥0∞) * (H.m y : ℝ≥0∞)) := by
          rw [lintegral_finsetSum' _ (fun x _ =>
            (Finset.measurable_sum _ fun y _ => (hmeas x y).mul_const _).aemeasurable)]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [lintegral_finsetSum' _ (fun y _ => ((hmeas x y).mul_const _).aemeasurable)]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [lintegral_mul_const _ (hmeas x y)]
      _ = _ := lintegral_congr fun t => (hinner t).symm
  have h0 : ENNReal.ofReal c ≠ 0 := by simpa using hc
  rw [← ENNReal.mul_le_mul_iff_right h0 ENNReal.ofReal_ne_top, hrep n, mul_left_comm, hrep 1,
    ← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top n)]
  apply lintegral_mono
  intro t
  have hcn := H.NH_two_sq_le n (fun x => Real.cos (t * g x))
  have hsn := H.NH_two_sq_le n (fun x => Real.sin (t * g x))
  calc ENNReal.ofReal ((t ^ (1 + p))⁻¹) * (H.NH 2 n (fun x => Real.cos (t * g x)) ^ (2 : ℝ) +
        H.NH 2 n (fun x => Real.sin (t * g x)) ^ (2 : ℝ))
      ≤ ENNReal.ofReal ((t ^ (1 + p))⁻¹) *
          (n * H.NH 2 1 (fun x => Real.cos (t * g x)) ^ (2 : ℝ) +
            n * H.NH 2 1 (fun x => Real.sin (t * g x)) ^ (2 : ℝ)) := by gcongr
    _ = n * (ENNReal.ofReal ((t ^ (1 + p))⁻¹) *
          (H.NH 2 1 (fun x => Real.cos (t * g x)) ^ (2 : ℝ) +
            H.NH 2 1 (fun x => Real.sin (t * g x)) ^ (2 : ℝ))) := by ring

/-- Lazy version of `NH_rpow_lt_two_finite`: `s 𝒩_{p,r}^p ≤ r 𝒩_{p,s}^p` for `s ≤ r`. -/
theorem NH_rpow_lt_two_finite_lazy {W : Type} [Fintype W] [DecidableEq W] (H : WeightedGraph W)
    (hlazy : ∀ x, (1 / 2 : ℝ≥0) ≤ H.trans x x) {p : ℝ} (hp0 : 0 < p) (hp : p < 2) {s r : ℕ}
    (hsr : s ≤ r) (g : W → ℝ) :
    (s : ℝ≥0∞) * H.NH p r g ^ p ≤ r * H.NH p s g ^ p := by
  obtain ⟨c, hc, hphase⟩ := phase_lintegral hp0 hp
  have hmeas : ∀ x y, Measurable fun t : ℝ => ENNReal.ofReal
      (((Real.cos (t * g x) - Real.cos (t * g y)) ^ 2 +
        (Real.sin (t * g x) - Real.sin (t * g y)) ^ 2) / t ^ (1 + p)) :=
    fun x y => Measurable.ennreal_ofReal (by fun_prop)
  have hrep : ∀ j : ℕ, ENNReal.ofReal c * H.NH p j g ^ p =
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal ((t ^ (1 + p))⁻¹) *
        (H.NH 2 j (fun x => Real.cos (t * g x)) ^ (2 : ℝ) +
          H.NH 2 j (fun x => Real.sin (t * g x)) ^ (2 : ℝ)) := by
    intro j
    rw [H.NH_rpow_eq hp0]
    simp_rw [H.NH_rpow_eq (by norm_num : (0 : ℝ) < 2), tsum_fintype]
    have hinner : ∀ t : ℝ, ENNReal.ofReal ((t ^ (1 + p))⁻¹) *
        (∑ x, ∑ y, ENNReal.ofReal |Real.cos (t * g x) - Real.cos (t * g y)| ^ (2 : ℝ) *
            (H.heatK j x y * (H.m x : ℝ≥0∞) * (H.m y : ℝ≥0∞)) +
          ∑ x, ∑ y, ENNReal.ofReal |Real.sin (t * g x) - Real.sin (t * g y)| ^ (2 : ℝ) *
            (H.heatK j x y * (H.m x : ℝ≥0∞) * (H.m y : ℝ≥0∞))) =
        ∑ x, ∑ y, ENNReal.ofReal (((Real.cos (t * g x) - Real.cos (t * g y)) ^ 2 +
          (Real.sin (t * g x) - Real.sin (t * g y)) ^ 2) / t ^ (1 + p)) *
            (H.heatK j x y * (H.m x : ℝ≥0∞) * (H.m y : ℝ≥0∞)) := by
      intro t
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num), Real.rpow_two, Real.rpow_two,
        sq_abs, sq_abs, div_eq_mul_inv, ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_add (by positivity) (by positivity)]
      ring
    calc ENNReal.ofReal c * ∑ x, ∑ y, ENNReal.ofReal |g x - g y| ^ p *
          (H.heatK j x y * (H.m x : ℝ≥0∞) * (H.m y : ℝ≥0∞))
        = ∑ x, ∑ y, (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal
            (((Real.cos (t * g x) - Real.cos (t * g y)) ^ 2 +
              (Real.sin (t * g x) - Real.sin (t * g y)) ^ 2) / t ^ (1 + p))) *
            (H.heatK j x y * (H.m x : ℝ≥0∞) * (H.m y : ℝ≥0∞)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [hphase (g x) (g y)]
          ring
      _ = ∫⁻ t in Set.Ioi (0 : ℝ), ∑ x, ∑ y, ENNReal.ofReal
            (((Real.cos (t * g x) - Real.cos (t * g y)) ^ 2 +
              (Real.sin (t * g x) - Real.sin (t * g y)) ^ 2) / t ^ (1 + p)) *
            (H.heatK j x y * (H.m x : ℝ≥0∞) * (H.m y : ℝ≥0∞)) := by
          rw [lintegral_finsetSum' _ (fun x _ =>
            (Finset.measurable_sum _ fun y _ => (hmeas x y).mul_const _).aemeasurable)]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [lintegral_finsetSum' _ (fun y _ => ((hmeas x y).mul_const _).aemeasurable)]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [lintegral_mul_const _ (hmeas x y)]
      _ = _ := lintegral_congr fun t => (hinner t).symm
  have h0 : ENNReal.ofReal c ≠ 0 := by simpa using hc
  have hA : ∀ (a j : ℕ), ENNReal.ofReal c * ((a : ℝ≥0∞) * H.NH p j g ^ p) =
      ∫⁻ t in Set.Ioi (0 : ℝ), (a : ℝ≥0∞) * (ENNReal.ofReal ((t ^ (1 + p))⁻¹) *
        (H.NH 2 j (fun x => Real.cos (t * g x)) ^ (2 : ℝ) +
          H.NH 2 j (fun x => Real.sin (t * g x)) ^ (2 : ℝ))) := by
    intro a j
    rw [mul_left_comm (ENNReal.ofReal c), hrep j,
      lintegral_const_mul' _ _ (ENNReal.natCast_ne_top a)]
  rw [← ENNReal.mul_le_mul_iff_right h0 ENNReal.ofReal_ne_top, hA s r, hA r s]
  apply lintegral_mono
  intro t
  have hcn := H.NH_two_sq_lazy hlazy (fun x => Real.cos (t * g x)) hsr
  have hsn := H.NH_two_sq_lazy hlazy (fun x => Real.sin (t * g x)) hsr
  calc (s : ℝ≥0∞) * (ENNReal.ofReal ((t ^ (1 + p))⁻¹) *
        (H.NH 2 r (fun x => Real.cos (t * g x)) ^ (2 : ℝ) +
          H.NH 2 r (fun x => Real.sin (t * g x)) ^ (2 : ℝ)))
      = ENNReal.ofReal ((t ^ (1 + p))⁻¹) *
          ((s : ℝ≥0∞) * H.NH 2 r (fun x => Real.cos (t * g x)) ^ (2 : ℝ) +
            (s : ℝ≥0∞) * H.NH 2 r (fun x => Real.sin (t * g x)) ^ (2 : ℝ)) := by ring
    _ ≤ ENNReal.ofReal ((t ^ (1 + p))⁻¹) *
          ((r : ℝ≥0∞) * H.NH 2 s (fun x => Real.cos (t * g x)) ^ (2 : ℝ) +
            (r : ℝ≥0∞) * H.NH 2 s (fun x => Real.sin (t * g x)) ^ (2 : ℝ)) := by
        gcongr _ * (?_ + ?_) <;> assumption
    _ = (r : ℝ≥0∞) * (ENNReal.ofReal ((t ^ (1 + p))⁻¹) *
          (H.NH 2 s (fun x => Real.cos (t * g x)) ^ (2 : ℝ) +
            H.NH 2 s (fun x => Real.sin (t * g x)) ^ (2 : ℝ))) := by ring

/-- [T2] `prop:l2-identity` for `1 ≤ p < 2` (phase identity route). -/
theorem NH_mul_rpow_lt_two {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p < 2) (n s : ℕ)
    (f : V → ℝ) (hf : MemEllp G.m p f) :
    G.NH p (n * s) f ^ p ≤ n * G.NH p s f ^ p := by
  have hp0 : 0 < p := by linarith
  have hq : 0 ≤ 1 / p := (one_div_pos.mpr hp0).le
  have hroot : ∀ x : ℝ≥0∞, (x ^ p) ^ (1 / p) = x := fun x => by
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
  have hfin : ∀ g : V → ℝ, (Function.support g).Finite →
      G.NH p (n * s) g ^ p ≤ n * G.NH p s g ^ p := by
    intro g hg
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [zero_mul, G.NH_zero hp0]
      simp [ENNReal.zero_rpow_of_pos hp0]
    obtain ⟨W, hW, hWd, G', ι, _, _, _, _, _, hNH⟩ := G.exists_finite_restriction g hg (n * s)
    have h1 := hNH p hp0 (n * s) le_rfl
    have h2 := hNH p hp0 s (Nat.le_mul_of_pos_left s hn)
    have h3 := NH_rpow_lt_two_finite (G'.powGraph s) hp0 hp2 n (g ∘ ι)
    rw [G'.powGraph_NH, G'.powGraph_NH, one_mul, h1, h2] at h3
    exact h3
  have hKtop : (n : ℝ≥0∞) ^ (1 / p) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hq (ENNReal.natCast_ne_top n)
  have key := G.NH_le_of_fin hp1 hKtop (n * s) s (fun g hg => by
    calc G.NH p (n * s) g = (G.NH p (n * s) g ^ p) ^ (1 / p) := (hroot _).symm
      _ ≤ ((n : ℝ≥0∞) * G.NH p s g ^ p) ^ (1 / p) := ENNReal.rpow_le_rpow (hfin g hg) hq
      _ = (n : ℝ≥0∞) ^ (1 / p) * G.NH p s g := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hq, hroot]) f hf
  calc G.NH p (n * s) f ^ p ≤ ((n : ℝ≥0∞) ^ (1 / p) * G.NH p s f) ^ p :=
        ENNReal.rpow_le_rpow key hp0.le
    _ = n * G.NH p s f ^ p := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
          ENNReal.rpow_one]

/-- [T2] `prop:l2-identity`, `eq:heat-small-p-multiples`: `𝒩_{p,ns}^p ≤ n 𝒩_{p,s}^p` for `1 ≤ p ≤ 2`. -/
theorem NH_mul_rpow_le {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (n s : ℕ)
    (f : V → ℝ) (hf : MemEllp G.m p f) :
    G.NH p (n * s) f ^ p ≤ n * G.NH p s f ^ p := by
  rcases eq_or_lt_of_le hp2 with rfl | hlt
  · exact G.NH_two_mul n s f hf
  · exact G.NH_mul_rpow_lt_two hp1 hlt n s f hf

/-- Finitely supported case of `prop:positive-spectrum-monotonicity`. -/
theorem NH_lazy_fin (hlazy : ∀ x, (1 / 2 : ℝ≥0) ≤ G.trans x x) {p : ℝ} (hp1 : 1 ≤ p)
    (hp2 : p ≤ 2) {s r : ℕ} (hsr : s ≤ r) (g : V → ℝ) (hg : (Function.support g).Finite) :
    (s : ℝ≥0∞) * G.NH p r g ^ p ≤ r * G.NH p s g ^ p := by
  have hp0 : 0 < p := by linarith
  obtain ⟨W, hW, hWd, G', ι, _, _, _, _, htr, hNH⟩ := G.exists_finite_restriction g hg r
  have hlazy' : ∀ w, (1 / 2 : ℝ≥0) ≤ G'.trans w w := fun w => (hlazy (ι w)).trans (htr w)
  have h1 := hNH p hp0 r le_rfl
  have h2 := hNH p hp0 s hsr
  rw [← h1, ← h2]
  rcases eq_or_lt_of_le hp2 with rfl | hlt
  · exact G'.NH_two_sq_lazy hlazy' (g ∘ ι) hsr
  · exact NH_rpow_lt_two_finite_lazy G' hlazy' hp0 hlt hsr (g ∘ ι)

/-- [T2] `prop:positive-spectrum-monotonicity` (case `π(x,x) ≥ 1/2`): for `1 ≤ p ≤ 2` and
`1 ≤ s ≤ r`, `s^{1/p} 𝒩_{p,r}(f) ≤ r^{1/p} 𝒩_{p,s}(f)`, i.e. `r^{-1/p}𝒩_{p,r}` is nonincreasing. -/
theorem NH_lazy_monotone (hlazy : ∀ x, (1 / 2 : ℝ≥0) ≤ G.trans x x) {p : ℝ} (hp1 : 1 ≤ p)
    (hp2 : p ≤ 2) {s r : ℕ} (hs : 1 ≤ s) (hsr : s ≤ r) (f : V → ℝ) (hf : MemEllp G.m p f) :
    (s : ℝ≥0∞) ^ (1 / p) * G.NH p r f ≤ (r : ℝ≥0∞) ^ (1 / p) * G.NH p s f := by
  have hp0 : 0 < p := by linarith
  have hq : 0 ≤ 1 / p := (one_div_pos.mpr hp0).le
  have hroot : ∀ x : ℝ≥0∞, (x ^ p) ^ (1 / p) = x := fun x => by
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
  have hs0 : (s : ℝ≥0∞) ^ (1 / p) ≠ 0 :=
    (ENNReal.rpow_pos (Nat.cast_pos.mpr (by omega)) (ENNReal.natCast_ne_top s)).ne'
  have hst : (s : ℝ≥0∞) ^ (1 / p) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hq (ENNReal.natCast_ne_top s)
  have hfinroot : ∀ g : V → ℝ, (Function.support g).Finite →
      (s : ℝ≥0∞) ^ (1 / p) * G.NH p r g ≤ (r : ℝ≥0∞) ^ (1 / p) * G.NH p s g := by
    intro g hg
    have h := G.NH_lazy_fin hlazy hp1 hp2 hsr g hg
    have h' := ENNReal.rpow_le_rpow h hq
    rwa [ENNReal.mul_rpow_of_nonneg _ _ hq, ENNReal.mul_rpow_of_nonneg _ _ hq, hroot, hroot] at h'
  set K := ((s : ℝ≥0∞) ^ (1 / p))⁻¹ * (r : ℝ≥0∞) ^ (1 / p) with hK
  have hKt : K ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hs0)
    (ENNReal.rpow_ne_top_of_nonneg hq (ENNReal.natCast_ne_top r))
  have hconv : ∀ a b : ℝ≥0∞,
      (s : ℝ≥0∞) ^ (1 / p) * a ≤ (r : ℝ≥0∞) ^ (1 / p) * b ↔ a ≤ K * b := by
    intro a b
    constructor
    · intro h
      calc a = ((s : ℝ≥0∞) ^ (1 / p))⁻¹ * ((s : ℝ≥0∞) ^ (1 / p) * a) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel hs0 hst, one_mul]
        _ ≤ ((s : ℝ≥0∞) ^ (1 / p))⁻¹ * ((r : ℝ≥0∞) ^ (1 / p) * b) := by gcongr
        _ = K * b := by rw [hK, mul_assoc]
    · intro h
      calc (s : ℝ≥0∞) ^ (1 / p) * a ≤ (s : ℝ≥0∞) ^ (1 / p) * (K * b) := by gcongr
        _ = (r : ℝ≥0∞) ^ (1 / p) * b := by
            rw [hK, ← mul_assoc, ← mul_assoc, ENNReal.mul_inv_cancel hs0 hst, one_mul]
  rw [hconv]
  exact G.NH_le_of_fin hp1 hKt r s (fun g hg => (hconv _ _).mp (hfinroot g hg)) f hf

/-- [T2] `prop:positive-spectrum-monotonicity`: if `π(x,x) ≥ 1/2` then `(WM_{p,α})` holds with
constant `1` for `1 ≤ p ≤ 2` and every `α ≥ 1/p`. -/
theorem heat_weakMonotone_lazy (hlazy : ∀ x, (1 / 2 : ℝ≥0) ≤ G.trans x x) {p α : ℝ}
    (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (hα : 1 / p ≤ α) :
    WeakMonotone G.m G.heatK p α := by
  refine ⟨1, fun f hf r s hs hsr => ?_⟩
  have h := G.NH_lazy_monotone hlazy hp1 hp2 hs hsr f hf
  have hs0 : (s : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show s ≠ 0 by omega)
  have hr0 : (r : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
  have hsr' : (s : ℝ≥0∞) ^ (α - 1 / p) ≤ (r : ℝ≥0∞) ^ (α - 1 / p) :=
    ENNReal.rpow_le_rpow (by exact_mod_cast hsr) (by linarith)
  have esplit : ∀ x : ℝ≥0∞, x ≠ 0 → x ≠ ⊤ → x ^ α = x ^ (α - 1 / p) * x ^ (1 / p) :=
    fun x h0 ht => by rw [← ENNReal.rpow_add _ _ h0 ht, sub_add_cancel]
  rw [ENNReal.coe_one, one_mul]
  show (s : ℝ≥0∞) ^ α * G.NH p r f ≤ (r : ℝ≥0∞) ^ α * G.NH p s f
  rw [esplit _ hs0 (ENNReal.natCast_ne_top s), esplit _ hr0 (ENNReal.natCast_ne_top r),
    mul_assoc, mul_assoc]
  gcongr ?_ * ?_ <;> assumption

/-- [T2] `prop:l2-identity`, `eq:small-p-identity`: `‖f‖_{p,α} = ‖∇_p f‖_p` for `1 ≤ p ≤ 2`, `α ≥ 1/p`. -/
theorem besov_eq_gradNorm {p α : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (hα : 1 / p ≤ α)
    (f : V → ℝ) (hf : MemEllp G.m p f) :
    besov G.m G.heatK p α f = G.gradNorm p f := by
  have hp0 : 0 < p := by linarith
  have hq : 0 ≤ 1 / p := (one_div_pos.mpr hp0).le
  have hα0 : 0 ≤ α := hq.trans hα
  rw [← G.NH_one hp0 f]
  unfold besov
  apply le_antisymm
  · refine iSup₂_le fun n hn => ?_
    have h := G.NH_mul_rpow_le hp1 hp2 n 1 f hf
    rw [mul_one] at h
    have h' : G.NH p n f ≤ (n : ℝ≥0∞) ^ (1 / p) * G.NH p 1 f := by
      calc G.NH p n f = (G.NH p n f ^ p) ^ (1 / p) := by
            rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
        _ ≤ ((n : ℝ≥0∞) * G.NH p 1 f ^ p) ^ (1 / p) := ENNReal.rpow_le_rpow h hq
        _ = _ := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hq, ← ENNReal.rpow_mul (G.NH p 1 f),
              mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
    have hn1 : (1 : ℝ≥0∞) ≤ n := by exact_mod_cast hn
    have hpow : (n : ℝ≥0∞) ^ (1 / p) ≤ (n : ℝ≥0∞) ^ α :=
      ENNReal.rpow_le_rpow_of_exponent_le hn1 hα
    have hpos : (n : ℝ≥0∞) ^ α ≠ 0 :=
      (ENNReal.rpow_pos (lt_of_lt_of_le zero_lt_one hn1) (ENNReal.natCast_ne_top n)).ne'
    have hfin : (n : ℝ≥0∞) ^ α ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hα0 (ENNReal.natCast_ne_top n)
    calc ((n : ℝ≥0∞) ^ α)⁻¹ * Nfun G.m G.heatK p n f
        ≤ ((n : ℝ≥0∞) ^ α)⁻¹ * ((n : ℝ≥0∞) ^ α * G.NH p 1 f) :=
          mul_le_mul_of_nonneg_left (h'.trans (mul_le_mul_of_nonneg_right hpow zero_le)) zero_le
      _ = G.NH p 1 f := by rw [← mul_assoc, ENNReal.inv_mul_cancel hpos hfin, one_mul]
  · calc G.NH p 1 f = (((1 : ℕ) : ℝ≥0∞) ^ α)⁻¹ * Nfun G.m G.heatK p 1 f := by simp [NH]
      _ ≤ _ := le_iSup₂ (f := fun (n : ℕ) (_ : 1 ≤ n) =>
            ((n : ℝ≥0∞) ^ α)⁻¹ * Nfun G.m G.heatK p n f) 1 le_rfl

/-- [T3] Naor–Peres–Schramm–Sheffield, Theorem 4.5, in graph language:
every finite reversible chain is a finite weighted graph (`c_{xy} = m(x)π(x,y)`),
and the stationary moments are `𝒩_{p,n}^p / m(W)`. -/
def NPSSBound (p : ℝ) : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (G' : WeightedGraph W) (g : W → ℝ) (n : ℕ),
    G'.NH p n g ≤ ENNReal.ofReal (16 * Real.sqrt (p * n)) * G'.NH p 1 g

/-- `lem:heat-p-ge-two-multiples` for finitely supported `f`. -/
theorem NH_mul_le_sqrt_fin {p : ℝ} (hp : 2 < p) (hN : NPSSBound p) (f : V → ℝ)
    (hf : (Function.support f).Finite) (n s : ℕ) :
    G.NH p (n * s) f ≤
      ENNReal.ofReal (16 * Real.sqrt p) * ENNReal.ofReal (Real.sqrt n) * G.NH p s f := by
  have hp0 : 0 < p := by linarith
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [zero_mul, G.NH_zero hp0]
    exact zero_le
  obtain ⟨W, hW, hWd, G', ι, _, _, _, _, _, hNH⟩ := G.exists_finite_restriction f hf (n * s)
  have h1 := hNH p hp0 (n * s) le_rfl
  have h2 := hNH p hp0 s (Nat.le_mul_of_pos_left s hn)
  have h3 := hN W (G'.powGraph s) (f ∘ ι) n
  rw [G'.powGraph_NH, G'.powGraph_NH, one_mul, h1, h2] at h3
  calc G.NH p (n * s) f ≤ ENNReal.ofReal (16 * Real.sqrt (p * n)) * G.NH p s f := h3
    _ = _ := by
        rw [Real.sqrt_mul hp0.le, ← mul_assoc, ENNReal.ofReal_mul (by positivity)]

/-- [T1 given T3] `lem:heat-p-ge-two-multiples`: `𝒩_{p,ns} ≤ A_p √n 𝒩_{p,s}` for `p > 2`. -/
theorem NH_mul_le_sqrt {p : ℝ} (hp : 2 < p) (hN : NPSSBound p) :
    ∃ A : ℝ≥0, ∀ f : V → ℝ, MemEllp G.m p f → ∀ n s : ℕ, 1 ≤ s →
      G.NH p (n * s) f ≤ A * ENNReal.ofReal (Real.sqrt n) * G.NH p s f := by
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  refine ⟨Real.toNNReal (16 * Real.sqrt p), fun f hf n s _ => ?_⟩
  show G.NH p (n * s) f ≤
    ENNReal.ofReal (16 * Real.sqrt p) * ENNReal.ofReal (Real.sqrt n) * G.NH p s f
  set K : ℝ≥0∞ := ENNReal.ofReal (16 * Real.sqrt p) * ENNReal.ofReal (Real.sqrt n) with hK
  have hKtop : K ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hsplit : ∀ (j : ℕ) (u v : V → ℝ),
      G.NH p j u ≤ G.NH p j v + 2 * ellpNorm G.m p (u - v) := by
    intro j u v
    calc G.NH p j u = G.NH p j (v + (u - v)) := by
          congr 1
          ext x
          simp
      _ ≤ G.NH p j v + G.NH p j (u - v) := G.NH_add_fun_le hp1 j v (u - v)
      _ ≤ _ := add_le_add le_rfl (G.NH_le_two_ellpNorm hp1 j (u - v))
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  have hctop : 2 * K + 2 ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by norm_num) hKtop, by norm_num⟩
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ≥0∞, δ = (ε : ℝ≥0∞) / (2 * K + 2) := ⟨_, rfl⟩
  have hδ : 0 < δ := by
    rw [hδdef]
    exact ENNReal.div_pos (by exact_mod_cast hε.ne') hctop
  obtain ⟨g, hg, hfg, hgf⟩ := exists_fin_approx hp0 hf hδ
  have h1 := hsplit (n * s) f g
  have h2 := G.NH_mul_le_sqrt_fin hp hN g hg n s
  have h3 := hsplit s g f
  have h2δ : ∀ u v : V → ℝ, ellpNorm G.m p (u - v) ≤ δ → 2 * ellpNorm G.m p (u - v) ≤ 2 * δ :=
    fun u v h => mul_le_mul_of_nonneg_left h zero_le
  calc G.NH p (n * s) f ≤ G.NH p (n * s) g + 2 * δ := h1.trans (add_le_add le_rfl (h2δ f g hfg))
    _ ≤ K * G.NH p s g + 2 * δ := add_le_add h2 le_rfl
    _ ≤ K * (G.NH p s f + 2 * δ) + 2 * δ :=
        add_le_add (mul_le_mul_of_nonneg_left (h3.trans (add_le_add le_rfl (h2δ g f hgf)))
          zero_le) le_rfl
    _ = K * G.NH p s f + (2 * K + 2) * δ := by ring
    _ ≤ K * G.NH p s f + ε := by
        rw [hδdef]
        exact add_le_add le_rfl ENNReal.mul_div_le

/-- From a multiples estimate `𝒩_{p,ns} ≤ K n^α 𝒩_{p,s}` and `(LB)` to `(WM_{p,α})`
(the argument with `n = ⌈r/s⌉` in the proof of `thm:HK-WM-p-ge-2`). -/
theorem weakMonotone_of_multiples {p α : ℝ} (hp : 1 ≤ p) (hα : 0 ≤ α) {ε : ℝ≥0}
    (hLB : G.DiagLB ε)
    (hmult : ∃ K : ℝ≥0, ∀ f : V → ℝ, MemEllp G.m p f → ∀ n s : ℕ, 1 ≤ s →
      G.NH p (n * s) f ≤ K * (n : ℝ≥0∞) ^ α * G.NH p s f) :
    WeakMonotone G.m G.heatK p α := by
  obtain ⟨K, hK⟩ := hmult
  have hp0 : 0 < p := by linarith
  set c0 : ℝ≥0 := ε ^ (1 / p) with hc0
  have hc0pos : c0 ≠ 0 := by
    rw [hc0]
    exact (NNReal.rpow_pos hLB.1).ne'
  have hc0e : (c0 : ℝ≥0∞) = (ε : ℝ≥0∞) ^ (1 / p) := by
    rw [hc0, ENNReal.coe_rpow_of_nonneg _ (one_div_pos.mpr hp0).le]
  have hc0inv : ((c0⁻¹ : ℝ≥0) : ℝ≥0∞) * c0 = 1 := by
    rw [ENNReal.coe_inv hc0pos]
    exact ENNReal.inv_mul_cancel (by exact_mod_cast hc0pos) ENNReal.coe_ne_top
  refine ⟨c0⁻¹ * (2 * K * 2 ^ α), fun f hf r s hs hsr => ?_⟩
  show (s : ℝ≥0∞) ^ α * G.NH p r f ≤ _ * (r : ℝ≥0∞) ^ α * G.NH p s f
  have hs0 : 0 < s := hs
  have hdm := Nat.div_add_mod' (r + s - 1) s
  have hml := Nat.mod_lt (r + s - 1) hs0
  generalize (r + s - 1) % s = md at hdm hml
  set n := (r + s - 1) / s with hn
  set q := n * s with hq
  have h1 : r ≤ q := by omega
  have h2 : q ≤ 2 * r := by omega
  have hr1 : 1 ≤ r := le_trans hs hsr
  have step1 : (c0 : ℝ≥0∞) * G.NH p r f ≤ 2 * G.NH p q f := by
    rw [hc0e]
    exact G.NH_le_of_le hp hLB hr1 h1 f
  have step2 : G.NH p q f ≤ K * (n : ℝ≥0∞) ^ α * G.NH p s f := hK f hf n s hs
  have step3 : (s : ℝ≥0∞) ^ α * (n : ℝ≥0∞) ^ α ≤ 2 ^ α * (r : ℝ≥0∞) ^ α := by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hα, ← ENNReal.mul_rpow_of_nonneg _ _ hα]
    apply ENNReal.rpow_le_rpow _ hα
    have : s * n ≤ 2 * r := by rw [mul_comm]; exact h2
    exact_mod_cast this
  calc (s : ℝ≥0∞) ^ α * G.NH p r f
      = (((c0⁻¹ : ℝ≥0) : ℝ≥0∞) * c0) * ((s : ℝ≥0∞) ^ α * G.NH p r f) := by
        rw [hc0inv, one_mul]
    _ = ((c0⁻¹ : ℝ≥0) : ℝ≥0∞) * ((s : ℝ≥0∞) ^ α * ((c0 : ℝ≥0∞) * G.NH p r f)) := by ring
    _ ≤ ((c0⁻¹ : ℝ≥0) : ℝ≥0∞) * ((s : ℝ≥0∞) ^ α * (2 * G.NH p q f)) := by gcongr
    _ ≤ ((c0⁻¹ : ℝ≥0) : ℝ≥0∞) * ((s : ℝ≥0∞) ^ α *
          (2 * (K * (n : ℝ≥0∞) ^ α * G.NH p s f))) := by gcongr
    _ = ((c0⁻¹ : ℝ≥0) : ℝ≥0∞) * (2 * K) * ((s : ℝ≥0∞) ^ α * (n : ℝ≥0∞) ^ α) *
          G.NH p s f := by ring
    _ ≤ ((c0⁻¹ : ℝ≥0) : ℝ≥0∞) * (2 * K) * (2 ^ α * (r : ℝ≥0∞) ^ α) * G.NH p s f := by
        gcongr
    _ = ((c0⁻¹ * (2 * K * 2 ^ α) : ℝ≥0) : ℝ≥0∞) * (r : ℝ≥0∞) ^ α * G.NH p s f := by
        rw [ENNReal.coe_mul, ENNReal.coe_mul, ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ hα]
        push_cast
        ring

/-- Multiples estimate for `1 ≤ p ≤ 2`, from `prop:l2-identity`. -/
theorem NH_multiples_small {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    ∃ K : ℝ≥0, ∀ f : V → ℝ, MemEllp G.m p f → ∀ n s : ℕ, 1 ≤ s →
      G.NH p (n * s) f ≤ K * (n : ℝ≥0∞) ^ (1 / p) * G.NH p s f := by
  refine ⟨1, fun f hf n s _ => ?_⟩
  have hp0 : 0 < p := by linarith
  have hq : 0 ≤ 1 / p := (one_div_pos.mpr hp0).le
  have h := G.NH_mul_rpow_le hp1 hp2 n s f hf
  calc G.NH p (n * s) f = (G.NH p (n * s) f ^ p) ^ (1 / p) := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
    _ ≤ ((n : ℝ≥0∞) * G.NH p s f ^ p) ^ (1 / p) := ENNReal.rpow_le_rpow h hq
    _ = ((1 : ℝ≥0) : ℝ≥0∞) * (n : ℝ≥0∞) ^ (1 / p) * G.NH p s f := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hq, ← ENNReal.rpow_mul (G.NH p s f),
          mul_one_div_cancel hp0.ne', ENNReal.rpow_one, ENNReal.coe_one, one_mul]

/-- Multiples estimate for `p > 2`, from `lem:heat-p-ge-two-multiples`. -/
theorem NH_multiples_large {p : ℝ} (hp : 2 < p) (hN : NPSSBound p) :
    ∃ K : ℝ≥0, ∀ f : V → ℝ, MemEllp G.m p f → ∀ n s : ℕ, 1 ≤ s →
      G.NH p (n * s) f ≤ K * (n : ℝ≥0∞) ^ (1 / 2 : ℝ) * G.NH p s f := by
  obtain ⟨A, hA⟩ := G.NH_mul_le_sqrt hp hN
  refine ⟨A, fun f hf n s hs => (hA f hf n s hs).trans_eq ?_⟩
  rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg n) (by norm_num),
    ENNReal.ofReal_natCast]

/-- Theorem A / `thm:HK-WM-p-ge-2`, weak monotonicity under `(LB)`. -/
theorem thmA_weakMonotone {p : ℝ} (hp : 1 ≤ p) {ε : ℝ≥0} (hLB : G.DiagLB ε)
    (hN : 2 < p → NPSSBound p) :
    WeakMonotone G.m G.heatK p (1 / min p 2) := by
  rcases le_or_gt p 2 with hp2 | hp2
  · rw [min_eq_left hp2]
    exact G.weakMonotone_of_multiples hp (one_div_pos.mpr (by linarith)).le hLB
      (G.NH_multiples_small hp hp2)
  · rw [min_eq_right hp2.le]
    exact G.weakMonotone_of_multiples hp (by norm_num) hLB (G.NH_multiples_large hp2 (hN hp2))

/-- Theorem A / `thm:HK-WM-p-ge-2`, property `P(p, α)` without `(LB)`. -/
theorem thmA_propP {p α : ℝ} (hp : 1 ≤ p) (hα : 1 / min p 2 ≤ α)
    (hN : 2 < p → NPSSBound p) :
    PropP G.m G.heatK p α := by
  have hmult : ∃ K : ℝ≥0, ∀ f : V → ℝ, MemEllp G.m p f → ∀ n s : ℕ, 1 ≤ s →
      G.NH p (n * s) f ≤ K * (n : ℝ≥0∞) ^ (1 / min p 2) * G.NH p s f := by
    rcases le_or_gt p 2 with hp2 | hp2
    · rw [min_eq_left hp2]
      exact G.NH_multiples_small hp hp2
    · rw [min_eq_right hp2.le]
      exact G.NH_multiples_large hp2 (hN hp2)
  obtain ⟨K, hK⟩ := hmult
  have base : PropP G.m G.heatK p (1 / min p 2) :=
    ⟨K, fun f hf r _ => by simpa [NH] using hK f hf r 1 le_rfl⟩
  exact base.mono hα

/-! ### Section 4.2: the bridge operator -/

/-- `ν_j({(a,b)}) = p_j(a,b) m(a) m(b)`, `eq:nu-j`. -/
def nu (j : ℕ) (a b : V) : ℝ := (G.heatKernel j a b : ℝ) * G.m a * G.m b

/-- `T_{n,s} H(u,v) = ∑_{k<n} ∑_{a,b} p_{ks}(u,a) p_{(n-1-k)s}(v,b) H(a,b) m(a) m(b)`,
`eq:bridge-T`. -/
def bridgeT (n s : ℕ) (H : V → V → ℝ) (u v : V) : ℝ :=
  ∑ k ∈ Finset.range n, ∑' a, ∑' b,
    (G.heatKernel (k * s) u a : ℝ) * G.heatKernel ((n - 1 - k) * s) v b *
      H a b * G.m a * G.m b

theorem nu_eq (j : ℕ) (a b : V) : G.nu j a b = (G.transN j a b : ℝ) * G.m a := by
  have e : (G.heatKernel j a b : ℝ) * G.m b = G.transN j a b := by
    exact_mod_cast G.heatKernel_mul_m j a b
  simp only [nu]
  calc (G.heatKernel j a b : ℝ) * G.m a * G.m b = ((G.heatKernel j a b : ℝ) * G.m b) * G.m a := by
        ring
    _ = _ := by rw [e]

/-- `T_{n,s}` as a finite sum. -/
theorem bridgeT_eq_sum (n s : ℕ) (H : V → V → ℝ) (u v : V) :
    G.bridgeT n s H u v = ∑ k ∈ Finset.range n, ∑ a ∈ G.reach (k * s) u,
      ∑ b ∈ G.reach ((n - 1 - k) * s) v,
        (G.transN (k * s) u a : ℝ) * G.transN ((n - 1 - k) * s) v b * H a b := by
  unfold bridgeT
  refine Finset.sum_congr rfl fun k _ => ?_
  have e : ∀ i x y, (G.heatKernel i x y : ℝ) * G.m y = G.transN i x y := fun i x y => by
    exact_mod_cast G.heatKernel_mul_m i x y
  have e2 : ∀ a b, (G.heatKernel (k * s) u a : ℝ) * G.heatKernel ((n - 1 - k) * s) v b * H a b *
      G.m a * G.m b = (G.transN (k * s) u a : ℝ) * G.transN ((n - 1 - k) * s) v b * H a b := by
    intro a b
    rw [← e (k * s) u a, ← e ((n - 1 - k) * s) v b]
    ring
  simp_rw [e2]
  rw [tsum_eq_sum (s := G.reach (k * s) u) ?_]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [tsum_eq_sum (s := G.reach ((n - 1 - k) * s) v) ?_]
    intro b hb
    rw [G.transN_eq_zero_of_not_mem_reach _ _ _ hb]
    simp
  · intro a ha
    simp [G.transN_eq_zero_of_not_mem_reach _ _ _ ha]

theorem bridgeT_eq_sum_of_subset (n s : ℕ) (H : V → V → ℝ) (u v : V) (Ω : Finset V)
    (hu : ∀ k < n, G.reach (k * s) u ⊆ Ω) (hv : ∀ k < n, G.reach ((n - 1 - k) * s) v ⊆ Ω) :
    G.bridgeT n s H u v = ∑ k ∈ Finset.range n, ∑ a ∈ Ω, ∑ b ∈ Ω,
      (G.transN (k * s) u a : ℝ) * G.transN ((n - 1 - k) * s) v b * H a b := by
  rw [bridgeT_eq_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_range.mp hk
  rw [Finset.sum_subset (hu k hk') ?_]
  · refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_subset (hv k hk') ?_
    intro b _ hb
    rw [G.transN_eq_zero_of_not_mem_reach _ _ _ hb]
    simp
  · intro a _ ha
    apply Finset.sum_eq_zero
    intro b _
    rw [G.transN_eq_zero_of_not_mem_reach _ _ _ ha]
    simp

/-- [T1] `lem:bridge-identity`, for finitely supported `f`
(both sides are then finite sums; the `ℓ^p` case follows by density). -/
theorem bridge_identity (n s : ℕ) (f : V → ℝ) (hf : (Function.support f).Finite)
    (H : V → V → ℝ) :
    ∑' a, ∑' b, (f a - f b) * H a b * G.nu (n * s) a b =
      ∑' u, ∑' v, (f u - f v) * G.bridgeT n s H u v * G.nu s u v := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hL : ∀ a b, (f a - f b) * H a b * G.nu (0 * s) a b = 0 := by
      intro a b
      rw [zero_mul, nu_eq]
      by_cases hab : a = b
      · subst hab
        ring
      · simp [transN, hab]
    have hR : ∀ u v, (f u - f v) * G.bridgeT 0 s H u v * G.nu s u v = 0 := by
      intro u v
      simp [bridgeT]
    simp only [hL, hR, tsum_zero]
  have hsN : s ≤ n * s := Nat.le_mul_of_pos_left s hn
  have hN2 : n * s ≤ 2 * (n * s) := Nat.le_mul_of_pos_left _ (by norm_num)
  have hs2N : s ≤ 2 * (n * s) := hsN.trans hN2
  set F : Finset V := hf.toFinset with hF
  have hFmem : ∀ x, f x ≠ 0 → x ∈ F := fun x hx => by
    rw [hF, Set.Finite.mem_toFinset]
    exact hx
  have hFz : ∀ x, x ∉ F → f x = 0 := fun x hx => by
    by_contra h
    exact hx (hFmem x h)
  set Ω : Finset V := F.biUnion (G.reachUpTo (2 * (n * s))) with hΩ
  have hΩ1 : ∀ x0 ∈ F, ∀ j ≤ 2 * (n * s), ∀ y ∈ G.reach j x0, y ∈ Ω :=
    fun x0 hx0 j hj y hy => Finset.mem_biUnion.mpr ⟨x0, hx0, G.mem_reachUpTo hj hy⟩
  have hFΩ : ∀ x ∈ F, x ∈ Ω := fun x hx => hΩ1 x hx 0 (Nat.zero_le _) x (by simp [reach])
  have hΩ2 : ∀ x0 ∈ F, ∀ i j, i + j ≤ 2 * (n * s) → ∀ y ∈ G.reach i x0, ∀ z ∈ G.reach j y,
      z ∈ Ω :=
    fun x0 hx0 i j hij y hy z hz => hΩ1 x0 hx0 (i + j) hij z (G.mem_reach_add i j x0 y z hy hz)
  -- terms vanish off `Ω × Ω`
  have hzero : ∀ j ≤ 2 * (n * s), ∀ a b, (a ∉ Ω ∨ b ∉ Ω) →
      (f a - f b) * (G.transN j a b : ℝ) = 0 := by
    intro j hj a b hab
    by_cases ht : G.transN j a b = 0
    · simp [ht]
    by_cases hfa : f a = 0
    · by_cases hfb : f b = 0
      · simp [hfa, hfb]
      · exfalso
        have hbF := hFmem b hfb
        have haΩ := hΩ1 b hbF j hj a (G.mem_reach_symm ht)
        rcases hab with h | h
        · exact h haΩ
        · exact h (hFΩ b hbF)
    · exfalso
      have haF := hFmem a hfa
      have hbΩ := hΩ1 a haF j hj b (G.transN_ne_zero_mem ht)
      rcases hab with h | h
      · exact h (hFΩ a haF)
      · exact h hbΩ
  -- left-hand side as a finite sum
  have hL : ∑' a, ∑' b, (f a - f b) * H a b * G.nu (n * s) a b =
      ∑ a ∈ Ω, ∑ b ∈ Ω, (f a - f b) * H a b * ((G.transN (n * s) a b : ℝ) * G.m a) := by
    have hz : ∀ a b, (a ∉ Ω ∨ b ∉ Ω) →
        (f a - f b) * H a b * ((G.transN (n * s) a b : ℝ) * G.m a) = 0 := by
      intro a b hab
      have h0 := hzero (n * s) hN2 a b hab
      calc _ = ((f a - f b) * (G.transN (n * s) a b : ℝ)) * (H a b * G.m a) := by ring
        _ = 0 := by rw [h0, zero_mul]
    simp_rw [nu_eq]
    rw [tsum_eq_sum (s := Ω)
      (fun a ha => (tsum_congr fun b => hz a b (Or.inl ha)).trans tsum_zero)]
    exact Finset.sum_congr rfl fun a _ => tsum_eq_sum (s := Ω) (fun b hb => hz a b (Or.inr hb))
  -- `T_{n,s}` on relevant pairs
  obtain ⟨TΩ, hTΩ⟩ : ∃ T : V → V → ℝ, ∀ u v, T u v = ∑ k ∈ Finset.range n, ∑ a ∈ Ω, ∑ b ∈ Ω,
      (G.transN (k * s) u a : ℝ) * G.transN ((n - 1 - k) * s) v b * H a b := ⟨_, fun _ _ => rfl⟩
  have hT : ∀ u v, (f u - f v) * G.bridgeT n s H u v * G.nu s u v =
      (f u - f v) * TΩ u v * ((G.transN s u v : ℝ) * G.m u) := by
    intro u v
    rw [nu_eq]
    by_cases h : (f u - f v) * (G.transN s u v : ℝ) = 0
    · calc (f u - f v) * G.bridgeT n s H u v * ((G.transN s u v : ℝ) * G.m u)
          = ((f u - f v) * (G.transN s u v : ℝ)) * (G.bridgeT n s H u v * G.m u) := by ring
        _ = ((f u - f v) * (G.transN s u v : ℝ)) * (TΩ u v * G.m u) := by rw [h, zero_mul, zero_mul]
        _ = _ := by ring
    have ht : G.transN s u v ≠ 0 := fun h0 => h (by simp [h0])
    have key : ∃ x0 ∈ F, ∃ iu ≤ s, ∃ iv ≤ s, u ∈ G.reach iu x0 ∧ v ∈ G.reach iv x0 := by
      by_cases hfu : f u = 0
      · have hfv : f v ≠ 0 := fun h0 => h (by simp [hfu, h0])
        exact ⟨v, hFmem v hfv, s, le_rfl, 0, Nat.zero_le _, G.mem_reach_symm ht, by simp [reach]⟩
      · exact ⟨u, hFmem u hfu, 0, Nat.zero_le _, s, le_rfl, by simp [reach],
          G.transN_ne_zero_mem ht⟩
    obtain ⟨x0, hx0, iu, hiu, iv, hiv, hu, hv⟩ := key
    rw [G.bridgeT_eq_sum_of_subset n s H u v Ω ?_ ?_, hTΩ]
    · intro k hk z hz
      refine hΩ2 x0 hx0 iu (k * s) ?_ u hu z hz
      calc iu + k * s ≤ s + k * s := Nat.add_le_add_right hiu _
        _ = (k + 1) * s := by ring
        _ ≤ n * s := Nat.mul_le_mul_right s (by omega)
        _ ≤ 2 * (n * s) := hN2
    · intro k hk z hz
      refine hΩ2 x0 hx0 iv ((n - 1 - k) * s) ?_ v hv z hz
      calc iv + (n - 1 - k) * s ≤ s + (n - 1 - k) * s := Nat.add_le_add_right hiv _
        _ = (n - 1 - k + 1) * s := by ring
        _ ≤ n * s := Nat.mul_le_mul_right s (by omega)
        _ ≤ 2 * (n * s) := hN2
  have hR : ∑' u, ∑' v, (f u - f v) * G.bridgeT n s H u v * G.nu s u v =
      ∑ u ∈ Ω, ∑ v ∈ Ω, (f u - f v) * TΩ u v * ((G.transN s u v : ℝ) * G.m u) := by
    have hz : ∀ u v, (u ∉ Ω ∨ v ∉ Ω) →
        (f u - f v) * TΩ u v * ((G.transN s u v : ℝ) * G.m u) = 0 := by
      intro u v huv
      have h0 := hzero s hs2N u v huv
      calc _ = ((f u - f v) * (G.transN s u v : ℝ)) * (TΩ u v * G.m u) := by ring
        _ = 0 := by rw [h0, zero_mul]
    simp_rw [hT]
    rw [tsum_eq_sum (s := Ω)
      (fun u hu => (tsum_congr fun v => hz u v (Or.inl hu)).trans tsum_zero)]
    exact Finset.sum_congr rfl fun u _ => tsum_eq_sum (s := Ω) (fun v hv => hz u v (Or.inr hv))
  -- telescoping
  obtain ⟨A, hA⟩ : ∃ A : ℕ → V → V → ℝ, ∀ k a b, A k a b =
      ∑ z ∈ F, f z * G.transN (k * s) a z * G.transN ((n - k) * s) z b := ⟨_, fun _ _ _ => rfl⟩
  have hFsub : F ⊆ Ω := fun z hz => hFΩ z hz
  have hInner : ∀ k < n, ∀ a b, ∑ u ∈ Ω, ∑ v ∈ Ω, (f u - f v) *
      ((G.transN (k * s) u a : ℝ) * G.transN ((n - 1 - k) * s) v b) *
        ((G.transN s u v : ℝ) * G.m u) = G.m a * (A k a b - A (k + 1) a b) := by
    intro k hk a b
    have e1 : s + (n - 1 - k) * s = (n - k) * s := by
      rw [show n - k = (n - 1 - k) + 1 by omega]
      ring
    have e2 : k * s + s = (k + 1) * s := by ring
    have e3 : (n - 1 - k) * s = (n - (k + 1)) * s := by
      rw [show n - 1 - k = n - (k + 1) by omega]
    have P1 : ∑ u ∈ Ω, ∑ v ∈ Ω, f u * ((G.transN (k * s) u a : ℝ) *
        G.transN ((n - 1 - k) * s) v b) * ((G.transN s u v : ℝ) * G.m u) = G.m a * A k a b := by
      have step : ∀ u ∈ Ω, ∑ v ∈ Ω, f u * ((G.transN (k * s) u a : ℝ) *
          G.transN ((n - 1 - k) * s) v b) * ((G.transN s u v : ℝ) * G.m u) =
          G.m a * (f u * G.transN (k * s) a u * G.transN ((n - k) * s) u b) := by
        intro u _
        by_cases hfu : f u = 0
        · simp [hfu]
        have hu := hFmem u hfu
        have hck := G.sum_eq_transN_add s ((n - 1 - k) * s) u b Ω (fun v hv => by
          by_cases ht : G.transN s u v = 0
          · simp [ht]
          · exact absurd (hΩ1 u hu s hs2N v (G.transN_ne_zero_mem ht)) hv)
        rw [e1] at hck
        calc ∑ v ∈ Ω, f u * ((G.transN (k * s) u a : ℝ) * G.transN ((n - 1 - k) * s) v b) *
              ((G.transN s u v : ℝ) * G.m u)
            = f u * G.transN (k * s) u a * G.m u *
                ∑ v ∈ Ω, (G.transN s u v : ℝ) * G.transN ((n - 1 - k) * s) v b := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun v _ => by ring
          _ = f u * ((G.m u : ℝ) * G.transN (k * s) u a) * G.transN ((n - k) * s) u b := by
              rw [hck]
              ring
          _ = _ := by
              rw [G.m_mul_transN_real]
              ring
      rw [Finset.sum_congr rfl step, ← Finset.mul_sum, hA]
      congr 1
      symm
      exact Finset.sum_subset hFsub (fun z _ hz => by rw [hFz z hz]; ring)
    have P2 : ∑ u ∈ Ω, ∑ v ∈ Ω, f v * ((G.transN (k * s) u a : ℝ) *
        G.transN ((n - 1 - k) * s) v b) * ((G.transN s u v : ℝ) * G.m u) =
        G.m a * A (k + 1) a b := by
      rw [Finset.sum_comm]
      have step : ∀ v ∈ Ω, ∑ u ∈ Ω, f v * ((G.transN (k * s) u a : ℝ) *
          G.transN ((n - 1 - k) * s) v b) * ((G.transN s u v : ℝ) * G.m u) =
          G.m a * (f v * G.transN ((k + 1) * s) a v * G.transN ((n - (k + 1)) * s) v b) := by
        intro v _
        by_cases hfv : f v = 0
        · simp [hfv]
        have hv := hFmem v hfv
        have hck := G.sum_eq_transN_add (k * s) s a v Ω (fun u hu => by
          by_cases ht : G.transN s u v = 0
          · simp [ht]
          · exact absurd (hΩ1 v hv s hs2N u (G.mem_reach_symm ht)) hu)
        rw [e2] at hck
        calc ∑ u ∈ Ω, f v * ((G.transN (k * s) u a : ℝ) * G.transN ((n - 1 - k) * s) v b) *
              ((G.transN s u v : ℝ) * G.m u)
            = f v * G.transN ((n - 1 - k) * s) v b *
                ∑ u ∈ Ω, ((G.m u : ℝ) * G.transN (k * s) u a) * G.transN s u v := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun u _ => by ring
          _ = f v * G.transN ((n - 1 - k) * s) v b *
                (G.m a * ∑ u ∈ Ω, (G.transN (k * s) a u : ℝ) * G.transN s u v) := by
              congr 1
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun u _ => by rw [G.m_mul_transN_real]; ring
          _ = _ := by
              rw [hck, e3]
              ring
      rw [Finset.sum_congr rfl step, ← Finset.mul_sum, hA]
      congr 1
      symm
      exact Finset.sum_subset hFsub (fun z _ hz => by rw [hFz z hz]; ring)
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    rw [P1, P2, mul_sub]
  have hA0 : ∀ a b, A 0 a b = f a * G.transN (n * s) a b := by
    intro a b
    rw [hA]
    simp only [zero_mul, Nat.sub_zero]
    by_cases haF : a ∈ F
    · rw [Finset.sum_eq_single a]
      · simp [transN]
      · intro z _ hz
        simp [transN, Ne.symm hz]
      · intro h
        exact absurd haF h
    · rw [hFz a haF, zero_mul]
      apply Finset.sum_eq_zero
      intro z hz
      have hne : a ≠ z := fun h => haF (h ▸ hz)
      simp [transN, hne]
  have hAn : ∀ a b, A n a b = f b * G.transN (n * s) a b := by
    intro a b
    rw [hA]
    simp only [Nat.sub_self, zero_mul]
    by_cases hbF : b ∈ F
    · rw [Finset.sum_eq_single b]
      · simp [transN] <;> ring
      · intro z _ hz
        simp [transN, hz]
      · intro h
        exact absurd hbF h
    · rw [hFz b hbF, zero_mul]
      apply Finset.sum_eq_zero
      intro z hz
      have hne : z ≠ b := fun h => hbF (h ▸ hz)
      simp [transN, hne]
  rw [hL, hR]
  have e5 : ∀ u v, (f u - f v) * TΩ u v * ((G.transN s u v : ℝ) * G.m u) =
      ∑ k ∈ Finset.range n, ∑ a ∈ Ω, ∑ b ∈ Ω, (f u - f v) *
        ((G.transN (k * s) u a : ℝ) * G.transN ((n - 1 - k) * s) v b * H a b) *
          ((G.transN s u v : ℝ) * G.m u) := by
    intro u v
    simp only [hTΩ, Finset.mul_sum, Finset.sum_mul]
  simp_rw [e5]
  rw [sum5_comm]
  symm
  calc _ = ∑ k ∈ Finset.range n, ∑ a ∈ Ω, ∑ b ∈ Ω, H a b * (G.m a * (A k a b - A (k + 1) a b)) := by
        refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun a _ =>
          Finset.sum_congr rfl fun b _ => ?_
        rw [← hInner k (Finset.mem_range.mp hk) a b, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ => by ring
    _ = ∑ a ∈ Ω, ∑ b ∈ Ω, H a b * G.m a * ∑ k ∈ Finset.range n, (A k a b - A (k + 1) a b) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
    _ = _ := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_range_sub', hA0, hAn]
        ring

/-- [T1] `(wBE(κ)) ⇒ eq:edge-smoothing`: take `d(x,y) = 1`. -/
theorem WeakBE.edgeSmoothing {dw κ : ℝ} (hdw : 0 < dw) (h : G.WeakBE dw κ) :
    G.EdgeSmoothing (κ / dw) := by
  obtain ⟨C, hC⟩ := h
  refine ⟨max C 0, fun f M hM n hn x y hxy => ?_⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x)
  have hd : G.dist x y = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hxy
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have e : ((1 : ℝ) / (n : ℝ) ^ (1 / dw)) ^ κ = (n : ℝ) ^ (-(κ / dw)) := by
    rw [Real.div_rpow zero_le_one (by positivity), Real.one_rpow, ← Real.rpow_mul hn0.le,
      Real.rpow_neg hn0.le]
    simp only [one_div]
    congr 2
    ring
  have hmin : min 1 (((G.dist x y : ℝ) / (n : ℝ) ^ (1 / dw)) ^ κ) ≤ (n : ℝ) ^ (-(κ / dw)) := by
    rw [hd, Nat.cast_one]
    exact (min_le_right _ _).trans_eq e
  have hmin0 : 0 ≤ min 1 (((G.dist x y : ℝ) / (n : ℝ) ^ (1 / dw)) ^ κ) :=
    le_min zero_le_one (by positivity)
  calc |G.Pn n f x - G.Pn n f y|
      ≤ C * min 1 (((G.dist x y : ℝ) / (n : ℝ) ^ (1 / dw)) ^ κ) * M := hC f M hM n hn x y
    _ ≤ max C 0 * min 1 (((G.dist x y : ℝ) / (n : ℝ) ^ (1 / dw)) ^ κ) * M :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left C 0) hmin0) hM0
    _ ≤ max C 0 * (n : ℝ) ^ (-(κ / dw)) * M :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmin (le_max_right C 0)) hM0

/-- `F_{k,v}(a) = ∑_b π_{n-1-k}(v,b) H(a,b)` (proof of `lem:Linfinity-bridge`). -/
def bridgeF (n : ℕ) (H : V → V → ℝ) (v : V) (k : ℕ) (a : V) : ℝ :=
  ∑ b ∈ G.reach (n - 1 - k) v, (G.transN (n - 1 - k) v b : ℝ) * H a b

/-- `T_{n,1}` as a finite sum. -/
theorem bridgeT_one_eq (n : ℕ) (H : V → V → ℝ) (u v : V) :
    G.bridgeT n 1 H u v = ∑ k ∈ Finset.range n, ∑ a ∈ G.reach k u,
      ∑ b ∈ G.reach (n - 1 - k) v, (G.transN k u a : ℝ) * G.transN (n - 1 - k) v b * H a b := by
  unfold bridgeT
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [mul_one]
  have e : ∀ i x y, (G.heatKernel i x y : ℝ) * G.m y = G.transN i x y := fun i x y => by
    exact_mod_cast G.heatKernel_mul_m i x y
  have e2 : ∀ a b, (G.heatKernel k u a : ℝ) * G.heatKernel (n - 1 - k) v b * H a b *
      G.m a * G.m b = (G.transN k u a : ℝ) * G.transN (n - 1 - k) v b * H a b := by
    intro a b
    rw [← e k u a, ← e (n - 1 - k) v b]
    ring
  simp_rw [e2]
  rw [tsum_eq_sum (s := G.reach k u) ?_]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [tsum_eq_sum (s := G.reach (n - 1 - k) v) ?_]
    intro b hb
    rw [G.transN_eq_zero_of_not_mem_reach _ _ _ hb]
    simp
  · intro a ha
    simp [G.transN_eq_zero_of_not_mem_reach _ _ _ ha]

/-- `T_{n,1}H(u,v) = ∑_{k<n} P^k F_{k,v}(u)`. -/
theorem bridgeT_one_eq_Pn (n : ℕ) (H : V → V → ℝ) (u v : V) :
    G.bridgeT n 1 H u v = ∑ k ∈ Finset.range n, G.Pn k (G.bridgeF n H v k) u := by
  rw [bridgeT_one_eq]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Pn_eq_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [bridgeF]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

/-- `T_{n,1}H(v,v) = 0` for antisymmetric `H`. -/
theorem bridgeT_one_self (n : ℕ) (H : V → V → ℝ) (hH : ∀ a b, H b a = -H a b) (v : V) :
    G.bridgeT n 1 H v v = 0 := by
  rw [bridgeT_one_eq]
  set S : ℕ → ℝ := fun k => ∑ a ∈ G.reach k v, ∑ b ∈ G.reach (n - 1 - k) v,
    (G.transN k v a : ℝ) * G.transN (n - 1 - k) v b * H a b with hS
  have hneg : ∀ k ∈ Finset.range n, S (n - 1 - k) = -S k := by
    intro k hk
    have hk' : n - 1 - (n - 1 - k) = k := by
      have := Finset.mem_range.mp hk
      omega
    simp only [hS, hk']
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hH]
    ring
  have key : ∑ k ∈ Finset.range n, S k = -∑ k ∈ Finset.range n, S k :=
    calc ∑ k ∈ Finset.range n, S k = ∑ k ∈ Finset.range n, S (n - 1 - k) :=
          (Finset.sum_range_reflect S n).symm
      _ = ∑ k ∈ Finset.range n, -S k := Finset.sum_congr rfl hneg
      _ = -∑ k ∈ Finset.range n, S k := Finset.sum_neg_distrib _
  show ∑ k ∈ Finset.range n, S k = 0
  linarith

/-- [T1] `L^∞` bridge bound at `s = 1` (proof of `thm:HK-P-wBE`):
for antisymmetric `H` with `|H| ≤ M`, `|T_{n,1}H(u,v)| ≤ C n^{1-θ} M`
whenever `c_{uv} ≠ 0`. -/
theorem bridgeT_one_le {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hES : G.EdgeSmoothing θ) :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ (H : V → V → ℝ) (M : ℝ),
      (∀ a b, H b a = -H a b) → (∀ a b, |H a b| ≤ M) →
      ∀ u v, G.c u v ≠ 0 → |G.bridgeT n 1 H u v| ≤ C * (n : ℝ) ^ (1 - θ) * M := by
  obtain ⟨C, hC⟩ := hES
  have ha : 0 < 1 - θ := by linarith
  set C' := max C 0 with hC'
  have hC'0 : 0 ≤ C' := le_max_right _ _
  have hK0 : 0 ≤ 2 + C' / (1 - θ) := add_nonneg (by norm_num) (div_nonneg hC'0 ha.le)
  refine ⟨2 + C' / (1 - θ), fun n hn H M hH hM u v huv => ?_⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM u u)
  by_cases huv' : u = v
  · subst huv'
    rw [G.bridgeT_one_self n H hH, abs_zero]
    exact mul_nonneg (mul_nonneg hK0 (by positivity)) hM0
  have hadj : G.toSimpleGraph.Adj u v := ⟨huv', huv⟩
  have hFb : ∀ k a, |G.bridgeF n H v k a| ≤ M := by
    intro k a
    calc |G.bridgeF n H v k a|
        ≤ ∑ b ∈ G.reach (n - 1 - k) v, |(G.transN (n - 1 - k) v b : ℝ) * H a b| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ b ∈ G.reach (n - 1 - k) v, (G.transN (n - 1 - k) v b : ℝ) * M := by
          refine Finset.sum_le_sum fun b _ => ?_
          rw [abs_mul, abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left (hM a b) (by positivity)
      _ = M := by rw [← Finset.sum_mul, G.sum_reach_transN, one_mul]
  have hT : G.bridgeT n 1 H u v = ∑ k ∈ Finset.range n,
      (G.Pn k (G.bridgeF n H v k) u - G.Pn k (G.bridgeF n H v k) v) := by
    have h0 := G.bridgeT_one_self n H hH v
    rw [G.bridgeT_one_eq_Pn n H v v] at h0
    rw [Finset.sum_sub_distrib, h0, sub_zero, G.bridgeT_one_eq_Pn n H u v]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h0 : |G.Pn 0 (G.bridgeF (m + 1) H v 0) u - G.Pn 0 (G.bridgeF (m + 1) H v 0) v| ≤
      2 * M := by
    simp only [Pn]
    calc _ ≤ |G.bridgeF (m + 1) H v 0 u| + |G.bridgeF (m + 1) H v 0 v| :=
          abs_sub_le_abs_add_abs' _ _
      _ ≤ M + M := add_le_add (hFb 0 u) (hFb 0 v)
      _ = 2 * M := by ring
  have hk : ∀ k ∈ Finset.range m, |G.Pn (k + 1) (G.bridgeF (m + 1) H v (k + 1)) u -
      G.Pn (k + 1) (G.bridgeF (m + 1) H v (k + 1)) v| ≤ C' * ((k : ℝ) + 1) ^ (-θ) * M := by
    intro k _
    have h := hC (G.bridgeF (m + 1) H v (k + 1)) M (hFb (k + 1)) (k + 1) (by omega) u v hadj
    push_cast at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) hM0)
  rw [hT]
  exact abs_sum_le_of_bounds hθ0.le hθ1 hC'0 hM0 m
    (fun k => G.Pn k (G.bridgeF (m + 1) H v k) u - G.Pn k (G.bridgeF (m + 1) H v k) v) h0 hk

/-! ### Scale `s` versions of the bridge lemmas (for Theorem B, second part) -/

/-- `F_{k,v}(a) = ∑_b π_{(n-1-k)s}(v,b) H(a,b)`. -/
def bridgeFs (n s : ℕ) (H : V → V → ℝ) (v : V) (k : ℕ) (a : V) : ℝ :=
  ∑ b ∈ G.reach ((n - 1 - k) * s) v, (G.transN ((n - 1 - k) * s) v b : ℝ) * H a b

theorem bridgeT_eq_Pn_s (n s : ℕ) (H : V → V → ℝ) (u v : V) :
    G.bridgeT n s H u v = ∑ k ∈ Finset.range n, G.Pn (k * s) (G.bridgeFs n s H v k) u := by
  rw [bridgeT_eq_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Pn_eq_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [bridgeFs]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

theorem bridgeT_self_s (n s : ℕ) (H : V → V → ℝ) (hH : ∀ a b, H b a = -H a b) (v : V) :
    G.bridgeT n s H v v = 0 := by
  rw [bridgeT_eq_sum]
  set S : ℕ → ℝ := fun k => ∑ a ∈ G.reach (k * s) v, ∑ b ∈ G.reach ((n - 1 - k) * s) v,
    (G.transN (k * s) v a : ℝ) * G.transN ((n - 1 - k) * s) v b * H a b with hS
  have hneg : ∀ k ∈ Finset.range n, S (n - 1 - k) = -S k := by
    intro k hk
    have hk' : n - 1 - (n - 1 - k) = k := by
      have := Finset.mem_range.mp hk
      omega
    simp only [hS, hk']
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hH]
    ring
  have key : ∑ k ∈ Finset.range n, S k = -∑ k ∈ Finset.range n, S k :=
    calc ∑ k ∈ Finset.range n, S k = ∑ k ∈ Finset.range n, S (n - 1 - k) :=
          (Finset.sum_range_reflect S n).symm
      _ = ∑ k ∈ Finset.range n, -S k := Finset.sum_congr rfl hneg
      _ = -∑ k ∈ Finset.range n, S k := Finset.sum_neg_distrib _
  show ∑ k ∈ Finset.range n, S k = 0
  linarith

/-- [T1] `lem:Linfinity-bridge`: under (wBE(κ)), for antisymmetric `|H| ≤ M`,
`|T_{n,s}H(u,v)| ≤ C n^{1-κ/d_w} w_s(u,v) M`, `w_s(u,v) = 1 + (d(u,v)/s^{1/d_w})^κ`. -/
theorem bridgeT_wBE_le {dw κ : ℝ} (hdw : 2 ≤ dw) (hκ0 : 0 < κ) (hκ : κ < dw)
    (hwBE : G.WeakBE dw κ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n s : ℕ, 1 ≤ n → 1 ≤ s → ∀ (H : V → V → ℝ) (M : ℝ),
      (∀ a b, H b a = -H a b) → (∀ a b, |H a b| ≤ M) → ∀ u v,
        |G.bridgeT n s H u v| ≤
          C * (n : ℝ) ^ (1 - κ / dw) * ((1 + ((G.dist u v : ℝ) / (s : ℝ) ^ (1 / dw)) ^ κ) * M) := by
  obtain ⟨C, hC⟩ := hwBE
  have hdw0 : 0 < dw := by linarith
  set θ := κ / dw with hθ
  have hθ0 : 0 < θ := div_pos hκ0 hdw0
  have hθ1 : θ < 1 := (div_lt_one hdw0).mpr hκ
  have ha : 0 < 1 - θ := by linarith
  set C' := max C 0 with hC'
  have hC'0 : 0 ≤ C' := le_max_right _ _
  have hK0 : 0 ≤ 2 + C' / (1 - θ) := add_nonneg (by norm_num) (div_nonneg hC'0 ha.le)
  refine ⟨2 + C' / (1 - θ), hK0, fun n s hn hs H M hH hM u v => ?_⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM u u)
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  set y := (G.dist u v : ℝ) / (s : ℝ) ^ (1 / dw) with hy
  have hy0 : 0 ≤ y := by positivity
  set w := 1 + y ^ κ with hw
  have hw1 : 1 ≤ w := by have : 0 ≤ y ^ κ := by positivity
                         linarith
  have hwM0 : 0 ≤ w * M := by positivity
  have hFb : ∀ k a, |G.bridgeFs n s H v k a| ≤ M := by
    intro k a
    calc |G.bridgeFs n s H v k a|
        ≤ ∑ b ∈ G.reach ((n - 1 - k) * s) v, |(G.transN ((n - 1 - k) * s) v b : ℝ) * H a b| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ b ∈ G.reach ((n - 1 - k) * s) v, (G.transN ((n - 1 - k) * s) v b : ℝ) * M := by
          refine Finset.sum_le_sum fun b _ => ?_
          rw [abs_mul, abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left (hM a b) (by positivity)
      _ = M := by rw [← Finset.sum_mul, G.sum_reach_transN, one_mul]
  have hT : G.bridgeT n s H u v = ∑ k ∈ Finset.range n,
      (G.Pn (k * s) (G.bridgeFs n s H v k) u - G.Pn (k * s) (G.bridgeFs n s H v k) v) := by
    have h0 := G.bridgeT_self_s n s H hH v
    rw [G.bridgeT_eq_Pn_s n s H v v] at h0
    rw [Finset.sum_sub_distrib, h0, sub_zero, G.bridgeT_eq_Pn_s n s H u v]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h0 : |G.Pn (0 * s) (G.bridgeFs (m + 1) s H v 0) u -
      G.Pn (0 * s) (G.bridgeFs (m + 1) s H v 0) v| ≤ 2 * (w * M) := by
    simp only [zero_mul, Pn]
    calc _ ≤ |G.bridgeFs (m + 1) s H v 0 u| + |G.bridgeFs (m + 1) s H v 0 v| :=
          abs_sub_le_abs_add_abs' _ _
      _ ≤ M + M := add_le_add (hFb 0 u) (hFb 0 v)
      _ ≤ 2 * (w * M) := by nlinarith
  have hk : ∀ k ∈ Finset.range m, |G.Pn ((k + 1) * s) (G.bridgeFs (m + 1) s H v (k + 1)) u -
      G.Pn ((k + 1) * s) (G.bridgeFs (m + 1) s H v (k + 1)) v| ≤
        C' * ((k : ℝ) + 1) ^ (-θ) * (w * M) := by
    intro k _
    have hks : 1 ≤ (k + 1) * s := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have h := hC (G.bridgeFs (m + 1) s H v (k + 1)) M (hFb (k + 1)) ((k + 1) * s) hks u v
    refine h.trans ?_
    have hk0 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hmin : min 1 (((G.dist u v : ℝ) / (((k + 1) * s : ℕ) : ℝ) ^ (1 / dw)) ^ κ) ≤
        ((k : ℝ) + 1) ^ (-θ) * w := by
      refine (min_le_right _ _).trans ?_
      have e : ((G.dist u v : ℝ) / (((k + 1) * s : ℕ) : ℝ) ^ (1 / dw)) ^ κ =
          ((k : ℝ) + 1) ^ (-θ) * y ^ κ := by
        push_cast
        rw [Real.mul_rpow hk0.le hs0.le, div_mul_eq_div_div_swap,
          Real.div_rpow (by positivity) (by positivity), ← Real.rpow_mul hk0.le, ← hy,
          Real.rpow_neg hk0.le, hθ, show 1 / dw * κ = κ / dw by ring]
        ring
      rw [e]
      have : 0 ≤ ((k : ℝ) + 1) ^ (-θ) := by positivity
      nlinarith
    calc C * min 1 (((G.dist u v : ℝ) / (((k + 1) * s : ℕ) : ℝ) ^ (1 / dw)) ^ κ) * M
        ≤ C' * min 1 (((G.dist u v : ℝ) / (((k + 1) * s : ℕ) : ℝ) ^ (1 / dw)) ^ κ) * M :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
            (le_min zero_le_one (by positivity))) hM0
      _ ≤ C' * (((k : ℝ) + 1) ^ (-θ) * w) * M := by gcongr
      _ = C' * ((k : ℝ) + 1) ^ (-θ) * (w * M) := by ring
  rw [hT]
  have := abs_sum_le_of_bounds hθ0.le hθ1 hC'0 hwM0 m
    (fun k => G.Pn (k * s) (G.bridgeFs (m + 1) s H v k) u -
      G.Pn (k * s) (G.bridgeFs (m + 1) s H v k) v) h0 hk
  exact this

/-! ### Theorem B: bounds for `T_{n,1}` on finitely supported antisymmetric data -/

/-- `⋃_{a ∈ S} {x : d(a,x) ≤ N}` (as reachability within `N` steps). -/
def nbhd (N : ℕ) (S : Finset V) : Finset V := S.biUnion (G.reachUpTo N)

theorem mem_nbhd_of_reach {N j : ℕ} {S : Finset V} {a x : V} (ha : a ∈ S) (hj : j ≤ N)
    (hx : x ∈ G.reach j a) : x ∈ G.nbhd N S :=
  Finset.mem_biUnion.mpr ⟨a, ha, G.mem_reachUpTo hj hx⟩

theorem self_mem_nbhd (N : ℕ) {S : Finset V} {a : V} (ha : a ∈ S) : a ∈ G.nbhd N S :=
  Finset.mem_biUnion.mpr ⟨a, ha, G.self_mem_reachUpTo N a⟩

theorem exists_of_mem_nbhd {N : ℕ} {S : Finset V} {x : V} (hx : x ∈ G.nbhd N S) :
    ∃ a ∈ S, ∃ j ≤ N, x ∈ G.reach j a := by
  obtain ⟨a, ha, hx⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨j, hj, hx⟩ := Finset.mem_biUnion.mp hx
  exact ⟨a, ha, j, by have := Finset.mem_range.mp hj; omega, hx⟩

/-- `T_{n,1} J` vanishes off `nbhd n S × nbhd n S` when `J` is supported in `S × S`. -/
theorem bridgeT_one_eq_zero (n : ℕ) (S : Finset V) (J : V → V → ℝ)
    (hJ : ∀ a b, J a b ≠ 0 → a ∈ S ∧ b ∈ S) (u v : V)
    (huv : ¬ (u ∈ G.nbhd n S ∧ v ∈ G.nbhd n S)) : G.bridgeT n 1 J u v = 0 := by
  rw [bridgeT_one_eq]
  refine Finset.sum_eq_zero fun k hk => Finset.sum_eq_zero fun a _ =>
    Finset.sum_eq_zero fun b _ => ?_
  by_cases hab : J a b = 0
  · simp [hab]
  obtain ⟨haS, hbS⟩ := hJ a b hab
  by_cases h1 : G.transN k u a = 0
  · simp [h1]
  by_cases h2 : G.transN (n - 1 - k) v b = 0
  · simp [h2]
  exfalso
  have hk' := Finset.mem_range.mp hk
  exact huv ⟨G.mem_nbhd_of_reach haS (by omega : k ≤ n) (G.mem_reach_symm h1),
    G.mem_nbhd_of_reach hbS (by omega : n - 1 - k ≤ n) (G.mem_reach_symm h2)⟩

/-- `T_{n,s} J` vanishes off `nbhd (ns) S × nbhd (ns) S` when `J` is supported in `S × S`. -/
theorem bridgeT_eq_zero_s (n s : ℕ) (S : Finset V) (J : V → V → ℝ)
    (hJ : ∀ a b, J a b ≠ 0 → a ∈ S ∧ b ∈ S) (u v : V)
    (huv : ¬ (u ∈ G.nbhd (n * s) S ∧ v ∈ G.nbhd (n * s) S)) : G.bridgeT n s J u v = 0 := by
  rw [bridgeT_eq_sum]
  refine Finset.sum_eq_zero fun k hk => Finset.sum_eq_zero fun a _ =>
    Finset.sum_eq_zero fun b _ => ?_
  by_cases hab : J a b = 0
  · simp [hab]
  obtain ⟨haS, hbS⟩ := hJ a b hab
  by_cases h1 : G.transN (k * s) u a = 0
  · simp [h1]
  by_cases h2 : G.transN ((n - 1 - k) * s) v b = 0
  · simp [h2]
  exfalso
  have hk' := Finset.mem_range.mp hk
  exact huv ⟨G.mem_nbhd_of_reach haS (Nat.mul_le_mul_right s hk'.le) (G.mem_reach_symm h1),
    G.mem_nbhd_of_reach hbS (Nat.mul_le_mul_right s (by omega)) (G.mem_reach_symm h2)⟩

/-- [T2] `lem:L2-bridge` at `s = 1`, for antisymmetric `J` supported in `S × S`:
`‖T_{n,1} J‖²_{L²(ν_1)} ≤ n ‖J‖²_{L²(ν_n)}` (via the finite restriction to `nbhd (2n) S`). -/
theorem bridge_L2 (n : ℕ) (S : Finset V) (J : V → V → ℝ) (hJa : ∀ a b, J b a = -J a b)
    (hJ : ∀ a b, J a b ≠ 0 → a ∈ S ∧ b ∈ S) :
    ∑ u ∈ G.nbhd n S, ∑ v ∈ G.nbhd n S,
        (G.m u : ℝ) * G.transN 1 u v * G.bridgeT n 1 J u v ^ 2 ≤
      n * ∑ a ∈ S, ∑ b ∈ S, (G.m a : ℝ) * G.transN n a b * J a b ^ 2 := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : ∀ u v, G.bridgeT 0 1 J u v = 0 := fun u v => by simp [bridgeT]
    simp [h0]
  set R := G.nbhd n S with hR
  set D := G.nbhd (2 * n) S with hD
  have hRD : R ⊆ D := fun x hx => by
    obtain ⟨a, ha, j, hj, hx⟩ := G.exists_of_mem_nbhd hx
    exact G.mem_nbhd_of_reach ha (by omega) hx
  have hSR : S ⊆ R := fun a ha => G.self_mem_nbhd n ha
  have hgood : ∀ u : {x // x ∈ D}, (u : V) ∈ R → ∀ k ≤ n, ∀ b : {x // x ∈ D},
      (G.restrict D).transN k u b = G.transN k u b := by
    intro u hu k hk b
    refine G.restrict_transN_of_good D k u (fun i hi z hz y hy => ?_) b
    obtain ⟨a, ha, j, hj, hua⟩ := G.exists_of_mem_nbhd hu
    have h1 := G.mem_reach_add j i a u z hua hz
    have h2 := G.mem_reach_add (j + i) 1 a z y h1 (G.mem_reach_one_of_c_ne_zero hy)
    exact G.mem_nbhd_of_reach ha (by omega) h2
  have hsub : ∀ x : V, x ∈ R → ∀ k < n, G.reach (k * 1) x ⊆ D := by
    intro x hx k hk z hz
    obtain ⟨a, ha, j, hj, hxa⟩ := G.exists_of_mem_nbhd hx
    rw [mul_one] at hz
    exact G.mem_nbhd_of_reach ha (by omega) (G.mem_reach_add j k a x z hxa hz)
  have hTB : ∀ u v : {x // x ∈ D}, (u : V) ∈ R → (v : V) ∈ R →
      (G.restrict D).TB n (fun a b => J a b) u v = G.bridgeT n 1 J u v := by
    intro u v hu hv
    rw [G.bridgeT_eq_sum_of_subset n 1 J u v D (hsub u hu)
      (fun k hk => hsub v hv (n - 1 - k) (by omega))]
    unfold TB
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.mp hk
    simp only [mul_one]
    rw [← Finset.sum_coe_sort D]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_coe_sort D]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hgood u hu k hk'.le a, hgood v hv (n - 1 - k) (by omega) b]
  have key := (G.restrict D).bridge_L2_fin n (fun a b => J a b) (fun a b => hJa a b)
  have e : ∀ g : V → ℝ, ∑ u ∈ R, g u = ∑ u : {x // x ∈ D}, if (u : V) ∈ R then g u else 0 := by
    intro g
    rw [Finset.sum_coe_sort D (fun u => if u ∈ R then g u else 0), Finset.sum_ite_mem,
      Finset.inter_eq_right.mpr hRD]
  have hL : ∑ u ∈ R, ∑ v ∈ R, (G.m u : ℝ) * G.transN 1 u v * G.bridgeT n 1 J u v ^ 2 ≤
      ∑ u : {x // x ∈ D}, ∑ v : {x // x ∈ D}, ((G.restrict D).m u : ℝ) *
        (G.restrict D).transN 1 u v * (G.restrict D).TB n (fun a b => J a b) u v ^ 2 := by
    rw [e]
    refine Finset.sum_le_sum fun u _ => ?_
    split_ifs with hu
    · rw [e]
      refine Finset.sum_le_sum fun v _ => ?_
      split_ifs with hv
      · rw [hTB u v hu hv, G.restrict_m, hgood u hu 1 hn v]
      · positivity
    · exact Finset.sum_nonneg fun v _ => by positivity
  have e2 : ∀ g : V → V → ℝ, ∑ a : {x // x ∈ D}, ∑ b : {x // x ∈ D}, g a b =
      ∑ a ∈ D, ∑ b ∈ D, g a b := by
    intro g
    rw [← Finset.sum_coe_sort D (fun a => ∑ b ∈ D, g a b)]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_coe_sort D (g a)
  have hSD : S ⊆ D := hSR.trans hRD
  have hRr : ∑ a : {x // x ∈ D}, ∑ b : {x // x ∈ D}, ((G.restrict D).m a : ℝ) *
      (G.restrict D).transN n a b * J a b ^ 2 =
      ∑ a ∈ S, ∑ b ∈ S, (G.m a : ℝ) * G.transN n a b * J a b ^ 2 := by
    have hterm : ∀ a b : {x // x ∈ D}, ((G.restrict D).m a : ℝ) * (G.restrict D).transN n a b *
        J a b ^ 2 = (G.m a : ℝ) * G.transN n a b * J a b ^ 2 := by
      intro a b
      by_cases hab : J a b = 0
      · simp [hab]
      · rw [G.restrict_m, hgood a (hSR (hJ a b hab).1) n le_rfl b]
    rw [Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hterm a b,
      e2 (fun a b => (G.m a : ℝ) * G.transN n a b * J a b ^ 2)]
    have hz : ∀ a b, ¬ (a ∈ S ∧ b ∈ S) → (G.m a : ℝ) * G.transN n a b * J a b ^ 2 = 0 := by
      intro a b hab
      have : J a b = 0 := by
        by_contra h
        exact hab (hJ a b h)
      simp [this]
    symm
    calc ∑ a ∈ S, ∑ b ∈ S, (G.m a : ℝ) * G.transN n a b * J a b ^ 2
        = ∑ a ∈ S, ∑ b ∈ D, (G.m a : ℝ) * G.transN n a b * J a b ^ 2 :=
          Finset.sum_congr rfl fun a ha => Finset.sum_subset hSD fun b _ hb =>
            hz a b fun h => hb h.2
      _ = ∑ a ∈ D, ∑ b ∈ D, (G.m a : ℝ) * G.transN n a b * J a b ^ 2 :=
          Finset.sum_subset hSD fun a _ ha => Finset.sum_eq_zero fun b _ =>
            hz a b fun h => ha h.1
  exact (hL.trans key).trans_eq (congrArg (fun t => (n : ℝ) * t) hRr)

/-- [T2] `lem:L2-bridge` at scale `s`, for antisymmetric `J` supported in `S × S`:
`‖T_{n,s} J‖²_{L²(ν_s)} ≤ n ‖J‖²_{L²(ν_{ns})}` (finite restriction + `s`-step graph). -/
theorem bridge_L2_s (n s : ℕ) (S : Finset V) (J : V → V → ℝ) (hJa : ∀ a b, J b a = -J a b)
    (hJ : ∀ a b, J a b ≠ 0 → a ∈ S ∧ b ∈ S) :
    ∑ u ∈ G.nbhd (n * s) S, ∑ v ∈ G.nbhd (n * s) S,
        (G.m u : ℝ) * G.transN s u v * G.bridgeT n s J u v ^ 2 ≤
      n * ∑ a ∈ S, ∑ b ∈ S, (G.m a : ℝ) * G.transN (n * s) a b * J a b ^ 2 := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : ∀ u v, G.bridgeT 0 s J u v = 0 := fun u v => by simp [bridgeT]
    simp [h0]
  set R := G.nbhd (n * s) S with hR
  set D := G.nbhd (2 * (n * s)) S with hD
  have hRD : R ⊆ D := fun x hx => by
    obtain ⟨a, ha, j, hj, hx⟩ := G.exists_of_mem_nbhd hx
    exact G.mem_nbhd_of_reach ha (by omega) hx
  have hSR : S ⊆ R := fun a ha => G.self_mem_nbhd (n * s) ha
  have hgood : ∀ u : {x // x ∈ D}, (u : V) ∈ R → ∀ k ≤ n * s, ∀ b : {x // x ∈ D},
      (G.restrict D).transN k u b = G.transN k u b := by
    intro u hu k hk b
    refine G.restrict_transN_of_good D k u (fun i hi z hz y hy => ?_) b
    obtain ⟨a, ha, j, hj, hua⟩ := G.exists_of_mem_nbhd hu
    have h1 := G.mem_reach_add j i a u z hua hz
    have h2 := G.mem_reach_add (j + i) 1 a z y h1 (G.mem_reach_one_of_c_ne_zero hy)
    exact G.mem_nbhd_of_reach ha (by omega) h2
  have hsub : ∀ x : V, x ∈ R → ∀ k < n, G.reach (k * s) x ⊆ D := by
    intro x hx k hk z hz
    obtain ⟨a, ha, j, hj, hxa⟩ := G.exists_of_mem_nbhd hx
    have hks : k * s ≤ n * s := Nat.mul_le_mul_right s hk.le
    exact G.mem_nbhd_of_reach ha (by omega) (G.mem_reach_add j (k * s) a x z hxa hz)
  have hTB : ∀ u v : {x // x ∈ D}, (u : V) ∈ R → (v : V) ∈ R →
      ((G.restrict D).powGraph s).TB n (fun a b => J a b) u v = G.bridgeT n s J u v := by
    intro u v hu hv
    rw [G.bridgeT_eq_sum_of_subset n s J u v D (hsub u hu)
      (fun k hk => hsub v hv (n - 1 - k) (by omega))]
    unfold TB
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.mp hk
    simp only [powGraph_transN]
    rw [← Finset.sum_coe_sort D]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_coe_sort D]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hgood u hu (k * s) (Nat.mul_le_mul_right s hk'.le) a,
      hgood v hv ((n - 1 - k) * s) (Nat.mul_le_mul_right s (by omega)) b]
  have key := ((G.restrict D).powGraph s).bridge_L2_fin n (fun a b => J a b) (fun a b => hJa a b)
  have e : ∀ g : V → ℝ, ∑ u ∈ R, g u = ∑ u : {x // x ∈ D}, if (u : V) ∈ R then g u else 0 := by
    intro g
    rw [Finset.sum_coe_sort D (fun u => if u ∈ R then g u else 0), Finset.sum_ite_mem,
      Finset.inter_eq_right.mpr hRD]
  have hL : ∑ u ∈ R, ∑ v ∈ R, (G.m u : ℝ) * G.transN s u v * G.bridgeT n s J u v ^ 2 ≤
      ∑ u : {x // x ∈ D}, ∑ v : {x // x ∈ D}, (((G.restrict D).powGraph s).m u : ℝ) *
        ((G.restrict D).powGraph s).transN 1 u v *
          ((G.restrict D).powGraph s).TB n (fun a b => J a b) u v ^ 2 := by
    rw [e]
    refine Finset.sum_le_sum fun u _ => ?_
    split_ifs with hu
    · rw [e]
      refine Finset.sum_le_sum fun v _ => ?_
      split_ifs with hv
      · rw [hTB u v hu hv, powGraph_m, powGraph_transN, one_mul, G.restrict_m,
          hgood u hu s (Nat.le_mul_of_pos_left s hn) v]
      · positivity
    · exact Finset.sum_nonneg fun v _ => by positivity
  have e2 : ∀ g : V → V → ℝ, ∑ a : {x // x ∈ D}, ∑ b : {x // x ∈ D}, g a b =
      ∑ a ∈ D, ∑ b ∈ D, g a b := by
    intro g
    rw [← Finset.sum_coe_sort D (fun a => ∑ b ∈ D, g a b)]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_coe_sort D (g a)
  have hSD : S ⊆ D := hSR.trans hRD
  have hRr : ∑ a : {x // x ∈ D}, ∑ b : {x // x ∈ D}, (((G.restrict D).powGraph s).m a : ℝ) *
      ((G.restrict D).powGraph s).transN n a b * J a b ^ 2 =
      ∑ a ∈ S, ∑ b ∈ S, (G.m a : ℝ) * G.transN (n * s) a b * J a b ^ 2 := by
    have hterm : ∀ a b : {x // x ∈ D}, (((G.restrict D).powGraph s).m a : ℝ) *
        ((G.restrict D).powGraph s).transN n a b *
        J a b ^ 2 = (G.m a : ℝ) * G.transN (n * s) a b * J a b ^ 2 := by
      intro a b
      by_cases hab : J a b = 0
      · simp [hab]
      · rw [powGraph_m, powGraph_transN, G.restrict_m, hgood a (hSR (hJ a b hab).1) (n * s) le_rfl b]
    rw [Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hterm a b,
      e2 (fun a b => (G.m a : ℝ) * G.transN (n * s) a b * J a b ^ 2)]
    have hz : ∀ a b, ¬ (a ∈ S ∧ b ∈ S) → (G.m a : ℝ) * G.transN (n * s) a b * J a b ^ 2 = 0 := by
      intro a b hab
      have : J a b = 0 := by
        by_contra h
        exact hab (hJ a b h)
      simp [this]
    symm
    calc ∑ a ∈ S, ∑ b ∈ S, (G.m a : ℝ) * G.transN (n * s) a b * J a b ^ 2
        = ∑ a ∈ S, ∑ b ∈ D, (G.m a : ℝ) * G.transN (n * s) a b * J a b ^ 2 :=
          Finset.sum_congr rfl fun a ha => Finset.sum_subset hSD fun b _ hb =>
            hz a b fun h => hb h.2
      _ = ∑ a ∈ D, ∑ b ∈ D, (G.m a : ℝ) * G.transN (n * s) a b * J a b ^ 2 :=
          Finset.sum_subset hSD fun a _ ha => Finset.sum_eq_zero fun b _ =>
            hz a b fun h => ha h.1
  exact (hL.trans key).trans_eq (congrArg (fun t => (n : ℝ) * t) hRr)

/-- [T1] `lem:bridge-identity` for an arbitrary `f : V → ℝ` (in particular `f ∈ ℓ^p`) and
finitely supported `H`: both sides are then finite sums (`T_{n,s}H` vanishes off
`nbhd (ns) S`), and the identity reduces to the finitely supported case. -/
theorem bridge_identity_of_supp (n s : ℕ) (f : V → ℝ) (S : Finset V) (H : V → V → ℝ)
    (hH : ∀ a b, H a b ≠ 0 → a ∈ S ∧ b ∈ S) :
    ∑' a, ∑' b, (f a - f b) * H a b * G.nu (n * s) a b =
      ∑' u, ∑' v, (f u - f v) * G.bridgeT n s H u v * G.nu s u v := by
  classical
  set R := G.nbhd (n * s) S with hR
  obtain ⟨g, hg⟩ : ∃ g : V → ℝ, ∀ x, g x = if x ∈ R then f x else 0 := ⟨_, fun _ => rfl⟩
  have hgR : ∀ x ∈ R, g x = f x := fun x hx => by rw [hg, if_pos hx]
  have hsupp : (Function.support g).Finite := by
    refine (R.finite_toSet).subset fun x hx => ?_
    by_contra h
    have h' : x ∉ R := fun h'' => h (Finset.mem_coe.mpr h'')
    exact hx (by rw [hg, if_neg h'])
  have hL : ∑' a, ∑' b, (f a - f b) * H a b * G.nu (n * s) a b =
      ∑' a, ∑' b, (g a - g b) * H a b * G.nu (n * s) a b :=
    tsum_congr fun a => tsum_congr fun b => by
      by_cases hab : H a b = 0
      · simp [hab]
      · obtain ⟨ha, hb⟩ := hH a b hab
        rw [hgR a (G.self_mem_nbhd (n * s) ha), hgR b (G.self_mem_nbhd (n * s) hb)]
  have hRr : ∑' u, ∑' v, (f u - f v) * G.bridgeT n s H u v * G.nu s u v =
      ∑' u, ∑' v, (g u - g v) * G.bridgeT n s H u v * G.nu s u v :=
    tsum_congr fun u => tsum_congr fun v => by
      by_cases huv : G.bridgeT n s H u v = 0
      · simp [huv]
      · have hm : u ∈ R ∧ v ∈ R := by
          by_contra h
          exact huv (G.bridgeT_eq_zero_s n s S H hH u v h)
        rw [hgR u hm.1, hgR v hm.2]
  rw [hL, hRr]
  exact G.bridge_identity n s g hsupp H

/-- [T2] `lem:L2-bridge` at scale `s` with the full sums over `V × V`
(`J` antisymmetric and finitely supported):
`∑_{u,v} m(u) π_s(u,v) T_{n,s}J(u,v)² ≤ n ∑_{a,b} m(a) π_{ns}(a,b) J(a,b)²`. -/
theorem bridge_L2_s_tsum (n s : ℕ) (S : Finset V) (J : V → V → ℝ)
    (hJa : ∀ a b, J b a = -J a b) (hJ : ∀ a b, J a b ≠ 0 → a ∈ S ∧ b ∈ S) :
    ∑' u, ∑' v, (G.m u : ℝ) * G.transN s u v * G.bridgeT n s J u v ^ 2 ≤
      n * ∑' a, ∑' b, (G.m a : ℝ) * G.transN (n * s) a b * J a b ^ 2 := by
  have hT := G.bridgeT_eq_zero_s n s S J hJ
  have hJ0 : ∀ a b, ¬ (a ∈ S ∧ b ∈ S) → J a b = 0 := fun a b h => by
    by_contra h'
    exact h (hJ a b h')
  have hL : ∑' u, ∑' v, (G.m u : ℝ) * G.transN s u v * G.bridgeT n s J u v ^ 2 =
      ∑ u ∈ G.nbhd (n * s) S, ∑ v ∈ G.nbhd (n * s) S,
        (G.m u : ℝ) * G.transN s u v * G.bridgeT n s J u v ^ 2 := by
    rw [tsum_eq_sum (s := G.nbhd (n * s) S) ?_]
    · refine Finset.sum_congr rfl fun u _ => ?_
      rw [tsum_eq_sum (s := G.nbhd (n * s) S) ?_]
      intro v hv
      rw [hT u v (fun h => hv h.2)]
      ring
    · intro u hu
      have h0 : ∀ v, (G.m u : ℝ) * G.transN s u v * G.bridgeT n s J u v ^ 2 = 0 := fun v => by
        rw [hT u v (fun h => hu h.1)]
        ring
      simp [h0]
  have hR : ∑' a, ∑' b, (G.m a : ℝ) * G.transN (n * s) a b * J a b ^ 2 =
      ∑ a ∈ S, ∑ b ∈ S, (G.m a : ℝ) * G.transN (n * s) a b * J a b ^ 2 := by
    rw [tsum_eq_sum (s := S) ?_]
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [tsum_eq_sum (s := S) ?_]
      intro b hb
      rw [hJ0 a b (fun h => hb h.2)]
      ring
    · intro a ha
      have h0 : ∀ b, (G.m a : ℝ) * G.transN (n * s) a b * J a b ^ 2 = 0 := fun b => by
        rw [hJ0 a b (fun h => ha h.1)]
        ring
      simp [h0]
  rw [hL, hR]
  exact G.bridge_L2_s n s S J hJa hJ

/-- [T3] `bp:interpolation`: Riesz–Thorin between `L²` and `L^∞` for real linear maps between
finite weighted spaces (weights `≥ 0`), with constant `2`. This follows from the complex
Riesz–Thorin theorem (e.g. Grafakos, *Classical Fourier Analysis*, Thm. 1.3.4) applied to the
complexification of `T`, whose `L²` norm is at most `A` and whose `L^∞` norm is at most `2B`. -/
def RieszThorinHyp : Prop :=
  ∀ (X Y : Type) [Fintype X] [Fintype Y] (μ : X → ℝ) (ν : Y → ℝ), (∀ x, 0 ≤ μ x) →
    (∀ y, 0 ≤ ν y) → ∀ (T : (X → ℝ) →ₗ[ℝ] (Y → ℝ)) (A B : ℝ), 0 ≤ A → 0 ≤ B →
      (∀ h, ∑ y, T h y ^ 2 * ν y ≤ A ^ 2 * ∑ x, h x ^ 2 * μ x) →
      (∀ h M, 0 ≤ M → (∀ x, |h x| ≤ M) → ∀ y, 0 < ν y → |T h y| ≤ B * M) →
      ∀ q : ℝ, 2 ≤ q → ∀ h, (∑ y, |T h y| ^ q * ν y) ^ (1 / q) ≤
        2 * A ^ (2 / q) * B ^ (1 - 2 / q) * (∑ x, |h x| ^ q * μ x) ^ (1 / q)

theorem bridgeT_add (n s : ℕ) (H₁ H₂ : V → V → ℝ) (u v : V) :
    G.bridgeT n s (fun a b => H₁ a b + H₂ a b) u v =
      G.bridgeT n s H₁ u v + G.bridgeT n s H₂ u v := by
  simp only [bridgeT_eq_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b _ => by ring

theorem bridgeT_smul (n s : ℕ) (c : ℝ) (H : V → V → ℝ) (u v : V) :
    G.bridgeT n s (fun a b => c * H a b) u v = c * G.bridgeT n s H u v := by
  simp only [bridgeT_eq_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b _ => by ring

/-- [T2] `lem:weighted-interpolation` at `s = 1` (unweighted form used for Theorem B):
`L^q(ν_n) → L^q(ν_1)` bound for `T_{n,1}` on antisymmetric data, `2 ≤ q < ∞`, by interpolating
`bridge_L2` and `bridgeT_one_le`. -/
theorem bridge_Lq {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hES : G.EdgeSmoothing θ)
    (hRT : RieszThorinHyp) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ∀ (S : Finset V) (J : V → V → ℝ),
      (∀ a b, J b a = -J a b) → (∀ a b, J a b ≠ 0 → a ∈ S ∧ b ∈ S) → ∀ q : ℝ, 2 ≤ q →
      (∑ u ∈ G.nbhd n S, ∑ v ∈ G.nbhd n S,
          |G.bridgeT n 1 J u v| ^ q * ((G.m u : ℝ) * G.transN 1 u v)) ^ (1 / q) ≤
        2 * Real.sqrt n ^ (2 / q) * (C * (n : ℝ) ^ (1 - θ)) ^ (1 - 2 / q) *
          (∑ a ∈ S, ∑ b ∈ S, |J a b| ^ q * ((G.m a : ℝ) * G.transN n a b)) ^ (1 / q) := by
  classical
  obtain ⟨C₀, hC₀⟩ := G.bridgeT_one_le hθ0 hθ1 hES
  refine ⟨max C₀ 0, le_max_right _ _, fun n hn S J hJa hJ q hq => ?_⟩
  set R := G.nbhd n S with hR
  set ext : ({p : V × V // p ∈ S ×ˢ S} → ℝ) → V → V → ℝ := fun h a b =>
    if hab : (a, b) ∈ S ×ˢ S then h ⟨(a, b), hab⟩ else 0 with hext_def
  set A : ({p : V × V // p ∈ S ×ˢ S} → ℝ) → V → V → ℝ := fun h a b =>
    (ext h a b - ext h b a) / 2 with hA_def
  have hA_anti : ∀ h a b, A h b a = -A h a b := fun h a b => by
    simp only [hA_def]
    ring
  have hA_supp : ∀ h a b, A h a b ≠ 0 → a ∈ S ∧ b ∈ S := by
    intro h a b hne
    by_contra hn
    have h1 : (a, b) ∉ S ×ˢ S := fun hm => hn (Finset.mem_product.mp hm)
    have h2 : (b, a) ∉ S ×ˢ S := fun hm => hn (Finset.mem_product.mp hm).symm
    apply hne
    simp only [hA_def, hext_def, dif_neg h1, dif_neg h2]
    ring
  have hA_add : ∀ h₁ h₂, A (h₁ + h₂) = fun a b => A h₁ a b + A h₂ a b := by
    intro h₁ h₂
    funext a b
    simp only [hA_def, hext_def]
    split_ifs <;> (try simp only [Pi.add_apply]) <;> ring
  have hA_smul : ∀ (c : ℝ) h, A (c • h) = fun a b => c * A h a b := by
    intro c h
    funext a b
    simp only [hA_def, hext_def]
    split_ifs <;> (try simp only [Pi.smul_apply, smul_eq_mul]) <;> ring
  let T : ({p : V × V // p ∈ S ×ˢ S} → ℝ) →ₗ[ℝ] ({p : V × V // p ∈ R ×ˢ R} → ℝ) :=
    { toFun := fun h y => G.bridgeT n 1 (A h) y.1.1 y.1.2
      map_add' := fun h₁ h₂ => by
        funext y
        simp only [Pi.add_apply, hA_add, G.bridgeT_add]
      map_smul' := fun c h => by
        funext y
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, hA_smul, G.bridgeT_smul] }
  have hT : ∀ h y, T h y = G.bridgeT n 1 (A h) y.1.1 y.1.2 := fun _ _ => rfl
  have sumX : ∀ F : V → V → ℝ, ∑ x : {p : V × V // p ∈ S ×ˢ S}, F x.1.1 x.1.2 =
      ∑ a ∈ S, ∑ b ∈ S, F a b := by
    intro F
    rw [Finset.sum_coe_sort (S ×ˢ S) (fun p => F p.1 p.2), Finset.sum_product]
  have sumY : ∀ F : V → V → ℝ, ∑ y : {p : V × V // p ∈ R ×ˢ R}, F y.1.1 y.1.2 =
      ∑ u ∈ R, ∑ v ∈ R, F u v := by
    intro F
    rw [Finset.sum_coe_sort (R ×ˢ R) (fun p => F p.1 p.2), Finset.sum_product]
  set μ : {p : V × V // p ∈ S ×ˢ S} → ℝ := fun x => (G.m x.1.1 : ℝ) * G.transN n x.1.1 x.1.2
    with hμ_def
  set ν : {p : V × V // p ∈ R ×ˢ R} → ℝ := fun y => (G.m y.1.1 : ℝ) * G.transN 1 y.1.1 y.1.2
    with hν_def
  have hμ : ∀ x, 0 ≤ μ x := fun x => by simp only [hμ_def]; positivity
  have hν : ∀ y, 0 ≤ ν y := fun y => by simp only [hν_def]; positivity
  have hextX : ∀ (h : {p : V × V // p ∈ S ×ˢ S} → ℝ) (x : {p : V × V // p ∈ S ×ˢ S}),
      ext h x.1.1 x.1.2 = h x := by
    intro h x
    simp only [hext_def]
    rw [dif_pos (by simp only [Prod.mk.eta]; exact x.2)]
  have hsymm : ∀ a b, (G.m a : ℝ) * G.transN n a b = (G.m b : ℝ) * G.transN n b a :=
    fun a b => G.m_mul_transN_real n a b
  have hL2 : ∀ h, ∑ y, T h y ^ 2 * ν y ≤ Real.sqrt n ^ 2 * ∑ x, h x ^ 2 * μ x := by
    intro h
    have hb := G.bridge_L2 n S (A h) (hA_anti h) (hA_supp h)
    have e1 : ∑ y, T h y ^ 2 * ν y = ∑ u ∈ R, ∑ v ∈ R,
        (G.m u : ℝ) * G.transN 1 u v * G.bridgeT n 1 (A h) u v ^ 2 := by
      rw [← sumY]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [hT]
      simp only [hν_def]
      ring
    have e2 : ∑ x, h x ^ 2 * μ x = ∑ a ∈ S, ∑ b ∈ S,
        (G.m a : ℝ) * G.transN n a b * ext h a b ^ 2 := by
      rw [← sumX]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hextX]
      simp only [hμ_def]
      ring
    have e3 : ∑ a ∈ S, ∑ b ∈ S, (G.m a : ℝ) * G.transN n a b * A h a b ^ 2 ≤
        ∑ a ∈ S, ∑ b ∈ S, (G.m a : ℝ) * G.transN n a b * ext h a b ^ 2 := by
      have hY : ∑ a ∈ S, ∑ b ∈ S, (G.m a : ℝ) * G.transN n a b * ext h b a ^ 2 =
          ∑ a ∈ S, ∑ b ∈ S, (G.m a : ℝ) * G.transN n a b * ext h a b ^ 2 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hsymm]
      have hpt : ∑ a ∈ S, ∑ b ∈ S, (G.m a : ℝ) * G.transN n a b * A h a b ^ 2 ≤
          ∑ a ∈ S, ∑ b ∈ S, ((G.m a : ℝ) * G.transN n a b * ext h a b ^ 2 / 2 +
            (G.m a : ℝ) * G.transN n a b * ext h b a ^ 2 / 2) := by
        refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
        have h0 : 0 ≤ (G.m a : ℝ) * G.transN n a b := by positivity
        simp only [hA_def]
        nlinarith [mul_nonneg h0 (sq_nonneg (ext h a b + ext h b a))]
      simp only [Finset.sum_add_distrib, ← Finset.sum_div] at hpt
      rw [hY] at hpt
      linarith
    rw [e1, e2, Real.sq_sqrt (Nat.cast_nonneg n)]
    exact hb.trans (mul_le_mul_of_nonneg_left e3 (Nat.cast_nonneg n))
  have hLinf : ∀ h M, 0 ≤ M → (∀ x, |h x| ≤ M) → ∀ y, 0 < ν y →
      |T h y| ≤ (max C₀ 0 * (n : ℝ) ^ (1 - θ)) * M := by
    intro h M hM hhM y hy
    rw [hT]
    have hext : ∀ a b, |ext h a b| ≤ M := by
      intro a b
      simp only [hext_def]
      split_ifs
      · exact hhM _
      · simpa using hM
    have hAb : ∀ a b, |A h a b| ≤ M := by
      intro a b
      simp only [hA_def]
      rw [abs_div, abs_two]
      have := abs_sub (ext h a b) (ext h b a)
      have := hext a b
      have := hext b a
      linarith
    have hc : G.c y.1.1 y.1.2 ≠ 0 := by
      intro hc0
      have h0 : G.transN 1 y.1.1 y.1.2 = 0 := by
        rw [transN_one]
        simp [trans, hc0]
      simp only [hν_def, h0] at hy
      simp at hy
    calc |G.bridgeT n 1 (A h) y.1.1 y.1.2| ≤ C₀ * (n : ℝ) ^ (1 - θ) * M :=
          hC₀ n hn (A h) M (hA_anti h) hAb y.1.1 y.1.2 hc
      _ ≤ max C₀ 0 * (n : ℝ) ^ (1 - θ) * M :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) hM
  have hmain := hRT _ _ μ ν hμ hν T (Real.sqrt n) (max C₀ 0 * (n : ℝ) ^ (1 - θ))
    (Real.sqrt_nonneg _) (mul_nonneg (le_max_right _ _) (by positivity)) hL2 hLinf q hq
    (fun x => J x.1.1 x.1.2)
  have hAJ : A (fun x => J x.1.1 x.1.2) = J := by
    funext a b
    simp only [hA_def, hext_def]
    by_cases h1 : (a, b) ∈ S ×ˢ S
    · have h2 : (b, a) ∈ S ×ˢ S :=
        Finset.mem_product.mpr ⟨(Finset.mem_product.mp h1).2, (Finset.mem_product.mp h1).1⟩
      rw [dif_pos h1, dif_pos h2, hJa]
      ring
    · have h2 : (b, a) ∉ S ×ˢ S := fun hm =>
        h1 (Finset.mem_product.mpr ⟨(Finset.mem_product.mp hm).2, (Finset.mem_product.mp hm).1⟩)
      have hz : J a b = 0 := by
        by_contra hne
        exact h1 (Finset.mem_product.mpr (hJ a b hne))
      rw [dif_neg h1, dif_neg h2, hz]
      ring
  have eL : ∑ y, |T (fun x => J x.1.1 x.1.2) y| ^ q * ν y = ∑ u ∈ R, ∑ v ∈ R,
      |G.bridgeT n 1 J u v| ^ q * ((G.m u : ℝ) * G.transN 1 u v) := by
    rw [← sumY]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hT, hAJ]
  have eR : ∑ x : {p : V × V // p ∈ S ×ˢ S}, |J x.1.1 x.1.2| ^ q * μ x =
      ∑ a ∈ S, ∑ b ∈ S, |J a b| ^ q * ((G.m a : ℝ) * G.transN n a b) := by
    rw [← sumX]
  rw [eL, eR] at hmain
  exact hmain

/-! ### Theorem B: the duality argument -/

theorem NH_term_eq {p : ℝ} (hp : 0 < p) (j : ℕ) (f : V → ℝ) (a b : V) :
    ENNReal.ofReal (|f a - f b| ^ p * ((G.m a : ℝ) * G.transN j a b)) =
      ENNReal.ofReal |f a - f b| ^ p * (G.heatK j a b * (G.m a : ℝ≥0∞) * (G.m b : ℝ≥0∞)) := by
  rw [G.heatK_mul_m_mul_m, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
  congr 1
  rw [show ((G.m a : ℝ) * G.transN j a b) = ((G.transN j a b * G.m a : ℝ≥0) : ℝ) by
    push_cast; ring, ENNReal.ofReal_coe_nnreal, ENNReal.coe_mul]

theorem sum_le_NH_rpow {p : ℝ} (hp : 0 < p) (j : ℕ) (f : V → ℝ) (T : Finset V) :
    ENNReal.ofReal (∑ a ∈ T, ∑ b ∈ T, |f a - f b| ^ p * ((G.m a : ℝ) * G.transN j a b)) ≤
      G.NH p j f ^ p := by
  rw [G.NH_rpow_eq hp, ENNReal.ofReal_sum_of_nonneg
    (fun a _ => Finset.sum_nonneg fun b _ => by positivity)]
  calc ∑ a ∈ T, ENNReal.ofReal (∑ b ∈ T, |f a - f b| ^ p * ((G.m a : ℝ) * G.transN j a b))
      = ∑ a ∈ T, ∑ b ∈ T, ENNReal.ofReal |f a - f b| ^ p *
          (G.heatK j a b * (G.m a : ℝ≥0∞) * (G.m b : ℝ≥0∞)) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [ENNReal.ofReal_sum_of_nonneg (fun b _ => by positivity)]
        exact Finset.sum_congr rfl fun b _ => G.NH_term_eq hp j f a b
    _ ≤ ∑ a ∈ T, ∑' b, ENNReal.ofReal |f a - f b| ^ p *
          (G.heatK j a b * (G.m a : ℝ≥0∞) * (G.m b : ℝ≥0∞)) :=
        Finset.sum_le_sum fun a _ => ENNReal.sum_le_tsum _
    _ ≤ _ := ENNReal.sum_le_tsum _

theorem NH_rpow_eq_sum {p : ℝ} (hp : 0 < p) (j : ℕ) (f : V → ℝ) (T : Finset V)
    (hT : ∀ a b, f a ≠ f b → G.transN j a b ≠ 0 → a ∈ T ∧ b ∈ T) :
    G.NH p j f ^ p =
      ENNReal.ofReal (∑ a ∈ T, ∑ b ∈ T, |f a - f b| ^ p * ((G.m a : ℝ) * G.transN j a b)) := by
  have hz : ∀ a b, ¬ (a ∈ T ∧ b ∈ T) → ENNReal.ofReal |f a - f b| ^ p *
      (G.heatK j a b * (G.m a : ℝ≥0∞) * (G.m b : ℝ≥0∞)) = 0 := by
    intro a b h
    by_cases hf : f a = f b
    · simp [hf, ENNReal.zero_rpow_of_pos hp]
    · have ht : G.transN j a b = 0 := by
        by_contra h'
        exact h (hT a b hf h')
      rw [G.heatK_mul_m_mul_m]
      simp [ht]
  rw [G.NH_rpow_eq hp, ENNReal.ofReal_sum_of_nonneg
    (fun a _ => Finset.sum_nonneg fun b _ => by positivity)]
  rw [tsum_eq_sum (s := T) (fun a ha => ENNReal.tsum_eq_zero.mpr fun b => hz a b fun h => ha h.1)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [tsum_eq_sum (s := T) (fun b hb => hz a b fun h => hb h.2),
    ENNReal.ofReal_sum_of_nonneg (fun b _ => by positivity)]
  exact Finset.sum_congr rfl fun b _ => (G.NH_term_eq hp j f a b).symm

/-- The test function of the duality argument: `Df |Df|^{p-2}` on `S × S`. -/
def dualJ (f : V → ℝ) (p : ℝ) (S : Finset V) (a b : V) : ℝ :=
  if a ∈ S ∧ b ∈ S then (f a - f b) * |f a - f b| ^ (p - 2) else 0

theorem dualJ_anti (f : V → ℝ) (p : ℝ) (S : Finset V) (a b : V) :
    dualJ f p S b a = -dualJ f p S a b := by
  unfold dualJ
  by_cases h : a ∈ S ∧ b ∈ S
  · rw [if_pos h, if_pos h.symm, abs_sub_comm]
    ring
  · rw [if_neg h, if_neg (fun h' => h h'.symm)]
    ring

theorem dualJ_supp (f : V → ℝ) (p : ℝ) (S : Finset V) (a b : V) (h : dualJ f p S a b ≠ 0) :
    a ∈ S ∧ b ∈ S := by
  by_contra hc
  unfold dualJ at h
  rw [if_neg hc] at h
  exact h rfl

theorem mul_dualJ {p : ℝ} (hp : 0 < p) (x : ℝ) : x * (x * |x| ^ (p - 2)) = |x| ^ p := by
  by_cases h0 : x = 0
  · rw [h0, abs_zero, Real.zero_rpow hp.ne']
    ring
  · have hpos : 0 < |x| := abs_pos.mpr h0
    rw [← mul_assoc, ← sq, ← sq_abs, ← Real.rpow_two, ← Real.rpow_add hpos]
    congr 1
    ring

theorem abs_dualJ_rpow {p : ℝ} (hp : 1 < p) (x : ℝ) :
    |x * |x| ^ (p - 2)| ^ (p / (p - 1)) = |x| ^ p := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < p / (p - 1) := div_pos hp0 (by linarith)
  by_cases h0 : x = 0
  · rw [h0, abs_zero, zero_mul, abs_zero, Real.zero_rpow hq0.ne', Real.zero_rpow hp0.ne']
  · have hpos : 0 < |x| := abs_pos.mpr h0
    have e : |x| ^ (p - 1) = |x| * |x| ^ (p - 2) := by
      rw [show p - 1 = 1 + (p - 2) by ring, Real.rpow_add hpos, Real.rpow_one]
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _), ← e,
      ← Real.rpow_mul (abs_nonneg x)]
    congr 1
    have : p - 1 ≠ 0 := by linarith
    field_simp

theorem abs_dualJ_le_one (x : ℝ) : |x * |x| ^ ((1 : ℝ) - 2)| ≤ 1 := by
  by_cases h0 : x = 0
  · simp [h0]
  · rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one, abs_mul, abs_inv, abs_abs,
      mul_inv_cancel₀ (abs_pos.mpr h0).ne']

/-- Duality identity: `∑_{S×S} |Df|^p ν_n = ∑ Df · T_{n,1}(Df|Df|^{p-2} 1_{S×S}) ν_1`
(`lem:bridge-identity` with the test function `dualJ`). -/
theorem dual_identity (n : ℕ) (f : V → ℝ) (hf : (Function.support f).Finite) {p : ℝ}
    (hp : 0 < p) (S : Finset V) :
    ∑ a ∈ S, ∑ b ∈ S, |f a - f b| ^ p * ((G.m a : ℝ) * G.transN n a b) =
      ∑ u ∈ G.nbhd n S, ∑ v ∈ G.nbhd n S,
        (f u - f v) * G.bridgeT n 1 (dualJ f p S) u v * ((G.m u : ℝ) * G.transN 1 u v) := by
  have hid := G.bridge_identity n 1 f hf (dualJ f p S)
  simp only [mul_one] at hid
  have hL : ∑' a, ∑' b, (f a - f b) * dualJ f p S a b * G.nu n a b =
      ∑ a ∈ S, ∑ b ∈ S, |f a - f b| ^ p * ((G.m a : ℝ) * G.transN n a b) := by
    rw [tsum_eq_sum (s := S) (fun a ha => by
      have h0 : ∀ b, (f a - f b) * dualJ f p S a b * G.nu n a b = 0 := fun b => by
        have : dualJ f p S a b = 0 := by
          by_contra h
          exact ha (dualJ_supp f p S a b h).1
        rw [this, mul_zero, zero_mul]
      simp only [h0, tsum_zero])]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [tsum_eq_sum (s := S) (fun b hb => by
      have : dualJ f p S a b = 0 := by
        by_contra h
        exact hb (dualJ_supp f p S a b h).2
      rw [this, mul_zero, zero_mul])]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [nu_eq]
    unfold dualJ
    rw [if_pos ⟨ha, hb⟩, mul_dualJ hp]
    ring
  have hz : ∀ u v, ¬ (u ∈ G.nbhd n S ∧ v ∈ G.nbhd n S) →
      G.bridgeT n 1 (dualJ f p S) u v = 0 :=
    G.bridgeT_one_eq_zero n S (dualJ f p S) (dualJ_supp f p S)
  have hR : ∑' u, ∑' v, (f u - f v) * G.bridgeT n 1 (dualJ f p S) u v * G.nu 1 u v =
      ∑ u ∈ G.nbhd n S, ∑ v ∈ G.nbhd n S,
        (f u - f v) * G.bridgeT n 1 (dualJ f p S) u v * ((G.m u : ℝ) * G.transN 1 u v) := by
    rw [tsum_eq_sum (s := G.nbhd n S) (fun u hu => by
      have h0 : ∀ v, (f u - f v) * G.bridgeT n 1 (dualJ f p S) u v * G.nu 1 u v = 0 :=
        fun v => by rw [hz u v (fun h => hu h.1), mul_zero, zero_mul]
      simp only [h0, tsum_zero])]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [tsum_eq_sum (s := G.nbhd n S) (fun v hv => by
      rw [hz u v (fun h => hv h.2), mul_zero, zero_mul])]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [nu_eq]
    ring
  rw [← hL, hid, hR]

/-- Core real estimate of Theorem B: for finitely supported `f` and any finite `S`,
`(∑_{S×S} |Df|^p ν_n)^{1/p} ≤ K n^{β} (∑_{R×R} |Df|^p ν_1)^{1/p}`, `R = nbhd n S`,
with `β = 1/p + (1 - 2/p) θ`. -/
theorem thmB_key {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hES : G.EdgeSmoothing θ)
    {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (hRT : 1 < p → RieszThorinHyp) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, 1 ≤ n → ∀ f : V → ℝ, (Function.support f).Finite →
      ∀ S : Finset V,
      (∑ a ∈ S, ∑ b ∈ S, |f a - f b| ^ p * ((G.m a : ℝ) * G.transN n a b)) ^ (1 / p) ≤
        K * (n : ℝ) ^ (1 / p + (1 - 2 / p) * θ) *
          (∑ u ∈ G.nbhd n S, ∑ v ∈ G.nbhd n S,
            |f u - f v| ^ p * ((G.m u : ℝ) * G.transN 1 u v)) ^ (1 / p) := by
  classical
  have hp0 : 0 < p := by linarith
  rcases hp1.lt_or_eq with hp1 | hp1
  · obtain ⟨C, hC0, hC⟩ := G.bridge_Lq hθ0 hθ1 hES (hRT hp1)
    set q := p / (p - 1) with hq
    have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp1
    have hpq1 : 1 / p + 1 / q = 1 := by
      have := hpq.inv_add_inv_eq_one
      simpa [one_div] using this
    have hq0 : 0 < q := by rw [hq]; exact div_pos hp0 (by linarith)
    have hq2 : 2 ≤ q := by
      rw [hq, le_div_iff₀ (by linarith)]
      linarith
    refine ⟨2 * C ^ (1 - 2 / q), by positivity, fun n hn f hf S => ?_⟩
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    set R := G.nbhd n S with hR
    set Sig := ∑ a ∈ S, ∑ b ∈ S, |f a - f b| ^ p * ((G.m a : ℝ) * G.transN n a b) with hSig
    set N1 := ∑ u ∈ R, ∑ v ∈ R, |f u - f v| ^ p * ((G.m u : ℝ) * G.transN 1 u v) with hN1
    set TJ := ∑ u ∈ R, ∑ v ∈ R,
      |G.bridgeT n 1 (dualJ f p S) u v| ^ q * ((G.m u : ℝ) * G.transN 1 u v) with hTJ
    have hSig0 : 0 ≤ Sig :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
    have hN10 : 0 ≤ N1 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
    have hdual : Sig = ∑ u ∈ R, ∑ v ∈ R,
        (f u - f v) * G.bridgeT n 1 (dualJ f p S) u v * ((G.m u : ℝ) * G.transN 1 u v) :=
      G.dual_identity n f hf hp0 S
    have hhold : ∑ u ∈ R, ∑ v ∈ R,
        (f u - f v) * G.bridgeT n 1 (dualJ f p S) u v * ((G.m u : ℝ) * G.transN 1 u v) ≤
        N1 ^ (1 / p) * TJ ^ (1 / q) := by
      have h := Real.inner_le_Lp_mul_Lq (R ×ˢ R)
        (fun x => (f x.1 - f x.2) * ((G.m x.1 : ℝ) * G.transN 1 x.1 x.2) ^ (1 / p))
        (fun x => G.bridgeT n 1 (dualJ f p S) x.1 x.2 *
          ((G.m x.1 : ℝ) * G.transN 1 x.1 x.2) ^ (1 / q)) hpq
      simp only [Finset.sum_product] at h
      have e1 : ∀ u v, (f u - f v) * ((G.m u : ℝ) * G.transN 1 u v) ^ (1 / p) *
          (G.bridgeT n 1 (dualJ f p S) u v * ((G.m u : ℝ) * G.transN 1 u v) ^ (1 / q)) =
          (f u - f v) * G.bridgeT n 1 (dualJ f p S) u v * ((G.m u : ℝ) * G.transN 1 u v) := by
        intro u v
        have hw : 0 ≤ (G.m u : ℝ) * G.transN 1 u v := by positivity
        have : ((G.m u : ℝ) * G.transN 1 u v) ^ (1 / p) *
            ((G.m u : ℝ) * G.transN 1 u v) ^ (1 / q) = (G.m u : ℝ) * G.transN 1 u v := by
          rw [← Real.rpow_add' hw (by rw [hpq1]; norm_num), hpq1, Real.rpow_one]
        linear_combination ((f u - f v) * G.bridgeT n 1 (dualJ f p S) u v) * this
      have e2 : ∀ u v, |(f u - f v) * ((G.m u : ℝ) * G.transN 1 u v) ^ (1 / p)| ^ p =
          |f u - f v| ^ p * ((G.m u : ℝ) * G.transN 1 u v) := by
        intro u v
        have hw : 0 ≤ (G.m u : ℝ) * G.transN 1 u v := by positivity
        rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hw _),
          Real.mul_rpow (abs_nonneg _) (Real.rpow_nonneg hw _), ← Real.rpow_mul hw,
          one_div_mul_cancel hp0.ne', Real.rpow_one]
      have e3 : ∀ u v, |G.bridgeT n 1 (dualJ f p S) u v *
          ((G.m u : ℝ) * G.transN 1 u v) ^ (1 / q)| ^ q =
          |G.bridgeT n 1 (dualJ f p S) u v| ^ q * ((G.m u : ℝ) * G.transN 1 u v) := by
        intro u v
        have hw : 0 ≤ (G.m u : ℝ) * G.transN 1 u v := by positivity
        rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hw _),
          Real.mul_rpow (abs_nonneg _) (Real.rpow_nonneg hw _), ← Real.rpow_mul hw,
          one_div_mul_cancel hq0.ne', Real.rpow_one]
      simp only [e1, e2, e3] at h
      exact h
    have hJq : ∑ a ∈ S, ∑ b ∈ S, |dualJ f p S a b| ^ q * ((G.m a : ℝ) * G.transN n a b) =
        Sig := by
      refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
      unfold dualJ
      rw [if_pos ⟨ha, hb⟩, hq, abs_dualJ_rpow hp1]
    have hLq := hC n hn S (dualJ f p S) (dualJ_anti f p S) (dualJ_supp f p S) q hq2
    rw [hJq] at hLq
    have hconst : 2 * Real.sqrt n ^ (2 / q) * (C * (n : ℝ) ^ (1 - θ)) ^ (1 - 2 / q) =
        2 * C ^ (1 - 2 / q) * (n : ℝ) ^ (1 / p + (1 - 2 / p) * θ) := by
      have h1q : 1 / q = 1 - 1 / p := by linarith
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn0.le,
        Real.mul_rpow hC0 (Real.rpow_nonneg hn0.le _), ← Real.rpow_mul hn0.le]
      have hexp : 1 / p + (1 - 2 / p) * θ = 1 / 2 * (2 / q) + (1 - θ) * (1 - 2 / q) := by
        rw [show 2 / q = 2 * (1 / q) by ring, h1q]
        ring
      rw [hexp, Real.rpow_add hn0]
      ring
    have hmain : Sig ≤ (2 * C ^ (1 - 2 / q) * (n : ℝ) ^ (1 / p + (1 - 2 / p) * θ) *
        N1 ^ (1 / p)) * Sig ^ (1 / q) := by
      calc Sig ≤ N1 ^ (1 / p) * TJ ^ (1 / q) := hdual ▸ hhold
        _ ≤ N1 ^ (1 / p) * (2 * Real.sqrt n ^ (2 / q) * (C * (n : ℝ) ^ (1 - θ)) ^ (1 - 2 / q) *
            Sig ^ (1 / q)) := mul_le_mul_of_nonneg_left hLq (by positivity)
        _ = _ := by rw [hconst]; ring
    rcases hSig0.eq_or_lt with h0 | hpos
    · rw [← h0, Real.zero_rpow (by positivity)]
      positivity
    · have hsplit : Sig = Sig ^ (1 / p) * Sig ^ (1 / q) := by
        rw [← Real.rpow_add hpos, hpq1, Real.rpow_one]
      have hq' : 0 < Sig ^ (1 / q) := Real.rpow_pos_of_pos hpos _
      have h2 : Sig ^ (1 / p) * Sig ^ (1 / q) ≤ (2 * C ^ (1 - 2 / q) *
          (n : ℝ) ^ (1 / p + (1 - 2 / p) * θ) * N1 ^ (1 / p)) * Sig ^ (1 / q) :=
        hsplit ▸ hmain
      exact le_of_mul_le_mul_right h2 hq'
  · subst hp1
    obtain ⟨C₀, hC₀⟩ := G.bridgeT_one_le hθ0 hθ1 hES
    refine ⟨max C₀ 0, le_max_right _ _, fun n hn f hf S => ?_⟩
    have hd := G.dual_identity n f hf one_pos S
    have hJb : ∀ a b, |dualJ f 1 S a b| ≤ 1 := by
      intro a b
      unfold dualJ
      split_ifs
      · exact abs_dualJ_le_one _
      · simp
    have hb : ∀ u v, (f u - f v) * G.bridgeT n 1 (dualJ f 1 S) u v *
        ((G.m u : ℝ) * G.transN 1 u v) ≤
        max C₀ 0 * (n : ℝ) ^ (1 - θ) * (|f u - f v| * ((G.m u : ℝ) * G.transN 1 u v)) := by
      intro u v
      have hw : 0 ≤ (G.m u : ℝ) * G.transN 1 u v := by positivity
      rcases hw.eq_or_lt with h0 | hwpos
      · rw [← h0]
        simp
      · have hc : G.c u v ≠ 0 := by
          intro hc0
          have ht : G.transN 1 u v = 0 := by
            rw [transN_one]
            simp [trans, hc0]
          rw [ht] at hwpos
          simp at hwpos
        have hT := hC₀ n hn (dualJ f 1 S) 1 (dualJ_anti f 1 S) hJb u v hc
        have hT' : |G.bridgeT n 1 (dualJ f 1 S) u v| ≤ max C₀ 0 * (n : ℝ) ^ (1 - θ) :=
          calc _ ≤ C₀ * (n : ℝ) ^ (1 - θ) * 1 := hT
            _ ≤ max C₀ 0 * (n : ℝ) ^ (1 - θ) := by
                rw [mul_one]
                exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        calc (f u - f v) * G.bridgeT n 1 (dualJ f 1 S) u v * ((G.m u : ℝ) * G.transN 1 u v)
            ≤ |f u - f v| * |G.bridgeT n 1 (dualJ f 1 S) u v| *
                ((G.m u : ℝ) * G.transN 1 u v) := by
              rw [← abs_mul]
              exact mul_le_mul_of_nonneg_right (le_abs_self _) hw
          _ ≤ |f u - f v| * (max C₀ 0 * (n : ℝ) ^ (1 - θ)) * ((G.m u : ℝ) * G.transN 1 u v) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT' (abs_nonneg _)) hw
          _ = _ := by ring
    rw [hd]
    simp only [div_one, Real.rpow_one]
    rw [show (1 : ℝ) + (1 - 2) * θ = 1 - θ by ring, Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun v _ => hb u v

/-- Theorem B for finitely supported functions. -/
theorem thmB_fin {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hES : G.EdgeSmoothing θ)
    {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (hRT : 1 < p → RieszThorinHyp) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, 1 ≤ n → ∀ f : V → ℝ, (Function.support f).Finite →
      G.NH p n f ≤ ENNReal.ofReal (K * (n : ℝ) ^ (1 / p + (1 - 2 / p) * θ)) * G.NH p 1 f := by
  classical
  obtain ⟨K, hK0, hK⟩ := G.thmB_key hθ0 hθ1 hES hp1 hp2 hRT
  refine ⟨K, hK0, fun n hn f hf => ?_⟩
  have hp0 : 0 < p := by linarith
  have hq : 0 ≤ 1 / p := (one_div_pos.mpr hp0).le
  have hroot : ∀ x : ℝ≥0∞, (x ^ p) ^ (1 / p) = x := fun x => by
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
  set F := hf.toFinset with hF
  set S := G.nbhd n F with hS
  have hSupp : ∀ a b, f a ≠ f b → G.transN n a b ≠ 0 → a ∈ S ∧ b ∈ S := by
    intro a b hab ht
    by_cases ha : f a = 0
    · have hb : f b ≠ 0 := fun hb => hab (by rw [ha, hb])
      have hbF : b ∈ F := hf.mem_toFinset.mpr hb
      exact ⟨G.mem_nbhd_of_reach hbF le_rfl (G.mem_reach_symm ht), G.self_mem_nbhd n hbF⟩
    · have haF : a ∈ F := hf.mem_toFinset.mpr ha
      exact ⟨G.self_mem_nbhd n haF, G.mem_nbhd_of_reach haF le_rfl (G.transN_ne_zero_mem ht)⟩
  set Sig := ∑ a ∈ S, ∑ b ∈ S, |f a - f b| ^ p * ((G.m a : ℝ) * G.transN n a b) with hSig
  set N1 := ∑ u ∈ G.nbhd n S, ∑ v ∈ G.nbhd n S,
    |f u - f v| ^ p * ((G.m u : ℝ) * G.transN 1 u v) with hN1
  have hSig0 : 0 ≤ Sig :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  have hN10 : 0 ≤ N1 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  have h1 : G.NH p n f ^ p = ENNReal.ofReal Sig := G.NH_rpow_eq_sum hp0 n f S hSupp
  have h2 : ENNReal.ofReal N1 ≤ G.NH p 1 f ^ p := G.sum_le_NH_rpow hp0 1 f (G.nbhd n S)
  have h3 := hK n hn f hf S
  have hKn : 0 ≤ K * (n : ℝ) ^ (1 / p + (1 - 2 / p) * θ) := by positivity
  calc G.NH p n f = (G.NH p n f ^ p) ^ (1 / p) := (hroot _).symm
    _ = ENNReal.ofReal (Sig ^ (1 / p)) := by
        rw [h1, ENNReal.ofReal_rpow_of_nonneg hSig0 hq]
    _ ≤ ENNReal.ofReal (K * (n : ℝ) ^ (1 / p + (1 - 2 / p) * θ) * N1 ^ (1 / p)) :=
        ENNReal.ofReal_le_ofReal h3
    _ = ENNReal.ofReal (K * (n : ℝ) ^ (1 / p + (1 - 2 / p) * θ)) *
          ENNReal.ofReal N1 ^ (1 / p) := by
        rw [ENNReal.ofReal_mul hKn, ENNReal.ofReal_rpow_of_nonneg hN10 hq]
    _ ≤ ENNReal.ofReal (K * (n : ℝ) ^ (1 / p + (1 - 2 / p) * θ)) *
          (G.NH p 1 f ^ p) ^ (1 / p) := by
        gcongr
    _ = _ := by rw [hroot]

/-- [T2] Theorem B (first part) / `thm:HK-P-wBE`: edge smoothing gives
`P(p, β_p(κ))` for `1 ≤ p ≤ 2`. The interpolation step is the external hypothesis
`RieszThorinHyp` (T3, `bp:interpolation`); it is not used for `p = 1`. -/
theorem thmB_propP {dw κ : ℝ} (hdw : 2 ≤ dw) (hκ0 : 0 < κ) (hκ : κ < dw)
    (hES : G.EdgeSmoothing (κ / dw)) {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2)
    (hRT : RieszThorinHyp) :
    PropP G.m G.heatK p (beta p κ dw) := by
  have hdw0 : 0 < dw := by linarith
  have hθ0 : 0 < κ / dw := div_pos hκ0 hdw0
  have hθ1 : κ / dw < 1 := (div_lt_one hdw0).mpr hκ
  obtain ⟨K, hK0, hK⟩ := G.thmB_fin hθ0 hθ1 hES hp1 hp2 (fun _ => hRT)
  refine ⟨K.toNNReal, fun f hf r hr => ?_⟩
  have h := G.NH_le_of_fin hp1 ENNReal.ofReal_ne_top r 1 (fun g hg => hK r hr g hg) f hf
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  calc G.NH p r f ≤ ENNReal.ofReal (K * (r : ℝ) ^ (1 / p + (1 - 2 / p) * (κ / dw))) *
        G.NH p 1 f := h
    _ = (K.toNNReal : ℝ≥0∞) * (r : ℝ≥0∞) ^ beta p κ dw * Nfun G.m G.heatK p 1 f := by
        rw [ENNReal.ofReal_mul hK0, ← ENNReal.ofReal_rpow_of_pos hr0, ENNReal.ofReal_natCast]
        rfl

/-- [T1] Theorem B at `p = 1`: edge smoothing gives `P(1, 1 - κ/d_w)` with no external input. -/
theorem thmB_propP_one {dw κ : ℝ} (hdw : 2 ≤ dw) (hκ0 : 0 < κ) (hκ : κ < dw)
    (hES : G.EdgeSmoothing (κ / dw)) :
    PropP G.m G.heatK 1 (beta 1 κ dw) := by
  have hp1 : (1 : ℝ) ≤ 1 := le_rfl
  have hp2 : (1 : ℝ) ≤ 2 := by norm_num
  set p : ℝ := 1 with hpdef
  have hdw0 : 0 < dw := by linarith
  have hθ0 : 0 < κ / dw := div_pos hκ0 hdw0
  have hθ1 : κ / dw < 1 := (div_lt_one hdw0).mpr hκ
  obtain ⟨K, hK0, hK⟩ := G.thmB_fin hθ0 hθ1 hES hp1 hp2 (fun h => absurd h (lt_irrefl _))
  refine ⟨K.toNNReal, fun f hf r hr => ?_⟩
  have h := G.NH_le_of_fin hp1 ENNReal.ofReal_ne_top r 1 (fun g hg => hK r hr g hg) f hf
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  calc G.NH p r f ≤ ENNReal.ofReal (K * (r : ℝ) ^ (1 / p + (1 - 2 / p) * (κ / dw))) *
        G.NH p 1 f := h
    _ = (K.toNNReal : ℝ≥0∞) * (r : ℝ≥0∞) ^ beta p κ dw * Nfun G.m G.heatK p 1 f := by
        rw [ENNReal.ofReal_mul hK0, ← ENNReal.ofReal_rpow_of_pos hr0, ENNReal.ofReal_natCast]
        rfl

end Kernels

/-! ## Section 5: ball averaged functionals -/

/-- `def:BL-functional`: `ℬ_{p,r}(f)`. -/
def Bfun (p r : ℝ) (f : V → ℝ) : ℝ≥0∞ :=
  (∑' x, (G.m x : ℝ≥0∞) / G.Vol x r *
      ∑' y, (G.ball x r).indicator
        (fun y => ENNReal.ofReal |f x - f y| ^ p * (G.m y : ℝ≥0∞)) y) ^ (1 / p)

/-! ### Theorem D auxiliaries: graph metric, geodesic chains, ball averages [T1] -/

section BallAux

variable [DecidableEq V]

theorem dist_triangle (hconn : G.Connected) (x y z : V) :
    G.dist x z ≤ G.dist x y + G.dist y z :=
  SimpleGraph.Connected.dist_triangle hconn

theorem dist_comm' (x y : V) : G.dist x y = G.dist y x := SimpleGraph.dist_comm

theorem dist_self' (x : V) : G.dist x x = 0 := SimpleGraph.dist_self

theorem mem_reach_of_walk {x y : V} (p : G.toSimpleGraph.Walk x y) : y ∈ G.reach p.length x := by
  induction p with
  | nil => simp [reach]
  | cons h p ih =>
    rw [SimpleGraph.Walk.length_cons, Nat.add_comm]
    exact G.mem_reach_add 1 _ _ _ _ (G.mem_reach_one_of_c_ne_zero h.2) ih

theorem mem_reachUpTo_of_dist (hconn : G.Connected) {x y : V} {N : ℕ} (h : G.dist x y ≤ N) :
    y ∈ G.reachUpTo N x := by
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist x y
  exact G.mem_reachUpTo (by rw [hp]; exact h) (G.mem_reach_of_walk p)

theorem dist_getVert_le (hconn : G.Connected) {x y : V} (p : G.toSimpleGraph.Walk x y)
    (a b : ℕ) (hab : a ≤ b) : G.dist (p.getVert a) (p.getVert b) ≤ b - a := by
  induction b, hab using Nat.le_induction with
  | base => simp [dist]
  | succ b hab ih =>
    by_cases hb : b < p.length
    · have h1 : G.dist (p.getVert b) (p.getVert (b + 1)) ≤ 1 :=
        (SimpleGraph.dist_eq_one_iff_adj.mpr (p.adj_getVert_succ hb)).le
      have h2 := G.dist_triangle hconn (p.getVert a) (p.getVert b) (p.getVert (b + 1))
      omega
    · have e : p.getVert (b + 1) = p.getVert b := by
        rw [p.getVert_of_length_le (by omega : p.length ≤ b + 1),
          p.getVert_of_length_le (by omega : p.length ≤ b)]
      rw [e]
      omega

theorem geodesic_dist_getVert (hconn : G.Connected) {x y : V} (p : G.toSimpleGraph.Walk x y)
    (hp : p.length = G.dist x y) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ p.length) :
    G.dist (p.getVert a) (p.getVert b) = b - a := by
  apply le_antisymm (G.dist_getVert_le hconn p a b hab)
  have h1 : G.dist x (p.getVert a) ≤ a := by
    simpa [p.getVert_zero] using G.dist_getVert_le hconn p 0 a (Nat.zero_le a)
  have h2 : G.dist (p.getVert b) y ≤ p.length - b := by
    have := G.dist_getVert_le hconn p b p.length hb
    rwa [p.getVert_length] at this
  have h3 := G.dist_triangle hconn x (p.getVert a) y
  have h4 := G.dist_triangle hconn (p.getVert a) (p.getVert b) y
  omega

/-- A geodesic chain from `x` to `y` with steps `≤ t`, consecutive points `t` apart. -/
theorem exists_chain (hconn : G.Connected) (x y : V) (t : ℕ) (ht : 1 ≤ t) :
    ∃ (k : ℕ) (w : ℕ → V), w 0 = x ∧ w k = y ∧ k * t ≤ G.dist x y + t ∧
      (∀ i < k, G.dist (w i) (w (i + 1)) ≤ t) ∧
      (∀ i ≤ k, G.dist x (w i) ≤ G.dist x y ∧ G.dist (w i) y ≤ G.dist x y) ∧
      (∀ i j, i ≤ j → j ≤ k → (j - i - 1) * t ≤ G.dist (w i) (w j)) := by
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist x y
  have hpL : p.length = G.dist x y := hp
  have hd1 := Nat.div_add_mod' (p.length + t - 1) t
  have hd2 := Nat.mod_lt (p.length + t - 1) (by omega : t > 0)
  set k := (p.length + t - 1) / t with hk
  have hkt : k * t ≤ p.length + t - 1 := by omega
  have hkL : p.length ≤ k * t := by omega
  have hdist : ∀ a b, a ≤ b → b ≤ p.length → G.dist (p.getVert a) (p.getVert b) = b - a :=
    fun a b hab hb => G.geodesic_dist_getVert hconn p hpL hab hb
  refine ⟨k, fun i => p.getVert (min (i * t) p.length), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [p.getVert_zero]
  · show p.getVert (min (k * t) p.length) = y
    rw [min_eq_right hkL, p.getVert_length]
  · rw [← hpL]
    omega
  · intro i _
    show G.dist (p.getVert (min (i * t) p.length)) (p.getVert (min ((i + 1) * t) p.length)) ≤ t
    have e : (i + 1) * t = i * t + t := Nat.succ_mul i t
    rw [hdist _ _ (by rw [e]; omega) (min_le_right _ _), e]
    omega
  · intro i _
    show G.dist x (p.getVert (min (i * t) p.length)) ≤ G.dist x y ∧
      G.dist (p.getVert (min (i * t) p.length)) y ≤ G.dist x y
    have h1 := hdist 0 (min (i * t) p.length) (Nat.zero_le _) (min_le_right _ _)
    have h2 := hdist (min (i * t) p.length) p.length (min_le_right _ _) le_rfl
    rw [p.getVert_zero] at h1
    rw [p.getVert_length] at h2
    omega
  · intro i j hij hjk
    show (j - i - 1) * t ≤ G.dist (p.getVert (min (i * t) p.length))
      (p.getVert (min (j * t) p.length))
    have hit : i * t ≤ j * t := Nat.mul_le_mul_right t hij
    have hjt : j * t ≤ k * t := Nat.mul_le_mul_right t hjk
    rw [hdist _ _ (by omega) (min_le_right _ _)]
    have e : (j - i - 1) * t = j * t - (i * t + t) := by
      rw [Nat.sub_sub, Nat.sub_mul, Nat.add_mul, one_mul]
    rw [e]
    omega

/-- The ball `B(x, ρ)` as a finset (`G` connected). -/
def ballF (ρ : ℕ) (x : V) : Finset V := (G.reachUpTo ρ x).filter (fun z => G.dist x z ≤ ρ)

theorem mem_ballF (hconn : G.Connected) {ρ : ℕ} {x z : V} : z ∈ G.ballF ρ x ↔ G.dist x z ≤ ρ := by
  unfold ballF
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨G.mem_reachUpTo_of_dist hconn h, h⟩⟩

/-- `V(x, ρ)` as a real finite sum. -/
def VB (ρ : ℕ) (x : V) : ℝ := ∑ z ∈ G.ballF ρ x, (G.m z : ℝ)

/-- Ball average `f_{B(x,ρ)}`. -/
def avgB (ρ : ℕ) (x : V) (f : V → ℝ) : ℝ := (∑ z ∈ G.ballF ρ x, f z * G.m z) / G.VB ρ x

theorem VB_pos (hconn : G.Connected) (ρ : ℕ) (x : V) : 0 < G.VB ρ x := by
  unfold VB
  have hx : x ∈ G.ballF ρ x := (G.mem_ballF hconn).mpr (by rw [dist_self']; exact Nat.zero_le _)
  exact lt_of_lt_of_le (by exact_mod_cast G.m_pos x)
    (Finset.single_le_sum (f := fun z => (G.m z : ℝ)) (fun z _ => by positivity) hx)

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

theorem jensen_avgB_point (hconn : G.Connected) (ρ : ℕ) (x : V) (f : V → ℝ) (a : ℝ) {p : ℝ}
    (hp : 1 ≤ p) :
    |a - G.avgB ρ x f| ^ p ≤ (∑ z ∈ G.ballF ρ x, |a - f z| ^ p * G.m z) / G.VB ρ x := by
  have hV := G.VB_pos hconn ρ x
  have e : a - G.avgB ρ x f =
      (∑ z ∈ G.ballF ρ x, (G.m z : ℝ) * (a - f z)) / ∑ z ∈ G.ballF ρ x, (G.m z : ℝ) := by
    unfold avgB
    have hW : (∑ z ∈ G.ballF ρ x, (G.m z : ℝ)) ≠ 0 := hV.ne'
    unfold VB
    rw [eq_div_iff hW, sub_mul, div_mul_cancel₀ _ hW, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun z _ => by ring
  rw [e]
  have := jensen_avg (G.ballF ρ x) (fun z => (G.m z : ℝ)) (fun z => a - f z)
    (fun z _ => by positivity) hV hp
  refine this.trans (le_of_eq ?_)
  unfold VB
  congr 1
  exact Finset.sum_congr rfl fun z _ => by ring

theorem jensen_avgB_pair (hconn : G.Connected) (ρ : ℕ) (x y : V) (f : V → ℝ) {p : ℝ}
    (hp : 1 ≤ p) :
    |G.avgB ρ x f - G.avgB ρ y f| ^ p ≤
      (∑ u ∈ G.ballF ρ x, ∑ v ∈ G.ballF ρ y, |f u - f v| ^ p * ((G.m u : ℝ) * G.m v)) /
        (G.VB ρ x * G.VB ρ y) := by
  have hVx := G.VB_pos hconn ρ x
  have hVy := G.VB_pos hconn ρ y
  have hW : ∑ q ∈ G.ballF ρ x ×ˢ G.ballF ρ y, (G.m q.1 : ℝ) * G.m q.2 = G.VB ρ x * G.VB ρ y := by
    rw [Finset.sum_product, VB, VB, Finset.sum_mul]
    exact Finset.sum_congr rfl fun u _ => by rw [Finset.mul_sum]
  have e : G.avgB ρ x f - G.avgB ρ y f =
      (∑ q ∈ G.ballF ρ x ×ˢ G.ballF ρ y, (G.m q.1 : ℝ) * G.m q.2 * (f q.1 - f q.2)) /
        ∑ q ∈ G.ballF ρ x ×ˢ G.ballF ρ y, (G.m q.1 : ℝ) * G.m q.2 := by
    rw [hW, Finset.sum_product]
    unfold avgB
    rw [div_sub_div _ _ hVx.ne' hVy.ne']
    congr 1
    simp only [mul_sub, Finset.sum_sub_distrib]
    unfold VB
    rw [Finset.sum_mul, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ => by ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun u _ => by ring
  rw [e]
  have := jensen_avg (G.ballF ρ x ×ˢ G.ballF ρ y) (fun q => (G.m q.1 : ℝ) * G.m q.2)
    (fun q => f q.1 - f q.2) (fun q _ => by positivity) (by rw [hW]; positivity) hp
  refine this.trans (le_of_eq ?_)
  rw [hW, Finset.sum_product]
  congr 1
  exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring

theorem card_near_chain_le (hconn : G.Connected) (k t ρ : ℕ) (w : ℕ → V) (ht : 1 ≤ t)
    (hρt : ρ ≤ t) (hsep : ∀ i j, i ≤ j → j ≤ k → (j - i - 1) * t ≤ G.dist (w i) (w j)) (u : V) :
    ((Finset.range k).filter (fun i => G.dist (w i) u ≤ ρ)).card ≤ 4 := by
  set T := (Finset.range k).filter (fun i => G.dist (w i) u ≤ ρ) with hT
  rcases T.eq_empty_or_nonempty with h | hne
  · rw [h]
    simp
  set i0 := T.min' hne
  have hi0 : i0 ∈ T := T.min'_mem hne
  have hsub : T ⊆ Finset.Icc i0 (i0 + 3) := by
    intro i hi
    have hle : i0 ≤ i := T.min'_le i hi
    have hi' := Finset.mem_filter.mp hi
    have hi0' := Finset.mem_filter.mp hi0
    have hik : i ≤ k := (Finset.mem_range.mp hi'.1).le
    have h1 := hsep i0 i hle hik
    have h2 := G.dist_triangle hconn (w i0) u (w i)
    rw [G.dist_comm' u (w i)] at h2
    have h3 : (i - i0 - 1) * t ≤ 2 * t := by omega
    have h4 : i - i0 - 1 ≤ 2 := Nat.le_of_mul_le_mul_right h3 (by omega)
    exact Finset.mem_Icc.mpr ⟨hle, by omega⟩
  calc T.card ≤ (Finset.Icc i0 (i0 + 3)).card := Finset.card_le_card hsub
    _ = 4 := by simp only [Nat.card_Icc]; omega

theorem pow_three_le {A B C p : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hp : 1 ≤ p) :
    (A + B + C) ^ p ≤ 3 ^ (p - 1) * (A ^ p + B ^ p + C ^ p) := by
  have h := Real.rpow_sum_le_const_mul_sum_rpow (Finset.univ : Finset (Fin 3)) ![A, B, C] hp
  simp only [Fin.sum_univ_three, Finset.card_univ, Fintype.card_fin, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    abs_of_nonneg hA, abs_of_nonneg hB, abs_of_nonneg hC] at h
  exact_mod_cast h

/-- The pointwise chaining inequality behind Theorem D. -/
theorem chain_pointwise (hconn : G.Connected) {p : ℝ} (hp : 1 ≤ p) (ρ t : ℕ) (ht : 1 ≤ t)
    (hρt : ρ ≤ t) {s r : ℝ} (hs : (2 * ρ + t : ℝ) ≤ s) {vlow : ℝ} (hv0 : 0 < vlow)
    (hv : ∀ z, vlow ≤ G.VB ρ z) (f : V → ℝ) (x y : V) (hxy : (G.dist x y : ℝ) ≤ r) :
    |f x - f y| ^ p ≤ 3 ^ (p - 1) * (r / t + 1) ^ (p - 1) *
      ((∑ z ∈ G.ballF ρ x, |f x - f z| ^ p * G.m z) / vlow +
        4 / vlow ^ 2 * (∑ u ∈ G.ballF (G.dist x y + ρ) x, ∑ v ∈ G.ballF (G.dist x y + ρ) x,
          if (G.dist u v : ℝ) ≤ s ∧ (G.dist u x : ℝ) ≤ r + ρ ∧ (G.dist u y : ℝ) ≤ r + ρ then
            |f u - f v| ^ p * ((G.m u : ℝ) * G.m v) else 0) +
        (∑ z ∈ G.ballF ρ y, |f z - f y| ^ p * G.m z) / vlow) := by
  have hp0 : 0 ≤ p := by linarith
  have hp1 : 0 ≤ p - 1 := by linarith
  have hr0 : 0 ≤ r := le_trans (Nat.cast_nonneg _) hxy
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
  obtain ⟨k, w, hw0, hwk, hkt, hstep, hdx, hsep⟩ := G.exists_chain hconn x y t ht
  set L := G.dist x y with hL
  set U := G.ballF (L + ρ) x with hU
  set a : ℕ → ℝ := fun i => G.avgB ρ (w i) f with ha
  set Φ : V → V → ℝ := fun u v => |f u - f v| ^ p * ((G.m u : ℝ) * G.m v) with hΦ
  have hΦ0 : ∀ u v, 0 ≤ Φ u v := fun u v => by simp only [hΦ]; positivity
  set Mid := ∑ u ∈ U, ∑ v ∈ U, if (G.dist u v : ℝ) ≤ s ∧ (G.dist u x : ℝ) ≤ r + ρ ∧
      (G.dist u y : ℝ) ≤ r + ρ then Φ u v else 0 with hMid
  -- telescoping
  have habs : |f x - f y| ≤ |f x - a 0| + ∑ i ∈ Finset.range k, |a i - a (i + 1)| +
      |a k - f y| := by
    have htel : f x - f y = (f x - a 0) + ∑ i ∈ Finset.range k, (a i - a (i + 1)) +
        (a k - f y) := by
      rw [Finset.sum_range_sub']
      ring
    rw [htel]
    calc |f x - a 0 + ∑ i ∈ Finset.range k, (a i - a (i + 1)) + (a k - f y)|
        ≤ |f x - a 0 + ∑ i ∈ Finset.range k, (a i - a (i + 1))| + |a k - f y| := abs_add_le _ _
      _ ≤ |f x - a 0| + |∑ i ∈ Finset.range k, (a i - a (i + 1))| + |a k - f y| := by
          gcongr
          exact abs_add_le _ _
      _ ≤ _ := by
          gcongr
          exact Finset.abs_sum_le_sum_abs _ _
  -- endpoint terms
  have hA : |f x - a 0| ^ p ≤ (∑ z ∈ G.ballF ρ x, |f x - f z| ^ p * G.m z) / vlow := by
    have e : a 0 = G.avgB ρ x f := by simp only [ha, hw0]
    rw [e]
    refine (G.jensen_avgB_point hconn ρ x f (f x) hp).trans ?_
    exact div_le_div_of_nonneg_left
      (Finset.sum_nonneg fun z _ => by positivity) hv0 (hv x)
  have hC : |a k - f y| ^ p ≤ (∑ z ∈ G.ballF ρ y, |f z - f y| ^ p * G.m z) / vlow := by
    have e : a k = G.avgB ρ y f := by simp only [ha, hwk]
    rw [e, abs_sub_comm]
    refine (G.jensen_avgB_point hconn ρ y f (f y) hp).trans ?_
    have e2 : ∑ z ∈ G.ballF ρ y, |f y - f z| ^ p * (G.m z : ℝ) =
        ∑ z ∈ G.ballF ρ y, |f z - f y| ^ p * G.m z :=
      Finset.sum_congr rfl fun z _ => by rw [abs_sub_comm]
    rw [e2]
    exact div_le_div_of_nonneg_left
      (Finset.sum_nonneg fun z _ => by positivity) hv0 (hv y)
  -- middle terms
  have hBi : ∀ i ∈ Finset.range k, |a i - a (i + 1)| ^ p ≤
      (∑ u ∈ G.ballF ρ (w i), ∑ v ∈ G.ballF ρ (w (i + 1)), Φ u v) / vlow ^ 2 := by
    intro i _
    refine (G.jensen_avgB_pair hconn ρ (w i) (w (i + 1)) f hp).trans ?_
    have hvv : vlow ^ 2 ≤ G.VB ρ (w i) * G.VB ρ (w (i + 1)) := by
      rw [sq]
      exact mul_le_mul (hv _) (hv _) hv0.le (G.VB_pos hconn ρ _).le
    exact div_le_div_of_nonneg_left
      (Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => hΦ0 u v) (by positivity) hvv
  have hBsub : ∀ i ≤ k, G.ballF ρ (w i) ⊆ U := by
    intro i hi z hz
    rw [G.mem_ballF hconn] at hz
    rw [hU, G.mem_ballF hconn]
    have := G.dist_triangle hconn x (w i) z
    have := (hdx i hi).1
    omega
  have hcount : ∑ i ∈ Finset.range k, ∑ u ∈ G.ballF ρ (w i), ∑ v ∈ G.ballF ρ (w (i + 1)),
      Φ u v ≤ 4 * Mid := by
    have e1 : ∀ i ∈ Finset.range k, ∑ u ∈ G.ballF ρ (w i), ∑ v ∈ G.ballF ρ (w (i + 1)), Φ u v =
        ∑ u ∈ U, ∑ v ∈ U,
          if u ∈ G.ballF ρ (w i) ∧ v ∈ G.ballF ρ (w (i + 1)) then Φ u v else 0 := by
      intro i hi
      have hik := (Finset.mem_range.mp hi).le
      rw [← Finset.sum_subset (hBsub i hik) (fun u _ hu => by
        apply Finset.sum_eq_zero
        intro v _
        rw [if_neg (fun h => hu h.1)])]
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [← Finset.sum_subset (hBsub (i + 1) (Finset.mem_range.mp hi)) (fun v _ hv => by
        rw [if_neg (fun h => hv h.2)])]
      exact Finset.sum_congr rfl fun v hv => by rw [if_pos ⟨hu, hv⟩]
    rw [Finset.sum_congr rfl e1, Finset.sum_comm, hMid, Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    -- count the indices
    have hcard := G.card_near_chain_le hconn k t ρ w ht hρt hsep u
    by_cases hc : ∃ i ∈ Finset.range k, u ∈ G.ballF ρ (w i) ∧ v ∈ G.ballF ρ (w (i + 1))
    · obtain ⟨i, hi, hu, hv⟩ := hc
      have hik := (Finset.mem_range.mp hi)
      have hu' := (G.mem_ballF hconn).mp hu
      have hv' := (G.mem_ballF hconn).mp hv
      have hcond : (G.dist u v : ℝ) ≤ s ∧ (G.dist u x : ℝ) ≤ r + ρ ∧
          (G.dist u y : ℝ) ≤ r + ρ := by
        have d1 := G.dist_triangle hconn u (w i) v
        have d2 := G.dist_triangle hconn (w i) (w (i + 1)) v
        have d3 := hstep i hik
        have d4 := G.dist_triangle hconn u (w i) x
        have d5 := G.dist_triangle hconn u (w i) y
        have d6 := hdx i hik.le
        rw [G.dist_comm' u (w i)] at d1 d4 d5
        rw [G.dist_comm' (w i) x] at d4
        have e1 : G.dist u v ≤ 2 * ρ + t := by omega
        have e2 : G.dist u x ≤ L + ρ := by omega
        have e3 : G.dist u y ≤ L + ρ := by omega
        refine ⟨?_, ?_, ?_⟩
        · calc (G.dist u v : ℝ) ≤ (2 * ρ + t : ℕ) := by exact_mod_cast e1
            _ = 2 * ρ + t := by push_cast; ring
            _ ≤ s := hs
        · calc (G.dist u x : ℝ) ≤ (L + ρ : ℕ) := by exact_mod_cast e2
            _ = L + ρ := by push_cast; ring
            _ ≤ r + ρ := by linarith
        · calc (G.dist u y : ℝ) ≤ (L + ρ : ℕ) := by exact_mod_cast e3
            _ = L + ρ := by push_cast; ring
            _ ≤ r + ρ := by linarith
      rw [if_pos hcond]
      have hle : ∑ i ∈ Finset.range k,
          (if u ∈ G.ballF ρ (w i) ∧ v ∈ G.ballF ρ (w (i + 1)) then Φ u v else 0) ≤
          ∑ i ∈ (Finset.range k).filter (fun i => G.dist (w i) u ≤ ρ), Φ u v := by
        rw [Finset.sum_filter]
        refine Finset.sum_le_sum fun i _ => ?_
        split_ifs with h1 h2
        · exact le_rfl
        · exact absurd ((G.mem_ballF hconn).mp h1.1) h2
        · exact hΦ0 u v
        · exact le_rfl
      refine hle.trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (hΦ0 u v)
    · push_neg at hc
      have h0 : ∑ i ∈ Finset.range k,
          (if u ∈ G.ballF ρ (w i) ∧ v ∈ G.ballF ρ (w (i + 1)) then Φ u v else 0) = 0 :=
        Finset.sum_eq_zero fun i hi => if_neg (fun h => hc i hi h.1 h.2)
      rw [h0]
      split_ifs
      · exact mul_nonneg (by norm_num) (hΦ0 u v)
      · simp
  have hB : (∑ i ∈ Finset.range k, |a i - a (i + 1)|) ^ p ≤
      (k : ℝ) ^ (p - 1) * (4 / vlow ^ 2 * Mid) := by
    have h1 := Real.rpow_sum_le_const_mul_sum_rpow (Finset.range k)
      (fun i => a i - a (i + 1)) hp
    rw [Finset.card_range] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    calc ∑ i ∈ Finset.range k, |a i - a (i + 1)| ^ p
        ≤ ∑ i ∈ Finset.range k,
            (∑ u ∈ G.ballF ρ (w i), ∑ v ∈ G.ballF ρ (w (i + 1)), Φ u v) / vlow ^ 2 :=
          Finset.sum_le_sum hBi
      _ = (∑ i ∈ Finset.range k,
            ∑ u ∈ G.ballF ρ (w i), ∑ v ∈ G.ballF ρ (w (i + 1)), Φ u v) / vlow ^ 2 :=
          (Finset.sum_div _ _ _).symm
      _ ≤ (4 * Mid) / vlow ^ 2 := div_le_div_of_nonneg_right hcount (by positivity)
      _ = 4 / vlow ^ 2 * Mid := by ring
  -- assemble
  set K := r / t + 1 with hK
  have hK1 : 1 ≤ K := by
    rw [hK]
    have : 0 ≤ r / t := div_nonneg hr0 ht0.le
    linarith
  have hkK : (k : ℝ) ≤ K := by
    have h1 : (k : ℝ) * t ≤ L + t := by exact_mod_cast hkt
    rw [hK, div_add_one ht0.ne', le_div_iff₀ ht0]
    linarith
  have hKp : 1 ≤ K ^ (p - 1) := Real.one_le_rpow hK1 hp1
  have hkKp : (k : ℝ) ^ (p - 1) ≤ K ^ (p - 1) :=
    Real.rpow_le_rpow (Nat.cast_nonneg k) hkK hp1
  have hMid0 : 0 ≤ Mid :=
    Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => by
      split_ifs
      · exact hΦ0 u v
      · exact le_rfl
  set EA := (∑ z ∈ G.ballF ρ x, |f x - f z| ^ p * G.m z) / vlow
  set EC := (∑ z ∈ G.ballF ρ y, |f z - f y| ^ p * G.m z) / vlow
  have hEA : 0 ≤ EA := div_nonneg (Finset.sum_nonneg fun z _ => by positivity) hv0.le
  have hEC : 0 ≤ EC := div_nonneg (Finset.sum_nonneg fun z _ => by positivity) hv0.le
  have hM4 : 0 ≤ 4 / vlow ^ 2 * Mid := by positivity
  calc |f x - f y| ^ p
      ≤ (|f x - a 0| + ∑ i ∈ Finset.range k, |a i - a (i + 1)| + |a k - f y|) ^ p :=
        Real.rpow_le_rpow (abs_nonneg _) habs hp0
    _ ≤ 3 ^ (p - 1) * (|f x - a 0| ^ p + (∑ i ∈ Finset.range k, |a i - a (i + 1)|) ^ p +
          |a k - f y| ^ p) :=
        pow_three_le (abs_nonneg _) (Finset.sum_nonneg fun i _ => abs_nonneg _)
          (abs_nonneg _) hp
    _ ≤ 3 ^ (p - 1) * (EA + (k : ℝ) ^ (p - 1) * (4 / vlow ^ 2 * Mid) + EC) := by
        gcongr
    _ ≤ 3 ^ (p - 1) * (K ^ (p - 1) * EA + K ^ (p - 1) * (4 / vlow ^ 2 * Mid) +
          K ^ (p - 1) * EC) := by
        gcongr
        · nlinarith
        · nlinarith
    _ = 3 ^ (p - 1) * K ^ (p - 1) * (EA + 4 / vlow ^ 2 * Mid + EC) := by ring

/-- `∑_z 1[d(x,z) ≤ ρ] |f(x) - f(z)|^p m(z)`. -/
def Eball (p ρ : ℝ) (f : V → ℝ) (x : V) : ℝ≥0∞ :=
  ∑' z, if (G.dist x z : ℝ) ≤ ρ then ENNReal.ofReal |f x - f z| ^ p * (G.m z : ℝ≥0∞) else 0

/-- `∑_{u,v} 1[d(u,v) ≤ s, d(u,x) ≤ R, d(u,y) ≤ R] |f(u) - f(v)|^p m(u) m(v)`. -/
def Mball (p s R : ℝ) (f : V → ℝ) (x y : V) : ℝ≥0∞ :=
  ∑' u, ∑' v, if (G.dist u v : ℝ) ≤ s ∧ (G.dist u x : ℝ) ≤ R ∧ (G.dist u y : ℝ) ≤ R then
    ENNReal.ofReal |f u - f v| ^ p * ((G.m u : ℝ≥0∞) * G.m v) else 0

theorem ofReal_split {Λ a b c vl β : ℝ} (hΛ : 0 ≤ Λ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hvl : 0 < vl) (hβ : 0 ≤ β) :
    ENNReal.ofReal (Λ * (a / vl + β * b + c / vl)) = ENNReal.ofReal Λ *
      (ENNReal.ofReal (1 / vl) * ENNReal.ofReal a + ENNReal.ofReal β * ENNReal.ofReal b +
        ENNReal.ofReal (1 / vl) * ENNReal.ofReal c) := by
  have h1 : 0 ≤ 1 / vl := by positivity
  rw [ENNReal.ofReal_mul hΛ, show a / vl = 1 / vl * a by ring, show c / vl = 1 / vl * c by ring,
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity)
      (by positivity), ENNReal.ofReal_mul h1, ENNReal.ofReal_mul hβ, ENNReal.ofReal_mul h1]

theorem ofReal_ballF_le (hconn : G.Connected) {p : ℝ} (hp : 0 < p) (ρ : ℕ) (f : V → ℝ)
    (x : V) (g : V → ℝ) (hg : ∀ z, |g z| = |f x - f z|) :
    ENNReal.ofReal (∑ z ∈ G.ballF ρ x, |g z| ^ p * G.m z) ≤ G.Eball p ρ f x := by
  rw [ENNReal.ofReal_sum_of_nonneg (fun z _ => by positivity)]
  refine le_trans (le_of_eq ?_) (ENNReal.sum_le_tsum (G.ballF ρ x))
  refine Finset.sum_congr rfl fun z hz => ?_
  have hz' : (G.dist x z : ℝ) ≤ ρ := by exact_mod_cast (G.mem_ballF hconn).mp hz
  rw [if_pos hz', ENNReal.ofReal_mul (by positivity), hg z,
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le, ENNReal.ofReal_coe_nnreal]

theorem ofReal_mid_le {p : ℝ} (hp : 0 < p) (U : Finset V) (s R : ℝ) (f : V → ℝ) (x y : V) :
    ENNReal.ofReal (∑ u ∈ U, ∑ v ∈ U,
      if (G.dist u v : ℝ) ≤ s ∧ (G.dist u x : ℝ) ≤ R ∧ (G.dist u y : ℝ) ≤ R then
        |f u - f v| ^ p * ((G.m u : ℝ) * G.m v) else 0) ≤ G.Mball p s R f x y := by
  rw [ENNReal.ofReal_sum_of_nonneg (fun u _ => Finset.sum_nonneg fun v _ => by
    split_ifs
    · positivity
    · exact le_rfl)]
  refine le_trans (Finset.sum_le_sum fun u _ => ?_) (ENNReal.sum_le_tsum U)
  rw [ENNReal.ofReal_sum_of_nonneg (fun v _ => by
    split_ifs
    · positivity
    · exact le_rfl)]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun v _ => ?_)) (ENNReal.sum_le_tsum U)
  split_ifs
  · rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le,
      show ((G.m u : ℝ) * G.m v) = ((G.m u * G.m v : ℝ≥0) : ℝ) by push_cast; ring,
      ENNReal.ofReal_coe_nnreal, ENNReal.coe_mul]
  · simp

/-- ENNReal form of the chaining inequality. -/
theorem chain_pointwise_ennreal (hconn : G.Connected) {p : ℝ} (hp : 1 ≤ p) (ρ t : ℕ)
    (ht : 1 ≤ t) (hρt : ρ ≤ t) {s r : ℝ} (hs : (2 * ρ + t : ℝ) ≤ s) {vlow : ℝ} (hv0 : 0 < vlow)
    (hv : ∀ z, vlow ≤ G.VB ρ z) (f : V → ℝ) (x y : V) (hxy : (G.dist x y : ℝ) ≤ r) :
    ENNReal.ofReal |f x - f y| ^ p ≤ ENNReal.ofReal (3 ^ (p - 1) * (r / t + 1) ^ (p - 1)) *
      (ENNReal.ofReal (1 / vlow) * G.Eball p ρ f x +
        ENNReal.ofReal (4 / vlow ^ 2) * G.Mball p s (r + ρ) f x y +
        ENNReal.ofReal (1 / vlow) * G.Eball p ρ f y) := by
  have hp0 : 0 < p := by linarith
  have hr0 : 0 ≤ r := le_trans (Nat.cast_nonneg _) hxy
  have h := G.chain_pointwise hconn hp ρ t ht hρt hs hv0 hv f x y hxy
  have hΛ : 0 ≤ 3 ^ (p - 1) * (r / t + 1) ^ (p - 1) := by positivity
  rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
  refine (ENNReal.ofReal_le_ofReal h).trans ?_
  rw [ofReal_split hΛ (Finset.sum_nonneg fun z _ => by positivity)
    (Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => by
      split_ifs
      · positivity
      · exact le_rfl)
    (Finset.sum_nonneg fun z _ => by positivity) hv0 (by positivity)]
  gcongr
  · exact G.ofReal_ballF_le hconn hp0 ρ f x (fun z => f x - f z) (fun z => rfl)
  · exact G.ofReal_mid_le hp0 _ s (r + ρ) f x y
  · exact G.ofReal_ballF_le hconn hp0 ρ f y (fun z => f z - f y) (fun z => abs_sub_comm _ _)

/-- `X_t(f) = ∑_{d(x,y) ≤ t} |f(x) - f(y)|^p m(x) m(y)`. -/
def Xfun (p t : ℝ) (f : V → ℝ) : ℝ≥0∞ :=
  ∑' x, ∑' y, if (G.dist x y : ℝ) ≤ t then
    ENNReal.ofReal |f x - f y| ^ p * ((G.m x : ℝ≥0∞) * G.m y) else 0

theorem Xfun_mono {p t t' : ℝ} (h : t ≤ t') (f : V → ℝ) : G.Xfun p t f ≤ G.Xfun p t' f := by
  refine tsum_le_tsum fun x => tsum_le_tsum fun y => ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (h1.trans h) h2
  · positivity
  · exact le_rfl

theorem Vol_eq_tsum (x : V) (r : ℝ) :
    G.Vol x r = ∑' y, if (G.dist x y : ℝ) ≤ r then (G.m y : ℝ≥0∞) else 0 := by
  simp only [Vol, ball, Set.indicator_apply, Set.mem_setOf_eq]

theorem X_le (hconn : G.Connected) {p : ℝ} (hp : 1 ≤ p) (ρ t : ℕ) (ht : 1 ≤ t) (hρt : ρ ≤ t)
    {s r : ℝ} (hs : (2 * ρ + t : ℝ) ≤ s) {vlow : ℝ} (hv0 : 0 < vlow)
    (hv : ∀ z, vlow ≤ G.VB ρ z) {Vr VR : ℝ≥0∞} (hVr : ∀ x, G.Vol x r ≤ Vr)
    (hVR : ∀ u, G.Vol u (r + ρ) ≤ VR) (f : V → ℝ) :
    G.Xfun p r f ≤ ENNReal.ofReal (3 ^ (p - 1) * (r / t + 1) ^ (p - 1)) *
      ((2 * ENNReal.ofReal (1 / vlow) * Vr + ENNReal.ofReal (4 / vlow ^ 2) * (VR * VR)) *
        G.Xfun p s f) := by
  have hρs : (ρ : ℝ) ≤ s := by
    have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    have : (0 : ℝ) ≤ ρ := Nat.cast_nonneg ρ
    linarith
  set Λ := ENNReal.ofReal (3 ^ (p - 1) * (r / t + 1) ^ (p - 1)) with hΛ
  set α := ENNReal.ofReal (1 / vlow) with hα
  set β := ENNReal.ofReal (4 / vlow ^ 2) with hβ
  set SA := ∑' x, ∑' y, if (G.dist x y : ℝ) ≤ r then
    G.Eball p ρ f x * ((G.m x : ℝ≥0∞) * G.m y) else 0 with hSA
  set SB := ∑' x, ∑' y, G.Mball p s (r + ρ) f x y * ((G.m x : ℝ≥0∞) * G.m y) with hSB
  set SC := ∑' x, ∑' y, if (G.dist x y : ℝ) ≤ r then
    G.Eball p ρ f y * ((G.m x : ℝ≥0∞) * G.m y) else 0 with hSC
  have step1 : G.Xfun p r f ≤ Λ * (α * SA + β * SB + α * SC) := by
    calc G.Xfun p r f ≤ ∑' x, ∑' y, Λ * (α * (if (G.dist x y : ℝ) ≤ r then
          G.Eball p ρ f x * ((G.m x : ℝ≥0∞) * G.m y) else 0) +
          β * (G.Mball p s (r + ρ) f x y * ((G.m x : ℝ≥0∞) * G.m y)) +
          α * (if (G.dist x y : ℝ) ≤ r then
          G.Eball p ρ f y * ((G.m x : ℝ≥0∞) * G.m y) else 0)) := by
          refine tsum_le_tsum fun x => tsum_le_tsum fun y => ?_
          split_ifs with h
          · calc ENNReal.ofReal |f x - f y| ^ p * ((G.m x : ℝ≥0∞) * G.m y)
                ≤ (Λ * (α * G.Eball p ρ f x + β * G.Mball p s (r + ρ) f x y +
                    α * G.Eball p ρ f y)) * ((G.m x : ℝ≥0∞) * G.m y) :=
                  by gcongr; exact G.chain_pointwise_ennreal hconn hp ρ t ht hρt hs hv0 hv f x y h
              _ = _ := by ring
          · positivity
      _ = Λ * (α * SA + β * SB + α * SC) := by
          simp only [ENNReal.tsum_mul_left, ENNReal.tsum_add]
          rfl
  have hEsum : ∑' x, (G.m x : ℝ≥0∞) * G.Eball p ρ f x ≤ G.Xfun p s f := by
    calc ∑' x, (G.m x : ℝ≥0∞) * G.Eball p ρ f x
        = ∑' x, ∑' z, if (G.dist x z : ℝ) ≤ ρ then
            ENNReal.ofReal |f x - f z| ^ p * ((G.m x : ℝ≥0∞) * G.m z) else 0 := by
          refine tsum_congr fun x => ?_
          rw [Eball, ← ENNReal.tsum_mul_left]
          refine tsum_congr fun z => ?_
          split_ifs
          · ring
          · simp
      _ ≤ G.Xfun p s f := G.Xfun_mono hρs f
  have hA : SA ≤ Vr * G.Xfun p s f := by
    calc SA = ∑' x, G.Eball p ρ f x * (G.m x : ℝ≥0∞) * G.Vol x r := by
          rw [hSA]
          refine tsum_congr fun x => ?_
          rw [G.Vol_eq_tsum, ← ENNReal.tsum_mul_left]
          refine tsum_congr fun y => ?_
          split_ifs
          · ring
          · simp
      _ ≤ ∑' x, G.Eball p ρ f x * (G.m x : ℝ≥0∞) * Vr :=
          tsum_le_tsum fun x => by gcongr; exact hVr x
      _ = Vr * ∑' x, (G.m x : ℝ≥0∞) * G.Eball p ρ f x := by
          rw [← ENNReal.tsum_mul_left]
          exact tsum_congr fun x => by ring
      _ ≤ Vr * G.Xfun p s f := by gcongr
  have hCA : SC = SA := by
    rw [hSC, hSA, ENNReal.tsum_comm]
    refine tsum_congr fun y => tsum_congr fun x => ?_
    rw [G.dist_comm' x y, mul_comm (G.m x : ℝ≥0∞)]
  have hB : SB ≤ VR * VR * G.Xfun p s f := by
    calc SB = ∑' x, ∑' y, ∑' u, ∑' v, (if (G.dist u v : ℝ) ≤ s ∧ (G.dist u x : ℝ) ≤ r + ρ ∧
          (G.dist u y : ℝ) ≤ r + ρ then
          ENNReal.ofReal |f u - f v| ^ p * ((G.m u : ℝ≥0∞) * G.m v) else 0) *
          ((G.m x : ℝ≥0∞) * G.m y) := by
          rw [hSB]
          refine tsum_congr fun x => tsum_congr fun y => ?_
          rw [Mball, ← ENNReal.tsum_mul_right]
          exact tsum_congr fun u => by rw [← ENNReal.tsum_mul_right]
      _ = ∑' u, ∑' v, ∑' x, ∑' y, (if (G.dist u v : ℝ) ≤ s ∧ (G.dist u x : ℝ) ≤ r + ρ ∧
          (G.dist u y : ℝ) ≤ r + ρ then
          ENNReal.ofReal |f u - f v| ^ p * ((G.m u : ℝ≥0∞) * G.m v) else 0) *
          ((G.m x : ℝ≥0∞) * G.m y) := by
          calc _ = ∑' x, ∑' u, ∑' y, ∑' v, (if (G.dist u v : ℝ) ≤ s ∧
                (G.dist u x : ℝ) ≤ r + ρ ∧ (G.dist u y : ℝ) ≤ r + ρ then
                ENNReal.ofReal |f u - f v| ^ p * ((G.m u : ℝ≥0∞) * G.m v) else 0) *
                ((G.m x : ℝ≥0∞) * G.m y) := tsum_congr fun x => ENNReal.tsum_comm
            _ = ∑' x, ∑' u, ∑' v, ∑' y, (if (G.dist u v : ℝ) ≤ s ∧
                (G.dist u x : ℝ) ≤ r + ρ ∧ (G.dist u y : ℝ) ≤ r + ρ then
                ENNReal.ofReal |f u - f v| ^ p * ((G.m u : ℝ≥0∞) * G.m v) else 0) *
                ((G.m x : ℝ≥0∞) * G.m y) :=
                tsum_congr fun x => tsum_congr fun u => ENNReal.tsum_comm
            _ = ∑' u, ∑' x, ∑' v, ∑' y, (if (G.dist u v : ℝ) ≤ s ∧
                (G.dist u x : ℝ) ≤ r + ρ ∧ (G.dist u y : ℝ) ≤ r + ρ then
                ENNReal.ofReal |f u - f v| ^ p * ((G.m u : ℝ≥0∞) * G.m v) else 0) *
                ((G.m x : ℝ≥0∞) * G.m y) := ENNReal.tsum_comm
            _ = _ := tsum_congr fun u => ENNReal.tsum_comm
      _ = ∑' u, ∑' v, (if (G.dist u v : ℝ) ≤ s then
          ENNReal.ofReal |f u - f v| ^ p * ((G.m u : ℝ≥0∞) * G.m v) else 0) *
          (G.Vol u (r + ρ) * G.Vol u (r + ρ)) := by
          refine tsum_congr fun u => tsum_congr fun v => ?_
          rw [G.Vol_eq_tsum, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
          refine tsum_congr fun x => ?_
          rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
          refine tsum_congr fun y => ?_
          by_cases h1 : (G.dist u v : ℝ) ≤ s <;> by_cases h2 : (G.dist u x : ℝ) ≤ r + ρ <;>
            by_cases h3 : (G.dist u y : ℝ) ≤ r + ρ <;> simp [h1, h2, h3] <;> ring
      _ ≤ ∑' u, ∑' v, (if (G.dist u v : ℝ) ≤ s then
          ENNReal.ofReal |f u - f v| ^ p * ((G.m u : ℝ≥0∞) * G.m v) else 0) * (VR * VR) :=
          tsum_le_tsum fun u => tsum_le_tsum fun v => by gcongr <;> exact hVR u
      _ = VR * VR * G.Xfun p s f := by
          rw [Xfun, ← ENNReal.tsum_mul_left]
          refine tsum_congr fun u => ?_
          rw [← ENNReal.tsum_mul_left]
          exact tsum_congr fun v => by ring
  calc G.Xfun p r f ≤ Λ * (α * SA + β * SB + α * SC) := step1
    _ ≤ Λ * (α * (Vr * G.Xfun p s f) + β * (VR * VR * G.Xfun p s f) +
        α * (Vr * G.Xfun p s f)) := by
        rw [hCA]
        gcongr
    _ = Λ * ((2 * α * Vr + β * (VR * VR)) * G.Xfun p s f) := by ring

theorem Vol_eq_ofReal_VB (hconn : G.Connected) (ρ : ℕ) (z : V) :
    G.Vol z ρ = ENNReal.ofReal (G.VB ρ z) := by
  rw [G.Vol_eq_tsum, tsum_eq_sum (s := G.ballF ρ z) (fun y hy => by
    rw [if_neg]
    intro h
    exact hy ((G.mem_ballF hconn).mpr (by exact_mod_cast h))),
    VB, ENNReal.ofReal_sum_of_nonneg (fun y _ => by positivity)]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [if_pos (by exact_mod_cast (G.mem_ballF hconn).mp hy), ENNReal.ofReal_coe_nnreal]

theorem m_le_VB (hconn : G.Connected) (ρ : ℕ) (z : V) : (G.m z : ℝ) ≤ G.VB ρ z := by
  unfold VB
  have hz : z ∈ G.ballF ρ z := (G.mem_ballF hconn).mpr (by rw [dist_self']; exact Nat.zero_le _)
  exact Finset.single_le_sum (f := fun y => (G.m y : ℝ)) (fun y _ => by positivity) hz

theorem Bfun_rpow (p r : ℝ) (hp : 0 < p) (f : V → ℝ) :
    G.Bfun p r f ^ p = ∑' x, (G.m x : ℝ≥0∞) / G.Vol x r *
      ∑' y, if (G.dist x y : ℝ) ≤ r then ENNReal.ofReal |f x - f y| ^ p * (G.m y : ℝ≥0∞)
        else 0 := by
  rw [Bfun, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]
  simp only [ball, Set.indicator_apply, Set.mem_setOf_eq]

theorem Bfun_rpow_le {p r : ℝ} (hp : 0 < p) {L : ℝ≥0∞} (hL : ∀ x, L ≤ G.Vol x r) (f : V → ℝ) :
    G.Bfun p r f ^ p ≤ L⁻¹ * G.Xfun p r f := by
  rw [G.Bfun_rpow p r hp, Xfun, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun x => ?_
  calc (G.m x : ℝ≥0∞) / G.Vol x r * ∑' y, (if (G.dist x y : ℝ) ≤ r then
        ENNReal.ofReal |f x - f y| ^ p * (G.m y : ℝ≥0∞) else 0)
      ≤ (G.m x : ℝ≥0∞) / L * ∑' y, (if (G.dist x y : ℝ) ≤ r then
        ENNReal.ofReal |f x - f y| ^ p * (G.m y : ℝ≥0∞) else 0) := by
        gcongr
        exact hL x
    _ = _ := by
        rw [div_eq_mul_inv, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun y => ?_
        split_ifs
        · ring
        · simp

theorem Xfun_le_Bfun {p r : ℝ} (hp : 0 < p) {U : ℝ≥0∞} (hU : ∀ x, G.Vol x r ≤ U) (hUt : U ≠ ⊤)
    (hV0 : ∀ x, G.Vol x r ≠ 0) (f : V → ℝ) : G.Xfun p r f ≤ U * G.Bfun p r f ^ p := by
  rw [G.Bfun_rpow p r hp, Xfun, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun x => ?_
  have hVt : G.Vol x r ≠ ⊤ := ne_top_of_le_ne_top hUt (hU x)
  have hm : (G.m x : ℝ≥0∞) ≤ U * ((G.m x : ℝ≥0∞) / G.Vol x r) := by
    calc (G.m x : ℝ≥0∞) = (G.m x : ℝ≥0∞) / G.Vol x r * G.Vol x r :=
          (ENNReal.div_mul_cancel (hV0 x) hVt).symm
      _ ≤ (G.m x : ℝ≥0∞) / G.Vol x r * U := by gcongr; exact hU x
      _ = _ := mul_comm _ _
  calc ∑' y, (if (G.dist x y : ℝ) ≤ r then
        ENNReal.ofReal |f x - f y| ^ p * ((G.m x : ℝ≥0∞) * G.m y) else 0)
      = (G.m x : ℝ≥0∞) * ∑' y, (if (G.dist x y : ℝ) ≤ r then
        ENNReal.ofReal |f x - f y| ^ p * (G.m y : ℝ≥0∞) else 0) := by
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun y => ?_
        split_ifs
        · ring
        · simp
    _ ≤ U * ((G.m x : ℝ≥0∞) / G.Vol x r) * ∑' y, (if (G.dist x y : ℝ) ≤ r then
        ENNReal.ofReal |f x - f y| ^ p * (G.m y : ℝ≥0∞) else 0) := by gcongr
    _ = _ := by ring

/-- Core of Theorem D: `X_r ≤ K (r/s)^{p-1+2d_f} X_s` for given chain parameters. -/
theorem Xr_le_Xs (hconn : G.Connected) {p df : ℝ} (hp : 1 ≤ p) (hdf : 0 < df)
    {CV : ℝ≥0} {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hVol : ∀ x (R : ℝ), 1 ≤ R → G.Vol x R ≤ ENNReal.ofReal (CV * R ^ df))
    {s r : ℝ} (hs1 : 1 ≤ s) (hsr : s ≤ r) (ρ t : ℕ) (ht : 1 ≤ t) (hρt : ρ ≤ t)
    (hs : (2 * ρ + t : ℝ) ≤ s) (hts : s / 6 ≤ t) (hv : ∀ z, c₁ * s ^ df ≤ G.VB ρ z)
    (f : V → ℝ) :
    G.Xfun p r f ≤ ENNReal.ofReal (3 ^ (p - 1) * 7 ^ (p - 1) *
      (2 * CV / c₁ + 4 * CV ^ 2 * ((2 : ℝ) ^ df) ^ 2 / c₁ ^ 2) *
        (r / s) ^ (p - 1 + 2 * df)) * G.Xfun p s f := by
  have hs0 : 0 < s := by linarith
  have hr0 : 0 < r := by linarith
  have hp1 : 0 ≤ p - 1 := by linarith
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
  have hρ0 : (0 : ℝ) ≤ ρ := Nat.cast_nonneg ρ
  have hρs : (ρ : ℝ) ≤ s := by linarith
  set S := s ^ df with hSdef
  have hS : 0 < S := Real.rpow_pos_of_pos hs0 df
  set vlow := c₁ * S with hvl
  have hv0 : 0 < vlow := mul_pos hc₁ hS
  have hX := G.X_le hconn hp ρ t ht hρt hs hv0 hv (Vr := ENNReal.ofReal (CV * r ^ df))
    (VR := ENNReal.ofReal (CV * (r + ρ) ^ df)) (fun x => hVol x r (by linarith))
    (fun u => hVol u (r + ρ) (by linarith)) f
  refine hX.trans ?_
  set q := r / s with hq
  have hq1 : 1 ≤ q := by rw [hq, le_div_iff₀ hs0]; linarith
  have hrq : r = q * s := by rw [hq, div_mul_cancel₀ _ hs0.ne']
  set Λ := 3 ^ (p - 1) * (r / t + 1) ^ (p - 1) with hΛ
  have hΛ0 : 0 ≤ Λ := by positivity
  have hrdf : r ^ df = q ^ df * S := by
    rw [hrq, Real.mul_rpow (by linarith) hs0.le]
  have hqdf : 1 ≤ q ^ df := Real.one_le_rpow hq1 hdf.le
  -- collect the constant
  have hA : 0 ≤ (CV : ℝ) * (r + ρ) ^ df := by positivity
  have hconst : ENNReal.ofReal (Λ * (2 * (1 / vlow) * (CV * r ^ df) +
      4 / vlow ^ 2 * ((CV * (r + ρ) ^ df) * (CV * (r + ρ) ^ df)))) * G.Xfun p s f =
      ENNReal.ofReal Λ * ((2 * ENNReal.ofReal (1 / vlow) *
      ENNReal.ofReal (CV * r ^ df) + ENNReal.ofReal (4 / vlow ^ 2) *
        (ENNReal.ofReal (CV * (r + ρ) ^ df) * ENNReal.ofReal (CV * (r + ρ) ^ df))) *
          G.Xfun p s f) := by
    rw [ENNReal.ofReal_mul hΛ0, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (p := 2 * (1 / vlow)) (by positivity),
      ENNReal.ofReal_mul (p := 2) (by norm_num), ENNReal.ofReal_ofNat,
      ENNReal.ofReal_mul (p := 4 / vlow ^ 2) (by positivity),
      ENNReal.ofReal_mul (p := (CV : ℝ) * (r + ρ) ^ df) hA]
    ring
  rw [← hconst]
  gcongr ?_ * _
  apply ENNReal.ofReal_le_ofReal
  -- the real inequality
  have hΛle : Λ ≤ 3 ^ (p - 1) * 7 ^ (p - 1) * q ^ (p - 1) := by
    have h1 : r / t ≤ 6 * q := by
      rw [div_le_iff₀ ht0, hq]
      have : r / s * t ≥ r / s * (s / 6) := by
        exact mul_le_mul_of_nonneg_left hts (div_nonneg hr0.le hs0.le)
      have e : r / s * (s / 6) = r / 6 := by field_simp
      nlinarith
    have h2 : r / t + 1 ≤ 7 * q := by linarith
    rw [hΛ, mul_assoc, ← Real.mul_rpow (x := 7) (y := q) (by norm_num) (by linarith)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) h2 hp1) (by positivity)
  have hT1 : 2 * (1 / vlow) * (CV * r ^ df) = 2 * CV / c₁ * q ^ df := by
    rw [hrdf, hvl]
    field_simp
    try ring
  have hrρ : (r + ρ) ^ df ≤ (2 : ℝ) ^ df * (q ^ df * S) := by
    rw [← hrdf, ← Real.mul_rpow (by norm_num) hr0.le]
    exact Real.rpow_le_rpow (by linarith) (by linarith) hdf.le
  have hT2 : 4 / vlow ^ 2 * ((CV * (r + ρ) ^ df) * (CV * (r + ρ) ^ df)) ≤
      4 * CV ^ 2 * ((2 : ℝ) ^ df) ^ 2 / c₁ ^ 2 * (q ^ df) ^ 2 := by
    have hA : 0 ≤ (r + ρ) ^ df := Real.rpow_nonneg (by linarith) _
    calc 4 / vlow ^ 2 * ((CV * (r + ρ) ^ df) * (CV * (r + ρ) ^ df))
        ≤ 4 / vlow ^ 2 * ((CV * ((2 : ℝ) ^ df * (q ^ df * S))) *
            (CV * ((2 : ℝ) ^ df * (q ^ df * S)))) := by gcongr
      _ = 4 * CV ^ 2 * ((2 : ℝ) ^ df) ^ 2 / c₁ ^ 2 * (q ^ df) ^ 2 := by
          rw [hvl]
          field_simp
          try ring
  have hexp : q ^ (p - 1 + 2 * df) = q ^ (p - 1) * (q ^ df) ^ 2 := by
    rw [Real.rpow_add (by linarith), show 2 * df = df * ((2 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_mul (by linarith), Real.rpow_natCast]
  have hq2 : q ^ df ≤ (q ^ df) ^ 2 := by nlinarith
  calc Λ * (2 * (1 / vlow) * (CV * r ^ df) +
        4 / vlow ^ 2 * ((CV * (r + ρ) ^ df) * (CV * (r + ρ) ^ df)))
      ≤ (3 ^ (p - 1) * 7 ^ (p - 1) * q ^ (p - 1)) * (2 * CV / c₁ * q ^ df +
          4 * CV ^ 2 * ((2 : ℝ) ^ df) ^ 2 / c₁ ^ 2 * (q ^ df) ^ 2) := by
        rw [hT1]
        gcongr
    _ ≤ (3 ^ (p - 1) * 7 ^ (p - 1) * q ^ (p - 1)) * (2 * CV / c₁ * (q ^ df) ^ 2 +
          4 * CV ^ 2 * ((2 : ℝ) ^ df) ^ 2 / c₁ ^ 2 * (q ^ df) ^ 2) := by gcongr
    _ = _ := by rw [hexp]; ring

end BallAux

/-- Core of Theorem D: `X_r ≤ K (r/s)^{p-1+2d_f} X_s` for real `1 ≤ s ≤ r`. -/
theorem Xfun_scale (hconn : G.Connected) {df : ℝ} (hdf : 0 < df)
    (hm : ∃ m₀ : ℝ≥0, 0 < m₀ ∧ ∀ x, m₀ ≤ G.m x) (hV : G.VolGrowth df)
    {p : ℝ} (hp : 1 ≤ p) :
    ∃ Kx : ℝ, 0 ≤ Kx ∧ ∀ (f : V → ℝ) (r s : ℝ), 1 ≤ s → s ≤ r → G.Xfun p r f ≤
      ENNReal.ofReal (Kx * (r / s) ^ (p - 1 + 2 * df)) * G.Xfun p s f := by
  classical
  obtain ⟨m₀, hm₀, hmle⟩ := hm
  obtain ⟨cV, CV, hcV, hVG⟩ := hV
  have hp0 : 0 < p := by linarith
  have hm₀' : (0 : ℝ) < m₀ := by exact_mod_cast hm₀
  have hcV' : (0 : ℝ) < cV := by exact_mod_cast hcV
  set c₁ : ℝ := min ((m₀ : ℝ) / 3 ^ df) ((cV : ℝ) / 6 ^ df) with hc₁
  have hc₁0 : 0 < c₁ := lt_min (by positivity) (by positivity)
  have hVolU : ∀ x (R : ℝ), 1 ≤ R → G.Vol x R ≤ ENNReal.ofReal (CV * R ^ df) := by
    intro x R hR
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_coe_nnreal]
    exact (hVG x R hR).2
  have hVolL : ∀ x (R : ℝ), 1 ≤ R → ENNReal.ofReal (cV * R ^ df) ≤ G.Vol x R := by
    intro x R hR
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_coe_nnreal]
    exact (hVG x R hR).1
  set Kx : ℝ := 3 ^ (p - 1) * 7 ^ (p - 1) *
    (2 * CV / c₁ + 4 * CV ^ 2 * ((2 : ℝ) ^ df) ^ 2 / c₁ ^ 2) with hKx
  have hKx0 : 0 ≤ Kx := by positivity
  refine ⟨Kx, hKx0, fun f r s hs1 hsr => ?_⟩
  by_cases hs3 : s < 3
  · refine G.Xr_le_Xs hconn hp hdf hc₁0 hVolU hs1 hsr 0 1 le_rfl (Nat.zero_le 1)
      (by push_cast; linarith) (by push_cast; linarith) (fun z => ?_) f
    calc c₁ * s ^ df ≤ ((m₀ : ℝ) / 3 ^ df) * 3 ^ df :=
          mul_le_mul (min_le_left _ _) (Real.rpow_le_rpow (by linarith) hs3.le hdf.le)
            (by positivity) (by positivity)
      _ = m₀ := div_mul_cancel₀ _ (by positivity)
      _ ≤ G.m z := by exact_mod_cast hmle z
      _ ≤ G.VB 0 z := G.m_le_VB hconn 0 z
  · push_neg at hs3
    set n := ⌊s / 3⌋₊ with hn
    have hn1 : 1 ≤ n := Nat.le_floor (by norm_num; linarith)
    have hn_le : (n : ℝ) ≤ s / 3 := Nat.floor_le (by positivity)
    have hn_gt : s / 3 < n + 1 := Nat.lt_floor_add_one _
    have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hns : s / 6 ≤ n := by
      rcases le_or_gt 6 s with h6 | h6
      · linarith
      · linarith
    refine G.Xr_le_Xs hconn hp hdf hc₁0 hVolU hs1 hsr n n hn1 le_rfl (by linarith) hns
      (fun z => ?_) f
    have h1 : ENNReal.ofReal (cV * (n : ℝ) ^ df) ≤ ENNReal.ofReal (G.VB n z) := by
      rw [← G.Vol_eq_ofReal_VB hconn]
      exact hVolL z n hn1'
    have h2 : (cV : ℝ) * (n : ℝ) ^ df ≤ G.VB n z :=
      (ENNReal.ofReal_le_ofReal_iff (G.VB_pos hconn n z).le).mp h1
    calc c₁ * s ^ df ≤ ((cV : ℝ) / 6 ^ df) * s ^ df :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = cV * (s / 6) ^ df := by
          rw [Real.div_rpow (by linarith) (by norm_num)]
          field_simp
      _ ≤ cV * (n : ℝ) ^ df := by gcongr
      _ ≤ G.VB n z := h2

/-- [T1] Theorem D / `thm:BL-WM`: weak monotonicity of ball averages with
exponent `σ_p = 1 + (d_f - 1)/p`. -/
theorem ball_weakMonotone (hconn : G.Connected) {df : ℝ} (hdf : 0 < df)
    (hm : ∃ m₀ : ℝ≥0, 0 < m₀ ∧ ∀ x, m₀ ≤ G.m x) (hV : G.VolGrowth df)
    {p : ℝ} (hp : 1 ≤ p) :
    ∃ C : ℝ≥0, ∀ f : V → ℝ, MemEllp G.m p f → ∀ r s : ℝ, 1 ≤ s → s ≤ r →
      ENNReal.ofReal (s ^ sigma p df) * G.Bfun p r f ≤
        C * ENNReal.ofReal (r ^ sigma p df) * G.Bfun p s f := by
  classical
  obtain ⟨Kx, hKx0, hcore⟩ := G.Xfun_scale hconn hdf hm hV hp
  obtain ⟨m₀, hm₀, hmle⟩ := hm
  obtain ⟨cV, CV, hcV, hVG⟩ := hV
  have hp0 : 0 < p := by linarith
  have hcV' : (0 : ℝ) < cV := by exact_mod_cast hcV
  have hVolU : ∀ x (R : ℝ), 1 ≤ R → G.Vol x R ≤ ENNReal.ofReal (CV * R ^ df) := by
    intro x R hR
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_coe_nnreal]
    exact (hVG x R hR).2
  have hVolL : ∀ x (R : ℝ), 1 ≤ R → ENNReal.ofReal (cV * R ^ df) ≤ G.Vol x R := by
    intro x R hR
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_coe_nnreal]
    exact (hVG x R hR).1
  set K : ℝ := Kx * CV / cV with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨K.toNNReal ^ (1 / p), fun f _ r s hs1 hsr => ?_⟩
  have hs0 : 0 < s := by linarith
  have hr1 : 1 ≤ r := hs1.trans hsr
  have hr0 : 0 < r := by linarith
  set P := sigma p df * p with hP
  have hPe : P = p + df - 1 := by
    rw [hP, sigma]
    field_simp
    ring
  rw [← ENNReal.rpow_le_rpow_iff hp0, ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
    ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
  have hCp : ((K.toNNReal ^ (1 / p) : ℝ≥0) : ℝ≥0∞) ^ p = ENNReal.ofReal K := by
    rw [ENNReal.coe_rpow_of_nonneg _ (by positivity), ← ENNReal.rpow_mul,
      one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
    rfl
  have hsσ : ENNReal.ofReal (s ^ sigma p df) ^ p = ENNReal.ofReal (s ^ P) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le, ← Real.rpow_mul hs0.le]
  have hrσ : ENNReal.ofReal (r ^ sigma p df) ^ p = ENNReal.ofReal (r ^ P) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le, ← Real.rpow_mul hr0.le]
  rw [hCp, hsσ, hrσ]
  have hB1 := G.Bfun_rpow_le hp0 (L := ENNReal.ofReal (cV * r ^ df)) (fun x => hVolL x r hr1) f
  have hX := hcore f r s hs1 hsr
  have hV0 : ∀ x, G.Vol x s ≠ 0 := fun x =>
    (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by positivity)) (hVolL x s hs1)).ne'
  have hB2 := G.Xfun_le_Bfun hp0 (fun x => hVolU x s hs1) ENNReal.ofReal_ne_top hV0 f
  have hscal : ENNReal.ofReal (s ^ P) * ((ENNReal.ofReal (cV * r ^ df))⁻¹ *
      (ENNReal.ofReal (Kx * (r / s) ^ (p - 1 + 2 * df)) * ENNReal.ofReal (CV * s ^ df))) =
      ENNReal.ofReal K * ENNReal.ofReal (r ^ P) := by
    have h1 : 0 < (cV : ℝ) * r ^ df := by positivity
    rw [← ENNReal.ofReal_inv_of_pos h1,
      ← ENNReal.ofReal_mul (p := Kx * (r / s) ^ (p - 1 + 2 * df)) (by positivity),
      ← ENNReal.ofReal_mul (p := ((cV : ℝ) * r ^ df)⁻¹) (by positivity),
      ← ENNReal.ofReal_mul (p := s ^ P) (by positivity), ← ENNReal.ofReal_mul hK0]
    congr 1
    have hsP : s ^ P ≠ 0 := (Real.rpow_pos_of_pos hs0 _).ne'
    have hsd : s ^ df ≠ 0 := (Real.rpow_pos_of_pos hs0 _).ne'
    have hrd : r ^ df ≠ 0 := (Real.rpow_pos_of_pos hr0 _).ne'
    have hcv : (cV : ℝ) ≠ 0 := hcV'.ne'
    rw [Real.div_rpow hr0.le hs0.le, show p - 1 + 2 * df = P + df by rw [hPe]; ring,
      Real.rpow_add hr0, Real.rpow_add hs0, hK]
    field_simp
    try ring
  calc ENNReal.ofReal (s ^ P) * G.Bfun p r f ^ p
      ≤ ENNReal.ofReal (s ^ P) * ((ENNReal.ofReal (cV * r ^ df))⁻¹ *
          (ENNReal.ofReal (Kx * (r / s) ^ (p - 1 + 2 * df)) *
            (ENNReal.ofReal (CV * s ^ df) * G.Bfun p s f ^ p))) := by
        gcongr
        refine hB1.trans ?_
        gcongr
        exact hX.trans (by gcongr)
    _ = ENNReal.ofReal (s ^ P) * ((ENNReal.ofReal (cV * r ^ df))⁻¹ *
          (ENNReal.ofReal (Kx * (r / s) ^ (p - 1 + 2 * df)) * ENNReal.ofReal (CV * s ^ df))) *
            G.Bfun p s f ^ p := by ring
    _ = _ := by rw [hscal]


/-! ## Section 5.3: comparison with heat kernel functionals under (LB) + (SG) [T1] -/

section BallHeat

variable [DecidableEq V]

theorem exists_two_pow_ge (d R : ℝ) (hR : 0 < R) : ∃ j : ℕ, d ≤ 2 ^ j * R := by
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (d / R) (by norm_num : (1 : ℝ) < 2)
  refine ⟨j, ?_⟩
  rw [div_lt_iff₀ hR] at hj
  exact hj.le

/-- Dyadic annulus index: the least `j` with `d(x,y) ≤ 2^j R`. -/
noncomputable def jIdx (R : ℝ) (x y : V) : ℕ :=
  if h : 0 < R then Nat.find (exists_two_pow_ge (G.dist x y) R h) else 0

theorem dist_le_jIdx {R : ℝ} (hR : 0 < R) (x y : V) :
    (G.dist x y : ℝ) ≤ 2 ^ (G.jIdx R x y) * R := by
  unfold jIdx
  rw [dif_pos hR]
  exact Nat.find_spec (exists_two_pow_ge _ R hR)

theorem lt_dist_of_jIdx {R : ℝ} (hR : 0 < R) (x y : V) (hj : 1 ≤ G.jIdx R x y) :
    2 ^ (G.jIdx R x y - 1) * R < G.dist x y := by
  unfold jIdx at hj ⊢
  rw [dif_pos hR] at hj ⊢
  have := Nat.find_min (exists_two_pow_ge (G.dist x y : ℝ) R hR)
    (by omega : Nat.find (exists_two_pow_ge (G.dist x y : ℝ) R hR) - 1 <
      Nat.find (exists_two_pow_ge (G.dist x y : ℝ) R hR))
  push_neg at this
  exact this

/-- `e^{-c (2^i)^θ} (2^{i+1})^e ≤ M 2^{-(i+1)}` with `M = K! 2^K / c^K`, `K = ⌈e⌉₊ + 1`. -/
theorem exp_two_pow_bound_expl {c θ e : ℝ} (hc : 0 < c) (hθ : 1 ≤ θ) (he : 0 ≤ e) (i : ℕ) :
    Real.exp (-c * ((2 : ℝ) ^ i) ^ θ) * ((2 : ℝ) ^ (i + 1)) ^ e ≤
      ((⌈e⌉₊ + 1).factorial : ℝ) * 2 ^ (⌈e⌉₊ + 1) / c ^ (⌈e⌉₊ + 1) * (1 / 2) ^ (i + 1) := by
  set k := ⌈e⌉₊ with hk
  set K := k + 1 with hK
  have h2i : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
  have hy : (2 : ℝ) ^ i ≤ ((2 : ℝ) ^ i) ^ θ := by
    simpa using Real.rpow_le_rpow_of_exponent_le h2i hθ
  have hy0 : 0 < ((2 : ℝ) ^ i) ^ θ := by positivity
  have hexp : Real.exp (-c * ((2 : ℝ) ^ i) ^ θ) ≤ (K.factorial : ℝ) / (c ^ K * ((2 : ℝ) ^ i) ^ K) := by
    have h1 := Real.pow_div_factorial_le_exp _ (le_of_lt (mul_pos hc hy0)) K
    have h3 : (c * (2 : ℝ) ^ i) ^ K ≤ (c * ((2 : ℝ) ^ i) ^ θ) ^ K :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hy hc.le) K
    rw [neg_mul, Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
    have h4 : (c * (2 : ℝ) ^ i) ^ K ≤ Real.exp (c * ((2 : ℝ) ^ i) ^ θ) * K.factorial := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < K.factorial)).mp h1
      linarith [h3]
    rw [mul_pow] at h4
    linarith
  have hpow : ((2 : ℝ) ^ (i + 1)) ^ e ≤ (2 : ℝ) ^ ((i + 1) * k) := by
    calc ((2 : ℝ) ^ (i + 1)) ^ e ≤ ((2 : ℝ) ^ (i + 1)) ^ (k : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) (Nat.le_ceil e)
      _ = (2 : ℝ) ^ ((i + 1) * k) := by rw [Real.rpow_natCast, ← pow_mul]
  calc Real.exp (-c * ((2 : ℝ) ^ i) ^ θ) * ((2 : ℝ) ^ (i + 1)) ^ e
      ≤ (K.factorial : ℝ) / (c ^ K * ((2 : ℝ) ^ i) ^ K) * (2 : ℝ) ^ ((i + 1) * k) :=
        mul_le_mul hexp hpow (by positivity) (by positivity)
    _ = (K.factorial : ℝ) * 2 ^ K / c ^ K * (1 / 2) ^ (i + 1) := by
        have e1 : (2 : ℝ) ^ ((i + 1) * k) * 2 ^ (i + 1) = 2 ^ K * ((2 : ℝ) ^ i) ^ K := by
          rw [← pow_mul, ← pow_add, ← pow_add, hK]
          congr 1
          ring
        have hZ : (2 : ℝ) ^ (i + 1) * (1 / 2) ^ (i + 1) = 1 := by
          rw [← mul_pow]
          norm_num
        have hc' : c ^ K ≠ 0 := by positivity
        have hX : ((2 : ℝ) ^ i) ^ K ≠ 0 := by positivity
        rw [div_mul_eq_mul_div, div_eq_iff (mul_ne_zero hc' hX)]
        calc (K.factorial : ℝ) * 2 ^ ((i + 1) * k)
            = (K.factorial : ℝ) * 2 ^ ((i + 1) * k) * ((2 : ℝ) ^ (i + 1) * (1 / 2) ^ (i + 1)) := by
              rw [hZ, mul_one]
          _ = (K.factorial : ℝ) * (2 ^ K * ((2 : ℝ) ^ i) ^ K) * (1 / 2) ^ (i + 1) := by
              rw [← e1]
              ring
          _ = _ := by
              field_simp

/-- `e^{-c (2^i)^θ} (2^{i+1})^e ≤ M 2^{-(i+1)}`. -/
theorem exp_two_pow_bound {c θ e : ℝ} (hc : 0 < c) (hθ : 1 ≤ θ) (he : 0 ≤ e) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ i : ℕ, Real.exp (-c * ((2 : ℝ) ^ i) ^ θ) * ((2 : ℝ) ^ (i + 1)) ^ e ≤
      M * (1 / 2) ^ (i + 1) :=
  ⟨_, by positivity, fun i => exp_two_pow_bound_expl hc hθ he i⟩

/-- Upper heat kernel bound summed over dyadic annuli. -/
theorem NH_rpow_le_annuli {df dw : ℝ} (hSG : G.SubGaussian df dw) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ n : ℕ, 1 ≤ n → ∀ (p : ℝ), 0 < p → ∀ f : V → ℝ,
      G.NH p n f ^ p ≤ ENNReal.ofReal (c₁ * ((n : ℝ) ^ (1 / dw)) ^ (-df)) *
        ∑' j : ℕ, ENNReal.ofReal (if j = 0 then 1 else
          Real.exp (-c₂ * ((2 : ℝ) ^ (j - 1)) ^ (dw / (dw - 1)))) *
            G.Xfun p (2 ^ j * (n : ℝ) ^ (1 / dw)) f := by
  obtain ⟨hdf, hdw, c₁, c₂, c₃, c₄, h1, h2, h3, h4, hup, hlow⟩ := hSG
  refine ⟨c₁, c₂, h1, h2, fun n hn p hp f => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set R := (n : ℝ) ^ (1 / dw) with hRdef
  have hR : 0 < R := Real.rpow_pos_of_pos hn0 _
  set θ := dw / (dw - 1) with hθ
  have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (by linarith)
  set b : ℕ → ℝ := fun j => if j = 0 then 1 else Real.exp (-c₂ * ((2 : ℝ) ^ (j - 1)) ^ θ) with hb
  have hb0 : ∀ j, 0 ≤ b j := fun j => by simp only [hb]; split_ifs <;> positivity
  have hnR : (n : ℝ) ^ (-(df / dw)) = R ^ (-df) := by
    rw [hRdef, ← Real.rpow_mul hn0.le]
    congr 1
    ring
  have hk : ∀ x y, (G.heatKernel n x y : ℝ) ≤ c₁ * R ^ (-df) * b (G.jIdx R x y) := by
    intro x y
    refine (hup n hn x y).trans ?_
    rw [hnR]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    simp only [hb]
    split_ifs with hj
    · rw [Real.exp_le_one_iff]
      have : 0 ≤ ((G.dist x y : ℝ) / R) ^ θ := by positivity
      nlinarith
    · apply Real.exp_le_exp.mpr
      have hlt := G.lt_dist_of_jIdx hR x y (by omega)
      have h5 : (2 : ℝ) ^ (G.jIdx R x y - 1) ≤ (G.dist x y : ℝ) / R := by
        rw [le_div_iff₀ hR]
        exact hlt.le
      have h6 := Real.rpow_le_rpow (by positivity) h5 hθ0
      nlinarith
  rw [G.NH_rpow_eq hp]
  set A := ENNReal.ofReal (c₁ * R ^ (-df)) with hA
  set F : V → V → ℝ≥0∞ := fun x y => ENNReal.ofReal |f x - f y| ^ p * ((G.m x : ℝ≥0∞) * G.m y)
    with hF
  calc ∑' x, ∑' y, ENNReal.ofReal |f x - f y| ^ p *
        (G.heatK n x y * (G.m x : ℝ≥0∞) * (G.m y : ℝ≥0∞))
      ≤ ∑' x, ∑' y, A * (ENNReal.ofReal (b (G.jIdx R x y)) * F x y) := by
        refine tsum_le_tsum fun x => tsum_le_tsum fun y => ?_
        have : G.heatK n x y ≤ A * ENNReal.ofReal (b (G.jIdx R x y)) := by
          rw [hA, ← ENNReal.ofReal_mul (by positivity)]
          simp only [heatK]
          rw [← ENNReal.ofReal_coe_nnreal]
          exact ENNReal.ofReal_le_ofReal (hk x y)
        calc ENNReal.ofReal |f x - f y| ^ p * (G.heatK n x y * (G.m x : ℝ≥0∞) * (G.m y : ℝ≥0∞))
            ≤ ENNReal.ofReal |f x - f y| ^ p *
                (A * ENNReal.ofReal (b (G.jIdx R x y)) * (G.m x : ℝ≥0∞) * (G.m y : ℝ≥0∞)) := by
              gcongr
          _ = _ := by simp only [hF]; ring
    _ = ∑' x, ∑' y, ∑' j : ℕ,
          (if j = G.jIdx R x y then A * (ENNReal.ofReal (b j) * F x y) else 0) := by
        refine tsum_congr fun x => tsum_congr fun y => ?_
        exact (tsum_ite_eq (G.jIdx R x y) (fun j => A * (ENNReal.ofReal (b j) * F x y))).symm
    _ = ∑' j : ℕ, ∑' x, ∑' y,
          (if j = G.jIdx R x y then A * (ENNReal.ofReal (b j) * F x y) else 0) := by
        calc _ = ∑' x, ∑' j : ℕ, ∑' y,
              (if j = G.jIdx R x y then A * (ENNReal.ofReal (b j) * F x y) else 0) :=
              tsum_congr fun x => ENNReal.tsum_comm
          _ = _ := ENNReal.tsum_comm
    _ = A * ∑' j : ℕ, ENNReal.ofReal (b j) * ∑' x, ∑' y,
          (if G.jIdx R x y = j then F x y else 0) := by
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun j => ?_
        rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun x => ?_
        rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun y => ?_
        by_cases h : j = G.jIdx R x y
        · rw [if_pos h, if_pos h.symm]
        · rw [if_neg h, if_neg (Ne.symm h)]
          simp
    _ ≤ A * ∑' j : ℕ, ENNReal.ofReal (b j) * G.Xfun p (2 ^ j * R) f := by
        refine mul_le_mul_of_nonneg_left (tsum_le_tsum fun j =>
          mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
        unfold Xfun
        refine tsum_le_tsum fun x => tsum_le_tsum fun y => ?_
        by_cases h1 : G.jIdx R x y = j
        · have hd : (G.dist x y : ℝ) ≤ 2 ^ j * R := h1 ▸ G.dist_le_jIdx hR x y
          rw [if_pos h1, if_pos hd]
        · rw [if_neg h1]
          positivity

/-- `p_{2n}(x,y) ≥ c n^{-d_f/d_w}` for `d(x,y) ≤ n^{1/d_w}` (`eq:exact-HK-lower`). -/
theorem heatKernel_two_mul_ge {ε : ℝ≥0} (hLB : G.DiagLB ε) {df dw : ℝ}
    (hSG : G.SubGaussian df dw) :
    ∃ c₅ : ℝ, 0 < c₅ ∧ ∀ n : ℕ, 1 ≤ n → ∀ x y, (G.dist x y : ℝ) ≤ (n : ℝ) ^ (1 / dw) →
      c₅ * ((n : ℝ) ^ (1 / dw)) ^ (-df) ≤ (G.heatKernel (2 * n) x y : ℝ) := by
  obtain ⟨hdf, hdw, c₁, c₂, c₃, c₄, h1, h2, h3, h4, hup, hlow⟩ := hSG
  obtain ⟨hε, hεx⟩ := hLB
  have hε0 : (0 : ℝ) < ε := by exact_mod_cast hε
  refine ⟨ε / (1 + ε) * c₃ * Real.exp (-c₄) * 2 ^ (-(df / dw)), by positivity,
    fun n hn x y hxy => ?_⟩
  have hε1 : (ε : ℝ) ≤ 1 := by
    have := (hεx x).trans (G.trans_le_one x x)
    exact_mod_cast this
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  set k := 2 * n - 1 with hkdef
  have hk1 : 1 ≤ k := by omega
  have hkk : k + 1 = 2 * n := by omega
  have hnk : (n : ℝ) ≤ k := by exact_mod_cast (by omega : n ≤ k)
  have hk2 : (k : ℝ) ≤ 2 * n := by exact_mod_cast (by omega : k ≤ 2 * n)
  have hk0 : (0 : ℝ) < k := by linarith
  set R := (n : ℝ) ^ (1 / dw) with hR
  have hdw0 : 0 < dw := by linarith
  have hRn : R ≤ n := Real.rpow_le_self_of_one_le hn1 (by rw [div_le_one hdw0]; linarith)
  have hdk : G.dist x y ≤ k := by
    have : (G.dist x y : ℝ) ≤ k := by linarith
    exact_mod_cast this
  have hl := hlow k hk1 x y hdk
  rw [hkk] at hl
  have hRk : R ≤ (k : ℝ) ^ (1 / dw) := Real.rpow_le_rpow hn0.le hnk (by positivity)
  have hu : (G.dist x y : ℝ) / (k : ℝ) ^ (1 / dw) ≤ 1 := by
    rw [div_le_one (Real.rpow_pos_of_pos hk0 _)]
    linarith
  have hθ0 : 0 ≤ dw / (dw - 1) := div_nonneg hdw0.le (by linarith)
  have hexp : Real.exp (-c₄) ≤
      Real.exp (-c₄ * ((G.dist x y : ℝ) / (k : ℝ) ^ (1 / dw)) ^ (dw / (dw - 1))) := by
    apply Real.exp_le_exp.mpr
    have : ((G.dist x y : ℝ) / (k : ℝ) ^ (1 / dw)) ^ (dw / (dw - 1)) ≤ 1 :=
      Real.rpow_le_one (by positivity) hu hθ0
    nlinarith
  have hpow : (2 : ℝ) ^ (-(df / dw)) * R ^ (-df) ≤ (k : ℝ) ^ (-(df / dw)) := by
    have e : (2 : ℝ) ^ (-(df / dw)) * R ^ (-df) = (2 * n : ℝ) ^ (-(df / dw)) := by
      rw [Real.mul_rpow (by norm_num) hn0.le, hR, ← Real.rpow_mul hn0.le]
      congr 2
      ring
    rw [e]
    exact Real.rpow_le_rpow_of_nonpos hk0 hk2 (by
      have : 0 ≤ df / dw := div_nonneg hdf.le hdw0.le
      linarith)
  have hsucc := G.heatKernel_succ_ge ⟨hε, hεx⟩ k x y
  rw [hkk] at hsucc
  have hsucc' : (ε : ℝ) * G.heatKernel k x y ≤ G.heatKernel (2 * n) x y := by
    exact_mod_cast hsucc
  have hpk : (0 : ℝ) ≤ G.heatKernel k x y := by positivity
  have hp2 : (0 : ℝ) ≤ G.heatKernel (2 * n) x y := by positivity
  have hmain : (ε : ℝ) * (G.heatKernel k x y + G.heatKernel (2 * n) x y) ≤
      (1 + ε) * G.heatKernel (2 * n) x y := by nlinarith
  have hlow' : c₃ * ((2 : ℝ) ^ (-(df / dw)) * R ^ (-df)) * Real.exp (-c₄) ≤
      (G.heatKernel k x y : ℝ) + G.heatKernel (2 * n) x y := by
    refine le_trans ?_ hl
    have hA : 0 ≤ (2 : ℝ) ^ (-(df / dw)) * R ^ (-df) := by positivity
    calc c₃ * ((2 : ℝ) ^ (-(df / dw)) * R ^ (-df)) * Real.exp (-c₄)
        ≤ c₃ * (k : ℝ) ^ (-(df / dw)) * Real.exp (-c₄) := by gcongr
      _ ≤ _ := by gcongr
  have h1ε : (0 : ℝ) < 1 + ε := by linarith
  calc ε / (1 + ε) * c₃ * Real.exp (-c₄) * 2 ^ (-(df / dw)) * R ^ (-df)
      = ε / (1 + ε) * (c₃ * ((2 : ℝ) ^ (-(df / dw)) * R ^ (-df)) * Real.exp (-c₄)) := by ring
    _ ≤ ε / (1 + ε) * (G.heatKernel k x y + G.heatKernel (2 * n) x y) := by gcongr
    _ ≤ G.heatKernel (2 * n) x y := by
        rw [div_mul_eq_mul_div, div_le_iff₀ h1ε]
        linarith

theorem Xfun_le_NH_two_mul {ε : ℝ≥0} (hLB : G.DiagLB ε) {df dw : ℝ}
    (hSG : G.SubGaussian df dw) :
    ∃ c₅ : ℝ, 0 < c₅ ∧ ∀ n : ℕ, 1 ≤ n → ∀ (p : ℝ), 0 < p → ∀ f : V → ℝ,
      G.Xfun p ((n : ℝ) ^ (1 / dw)) f ≤
        ENNReal.ofReal ((c₅ * ((n : ℝ) ^ (1 / dw)) ^ (-df))⁻¹) * G.NH p (2 * n) f ^ p := by
  obtain ⟨c₅, hc₅, hlow⟩ := G.heatKernel_two_mul_ge hLB hSG
  refine ⟨c₅, hc₅, fun n hn p hp f => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set R := (n : ℝ) ^ (1 / dw) with hR
  have hR0 : 0 < R := Real.rpow_pos_of_pos hn0 _
  have hκ : 0 < c₅ * R ^ (-df) := mul_pos hc₅ (Real.rpow_pos_of_pos hR0 _)
  rw [G.NH_rpow_eq hp, Xfun, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun x => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun y => ?_
  split_ifs with h
  · have hk := hlow n hn x y h
    have h1 : 1 ≤ ENNReal.ofReal ((c₅ * R ^ (-df))⁻¹) * G.heatK (2 * n) x y := by
      simp only [heatK]
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
      rw [← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      rw [inv_mul_eq_div, le_div_iff₀ hκ, one_mul]
      exact hk
    calc ENNReal.ofReal |f x - f y| ^ p * ((G.m x : ℝ≥0∞) * G.m y)
        = 1 * (ENNReal.ofReal |f x - f y| ^ p * ((G.m x : ℝ≥0∞) * G.m y)) := (one_mul _).symm
      _ ≤ (ENNReal.ofReal ((c₅ * R ^ (-df))⁻¹) * G.heatK (2 * n) x y) *
          (ENNReal.ofReal |f x - f y| ^ p * ((G.m x : ℝ≥0∞) * G.m y)) := by gcongr
      _ = _ := by ring
  · positivity

theorem rpow_root_le {p : ℝ} (hp : 0 < p) {A B : ℝ≥0∞} {K : ℝ} (hK : 0 ≤ K)
    (h : A ^ p ≤ ENNReal.ofReal K * B ^ p) : A ≤ ENNReal.ofReal (K ^ (1 / p)) * B := by
  rw [← ENNReal.rpow_le_rpow_iff hp, ENNReal.mul_rpow_of_nonneg _ _ hp.le,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) hp.le, ← Real.rpow_mul hK,
    one_div_mul_cancel hp.ne', Real.rpow_one]
  exact h

/-- [T1] `thm:ball-heat-comparison`, first part: `𝒩^H_{p,n} ≃ ℬ_{p,n^{1/d_w}}` under (LB) and
(SG). Here (V_{d_f}) and `inf m > 0` are assumed explicitly (they follow from (LB) + (SG),
`prop:volume-growth`). -/
theorem ball_heat_comparison' (hconn : G.Connected) {ε : ℝ≥0} (hLB : G.DiagLB ε) {df dw : ℝ}
    (hSG : G.SubGaussian df dw) (hm : ∃ m₀ : ℝ≥0, 0 < m₀ ∧ ∀ x, m₀ ≤ G.m x)
    (hV : G.VolGrowth df) {p : ℝ} (hp : 1 ≤ p) :
    ∃ C : ℝ≥0, ∀ (f : V → ℝ) (n : ℕ), 1 ≤ n →
      G.Bfun p ((n : ℝ) ^ (1 / dw)) f ≤ C * G.NH p n f ∧
        G.NH p n f ≤ C * G.Bfun p ((n : ℝ) ^ (1 / dw)) f := by
  classical
  have hp0 : 0 < p := by linarith
  have hdf : 0 < df := hSG.1
  have hdw : 2 ≤ dw := hSG.2.1
  have hdw0 : 0 < dw := by linarith
  obtain ⟨Kx, hKx0, hscale⟩ := G.Xfun_scale hconn hdf hm hV hp
  obtain ⟨c₁, c₂, hc₁, hc₂, hann⟩ := G.NH_rpow_le_annuli hSG
  obtain ⟨c₅, hc₅, hlowX⟩ := G.Xfun_le_NH_two_mul hLB hSG
  obtain ⟨cV, CV, hcV, hVG⟩ := hV
  have hcV' : (0 : ℝ) < cV := by exact_mod_cast hcV
  have hVolU : ∀ x (R : ℝ), 1 ≤ R → G.Vol x R ≤ ENNReal.ofReal (CV * R ^ df) := by
    intro x R hR
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_coe_nnreal]
    exact (hVG x R hR).2
  have hVolL : ∀ x (R : ℝ), 1 ≤ R → ENNReal.ofReal (cV * R ^ df) ≤ G.Vol x R := by
    intro x R hR
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_coe_nnreal]
    exact (hVG x R hR).1
  set e := p - 1 + 2 * df with he
  have he0 : 0 ≤ e := by rw [he]; linarith
  have hθ1 : 1 ≤ dw / (dw - 1) := by rw [le_div_iff₀ (by linarith)]; linarith
  obtain ⟨M, hM0, hM⟩ := exp_two_pow_bound hc₂ hθ1 he0
  set K1 : ℝ := 2 * c₁ * (Kx * (1 + M)) * CV with hK1
  set K2 : ℝ := 2 ^ p / (cV * c₅) with hK2
  have hK10 : 0 ≤ K1 := by positivity
  have hK20 : 0 ≤ K2 := by positivity
  refine ⟨(max (K1 ^ (1 / p)) (K2 ^ (1 / p))).toNNReal, fun f n hn => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set R := (n : ℝ) ^ (1 / dw) with hR
  have hR1 : 1 ≤ R := Real.one_le_rpow hn1 (by positivity)
  have hR0 : 0 < R := by linarith
  have hCle : ∀ t : ℝ, t ≤ max (K1 ^ (1 / p)) (K2 ^ (1 / p)) → ENNReal.ofReal t ≤
      (((max (K1 ^ (1 / p)) (K2 ^ (1 / p))).toNNReal : ℝ≥0) : ℝ≥0∞) := fun t ht =>
    ENNReal.ofReal_le_ofReal ht
  -- weights of the annuli
  have hw : ∀ j : ℕ, ENNReal.ofReal (if j = 0 then 1 else
      Real.exp (-c₂ * ((2 : ℝ) ^ (j - 1)) ^ (dw / (dw - 1)))) * ENNReal.ofReal (Kx * ((2 : ℝ) ^ j) ^ e)
      ≤ ENNReal.ofReal (Kx * (1 + M)) * 2⁻¹ ^ j := by
    intro j
    rw [← ENNReal.ofReal_mul (by split_ifs <;> positivity)]
    have h2 : (2⁻¹ : ℝ≥0∞) ^ j = ENNReal.ofReal ((1 / 2) ^ j) := by
      rw [ENNReal.ofReal_pow (by norm_num), one_div, ENNReal.ofReal_inv_of_pos (by norm_num),
        ENNReal.ofReal_ofNat]
    rw [h2, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp only [↓reduceIte, ite_true, pow_zero, Real.one_rpow, mul_one, one_mul]
      nlinarith [mul_nonneg hKx0 hM0]
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      rw [if_neg (by omega), show i + 1 - 1 = i by omega]
      have := hM i
      have hb : 0 ≤ Real.exp (-c₂ * ((2 : ℝ) ^ i) ^ (dw / (dw - 1))) := by positivity
      calc Real.exp (-c₂ * ((2 : ℝ) ^ i) ^ (dw / (dw - 1))) * (Kx * ((2 : ℝ) ^ (i + 1)) ^ e)
          = Kx * (Real.exp (-c₂ * ((2 : ℝ) ^ i) ^ (dw / (dw - 1))) *
              ((2 : ℝ) ^ (i + 1)) ^ e) := by ring
        _ ≤ Kx * (M * (1 / 2) ^ (i + 1)) := by gcongr
        _ ≤ Kx * (1 + M) * (1 / 2) ^ (i + 1) := by
            have : 0 ≤ Kx * (1 / 2 : ℝ) ^ (i + 1) := by positivity
            nlinarith
  constructor
  · -- lower comparison
    have hB1 := G.Bfun_rpow_le hp0 (L := ENNReal.ofReal (cV * R ^ df)) (fun x => hVolL x R hR1) f
    have hX := hlowX n hn p hp0 f
    have h2n := G.NH_two_mul_le hp hn le_rfl f
    have h2np : G.NH p (2 * n) f ^ p ≤ ENNReal.ofReal (2 ^ p) * G.NH p n f ^ p := by
      calc G.NH p (2 * n) f ^ p ≤ (2 * G.NH p n f) ^ p :=
            ENNReal.rpow_le_rpow h2n hp0.le
        _ = ENNReal.ofReal (2 ^ p) * G.NH p n f ^ p := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.ofReal_ofNat 2,
              ENNReal.ofReal_rpow_of_nonneg (by norm_num) hp0.le]
    have hpow : G.Bfun p R f ^ p ≤ ENNReal.ofReal K2 * G.NH p n f ^ p := by
      calc G.Bfun p R f ^ p ≤ (ENNReal.ofReal (cV * R ^ df))⁻¹ * G.Xfun p R f := hB1
        _ ≤ (ENNReal.ofReal (cV * R ^ df))⁻¹ * (ENNReal.ofReal ((c₅ * R ^ (-df))⁻¹) *
            (ENNReal.ofReal (2 ^ p) * G.NH p n f ^ p)) := by
            gcongr
            exact hX.trans (by gcongr)
        _ = ENNReal.ofReal K2 * G.NH p n f ^ p := by
            rw [← ENNReal.ofReal_inv_of_pos (by positivity), ← mul_assoc, ← mul_assoc,
              ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
            congr 2
            rw [hK2, Real.rpow_neg hR0.le]
            have : R ^ df ≠ 0 := (Real.rpow_pos_of_pos hR0 _).ne'
            field_simp
    refine (rpow_root_le hp0 hK20 hpow).trans ?_
    gcongr
    exact hCle _ (le_max_right _ _)
  · -- upper comparison
    have hA := hann n hn p hp0 f
    have hsum : ∑' j : ℕ, ENNReal.ofReal (if j = 0 then 1 else
        Real.exp (-c₂ * ((2 : ℝ) ^ (j - 1)) ^ (dw / (dw - 1)))) * G.Xfun p (2 ^ j * R) f ≤
        ENNReal.ofReal (Kx * (1 + M)) * 2 * G.Xfun p R f := by
      calc ∑' j : ℕ, ENNReal.ofReal (if j = 0 then 1 else
            Real.exp (-c₂ * ((2 : ℝ) ^ (j - 1)) ^ (dw / (dw - 1)))) * G.Xfun p (2 ^ j * R) f
          ≤ ∑' j : ℕ, ENNReal.ofReal (if j = 0 then 1 else
            Real.exp (-c₂ * ((2 : ℝ) ^ (j - 1)) ^ (dw / (dw - 1)))) *
              (ENNReal.ofReal (Kx * ((2 : ℝ) ^ j) ^ e) * G.Xfun p R f) := by
            refine tsum_le_tsum fun j => ?_
            gcongr
            have h := hscale f (2 ^ j * R) R hR1
              (le_mul_of_one_le_left hR0.le (one_le_pow₀ (by norm_num)))
            rwa [mul_div_assoc, div_self hR0.ne', mul_one] at h
        _ ≤ ∑' j : ℕ, ENNReal.ofReal (Kx * (1 + M)) * 2⁻¹ ^ j * G.Xfun p R f := by
            refine tsum_le_tsum fun j => ?_
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right (hw j) (by positivity)
        _ = ENNReal.ofReal (Kx * (1 + M)) * 2 * G.Xfun p R f := by
            rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, ENNReal.tsum_geometric,
              ENNReal.one_sub_inv_two, inv_inv]
    have hX2 := G.Xfun_le_Bfun hp0 (fun x => hVolU x R hR1) ENNReal.ofReal_ne_top
      (fun x => (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by positivity)) (hVolL x R hR1)).ne') f
    have hpow : G.NH p n f ^ p ≤ ENNReal.ofReal K1 * G.Bfun p R f ^ p := by
      calc G.NH p n f ^ p ≤ ENNReal.ofReal (c₁ * R ^ (-df)) * (ENNReal.ofReal (Kx * (1 + M)) *
            2 * (ENNReal.ofReal (CV * R ^ df) * G.Bfun p R f ^ p)) := by
            refine hA.trans ?_
            gcongr
            exact hsum.trans (by gcongr)
        _ = ENNReal.ofReal K1 * G.Bfun p R f ^ p := by
            have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
            rw [h2, ← mul_assoc, ← mul_assoc, ← mul_assoc,
              ← ENNReal.ofReal_mul (p := c₁ * R ^ (-df)) (by positivity),
              ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
            congr 2
            rw [hK1, Real.rpow_neg hR0.le]
            have : R ^ df ≠ 0 := (Real.rpow_pos_of_pos hR0 _).ne'
            field_simp
    refine (rpow_root_le hp0 hK10 hpow).trans ?_
    gcongr
    exact hCle _ (le_max_left _ _)

/-- [T1] `thm:ball-heat-comparison`, second part: `(WM_{p,σ_p/d_w})` for the heat kernel
functionals, every `p ≥ 1` (with (V_{d_f}) and `inf m > 0` assumed explicitly). -/
theorem heat_weakMonotone_sigma' (hconn : G.Connected) {ε : ℝ≥0} (hLB : G.DiagLB ε)
    {df dw : ℝ} (hSG : G.SubGaussian df dw) (hm : ∃ m₀ : ℝ≥0, 0 < m₀ ∧ ∀ x, m₀ ≤ G.m x)
    (hV : G.VolGrowth df) {p : ℝ} (hp : 1 ≤ p) :
    WeakMonotone G.m G.heatK p (sigma p df / dw) := by
  have hdf : 0 < df := hSG.1
  have hdw : 2 ≤ dw := hSG.2.1
  have hdw0 : 0 < dw := by linarith
  obtain ⟨Cc, hc⟩ := G.ball_heat_comparison' hconn hLB hSG hm hV hp
  obtain ⟨CD, hD⟩ := G.ball_weakMonotone hconn hdf hm hV hp
  refine ⟨Cc * CD * Cc, fun f hf r s hs hsr => ?_⟩
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (lt_of_lt_of_le hs hsr)
  set r' := (r : ℝ) ^ (1 / dw) with hr'
  set s' := (s : ℝ) ^ (1 / dw) with hs'
  have hs1 : 1 ≤ s' := Real.one_le_rpow (by exact_mod_cast hs) (by positivity)
  have hsr' : s' ≤ r' := Real.rpow_le_rpow hs0.le (by exact_mod_cast hsr) (by positivity)
  have hpow : ∀ t : ℕ, (0 : ℝ) < t → ((t : ℝ≥0∞) ^ (sigma p df / dw)) =
      ENNReal.ofReal (((t : ℝ) ^ (1 / dw)) ^ sigma p df) := by
    intro t ht
    rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_rpow_of_pos ht, ← Real.rpow_mul ht.le]
    congr 2
    ring
  rw [hpow s hs0, hpow r hr0]
  have h1 := (hc f r (le_trans hs hsr)).2
  have h2 := hD f hf r' s' hs1 hsr'
  have h3 := (hc f s hs).1
  calc ENNReal.ofReal (s' ^ sigma p df) * Nfun G.m G.heatK p r f
      ≤ ENNReal.ofReal (s' ^ sigma p df) * (Cc * G.Bfun p r' f) := by
        gcongr
        exact h1
    _ = Cc * (ENNReal.ofReal (s' ^ sigma p df) * G.Bfun p r' f) := by ring
    _ ≤ Cc * (CD * ENNReal.ofReal (r' ^ sigma p df) * G.Bfun p s' f) := by gcongr
    _ ≤ Cc * (CD * ENNReal.ofReal (r' ^ sigma p df) * (Cc * G.NH p s f)) := by gcongr
    _ = (Cc * CD * Cc : ℝ≥0) * ENNReal.ofReal (r' ^ sigma p df) * Nfun G.m G.heatK p s f := by
        push_cast
        simp only [NH]
        ring

/-- `prop:volume-growth`, mass bound (`eq:uniform-atom-lower-bound`): (LB) + (SG) ⇒ `inf m > 0`. -/
theorem mass_lower_of_SG {ε : ℝ≥0} (hLB : G.DiagLB ε) {df dw : ℝ}
    (hSG : G.SubGaussian df dw) : ∃ m₀ : ℝ≥0, 0 < m₀ ∧ ∀ x, m₀ ≤ G.m x := by
  obtain ⟨hdf, hdw, c₁, c₂, c₃, c₄, h1, h2, h3, h4, hup, hlow⟩ := hSG
  obtain ⟨hε, hεx⟩ := hLB
  have hε0 : (0 : ℝ) < ε := by exact_mod_cast hε
  refine ⟨(ε / c₁ : ℝ).toNNReal, by simpa using div_pos hε0 h1, fun x => ?_⟩
  have hθ : dw / (dw - 1) ≠ 0 := (div_pos (by linarith) (by linarith)).ne'
  have hk := hup 1 le_rfl x x
  simp only [dist_self', Nat.cast_zero, zero_div, Real.zero_rpow hθ, mul_zero, Real.exp_zero,
    mul_one, Nat.cast_one, Real.one_rpow] at hk
  have htr : (G.trans x x : ℝ) = G.heatKernel 1 x x * G.m x := by
    rw [← G.transN_one]
    exact_mod_cast (G.heatKernel_mul_m 1 x x).symm
  have hεt : (ε : ℝ) ≤ G.trans x x := by exact_mod_cast hεx x
  have hm0 : (0 : ℝ) < G.m x := by exact_mod_cast G.m_pos x
  rw [Real.toNNReal_le_iff_le_coe, div_le_iff₀ h1]
  calc (ε : ℝ) ≤ G.heatKernel 1 x x * G.m x := htr ▸ hεt
    _ ≤ c₁ * G.m x := mul_le_mul_of_nonneg_right hk hm0.le
    _ = G.m x * c₁ := mul_comm _ _

/-- `prop:volume-growth`, upper bound: (SG) ⇒ `V(x,r) ≤ C r^{d_f}`. -/
theorem vol_upper_of_SG {df dw : ℝ} (hSG : G.SubGaussian df dw) :
    ∃ CV : ℝ≥0, ∀ x (r : ℝ), 1 ≤ r → G.Vol x r ≤ (CV : ℝ≥0∞) * ENNReal.ofReal (r ^ df) := by
  obtain ⟨hdf, hdw, c₁, c₂, c₃, c₄, h1, h2, h3, h4, hup, hlow⟩ := hSG
  have hdw0 : 0 < dw := by linarith
  set CVr : ℝ := 2 * 2 ^ (df / dw) * Real.exp c₄ / c₃ with hCVr
  refine ⟨CVr.toNNReal, fun x r hr => ?_⟩
  have hr0 : 0 < r := by linarith
  have hrdw : 1 ≤ r ^ dw := Real.one_le_rpow hr (by linarith)
  set n := ⌈r ^ dw⌉₊ with hn
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (by
    rw [hn]
    exact (Nat.ceil_pos.mpr (by linarith)).ne')
  have hn_ge : r ^ dw ≤ n := Nat.le_ceil _
  have hn_le : (n : ℝ) ≤ 2 * r ^ dw := by
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ r ^ dw)
    rw [← hn] at this
    linarith
  have hn0 : (0 : ℝ) < n := by linarith
  set a : ℝ := c₃ * Real.exp (-c₄) * (2 * r ^ dw) ^ (-(df / dw)) with ha
  have ha0 : 0 < a := by positivity
  have hθ0 : 0 ≤ dw / (dw - 1) := div_nonneg hdw0.le (by linarith)
  have hpt : ∀ y, (G.dist x y : ℝ) ≤ r →
      a ≤ (G.heatKernel n x y : ℝ) + G.heatKernel (n + 1) x y := by
    intro y hy
    have hrr : r ≤ r ^ dw := by
      simpa using Real.rpow_le_rpow_of_exponent_le hr (by linarith : (1 : ℝ) ≤ dw)
    have hdn : G.dist x y ≤ n := by
      have : (G.dist x y : ℝ) ≤ n := by linarith
      exact_mod_cast this
    refine le_trans ?_ (hlow n hn1 x y hdn)
    have hnr : r ≤ (n : ℝ) ^ (1 / dw) := by
      calc r = (r ^ dw) ^ (1 / dw) := by
            rw [← Real.rpow_mul hr0.le, mul_one_div_cancel hdw0.ne', Real.rpow_one]
        _ ≤ (n : ℝ) ^ (1 / dw) := Real.rpow_le_rpow (by positivity) hn_ge (by positivity)
    have hu : (G.dist x y : ℝ) / (n : ℝ) ^ (1 / dw) ≤ 1 := by
      rw [div_le_one (Real.rpow_pos_of_pos hn0 _)]
      linarith
    have hexp : Real.exp (-c₄) ≤
        Real.exp (-c₄ * ((G.dist x y : ℝ) / (n : ℝ) ^ (1 / dw)) ^ (dw / (dw - 1))) := by
      apply Real.exp_le_exp.mpr
      have := Real.rpow_le_one (by positivity) hu hθ0
      nlinarith
    have hpow : (2 * r ^ dw) ^ (-(df / dw)) ≤ (n : ℝ) ^ (-(df / dw)) :=
      Real.rpow_le_rpow_of_nonpos hn0 hn_le (by
        have : 0 ≤ df / dw := div_nonneg hdf.le hdw0.le
        linarith)
    rw [ha]
    calc c₃ * Real.exp (-c₄) * (2 * r ^ dw) ^ (-(df / dw))
        = c₃ * (2 * r ^ dw) ^ (-(df / dw)) * Real.exp (-c₄) := by ring
      _ ≤ c₃ * (n : ℝ) ^ (-(df / dw)) *
          Real.exp (-c₄ * ((G.dist x y : ℝ) / (n : ℝ) ^ (1 / dw)) ^ (dw / (dw - 1))) := by
          gcongr
  have hsum : ENNReal.ofReal a * G.Vol x r ≤ 2 := by
    rw [G.Vol_eq_tsum, ← ENNReal.tsum_mul_left]
    calc ∑' y, ENNReal.ofReal a * (if (G.dist x y : ℝ) ≤ r then (G.m y : ℝ≥0∞) else 0)
        ≤ ∑' y, ((G.transN n x y : ℝ≥0∞) + G.transN (n + 1) x y) := by
          refine tsum_le_tsum fun y => ?_
          split_ifs with hy
          · have e : ((G.transN n x y : ℝ≥0∞) + G.transN (n + 1) x y) =
                ENNReal.ofReal ((G.heatKernel n x y : ℝ) + G.heatKernel (n + 1) x y) *
                  (G.m y : ℝ≥0∞) := by
              rw [ENNReal.ofReal_add (by positivity) (by positivity),
                ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal, add_mul,
                ← ENNReal.coe_mul, ← ENNReal.coe_mul, G.heatKernel_mul_m, G.heatKernel_mul_m]
            rw [e]
            gcongr
            exact hpt y hy
          · simp
      _ = 2 := by
          rw [ENNReal.tsum_add, G.tsum_transN, G.tsum_transN]
          norm_num
  have hid : a * (CVr * r ^ df) = 2 := by
    rw [ha, hCVr, Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hr0.le,
      Real.rpow_neg (by norm_num), Real.exp_neg]
    have e1 : dw * -(df / dw) = -df := by field_simp
    rw [e1, Real.rpow_neg hr0.le]
    have : (2 : ℝ) ^ (df / dw) ≠ 0 := by positivity
    have : r ^ df ≠ 0 := by positivity
    have : Real.exp c₄ ≠ 0 := by positivity
    field_simp
  have hCV0 : 0 ≤ CVr := by positivity
  have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal a * ((CVr.toNNReal : ℝ≥0∞) * ENNReal.ofReal (r ^ df)) := by
    rw [show ((CVr.toNNReal : ℝ≥0∞)) = ENNReal.ofReal CVr from rfl,
      ← ENNReal.ofReal_mul hCV0, ← ENNReal.ofReal_mul ha0.le, hid, ENNReal.ofReal_ofNat]
  rw [h2] at hsum
  exact (ENNReal.mul_le_mul_iff_right (by simpa using ha0) ENNReal.ofReal_ne_top).mp hsum

theorem jIdx_eq_zero {R : ℝ} (hR : 0 < R) {x y : V} (h : (G.dist x y : ℝ) ≤ R) :
    G.jIdx R x y = 0 := by
  by_contra hne
  have := G.lt_dist_of_jIdx hR x y (Nat.one_le_iff_ne_zero.mpr hne)
  have h2 : R ≤ 2 ^ (G.jIdx R x y - 1) * R :=
    le_mul_of_one_le_left hR.le (one_le_pow₀ (by norm_num))
  linarith

/-- `prop:volume-growth`, lower bound: (LB) + (SG) ⇒ `V(x,r) ≥ c r^{d_f}`. -/
theorem vol_lower_of_SG {ε : ℝ≥0} (hLB : G.DiagLB ε) {df dw : ℝ}
    (hSG : G.SubGaussian df dw) :
    ∃ cV : ℝ≥0, 0 < cV ∧ ∀ x (r : ℝ), 1 ≤ r →
      (cV : ℝ≥0∞) * ENNReal.ofReal (r ^ df) ≤ G.Vol x r := by
  obtain ⟨m₀, hm₀, hmle⟩ := G.mass_lower_of_SG hLB hSG
  obtain ⟨CV, hCV⟩ := G.vol_upper_of_SG hSG
  obtain ⟨hdf, hdw, c₁, c₂, c₃, c₄, h1, h2, h3, h4, hup, hlow⟩ := hSG
  have hdw0 : 0 < dw := by linarith
  have hm₀' : (0 : ℝ) < m₀ := by exact_mod_cast hm₀
  set θ := dw / (dw - 1) with hθ
  have hθ1 : 1 ≤ θ := by rw [hθ, le_div_iff₀ (by linarith)]; linarith
  set Kd := ⌈df⌉₊ + 1 with hKd
  set D : ℝ := c₁ * CV * 2 ^ df * ((Kd.factorial : ℝ) * 2 ^ Kd / c₂ ^ Kd) with hD
  have hD0 : 0 ≤ D := by positivity
  set K : ℝ := max 2 (2 * D + 1) with hK
  have hK2 : 2 ≤ K := le_max_left _ _
  have hK1 : 1 ≤ K := by linarith
  have hK0 : 0 < K := by linarith
  have hKD : 2 * D ≤ K := by have := le_max_right 2 (2 * D + 1); linarith
  set cr : ℝ := min ((m₀ : ℝ) * (2 * K) ^ (-df)) (1 / (2 * c₁) * (2 * K) ^ (-df)) with hcr
  have hcr0 : 0 < cr := lt_min (by positivity) (by positivity)
  refine ⟨cr.toNNReal, by simpa using hcr0, fun x r hr => ?_⟩
  have hr0 : 0 < r := by linarith
  have hcrE : (cr.toNNReal : ℝ≥0∞) * ENNReal.ofReal (r ^ df) = ENNReal.ofReal (cr * r ^ df) := by
    rw [ENNReal.ofReal_mul hcr0.le]
    rfl
  rw [hcrE]
  rcases lt_or_ge r (2 * K) with hrK | hrK
  · have hx : (G.m x : ℝ≥0∞) ≤ G.Vol x r := by
      rw [G.Vol_eq_tsum]
      refine le_trans (le_of_eq ?_) (ENNReal.le_tsum x)
      rw [if_pos (by rw [dist_self']; push_cast; linarith)]
    refine le_trans ?_ hx
    have hcr1 : cr ≤ m₀ * (2 * K) ^ (-df) := min_le_left _ _
    have hrK' : r ≤ 2 * K := hrK.le
    have h1' : cr * r ^ df ≤ G.m x := by
      calc cr * r ^ df ≤ (m₀ * (2 * K) ^ (-df)) * (2 * K) ^ df := by gcongr
        _ = m₀ := by
            rw [mul_assoc, ← Real.rpow_add (by positivity), neg_add_cancel, Real.rpow_zero,
              mul_one]
        _ ≤ G.m x := by exact_mod_cast hmle x
    calc ENNReal.ofReal (cr * r ^ df) ≤ ENNReal.ofReal (G.m x) := ENNReal.ofReal_le_ofReal h1'
      _ = G.m x := ENNReal.ofReal_coe_nnreal
  · have hq : 2 ≤ r / K := by rw [le_div_iff₀ hK0]; linarith
    have hqdw : 2 ≤ (r / K) ^ dw := by
      have := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ r / K)
        (by linarith : (1 : ℝ) ≤ dw)
      rw [Real.rpow_one] at this
      linarith
    set n := ⌊(r / K) ^ dw⌋₊ with hn
    have hn1 : 1 ≤ n := Nat.le_floor (by push_cast; linarith)
    have hn_le : (n : ℝ) ≤ (r / K) ^ dw := Nat.floor_le (by positivity)
    have hn_gt : (r / K) ^ dw < n + 1 := Nat.lt_floor_add_one _
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    set ρn := (n : ℝ) ^ (1 / dw) with hρn
    have hρ0 : 0 < ρn := Real.rpow_pos_of_pos hn0 _
    have hρ_le : ρn ≤ r / K := by
      calc ρn ≤ ((r / K) ^ dw) ^ (1 / dw) := Real.rpow_le_rpow hn0.le hn_le (by positivity)
        _ = r / K := by
            rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hdw0.ne', Real.rpow_one]
    have hρ_ge : r / (2 * K) ≤ ρn := by
      have h2dw : (2 : ℝ) ≤ 2 ^ dw := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
          (by linarith : (1 : ℝ) ≤ dw)
      have hA : (r / (2 * K)) ^ dw ≤ n := by
        have e : (r / (2 * K)) ^ dw = (r / K) ^ dw / 2 ^ dw := by
          rw [show r / (2 * K) = (r / K) / 2 by field_simp, Real.div_rpow (by positivity)
            (by norm_num)]
        rw [e, div_le_iff₀ (by positivity)]
        nlinarith
      calc r / (2 * K) = ((r / (2 * K)) ^ dw) ^ (1 / dw) := by
            rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hdw0.ne', Real.rpow_one]
        _ ≤ ρn := Real.rpow_le_rpow (by positivity) hA (by positivity)
    have hnρ : (n : ℝ) ^ (-(df / dw)) = ρn ^ (-df) := by
      rw [hρn, ← Real.rpow_mul hn0.le]
      congr 1
      ring
    -- pointwise heat kernel bound
    have hk : ∀ y, (G.heatKernel n x y : ℝ) ≤ c₁ * ρn ^ (-df) *
        Real.exp (-c₂ * ((G.dist x y : ℝ) / ρn) ^ θ) := by
      intro y
      have := hup n hn1 x y
      rwa [hnρ] at this
    -- tail estimate
    have htail : ∑' y, (if r < (G.dist x y : ℝ) then (G.transN n x y : ℝ≥0∞) else 0) ≤
        ENNReal.ofReal (1 / 2) := by
      have hsplit : ∑' y, (if r < (G.dist x y : ℝ) then (G.transN n x y : ℝ≥0∞) else 0) =
          ∑' j : ℕ, ∑' y, (if G.jIdx r x y = j + 1 then (G.transN n x y : ℝ≥0∞) else 0) := by
        rw [← ENNReal.tsum_comm]
        refine tsum_congr fun y => ?_
        by_cases hy : r < (G.dist x y : ℝ)
        · rw [if_pos hy]
          have hj1 : 1 ≤ G.jIdx r x y := by
            by_contra h0
            have h0' : G.jIdx r x y = 0 := by omega
            have := G.dist_le_jIdx hr0 x y
            rw [h0', pow_zero, one_mul] at this
            linarith
          have e : ∀ j : ℕ, (if G.jIdx r x y = j + 1 then (G.transN n x y : ℝ≥0∞) else 0) =
              if j = G.jIdx r x y - 1 then (G.transN n x y : ℝ≥0∞) else 0 := by
            intro j
            by_cases hj : j = G.jIdx r x y - 1
            · rw [if_pos (by omega), if_pos hj]
            · rw [if_neg (by omega), if_neg hj]
          simp_rw [e]
          exact (tsum_ite_eq (G.jIdx r x y - 1) (fun _ => (G.transN n x y : ℝ≥0∞))).symm
        · rw [if_neg hy]
          have h0 := G.jIdx_eq_zero hr0 (le_of_not_gt hy)
          symm
          exact ENNReal.tsum_eq_zero.mpr fun j => by rw [if_neg (by omega)]
      rw [hsplit]
      have hterm : ∀ j : ℕ, ∑' y, (if G.jIdx r x y = j + 1 then (G.transN n x y : ℝ≥0∞) else 0)
          ≤ ENNReal.ofReal (D / K) * 2⁻¹ ^ (j + 1) := by
        intro j
        set Bj := c₁ * ρn ^ (-df) * Real.exp (-(c₂ * K) * ((2 : ℝ) ^ j) ^ θ) with hBj
        have hBj0 : 0 ≤ Bj := by positivity
        have hR1 : 1 ≤ 2 ^ (j + 1) * r :=
          le_trans hr (le_mul_of_one_le_left hr0.le (one_le_pow₀ (by norm_num)))
        calc ∑' y, (if G.jIdx r x y = j + 1 then (G.transN n x y : ℝ≥0∞) else 0)
            ≤ ∑' y, ENNReal.ofReal Bj *
                (if (G.dist x y : ℝ) ≤ 2 ^ (j + 1) * r then (G.m y : ℝ≥0∞) else 0) := by
              refine tsum_le_tsum fun y => ?_
              by_cases hj : G.jIdx r x y = j + 1
              · have hd1 := G.dist_le_jIdx hr0 x y
                have hd2 := G.lt_dist_of_jIdx hr0 x y (by omega)
                rw [hj] at hd1 hd2
                rw [show j + 1 - 1 = j by omega] at hd2
                rw [if_pos hj, if_pos hd1]
                have hKB : K * ((2 : ℝ) ^ j) ^ θ ≤ ((G.dist x y : ℝ) / ρn) ^ θ := by
                  have hdK : (2 : ℝ) ^ j * K ≤ (G.dist x y : ℝ) / ρn := by
                    rw [le_div_iff₀ hρ0]
                    calc (2 : ℝ) ^ j * K * ρn ≤ 2 ^ j * K * (r / K) := by gcongr
                      _ = 2 ^ j * r := by field_simp
                      _ ≤ G.dist x y := hd2.le
                  calc K * ((2 : ℝ) ^ j) ^ θ ≤ K ^ θ * ((2 : ℝ) ^ j) ^ θ := by
                        gcongr
                        simpa using Real.rpow_le_rpow_of_exponent_le hK1 hθ1
                    _ = ((2 : ℝ) ^ j * K) ^ θ := by
                        rw [Real.mul_rpow (by positivity) hK0.le]
                        ring
                    _ ≤ ((G.dist x y : ℝ) / ρn) ^ θ :=
                        Real.rpow_le_rpow (by positivity) hdK (by linarith)
                have hkd : (G.heatKernel n x y : ℝ) ≤ Bj := by
                  refine (hk y).trans ?_
                  rw [hBj]
                  apply mul_le_mul_of_nonneg_left _ (by positivity)
                  apply Real.exp_le_exp.mpr
                  nlinarith [mul_le_mul_of_nonneg_left hKB h2.le]
                have e : (G.transN n x y : ℝ≥0∞) =
                    ENNReal.ofReal (G.heatKernel n x y : ℝ) * (G.m y : ℝ≥0∞) := by
                  rw [ENNReal.ofReal_coe_nnreal, ← ENNReal.coe_mul, G.heatKernel_mul_m]
                rw [e]
                gcongr
              · rw [if_neg hj]
                positivity
          _ = ENNReal.ofReal Bj * G.Vol x (2 ^ (j + 1) * r) := by
              rw [ENNReal.tsum_mul_left, G.Vol_eq_tsum]
          _ ≤ ENNReal.ofReal Bj * ((CV : ℝ≥0∞) * ENNReal.ofReal ((2 ^ (j + 1) * r) ^ df)) := by
              gcongr
              exact hCV x _ hR1
          _ = ENNReal.ofReal (Bj * (CV * (2 ^ (j + 1) * r) ^ df)) := by
              rw [ENNReal.ofReal_mul hBj0, ENNReal.ofReal_mul (p := (CV : ℝ)) (by positivity),
                ENNReal.ofReal_coe_nnreal]
          _ ≤ ENNReal.ofReal (D / K * (1 / 2) ^ (j + 1)) := by
              apply ENNReal.ofReal_le_ofReal
              have hexpl := exp_two_pow_bound_expl (mul_pos h2 hK0) hθ1 hdf.le j
              have hrρ : ρn ^ (-df) * r ^ df ≤ (2 * K) ^ df := by
                rw [Real.rpow_neg hρ0.le, inv_mul_eq_div, ← Real.div_rpow hr0.le hρ0.le]
                apply Real.rpow_le_rpow (by positivity) _ hdf.le
                rw [div_le_iff₀ hρ0]
                have := hρ_ge
                rw [div_le_iff₀ (by positivity)] at this
                linarith
              have hKpow : K ^ df / K ^ Kd ≤ 1 / K := by
                rw [div_le_div_iff₀ (by positivity) hK0, one_mul]
                have : K ^ df * K ≤ K ^ ((Kd : ℕ) : ℝ) := by
                  rw [← Real.rpow_add_one hK0.ne']
                  apply Real.rpow_le_rpow_of_exponent_le hK1
                  have := Nat.le_ceil df
                  rw [hKd]
                  push_cast
                  linarith
                rwa [Real.rpow_natCast] at this
              calc Bj * (CV * (2 ^ (j + 1) * r) ^ df)
                  = c₁ * CV * (ρn ^ (-df) * r ^ df) *
                      (Real.exp (-(c₂ * K) * ((2 : ℝ) ^ j) ^ θ) * ((2 : ℝ) ^ (j + 1)) ^ df) := by
                    rw [hBj, Real.mul_rpow (by positivity) hr0.le]
                    ring
                _ ≤ c₁ * CV * (2 * K) ^ df * ((Kd.factorial : ℝ) * 2 ^ Kd / (c₂ * K) ^ Kd *
                      (1 / 2) ^ (j + 1)) := by
                    gcongr
                _ = D * (K ^ df / K ^ Kd) * (1 / 2) ^ (j + 1) := by
                    rw [hD, Real.mul_rpow (by norm_num) hK0.le, mul_pow]
                    field_simp
                _ ≤ D * (1 / K) * (1 / 2) ^ (j + 1) := by gcongr
                _ = D / K * (1 / 2) ^ (j + 1) := by ring
          _ = ENNReal.ofReal (D / K) * 2⁻¹ ^ (j + 1) := by
              rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num), one_div,
                ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
      calc ∑' j : ℕ, ∑' y, (if G.jIdx r x y = j + 1 then (G.transN n x y : ℝ≥0∞) else 0)
          ≤ ∑' j : ℕ, ENNReal.ofReal (D / K) * 2⁻¹ ^ (j + 1) := tsum_le_tsum hterm
        _ = ENNReal.ofReal (D / K) := by
            rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two,
              inv_inv, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]
        _ ≤ ENNReal.ofReal (1 / 2) := by
            apply ENNReal.ofReal_le_ofReal
            rw [div_le_iff₀ hK0]
            linarith
    -- inner part
    have hin : ∑' y, (if (G.dist x y : ℝ) ≤ r then (G.transN n x y : ℝ≥0∞) else 0) ≤
        ENNReal.ofReal (c₁ * ρn ^ (-df)) * G.Vol x r := by
      rw [G.Vol_eq_tsum, ← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun y => ?_
      split_ifs
      · have e : (G.transN n x y : ℝ≥0∞) =
            ENNReal.ofReal (G.heatKernel n x y : ℝ) * (G.m y : ℝ≥0∞) := by
          rw [ENNReal.ofReal_coe_nnreal, ← ENNReal.coe_mul, G.heatKernel_mul_m]
        rw [e]
        gcongr
        refine (hk y).trans ?_
        have : Real.exp (-c₂ * ((G.dist x y : ℝ) / ρn) ^ θ) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          have : 0 ≤ ((G.dist x y : ℝ) / ρn) ^ θ := by positivity
          nlinarith
        calc c₁ * ρn ^ (-df) * Real.exp (-c₂ * ((G.dist x y : ℝ) / ρn) ^ θ)
            ≤ c₁ * ρn ^ (-df) * 1 := by gcongr
          _ = c₁ * ρn ^ (-df) := mul_one _
      · simp
    have htot : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (c₁ * ρn ^ (-df)) * G.Vol x r +
        ENNReal.ofReal (1 / 2) := by
      calc (1 : ℝ≥0∞) = ∑' y, (G.transN n x y : ℝ≥0∞) := (G.tsum_transN n x).symm
        _ = ∑' y, ((if (G.dist x y : ℝ) ≤ r then (G.transN n x y : ℝ≥0∞) else 0) +
            (if r < (G.dist x y : ℝ) then (G.transN n x y : ℝ≥0∞) else 0)) := by
            refine tsum_congr fun y => ?_
            by_cases h : (G.dist x y : ℝ) ≤ r
            · rw [if_pos h, if_neg (not_lt.mpr h), add_zero]
            · rw [if_neg h, if_pos (lt_of_not_ge h), zero_add]
        _ ≤ _ := by
            rw [ENNReal.tsum_add]
            exact add_le_add hin htail
    have hhalf : ENNReal.ofReal (1 / 2) ≤ ENNReal.ofReal (c₁ * ρn ^ (-df)) * G.Vol x r := by
      have e : ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) = 1 := by
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num
      rw [← e] at htot
      exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp htot
    have hcinv : ENNReal.ofReal (c₁⁻¹ * ρn ^ df) * ENNReal.ofReal (c₁ * ρn ^ (-df)) = 1 := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
      congr 1
      rw [Real.rpow_neg hρ0.le]
      have : ρn ^ df ≠ 0 := by positivity
      field_simp
    calc ENNReal.ofReal (cr * r ^ df)
        ≤ ENNReal.ofReal (c₁⁻¹ * ρn ^ df) * ENNReal.ofReal (1 / 2) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          have hcr2 : cr ≤ 1 / (2 * c₁) * (2 * K) ^ (-df) := min_le_right _ _
          have hρr : (r / (2 * K)) ^ df ≤ ρn ^ df := Real.rpow_le_rpow (by positivity) hρ_ge hdf.le
          calc cr * r ^ df ≤ 1 / (2 * c₁) * (2 * K) ^ (-df) * r ^ df := by gcongr
            _ = 1 / (2 * c₁) * (r / (2 * K)) ^ df := by
                rw [Real.div_rpow hr0.le (by positivity), Real.rpow_neg (by positivity)]
                ring
            _ ≤ 1 / (2 * c₁) * ρn ^ df := by gcongr
            _ = c₁⁻¹ * ρn ^ df * (1 / 2) := by ring
      _ ≤ ENNReal.ofReal (c₁⁻¹ * ρn ^ df) * (ENNReal.ofReal (c₁ * ρn ^ (-df)) * G.Vol x r) := by
          gcongr
      _ = G.Vol x r := by rw [← mul_assoc, hcinv, one_mul]

/-- Sub-Gaussian tail: `∑_{d(x,y) > r} π_n(x,y) ≤ D/K` when `K n^{1/d_w} ≤ r ≤ 2K n^{1/d_w}`
(extracted from the proof of `prop:volume-growth`). -/
theorem tail_of_SG {df dw : ℝ} (hSG : G.SubGaussian df dw) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ K : ℝ, 1 ≤ K → ∀ n : ℕ, 1 ≤ n → ∀ r : ℝ, 1 ≤ r →
      K * (n : ℝ) ^ (1 / dw) ≤ r → r ≤ 2 * K * (n : ℝ) ^ (1 / dw) → ∀ x,
        ∑' y, (if r < (G.dist x y : ℝ) then (G.transN n x y : ℝ≥0∞) else 0) ≤
          ENNReal.ofReal (D / K) := by
  obtain ⟨CV, hCV⟩ := G.vol_upper_of_SG hSG
  obtain ⟨hdf, hdw, c₁, c₂, c₃, c₄, h1, h2, h3, h4, hup, hlow⟩ := hSG
  have hdw0 : 0 < dw := by linarith
  set θ := dw / (dw - 1) with hθ
  have hθ1 : 1 ≤ θ := by rw [hθ, le_div_iff₀ (by linarith)]; linarith
  set Kd := ⌈df⌉₊ + 1 with hKd
  set D : ℝ := c₁ * CV * 2 ^ df * ((Kd.factorial : ℝ) * 2 ^ Kd / c₂ ^ Kd) with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨D, hD0, fun K hK1 n hn1 r hr hKr hr2K x => ?_⟩
  have hK0 : 0 < K := by linarith
  have hr0 : 0 < r := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  set ρn := (n : ℝ) ^ (1 / dw) with hρn
  have hρ0 : 0 < ρn := Real.rpow_pos_of_pos hn0 _
  have hρ_le : ρn ≤ r / K := by rw [le_div_iff₀ hK0]; linarith
  have hρ_ge : r / (2 * K) ≤ ρn := by rw [div_le_iff₀ (by positivity)]; linarith
  have hnρ : (n : ℝ) ^ (-(df / dw)) = ρn ^ (-df) := by
    rw [hρn, ← Real.rpow_mul hn0.le]
    congr 1
    ring
  have hk : ∀ y, (G.heatKernel n x y : ℝ) ≤ c₁ * ρn ^ (-df) *
      Real.exp (-c₂ * ((G.dist x y : ℝ) / ρn) ^ θ) := by
    intro y
    have := hup n hn1 x y
    rwa [hnρ] at this
  have hsplit : ∑' y, (if r < (G.dist x y : ℝ) then (G.transN n x y : ℝ≥0∞) else 0) =
      ∑' j : ℕ, ∑' y, (if G.jIdx r x y = j + 1 then (G.transN n x y : ℝ≥0∞) else 0) := by
    rw [← ENNReal.tsum_comm]
    refine tsum_congr fun y => ?_
    by_cases hy : r < (G.dist x y : ℝ)
    · rw [if_pos hy]
      have hj1 : 1 ≤ G.jIdx r x y := by
        by_contra h0
        have h0' : G.jIdx r x y = 0 := by omega
        have := G.dist_le_jIdx hr0 x y
        rw [h0', pow_zero, one_mul] at this
        linarith
      have e : ∀ j : ℕ, (if G.jIdx r x y = j + 1 then (G.transN n x y : ℝ≥0∞) else 0) =
          if j = G.jIdx r x y - 1 then (G.transN n x y : ℝ≥0∞) else 0 := by
        intro j
        by_cases hj : j = G.jIdx r x y - 1
        · rw [if_pos (by omega), if_pos hj]
        · rw [if_neg (by omega), if_neg hj]
      simp_rw [e]
      exact (tsum_ite_eq (G.jIdx r x y - 1) (fun _ => (G.transN n x y : ℝ≥0∞))).symm
    · rw [if_neg hy]
      have h0 := G.jIdx_eq_zero hr0 (le_of_not_gt hy)
      symm
      exact ENNReal.tsum_eq_zero.mpr fun j => by rw [if_neg (by omega)]
  rw [hsplit]
  have hterm : ∀ j : ℕ, ∑' y, (if G.jIdx r x y = j + 1 then (G.transN n x y : ℝ≥0∞) else 0)
      ≤ ENNReal.ofReal (D / K) * 2⁻¹ ^ (j + 1) := by
    intro j
    set Bj := c₁ * ρn ^ (-df) * Real.exp (-(c₂ * K) * ((2 : ℝ) ^ j) ^ θ) with hBj
    have hBj0 : 0 ≤ Bj := by positivity
    have hR1 : 1 ≤ 2 ^ (j + 1) * r :=
      le_trans hr (le_mul_of_one_le_left hr0.le (one_le_pow₀ (by norm_num)))
    calc ∑' y, (if G.jIdx r x y = j + 1 then (G.transN n x y : ℝ≥0∞) else 0)
        ≤ ∑' y, ENNReal.ofReal Bj *
            (if (G.dist x y : ℝ) ≤ 2 ^ (j + 1) * r then (G.m y : ℝ≥0∞) else 0) := by
          refine tsum_le_tsum fun y => ?_
          by_cases hj : G.jIdx r x y = j + 1
          · have hd1 := G.dist_le_jIdx hr0 x y
            have hd2 := G.lt_dist_of_jIdx hr0 x y (by omega)
            rw [hj] at hd1 hd2
            rw [show j + 1 - 1 = j by omega] at hd2
            rw [if_pos hj, if_pos hd1]
            have hKB : K * ((2 : ℝ) ^ j) ^ θ ≤ ((G.dist x y : ℝ) / ρn) ^ θ := by
              have hdK : (2 : ℝ) ^ j * K ≤ (G.dist x y : ℝ) / ρn := by
                rw [le_div_iff₀ hρ0]
                calc (2 : ℝ) ^ j * K * ρn ≤ 2 ^ j * K * (r / K) := by gcongr
                  _ = 2 ^ j * r := by field_simp
                  _ ≤ G.dist x y := hd2.le
              calc K * ((2 : ℝ) ^ j) ^ θ ≤ K ^ θ * ((2 : ℝ) ^ j) ^ θ := by
                    gcongr
                    simpa using Real.rpow_le_rpow_of_exponent_le hK1 hθ1
                _ = ((2 : ℝ) ^ j * K) ^ θ := by
                    rw [Real.mul_rpow (by positivity) hK0.le]
                    ring
                _ ≤ ((G.dist x y : ℝ) / ρn) ^ θ :=
                    Real.rpow_le_rpow (by positivity) hdK (by linarith)
            have hkd : (G.heatKernel n x y : ℝ) ≤ Bj := by
              refine (hk y).trans ?_
              rw [hBj]
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              apply Real.exp_le_exp.mpr
              nlinarith [mul_le_mul_of_nonneg_left hKB h2.le]
            have e : (G.transN n x y : ℝ≥0∞) =
                ENNReal.ofReal (G.heatKernel n x y : ℝ) * (G.m y : ℝ≥0∞) := by
              rw [ENNReal.ofReal_coe_nnreal, ← ENNReal.coe_mul, G.heatKernel_mul_m]
            rw [e]
            gcongr
          · rw [if_neg hj]
            positivity
      _ = ENNReal.ofReal Bj * G.Vol x (2 ^ (j + 1) * r) := by
          rw [ENNReal.tsum_mul_left, G.Vol_eq_tsum]
      _ ≤ ENNReal.ofReal Bj * ((CV : ℝ≥0∞) * ENNReal.ofReal ((2 ^ (j + 1) * r) ^ df)) := by
          gcongr
          exact hCV x _ hR1
      _ = ENNReal.ofReal (Bj * (CV * (2 ^ (j + 1) * r) ^ df)) := by
          rw [ENNReal.ofReal_mul hBj0, ENNReal.ofReal_mul (p := (CV : ℝ)) (by positivity),
            ENNReal.ofReal_coe_nnreal]
      _ ≤ ENNReal.ofReal (D / K * (1 / 2) ^ (j + 1)) := by
          apply ENNReal.ofReal_le_ofReal
          have hexpl := exp_two_pow_bound_expl (mul_pos h2 hK0) hθ1 hdf.le j
          have hrρ : ρn ^ (-df) * r ^ df ≤ (2 * K) ^ df := by
            rw [Real.rpow_neg hρ0.le, inv_mul_eq_div, ← Real.div_rpow hr0.le hρ0.le]
            apply Real.rpow_le_rpow (by positivity) _ hdf.le
            rw [div_le_iff₀ hρ0]
            have := hρ_ge
            rw [div_le_iff₀ (by positivity)] at this
            linarith
          have hKpow : K ^ df / K ^ Kd ≤ 1 / K := by
            rw [div_le_div_iff₀ (by positivity) hK0, one_mul]
            have : K ^ df * K ≤ K ^ ((Kd : ℕ) : ℝ) := by
              rw [← Real.rpow_add_one hK0.ne']
              apply Real.rpow_le_rpow_of_exponent_le hK1
              have := Nat.le_ceil df
              rw [hKd]
              push_cast
              linarith
            rwa [Real.rpow_natCast] at this
          calc Bj * (CV * (2 ^ (j + 1) * r) ^ df)
              = c₁ * CV * (ρn ^ (-df) * r ^ df) *
                  (Real.exp (-(c₂ * K) * ((2 : ℝ) ^ j) ^ θ) * ((2 : ℝ) ^ (j + 1)) ^ df) := by
                rw [hBj, Real.mul_rpow (by positivity) hr0.le]
                ring
            _ ≤ c₁ * CV * (2 * K) ^ df * ((Kd.factorial : ℝ) * 2 ^ Kd / (c₂ * K) ^ Kd *
                  (1 / 2) ^ (j + 1)) := by
                gcongr
            _ = D * (K ^ df / K ^ Kd) * (1 / 2) ^ (j + 1) := by
                rw [hD, Real.mul_rpow (by norm_num) hK0.le, mul_pow]
                field_simp
            _ ≤ D * (1 / K) * (1 / 2) ^ (j + 1) := by gcongr
            _ = D / K * (1 / 2) ^ (j + 1) := by ring
      _ = ENNReal.ofReal (D / K) * 2⁻¹ ^ (j + 1) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num), one_div,
            ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  calc ∑' j : ℕ, ∑' y, (if G.jIdx r x y = j + 1 then (G.transN n x y : ℝ≥0∞) else 0)
      ≤ ∑' j : ℕ, ENNReal.ofReal (D / K) * 2⁻¹ ^ (j + 1) := tsum_le_tsum hterm
    _ = ENNReal.ofReal (D / K) := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two,
          inv_inv, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]

/-- [T1] `prop:volume-growth`: (LB) + (SG) ⇒ (V_{d_f}). -/
theorem volGrowth_of_SG {ε : ℝ≥0} (hLB : G.DiagLB ε) {df dw : ℝ}
    (hSG : G.SubGaussian df dw) : G.VolGrowth df := by
  obtain ⟨cV, hcV, hlow⟩ := G.vol_lower_of_SG hLB hSG
  obtain ⟨CV, hup⟩ := G.vol_upper_of_SG hSG
  exact ⟨cV, CV, hcV, fun x r hr => ⟨hlow x r hr, hup x r hr⟩⟩

/-- [T1] `thm:ball-heat-comparison`: `𝒩^H_{p,n} ≃ ℬ_{p,n^{1/d_w}}` under (LB) and (SG). -/
theorem ball_heat_comparison (hconn : G.Connected) {ε : ℝ≥0} (hLB : G.DiagLB ε) {df dw : ℝ}
    (hSG : G.SubGaussian df dw) {p : ℝ} (hp : 1 ≤ p) :
    ∃ C : ℝ≥0, ∀ (f : V → ℝ) (n : ℕ), 1 ≤ n →
      G.Bfun p ((n : ℝ) ^ (1 / dw)) f ≤ C * G.NH p n f ∧
        G.NH p n f ≤ C * G.Bfun p ((n : ℝ) ^ (1 / dw)) f :=
  G.ball_heat_comparison' hconn hLB hSG (G.mass_lower_of_SG hLB hSG) (G.volGrowth_of_SG hLB hSG) hp

/-- [T1] `thm:ball-heat-comparison`, `eq:heat-WM-from-balls`: under (LB) and (SG) the heat kernel
functionals satisfy `(WM_{p,σ_p/d_w})` for every `p ≥ 1`. -/
theorem heat_weakMonotone_sigma (hconn : G.Connected) {ε : ℝ≥0} (hLB : G.DiagLB ε)
    {df dw : ℝ} (hSG : G.SubGaussian df dw) {p : ℝ} (hp : 1 ≤ p) :
    WeakMonotone G.m G.heatK p (sigma p df / dw) :=
  G.heat_weakMonotone_sigma' hconn hLB hSG (G.mass_lower_of_SG hLB hSG)
    (G.volGrowth_of_SG hLB hSG) hp

/-- Ball admissibility (`eq:critical-ball-definition`): `ℬ_{p,r}(f) ≤ C r^α ‖∇_p f‖_p`. -/
def BallAdmissible (p α : ℝ) : Prop :=
  ∃ C : ℝ≥0, ∀ f : V → ℝ, MemEllp G.m p f → ∀ r : ℝ, 1 ≤ r →
    G.Bfun p r f ≤ C * ENNReal.ofReal (r ^ α) * G.gradNorm p f

/-- `ℬ_{p,r} ≤ C ℬ_{p,r'}` for `1 ≤ r ≤ r' ≤ 2 r`, from (V_{d_f}). -/
theorem Bfun_le_Bfun {df : ℝ} (hV : G.VolGrowth df) {p : ℝ} (hp : 0 < p) :
    ∃ C : ℝ≥0, ∀ (f : V → ℝ) (r r' : ℝ), 1 ≤ r → r ≤ r' → r' ≤ 2 * r →
      G.Bfun p r f ≤ C * G.Bfun p r' f := by
  obtain ⟨cV, CV, hcV, hVG⟩ := hV
  have hcV' : (0 : ℝ) < cV := by exact_mod_cast hcV
  have hVolU : ∀ x (R : ℝ), 1 ≤ R → G.Vol x R ≤ ENNReal.ofReal (CV * R ^ df) := by
    intro x R hR
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_coe_nnreal]
    exact (hVG x R hR).2
  have hVolL : ∀ x (R : ℝ), 1 ≤ R → ENNReal.ofReal (cV * R ^ df) ≤ G.Vol x R := by
    intro x R hR
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_coe_nnreal]
    exact (hVG x R hR).1
  set K : ℝ := CV * 2 ^ |df| / cV with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨(K ^ (1 / p)).toNNReal, fun f r r' hr hrr hr2 => ?_⟩
  have hr0 : 0 < r := by linarith
  have hr'1 : 1 ≤ r' := hr.trans hrr
  have hr'0 : 0 < r' := by linarith
  have h1 := G.Bfun_rpow_le hp (L := ENNReal.ofReal (cV * r ^ df)) (fun x => hVolL x r hr) f
  have h2 := G.Xfun_mono (p := p) hrr f
  have h3 := G.Xfun_le_Bfun hp (fun x => hVolU x r' hr'1) ENNReal.ofReal_ne_top
    (fun x => (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by positivity)) (hVolL x r' hr'1)).ne') f
  have hratio : (r' / r) ^ df ≤ 2 ^ |df| := by
    have hq1 : 1 ≤ r' / r := by rw [le_div_iff₀ hr0]; linarith
    have hq2 : r' / r ≤ 2 := by rw [div_le_iff₀ hr0]; linarith
    calc (r' / r) ^ df ≤ (r' / r) ^ |df| :=
          Real.rpow_le_rpow_of_exponent_le hq1 (le_abs_self df)
      _ ≤ 2 ^ |df| := Real.rpow_le_rpow (by positivity) hq2 (abs_nonneg _)
  have hpow : G.Bfun p r f ^ p ≤ ENNReal.ofReal K * G.Bfun p r' f ^ p := by
    calc G.Bfun p r f ^ p ≤ (ENNReal.ofReal (cV * r ^ df))⁻¹ * G.Xfun p r f := h1
      _ ≤ (ENNReal.ofReal (cV * r ^ df))⁻¹ *
          (ENNReal.ofReal (CV * r' ^ df) * G.Bfun p r' f ^ p) := by
          gcongr
          exact h2.trans h3
      _ = ENNReal.ofReal (CV * (r' / r) ^ df / cV) * G.Bfun p r' f ^ p := by
          rw [← mul_assoc, ← ENNReal.ofReal_inv_of_pos (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          rw [Real.div_rpow hr'0.le hr0.le]
          have : r ^ df ≠ 0 := (Real.rpow_pos_of_pos hr0 _).ne'
          field_simp
      _ ≤ ENNReal.ofReal K * G.Bfun p r' f ^ p := by
          gcongr
          rw [hK]
          gcongr
  refine (rpow_root_le hp hK0 hpow).trans ?_
  gcongr
  exact ENNReal.ofReal_le_ofReal le_rfl

/-- [T1] `prop:critical-comparison`: under (LB) and (SG), `α` is admissible for the heat kernel
functionals (property `P(p,α)`) iff `d_w α` is admissible for the ball averaged functionals. In
particular `α_p^B = d_w α_p^H`, with attainment transferred. -/
theorem critical_comparison (hconn : G.Connected) {ε : ℝ≥0} (hLB : G.DiagLB ε) {df dw : ℝ}
    (hSG : G.SubGaussian df dw) {p α : ℝ} (hp : 1 ≤ p) (hα : 0 ≤ α) :
    PropP G.m G.heatK p α ↔ G.BallAdmissible p (dw * α) := by
  have hp0 : 0 < p := by linarith
  have hdw : 2 ≤ dw := hSG.2.1
  have hdw0 : 0 < dw := by linarith
  obtain ⟨Cc, hc⟩ := G.ball_heat_comparison hconn hLB hSG hp
  obtain ⟨Cb, hCb⟩ := G.Bfun_le_Bfun (G.volGrowth_of_SG hLB hSG) hp0
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨Cb * Cc * C * (2 ^ α : ℝ).toNNReal, fun f hf r hr => ?_⟩
    have hr0 : 0 < r := by linarith
    have hrdw : 1 ≤ r ^ dw := Real.one_le_rpow hr hdw0.le
    set n := ⌈r ^ dw⌉₊ with hn
    have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (by
      rw [hn]; exact (Nat.ceil_pos.mpr (by linarith)).ne')
    have hn_ge : r ^ dw ≤ n := Nat.le_ceil _
    have hn_le : (n : ℝ) ≤ 2 * r ^ dw := by
      have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ r ^ dw)
      rw [← hn] at this
      linarith
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hρ1 : r ≤ (n : ℝ) ^ (1 / dw) := by
      calc r = (r ^ dw) ^ (1 / dw) := by
            rw [← Real.rpow_mul hr0.le, mul_one_div_cancel hdw0.ne', Real.rpow_one]
        _ ≤ (n : ℝ) ^ (1 / dw) := Real.rpow_le_rpow (by positivity) hn_ge (by positivity)
    have hρ2 : (n : ℝ) ^ (1 / dw) ≤ 2 * r := by
      calc (n : ℝ) ^ (1 / dw) ≤ (2 * r ^ dw) ^ (1 / dw) :=
            Real.rpow_le_rpow hn0.le hn_le (by positivity)
        _ = 2 ^ (1 / dw) * r := by
            rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hr0.le,
              mul_one_div_cancel hdw0.ne', Real.rpow_one]
        _ ≤ 2 * r := by
            gcongr
            calc (2 : ℝ) ^ (1 / dw) ≤ 2 ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num)
                    (by rw [div_le_one hdw0]; linarith)
              _ = 2 := Real.rpow_one 2
    have hnα : (n : ℝ≥0∞) ^ α ≤ ENNReal.ofReal (2 ^ α) * ENNReal.ofReal (r ^ (dw * α)) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast,
        ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg n) hα]
      apply ENNReal.ofReal_le_ofReal
      calc (n : ℝ) ^ α ≤ (2 * r ^ dw) ^ α := Real.rpow_le_rpow hn0.le hn_le hα
        _ = 2 ^ α * r ^ (dw * α) := by
            rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hr0.le]
    calc G.Bfun p r f ≤ Cb * G.Bfun p ((n : ℝ) ^ (1 / dw)) f := hCb f r _ hr hρ1 hρ2
      _ ≤ Cb * (Cc * G.NH p n f) := by gcongr; exact (hc f n hn1).1
      _ ≤ Cb * (Cc * (C * (n : ℝ≥0∞) ^ α * G.NH p 1 f)) := by gcongr; exact hC f hf n hn1
      _ ≤ Cb * (Cc * (C * (ENNReal.ofReal (2 ^ α) * ENNReal.ofReal (r ^ (dw * α))) *
            G.gradNorm p f)) := by
          rw [G.NH_one hp0]
          gcongr
      _ = (Cb * Cc * C * (2 ^ α : ℝ).toNNReal : ℝ≥0) * ENNReal.ofReal (r ^ (dw * α)) *
            G.gradNorm p f := by
          rw [show ENNReal.ofReal (2 ^ α) = (((2 : ℝ) ^ α).toNNReal : ℝ≥0∞) from rfl]
          push_cast
          ring
  · rintro ⟨C, hC⟩
    refine ⟨Cc * C, fun f hf n hn => ?_⟩
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hρ1 : 1 ≤ (n : ℝ) ^ (1 / dw) :=
      Real.one_le_rpow (by exact_mod_cast hn) (by positivity)
    have hpow : ENNReal.ofReal (((n : ℝ) ^ (1 / dw)) ^ (dw * α)) = (n : ℝ≥0∞) ^ α := by
      rw [← Real.rpow_mul hn0.le, show 1 / dw * (dw * α) = α by field_simp,
        ← ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg n) hα, ENNReal.ofReal_natCast]
    calc Nfun G.m G.heatK p n f = G.NH p n f := rfl
      _ ≤ Cc * G.Bfun p ((n : ℝ) ^ (1 / dw)) f := (hc f n hn).2
      _ ≤ Cc * (C * ENNReal.ofReal (((n : ℝ) ^ (1 / dw)) ^ (dw * α)) * G.gradNorm p f) := by
          gcongr
          exact hC f hf _ hρ1
      _ = (Cc * C : ℝ≥0) * (n : ℝ≥0∞) ^ α * Nfun G.m G.heatK p 1 f := by
          rw [hpow, ← G.NH_one hp0]
          push_cast
          simp only [NH]
          ring

/-! ### Theorem B, second part: heat kernel dilations (`lem:HK-dilations`) -/

theorem dist_le_of_transN_ne_zero (hconn : G.Connected) :
    ∀ (k : ℕ) (x y : V), G.transN k x y ≠ 0 → G.dist x y ≤ k
  | 0, x, y, h => by
    by_cases hxy : x = y
    · subst hxy
      simp [dist]
    · exact absurd (by simp [transN, hxy]) h
  | k + 1, x, y, h => by
    have h' : ∑ z ∈ G.nbr x, G.trans x z * G.transN k z y ≠ 0 := h
    obtain ⟨z, _, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero h'
    have h1 : G.trans x z ≠ 0 := fun h0 => hz (by rw [h0, zero_mul])
    have h2 : G.transN k z y ≠ 0 := fun h0 => hz (by rw [h0, mul_zero])
    have hc : G.c x z ≠ 0 := fun hc => h1 (by simp [trans, hc])
    have hxz : G.dist x z ≤ 1 := by
      by_cases hxz : x = z
      · subst hxz
        simp [dist]
      · exact ((SimpleGraph.dist_eq_one_iff_adj (G := G.toSimpleGraph)).mpr ⟨hxz, hc⟩).le
    have := G.dist_triangle hconn x z y
    have := dist_le_of_transN_ne_zero hconn k z y h2
    omega

/-- `eq:exact-HK-lower`: `p_N(x,y) ≥ c N^{-d_f/d_w} exp(-C (d/N^{1/d_w})^{d_w/(d_w-1)})`
for `N ≥ 2` and `d(x,y) ≤ N - 1`. -/
theorem heatKernel_exact_lower {ε : ℝ≥0} (hLB : G.DiagLB ε) {df dw : ℝ}
    (hSG : G.SubGaussian df dw) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ N : ℕ, 2 ≤ N → ∀ x y, G.dist x y ≤ N - 1 →
      c * (N : ℝ) ^ (-(df / dw)) *
        Real.exp (-C * ((G.dist x y : ℝ) / (N : ℝ) ^ (1 / dw)) ^ (dw / (dw - 1))) ≤
          (G.heatKernel N x y : ℝ) := by
  obtain ⟨hdf, hdw, c₁, c₂, c₃, c₄, h1, h2, h3, h4, hup, hlow⟩ := hSG
  obtain ⟨hε, hεx⟩ := hLB
  have hε0 : (0 : ℝ) < ε := by exact_mod_cast hε
  have hdw0 : 0 < dw := by linarith
  set θ := dw / (dw - 1) with hθ
  have hθ0 : 0 ≤ θ := div_nonneg hdw0.le (by linarith)
  refine ⟨ε / (1 + ε) * c₃, c₄ * (2 : ℝ) ^ (θ / dw), by positivity, by positivity,
    fun N hN x y hxy => ?_⟩
  have hε1 : (ε : ℝ) ≤ 1 := by
    have := (hεx x).trans (G.trans_le_one x x)
    exact_mod_cast this
  set k := N - 1 with hk
  have hk1 : 1 ≤ k := by omega
  have hkN : k + 1 = N := by omega
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hkN' : (k : ℝ) ≤ N := by exact_mod_cast (by omega : k ≤ N)
  have hN2k : (N : ℝ) ≤ 2 * k := by exact_mod_cast (by omega : N ≤ 2 * k)
  have hl := hlow k hk1 x y hxy
  rw [hkN] at hl
  have hpow : (N : ℝ) ^ (-(df / dw)) ≤ (k : ℝ) ^ (-(df / dw)) :=
    Real.rpow_le_rpow_of_nonpos hk0 hkN' (by
      have : 0 ≤ df / dw := div_nonneg hdf.le hdw0.le
      linarith)
  have hratio : (G.dist x y : ℝ) / (k : ℝ) ^ (1 / dw) ≤
      2 ^ (1 / dw) * ((G.dist x y : ℝ) / (N : ℝ) ^ (1 / dw)) := by
    have hN' : (N : ℝ) ^ (1 / dw) ≤ 2 ^ (1 / dw) * (k : ℝ) ^ (1 / dw) := by
      rw [← Real.mul_rpow (by norm_num) hk0.le]
      exact Real.rpow_le_rpow hN0.le hN2k (by positivity)
    rw [mul_div_assoc', div_le_div_iff₀ (Real.rpow_pos_of_pos hk0 _)
      (Real.rpow_pos_of_pos hN0 _)]
    have : (0 : ℝ) ≤ G.dist x y := Nat.cast_nonneg _
    nlinarith
  have hexp : Real.exp (-(c₄ * (2 : ℝ) ^ (θ / dw)) *
      ((G.dist x y : ℝ) / (N : ℝ) ^ (1 / dw)) ^ θ) ≤
      Real.exp (-c₄ * ((G.dist x y : ℝ) / (k : ℝ) ^ (1 / dw)) ^ θ) := by
    apply Real.exp_le_exp.mpr
    have h5 : ((G.dist x y : ℝ) / (k : ℝ) ^ (1 / dw)) ^ θ ≤
        (2 : ℝ) ^ (θ / dw) * ((G.dist x y : ℝ) / (N : ℝ) ^ (1 / dw)) ^ θ := by
      calc ((G.dist x y : ℝ) / (k : ℝ) ^ (1 / dw)) ^ θ
          ≤ (2 ^ (1 / dw) * ((G.dist x y : ℝ) / (N : ℝ) ^ (1 / dw))) ^ θ :=
            Real.rpow_le_rpow (by positivity) hratio hθ0
        _ = (2 : ℝ) ^ (θ / dw) * ((G.dist x y : ℝ) / (N : ℝ) ^ (1 / dw)) ^ θ := by
            rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by norm_num)]
            congr 2
            ring
    nlinarith
  have hsucc := G.heatKernel_succ_ge ⟨hε, hεx⟩ k x y
  rw [hkN] at hsucc
  have hsucc' : (ε : ℝ) * G.heatKernel k x y ≤ G.heatKernel N x y := by exact_mod_cast hsucc
  have hpk : (0 : ℝ) ≤ G.heatKernel k x y := by positivity
  have hpN : (0 : ℝ) ≤ G.heatKernel N x y := by positivity
  have hmain : (ε : ℝ) * (G.heatKernel k x y + G.heatKernel N x y) ≤
      (1 + ε) * G.heatKernel N x y := by nlinarith
  have h1ε : (0 : ℝ) < 1 + ε := by linarith
  have hlow' : c₃ * (N : ℝ) ^ (-(df / dw)) * Real.exp (-(c₄ * (2 : ℝ) ^ (θ / dw)) *
      ((G.dist x y : ℝ) / (N : ℝ) ^ (1 / dw)) ^ θ) ≤
      (G.heatKernel k x y : ℝ) + G.heatKernel N x y := by
    refine le_trans ?_ hl
    gcongr
  calc ε / (1 + ε) * c₃ * (N : ℝ) ^ (-(df / dw)) * Real.exp (-(c₄ * (2 : ℝ) ^ (θ / dw)) *
        ((G.dist x y : ℝ) / (N : ℝ) ^ (1 / dw)) ^ θ)
      = ε / (1 + ε) * (c₃ * (N : ℝ) ^ (-(df / dw)) * Real.exp (-(c₄ * (2 : ℝ) ^ (θ / dw)) *
        ((G.dist x y : ℝ) / (N : ℝ) ^ (1 / dw)) ^ θ)) := by ring
    _ ≤ ε / (1 + ε) * (G.heatKernel k x y + G.heatKernel N x y) := by gcongr
    _ ≤ G.heatKernel N x y := by
        rw [div_mul_eq_mul_div, div_le_iff₀ h1ε]
        linarith

/-- `y^κ e^{-c y^θ} ≤ K!/c^K` for `y ≥ 0`, `θ ≥ 1`, `K = ⌈κ⌉₊`. -/
theorem rpow_mul_exp_le {κ c θ : ℝ} (hκ : 0 ≤ κ) (hc : 0 < c) (hθ : 1 ≤ θ) {y : ℝ} (hy : 0 ≤ y) :
    y ^ κ * Real.exp (-c * y ^ θ) ≤ 1 + (⌈κ⌉₊.factorial : ℝ) / c ^ ⌈κ⌉₊ := by
  rcases le_or_gt y 1 with h1 | h1
  · have : y ^ κ ≤ 1 := Real.rpow_le_one hy h1 hκ
    have : Real.exp (-c * y ^ θ) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ y ^ θ := by positivity
      nlinarith
    have : 0 ≤ (⌈κ⌉₊.factorial : ℝ) / c ^ ⌈κ⌉₊ := by positivity
    calc y ^ κ * Real.exp (-c * y ^ θ) ≤ 1 * 1 := by gcongr
      _ ≤ _ := by linarith
  · set K := ⌈κ⌉₊ with hK
    have hyK : y ^ κ ≤ y ^ K := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le h1.le (Nat.le_ceil κ)
    have hyθ : y ≤ y ^ θ := by
      simpa using Real.rpow_le_rpow_of_exponent_le h1.le hθ
    have he := Real.pow_div_factorial_le_exp _ (by positivity : 0 ≤ c * y ^ θ) K
    have hK' : (c * y) ^ K ≤ (c * y ^ θ) ^ K :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hyθ hc.le) K
    have hfac : (0 : ℝ) < K.factorial := by positivity
    have h3 : c ^ K * y ^ K ≤ Real.exp (c * y ^ θ) * K.factorial := by
      rw [← mul_pow]
      have := (div_le_iff₀ hfac).mp he
      linarith
    have h4 : y ^ K * Real.exp (-c * y ^ θ) ≤ (K.factorial : ℝ) / c ^ K := by
      rw [neg_mul, Real.exp_neg, le_div_iff₀ (by positivity)]
      have hE := Real.exp_pos (c * y ^ θ)
      calc y ^ K * (Real.exp (c * y ^ θ))⁻¹ * c ^ K = (c ^ K * y ^ K) / Real.exp (c * y ^ θ) := by
            field_simp
        _ ≤ Real.exp (c * y ^ θ) * K.factorial / Real.exp (c * y ^ θ) := by gcongr
        _ = K.factorial := by field_simp
    have : 0 ≤ Real.exp (-c * y ^ θ) := (Real.exp_pos _).le
    calc y ^ κ * Real.exp (-c * y ^ θ) ≤ y ^ K * Real.exp (-c * y ^ θ) := by gcongr
      _ ≤ (K.factorial : ℝ) / c ^ K := h4
      _ ≤ _ := by linarith

/-- [T1] `lem:HK-dilations` with `λ = κ`: `[1 + (d/s^{1/d_w})^κ] p_s ≤ C p_{As}`. -/
theorem heatKernel_dilation (hconn : G.Connected) {ε : ℝ≥0} (hLB : G.DiagLB ε) {df dw : ℝ}
    (hSG : G.SubGaussian df dw) {κ : ℝ} (hκ : 0 ≤ κ) :
    ∃ (C : ℝ) (A : ℕ), 0 ≤ C ∧ 2 ≤ A ∧ ∀ s : ℕ, 1 ≤ s → ∀ x y,
      (1 + ((G.dist x y : ℝ) / (s : ℝ) ^ (1 / dw)) ^ κ) * G.heatKernel s x y ≤
        C * G.heatKernel (A * s) x y := by
  obtain ⟨c, C', hc, hC', hexact⟩ := G.heatKernel_exact_lower hLB hSG
  obtain ⟨hdf, hdw, c₁, c₂, c₃, c₄, h1, h2, h3, h4, hup, hlow⟩ := hSG
  have hdw0 : 0 < dw := by linarith
  set θ := dw / (dw - 1) with hθ
  have hθ1 : 1 ≤ θ := by rw [hθ, le_div_iff₀ (by linarith)]; linarith
  have hθ0 : 0 < θ := by linarith
  -- choose A with C' A^{-θ/dw} ≤ c₂/2
  set A : ℕ := max 2 ⌈(2 * C' / c₂) ^ (dw / θ)⌉₊ with hA
  have hA2 : 2 ≤ A := le_max_left _ _
  have hA0 : (0 : ℝ) < A := by exact_mod_cast (by omega : 0 < A)
  have hAbig : C' * ((A : ℝ) ^ (1 / dw)) ^ (-θ) ≤ c₂ / 2 := by
    have hA1 : (2 * C' / c₂) ^ (dw / θ) ≤ A := by
      calc (2 * C' / c₂) ^ (dw / θ) ≤ ⌈(2 * C' / c₂) ^ (dw / θ)⌉₊ := Nat.le_ceil _
        _ ≤ A := by exact_mod_cast le_max_right _ _
    have hpow : 2 * C' / c₂ ≤ ((A : ℝ) ^ (1 / dw)) ^ θ := by
      rw [← Real.rpow_mul hA0.le]
      calc 2 * C' / c₂ = ((2 * C' / c₂) ^ (dw / θ)) ^ (1 / dw * θ) := by
            rw [← Real.rpow_mul (by positivity)]
            rw [show dw / θ * (1 / dw * θ) = 1 by field_simp, Real.rpow_one]
        _ ≤ (A : ℝ) ^ (1 / dw * θ) := Real.rpow_le_rpow (by positivity) hA1 (by positivity)
    rw [Real.rpow_neg (by positivity)]
    have hApos : 0 < ((A : ℝ) ^ (1 / dw)) ^ θ := by positivity
    rw [← div_eq_mul_inv, div_le_iff₀ hApos]
    calc C' = c₂ / 2 * (2 * C' / c₂) := by field_simp
      _ ≤ c₂ / 2 * ((A : ℝ) ^ (1 / dw)) ^ θ := by gcongr
  set Kc := 1 + (⌈κ⌉₊.factorial : ℝ) / (c₂ / 2) ^ ⌈κ⌉₊ with hKc
  have hKc0 : 0 ≤ Kc := by positivity
  refine ⟨c₁ / c * (A : ℝ) ^ (df / dw) * (1 + Kc), A, by positivity, hA2, fun s hs x y => ?_⟩
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  by_cases hp0 : G.heatKernel s x y = 0
  · rw [hp0]
    simp only [NNReal.coe_zero, mul_zero]
    positivity
  have htr : G.transN s x y ≠ 0 := by
    intro h0
    apply hp0
    simp [heatKernel, h0]
  have hds := G.dist_le_of_transN_ne_zero hconn s x y htr
  have hAs : 2 ≤ A * s := by nlinarith
  have hdAs : G.dist x y ≤ A * s - 1 := by
    have : s ≤ A * s - 1 := by
      have : 2 * s ≤ A * s := Nat.mul_le_mul_right s hA2
      omega
    omega
  have hlowAs := hexact (A * s) hAs x y hdAs
  have hupS := hup s hs x y
  set y' := (G.dist x y : ℝ) / (s : ℝ) ^ (1 / dw) with hy'
  have hy0 : 0 ≤ y' := by positivity
  have hAsr : ((A * s : ℕ) : ℝ) ^ (1 / dw) = (A : ℝ) ^ (1 / dw) * (s : ℝ) ^ (1 / dw) := by
    push_cast
    exact Real.mul_rpow hA0.le hs0.le
  have hyA : (G.dist x y : ℝ) / ((A * s : ℕ) : ℝ) ^ (1 / dw) = y' / (A : ℝ) ^ (1 / dw) := by
    rw [hAsr, hy', div_div, mul_comm]
  have hyAθ : (y' / (A : ℝ) ^ (1 / dw)) ^ θ = ((A : ℝ) ^ (1 / dw)) ^ (-θ) * y' ^ θ := by
    rw [Real.div_rpow hy0 (by positivity), Real.rpow_neg (by positivity)]
    ring
  rw [hyA, hyAθ] at hlowAs
  have hpowAs : ((A * s : ℕ) : ℝ) ^ (-(df / dw)) = (A : ℝ) ^ (-(df / dw)) * (s : ℝ) ^ (-(df / dw)) := by
    push_cast
    exact Real.mul_rpow hA0.le hs0.le
  rw [hpowAs] at hlowAs
  -- e^{-C' A^{-θ/dw} y^θ} ≥ e^{-(c₂/2) y^θ}
  have hexp1 : Real.exp (-(c₂ / 2) * y' ^ θ) ≤
      Real.exp (-C' * (((A : ℝ) ^ (1 / dw)) ^ (-θ) * y' ^ θ)) := by
    apply Real.exp_le_exp.mpr
    have : 0 ≤ y' ^ θ := by positivity
    nlinarith
  have hsplit : Real.exp (-c₂ * y' ^ θ) =
      Real.exp (-(c₂ / 2) * y' ^ θ) * Real.exp (-(c₂ / 2) * y' ^ θ) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hbound : (1 + y' ^ κ) * Real.exp (-(c₂ / 2) * y' ^ θ) ≤ 1 + Kc := by
    have := rpow_mul_exp_le hκ (by positivity : 0 < c₂ / 2) hθ1 hy0
    have : Real.exp (-(c₂ / 2) * y' ^ θ) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ y' ^ θ := by positivity
      nlinarith
    nlinarith
  have hAdf : (A : ℝ) ^ (df / dw) * (A : ℝ) ^ (-(df / dw)) = 1 := by
    rw [← Real.rpow_add hA0, add_neg_cancel, Real.rpow_zero]
  have hE := Real.exp_pos (-(c₂ / 2) * y' ^ θ)
  calc (1 + y' ^ κ) * (G.heatKernel s x y : ℝ)
      ≤ (1 + y' ^ κ) * (c₁ * (s : ℝ) ^ (-(df / dw)) * Real.exp (-c₂ * y' ^ θ)) := by
        gcongr
    _ = c₁ * (s : ℝ) ^ (-(df / dw)) * Real.exp (-(c₂ / 2) * y' ^ θ) *
          ((1 + y' ^ κ) * Real.exp (-(c₂ / 2) * y' ^ θ)) := by rw [hsplit]; ring
    _ ≤ c₁ * (s : ℝ) ^ (-(df / dw)) * Real.exp (-(c₂ / 2) * y' ^ θ) * (1 + Kc) := by gcongr
    _ = c₁ / c * (A : ℝ) ^ (df / dw) * (1 + Kc) *
          (c * ((A : ℝ) ^ (-(df / dw)) * (s : ℝ) ^ (-(df / dw))) *
            Real.exp (-(c₂ / 2) * y' ^ θ)) := by
        have hc0 : c ≠ 0 := hc.ne'
        calc c₁ * (s : ℝ) ^ (-(df / dw)) * Real.exp (-(c₂ / 2) * y' ^ θ) * (1 + Kc)
            = c₁ / c * c * ((A : ℝ) ^ (df / dw) * (A : ℝ) ^ (-(df / dw))) *
                (s : ℝ) ^ (-(df / dw)) * Real.exp (-(c₂ / 2) * y' ^ θ) * (1 + Kc) := by
              rw [hAdf, div_mul_cancel₀ _ hc0]
              ring
          _ = _ := by ring
    _ ≤ c₁ / c * (A : ℝ) ^ (df / dw) * (1 + Kc) * G.heatKernel (A * s) x y := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine le_trans ?_ hlowAs
        exact mul_le_mul_of_nonneg_left hexp1 (by positivity)

/-- [T2] `lem:weighted-interpolation`: under (wBE(κ)) and `RieszThorinHyp`,
`‖w_s^{2/q-1} T_{n,s} J‖_{L^q(ν_s)} ≤ 2 n^{1/q} (C n^{1-κ/d_w})^{1-2/q} ‖J‖_{L^q(ν_{ns})}`. -/
theorem bridge_Lq_s {dw κ : ℝ} (hdw : 2 ≤ dw) (hκ0 : 0 < κ) (hκ : κ < dw)
    (hwBE : G.WeakBE dw κ) (hRT : RieszThorinHyp) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n s : ℕ, 1 ≤ n → 1 ≤ s → ∀ (S : Finset V) (J : V → V → ℝ),
      (∀ a b, J b a = -J a b) → (∀ a b, J a b ≠ 0 → a ∈ S ∧ b ∈ S) → ∀ q : ℝ, 2 ≤ q →
      (∑ u ∈ G.nbhd (n * s) S, ∑ v ∈ G.nbhd (n * s) S,
          |G.bridgeT n s J u v| ^ q * ((1 + ((G.dist u v : ℝ) / (s : ℝ) ^ (1 / dw)) ^ κ) ^ (2 - q) *
            ((G.m u : ℝ) * G.transN s u v))) ^ (1 / q) ≤
        2 * Real.sqrt n ^ (2 / q) * (C * (n : ℝ) ^ (1 - κ / dw)) ^ (1 - 2 / q) *
          (∑ a ∈ S, ∑ b ∈ S, |J a b| ^ q * ((G.m a : ℝ) * G.transN (n * s) a b)) ^ (1 / q) := by
  classical
  obtain ⟨C₀, hC₀0, hC₀⟩ := G.bridgeT_wBE_le hdw hκ0 hκ hwBE
  refine ⟨C₀, hC₀0, fun n s hn hs S J hJa hJ q hq => ?_⟩
  set R := G.nbhd (n * s) S with hR
  set wt : V → V → ℝ := fun u v => 1 + ((G.dist u v : ℝ) / (s : ℝ) ^ (1 / dw)) ^ κ with hwt
  have hwt1 : ∀ u v, 1 ≤ wt u v := fun u v => by
    simp only [hwt]
    have : 0 ≤ ((G.dist u v : ℝ) / (s : ℝ) ^ (1 / dw)) ^ κ := by positivity
    linarith
  have hwt0 : ∀ u v, 0 < wt u v := fun u v => by linarith [hwt1 u v]
  set ext : ({p : V × V // p ∈ S ×ˢ S} → ℝ) → V → V → ℝ := fun h a b =>
    if hab : (a, b) ∈ S ×ˢ S then h ⟨(a, b), hab⟩ else 0 with hext_def
  set A : ({p : V × V // p ∈ S ×ˢ S} → ℝ) → V → V → ℝ := fun h a b =>
    (ext h a b - ext h b a) / 2 with hA_def
  have hA_anti : ∀ h a b, A h b a = -A h a b := fun h a b => by
    simp only [hA_def]
    ring
  have hA_supp : ∀ h a b, A h a b ≠ 0 → a ∈ S ∧ b ∈ S := by
    intro h a b hne
    by_contra hn
    have h1 : (a, b) ∉ S ×ˢ S := fun hm => hn (Finset.mem_product.mp hm)
    have h2 : (b, a) ∉ S ×ˢ S := fun hm => hn (Finset.mem_product.mp hm).symm
    apply hne
    simp only [hA_def, hext_def, dif_neg h1, dif_neg h2]
    ring
  have hA_add : ∀ h₁ h₂, A (h₁ + h₂) = fun a b => A h₁ a b + A h₂ a b := by
    intro h₁ h₂
    funext a b
    simp only [hA_def, hext_def]
    split_ifs <;> (try simp only [Pi.add_apply]) <;> ring
  have hA_smul : ∀ (c : ℝ) h, A (c • h) = fun a b => c * A h a b := by
    intro c h
    funext a b
    simp only [hA_def, hext_def]
    split_ifs <;> (try simp only [Pi.smul_apply, smul_eq_mul]) <;> ring
  let T : ({p : V × V // p ∈ S ×ˢ S} → ℝ) →ₗ[ℝ] ({p : V × V // p ∈ R ×ˢ R} → ℝ) :=
    { toFun := fun h y => (wt y.1.1 y.1.2)⁻¹ * G.bridgeT n s (A h) y.1.1 y.1.2
      map_add' := fun h₁ h₂ => by
        funext y
        simp only [Pi.add_apply, hA_add, G.bridgeT_add, mul_add]
      map_smul' := fun c h => by
        funext y
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, hA_smul, G.bridgeT_smul]
        ring }
  have hT : ∀ h y, T h y = (wt y.1.1 y.1.2)⁻¹ * G.bridgeT n s (A h) y.1.1 y.1.2 :=
    fun _ _ => rfl
  have sumX : ∀ F : V → V → ℝ, ∑ x : {p : V × V // p ∈ S ×ˢ S}, F x.1.1 x.1.2 =
      ∑ a ∈ S, ∑ b ∈ S, F a b := by
    intro F
    rw [Finset.sum_coe_sort (S ×ˢ S) (fun p => F p.1 p.2), Finset.sum_product]
  have sumY : ∀ F : V → V → ℝ, ∑ y : {p : V × V // p ∈ R ×ˢ R}, F y.1.1 y.1.2 =
      ∑ u ∈ R, ∑ v ∈ R, F u v := by
    intro F
    rw [Finset.sum_coe_sort (R ×ˢ R) (fun p => F p.1 p.2), Finset.sum_product]
  set μ : {p : V × V // p ∈ S ×ˢ S} → ℝ := fun x =>
    (G.m x.1.1 : ℝ) * G.transN (n * s) x.1.1 x.1.2 with hμ_def
  set ν : {p : V × V // p ∈ R ×ˢ R} → ℝ := fun y =>
    wt y.1.1 y.1.2 ^ 2 * ((G.m y.1.1 : ℝ) * G.transN s y.1.1 y.1.2) with hν_def
  have hμ : ∀ x, 0 ≤ μ x := fun x => by simp only [hμ_def]; positivity
  have hν : ∀ y, 0 ≤ ν y := fun y => by simp only [hν_def]; positivity
  have hextX : ∀ (h : {p : V × V // p ∈ S ×ˢ S} → ℝ) (x : {p : V × V // p ∈ S ×ˢ S}),
      ext h x.1.1 x.1.2 = h x := by
    intro h x
    simp only [hext_def]
    rw [dif_pos (by simp only [Prod.mk.eta]; exact x.2)]
  have hsymm : ∀ a b, (G.m a : ℝ) * G.transN (n * s) a b =
      (G.m b : ℝ) * G.transN (n * s) b a :=
    fun a b => G.m_mul_transN_real (n * s) a b
  have hL2 : ∀ h, ∑ y, T h y ^ 2 * ν y ≤ Real.sqrt n ^ 2 * ∑ x, h x ^ 2 * μ x := by
    intro h
    have hb := G.bridge_L2_s n s S (A h) (hA_anti h) (hA_supp h)
    have e1 : ∑ y, T h y ^ 2 * ν y = ∑ u ∈ R, ∑ v ∈ R,
        (G.m u : ℝ) * G.transN s u v * G.bridgeT n s (A h) u v ^ 2 := by
      rw [← sumY]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [hT]
      simp only [hν_def]
      have := (hwt0 y.1.1 y.1.2).ne'
      field_simp
    have e2 : ∑ x, h x ^ 2 * μ x = ∑ a ∈ S, ∑ b ∈ S,
        (G.m a : ℝ) * G.transN (n * s) a b * ext h a b ^ 2 := by
      rw [← sumX]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hextX]
      simp only [hμ_def]
      ring
    have e3 : ∑ a ∈ S, ∑ b ∈ S, (G.m a : ℝ) * G.transN (n * s) a b * A h a b ^ 2 ≤
        ∑ a ∈ S, ∑ b ∈ S, (G.m a : ℝ) * G.transN (n * s) a b * ext h a b ^ 2 := by
      have hY : ∑ a ∈ S, ∑ b ∈ S, (G.m a : ℝ) * G.transN (n * s) a b * ext h b a ^ 2 =
          ∑ a ∈ S, ∑ b ∈ S, (G.m a : ℝ) * G.transN (n * s) a b * ext h a b ^ 2 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hsymm]
      have hpt : ∑ a ∈ S, ∑ b ∈ S, (G.m a : ℝ) * G.transN (n * s) a b * A h a b ^ 2 ≤
          ∑ a ∈ S, ∑ b ∈ S, ((G.m a : ℝ) * G.transN (n * s) a b * ext h a b ^ 2 / 2 +
            (G.m a : ℝ) * G.transN (n * s) a b * ext h b a ^ 2 / 2) := by
        refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
        have h0 : 0 ≤ (G.m a : ℝ) * G.transN (n * s) a b := by positivity
        simp only [hA_def]
        nlinarith [mul_nonneg h0 (sq_nonneg (ext h a b + ext h b a))]
      simp only [Finset.sum_add_distrib, ← Finset.sum_div] at hpt
      rw [hY] at hpt
      linarith
    rw [e1, e2, Real.sq_sqrt (Nat.cast_nonneg n)]
    exact hb.trans (mul_le_mul_of_nonneg_left e3 (Nat.cast_nonneg n))
  have hLinf : ∀ h M, 0 ≤ M → (∀ x, |h x| ≤ M) → ∀ y, 0 < ν y →
      |T h y| ≤ (C₀ * (n : ℝ) ^ (1 - κ / dw)) * M := by
    intro h M hM hhM y hy
    rw [hT]
    have hext : ∀ a b, |ext h a b| ≤ M := by
      intro a b
      simp only [hext_def]
      split_ifs
      · exact hhM _
      · simpa using hM
    have hAb : ∀ a b, |A h a b| ≤ M := by
      intro a b
      simp only [hA_def]
      rw [abs_div, abs_two]
      have := abs_sub (ext h a b) (ext h b a)
      have := hext a b
      have := hext b a
      linarith
    have hw0 := hwt0 y.1.1 y.1.2
    have hB := hC₀ n s hn hs (A h) M (hA_anti h) hAb y.1.1 y.1.2
    rw [abs_mul, abs_inv, abs_of_pos hw0]
    calc (wt y.1.1 y.1.2)⁻¹ * |G.bridgeT n s (A h) y.1.1 y.1.2|
        ≤ (wt y.1.1 y.1.2)⁻¹ * (C₀ * (n : ℝ) ^ (1 - κ / dw) * (wt y.1.1 y.1.2 * M)) := by
          gcongr
      _ = C₀ * (n : ℝ) ^ (1 - κ / dw) * M := by
          field_simp
  have hmain := hRT _ _ μ ν hμ hν T (Real.sqrt n) (C₀ * (n : ℝ) ^ (1 - κ / dw))
    (Real.sqrt_nonneg _) (by positivity) hL2 hLinf q hq
    (fun x => J x.1.1 x.1.2)
  have hAJ : A (fun x => J x.1.1 x.1.2) = J := by
    funext a b
    simp only [hA_def, hext_def]
    by_cases h1 : (a, b) ∈ S ×ˢ S
    · have h2 : (b, a) ∈ S ×ˢ S :=
        Finset.mem_product.mpr ⟨(Finset.mem_product.mp h1).2, (Finset.mem_product.mp h1).1⟩
      rw [dif_pos h1, dif_pos h2, hJa]
      ring
    · have h2 : (b, a) ∉ S ×ˢ S := fun hm =>
        h1 (Finset.mem_product.mpr ⟨(Finset.mem_product.mp hm).2, (Finset.mem_product.mp hm).1⟩)
      have hz : J a b = 0 := by
        by_contra hne
        exact h1 (Finset.mem_product.mpr (hJ a b hne))
      rw [dif_neg h1, dif_neg h2, hz]
      ring
  have hq0 : 0 < q := by linarith
  have hconv : ∀ (w x : ℝ), 0 < w → |w⁻¹ * x| ^ q * w ^ 2 = |x| ^ q * w ^ (2 - q) := by
    intro w x hw
    rw [abs_mul, abs_inv, abs_of_pos hw, Real.mul_rpow (by positivity) (abs_nonneg _),
      Real.inv_rpow hw.le, ← Real.rpow_neg hw.le, ← Real.rpow_two, mul_comm ((w ^ (-q))),
      mul_assoc, ← Real.rpow_add hw]
    ring_nf
  have eL : ∑ y, |T (fun x => J x.1.1 x.1.2) y| ^ q * ν y = ∑ u ∈ R, ∑ v ∈ R,
      |G.bridgeT n s J u v| ^ q * ((1 + ((G.dist u v : ℝ) / (s : ℝ) ^ (1 / dw)) ^ κ) ^ (2 - q) *
        ((G.m u : ℝ) * G.transN s u v)) := by
    rw [← sumY]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hT, hAJ]
    simp only [hν_def]
    rw [← mul_assoc, hconv _ _ (hwt0 y.1.1 y.1.2), mul_assoc]
  have eR : ∑ x : {p : V × V // p ∈ S ×ˢ S}, |J x.1.1 x.1.2| ^ q * μ x =
      ∑ a ∈ S, ∑ b ∈ S, |J a b| ^ q * ((G.m a : ℝ) * G.transN (n * s) a b) := by
    rw [← sumX]
  rw [eL, eR] at hmain
  exact hmain

/-! ### Theorem B, second part: weak monotonicity at all scales -/

/-- Weight `1 + (d(u,v)/s^{1/d_w})^κ` of the scale-`s` bridge estimate. -/
noncomputable def dilW (dw κ : ℝ) (s : ℕ) (u v : V) : ℝ :=
  1 + ((G.dist u v : ℝ) / (s : ℝ) ^ (1 / dw)) ^ κ

theorem one_le_dilW (dw κ : ℝ) (s : ℕ) (u v : V) : 1 ≤ G.dilW dw κ s u v := by
  unfold dilW
  have : 0 ≤ ((G.dist u v : ℝ) / (s : ℝ) ^ (1 / dw)) ^ κ := by positivity
  linarith

/-- Duality identity at scale `s`:
`∑_{S×S} |Df|^p ν_{ns} = ∑ Df · T_{n,s}(Df|Df|^{p-2} 1_{S×S}) ν_s`. -/
theorem dual_identity_s (n s : ℕ) (f : V → ℝ) (hf : (Function.support f).Finite) {p : ℝ}
    (hp : 0 < p) (S : Finset V) :
    ∑ a ∈ S, ∑ b ∈ S, |f a - f b| ^ p * ((G.m a : ℝ) * G.transN (n * s) a b) =
      ∑ u ∈ G.nbhd (n * s) S, ∑ v ∈ G.nbhd (n * s) S,
        (f u - f v) * G.bridgeT n s (dualJ f p S) u v * ((G.m u : ℝ) * G.transN s u v) := by
  have hid := G.bridge_identity n s f hf (dualJ f p S)
  have hL : ∑' a, ∑' b, (f a - f b) * dualJ f p S a b * G.nu (n * s) a b =
      ∑ a ∈ S, ∑ b ∈ S, |f a - f b| ^ p * ((G.m a : ℝ) * G.transN (n * s) a b) := by
    rw [tsum_eq_sum (s := S) (fun a ha => by
      have h0 : ∀ b, (f a - f b) * dualJ f p S a b * G.nu (n * s) a b = 0 := fun b => by
        have : dualJ f p S a b = 0 := by
          by_contra h
          exact ha (dualJ_supp f p S a b h).1
        rw [this, mul_zero, zero_mul]
      simp only [h0, tsum_zero])]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [tsum_eq_sum (s := S) (fun b hb => by
      have : dualJ f p S a b = 0 := by
        by_contra h
        exact hb (dualJ_supp f p S a b h).2
      rw [this, mul_zero, zero_mul])]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [nu_eq]
    unfold dualJ
    rw [if_pos ⟨ha, hb⟩, mul_dualJ hp]
    ring
  have hz : ∀ u v, ¬ (u ∈ G.nbhd (n * s) S ∧ v ∈ G.nbhd (n * s) S) →
      G.bridgeT n s (dualJ f p S) u v = 0 :=
    G.bridgeT_eq_zero_s n s S (dualJ f p S) (dualJ_supp f p S)
  have hR : ∑' u, ∑' v, (f u - f v) * G.bridgeT n s (dualJ f p S) u v * G.nu s u v =
      ∑ u ∈ G.nbhd (n * s) S, ∑ v ∈ G.nbhd (n * s) S,
        (f u - f v) * G.bridgeT n s (dualJ f p S) u v * ((G.m u : ℝ) * G.transN s u v) := by
    rw [tsum_eq_sum (s := G.nbhd (n * s) S) (fun u hu => by
      have h0 : ∀ v, (f u - f v) * G.bridgeT n s (dualJ f p S) u v * G.nu s u v = 0 :=
        fun v => by rw [hz u v (fun h => hu h.1), mul_zero, zero_mul]
      simp only [h0, tsum_zero])]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [tsum_eq_sum (s := G.nbhd (n * s) S) (fun v hv => by
      rw [hz u v (fun h => hv h.2), mul_zero, zero_mul])]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [nu_eq]
    ring
  rw [← hL, hid, hR]

/-- Core estimate of `thm:HK-WM` at scale `s`: for finitely supported `f`,
`(∑_{S×S} |Df|^p ν_{ns})^{1/p} ≤ K n^{β_p(κ)} (∑_{R×R} |Df|^p w_s^{2-p} ν_s)^{1/p}`. -/
theorem thmB_key_s {dw κ : ℝ} (hdw : 2 ≤ dw) (hκ0 : 0 < κ) (hκ : κ < dw)
    (hwBE : G.WeakBE dw κ) {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2)
    (hRT : 1 < p → RieszThorinHyp) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n s : ℕ, 1 ≤ n → 1 ≤ s → ∀ f : V → ℝ, (Function.support f).Finite →
      ∀ S : Finset V,
      (∑ a ∈ S, ∑ b ∈ S, |f a - f b| ^ p * ((G.m a : ℝ) * G.transN (n * s) a b)) ^ (1 / p) ≤
        K * (n : ℝ) ^ (1 / p + (1 - 2 / p) * (κ / dw)) *
          (∑ u ∈ G.nbhd (n * s) S, ∑ v ∈ G.nbhd (n * s) S,
            |f u - f v| ^ p * (G.dilW dw κ s u v ^ (2 - p) *
              ((G.m u : ℝ) * G.transN s u v))) ^ (1 / p) := by
  classical
  have hp0 : 0 < p := by linarith
  rcases hp1.lt_or_eq with hp1 | hp1
  · obtain ⟨C, hC0, hC⟩ := G.bridge_Lq_s hdw hκ0 hκ hwBE (hRT hp1)
    set q := p / (p - 1) with hq
    have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp1
    have hpq1 : 1 / p + 1 / q = 1 := by
      have := hpq.inv_add_inv_eq_one
      simpa [one_div] using this
    have hq0 : 0 < q := by rw [hq]; exact div_pos hp0 (by linarith)
    have hq2 : 2 ≤ q := by
      rw [hq, le_div_iff₀ (by linarith)]
      linarith
    refine ⟨2 * C ^ (1 - 2 / q), by positivity, fun n s hn hs f hf S => ?_⟩
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    set R := G.nbhd (n * s) S with hR
    set Sig := ∑ a ∈ S, ∑ b ∈ S, |f a - f b| ^ p * ((G.m a : ℝ) * G.transN (n * s) a b)
      with hSig
    set N1 := ∑ u ∈ R, ∑ v ∈ R, |f u - f v| ^ p * (G.dilW dw κ s u v ^ (2 - p) *
      ((G.m u : ℝ) * G.transN s u v)) with hN1
    set TJ := ∑ u ∈ R, ∑ v ∈ R, |G.bridgeT n s (dualJ f p S) u v| ^ q *
      (G.dilW dw κ s u v ^ (2 - q) * ((G.m u : ℝ) * G.transN s u v)) with hTJ
    have hw0 : ∀ u v, 0 < G.dilW dw κ s u v := fun u v =>
      lt_of_lt_of_le one_pos (G.one_le_dilW dw κ s u v)
    have hSig0 : 0 ≤ Sig :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
    have hN10 : 0 ≤ N1 :=
      Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => by
        have := hw0 u v
        positivity
    have hdual : Sig = ∑ u ∈ R, ∑ v ∈ R,
        (f u - f v) * G.bridgeT n s (dualJ f p S) u v * ((G.m u : ℝ) * G.transN s u v) :=
      G.dual_identity_s n s f hf hp0 S
    have hexp0 : (2 - p) * (1 / p) + (2 - q) * (1 / q) = 0 := by
      have h1 : p * (1 / p) = 1 := mul_one_div_cancel hp0.ne'
      have h2 : q * (1 / q) = 1 := mul_one_div_cancel hq0.ne'
      linear_combination 2 * hpq1 - h1 - h2
    have hω : ∀ u v, (G.dilW dw κ s u v ^ (2 - p) * ((G.m u : ℝ) * G.transN s u v)) ^ (1 / p) *
        (G.dilW dw κ s u v ^ (2 - q) * ((G.m u : ℝ) * G.transN s u v)) ^ (1 / q) =
        (G.m u : ℝ) * G.transN s u v := by
      intro u v
      have hw1 := hw0 u v
      have hν : 0 ≤ (G.m u : ℝ) * G.transN s u v := by positivity
      rw [Real.mul_rpow (by positivity) hν, Real.mul_rpow (by positivity) hν,
        ← Real.rpow_mul hw1.le, ← Real.rpow_mul hw1.le]
      have e : G.dilW dw κ s u v ^ ((2 - p) * (1 / p)) *
          G.dilW dw κ s u v ^ ((2 - q) * (1 / q)) = 1 := by
        rw [← Real.rpow_add hw1, hexp0, Real.rpow_zero]
      have e' : ((G.m u : ℝ) * G.transN s u v) ^ (1 / p) *
          ((G.m u : ℝ) * G.transN s u v) ^ (1 / q) = (G.m u : ℝ) * G.transN s u v := by
        rw [← Real.rpow_add' hν (by rw [hpq1]; norm_num), hpq1, Real.rpow_one]
      calc _ = (G.dilW dw κ s u v ^ ((2 - p) * (1 / p)) *
            G.dilW dw κ s u v ^ ((2 - q) * (1 / q))) *
            (((G.m u : ℝ) * G.transN s u v) ^ (1 / p) *
              ((G.m u : ℝ) * G.transN s u v) ^ (1 / q)) := by ring
        _ = _ := by rw [e, e', one_mul]
    have hhold : ∑ u ∈ R, ∑ v ∈ R,
        (f u - f v) * G.bridgeT n s (dualJ f p S) u v * ((G.m u : ℝ) * G.transN s u v) ≤
        N1 ^ (1 / p) * TJ ^ (1 / q) := by
      have h := Real.inner_le_Lp_mul_Lq (R ×ˢ R)
        (fun x => (f x.1 - f x.2) * (G.dilW dw κ s x.1 x.2 ^ (2 - p) *
          ((G.m x.1 : ℝ) * G.transN s x.1 x.2)) ^ (1 / p))
        (fun x => G.bridgeT n s (dualJ f p S) x.1 x.2 *
          (G.dilW dw κ s x.1 x.2 ^ (2 - q) * ((G.m x.1 : ℝ) * G.transN s x.1 x.2)) ^ (1 / q))
        hpq
      simp only [Finset.sum_product] at h
      have e1 : ∀ u v, (f u - f v) * (G.dilW dw κ s u v ^ (2 - p) *
          ((G.m u : ℝ) * G.transN s u v)) ^ (1 / p) *
          (G.bridgeT n s (dualJ f p S) u v * (G.dilW dw κ s u v ^ (2 - q) *
            ((G.m u : ℝ) * G.transN s u v)) ^ (1 / q)) =
          (f u - f v) * G.bridgeT n s (dualJ f p S) u v * ((G.m u : ℝ) * G.transN s u v) := by
        intro u v
        linear_combination ((f u - f v) * G.bridgeT n s (dualJ f p S) u v) * hω u v
      have e2 : ∀ u v, |(f u - f v) * (G.dilW dw κ s u v ^ (2 - p) *
          ((G.m u : ℝ) * G.transN s u v)) ^ (1 / p)| ^ p =
          |f u - f v| ^ p * (G.dilW dw κ s u v ^ (2 - p) * ((G.m u : ℝ) * G.transN s u v)) := by
        intro u v
        have hw : 0 ≤ G.dilW dw κ s u v ^ (2 - p) * ((G.m u : ℝ) * G.transN s u v) := by
          have := hw0 u v
          positivity
        rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hw _),
          Real.mul_rpow (abs_nonneg _) (Real.rpow_nonneg hw _), ← Real.rpow_mul hw,
          one_div_mul_cancel hp0.ne', Real.rpow_one]
      have e3 : ∀ u v, |G.bridgeT n s (dualJ f p S) u v * (G.dilW dw κ s u v ^ (2 - q) *
          ((G.m u : ℝ) * G.transN s u v)) ^ (1 / q)| ^ q =
          |G.bridgeT n s (dualJ f p S) u v| ^ q *
            (G.dilW dw κ s u v ^ (2 - q) * ((G.m u : ℝ) * G.transN s u v)) := by
        intro u v
        have hw : 0 ≤ G.dilW dw κ s u v ^ (2 - q) * ((G.m u : ℝ) * G.transN s u v) := by
          have := hw0 u v
          positivity
        rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hw _),
          Real.mul_rpow (abs_nonneg _) (Real.rpow_nonneg hw _), ← Real.rpow_mul hw,
          one_div_mul_cancel hq0.ne', Real.rpow_one]
      simp only [e1, e2, e3] at h
      exact h
    have hJq : ∑ a ∈ S, ∑ b ∈ S, |dualJ f p S a b| ^ q *
        ((G.m a : ℝ) * G.transN (n * s) a b) = Sig := by
      refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
      unfold dualJ
      rw [if_pos ⟨ha, hb⟩, hq, abs_dualJ_rpow hp1]
    have hLq : TJ ^ (1 / q) ≤ 2 * Real.sqrt n ^ (2 / q) *
        (C * (n : ℝ) ^ (1 - κ / dw)) ^ (1 - 2 / q) * Sig ^ (1 / q) := by
      have h := hC n s hn hs S (dualJ f p S) (dualJ_anti f p S) (dualJ_supp f p S) q hq2
      rw [hJq] at h
      exact h
    have hconst : 2 * Real.sqrt n ^ (2 / q) * (C * (n : ℝ) ^ (1 - κ / dw)) ^ (1 - 2 / q) =
        2 * C ^ (1 - 2 / q) * (n : ℝ) ^ (1 / p + (1 - 2 / p) * (κ / dw)) := by
      have h1q : 1 / q = 1 - 1 / p := by linarith
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn0.le,
        Real.mul_rpow hC0 (Real.rpow_nonneg hn0.le _), ← Real.rpow_mul hn0.le]
      have hexp : 1 / p + (1 - 2 / p) * (κ / dw) =
          1 / 2 * (2 / q) + (1 - κ / dw) * (1 - 2 / q) := by
        rw [show 2 / q = 2 * (1 / q) by ring, h1q]
        ring
      rw [hexp, Real.rpow_add hn0]
      ring
    have hmain : Sig ≤ (2 * C ^ (1 - 2 / q) * (n : ℝ) ^ (1 / p + (1 - 2 / p) * (κ / dw)) *
        N1 ^ (1 / p)) * Sig ^ (1 / q) := by
      calc Sig ≤ N1 ^ (1 / p) * TJ ^ (1 / q) := hdual ▸ hhold
        _ ≤ N1 ^ (1 / p) * (2 * Real.sqrt n ^ (2 / q) *
            (C * (n : ℝ) ^ (1 - κ / dw)) ^ (1 - 2 / q) * Sig ^ (1 / q)) :=
          mul_le_mul_of_nonneg_left hLq (by positivity)
        _ = _ := by rw [hconst]; ring
    rcases hSig0.eq_or_lt with h0 | hpos
    · rw [← h0, Real.zero_rpow (by positivity)]
      positivity
    · have hsplit : Sig = Sig ^ (1 / p) * Sig ^ (1 / q) := by
        rw [← Real.rpow_add hpos, hpq1, Real.rpow_one]
      have hq' : 0 < Sig ^ (1 / q) := Real.rpow_pos_of_pos hpos _
      have h2 : Sig ^ (1 / p) * Sig ^ (1 / q) ≤ (2 * C ^ (1 - 2 / q) *
          (n : ℝ) ^ (1 / p + (1 - 2 / p) * (κ / dw)) * N1 ^ (1 / p)) * Sig ^ (1 / q) :=
        hsplit ▸ hmain
      exact le_of_mul_le_mul_right h2 hq'
  · subst hp1
    obtain ⟨C₀, hC₀0, hC₀⟩ := G.bridgeT_wBE_le hdw hκ0 hκ hwBE
    refine ⟨C₀, hC₀0, fun n s hn hs f hf S => ?_⟩
    have hd := G.dual_identity_s n s f hf one_pos S
    have hJb : ∀ a b, |dualJ f 1 S a b| ≤ 1 := by
      intro a b
      unfold dualJ
      split_ifs
      · exact abs_dualJ_le_one _
      · simp
    have hb : ∀ u v, (f u - f v) * G.bridgeT n s (dualJ f 1 S) u v *
        ((G.m u : ℝ) * G.transN s u v) ≤
        C₀ * (n : ℝ) ^ (1 - κ / dw) * (|f u - f v| * (G.dilW dw κ s u v ^ ((2 : ℝ) - 1) *
          ((G.m u : ℝ) * G.transN s u v))) := by
      intro u v
      have hw : 0 ≤ (G.m u : ℝ) * G.transN s u v := by positivity
      have hT := hC₀ n s hn hs (dualJ f 1 S) 1 (dualJ_anti f 1 S) hJb u v
      rw [mul_one] at hT
      have hT' : |G.bridgeT n s (dualJ f 1 S) u v| ≤
          C₀ * (n : ℝ) ^ (1 - κ / dw) * G.dilW dw κ s u v := hT
      rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
      calc (f u - f v) * G.bridgeT n s (dualJ f 1 S) u v * ((G.m u : ℝ) * G.transN s u v)
          ≤ |f u - f v| * |G.bridgeT n s (dualJ f 1 S) u v| *
              ((G.m u : ℝ) * G.transN s u v) := by
            rw [← abs_mul]
            exact mul_le_mul_of_nonneg_right (le_abs_self _) hw
        _ ≤ |f u - f v| * (C₀ * (n : ℝ) ^ (1 - κ / dw) * G.dilW dw κ s u v) *
              ((G.m u : ℝ) * G.transN s u v) := by gcongr
        _ = _ := by ring
    rw [hd]
    simp only [div_one, Real.rpow_one]
    rw [show (1 : ℝ) + (1 - 2) * (κ / dw) = 1 - κ / dw by ring, Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun v _ => hb u v

/-- `thm:HK-WM` for finitely supported functions:
`𝒩_{p,ns}(f) ≤ K n^{β_p(κ)} 𝒩_{p,s}(f)`. -/
theorem heatWM_fin (hconn : G.Connected) {ε : ℝ≥0} (hLB : G.DiagLB ε) {df dw : ℝ}
    (hSG : G.SubGaussian df dw) {κ : ℝ} (hdw : 2 ≤ dw) (hκ0 : 0 < κ) (hκ : κ < dw)
    (hwBE : G.WeakBE dw κ) {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2)
    (hRT : 1 < p → RieszThorinHyp) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n s : ℕ, 1 ≤ n → 1 ≤ s → ∀ f : V → ℝ, (Function.support f).Finite →
      G.NH p (n * s) f ≤ ENNReal.ofReal (K * (n : ℝ) ^ beta p κ dw) * G.NH p s f := by
  classical
  obtain ⟨K, hK0, hK⟩ := G.thmB_key_s hdw hκ0 hκ hwBE hp1 hp2 hRT
  obtain ⟨Cd, A, hCd0, hA2, hdil⟩ := G.heatKernel_dilation hconn hLB hSG hκ0.le
  have hp0 : 0 < p := by linarith
  have hq : 0 ≤ 1 / p := (one_div_pos.mpr hp0).le
  have hroot : ∀ x : ℝ≥0∞, (x ^ p) ^ (1 / p) = x := fun x => by
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
  refine ⟨K * Cd ^ (1 / p) * A, by positivity, fun n s hn hs f hf => ?_⟩
  have hwt : ∀ u v, G.dilW dw κ s u v ^ (2 - p) * ((G.m u : ℝ) * G.transN s u v) ≤
      Cd * ((G.m u : ℝ) * G.transN (A * s) u v) := by
    intro u v
    have h1 := G.one_le_dilW dw κ s u v
    have hd : G.dilW dw κ s u v * (G.heatKernel s u v : ℝ) ≤
        Cd * (G.heatKernel (A * s) u v : ℝ) := hdil s hs u v
    have e : ∀ j, (G.transN j u v : ℝ) = (G.heatKernel j u v : ℝ) * (G.m v : ℝ) := fun j => by
      rw [← G.heatKernel_mul_m j u v, NNReal.coe_mul]
    have hpow : G.dilW dw κ s u v ^ (2 - p) ≤ G.dilW dw κ s u v := by
      calc G.dilW dw κ s u v ^ (2 - p) ≤ G.dilW dw κ s u v ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
        _ = _ := Real.rpow_one _
    have hm : (0 : ℝ) ≤ G.m u := by positivity
    have hmv : (0 : ℝ) ≤ G.m v := by positivity
    have hk : (0 : ℝ) ≤ G.heatKernel s u v := by positivity
    rw [e s, e (A * s)]
    calc G.dilW dw κ s u v ^ (2 - p) * ((G.m u : ℝ) * ((G.heatKernel s u v : ℝ) * G.m v))
        ≤ G.dilW dw κ s u v * ((G.m u : ℝ) * ((G.heatKernel s u v : ℝ) * G.m v)) :=
          mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = (G.m u : ℝ) * G.m v * (G.dilW dw κ s u v * (G.heatKernel s u v : ℝ)) := by ring
      _ ≤ (G.m u : ℝ) * G.m v * (Cd * (G.heatKernel (A * s) u v : ℝ)) :=
          mul_le_mul_of_nonneg_left hd (by positivity)
      _ = _ := by ring
  set F := hf.toFinset with hF
  set S := G.nbhd (n * s) F with hS
  have hSupp : ∀ a b, f a ≠ f b → G.transN (n * s) a b ≠ 0 → a ∈ S ∧ b ∈ S := by
    intro a b hab ht
    by_cases ha : f a = 0
    · have hb : f b ≠ 0 := fun hb => hab (by rw [ha, hb])
      have hbF : b ∈ F := hf.mem_toFinset.mpr hb
      exact ⟨G.mem_nbhd_of_reach hbF le_rfl (G.mem_reach_symm ht), G.self_mem_nbhd (n * s) hbF⟩
    · have haF : a ∈ F := hf.mem_toFinset.mpr ha
      exact ⟨G.self_mem_nbhd (n * s) haF,
        G.mem_nbhd_of_reach haF le_rfl (G.transN_ne_zero_mem ht)⟩
  set R := G.nbhd (n * s) S with hR
  set Sig := ∑ a ∈ S, ∑ b ∈ S, |f a - f b| ^ p * ((G.m a : ℝ) * G.transN (n * s) a b)
    with hSig
  set W := ∑ u ∈ R, ∑ v ∈ R, |f u - f v| ^ p * (G.dilW dw κ s u v ^ (2 - p) *
    ((G.m u : ℝ) * G.transN s u v)) with hW
  set W' := ∑ u ∈ R, ∑ v ∈ R, |f u - f v| ^ p * ((G.m u : ℝ) * G.transN (A * s) u v)
    with hW'
  have hSig0 : 0 ≤ Sig :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  have hW'0 : 0 ≤ W' :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  have hW0 : 0 ≤ W :=
    Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => by
      have := lt_of_lt_of_le one_pos (G.one_le_dilW dw κ s u v)
      positivity
  have hWW : W ≤ Cd * W' := by
    rw [hW, hW', Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    calc |f u - f v| ^ p * (G.dilW dw κ s u v ^ (2 - p) * ((G.m u : ℝ) * G.transN s u v))
        ≤ |f u - f v| ^ p * (Cd * ((G.m u : ℝ) * G.transN (A * s) u v)) :=
          mul_le_mul_of_nonneg_left (hwt u v) (by positivity)
      _ = Cd * (|f u - f v| ^ p * ((G.m u : ℝ) * G.transN (A * s) u v)) := by ring
  have h1 : G.NH p (n * s) f ^ p = ENNReal.ofReal Sig := G.NH_rpow_eq_sum hp0 (n * s) f S hSupp
  have h2 : ENNReal.ofReal W' ≤ G.NH p (A * s) f ^ p := G.sum_le_NH_rpow hp0 (A * s) f R
  have h3 := hK n s hn hs f hf S
  have h4 : G.NH p (A * s) f ≤ A * G.NH p s f := G.NH_mul_le hp1 A s f
  have hKn : 0 ≤ K * (n : ℝ) ^ (1 / p + (1 - 2 / p) * (κ / dw)) := by positivity
  calc G.NH p (n * s) f = (G.NH p (n * s) f ^ p) ^ (1 / p) := (hroot _).symm
    _ = ENNReal.ofReal (Sig ^ (1 / p)) := by
        rw [h1, ENNReal.ofReal_rpow_of_nonneg hSig0 hq]
    _ ≤ ENNReal.ofReal (K * (n : ℝ) ^ (1 / p + (1 - 2 / p) * (κ / dw)) * W ^ (1 / p)) :=
        ENNReal.ofReal_le_ofReal h3
    _ ≤ ENNReal.ofReal (K * (n : ℝ) ^ (1 / p + (1 - 2 / p) * (κ / dw)) *
          (Cd * W') ^ (1 / p)) := by
        gcongr
    _ = ENNReal.ofReal (K * (n : ℝ) ^ (1 / p + (1 - 2 / p) * (κ / dw)) * Cd ^ (1 / p)) *
          ENNReal.ofReal W' ^ (1 / p) := by
        rw [Real.mul_rpow hCd0 hW'0, ← mul_assoc,
          ENNReal.ofReal_mul (p := K * (n : ℝ) ^ (1 / p + (1 - 2 / p) * (κ / dw)) *
            Cd ^ (1 / p)) (by positivity),
          ENNReal.ofReal_rpow_of_nonneg hW'0 hq]
    _ ≤ ENNReal.ofReal (K * (n : ℝ) ^ (1 / p + (1 - 2 / p) * (κ / dw)) * Cd ^ (1 / p)) *
          (G.NH p (A * s) f ^ p) ^ (1 / p) := by
        gcongr
    _ = ENNReal.ofReal (K * (n : ℝ) ^ (1 / p + (1 - 2 / p) * (κ / dw)) * Cd ^ (1 / p)) *
          G.NH p (A * s) f := by rw [hroot]
    _ ≤ ENNReal.ofReal (K * (n : ℝ) ^ (1 / p + (1 - 2 / p) * (κ / dw)) * Cd ^ (1 / p)) *
          (A * G.NH p s f) := by
        gcongr
    _ = ENNReal.ofReal (K * Cd ^ (1 / p) * A * (n : ℝ) ^ beta p κ dw) * G.NH p s f := by
        rw [← mul_assoc, ← ENNReal.ofReal_natCast A,
          ← ENNReal.ofReal_mul (p := K * (n : ℝ) ^ (1 / p + (1 - 2 / p) * (κ / dw)) *
            Cd ^ (1 / p)) (by positivity)]
        congr 1
        congr 1
        simp only [beta]
        ring

/-- [T2] Theorem B (second part) / `thm:HK-WM`: under (LB), (SG(d_f,d_w)) and (wBE(κ)),
the heat kernel satisfies `(WM_{p,β_p(κ)})` for `1 ≤ p ≤ 2`. The interpolation step is the
external hypothesis `RieszThorinHyp` (T3), needed only for `p > 1`. -/
theorem heat_weakMonotone_beta (hconn : G.Connected) {ε : ℝ≥0} (hLB : G.DiagLB ε)
    {df dw : ℝ} (hSG : G.SubGaussian df dw) {κ : ℝ} (hdw : 2 ≤ dw) (hκ0 : 0 < κ)
    (hκ : κ < dw) (hwBE : G.WeakBE dw κ) {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2)
    (hRT : 1 < p → RieszThorinHyp) :
    WeakMonotone G.m G.heatK p (beta p κ dw) := by
  classical
  obtain ⟨K, hK0, hK⟩ := G.heatWM_fin hconn hLB hSG hdw hκ0 hκ hwBE hp1 hp2 hRT
  have hp0 : 0 < p := by linarith
  have hdw0 : 0 < dw := by linarith
  set β := beta p κ dw with hβdef
  have hβ0 : 0 ≤ β := by
    have hθ1 : κ / dw ≤ 1 := (div_le_one hdw0).mpr hκ.le
    have h2p : 1 - 2 / p ≤ 0 := by
      rw [sub_nonpos, le_div_iff₀ hp0]
      linarith
    have h1p : 1 / p ≤ 1 := (div_le_one hp0).mpr hp1
    have hm := mul_le_mul_of_nonpos_left hθ1 h2p
    have e : 2 / p = 2 * (1 / p) := by ring
    rw [mul_one] at hm
    show 0 ≤ 1 / p + (1 - 2 / p) * (κ / dw)
    linarith
  set C₁ : ℝ≥0∞ := (ε : ℝ≥0∞) ^ (1 / p) with hC₁
  have hC₁0 : C₁ ≠ 0 := by
    rw [hC₁]
    exact (ENNReal.rpow_pos (ENNReal.coe_pos.mpr hLB.1) ENNReal.coe_ne_top).ne'
  have hC₁t : C₁ ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.coe_ne_top
  set D : ℝ≥0∞ := C₁⁻¹ * 2 * ENNReal.ofReal K * ENNReal.ofReal (2 ^ β) with hD
  have hDt : D ≠ ⊤ := by
    rw [hD]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top
      (ENNReal.inv_ne_top.mpr hC₁0) (by norm_num)) ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
  refine ⟨D.toNNReal, fun f hf r s hs hsr => ?_⟩
  rw [ENNReal.coe_toNNReal hDt]
  obtain ⟨n, hn⟩ : ∃ n, n = (r + s - 1) / s := ⟨_, rfl⟩
  have hn1 : 1 ≤ n := by
    rw [hn]
    exact Nat.div_pos (by omega) (by omega)
  have hdm : s * n + (r + s - 1) % s = r + s - 1 := by
    rw [hn]
    exact Nat.div_add_mod _ _
  have hmod : (r + s - 1) % s < s := Nat.mod_lt _ (by omega)
  have hle : n * s ≤ r + s - 1 := by
    rw [hn]
    exact Nat.div_mul_le_self _ _
  obtain ⟨M, hM⟩ : ∃ M, M = n * s := ⟨_, rfl⟩
  rw [mul_comm s n, ← hM] at hdm
  rw [← hM] at hle
  generalize (r + s - 1) % s = t at hdm hmod
  have hrM : r ≤ M := by omega
  have hM2 : M ≤ 2 * r := by omega
  have hNr : G.NH p r f ≤ C₁⁻¹ * (2 * G.NH p M f) := by
    have h := G.NH_le_of_le hp1 hLB (by omega : 1 ≤ r) hrM f
    calc G.NH p r f = C₁⁻¹ * (C₁ * G.NH p r f) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hC₁0 hC₁t, one_mul]
      _ ≤ C₁⁻¹ * (2 * G.NH p M f) := by gcongr
  have hNM : G.NH p M f ≤ ENNReal.ofReal (K * (n : ℝ) ^ β) * G.NH p s f := by
    rw [hM]
    exact G.NH_le_of_fin hp1 ENNReal.ofReal_ne_top (n * s) s
      (fun g hg => hK n s hn1 hs g hg) f hf
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hreal : (s : ℝ) ^ β * (K * (n : ℝ) ^ β) ≤ K * 2 ^ β * (r : ℝ) ^ β := by
    have hns : (n : ℝ) * s ≤ 2 * r := by
      have : n * s ≤ 2 * r := by rw [← hM]; exact hM2
      exact_mod_cast this
    have h := Real.rpow_le_rpow (by positivity) hns hβ0
    rw [Real.mul_rpow hn0.le hs0.le, Real.mul_rpow (x := 2) (by norm_num) hr0.le] at h
    calc (s : ℝ) ^ β * (K * (n : ℝ) ^ β) = K * ((n : ℝ) ^ β * (s : ℝ) ^ β) := by ring
      _ ≤ K * (2 ^ β * (r : ℝ) ^ β) := mul_le_mul_of_nonneg_left h hK0
      _ = _ := by ring
  have hsβ : ((s : ℝ≥0∞)) ^ β = ENNReal.ofReal ((s : ℝ) ^ β) := by
    rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_rpow_of_pos hs0]
  have hrβ : ((r : ℝ≥0∞)) ^ β = ENNReal.ofReal ((r : ℝ) ^ β) := by
    rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_rpow_of_pos hr0]
  show (s : ℝ≥0∞) ^ β * G.NH p r f ≤ D * (r : ℝ≥0∞) ^ β * G.NH p s f
  calc (s : ℝ≥0∞) ^ β * G.NH p r f
      ≤ (s : ℝ≥0∞) ^ β * (C₁⁻¹ * (2 * (ENNReal.ofReal (K * (n : ℝ) ^ β) * G.NH p s f))) := by
        gcongr
        exact hNr.trans (by gcongr)
    _ = C₁⁻¹ * 2 * ENNReal.ofReal ((s : ℝ) ^ β * (K * (n : ℝ) ^ β)) * G.NH p s f := by
        rw [hsβ, ENNReal.ofReal_mul (p := (s : ℝ) ^ β) (by positivity)]
        ring
    _ ≤ C₁⁻¹ * 2 * ENNReal.ofReal (K * 2 ^ β * (r : ℝ) ^ β) * G.NH p s f := by
        gcongr C₁⁻¹ * 2 * ENNReal.ofReal ?_ * _
    _ = D * (r : ℝ≥0∞) ^ β * G.NH p s f := by
        rw [hD, hrβ, ENNReal.ofReal_mul (p := K * 2 ^ β) (by positivity),
          ENNReal.ofReal_mul hK0]
        ring

/-! ### Theorem C (`thm:wBE-strong-recurrence`), from its two analytic inputs -/

/-- [T3 here] Conclusion of `lem:local-Poisson`, with `L = I - P`:
`|u(x) - u(y)| ≤ C r^{d_w-d_f} (R^{d_f-d_w} ‖u‖_∞ + R^{d_f} ‖Lu‖_∞)` for `r = d(x,y) ≤ R`.
(Its proof in the paper uses Green functions and resistance estimates, `bp:resistance`.) -/
def LocalPoissonEst (dw df : ℝ) : Prop :=
  ∃ C : ℝ, ∀ R : ℝ, 1 ≤ R → ∀ x y, (G.dist x y : ℝ) ≤ R → ∀ (u : V → ℝ) (M L : ℝ),
    (∀ z, |u z| ≤ M) → (∀ z, |u z - G.Pn 1 u z| ≤ L) →
      |u x - u y| ≤ C * (G.dist x y : ℝ) ^ (dw - df) * (R ^ (df - dw) * M + R ^ df * L)

/-- [T3] `prop:temporal-regularity`: `‖L P^n‖_{∞→∞} ≤ C/n` [Feneuil 2015, Prop. 2.6;
Dungey 2006]. -/
def TemporalReg : Prop :=
  ∃ C : ℝ, ∀ (f : V → ℝ) (M : ℝ), (∀ x, |f x| ≤ M) → ∀ n : ℕ, 1 ≤ n → ∀ x,
    |G.Pn n f x - G.Pn (n + 1) f x| ≤ C / n * M

/-- [T1] Theorem C, first part (`thm:wBE-strong-recurrence`): the local Poisson estimate and
temporal regularity give `(wBE(d_w - d_f))`. -/
theorem wBE_of_poisson {df dw : ℝ} (hdw : 0 < dw) (hκ : 0 < dw - df)
    (hP : G.LocalPoissonEst dw df) (hT : G.TemporalReg) : G.WeakBE dw (dw - df) := by
  obtain ⟨C₀, hC₀⟩ := hP
  obtain ⟨C₁, hC₁⟩ := hT
  set κ := dw - df with hκdef
  refine ⟨max 2 (max C₀ 0 * (1 + max C₁ 0)), fun f M hM n hn x y => ?_⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set R := (n : ℝ) ^ (1 / dw) with hR
  have hR1 : 1 ≤ R := Real.one_le_rpow (by exact_mod_cast hn) (by positivity)
  have hR0 : 0 < R := by linarith
  set r := (G.dist x y : ℝ) with hr
  have hr0 : 0 ≤ r := Nat.cast_nonneg _
  have hPn : ∀ k z, |G.Pn k f z| ≤ M := fun k z => G.abs_Pn_le k f M hM z
  rcases le_or_gt r R with hrR | hrR
  · have hL : ∀ z, |G.Pn n f z - G.Pn 1 (G.Pn n f) z| ≤ max C₁ 0 / n * M := by
      intro z
      have h := hC₁ f M hM n hn z
      have e : G.Pn 1 (G.Pn n f) z = G.Pn (n + 1) f z := rfl
      rw [e]
      calc _ ≤ C₁ / n * M := h
        _ ≤ max C₁ 0 / n * M :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_max_left _ _) hn0.le) hM0
    have h := hC₀ R hR1 x y hrR (G.Pn n f) M (max C₁ 0 / n * M) (hPn n) hL
    have hRdw : R ^ dw = n := by
      rw [hR, ← Real.rpow_mul hn0.le, one_div_mul_cancel hdw.ne', Real.rpow_one]
    have e1 : R ^ df * (max C₁ 0 / n * M) = max C₁ 0 * R ^ (df - dw) * M := by
      rw [Real.rpow_sub hR0, hRdw]
      ring
    have e2 : r ^ κ * R ^ (df - dw) = (r / R) ^ κ := by
      rw [Real.div_rpow hr0 hR0.le, show df - dw = -κ by rw [hκdef]; ring,
        Real.rpow_neg hR0.le, div_eq_mul_inv]
    have hmin : min 1 ((r / R) ^ κ) = (r / R) ^ κ :=
      min_eq_right (Real.rpow_le_one (div_nonneg hr0 hR0.le) ((div_le_one hR0).mpr hrR) hκ.le)
    have hX : 0 ≤ R ^ (df - dw) * M + R ^ df * (max C₁ 0 / n * M) :=
      add_nonneg (mul_nonneg (Real.rpow_nonneg hR0.le _) hM0)
        (mul_nonneg (Real.rpow_nonneg hR0.le _)
          (mul_nonneg (div_nonneg (le_max_right _ _) hn0.le) hM0))
    rw [hmin]
    calc |G.Pn n f x - G.Pn n f y|
        ≤ C₀ * r ^ κ * (R ^ (df - dw) * M + R ^ df * (max C₁ 0 / n * M)) := h
      _ ≤ max C₀ 0 * r ^ κ * (R ^ (df - dw) * M + R ^ df * (max C₁ 0 / n * M)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hr0 _)) hX
      _ = max C₀ 0 * (1 + max C₁ 0) * (r ^ κ * R ^ (df - dw)) * M := by rw [e1]; ring
      _ = max C₀ 0 * (1 + max C₁ 0) * (r / R) ^ κ * M := by rw [e2]
      _ ≤ max 2 (max C₀ 0 * (1 + max C₁ 0)) * (r / R) ^ κ * M :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
            (Real.rpow_nonneg (div_nonneg hr0 hR0.le) _)) hM0
  · have hmin : min 1 ((r / R) ^ κ) = 1 :=
      min_eq_left (Real.one_le_rpow ((one_le_div hR0).mpr hrR.le) hκ.le)
    rw [hmin, mul_one]
    calc |G.Pn n f x - G.Pn n f y| ≤ |G.Pn n f x| + |G.Pn n f y| := abs_sub _ _
      _ ≤ 2 * M := by linarith [hPn n x, hPn n y]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hM0

/-- [T2] Theorem C (`thm:wBE-strong-recurrence`): under (LB), (SG(d_f,d_w)) with `d_f < d_w`,
the local Poisson estimate and temporal regularity, the heat kernel functionals satisfy
`(WM_{p,β_p(d_w-d_f)})` for `1 ≤ p ≤ 2` (`RieszThorinHyp` only for `p > 1`). -/
theorem thmC_weakMonotone (hconn : G.Connected) {ε : ℝ≥0} (hLB : G.DiagLB ε) {df dw : ℝ}
    (hSG : G.SubGaussian df dw) (hdfw : df < dw) (hP : G.LocalPoissonEst dw df)
    (hT : G.TemporalReg) {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (hRT : 1 < p → RieszThorinHyp) :
    WeakMonotone G.m G.heatK p (beta p (dw - df) dw) := by
  have hdf := hSG.1
  have hdw := hSG.2.1
  exact G.heat_weakMonotone_beta hconn hLB hSG hdw (by linarith) (by linarith)
    (G.wBE_of_poisson (by linarith) (by linarith) hP hT) hp1 hp2 hRT

/-! ### `α_p^B ≥ 1` (`thm:critical-bounds`, lower half of `eq:critical-ball-bounds`) -/

theorem dist_le_one_of_c_ne_zero {x y : V} (h : G.c x y ≠ 0) : G.dist x y ≤ 1 := by
  by_cases hxy : x = y
  · subst hxy
    rw [G.dist_self']
    norm_num
  · exact ((SimpleGraph.dist_eq_one_iff_adj (G := G.toSimpleGraph)).mpr ⟨hxy, h⟩).le

/-- Tent function `f_R(x) = (1 - d(o,x)/R)_+`. -/
noncomputable def tent (o : V) (R : ℝ) (x : V) : ℝ := max 0 (1 - (G.dist o x : ℝ) / R)

theorem tent_nonneg (o : V) (R : ℝ) (x : V) : 0 ≤ G.tent o R x := le_max_left _ _

theorem tent_le_one (o : V) {R : ℝ} (hR : 0 < R) (x : V) : G.tent o R x ≤ 1 := by
  unfold tent
  have : 0 ≤ (G.dist o x : ℝ) / R := div_nonneg (Nat.cast_nonneg _) hR.le
  exact max_le zero_le_one (by linarith)

theorem tent_eq_zero (o : V) {R : ℝ} (hR : 0 < R) {x : V} (h : R ≤ (G.dist o x : ℝ)) :
    G.tent o R x = 0 := by
  unfold tent
  have : 1 ≤ (G.dist o x : ℝ) / R := (one_le_div hR).mpr h
  exact max_eq_left (by linarith)

theorem half_le_tent (o : V) {R : ℝ} (hR : 0 < R) {x : V} (h : (G.dist o x : ℝ) ≤ R / 2) :
    1 / 2 ≤ G.tent o R x := by
  unfold tent
  have : (G.dist o x : ℝ) / R ≤ 1 / 2 := by
    rw [div_le_iff₀ hR]
    linarith
  exact le_max_of_le_right (by linarith)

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
    push_neg at hx hy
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
    rw [ENNReal.tsum_comm, ← hsum1]
    exact tsum_congr fun y => tsum_congr fun x => by rw [G.symm x y]
  rw [hpow]
  calc ∑' x, ∑' y, (G.c x y : ℝ≥0∞) * ENNReal.ofReal |G.tent o R x - G.tent o R y| ^ p
      ≤ ∑' x, ∑' y, ENNReal.ofReal (R ^ (-p)) *
          ((G.c x y : ℝ≥0∞) * ind x + (G.c x y : ℝ≥0∞) * ind y) :=
        ENNReal.tsum_le_tsum fun x => ENNReal.tsum_le_tsum fun y => hpt x y
    _ = ENNReal.ofReal (R ^ (-p)) * (2 * G.Vol o R) := by
        simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_add, hsum1, hsum2, two_mul]

theorem memEllp_tent {df : ℝ} (hV : G.VolGrowth df) {p : ℝ} (hp : 0 < p) (o : V) {R : ℝ}
    (hR : 1 ≤ R) : MemEllp G.m p (G.tent o R) := by
  obtain ⟨cV, CV, hcV, hVol⟩ := hV
  have hR0 : 0 < R := by linarith
  unfold MemEllp ellpNorm
  apply ENNReal.rpow_lt_top_of_nonneg (one_div_pos.mpr hp).le
  refine ne_top_of_le_ne_top (ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top) (hVol o R hR).2) ?_
  rw [G.Vol_eq_tsum]
  refine ENNReal.tsum_le_tsum fun x => ?_
  by_cases hx : (G.dist o x : ℝ) ≤ R
  · rw [if_pos hx]
    have h1 : ENNReal.ofReal |G.tent o R x| ^ p ≤ 1 := by
      apply ENNReal.rpow_le_one _ hp.le
      rw [ENNReal.ofReal_le_one, abs_of_nonneg (G.tent_nonneg o R x)]
      exact G.tent_le_one o hR0 x
    calc ENNReal.ofReal |G.tent o R x| ^ p * (G.m x : ℝ≥0∞) ≤ 1 * (G.m x : ℝ≥0∞) :=
          mul_le_mul_of_nonneg_right h1 (zero_le)
      _ = _ := one_mul _
  · push_neg at hx
    rw [if_neg (not_le.mpr hx), G.tent_eq_zero o hR0 hx.le, abs_zero, ENNReal.ofReal_zero,
      ENNReal.zero_rpow_of_pos hp, zero_mul]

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
      rw [hW, G.Vol_eq_tsum, G.Vol_eq_tsum, hSdef, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
      refine ENNReal.tsum_le_tsum fun y => ?_
      by_cases hxy : (G.dist x y : ℝ) ≤ A * R
      · rw [if_pos hxy, if_pos hxy]
        by_cases hoy : (G.dist o y : ℝ) ≤ R
        · rw [if_pos hoy]
          exact le_self_add
        · rw [if_neg hoy, zero_add]
          push_neg at hoy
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
      · rw [if_neg hxy, if_neg hxy, mul_zero]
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
  refine ENNReal.tsum_le_tsum fun x => ?_
  by_cases hx : (G.dist o x : ℝ) ≤ R / 2
  · rw [if_pos hx]
    exact hS x hx
  · rw [if_neg hx, mul_zero]
    exact zero_le

/-- [T1] `thm:critical-bounds`, lower half of `eq:critical-ball-bounds`: under (V_{d_f}),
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
  push_neg at hα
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

/-! ### `prop:critical-Poincare`, converse half: cutoff functions bound `α_p^B` from below -/

/-- If `f` is supported in `S` and `V(x,r) ≥ 2 m(S)` for all `x`, then
`ℬ_{p,r}(f)^p ≥ ‖f‖_p^p / 2`. -/
theorem Bfun_lower_of_support {p r : ℝ} (hp : 0 < p) (f : V → ℝ) (S : Finset V)
    (hS : ∀ x, f x ≠ 0 → x ∈ S) (hVol : ∀ x, 2 * ∑ y ∈ S, (G.m y : ℝ≥0∞) ≤ G.Vol x r)
    (hVt : ∀ x, G.Vol x r ≠ ⊤) :
    2⁻¹ * ∑ x ∈ S, ENNReal.ofReal |f x| ^ p * (G.m x : ℝ≥0∞) ≤ G.Bfun p r f ^ p := by
  rw [G.Bfun_rpow p r hp, Finset.mul_sum]
  refine le_trans ?_ (ENNReal.sum_le_tsum S)
  refine Finset.sum_le_sum fun x hx => ?_
  set W := G.Vol x r with hW
  set W' := ∑' y, (if (G.dist x y : ℝ) ≤ r ∧ y ∉ S then (G.m y : ℝ≥0∞) else 0) with hW'
  have hsplit : W ≤ ∑ y ∈ S, (G.m y : ℝ≥0∞) + W' := by
    rw [hW, G.Vol_eq_tsum, hW']
    calc ∑' y, (if (G.dist x y : ℝ) ≤ r then (G.m y : ℝ≥0∞) else 0)
        ≤ ∑' y, ((if y ∈ S then (G.m y : ℝ≥0∞) else 0) +
            (if (G.dist x y : ℝ) ≤ r ∧ y ∉ S then (G.m y : ℝ≥0∞) else 0)) :=
          ENNReal.tsum_le_tsum fun y => by
            by_cases h1 : (G.dist x y : ℝ) ≤ r <;> by_cases h2 : y ∈ S <;> simp [h1, h2]
      _ = ∑ y ∈ S, (G.m y : ℝ≥0∞) + W' := by
          rw [ENNReal.tsum_add, tsum_eq_sum (s := S) (fun y hy => by simp [hy])]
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
    refine ENNReal.tsum_le_tsum fun y => ?_
    by_cases h : (G.dist x y : ℝ) ≤ r ∧ y ∉ S
    · rw [if_pos h, if_pos h.1]
      have hfy : f y = 0 := by
        by_contra h'
        exact h.2 (hS y h')
      rw [hfy, sub_zero]
    · rw [if_neg h, mul_zero]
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

/-- [T1] `prop:critical-Poincare`, converse half: under (V_{d_f}), if for arbitrarily large `R`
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
  push_neg at hlt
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

/-- [T1] `thm:critical-bounds`: under (LB) and (SG(d_f,d_w)), every admissible exponent
`α ≥ 0` of the heat kernel functionals satisfies `α ≥ 1/d_w`. -/
theorem inv_dw_le_of_propP [Nonempty V] (hconn : G.Connected) {ε : ℝ≥0} (hLB : G.DiagLB ε)
    {df dw : ℝ} (hSG : G.SubGaussian df dw) {p α : ℝ} (hp : 1 ≤ p) (hα : 0 ≤ α)
    (hP : PropP G.m G.heatK p α) : 1 / dw ≤ α := by
  have hdw0 : 0 < dw := by linarith [hSG.2.1]
  have hB := (G.critical_comparison hconn hLB hSG hp hα).mp hP
  have h1 := G.one_le_of_ballAdmissible hconn hSG.1 (G.volGrowth_of_SG hLB hSG) hp hB
  rw [div_le_iff₀ hdw0]
  linarith

/-! ### `prop:wBE-sub-gaussian`: a parabolic Harnack inequality gives `(wBE(κ))` for some `κ > 0` -/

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

theorem Pn_sub_const (k : ℕ) (g : V → ℝ) (c : ℝ) (x : V) :
    G.Pn k (fun z => g z - c) x = G.Pn k g x - c := by
  have e : (fun z => g z - c) = fun z => 1 * g z + -c := by funext z; ring
  rw [e, G.Pn_affine]
  ring

theorem Pn_const_sub (k : ℕ) (g : V → ℝ) (c : ℝ) (x : V) :
    G.Pn k (fun z => c - g z) x = c - G.Pn k g x := by
  have e : (fun z => c - g z) = fun z => -1 * g z + c := by funext z; ring
  rw [e, G.Pn_affine]
  ring

/-- `N_R = ⌈R^{d_w}⌉`. -/
noncomputable def Nr (dw R : ℝ) : ℕ := ⌈R ^ dw⌉₊

/-- Membership in the cylinder `Q_R(x,t) = [t - 4N_R, t] × B(x, 2R+1)`. -/
def inCyl (dw R : ℝ) (x : V) (t k : ℕ) (z : V) : Prop :=
  t - 4 * Nr dw R ≤ k ∧ k ≤ t ∧ (G.dist x z : ℝ) ≤ 2 * R + 1

/-- [T3] The parabolic Harnack inequality `eq:wBE-parabolic-Harnack`, for the caloric functions
`u(k,z) = P^k g(z)` (`g` bounded), nonnegative on `Q_R(x,t)`:
`sup_{Q_R^-} u ≤ C₁ inf_{Q_R^+} u` (from [Grigor'yan–Telcs 2002, Thm 3.1] and (LB)). -/
def HarnackProp (dw C₁ : ℝ) : Prop :=
  ∀ R : ℝ, 8 ≤ R → ∀ (x : V) (t : ℕ), 4 * Nr dw R ≤ t → ∀ (g : V → ℝ) (M : ℝ),
    (∀ z, |g z| ≤ M) → (∀ k z, G.inCyl dw R x t k z → 0 ≤ G.Pn k g z) →
    ∀ k₁ z₁ k₂ z₂, t - 3 * Nr dw R ≤ k₁ → k₁ < t - 2 * Nr dw R → (G.dist x z₁ : ℝ) ≤ R →
      t - Nr dw R + 1 ≤ k₂ → k₂ ≤ t → (G.dist x z₂ : ℝ) ≤ R →
      G.Pn k₁ g z₁ ≤ C₁ * G.Pn k₂ g z₂

def HarnackHyp (dw : ℝ) : Prop := ∃ C₁ : ℝ, 1 ≤ C₁ ∧ G.HarnackProp dw C₁

/-- Oscillation bound: `a ≤ P^k f ≤ a + A` on `Q_R(x,t)`. -/
def OscB (dw R : ℝ) (x : V) (t : ℕ) (f : V → ℝ) (a A : ℝ) : Prop :=
  ∀ k z, G.inCyl dw R x t k z → a ≤ G.Pn k f z ∧ G.Pn k f z ≤ a + A

theorem one_le_Nr {dw R : ℝ} (hdw : 0 < dw) (hR : 1 ≤ R) : 1 ≤ Nr dw R := by
  unfold Nr
  exact Nat.one_le_iff_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.ceil_pos.mpr
    (lt_of_lt_of_le one_pos (Real.one_le_rpow hR hdw.le))))

theorem Nr_mono {dw R R' : ℝ} (hdw : 0 < dw) (h0 : 0 ≤ R) (h : R ≤ R') : Nr dw R ≤ Nr dw R' :=
  Nat.ceil_mono (Real.rpow_le_rpow h0 h hdw.le)

theorem four_Nr_le {dw R : ℝ} (hdw : 2 ≤ dw) (hR : 8 ≤ R) : 4 * Nr dw (R / 4) + 1 ≤ Nr dw R := by
  have hR0 : 0 < R := by linarith
  have hdw0 : 0 < dw := by linarith
  have h1 : (Nr dw (R / 4) : ℝ) < (R / 4) ^ dw + 1 := Nat.ceil_lt_add_one (by positivity)
  have h4 : (16 : ℝ) ≤ 4 ^ dw := by
    calc (16 : ℝ) = 4 ^ (2 : ℝ) := by norm_num
      _ ≤ 4 ^ dw := Real.rpow_le_rpow_of_exponent_le (by norm_num) hdw
  have h2 : (R / 4) ^ dw ≤ R ^ dw / 16 := by
    rw [Real.div_rpow hR0.le (by norm_num)]
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) h4
  have h64 : (64 : ℝ) ≤ R ^ dw := by
    calc (64 : ℝ) = 8 ^ (2 : ℝ) := by norm_num
      _ ≤ R ^ (2 : ℝ) := Real.rpow_le_rpow (by norm_num) hR (by norm_num)
      _ ≤ R ^ dw := Real.rpow_le_rpow_of_exponent_le (by linarith) hdw
  have h3 : R ^ dw ≤ (Nr dw R : ℝ) := Nat.le_ceil _
  have : ((4 * Nr dw (R / 4) + 1 : ℕ) : ℝ) < Nr dw R := by
    push_cast
    nlinarith
  exact_mod_cast this.le

/-- One step of oscillation decay (`eq:wBE-oscillation-decay`). -/
theorem osc_step {dw C₁ : ℝ} (hdw : 2 ≤ dw) (hC₁ : 1 ≤ C₁) (hH : G.HarnackProp dw C₁) {R : ℝ}
    (hR : 8 ≤ R) (x : V) (t : ℕ) (ht : 4 * Nr dw R ≤ t) (f : V → ℝ) (M : ℝ)
    (hf : ∀ z, |f z| ≤ M) (a A : ℝ) (hosc : G.OscB dw R x t f a A) :
    ∃ a', G.OscB dw (R / 4) x t f a' ((1 - 1 / (2 * C₁)) * A) := by
  have hdw0 : 0 < dw := by linarith
  have hC0 : 0 < C₁ := by linarith
  have hN := four_Nr_le hdw hR
  have hN1 := one_le_Nr hdw0 (by linarith : (1 : ℝ) ≤ R)
  have hsub : ∀ k z, G.inCyl dw (R / 4) x t k z →
      (t - Nr dw R + 1 ≤ k ∧ k ≤ t ∧ (G.dist x z : ℝ) ≤ R) ∧ G.inCyl dw R x t k z := by
    intro k z ⟨h1, h2, h3⟩
    refine ⟨⟨by omega, h2, by linarith⟩, by omega, h2, by linarith⟩
  have hx0 : (G.dist x x : ℝ) ≤ R := by rw [G.dist_self']; push_cast; linarith
  by_cases hcase : ∃ k₁ z₁, t - 3 * Nr dw R ≤ k₁ ∧ k₁ < t - 2 * Nr dw R ∧
      (G.dist x z₁ : ℝ) ≤ R ∧ a + A / 2 ≤ G.Pn k₁ f z₁
  · obtain ⟨k₁, z₁, h1, h2, h3, h4⟩ := hcase
    refine ⟨a + A / (2 * C₁), fun k z hkz => ?_⟩
    obtain ⟨⟨hk1, hk2, hk3⟩, hkR⟩ := hsub k z hkz
    have hH' := hH R hR x t ht (fun z => f z - a) (M + |a|)
      (fun z => (abs_sub _ _).trans (by linarith [hf z]))
      (fun k z hkz => by rw [G.Pn_sub_const]; linarith [(hosc k z hkz).1])
      k₁ z₁ k z h1 h2 h3 hk1 hk2 hk3
    rw [G.Pn_sub_const, G.Pn_sub_const] at hH'
    obtain ⟨hlo, hhi⟩ := hosc k z hkR
    have hA2 : A / 2 ≤ C₁ * (G.Pn k f z - a) := by linarith
    constructor
    · have : A / (2 * C₁) ≤ G.Pn k f z - a := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      linarith
    · have e : a + A / (2 * C₁) + (1 - 1 / (2 * C₁)) * A = a + A := by
        field_simp
        ring
      linarith
  · push_neg at hcase
    refine ⟨a, fun k z hkz => ?_⟩
    obtain ⟨⟨hk1, hk2, hk3⟩, hkR⟩ := hsub k z hkz
    have hlt := hcase (t - 3 * Nr dw R) x le_rfl (by omega) hx0
    have hH' := hH R hR x t ht (fun z => (a + A) - f z) (|a + A| + M)
      (fun z => (abs_sub _ _).trans (by linarith [hf z]))
      (fun k z hkz => by rw [G.Pn_const_sub]; linarith [(hosc k z hkz).2])
      (t - 3 * Nr dw R) x k z le_rfl (by omega) hx0 hk1 hk2 hk3
    rw [G.Pn_const_sub, G.Pn_const_sub] at hH'
    obtain ⟨hlo, hhi⟩ := hosc k z hkR
    refine ⟨hlo, ?_⟩
    have hA2 : A / 2 ≤ C₁ * (a + A - G.Pn k f z) := by linarith
    have : A / (2 * C₁) ≤ a + A - G.Pn k f z := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have e : a + (1 - 1 / (2 * C₁)) * A = a + A - A / (2 * C₁) := by
      field_simp
      ring
    linarith

/-- Iterated oscillation decay (`eq:wBE-iterated-oscillation`). -/
theorem osc_iter {dw C₁ : ℝ} (hdw : 2 ≤ dw) (hC₁ : 1 ≤ C₁) (hH : G.HarnackProp dw C₁)
    (x : V) (t : ℕ) (f : V → ℝ) (M : ℝ) (hf : ∀ z, |f z| ≤ M) :
    ∀ j : ℕ, ∀ (R : ℝ), (∀ i < j, 8 ≤ R / 4 ^ i) → 0 ≤ R → 4 * Nr dw R ≤ t → ∀ a A : ℝ,
      G.OscB dw R x t f a A →
      ∃ a', G.OscB dw (R / 4 ^ j) x t f a' ((1 - 1 / (2 * C₁)) ^ j * A) := by
  have hdw0 : 0 < dw := by linarith
  intro j
  induction j with
  | zero =>
    intro R _ _ _ a A h
    exact ⟨a, by simpa using h⟩
  | succ j ih =>
    intro R hR8 hR0 ht a A h
    obtain ⟨a', h'⟩ := ih R (fun i hi => hR8 i (by omega)) hR0 ht a A h
    have h8 : 8 ≤ R / 4 ^ j := hR8 j (by omega)
    have hle : R / 4 ^ j ≤ R := div_le_self hR0 (one_le_pow₀ (by norm_num))
    have ht' : 4 * Nr dw (R / 4 ^ j) ≤ t :=
      le_trans (Nat.mul_le_mul_left 4 (Nr_mono hdw0 (by linarith) hle)) ht
    obtain ⟨a'', h''⟩ := G.osc_step hdw hC₁ hH h8 x t ht' f M hf a' _ h'
    refine ⟨a'', ?_⟩
    rw [pow_succ, ← div_div, pow_succ, mul_comm _ (1 - 1 / (2 * C₁)), mul_assoc]
    exact h''

/-- [T1, from the T3 hypothesis `HarnackHyp`] `prop:wBE-sub-gaussian`: the parabolic Harnack
inequality gives `(wBE(κ))` for some `0 < κ ≤ 1/2`. -/
theorem wBE_of_harnack (hconn : G.Connected) {dw : ℝ} (hdw : 2 ≤ dw) (hH : G.HarnackHyp dw) :
    ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 / 2 ∧ G.WeakBE dw κ := by
  obtain ⟨C₁, hC₁, hHP⟩ := hH
  have hdw0 : 0 < dw := by linarith
  have hC0 : 0 < C₁ := by linarith
  set q : ℝ := 1 - 1 / (2 * C₁) with hq
  have hq12 : 1 / 2 ≤ q := by
    have : 1 / (2 * C₁) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  have hq1 : q < 1 := by
    have : 0 < 1 / (2 * C₁) := by positivity
    linarith
  have hq0 : 0 < q := by linarith
  set κ : ℝ := -Real.logb 4 q with hκ
  have hq4 : (4 : ℝ) ^ (-κ) = q := by
    rw [hκ, neg_neg]
    exact Real.rpow_logb (by norm_num) (by norm_num) hq0
  have hκ0 : 0 < κ := by
    rw [hκ, neg_pos]
    exact Real.logb_neg (by norm_num) hq0 hq1
  have hκ12 : κ ≤ 1 / 2 := by
    have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hhalf : Real.logb 4 (1 / 2) = -(1 / 2) := by
      rw [Real.logb, one_div, Real.log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      push_cast
      rw [div_eq_iff (by positivity)]
      ring
    have := (Real.logb_le_logb (by norm_num : (1 : ℝ) < 4) (by norm_num) hq0).mpr hq12
    rw [hhalf] at this
    rw [hκ]
    linarith
  set Cw : ℝ := 2 * 8 ^ (κ * (1 + 1 / dw)) + 2 * 32 ^ κ * 8 ^ (κ / dw) with hCw
  refine ⟨κ, hκ0, hκ12, Cw, fun f M hM n hn x y => ?_⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x)
  have hPn : ∀ k z, |G.Pn k f z| ≤ M := fun k z => G.abs_Pn_le k f M hM z
  have htriv : |G.Pn n f x - G.Pn n f y| ≤ 2 * M :=
    (abs_sub _ _).trans (by linarith [hPn n x, hPn n y])
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set Rn : ℝ := (n : ℝ) ^ (1 / dw) with hRn
  have hRn0 : 0 < Rn := by positivity
  set r : ℝ := (G.dist x y : ℝ) with hr
  have hr0 : 0 ≤ r := Nat.cast_nonneg _
  set X : ℝ := r / Rn with hX
  have hX0 : 0 ≤ X := by positivity
  have hmin0 : 0 ≤ min 1 (X ^ κ) := le_min zero_le_one (Real.rpow_nonneg hX0 _)
  by_cases hxy : x = y
  · rw [hxy, sub_self, abs_zero]
    exact mul_nonneg (mul_nonneg (by positivity) hmin0) hM0
  have hr1 : 1 ≤ r := by
    have : 0 < G.dist x y := SimpleGraph.Connected.pos_dist_of_ne hconn hxy
    rw [hr]
    exact_mod_cast this
  by_cases hbig : (8 : ℝ) ^ (dw + 1) ≤ n ∧ r ≤ ((n : ℝ) / 8) ^ (1 / dw)
  · obtain ⟨hnbig, hrR⟩ := hbig
    set R : ℝ := ((n : ℝ) / 8) ^ (1 / dw) with hRdef
    have hR0 : 0 < R := by positivity
    have hRdw : R ^ dw = n / 8 := by
      rw [hRdef, ← Real.rpow_mul (by positivity), one_div_mul_cancel hdw0.ne', Real.rpow_one]
    have h8dw : (8 : ℝ) ^ dw ≤ n / 8 := by
      rw [le_div_iff₀ (by norm_num), ← Real.rpow_add_one (by norm_num)]
      exact hnbig
    have hR8 : 8 ≤ R := by
      by_contra h
      push_neg at h
      have := Real.rpow_lt_rpow hR0.le h hdw0
      linarith
    have hn8 : (8 : ℝ) ≤ n := by
      have : (8 : ℝ) ≤ 8 ^ (dw + 1) := by
        calc (8 : ℝ) = 8 ^ (1 : ℝ) := by norm_num
          _ ≤ 8 ^ (dw + 1) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      linarith
    have hN : 4 * Nr dw R ≤ n := by
      have h1 : (Nr dw R : ℝ) < R ^ dw + 1 := Nat.ceil_lt_add_one (by positivity)
      have : ((4 * Nr dw R : ℕ) : ℝ) < n := by
        push_cast
        rw [hRdw] at h1
        linarith
      exact_mod_cast this.le
    set ρ : ℝ := max 8 r with hρ
    have hρR : ρ ≤ R := max_le hR8 hrR
    have hρ8 : 8 ≤ ρ := le_max_left _ _
    have hρ0 : 0 < ρ := by linarith
    have hrρ : r ≤ ρ := le_max_right _ _
    have hρr : ρ ≤ 8 * r := max_le (by linarith) (by linarith)
    have hex : ∃ j : ℕ, R / 4 ^ (j + 1) < ρ := by
      obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (R / ρ) (by norm_num : (1 : ℝ) < 4)
      refine ⟨j, ?_⟩
      rw [div_lt_iff₀ hρ0] at hj
      rw [div_lt_iff₀ (by positivity), pow_succ]
      have h4 : (0 : ℝ) < 4 ^ j := by positivity
      nlinarith
    set j₀ := Nat.find hex with hj₀def
    have hj₀ : R / 4 ^ (j₀ + 1) < ρ := Nat.find_spec hex
    have hge : ρ ≤ R / 4 ^ j₀ := by
      rcases Nat.eq_zero_or_pos j₀ with h0 | hpos
      · rw [h0, pow_zero, div_one]
        exact hρR
      · have := Nat.find_min hex (show j₀ - 1 < j₀ by omega)
        push_neg at this
        rwa [show j₀ - 1 + 1 = j₀ by omega] at this
    have h8i : ∀ i < j₀, 8 ≤ R / 4 ^ i := fun i hi => by
      have : R / 4 ^ j₀ ≤ R / 4 ^ i :=
        div_le_div_of_nonneg_left hR0.le (by positivity)
          (pow_le_pow_right₀ (by norm_num) hi.le)
      linarith
    have hosc0 : G.OscB dw R x n f (-M) (2 * M) := fun k z _ => by
      have := abs_le.mp (hPn k z)
      constructor <;> linarith
    obtain ⟨a', ha'⟩ := G.osc_iter hdw hC₁ hHP x n f M hM j₀ R h8i hR0.le hN (-M) (2 * M) hosc0
    have hmemx : G.inCyl dw (R / 4 ^ j₀) x n n x :=
      ⟨Nat.sub_le _ _, le_rfl, by rw [G.dist_self']; push_cast; linarith⟩
    have hmemy : G.inCyl dw (R / 4 ^ j₀) x n n y := ⟨Nat.sub_le _ _, le_rfl, by linarith⟩
    have hx' := ha' n x hmemx
    have hy' := ha' n y hmemy
    have hdiff : |G.Pn n f x - G.Pn n f y| ≤ q ^ j₀ * (2 * M) := by
      rw [abs_le]
      constructor <;> linarith [hx'.1, hx'.2, hy'.1, hy'.2]
    have hqj : q ^ j₀ = (((4 : ℝ) ^ j₀)⁻¹) ^ κ := by
      rw [← hq4, Real.inv_rpow (by positivity), ← Real.rpow_natCast (4 : ℝ) j₀,
        ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast ((4 : ℝ) ^ (-κ)) j₀,
        ← Real.rpow_mul (by norm_num), ← Real.rpow_neg (by norm_num)]
      congr 1
      ring
    have h4j : ((4 : ℝ) ^ j₀)⁻¹ ≤ 4 * ρ / R := by
      rw [le_div_iff₀ hR0, inv_mul_le_iff₀ (by positivity)]
      rw [div_lt_iff₀ (by positivity), pow_succ] at hj₀
      linarith
    have hRe : R = Rn / 8 ^ (1 / dw) := by
      rw [hRdef, Real.div_rpow hn0.le (by norm_num)]
    have h81 : (1 : ℝ) ≤ 8 ^ (1 / dw) := Real.one_le_rpow (by norm_num) (by positivity)
    have hlast : 4 * ρ / R ≤ 32 * 8 ^ (1 / dw) * X := by
      rw [hRe, hX]
      rw [div_le_iff₀ (by positivity)]
      have : 32 * 8 ^ (1 / dw) * (r / Rn) * (Rn / 8 ^ (1 / dw)) = 32 * r := by
        field_simp
      rw [this]
      linarith
    have hX1 : X ≤ 1 := by
      rw [hX, div_le_one hRn0]
      have : R ≤ Rn := by
        rw [hRe]
        exact div_le_self hRn0.le h81
      linarith
    have hminX : min 1 (X ^ κ) = X ^ κ :=
      min_eq_right (Real.rpow_le_one hX0 hX1 hκ0.le)
    have hpow : (((4 : ℝ) ^ j₀)⁻¹) ^ κ ≤ 32 ^ κ * 8 ^ (κ / dw) * X ^ κ := by
      calc (((4 : ℝ) ^ j₀)⁻¹) ^ κ ≤ (32 * 8 ^ (1 / dw) * X) ^ κ :=
            Real.rpow_le_rpow (by positivity) (h4j.trans hlast) hκ0.le
        _ = 32 ^ κ * 8 ^ (κ / dw) * X ^ κ := by
            rw [Real.mul_rpow (by positivity) hX0, Real.mul_rpow (by norm_num) (by positivity),
              ← Real.rpow_mul (by norm_num), show 1 / dw * κ = κ / dw by ring]
    rw [hminX]
    calc |G.Pn n f x - G.Pn n f y| ≤ q ^ j₀ * (2 * M) := hdiff
      _ ≤ (32 ^ κ * 8 ^ (κ / dw) * X ^ κ) * (2 * M) := by
          rw [hqj]
          exact mul_le_mul_of_nonneg_right hpow (by linarith)
      _ = (2 * 32 ^ κ * 8 ^ (κ / dw)) * X ^ κ * M := by ring
      _ ≤ Cw * X ^ κ * M := by
          apply mul_le_mul_of_nonneg_right _ hM0
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hX0 _)
          rw [hCw]
          have : 0 ≤ 2 * (8 : ℝ) ^ (κ * (1 + 1 / dw)) := by positivity
          linarith
  · have he1 : (8 : ℝ) ^ (-(1 + 1 / dw)) ≤ X := by
      rcases not_and_or.mp hbig with h | h
      · push_neg at h
        have hlt : Rn < 8 ^ (1 + 1 / dw) := by
          calc Rn < ((8 : ℝ) ^ (dw + 1)) ^ (1 / dw) := Real.rpow_lt_rpow hn0.le h (by positivity)
            _ = 8 ^ (1 + 1 / dw) := by
                rw [← Real.rpow_mul (by norm_num)]
                congr 1
                field_simp
        rw [Real.rpow_neg (by norm_num), hX, inv_le_iff_one_le_mul₀ (by positivity),
          div_mul_eq_mul_div, le_div_iff₀ hRn0]
        have hc : (0 : ℝ) < 8 ^ (1 + 1 / dw) := by positivity
        nlinarith
      · push_neg at h
        have h2 : ((n : ℝ) / 8) ^ (1 / dw) = Rn / 8 ^ (1 / dw) := by
          rw [Real.div_rpow hn0.le (by norm_num)]
        rw [h2, div_lt_iff₀ (by positivity)] at h
        have h3 : (8 : ℝ) ^ (-(1 + 1 / dw)) ≤ (8 ^ (1 / dw))⁻¹ := by
          rw [← Real.rpow_neg (by norm_num)]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        refine h3.trans ?_
        rw [hX, inv_le_iff_one_le_mul₀ (by positivity), div_mul_eq_mul_div, le_div_iff₀ hRn0]
        linarith
    have hmin : (8 : ℝ) ^ (-(κ * (1 + 1 / dw))) ≤ min 1 (X ^ κ) := by
      refine le_min (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by
        have : 0 ≤ κ * (1 + 1 / dw) := by positivity
        linarith)) ?_
      calc (8 : ℝ) ^ (-(κ * (1 + 1 / dw))) = ((8 : ℝ) ^ (-(1 + 1 / dw))) ^ κ := by
            rw [← Real.rpow_mul (by norm_num)]
            congr 1
            ring
        _ ≤ X ^ κ := Real.rpow_le_rpow (by positivity) he1 hκ0.le
    have hprod : (8 : ℝ) ^ (κ * (1 + 1 / dw)) * 8 ^ (-(κ * (1 + 1 / dw))) = 1 := by
      rw [← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
    calc |G.Pn n f x - G.Pn n f y| ≤ 2 * M := htriv
      _ = 2 * 8 ^ (κ * (1 + 1 / dw)) * 8 ^ (-(κ * (1 + 1 / dw))) * M := by
          rw [mul_assoc 2, hprod, mul_one]
      _ ≤ 2 * 8 ^ (κ * (1 + 1 / dw)) * min 1 (X ^ κ) * M := by
          apply mul_le_mul_of_nonneg_right _ hM0
          exact mul_le_mul_of_nonneg_left hmin (by positivity)
      _ ≤ Cw * min 1 (X ^ κ) * M := by
          apply mul_le_mul_of_nonneg_right _ hM0
          apply mul_le_mul_of_nonneg_right _ hmin0
          rw [hCw]
          have : 0 ≤ 2 * (32 : ℝ) ^ κ * 8 ^ (κ / dw) := by positivity
          linarith

/-- [T2] Theorem B in the sub-Gaussian setting: under (LB), (SG_{d_f,d_w}) and the parabolic
Harnack hypothesis, there is `κ > 0` with `(WM_{p,β_p(κ)})` for `1 ≤ p ≤ 2`. -/
theorem heat_weakMonotone_of_harnack (hconn : G.Connected) {ε : ℝ≥0} (hLB : G.DiagLB ε)
    {df dw : ℝ} (hSG : G.SubGaussian df dw) (hH : G.HarnackHyp dw) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ p : ℝ, 1 ≤ p → p ≤ 2 → (1 < p → RieszThorinHyp) →
      WeakMonotone G.m G.heatK p (beta p κ dw) := by
  have hdw := hSG.2.1
  obtain ⟨κ, hκ0, hκ12, hwBE⟩ := G.wBE_of_harnack hconn hdw hH
  exact ⟨κ, hκ0, fun p hp1 hp2 hRT => G.heat_weakMonotone_beta hconn hLB hSG hdw hκ0
    (by linarith) hwBE hp1 hp2 hRT⟩

/-- [T1] Sharpness from cutoff functions (the argument of the Vicsek example, `sec:examples-fractals`):
under (LB) and (SG_{d_f,d_w}), if cutoff functions as in `prop:critical-Poincare` exist with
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

theorem gradNorm_le_of_abs_le {p : ℝ} (hp : 0 < p) {u v : V → ℝ}
    (h : ∀ x y, |u x - u y| ≤ |v x - v y|) : G.gradNorm p u ≤ G.gradNorm p v := by
  unfold gradNorm
  apply ENNReal.rpow_le_rpow _ (by positivity)
  refine tsum_le_tsum fun x => tsum_le_tsum fun y => ?_
  exact mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (h x y)) hp.le)
    (by positivity)

/-- [T1] The test functions of the heat kernel lower bounds in `thm:critical-bounds`:
`h_R = (P^n 1_{B(o,N_1)} - 1/4)_+` with `n = ⌈R^{d_w}⌉`. Under (LB), (SG) and the edge smoothing
`|P^n f(x) - P^n f(y)| ≤ C n^{-θ} ‖f‖_∞` on edges (`θ = 0` always holds; `θ = κ/d_w` under
(wBE(κ))): `h_R ≥ 1/2` on `B(o,R)`, `supp h_R ⊂ S` with `m(S) ≲ R^{d_f}`,
`‖∇₂ h_R‖₂² ≲ R^{d_f - d_w}` (energy decay) and `|h_R(x) - h_R(y)| ≲ R^{-d_w θ}` on edges. -/
theorem heat_cutoff (hconn : G.Connected) {ε : ℝ≥0} (hLB : G.DiagLB ε) {df dw : ℝ}
    (hSG : G.SubGaussian df dw) {θ : ℝ} (hθ : 0 ≤ θ) (hES : G.EdgeSmoothing θ) (o : V) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ R : ℝ, 1 ≤ R → ∃ (h : V → ℝ) (S : Finset V),
      (∀ x, h x ≠ 0 → x ∈ S) ∧ G.ballF ⌊R⌋₊ o ⊆ S ∧ ∑ x ∈ S, (G.m x : ℝ) ≤ C * R ^ df ∧
      c * R ^ df ≤ G.VB ⌊R⌋₊ o ∧ (∀ x ∈ G.ballF ⌊R⌋₊ o, 1 / 2 ≤ h x) ∧ (∀ x, 0 ≤ h x) ∧
      G.gradNorm 2 h ^ (2 : ℝ) ≤ ENNReal.ofReal (C * R ^ (df - dw)) ∧
      ∀ x y, G.c x y ≠ 0 → |h x - h y| ≤ C * R ^ (-(dw * θ)) := by
  obtain ⟨D, hD0, htail⟩ := G.tail_of_SG hSG
  obtain ⟨cV, CV, hcV, hVol⟩ := G.volGrowth_of_SG hLB hSG
  obtain ⟨CE, hCE⟩ := hES
  have hdf : 0 < df := hSG.1
  have hdw : 2 ≤ dw := hSG.2.1
  have hdw0 : 0 < dw := by linarith
  have hε : (0 : ℝ) < ε := by exact_mod_cast hLB.1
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
  refine ⟨C, cV, by linarith, hcV', fun R hR => ?_⟩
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
      · rw [if_pos (hx y huy), ENNReal.coe_toReal]
        exact mul_le_of_le_one_right (by positivity) (hu y).2
    have hfin : ∀ y ∈ G.reach n x,
        (if r < (G.dist x y : ℝ) then (G.transN n x y : ℝ≥0∞) else 0) ≠ ⊤ := fun y _ => by
      split_ifs <;> simp
    rw [← ENNReal.toReal_sum hfin] at hle
    have hsum_le : ∑ y ∈ G.reach n x,
        (if r < (G.dist x y : ℝ) then (G.transN n x y : ℝ≥0∞) else 0) ≤ ENNReal.ofReal (D / K) :=
      (ENNReal.sum_le_tsum _).trans (htl x)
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
      · rw [if_pos hy, if_pos (show ((G.dist o y : ℕ) : ℝ) ≤ (⌊R⌋₊ : ℝ) by
          exact_mod_cast Nat.le_floor hy)]
      · rw [if_neg hy, if_neg (fun h' => hy (h'.trans (Nat.floor_le hR0.le)))]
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
  exact ⟨h, S, hsupp, hinner_sub, hmS, hinner, hhalf, hh0, hgradh, hedge⟩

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

/-- [T1] Lower bound in `thm:critical-bounds` for `p ≥ 2`: under (LB), (SG_{d_f,d_w}) and edge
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

theorem edgeSmoothing_zero : G.EdgeSmoothing 0 := by
  refine ⟨2, fun f M hM n _ x y _ => ?_⟩
  have h1 := G.abs_Pn_le n f M hM x
  have h2 := G.abs_Pn_le n f M hM y
  rw [neg_zero, Real.rpow_zero, mul_one]
  calc |G.Pn n f x - G.Pn n f y| ≤ |G.Pn n f x| + |G.Pn n f y| := abs_sub _ _
    _ ≤ 2 * M := by linarith

/-- [T1] `eq:critical-heat-bounds`, lower bound `α_p^H ≥ 1/p` for `p ≥ 2`. -/
theorem heat_lower_inv_p [Nonempty V] (hconn : G.Connected) {ε : ℝ≥0} (hLB : G.DiagLB ε)
    {df dw : ℝ} (hSG : G.SubGaussian df dw) {p : ℝ} (hp : 2 ≤ p) {α : ℝ} (hα : 0 ≤ α)
    (hP : PropP G.m G.heatK p α) : 1 / p ≤ α := by
  have h := G.heat_lower_of_edgeSmoothing hconn hLB hSG le_rfl G.edgeSmoothing_zero hp hα hP
  simpa using h

/-- [T1] `eq:critical-wBE-lower`: under (wBE(κ)), `α_p^H ≥ β_p(κ)` for `p ≥ 2`. -/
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

/-- [T1] `cor:critical-dw-df-one` (heat part): under (LB), (SG_{d_f,d_w}) with `d_w = d_f + 1`
and (wBE(1)), for `p ≥ 2`, `α_p^H = σ_p/d_w = (d_f+p-1)/(p d_w)`, attained with weak
monotonicity. (wBE(1) is supplied by `thm:wBE-strong-recurrence`, see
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

/-- [T1] `cor:critical-dw-df-one` (ball part): `α_p^B = σ_p = (d_f + p - 1)/p`, attained. -/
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

/-- `cor:critical-dw-df-one` with (wBE(1)) obtained from `thm:wBE-strong-recurrence`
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

/-! ## Section 2.2: the `L¹` Sobolev and isoperimetric inequalities [T1]

`cor:abstract-GN-specializations` (i) at `p = 1` and the forward direction of
`cor:kernel-isoperimetry`, proved directly (weak estimate + coarea), without the BCLS principle:
under `P(1, α)`, `inf m > 0` and `k_n ≤ C_U n^{-δ}` with `0 < α < δ`,
`m(A)^{1 - α/δ} ≤ C 𝒩_{1,1}(1_A)` and `‖f‖_{δ/(δ-α)} ≤ C 𝒩_{1,1}(f)`. -/

section AbstractGN

variable {V : Type} {m : V → ℝ≥0}

/-- Hölder's inequality for `[0,∞]`-valued series. -/
theorem tsum_mul_le_Lp_mul_Lq {ι : Type*} (f g : ι → ℝ≥0∞) {p q : ℝ}
    (hpq : p.HolderConjugate q) :
    ∑' i, f i * g i ≤ (∑' i, f i ^ p) ^ (1 / p) * (∑' i, g i ^ q) ^ (1 / q) := by
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => (ENNReal.inner_le_Lp_mul_Lq s f g hpq).trans ?_
  have hp : 0 ≤ 1 / p := (one_div_pos.mpr hpq.pos).le
  have hq : 0 ≤ 1 / q := (one_div_pos.mpr hpq.symm.pos).le
  gcongr
  · exact ENNReal.sum_le_tsum s
  · exact ENNReal.sum_le_tsum s

variable [DecidableEq V]

/-- [T1] Isoperimetric inequality from `P(1,α)` and ultracontractivity. -/
theorem isoperimetric_of_P {k : ℕ → V → V → ℝ≥0∞} (hk : IsAveraging m k) {α δ CU m₀ : ℝ}
    (hα : 0 < α) (hαδ : α < δ) (hCU : 0 < CU)
    (hU : ∀ n : ℕ, 1 ≤ n → ∀ x y, k n x y ≤ ENNReal.ofReal (CU * (n : ℝ) ^ (-δ)))
    (hm₀ : 0 < m₀) (hm : ∀ x, m₀ ≤ (m x : ℝ)) (hP : PropP m k 1 α) :
    ∃ C : ℝ≥0, ∀ A : Finset V, ENNReal.ofReal ((∑ x ∈ A, (m x : ℝ)) ^ (1 - α / δ)) ≤
      C * Nfun m k 1 1 (fun x => if x ∈ A then 1 else 0) := by
  obtain ⟨CP, hCP⟩ := hP
  have hδ : 0 < δ := hα.trans hαδ
  have hαδ1 : 0 < 1 - α / δ := by rw [sub_pos, div_lt_one hδ]; exact hαδ
  set a := α / δ with ha
  have ha0 : 0 < a := div_pos hα hδ
  set Cr : ℝ := 2 * ((CP : ℝ) + 1) * 2 ^ α * max ((2 * CU) ^ a) (m₀ ^ (-a)) with hCr
  have hCr0 : 0 < Cr := by positivity
  refine ⟨Cr.toNNReal, fun A => ?_⟩
  set g : V → ℝ := fun x => if x ∈ A then 1 else 0 with hg
  set M := ∑ x ∈ A, (m x : ℝ) with hM
  rcases A.eq_empty_or_nonempty with hA | hA
  · rw [hM, hA, Finset.sum_empty, Real.zero_rpow hαδ1.ne', ENNReal.ofReal_zero]
    exact zero_le
  obtain ⟨x₀, hx₀⟩ := hA
  have hMm : m₀ ≤ M := (hm x₀).trans (Finset.single_le_sum (f := fun x => (m x : ℝ))
    (fun x _ => by positivity) hx₀)
  have hM0 : 0 < M := hm₀.trans_le hMm
  by_cases hNtop : Nfun m k 1 1 g = ⊤
  · rw [hNtop, ENNReal.mul_top (by simpa using hCr0)]
    exact le_top
  have hg1 : MemEllp m 1 g := by
    unfold MemEllp ellpNorm
    rw [div_one, ENNReal.rpow_one, tsum_eq_sum (s := A) (fun x hx => by simp [hg, hx])]
    exact ENNReal.sum_lt_top.mpr fun x _ => ENNReal.mul_lt_top (by simp) ENNReal.coe_lt_top
  set n := max 1 ⌈(2 * CU * M) ^ (1 / δ)⌉₊ with hn
  have hn1 : 1 ≤ n := le_max_left _ _
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hnδ : 2 * CU * M ≤ (n : ℝ) ^ δ := by
    have h1 : (2 * CU * M) ^ (1 / δ) ≤ n := by
      calc (2 * CU * M) ^ (1 / δ) ≤ ⌈(2 * CU * M) ^ (1 / δ)⌉₊ := Nat.le_ceil _
        _ ≤ n := by exact_mod_cast le_max_right _ _
    calc 2 * CU * M = ((2 * CU * M) ^ (1 / δ)) ^ δ := by
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hδ.ne', Real.rpow_one]
      _ ≤ (n : ℝ) ^ δ := Real.rpow_le_rpow (by positivity) h1 hδ.le
  have hK : ∀ x, 0 ≤ Kop m k n g x ∧ Kop m k n g x ≤ 1 / 2 := by
    intro x
    have e : Kop m k n g x = ∑ y ∈ A, (k n x y).toReal * (m y : ℝ) := by
      unfold Kop
      rw [tsum_eq_sum (s := A) (fun y hy => by simp [hg, hy])]
      exact Finset.sum_congr rfl fun y hy => by simp [hg, hy]
    rw [e]
    refine ⟨Finset.sum_nonneg fun y _ => by positivity, ?_⟩
    calc ∑ y ∈ A, (k n x y).toReal * (m y : ℝ) ≤ ∑ y ∈ A, CU * (n : ℝ) ^ (-δ) * (m y : ℝ) :=
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right
            (ENNReal.toReal_le_of_le_ofReal (by positivity) (hU n hn1 x y)) (by positivity)
      _ = CU * M / (n : ℝ) ^ δ := by
          rw [← Finset.mul_sum, Real.rpow_neg hn0.le]
          ring
      _ ≤ 1 / 2 := by
          rw [div_le_iff₀ (by positivity)]
          linarith
  have hlow : ENNReal.ofReal (M / 2) ≤ ellpNorm m 1 (g - Kop m k n g) := by
    unfold ellpNorm
    rw [div_one, ENNReal.rpow_one]
    calc ENNReal.ofReal (M / 2) = ∑ x ∈ A, ENNReal.ofReal (1 / 2) * (m x : ℝ≥0∞) := by
          rw [← Finset.mul_sum, show M / 2 = 1 / 2 * M by ring,
            ENNReal.ofReal_mul (by norm_num), hM,
            ENNReal.ofReal_sum_of_nonneg (fun x _ => by positivity)]
          simp_rw [ENNReal.ofReal_coe_nnreal]
      _ ≤ ∑ x ∈ A, ENNReal.ofReal |(g - Kop m k n g) x| ^ (1 : ℝ) * (m x : ℝ≥0∞) := by
          refine Finset.sum_le_sum fun x hx => ?_
          rw [ENNReal.rpow_one]
          gcongr
          have hgx : g x = 1 := by simp [hg, hx]
          rw [Pi.sub_apply, hgx]
          obtain ⟨h0, h1⟩ := hK x
          rw [abs_of_nonneg (by linarith)]
          linarith
      _ ≤ _ := ENNReal.sum_le_tsum A
  have hNn := hCP g hg1 n hn1
  have hNfin : Nfun m k 1 n g < ⊤ :=
    lt_of_le_of_lt hNn (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top
      (ENNReal.rpow_lt_top_of_nonneg hα.le (ENNReal.natCast_ne_top n)))
      (lt_top_iff_ne_top.mpr hNtop))
  have hup := ellpNorm_sub_Kop_le hk le_rfl n g hNfin
  have hmain : ENNReal.ofReal (M / 2) ≤ CP * (n : ℝ≥0∞) ^ α * Nfun m k 1 1 g :=
    hlow.trans (hup.trans hNn)
  -- the constant
  have hreal : 2 * M ^ (-a) * CP * (n : ℝ) ^ α ≤ Cr := by
    have hMa : M ^ (-a) ≤ m₀ ^ (-a) := Real.rpow_le_rpow_of_nonpos hm₀ hMm (by linarith)
    rcases le_or_gt ((2 * CU * M) ^ (1 / δ)) 1 with hx | hx
    · have hn' : n = 1 := by
        rw [hn]
        have : ⌈(2 * CU * M) ^ (1 / δ)⌉₊ ≤ 1 := Nat.ceil_le.mpr (by exact_mod_cast hx)
        omega
      rw [hn', Nat.cast_one, Real.one_rpow, mul_one]
      calc 2 * M ^ (-a) * CP ≤ 2 * m₀ ^ (-a) * ((CP : ℝ) + 1) := by
            gcongr
            linarith
        _ ≤ 2 * ((CP : ℝ) + 1) * 2 ^ α * max ((2 * CU) ^ a) (m₀ ^ (-a)) := by
            have h2α : (1 : ℝ) ≤ 2 ^ α := Real.one_le_rpow (by norm_num) hα.le
            have := le_max_right ((2 * CU) ^ a) (m₀ ^ (-a))
            have hm0a : 0 ≤ m₀ ^ (-a) := by positivity
            calc 2 * m₀ ^ (-a) * ((CP : ℝ) + 1) = 2 * ((CP : ℝ) + 1) * 1 * m₀ ^ (-a) := by ring
              _ ≤ 2 * ((CP : ℝ) + 1) * 2 ^ α * max ((2 * CU) ^ a) (m₀ ^ (-a)) := by gcongr
    · have hnle : (n : ℝ) ≤ 2 * (2 * CU * M) ^ (1 / δ) := by
        have hc : (⌈(2 * CU * M) ^ (1 / δ)⌉₊ : ℝ) < (2 * CU * M) ^ (1 / δ) + 1 :=
          Nat.ceil_lt_add_one (by positivity)
        have hnmax : (n : ℝ) = max 1 (⌈(2 * CU * M) ^ (1 / δ)⌉₊ : ℝ) := by
          rw [hn]; push_cast; rfl
        rw [hnmax]
        exact max_le (by linarith) (by linarith)
      have hnα : (n : ℝ) ^ α ≤ 2 ^ α * ((2 * CU) ^ a * M ^ a) := by
        calc (n : ℝ) ^ α ≤ (2 * (2 * CU * M) ^ (1 / δ)) ^ α :=
              Real.rpow_le_rpow hn0.le hnle hα.le
          _ = 2 ^ α * ((2 * CU) ^ a * M ^ a) := by
              rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul (by positivity),
                show 1 / δ * α = a by rw [ha]; field_simp, Real.mul_rpow (by positivity) hM0.le]
      have hMM : M ^ (-a) * M ^ a = 1 := by
        rw [← Real.rpow_add hM0, neg_add_cancel, Real.rpow_zero]
      calc 2 * M ^ (-a) * CP * (n : ℝ) ^ α ≤ 2 * M ^ (-a) * CP * (2 ^ α * ((2 * CU) ^ a * M ^ a)) := by
            gcongr
        _ = 2 * CP * 2 ^ α * (2 * CU) ^ a * (M ^ (-a) * M ^ a) := by ring
        _ = 2 * CP * 2 ^ α * (2 * CU) ^ a := by rw [hMM, mul_one]
        _ ≤ 2 * ((CP : ℝ) + 1) * 2 ^ α * max ((2 * CU) ^ a) (m₀ ^ (-a)) := by
            gcongr
            · linarith
            · exact le_max_left _ _
  have hsplit : M ^ (1 - a) = 2 * M ^ (-a) * (M / 2) := by
    rw [sub_eq_add_neg, Real.rpow_add hM0, Real.rpow_one]
    ring
  calc ENNReal.ofReal (M ^ (1 - a))
      = ENNReal.ofReal (2 * M ^ (-a)) * ENNReal.ofReal (M / 2) := by
        rw [hsplit, ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal (2 * M ^ (-a)) * (CP * (n : ℝ≥0∞) ^ α * Nfun m k 1 1 g) := by gcongr
    _ = ENNReal.ofReal (2 * M ^ (-a) * CP * (n : ℝ) ^ α) * Nfun m k 1 1 g := by
        rw [ENNReal.ofReal_mul (p := 2 * M ^ (-a) * CP) (by positivity),
          ENNReal.ofReal_mul (p := 2 * M ^ (-a)) (by positivity), ENNReal.ofReal_coe_nnreal,
          ← ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg n) hα.le, ENNReal.ofReal_natCast]
        ring
    _ ≤ ENNReal.ofReal Cr * Nfun m k 1 1 g := by gcongr
    _ = (Cr.toNNReal : ℝ≥0∞) * Nfun m k 1 1 g := rfl

/-- `isoperimetric_of_P` for `α ≤ δ` (nonempty `A`); at `α = δ` it is the lower bound
`𝒩_{1,1}(1_A) ≥ c`. -/
theorem isoperimetric_of_P_le {k : ℕ → V → V → ℝ≥0∞} (hk : IsAveraging m k) {α δ CU m₀ : ℝ}
    (hα : 0 < α) (hαδ : α ≤ δ) (hCU : 0 < CU)
    (hU : ∀ n : ℕ, 1 ≤ n → ∀ x y, k n x y ≤ ENNReal.ofReal (CU * (n : ℝ) ^ (-δ)))
    (hm₀ : 0 < m₀) (hm : ∀ x, m₀ ≤ (m x : ℝ)) (hP : PropP m k 1 α) :
    ∃ C : ℝ≥0, ∀ A : Finset V, A.Nonempty → ENNReal.ofReal ((∑ x ∈ A, (m x : ℝ)) ^ (1 - α / δ)) ≤
      C * Nfun m k 1 1 (fun x => if x ∈ A then 1 else 0) := by
  obtain ⟨CP, hCP⟩ := hP
  have hδ : 0 < δ := hα.trans_le hαδ
  set a := α / δ with ha
  have ha0 : 0 < a := div_pos hα hδ
  set Cr : ℝ := 2 * ((CP : ℝ) + 1) * 2 ^ α * max ((2 * CU) ^ a) (m₀ ^ (-a)) with hCr
  have hCr0 : 0 < Cr := by positivity
  refine ⟨Cr.toNNReal, fun A hAne => ?_⟩
  set g : V → ℝ := fun x => if x ∈ A then 1 else 0 with hg
  set M := ∑ x ∈ A, (m x : ℝ) with hM
  obtain ⟨x₀, hx₀⟩ := hAne
  have hMm : m₀ ≤ M := (hm x₀).trans (Finset.single_le_sum (f := fun x => (m x : ℝ))
    (fun x _ => by positivity) hx₀)
  have hM0 : 0 < M := hm₀.trans_le hMm
  by_cases hNtop : Nfun m k 1 1 g = ⊤
  · rw [hNtop, ENNReal.mul_top (by simpa using hCr0)]
    exact le_top
  have hg1 : MemEllp m 1 g := by
    unfold MemEllp ellpNorm
    rw [div_one, ENNReal.rpow_one, tsum_eq_sum (s := A) (fun x hx => by simp [hg, hx])]
    exact ENNReal.sum_lt_top.mpr fun x _ => ENNReal.mul_lt_top (by simp) ENNReal.coe_lt_top
  set n := max 1 ⌈(2 * CU * M) ^ (1 / δ)⌉₊ with hn
  have hn1 : 1 ≤ n := le_max_left _ _
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hnδ : 2 * CU * M ≤ (n : ℝ) ^ δ := by
    have h1 : (2 * CU * M) ^ (1 / δ) ≤ n := by
      calc (2 * CU * M) ^ (1 / δ) ≤ ⌈(2 * CU * M) ^ (1 / δ)⌉₊ := Nat.le_ceil _
        _ ≤ n := by exact_mod_cast le_max_right _ _
    calc 2 * CU * M = ((2 * CU * M) ^ (1 / δ)) ^ δ := by
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hδ.ne', Real.rpow_one]
      _ ≤ (n : ℝ) ^ δ := Real.rpow_le_rpow (by positivity) h1 hδ.le
  have hK : ∀ x, 0 ≤ Kop m k n g x ∧ Kop m k n g x ≤ 1 / 2 := by
    intro x
    have e : Kop m k n g x = ∑ y ∈ A, (k n x y).toReal * (m y : ℝ) := by
      unfold Kop
      rw [tsum_eq_sum (s := A) (fun y hy => by simp [hg, hy])]
      exact Finset.sum_congr rfl fun y hy => by simp [hg, hy]
    rw [e]
    refine ⟨Finset.sum_nonneg fun y _ => by positivity, ?_⟩
    calc ∑ y ∈ A, (k n x y).toReal * (m y : ℝ) ≤ ∑ y ∈ A, CU * (n : ℝ) ^ (-δ) * (m y : ℝ) :=
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right
            (ENNReal.toReal_le_of_le_ofReal (by positivity) (hU n hn1 x y)) (by positivity)
      _ = CU * M / (n : ℝ) ^ δ := by
          rw [← Finset.mul_sum, Real.rpow_neg hn0.le]
          ring
      _ ≤ 1 / 2 := by
          rw [div_le_iff₀ (by positivity)]
          linarith
  have hlow : ENNReal.ofReal (M / 2) ≤ ellpNorm m 1 (g - Kop m k n g) := by
    unfold ellpNorm
    rw [div_one, ENNReal.rpow_one]
    calc ENNReal.ofReal (M / 2) = ∑ x ∈ A, ENNReal.ofReal (1 / 2) * (m x : ℝ≥0∞) := by
          rw [← Finset.mul_sum, show M / 2 = 1 / 2 * M by ring,
            ENNReal.ofReal_mul (by norm_num), hM,
            ENNReal.ofReal_sum_of_nonneg (fun x _ => by positivity)]
          simp_rw [ENNReal.ofReal_coe_nnreal]
      _ ≤ ∑ x ∈ A, ENNReal.ofReal |(g - Kop m k n g) x| ^ (1 : ℝ) * (m x : ℝ≥0∞) := by
          refine Finset.sum_le_sum fun x hx => ?_
          rw [ENNReal.rpow_one]
          gcongr
          have hgx : g x = 1 := by simp [hg, hx]
          rw [Pi.sub_apply, hgx]
          obtain ⟨h0, h1⟩ := hK x
          rw [abs_of_nonneg (by linarith)]
          linarith
      _ ≤ _ := ENNReal.sum_le_tsum A
  have hNn := hCP g hg1 n hn1
  have hNfin : Nfun m k 1 n g < ⊤ :=
    lt_of_le_of_lt hNn (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top
      (ENNReal.rpow_lt_top_of_nonneg hα.le (ENNReal.natCast_ne_top n)))
      (lt_top_iff_ne_top.mpr hNtop))
  have hup := ellpNorm_sub_Kop_le hk le_rfl n g hNfin
  have hmain : ENNReal.ofReal (M / 2) ≤ CP * (n : ℝ≥0∞) ^ α * Nfun m k 1 1 g :=
    hlow.trans (hup.trans hNn)
  -- the constant
  have hreal : 2 * M ^ (-a) * CP * (n : ℝ) ^ α ≤ Cr := by
    have hMa : M ^ (-a) ≤ m₀ ^ (-a) := Real.rpow_le_rpow_of_nonpos hm₀ hMm (by linarith)
    rcases le_or_gt ((2 * CU * M) ^ (1 / δ)) 1 with hx | hx
    · have hn' : n = 1 := by
        rw [hn]
        have : ⌈(2 * CU * M) ^ (1 / δ)⌉₊ ≤ 1 := Nat.ceil_le.mpr (by exact_mod_cast hx)
        omega
      rw [hn', Nat.cast_one, Real.one_rpow, mul_one]
      calc 2 * M ^ (-a) * CP ≤ 2 * m₀ ^ (-a) * ((CP : ℝ) + 1) := by
            gcongr
            linarith
        _ ≤ 2 * ((CP : ℝ) + 1) * 2 ^ α * max ((2 * CU) ^ a) (m₀ ^ (-a)) := by
            have h2α : (1 : ℝ) ≤ 2 ^ α := Real.one_le_rpow (by norm_num) hα.le
            have := le_max_right ((2 * CU) ^ a) (m₀ ^ (-a))
            have hm0a : 0 ≤ m₀ ^ (-a) := by positivity
            calc 2 * m₀ ^ (-a) * ((CP : ℝ) + 1) = 2 * ((CP : ℝ) + 1) * 1 * m₀ ^ (-a) := by ring
              _ ≤ 2 * ((CP : ℝ) + 1) * 2 ^ α * max ((2 * CU) ^ a) (m₀ ^ (-a)) := by gcongr
    · have hnle : (n : ℝ) ≤ 2 * (2 * CU * M) ^ (1 / δ) := by
        have hc : (⌈(2 * CU * M) ^ (1 / δ)⌉₊ : ℝ) < (2 * CU * M) ^ (1 / δ) + 1 :=
          Nat.ceil_lt_add_one (by positivity)
        have hnmax : (n : ℝ) = max 1 (⌈(2 * CU * M) ^ (1 / δ)⌉₊ : ℝ) := by
          rw [hn]; push_cast; rfl
        rw [hnmax]
        exact max_le (by linarith) (by linarith)
      have hnα : (n : ℝ) ^ α ≤ 2 ^ α * ((2 * CU) ^ a * M ^ a) := by
        calc (n : ℝ) ^ α ≤ (2 * (2 * CU * M) ^ (1 / δ)) ^ α :=
              Real.rpow_le_rpow hn0.le hnle hα.le
          _ = 2 ^ α * ((2 * CU) ^ a * M ^ a) := by
              rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul (by positivity),
                show 1 / δ * α = a by rw [ha]; field_simp, Real.mul_rpow (by positivity) hM0.le]
      have hMM : M ^ (-a) * M ^ a = 1 := by
        rw [← Real.rpow_add hM0, neg_add_cancel, Real.rpow_zero]
      calc 2 * M ^ (-a) * CP * (n : ℝ) ^ α ≤ 2 * M ^ (-a) * CP * (2 ^ α * ((2 * CU) ^ a * M ^ a)) := by
            gcongr
        _ = 2 * CP * 2 ^ α * (2 * CU) ^ a * (M ^ (-a) * M ^ a) := by ring
        _ = 2 * CP * 2 ^ α * (2 * CU) ^ a := by rw [hMM, mul_one]
        _ ≤ 2 * ((CP : ℝ) + 1) * 2 ^ α * max ((2 * CU) ^ a) (m₀ ^ (-a)) := by
            gcongr
            · linarith
            · exact le_max_left _ _
  have hsplit : M ^ (1 - a) = 2 * M ^ (-a) * (M / 2) := by
    rw [sub_eq_add_neg, Real.rpow_add hM0, Real.rpow_one]
    ring
  calc ENNReal.ofReal (M ^ (1 - a))
      = ENNReal.ofReal (2 * M ^ (-a)) * ENNReal.ofReal (M / 2) := by
        rw [hsplit, ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal (2 * M ^ (-a)) * (CP * (n : ℝ≥0∞) ^ α * Nfun m k 1 1 g) := by gcongr
    _ = ENNReal.ofReal (2 * M ^ (-a) * CP * (n : ℝ) ^ α) * Nfun m k 1 1 g := by
        rw [ENNReal.ofReal_mul (p := 2 * M ^ (-a) * CP) (by positivity),
          ENNReal.ofReal_mul (p := 2 * M ^ (-a)) (by positivity), ENNReal.ofReal_coe_nnreal,
          ← ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg n) hα.le, ENNReal.ofReal_natCast]
        ring
    _ ≤ ENNReal.ofReal Cr * Nfun m k 1 1 g := by gcongr
    _ = (Cr.toNNReal : ℝ≥0∞) * Nfun m k 1 1 g := rfl

theorem lintegral_Ioi_indicator_Iio {a : ℝ} (ha : 0 ≤ a) :
    ∫⁻ t in Set.Ioi (0 : ℝ), (Set.Iio a).indicator (fun _ => (1 : ℝ≥0∞)) t =
      ENNReal.ofReal a := by
  rw [lintegral_indicator_const measurableSet_Iio, one_mul,
    Measure.restrict_apply measurableSet_Iio, Set.Iio_inter_Ioi, Real.volume_Ioo, sub_zero]

/-- Minkowski's integral inequality for the layer cake: `‖F‖_q ≤ ∫_0^∞ m({F > t})^{1/q} dt`. -/
theorem ellpNorm_le_lintegral_level [Countable V] {q : ℝ} (hq : 1 < q) (F : V → ℝ) (hF : ∀ x, 0 ≤ F x)
    (hfin : ∑' x, ENNReal.ofReal (F x) ^ q * (m x : ℝ≥0∞) ≠ ⊤) :
    (∑' x, ENNReal.ofReal (F x) ^ q * (m x : ℝ≥0∞)) ^ (1 / q) ≤
      ∫⁻ t in Set.Ioi (0 : ℝ),
        (∑' x, (Set.Iio (F x)).indicator (fun _ => (m x : ℝ≥0∞)) t) ^ (1 / q) := by
  set S := ∑' x, ENNReal.ofReal (F x) ^ q * (m x : ℝ≥0∞) with hS
  have hq0 : 0 < q := by linarith
  set q' := q / (q - 1) with hq'
  have hpq : q'.HolderConjugate q := (Real.HolderConjugate.conjExponent hq).symm
  have hq'0 : 0 < q' := hpq.pos
  have hsum : 1 / q' + 1 / q = 1 := by
    have := hpq.inv_add_inv_eq_one
    simpa [one_div] using this
  have hqq : (q - 1) * q' = q := by
    rw [hq']
    field_simp
  rcases eq_or_ne S 0 with h0 | h0
  · rw [h0, ENNReal.zero_rpow_of_pos (by positivity)]
    exact zero_le
  set L : ℝ → ℝ≥0∞ := fun t => ∑' x, (Set.Iio (F x)).indicator (fun _ => (m x : ℝ≥0∞)) t with hL
  have hmeas : ∀ x, Measurable fun t : ℝ =>
      (Set.Iio (F x)).indicator (fun _ => (1 : ℝ≥0∞)) t :=
    fun x => measurable_const.indicator measurableSet_Iio
  set G : V → ℝ≥0∞ := fun x => ENNReal.ofReal (F x) with hG
  have hGt : ∀ x, G x ≠ ⊤ := fun x => ENNReal.ofReal_ne_top
  have hsplitG : ∀ x, G x ^ q = G x ^ (q - 1) * G x := by
    intro x
    conv_lhs => rw [show q = (q - 1) + 1 by ring]
    rw [ENNReal.rpow_add_of_nonneg _ _ (by linarith) zero_le_one, ENNReal.rpow_one]
  have hmm : ∀ x, ((m x : ℝ≥0∞) ^ (1 / q')) * (m x : ℝ≥0∞) ^ (1 / q) = (m x : ℝ≥0∞) := by
    intro x
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity), hsum, ENNReal.rpow_one]
  have hholder : ∀ t, ∑' x, G x ^ (q - 1) * (m x : ℝ≥0∞) *
      (Set.Iio (F x)).indicator (fun _ => (1 : ℝ≥0∞)) t ≤ S ^ (1 / q') * L t ^ (1 / q) := by
    intro t
    have h := tsum_mul_le_Lp_mul_Lq (fun x => G x ^ (q - 1) * (m x : ℝ≥0∞) ^ (1 / q'))
      (fun x => (Set.Iio (F x)).indicator (fun _ => (1 : ℝ≥0∞)) t * (m x : ℝ≥0∞) ^ (1 / q)) hpq
    have e1 : ∀ x, G x ^ (q - 1) * (m x : ℝ≥0∞) ^ (1 / q') *
        ((Set.Iio (F x)).indicator (fun _ => (1 : ℝ≥0∞)) t * (m x : ℝ≥0∞) ^ (1 / q)) =
        G x ^ (q - 1) * (m x : ℝ≥0∞) * (Set.Iio (F x)).indicator (fun _ => (1 : ℝ≥0∞)) t := by
      intro x
      calc _ = G x ^ (q - 1) * ((m x : ℝ≥0∞) ^ (1 / q') * (m x : ℝ≥0∞) ^ (1 / q)) *
            (Set.Iio (F x)).indicator (fun _ => (1 : ℝ≥0∞)) t := by ring
        _ = _ := by rw [hmm x]
    have e2 : ∀ x, (G x ^ (q - 1) * (m x : ℝ≥0∞) ^ (1 / q')) ^ q' =
        G x ^ q * (m x : ℝ≥0∞) := by
      intro x
      rw [ENNReal.mul_rpow_of_nonneg _ _ hq'0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, hqq,
        one_div_mul_cancel hq'0.ne', ENNReal.rpow_one]
    have e3 : ∀ x, ((Set.Iio (F x)).indicator (fun _ => (1 : ℝ≥0∞)) t *
        (m x : ℝ≥0∞) ^ (1 / q)) ^ q = (Set.Iio (F x)).indicator (fun _ => (m x : ℝ≥0∞)) t := by
      intro x
      rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne',
        ENNReal.rpow_one]
      by_cases ht : t ∈ Set.Iio (F x)
      · simp [Set.indicator_of_mem ht]
      · simp [Set.indicator_of_notMem ht, ENNReal.zero_rpow_of_pos hq0]
    calc ∑' x, G x ^ (q - 1) * (m x : ℝ≥0∞) * (Set.Iio (F x)).indicator (fun _ => (1 : ℝ≥0∞)) t
        = ∑' x, (G x ^ (q - 1) * (m x : ℝ≥0∞) ^ (1 / q')) *
            ((Set.Iio (F x)).indicator (fun _ => (1 : ℝ≥0∞)) t * (m x : ℝ≥0∞) ^ (1 / q)) :=
          tsum_congr fun x => (e1 x).symm
      _ ≤ _ := h
      _ = S ^ (1 / q') * L t ^ (1 / q) := by rw [tsum_congr e2, tsum_congr e3]
  have hkey : S ≤ S ^ (1 / q') * ∫⁻ t in Set.Ioi (0 : ℝ), L t ^ (1 / q) := by
    calc S = ∑' x, G x ^ (q - 1) * (m x : ℝ≥0∞) * G x := by
          rw [hS]
          refine tsum_congr fun x => ?_
          rw [hsplitG x]
          ring
      _ = ∑' x, ∫⁻ t in Set.Ioi (0 : ℝ), G x ^ (q - 1) * (m x : ℝ≥0∞) *
            (Set.Iio (F x)).indicator (fun _ => (1 : ℝ≥0∞)) t := by
          refine tsum_congr fun x => ?_
          rw [lintegral_const_mul _ (hmeas x), lintegral_Ioi_indicator_Iio (hF x)]
      _ = ∫⁻ t in Set.Ioi (0 : ℝ), ∑' x, G x ^ (q - 1) * (m x : ℝ≥0∞) *
            (Set.Iio (F x)).indicator (fun _ => (1 : ℝ≥0∞)) t := by
          rw [lintegral_tsum (fun x => ((hmeas x).const_mul _).aemeasurable)]
      _ ≤ ∫⁻ t in Set.Ioi (0 : ℝ), S ^ (1 / q') * L t ^ (1 / q) := lintegral_mono hholder
      _ = S ^ (1 / q') * ∫⁻ t in Set.Ioi (0 : ℝ), L t ^ (1 / q) :=
          lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by positivity) hfin)
  have hSsplit : S = S ^ (1 / q') * S ^ (1 / q) := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity), hsum, ENNReal.rpow_one]
  have hne0 : S ^ (1 / q') ≠ 0 := by
    intro h
    rw [ENNReal.rpow_eq_zero_iff] at h
    rcases h with ⟨h, _⟩ | ⟨h, _⟩
    · exact h0 h
    · exact hfin h
  have hnet : S ^ (1 / q') ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hfin
  have hkey' : S ^ (1 / q') * S ^ (1 / q) ≤
      S ^ (1 / q') * ∫⁻ t in Set.Ioi (0 : ℝ), L t ^ (1 / q) := by
    rw [← hSsplit]
    exact hkey
  exact (ENNReal.mul_le_mul_iff_right hne0 hnet).mp hkey'

/-- [T1] `L¹` Sobolev inequality (`cor:abstract-GN-specializations` (i) at `p = 1`):
`‖f‖_{δ/(δ-α)} ≤ C 𝒩_{1,1}(f)` for `f ∈ ℓ¹`, under `P(1,α)`, `0 < α < δ`, `inf m > 0`
and `k_n ≤ C_U n^{-δ}`. -/
theorem sobolev_one_of_P [Countable V] {k : ℕ → V → V → ℝ≥0∞} (hk : IsAveraging m k)
    {α δ CU m₀ : ℝ} (hα : 0 < α) (hαδ : α < δ) (hCU : 0 < CU)
    (hU : ∀ n : ℕ, 1 ≤ n → ∀ x y, k n x y ≤ ENNReal.ofReal (CU * (n : ℝ) ^ (-δ)))
    (hm₀ : 0 < m₀) (hm : ∀ x, m₀ ≤ (m x : ℝ)) (hP : PropP m k 1 α) :
    ∃ C : ℝ≥0, ∀ f : V → ℝ, MemEllp m 1 f →
      ellpNorm m (δ / (δ - α)) f ≤ C * Nfun m k 1 1 f := by
  obtain ⟨C, hC⟩ := isoperimetric_of_P hk hα hαδ hCU hU hm₀ hm hP
  refine ⟨C, fun f hf => ?_⟩
  have hδ : 0 < δ := hα.trans hαδ
  have hδα : 0 < δ - α := by linarith
  set q := δ / (δ - α) with hqdef
  have hq : 1 < q := by rw [hqdef, one_lt_div hδα]; linarith
  have hq0 : 0 < q := by linarith
  have h1q : 1 / q = 1 - α / δ := by rw [hqdef]; field_simp
  set F : V → ℝ := fun x => |f x| with hFdef
  have hF0 : ∀ x, 0 ≤ F x := fun x => abs_nonneg _
  have hf1 : ∑' x, ENNReal.ofReal |f x| * (m x : ℝ≥0∞) ≠ ⊤ := by
    have := hf
    unfold MemEllp ellpNorm at this
    simp only [div_one, ENNReal.rpow_one] at this
    exact this.ne
  -- level sets are finite
  have hfinite : ∀ t : ℝ, 0 < t → {x | t < F x}.Finite := by
    intro t ht
    refine (ENNReal.finite_const_le_of_tsum_ne_top hf1
      (ε := ENNReal.ofReal (t * m₀)) (by simpa using mul_pos ht hm₀)).subset ?_
    intro x hx
    simp only [Set.mem_setOf_eq] at hx ⊢
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul hx.le (hm x) hm₀.le (abs_nonneg _))
  -- `‖f‖_∞ < ∞`, hence `f ∈ ℓ^q`
  have hfin : ∑' x, ENNReal.ofReal (F x) ^ q * (m x : ℝ≥0∞) ≠ ⊤ := by
    set B := (∑' x, ENNReal.ofReal |f x| * (m x : ℝ≥0∞)).toReal / m₀ with hB
    have hFB : ∀ x, F x ≤ B := by
      intro x
      have h1 : ENNReal.ofReal |f x| * (m x : ℝ≥0∞) ≤ ∑' x, ENNReal.ofReal |f x| * (m x : ℝ≥0∞) :=
        ENNReal.le_tsum (f := fun x => ENNReal.ofReal |f x| * (m x : ℝ≥0∞)) x
      have h2 : |f x| * m x ≤ (∑' x, ENNReal.ofReal |f x| * (m x : ℝ≥0∞)).toReal := by
        rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (abs_nonneg _)] at h1
        exact (ENNReal.ofReal_le_iff_le_toReal hf1).mp h1
      rw [hB, le_div_iff₀ hm₀]
      exact (mul_le_mul_of_nonneg_left (hm x) (abs_nonneg _)).trans h2
    have hB0 : 0 ≤ B := div_nonneg ENNReal.toReal_nonneg hm₀.le
    have hle : ∀ x, ENNReal.ofReal (F x) ^ q * (m x : ℝ≥0∞) ≤
        ENNReal.ofReal B ^ (q - 1) * (ENNReal.ofReal |f x| * (m x : ℝ≥0∞)) := by
      intro x
      have hsp : ENNReal.ofReal (F x) ^ q =
          ENNReal.ofReal (F x) ^ (q - 1) * ENNReal.ofReal (F x) := by
        conv_lhs => rw [show q = (q - 1) + 1 by ring]
        rw [ENNReal.rpow_add_of_nonneg _ _ (by linarith) zero_le_one, ENNReal.rpow_one]
      rw [hsp, mul_assoc]
      gcongr
      exact hFB x
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hle)
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top) hf1
  have hmink := ellpNorm_le_lintegral_level hq F hF0 hfin
  have hlevel : ∀ t ∈ Set.Ioi (0 : ℝ),
      (∑' x, (Set.Iio (F x)).indicator (fun _ => (m x : ℝ≥0∞)) t) ^ (1 / q) ≤
        C * Nfun m k 1 1 (Set.indicator {x | t < F x} (fun _ => (1 : ℝ))) := by
    intro t ht
    have ht0 : (0 : ℝ) < t := ht
    set A := (hfinite t ht0).toFinset with hA
    have hL : ∑' x, (Set.Iio (F x)).indicator (fun _ => (m x : ℝ≥0∞)) t =
        ENNReal.ofReal (∑ x ∈ A, (m x : ℝ)) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun x _ => by positivity)]
      rw [tsum_eq_sum (s := A) (fun x hx => by
        rw [hA, Set.Finite.mem_toFinset] at hx
        exact Set.indicator_of_notMem (by simpa using hx) _)]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [hA, Set.Finite.mem_toFinset] at hx
      rw [Set.indicator_of_mem (by simpa using hx), ENNReal.ofReal_coe_nnreal]
    have hind : Set.indicator {x | t < F x} (fun _ => (1 : ℝ)) =
        fun x => if x ∈ A then 1 else 0 := by
      funext x
      simp only [Set.indicator_apply, Set.mem_setOf_eq, hA, Set.Finite.mem_toFinset]
    rw [hL, ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun x _ => by positivity)
      (by positivity), h1q, hind]
    exact hC A
  calc ellpNorm m q f
      = (∑' x, ENNReal.ofReal (F x) ^ q * (m x : ℝ≥0∞)) ^ (1 / q) := rfl
    _ ≤ ∫⁻ t in Set.Ioi (0 : ℝ),
          (∑' x, (Set.Iio (F x)).indicator (fun _ => (m x : ℝ≥0∞)) t) ^ (1 / q) := hmink
    _ ≤ ∫⁻ t in Set.Ioi (0 : ℝ),
          C * Nfun m k 1 1 (Set.indicator {x | t < F x} (fun _ => (1 : ℝ))) :=
        setLIntegral_mono' measurableSet_Ioi hlevel
    _ = C * Nfun m k 1 1 F := by
        rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top,
          Nfun_one_coarea k 1 (fun x => hF0 x)]
    _ ≤ C * Nfun m k 1 1 f := by
        gcongr
        have h := Nfun_comp_le (m := m) k (p := 1) one_pos lipschitzWith_one_norm 1 f
        have e : (fun x : ℝ => ‖x‖) ∘ f = F := by
          funext x
          simp [hFdef, Real.norm_eq_abs]
        rw [e, ENNReal.coe_one, one_mul] at h
        exact h


/-- [T2] Converse direction of `cor:kernel-isoperimetry` (Federer–Fleming–Maz'ya): for any kernel,
with `inf m > 0`, an isoperimetric inequality `m(A)^{1/q} ≤ C 𝒩_{1,1}(1_A)` on finite sets
implies the `L¹` Sobolev inequality `‖f‖_q ≤ C 𝒩_{1,1}(f)` on `ℓ¹`, `q > 1`. -/
theorem sobolev_one_of_isoperimetric [Countable V] (k : ℕ → V → V → ℝ≥0∞) {q m₀ : ℝ}
    (hq : 1 < q) (hm₀ : 0 < m₀) (hm : ∀ x, m₀ ≤ (m x : ℝ)) {C : ℝ≥0}
    (hC : ∀ A : Finset V, ENNReal.ofReal ((∑ x ∈ A, (m x : ℝ)) ^ (1 / q)) ≤
      C * Nfun m k 1 1 (fun x => if x ∈ A then 1 else 0)) :
    ∀ f : V → ℝ, MemEllp m 1 f → ellpNorm m q f ≤ C * Nfun m k 1 1 f := by
  intro f hf
  have hq0 : 0 < q := by linarith
  set F : V → ℝ := fun x => |f x| with hFdef
  have hF0 : ∀ x, 0 ≤ F x := fun x => abs_nonneg _
  have hf1 : ∑' x, ENNReal.ofReal |f x| * (m x : ℝ≥0∞) ≠ ⊤ := by
    have := hf
    unfold MemEllp ellpNorm at this
    simp only [div_one, ENNReal.rpow_one] at this
    exact this.ne
  -- level sets are finite
  have hfinite : ∀ t : ℝ, 0 < t → {x | t < F x}.Finite := by
    intro t ht
    refine (ENNReal.finite_const_le_of_tsum_ne_top hf1
      (ε := ENNReal.ofReal (t * m₀)) (by simpa using mul_pos ht hm₀)).subset ?_
    intro x hx
    simp only [Set.mem_setOf_eq] at hx ⊢
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul hx.le (hm x) hm₀.le (abs_nonneg _))
  -- `‖f‖_∞ < ∞`, hence `f ∈ ℓ^q`
  have hfin : ∑' x, ENNReal.ofReal (F x) ^ q * (m x : ℝ≥0∞) ≠ ⊤ := by
    set B := (∑' x, ENNReal.ofReal |f x| * (m x : ℝ≥0∞)).toReal / m₀ with hB
    have hFB : ∀ x, F x ≤ B := by
      intro x
      have h1 : ENNReal.ofReal |f x| * (m x : ℝ≥0∞) ≤ ∑' x, ENNReal.ofReal |f x| * (m x : ℝ≥0∞) :=
        ENNReal.le_tsum (f := fun x => ENNReal.ofReal |f x| * (m x : ℝ≥0∞)) x
      have h2 : |f x| * m x ≤ (∑' x, ENNReal.ofReal |f x| * (m x : ℝ≥0∞)).toReal := by
        rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (abs_nonneg _)] at h1
        exact (ENNReal.ofReal_le_iff_le_toReal hf1).mp h1
      rw [hB, le_div_iff₀ hm₀]
      exact (mul_le_mul_of_nonneg_left (hm x) (abs_nonneg _)).trans h2
    have hB0 : 0 ≤ B := div_nonneg ENNReal.toReal_nonneg hm₀.le
    have hle : ∀ x, ENNReal.ofReal (F x) ^ q * (m x : ℝ≥0∞) ≤
        ENNReal.ofReal B ^ (q - 1) * (ENNReal.ofReal |f x| * (m x : ℝ≥0∞)) := by
      intro x
      have hsp : ENNReal.ofReal (F x) ^ q =
          ENNReal.ofReal (F x) ^ (q - 1) * ENNReal.ofReal (F x) := by
        conv_lhs => rw [show q = (q - 1) + 1 by ring]
        rw [ENNReal.rpow_add_of_nonneg _ _ (by linarith) zero_le_one, ENNReal.rpow_one]
      rw [hsp, mul_assoc]
      gcongr
      exact hFB x
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hle)
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top) hf1
  have hmink := ellpNorm_le_lintegral_level hq F hF0 hfin
  have hlevel : ∀ t ∈ Set.Ioi (0 : ℝ),
      (∑' x, (Set.Iio (F x)).indicator (fun _ => (m x : ℝ≥0∞)) t) ^ (1 / q) ≤
        C * Nfun m k 1 1 (Set.indicator {x | t < F x} (fun _ => (1 : ℝ))) := by
    intro t ht
    have ht0 : (0 : ℝ) < t := ht
    set A := (hfinite t ht0).toFinset with hA
    have hL : ∑' x, (Set.Iio (F x)).indicator (fun _ => (m x : ℝ≥0∞)) t =
        ENNReal.ofReal (∑ x ∈ A, (m x : ℝ)) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun x _ => by positivity)]
      rw [tsum_eq_sum (s := A) (fun x hx => by
        rw [hA, Set.Finite.mem_toFinset] at hx
        exact Set.indicator_of_notMem (by simpa using hx) _)]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [hA, Set.Finite.mem_toFinset] at hx
      rw [Set.indicator_of_mem (by simpa using hx), ENNReal.ofReal_coe_nnreal]
    have hind : Set.indicator {x | t < F x} (fun _ => (1 : ℝ)) =
        fun x => if x ∈ A then 1 else 0 := by
      funext x
      simp only [Set.indicator_apply, Set.mem_setOf_eq, hA, Set.Finite.mem_toFinset]
    rw [hL, ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun x _ => by positivity)
      (by positivity), hind]
    exact hC A
  calc ellpNorm m q f
      = (∑' x, ENNReal.ofReal (F x) ^ q * (m x : ℝ≥0∞)) ^ (1 / q) := rfl
    _ ≤ ∫⁻ t in Set.Ioi (0 : ℝ),
          (∑' x, (Set.Iio (F x)).indicator (fun _ => (m x : ℝ≥0∞)) t) ^ (1 / q) := hmink
    _ ≤ ∫⁻ t in Set.Ioi (0 : ℝ),
          C * Nfun m k 1 1 (Set.indicator {x | t < F x} (fun _ => (1 : ℝ))) :=
        setLIntegral_mono' measurableSet_Ioi hlevel
    _ = C * Nfun m k 1 1 F := by
        rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top,
          Nfun_one_coarea k 1 (fun x => hF0 x)]
    _ ≤ C * Nfun m k 1 1 f := by
        gcongr
        have h := Nfun_comp_le (m := m) k (p := 1) one_pos lipschitzWith_one_norm 1 f
        have e : (fun x : ℝ => ‖x‖) ∘ f = F := by
          funext x
          simp [hFdef, Real.norm_eq_abs]
        rw [e, ENNReal.coe_one, one_mul] at h
        exact h

/-- [T2] `cor:kernel-isoperimetry` ("equivalent up to constants"), in the `𝒩_{1,1}` form:
for any kernel and `inf m > 0`, the `L¹` Sobolev inequality with exponent `q > 1` holds on `ℓ¹`
iff the isoperimetric inequality `m(A)^{1/q} ≤ C 𝒩_{1,1}(1_A)` holds for finite `A`. -/
theorem sobolev_one_iff_isoperimetric [Countable V] (k : ℕ → V → V → ℝ≥0∞) {q m₀ : ℝ}
    (hq : 1 < q) (hm₀ : 0 < m₀) (hm : ∀ x, m₀ ≤ (m x : ℝ)) :
    (∃ C : ℝ≥0, ∀ f : V → ℝ, MemEllp m 1 f → ellpNorm m q f ≤ C * Nfun m k 1 1 f) ↔
      ∃ C : ℝ≥0, ∀ A : Finset V, ENNReal.ofReal ((∑ x ∈ A, (m x : ℝ)) ^ (1 / q)) ≤
        C * Nfun m k 1 1 (fun x => if x ∈ A then 1 else 0) := by
  have hq0 : 0 < q := by linarith
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨C, fun A => ?_⟩
    set g : V → ℝ := fun x => if x ∈ A then 1 else 0 with hg
    have hg1 : MemEllp m 1 g := by
      unfold MemEllp ellpNorm
      rw [div_one, ENNReal.rpow_one, tsum_eq_sum (s := A) (fun x hx => by simp [hg, hx])]
      exact ENNReal.sum_lt_top.mpr fun x _ => ENNReal.mul_lt_top (by simp) ENNReal.coe_lt_top
    have e : ellpNorm m q g = ENNReal.ofReal ((∑ x ∈ A, (m x : ℝ)) ^ (1 / q)) := by
      unfold ellpNorm
      rw [tsum_eq_sum (s := A) (fun x hx => by simp [hg, hx, ENNReal.zero_rpow_of_pos hq0]),
        ← ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun x _ => by positivity)
          (one_div_pos.mpr hq0).le, ENNReal.ofReal_sum_of_nonneg (fun x _ => by positivity)]
      congr 1
      refine Finset.sum_congr rfl fun x hx => ?_
      simp [hg, hx]
    rw [← e]
    exact hC g hg1
  · rintro ⟨C, hC⟩
    exact ⟨C, sobolev_one_of_isoperimetric k hq hm₀ hm hC⟩

/-! ### Sobolev inequalities for `p ≥ 1` (`thm:abstract-GN` with `θ = 1`, `pα < δ`)

Direct proof by dyadic slicing (Maz'ya's truncation method), replacing the appeal to
[BCLS, Theorems 3.1–3.3] by the elementary truncation property `(H_p)` of `𝒩_{p,1}`. -/

/-- Level estimate: for `0 ≤ g ≤ L` supported in `F`,
`L^p m({g = L}) ≤ C m(F)^{pα/δ} 𝒩_{p,1}(g)^p`. -/
theorem level_estimate_unif {p α δ CU m₀ : ℝ}
    (hp : 1 ≤ p) (hα : 0 < α) (hδ : 0 < δ) (hCU : 0 < CU)
    (hm₀ : 0 < m₀) (hm : ∀ x, m₀ ≤ (m x : ℝ)) (CP : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ → V → V → ℝ≥0∞, IsAveraging m k →
      (∀ n : ℕ, 1 ≤ n → ∀ x y, k n x y ≤ ENNReal.ofReal (CU * (n : ℝ) ^ (-δ))) →
      (∀ f : V → ℝ, MemEllp m p f → ∀ r : ℕ, 1 ≤ r →
        Nfun m k p r f ≤ CP * (r : ℝ≥0∞) ^ α * Nfun m k p 1 f) →
      ∀ (g : V → ℝ) (F : Finset V) (L : ℝ), 0 < L → (∀ x, 0 ≤ g x) →
      (∀ x, g x ≤ L) → (∀ x, g x ≠ 0 → x ∈ F) →
      ENNReal.ofReal (L ^ p * ∑ x ∈ F.filter (fun x => L ≤ g x), (m x : ℝ)) ≤
        ENNReal.ofReal (C * (∑ x ∈ F, (m x : ℝ)) ^ (p * α / δ)) * Nfun m k p 1 g ^ p := by
  have hp0 : 0 < p := by linarith
  set s := p * α / δ with hs
  have hs0 : 0 < s := by positivity
  have hαp : 0 < α * p := mul_pos hα hp0
  set C : ℝ := 2 ^ p * ((CP : ℝ) + 1) ^ p * (2 ^ (α * p) * (2 * CU) ^ s + m₀ ^ (-s)) with hCdef
  have hC0 : 0 < C := mul_pos (mul_pos (by positivity) (Real.rpow_pos_of_pos (by positivity) _))
    (add_pos_of_nonneg_of_pos (mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith) _))
      (Real.rpow_pos_of_pos hm₀ _))
  refine ⟨C, hC0.le, fun k hk hU hCP g F L hL hg0 hgL hgF => ?_⟩
  set E := F.filter (fun x => L ≤ g x) with hE
  set M := ∑ x ∈ F, (m x : ℝ) with hM
  rcases E.eq_empty_or_nonempty with hE0 | ⟨x₀, hx₀⟩
  · rw [hE0, Finset.sum_empty, mul_zero, ENNReal.ofReal_zero]
    exact zero_le
  have hx₀F : x₀ ∈ F := (Finset.mem_filter.mp hx₀).1
  have hMm : m₀ ≤ M := (hm x₀).trans (Finset.single_le_sum (f := fun x => (m x : ℝ))
    (fun x _ => by positivity) hx₀F)
  have hM0 : 0 < M := hm₀.trans_le hMm
  have hgz : ∀ x, x ∉ F → g x = 0 := fun x hx => by
    by_contra h
    exact hx (hgF x h)
  have hgmem : MemEllp m p g := by
    unfold MemEllp ellpNorm
    apply ENNReal.rpow_lt_top_of_nonneg (one_div_pos.mpr hp0).le
    rw [tsum_eq_sum (s := F) (fun x hx => by simp [hgz x hx, ENNReal.zero_rpow_of_pos hp0])]
    exact (ENNReal.sum_lt_top.mpr fun x _ => ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg hp0.le ENNReal.ofReal_ne_top) ENNReal.coe_lt_top).ne
  have hCM : ENNReal.ofReal (C * M ^ s) ≠ 0 := by
    simpa using mul_pos hC0 (Real.rpow_pos_of_pos hM0 s)
  by_cases hNtop : Nfun m k p 1 g = ⊤
  · rw [hNtop, ENNReal.top_rpow_of_pos hp0, ENNReal.mul_top hCM]
    exact le_top
  set n := max 1 ⌈(2 * CU * M) ^ (1 / δ)⌉₊ with hn
  have hn1 : 1 ≤ n := le_max_left _ _
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hnδ : 2 * CU * M ≤ (n : ℝ) ^ δ := by
    have h1 : (2 * CU * M) ^ (1 / δ) ≤ n := by
      calc (2 * CU * M) ^ (1 / δ) ≤ ⌈(2 * CU * M) ^ (1 / δ)⌉₊ := Nat.le_ceil _
        _ ≤ n := by exact_mod_cast le_max_right _ _
    calc 2 * CU * M = ((2 * CU * M) ^ (1 / δ)) ^ δ := by
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hδ.ne', Real.rpow_one]
      _ ≤ (n : ℝ) ^ δ := Real.rpow_le_rpow (by positivity) h1 hδ.le
  have hK : ∀ x, 0 ≤ Kop m k n g x ∧ Kop m k n g x ≤ L / 2 := by
    intro x
    have e : Kop m k n g x = ∑ y ∈ F, (k n x y).toReal * g y * (m y : ℝ) := by
      unfold Kop
      rw [tsum_eq_sum (s := F) (fun y hy => by simp [hgz y hy])]
    rw [e]
    refine ⟨Finset.sum_nonneg fun y _ =>
      mul_nonneg (mul_nonneg ENNReal.toReal_nonneg (hg0 y)) (by positivity), ?_⟩
    calc ∑ y ∈ F, (k n x y).toReal * g y * (m y : ℝ)
        ≤ ∑ y ∈ F, CU * (n : ℝ) ^ (-δ) * L * (m y : ℝ) :=
          Finset.sum_le_sum fun y _ => by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact mul_le_mul (ENNReal.toReal_le_of_le_ofReal (by positivity) (hU n hn1 x y))
              (hgL y) (hg0 y) (by positivity)
      _ = CU * L * M / (n : ℝ) ^ δ := by
          rw [← Finset.mul_sum, Real.rpow_neg hn0.le]
          ring
      _ ≤ L / 2 := by
          rw [div_le_iff₀ (by positivity)]
          nlinarith [mul_le_mul_of_nonneg_left hnδ hL.le]
  have hlow : ENNReal.ofReal ((L / 2) ^ p * ∑ x ∈ E, (m x : ℝ)) ≤
      ellpNorm m p (g - Kop m k n g) ^ p := by
    rw [ellpNorm, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
    calc ENNReal.ofReal ((L / 2) ^ p * ∑ x ∈ E, (m x : ℝ))
        = ∑ x ∈ E, ENNReal.ofReal ((L / 2) ^ p) * (m x : ℝ≥0∞) := by
          rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun x _ =>
            mul_nonneg (Real.rpow_nonneg (by linarith) _) (by positivity))]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [ENNReal.ofReal_mul (p := (L / 2) ^ p) (Real.rpow_nonneg (by linarith) _),
            ENNReal.ofReal_coe_nnreal]
      _ ≤ ∑ x ∈ E, ENNReal.ofReal |(g - Kop m k n g) x| ^ p * (m x : ℝ≥0∞) := by
          refine Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_right ?_ (zero_le)
          rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
          apply ENNReal.ofReal_le_ofReal
          apply Real.rpow_le_rpow (by linarith) _ hp0.le
          have hgx : g x = L := le_antisymm (hgL x) (Finset.mem_filter.mp hx).2
          rw [Pi.sub_apply, hgx]
          obtain ⟨h0, h1⟩ := hK x
          rw [abs_of_nonneg (by linarith)]
          linarith
      _ ≤ _ := ENNReal.sum_le_tsum E
  have hNn := hCP g hgmem n hn1
  have hNfin : Nfun m k p n g < ⊤ :=
    lt_of_le_of_lt hNn (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top
      (ENNReal.rpow_lt_top_of_nonneg hα.le (ENNReal.natCast_ne_top n)))
      (lt_top_iff_ne_top.mpr hNtop))
  have hup := ellpNorm_sub_Kop_le hk hp n g hNfin
  have hmain : ENNReal.ofReal ((L / 2) ^ p * ∑ x ∈ E, (m x : ℝ)) ≤
      (CP * (n : ℝ≥0∞) ^ α * Nfun m k p 1 g) ^ p :=
    hlow.trans (ENNReal.rpow_le_rpow (hup.trans hNn) hp0.le)
  have hR : (CP * (n : ℝ≥0∞) ^ α * Nfun m k p 1 g) ^ p =
      ENNReal.ofReal ((CP : ℝ) ^ p * (n : ℝ) ^ (α * p)) * Nfun m k p 1 g ^ p := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
      ← ENNReal.rpow_mul,
      ENNReal.ofReal_mul (p := (CP : ℝ) ^ p) (Real.rpow_nonneg (NNReal.coe_nonneg CP) _),
      ← ENNReal.ofReal_rpow_of_nonneg (NNReal.coe_nonneg CP) hp0.le, ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg n) hαp.le, ENNReal.ofReal_natCast]
  have hnreal : (n : ℝ) ^ (α * p) ≤ (2 ^ (α * p) * (2 * CU) ^ s + m₀ ^ (-s)) * M ^ s := by
    have hA0 : 0 ≤ 2 ^ (α * p) * (2 * CU) ^ s * M ^ s :=
      mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith) _))
        (Real.rpow_nonneg hM0.le _)
    rcases le_or_gt ((2 * CU * M) ^ (1 / δ)) 1 with hx | hx
    · have hn' : n = 1 := by
        rw [hn]
        have : ⌈(2 * CU * M) ^ (1 / δ)⌉₊ ≤ 1 := Nat.ceil_le.mpr (by exact_mod_cast hx)
        omega
      rw [hn', Nat.cast_one, Real.one_rpow]
      have h1 : 1 ≤ m₀ ^ (-s) * M ^ s := by
        calc (1 : ℝ) = m₀ ^ (-s) * m₀ ^ s := by
              rw [← Real.rpow_add hm₀, neg_add_cancel, Real.rpow_zero]
          _ ≤ m₀ ^ (-s) * M ^ s :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hm₀.le hMm hs0.le)
                (Real.rpow_nonneg hm₀.le _)
      nlinarith
    · have hnle : (n : ℝ) ≤ 2 * (2 * CU * M) ^ (1 / δ) := by
        have hc : (⌈(2 * CU * M) ^ (1 / δ)⌉₊ : ℝ) < (2 * CU * M) ^ (1 / δ) + 1 :=
          Nat.ceil_lt_add_one (by positivity)
        have hnmax : (n : ℝ) = max 1 (⌈(2 * CU * M) ^ (1 / δ)⌉₊ : ℝ) := by
          rw [hn]; push_cast; rfl
        rw [hnmax]
        exact max_le (by linarith) (by linarith)
      have hm0s : 0 ≤ m₀ ^ (-s) * M ^ s :=
        mul_nonneg (Real.rpow_nonneg hm₀.le _) (Real.rpow_nonneg hM0.le _)
      calc (n : ℝ) ^ (α * p) ≤ (2 * (2 * CU * M) ^ (1 / δ)) ^ (α * p) :=
            Real.rpow_le_rpow hn0.le hnle hαp.le
        _ = 2 ^ (α * p) * (2 * CU) ^ s * M ^ s := by
            rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul (by positivity),
              show 1 / δ * (α * p) = s by rw [hs]; field_simp,
              Real.mul_rpow (by positivity) hM0.le]
            ring
        _ ≤ (2 ^ (α * p) * (2 * CU) ^ s + m₀ ^ (-s)) * M ^ s := by nlinarith
  have eL : 2 ^ p * ((L / 2) ^ p * ∑ x ∈ E, (m x : ℝ)) = L ^ p * ∑ x ∈ E, (m x : ℝ) := by
    rw [← mul_assoc, ← Real.mul_rpow (by norm_num) (by linarith),
      show (2 : ℝ) * (L / 2) = L by ring]
  have hCP1 : (CP : ℝ) ^ p ≤ ((CP : ℝ) + 1) ^ p :=
    Real.rpow_le_rpow (NNReal.coe_nonneg CP) (by linarith) hp0.le
  calc ENNReal.ofReal (L ^ p * ∑ x ∈ E, (m x : ℝ))
      = ENNReal.ofReal (2 ^ p) * ENNReal.ofReal ((L / 2) ^ p * ∑ x ∈ E, (m x : ℝ)) := by
        rw [← ENNReal.ofReal_mul (p := 2 ^ p) (by positivity), eL]
    _ ≤ ENNReal.ofReal (2 ^ p) * (ENNReal.ofReal ((CP : ℝ) ^ p * (n : ℝ) ^ (α * p)) *
          Nfun m k p 1 g ^ p) := by
        gcongr
        exact hmain.trans hR.le
    _ = ENNReal.ofReal (2 ^ p * ((CP : ℝ) ^ p * (n : ℝ) ^ (α * p))) * Nfun m k p 1 g ^ p := by
        rw [ENNReal.ofReal_mul (p := 2 ^ p) (by positivity)]
        ring
    _ ≤ ENNReal.ofReal (C * M ^ s) * Nfun m k p 1 g ^ p := by
        apply mul_le_mul_of_nonneg_right _ (zero_le)
        apply ENNReal.ofReal_le_ofReal
        rw [hCdef]
        calc 2 ^ p * ((CP : ℝ) ^ p * (n : ℝ) ^ (α * p))
            ≤ 2 ^ p * (((CP : ℝ) + 1) ^ p *
                ((2 ^ (α * p) * (2 * CU) ^ s + m₀ ^ (-s)) * M ^ s)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hCP1 hnreal (by positivity) (by positivity))
                (by positivity)
          _ = _ := by ring

/-- Level estimate: for `0 ≤ g ≤ L` supported in `F`,
`L^p m({g = L}) ≤ C m(F)^{pα/δ} 𝒩_{p,1}(g)^p`. -/
theorem level_estimate {k : ℕ → V → V → ℝ≥0∞} (hk : IsAveraging m k) {p α δ CU m₀ : ℝ}
    (hp : 1 ≤ p) (hα : 0 < α) (hδ : 0 < δ) (hCU : 0 < CU)
    (hU : ∀ n : ℕ, 1 ≤ n → ∀ x y, k n x y ≤ ENNReal.ofReal (CU * (n : ℝ) ^ (-δ)))
    (hm₀ : 0 < m₀) (hm : ∀ x, m₀ ≤ (m x : ℝ)) (hP : PropP m k p α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : V → ℝ) (F : Finset V) (L : ℝ), 0 < L → (∀ x, 0 ≤ g x) →
      (∀ x, g x ≤ L) → (∀ x, g x ≠ 0 → x ∈ F) →
      ENNReal.ofReal (L ^ p * ∑ x ∈ F.filter (fun x => L ≤ g x), (m x : ℝ)) ≤
        ENNReal.ofReal (C * (∑ x ∈ F, (m x : ℝ)) ^ (p * α / δ)) * Nfun m k p 1 g ^ p := by
  obtain ⟨CP, hCP⟩ := hP
  obtain ⟨C, hC0, hC⟩ := level_estimate_unif hp hα hδ hCU hm₀ hm CP
  exact ⟨C, hC0, hC k hk hU hCP⟩

/-- Dyadic slice between the levels `M/2^{j+1}` and `M/2^j`. -/
noncomputable def dslice (M : ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  max (M / 2 ^ (j + 1)) (min t (M / 2 ^ j)) - M / 2 ^ (j + 1)

theorem lev_succ (M : ℝ) (j : ℕ) : M / 2 ^ j = 2 * (M / 2 ^ (j + 1)) := by
  rw [pow_succ]
  field_simp

theorem dslice_nonneg (M : ℝ) (j : ℕ) (t : ℝ) : 0 ≤ dslice M j t := by
  unfold dslice
  linarith [le_max_left (M / 2 ^ (j + 1)) (min t (M / 2 ^ j))]

theorem dslice_le {M : ℝ} (hM : 0 ≤ M) (j : ℕ) (t : ℝ) : dslice M j t ≤ M / 2 ^ (j + 1) := by
  unfold dslice
  have h := lev_succ M j
  have h0 : 0 ≤ M / 2 ^ (j + 1) := by positivity
  have : max (M / 2 ^ (j + 1)) (min t (M / 2 ^ j)) ≤ M / 2 ^ j :=
    max_le (by linarith) (min_le_right _ _)
  linarith

theorem dslice_eq_top {M : ℝ} (hM : 0 ≤ M) (j : ℕ) {t : ℝ} (ht : M / 2 ^ j ≤ t) :
    dslice M j t = M / 2 ^ (j + 1) := by
  unfold dslice
  have h := lev_succ M j
  have h0 : 0 ≤ M / 2 ^ (j + 1) := by positivity
  rw [min_eq_right ht, max_eq_right (by linarith)]
  linarith

theorem lt_of_dslice_ne_zero {M : ℝ} (j : ℕ) {t : ℝ} (ht : dslice M j t ≠ 0) :
    M / 2 ^ (j + 1) < t := by
  by_contra h
  push_neg at h
  apply ht
  unfold dslice
  rw [max_eq_left ((min_le_left _ _).trans h)]
  ring

theorem dslice_mono (M : ℝ) (j : ℕ) {a b : ℝ} (hab : a ≤ b) : dslice M j a ≤ dslice M j b := by
  unfold dslice
  have : min a (M / 2 ^ j) ≤ min b (M / 2 ^ j) := min_le_min_right _ hab
  linarith [max_le_max_left (M / 2 ^ (j + 1)) this]

/-- Telescoping: `∑_{j<N} slice_j(t) = clamp(t, M/2^N, M) - M/2^N`. -/
theorem sum_dslice {M : ℝ} (hM : 0 ≤ M) (t : ℝ) (N : ℕ) :
    ∑ j ∈ Finset.range N, dslice M j t = max (M / 2 ^ N) (min t M) - M / 2 ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    unfold dslice
    have h := lev_succ M N
    have h0 : 0 ≤ M / 2 ^ (N + 1) := by positivity
    have hle : M / 2 ^ N ≤ M := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := N)]
    simp only [max_def, min_def]
    split_ifs <;> linarith

/-- `(H_p)` pointwise: `∑_j |slice_j(a) - slice_j(b)|^p ≤ |a - b|^p` for `p ≥ 1`. -/
theorem tsum_dslice_le {M : ℝ} (hM : 0 ≤ M) {p : ℝ} (hp : 1 ≤ p) (a b : ℝ) :
    ∑' j, ENNReal.ofReal |dslice M j a - dslice M j b| ^ p ≤ ENNReal.ofReal |a - b| ^ p := by
  have hp0 : 0 < p := by linarith
  wlog hab : a ≤ b generalizing a b
  · have := this b a (le_of_not_ge hab)
    rwa [show (fun j => ENNReal.ofReal |dslice M j b - dslice M j a| ^ p) =
      fun j => ENNReal.ofReal |dslice M j a - dslice M j b| ^ p by
        funext j; rw [abs_sub_comm], abs_sub_comm] at this
  have hd : ∀ j, |dslice M j a - dslice M j b| = dslice M j b - dslice M j a := fun j => by
    rw [abs_sub_comm, abs_of_nonneg (by linarith [dslice_mono M j hab])]
  have hclampL : ∀ c lo : ℝ, max lo (min b c) - max lo (min a c) ≤ b - a := by
    intro c lo
    have h1 : min b c - min a c ≤ b - a := by
      simp only [min_def]; split_ifs <;> linarith
    have h2 : max lo (min b c) - max lo (min a c) ≤ min b c - min a c := by
      simp only [max_def]; split_ifs <;> linarith [min_le_min_right c hab]
    linarith
  have hdle : ∀ j, dslice M j b - dslice M j a ≤ b - a := fun j => by
    unfold dslice
    linarith [hclampL (M / 2 ^ j) (M / 2 ^ (j + 1))]
  have hsum : ∑' j, ENNReal.ofReal (dslice M j b - dslice M j a) ≤ ENNReal.ofReal (b - a) := by
    refine ENNReal.tsum_le_of_sum_range_le fun N => ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => by linarith [dslice_mono M j hab]),
      Finset.sum_sub_distrib, sum_dslice hM, sum_dslice hM]
    apply ENNReal.ofReal_le_ofReal
    linarith [hclampL M (M / 2 ^ N)]
  have hpt : ∀ j, ENNReal.ofReal |dslice M j a - dslice M j b| ^ p ≤
      ENNReal.ofReal ((b - a) ^ (p - 1)) * ENNReal.ofReal (dslice M j b - dslice M j a) := by
    intro j
    have hΔ0 : 0 ≤ dslice M j b - dslice M j a := by linarith [dslice_mono M j hab]
    rw [hd, ENNReal.ofReal_rpow_of_nonneg hΔ0 hp0.le,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (by linarith) _)]
    apply ENNReal.ofReal_le_ofReal
    calc (dslice M j b - dslice M j a) ^ p
        = (dslice M j b - dslice M j a) ^ (p - 1) * (dslice M j b - dslice M j a) := by
          rw [← Real.rpow_add_one' hΔ0 (by linarith), sub_add_cancel]
      _ ≤ (b - a) ^ (p - 1) * (dslice M j b - dslice M j a) :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hΔ0 (hdle j) (by linarith)) hΔ0
  calc ∑' j, ENNReal.ofReal |dslice M j a - dslice M j b| ^ p
      ≤ ∑' j, ENNReal.ofReal ((b - a) ^ (p - 1)) *
          ENNReal.ofReal (dslice M j b - dslice M j a) := ENNReal.tsum_le_tsum hpt
    _ = ENNReal.ofReal ((b - a) ^ (p - 1)) *
          ∑' j, ENNReal.ofReal (dslice M j b - dslice M j a) := ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal ((b - a) ^ (p - 1)) * ENNReal.ofReal (b - a) := by gcongr
    _ = ENNReal.ofReal |a - b| ^ p := by
        rw [abs_sub_comm, abs_of_nonneg (by linarith),
          ← ENNReal.ofReal_mul (Real.rpow_nonneg (by linarith) _),
          ENNReal.ofReal_rpow_of_nonneg (by linarith) hp0.le, ← Real.rpow_add_one' (by linarith)
            (by linarith), sub_add_cancel]

/-- `(H_p)` for `𝒩_{p,n}`: `∑_j 𝒩_{p,n}(slice_j ∘ f)^p ≤ 𝒩_{p,n}(f)^p`. -/
theorem tsum_Nfun_dslice_le (k : ℕ → V → V → ℝ≥0∞) {M : ℝ} (hM : 0 ≤ M) {p : ℝ} (hp : 1 ≤ p)
    (n : ℕ) (f : V → ℝ) :
    ∑' j, Nfun m k p n (fun x => dslice M j (f x)) ^ p ≤ Nfun m k p n f ^ p := by
  have hp0 : 0 < p := by linarith
  have hpow : ∀ g : V → ℝ, Nfun m k p n g ^ p = ∑' x, ∑' y, ENNReal.ofReal |g x - g y| ^ p *
      (k n x y * (m x : ℝ≥0∞) * (m y : ℝ≥0∞)) := fun g => by
    rw [Nfun, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
  simp_rw [hpow]
  rw [ENNReal.tsum_comm]
  refine ENNReal.tsum_le_tsum fun x => ?_
  rw [ENNReal.tsum_comm]
  refine ENNReal.tsum_le_tsum fun y => ?_
  rw [ENNReal.tsum_mul_right]
  exact mul_le_mul_of_nonneg_right (tsum_dslice_le hM hp (f x) (f y)) (zero_le)


/-- [T2] `thm:abstract-GN` with `θ = 1` (Sobolev inequality) for finitely supported functions:
under `P(p,α)`, ultracontractivity `k_n ≤ C_U n^{-δ}`, `inf m > 0` and `pα < δ`,
`‖f‖_q ≤ C 𝒩_{p,1}(f)` with `1/q = 1/p - α/δ`. Proof by dyadic slicing. -/
theorem sobolev_unif {p α δ CU m₀ : ℝ}
    (hp : 1 ≤ p) (hα : 0 < α) (hpαδ : p * α < δ) (hCU : 0 < CU)
    (hm₀ : 0 < m₀) (hm : ∀ x, m₀ ≤ (m x : ℝ)) (CP : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ k : ℕ → V → V → ℝ≥0∞, IsAveraging m k →
      (∀ n : ℕ, 1 ≤ n → ∀ x y, k n x y ≤ ENNReal.ofReal (CU * (n : ℝ) ^ (-δ))) →
      (∀ f : V → ℝ, MemEllp m p f → ∀ r : ℕ, 1 ≤ r →
        Nfun m k p r f ≤ CP * (r : ℝ≥0∞) ^ α * Nfun m k p 1 f) →
      ∀ f : V → ℝ, (Function.support f).Finite →
      ellpNorm m (p * δ / (δ - p * α)) f ≤ C * Nfun m k p 1 f := by
  have hp0 : 0 < p := by linarith
  have hδ : 0 < δ := lt_of_le_of_lt (mul_pos hp0 hα).le hpαδ
  obtain ⟨C₀, hC₀0, hlev⟩ := level_estimate_unif hp hα hδ hCU hm₀ hm CP
  set C₁ := C₀ + 1 with hC₁
  have hC₁0 : 0 < C₁ := by linarith
  set s := p * α / δ with hs
  have hs0 : 0 < s := by positivity
  have hs1 : s < 1 := (div_lt_one hδ).mpr hpαδ
  have hδpα : 0 < δ - p * α := by linarith
  set q := p * δ / (δ - p * α) with hq
  have hq0 : 0 < q := by positivity
  have h1s : q * (1 - s) = p := by
    rw [hq, hs]
    field_simp
  have hqs : q * s + p = q := by linarith [h1s]
  have h1s0 : 0 < 1 - s := by linarith
  set D : ℝ≥0∞ := ENNReal.ofReal (2 ^ q * C₁) ^ (1 / (1 - s)) with hD
  set Cf : ℝ≥0∞ := (ENNReal.ofReal (2 ^ q) * D) ^ (1 / q) with hCf
  have hDt : D ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  have hCft : Cf ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hDt)
  have hCf0 : Cf ≠ 0 := by
    rw [hCf]
    refine (ENNReal.rpow_pos (ENNReal.mul_pos ?_ ?_) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      hDt)).ne'
    · simpa using (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) q)
    · rw [hD]
      exact (ENNReal.rpow_pos (by simpa using mul_pos (Real.rpow_pos_of_pos
        (by norm_num : (0 : ℝ) < 2) q) hC₁0) ENNReal.ofReal_ne_top).ne'
  refine ⟨Cf.toNNReal, fun k hk hU hCP f hf => ?_⟩
  rw [ENNReal.coe_toNNReal hCft]
  -- reduce to `g = |f|`
  set g : V → ℝ := fun x => |f x| with hgdef
  have hg0 : ∀ x, 0 ≤ g x := fun x => abs_nonneg _
  have hgf : ellpNorm m q f = ellpNorm m q g := by
    unfold ellpNorm
    simp only [hgdef, abs_abs]
  have hNg : Nfun m k p 1 g ≤ Nfun m k p 1 f := by
    have h := Nfun_comp_le (m := m) k (p := p) hp0 lipschitzWith_one_norm 1 f
    have e : (fun x : ℝ => ‖x‖) ∘ f = g := by
      funext x
      simp [hgdef, Real.norm_eq_abs]
    rw [e, ENNReal.coe_one, one_mul] at h
    exact h
  rw [hgf]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hNg (zero_le))
  have hgfin : (Function.support g).Finite := by
    have : Function.support g = Function.support f := by
      ext x
      simp [hgdef]
    rw [this]
    exact hf
  set Fs := hgfin.toFinset with hFs
  have hmemFs : ∀ x, x ∈ Fs ↔ g x ≠ 0 := fun x => by
    rw [hFs, Set.Finite.mem_toFinset, Function.mem_support]
  set N := Nfun m k p 1 g with hN
  by_cases hNtop : N = ⊤
  · rw [hNtop, ENNReal.mul_top hCf0]
    exact le_top
  -- levels
  set Mx : ℝ := 1 + ∑ x ∈ Fs, g x with hMx
  have hMx0 : 0 < Mx := by
    have := Finset.sum_nonneg (fun x (_ : x ∈ Fs) => hg0 x)
    linarith
  have hgM : ∀ x, g x < Mx := by
    intro x
    by_cases hx : x ∈ Fs
    · have := Finset.single_le_sum (fun y (_ : y ∈ Fs) => hg0 y) hx
      linarith
    · have : g x = 0 := by
        by_contra h
        exact hx ((hmemFs x).mpr h)
      linarith
  set ℓ : ℕ → ℝ := fun j => Mx / 2 ^ j with hℓ
  have hℓ0 : ∀ j, 0 < ℓ j := fun j => by positivity
  have hℓs : ∀ j, ℓ j = 2 * ℓ (j + 1) := fun j => lev_succ Mx j
  set b : ℕ → ℝ := fun j => ∑ x ∈ Fs.filter (fun x => ℓ j ≤ g x), (m x : ℝ) with hb
  have hb0 : ∀ j, 0 ≤ b j := fun j => Finset.sum_nonneg fun x _ => by positivity
  set B : ℝ := ∑ x ∈ Fs, (m x : ℝ) with hB
  have hbB : ∀ j, b j ≤ B := fun j =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun x _ _ => by positivity
  set G : ℕ → V → ℝ := fun j x => dslice Mx j (g x) with hG
  -- per-slice estimate
  have hslice : ∀ j, ENNReal.ofReal (ℓ (j + 1) ^ p * b j) ≤
      ENNReal.ofReal (C₁ * b (j + 1) ^ s) * Nfun m k p 1 (G j) ^ p := by
    intro j
    set Fj := Fs.filter (fun x => ℓ (j + 1) < g x) with hFj
    have h := hlev k hk hU hCP (G j) Fj (ℓ (j + 1)) (hℓ0 _) (fun x => dslice_nonneg _ _ _)
      (fun x => dslice_le hMx0.le j _) (fun x hx => by
        have h1 := lt_of_dslice_ne_zero j hx
        refine Finset.mem_filter.mpr ⟨(hmemFs x).mpr ?_, h1⟩
        have := hℓ0 (j + 1)
        exact (lt_trans this h1).ne')
    have hsub1 : b j ≤ ∑ x ∈ Fj.filter (fun x => ℓ (j + 1) ≤ G j x), (m x : ℝ) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ => by positivity
      intro x hx
      obtain ⟨hxF, hxl⟩ := Finset.mem_filter.mp hx
      have hlt : ℓ (j + 1) < g x := by
        have := hℓs j
        have := hℓ0 (j + 1)
        linarith
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hxF, hlt⟩, ?_⟩
      rw [hG]
      exact (dslice_eq_top hMx0.le j hxl).ge
    have hsub2 : ∑ x ∈ Fj, (m x : ℝ) ≤ b (j + 1) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ => by positivity
      intro x hx
      obtain ⟨hxF, hxl⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hxF, hxl.le⟩
    calc ENNReal.ofReal (ℓ (j + 1) ^ p * b j)
        ≤ ENNReal.ofReal (ℓ (j + 1) ^ p *
            ∑ x ∈ Fj.filter (fun x => ℓ (j + 1) ≤ G j x), (m x : ℝ)) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hsub1
            (Real.rpow_nonneg (hℓ0 _).le _))
      _ ≤ ENNReal.ofReal (C₀ * (∑ x ∈ Fj, (m x : ℝ)) ^ (p * α / δ)) *
            Nfun m k p 1 (G j) ^ p := h
      _ ≤ ENNReal.ofReal (C₁ * b (j + 1) ^ s) * Nfun m k p 1 (G j) ^ p := by
          apply mul_le_mul_of_nonneg_right _ (zero_le)
          apply ENNReal.ofReal_le_ofReal
          rw [← hs]
          exact mul_le_mul (by linarith) (Real.rpow_le_rpow (Finset.sum_nonneg fun x _ =>
            by positivity) hsub2 hs0.le) (Real.rpow_nonneg (Finset.sum_nonneg fun x _ =>
              by positivity) _) hC₁0.le
  set t : ℕ → ℝ := fun j => ℓ j ^ q * b j with ht
  have ht0 : ∀ j, 0 ≤ t j := fun j => mul_nonneg (Real.rpow_nonneg (hℓ0 j).le _) (hb0 j)
  set T : ℝ≥0∞ := ∑' j, ENNReal.ofReal (t j) with hT
  -- step: `2^{-q} t_j ≤ C₁ t_{j+1}^s 𝒩(G_j)^p`
  have hstep : ∀ j, ENNReal.ofReal (2 ^ (-q) * t j) ≤
      ENNReal.ofReal C₁ * T ^ s * Nfun m k p 1 (G j) ^ p := by
    intro j
    have hl := hℓ0 (j + 1)
    have e1 : 2 ^ (-q) * t j = ℓ (j + 1) ^ (q * s) * (ℓ (j + 1) ^ p * b j) := by
      simp only [ht]
      rw [hℓs j, Real.mul_rpow (by norm_num) hl.le, ← mul_assoc, ← mul_assoc,
        ← Real.rpow_add (by norm_num), neg_add_cancel, Real.rpow_zero, one_mul,
        ← mul_assoc (ℓ (j + 1) ^ (q * s)), ← Real.rpow_add hl, hqs]
    have e2 : C₁ * ℓ (j + 1) ^ (q * s) * b (j + 1) ^ s = C₁ * t (j + 1) ^ s := by
      simp only [ht]
      rw [Real.mul_rpow (Real.rpow_nonneg hl.le _) (hb0 _), ← Real.rpow_mul hl.le]
      ring
    have hT1 : ENNReal.ofReal (t (j + 1)) ≤ T := ENNReal.le_tsum (f := fun j => ENNReal.ofReal (t j)) (j + 1)
    calc ENNReal.ofReal (2 ^ (-q) * t j)
        = ENNReal.ofReal (ℓ (j + 1) ^ (q * s)) * ENNReal.ofReal (ℓ (j + 1) ^ p * b j) := by
          rw [e1, ENNReal.ofReal_mul (Real.rpow_nonneg hl.le _)]
      _ ≤ ENNReal.ofReal (ℓ (j + 1) ^ (q * s)) *
            (ENNReal.ofReal (C₁ * b (j + 1) ^ s) * Nfun m k p 1 (G j) ^ p) := by
          gcongr
          exact hslice j
      _ = ENNReal.ofReal (C₁ * t (j + 1) ^ s) * Nfun m k p 1 (G j) ^ p := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hl.le _), ← e2]
          congr 2
          ring
      _ = ENNReal.ofReal C₁ * ENNReal.ofReal (t (j + 1)) ^ s * Nfun m k p 1 (G j) ^ p := by
          rw [ENNReal.ofReal_mul hC₁0.le, ENNReal.ofReal_rpow_of_nonneg (ht0 _) hs0.le]
      _ ≤ ENNReal.ofReal C₁ * T ^ s * Nfun m k p 1 (G j) ^ p := by
          gcongr
  -- summed inequality
  have hsum : ENNReal.ofReal (2 ^ (-q)) * T ≤ ENNReal.ofReal C₁ * T ^ s * N ^ p := by
    calc ENNReal.ofReal (2 ^ (-q)) * T = ∑' j, ENNReal.ofReal (2 ^ (-q) * t j) := by
          rw [hT, ← ENNReal.tsum_mul_left]
          refine tsum_congr fun j => ?_
          rw [ENNReal.ofReal_mul (p := 2 ^ (-q)) (by positivity)]
      _ ≤ ∑' j, ENNReal.ofReal C₁ * T ^ s * Nfun m k p 1 (G j) ^ p :=
          ENNReal.tsum_le_tsum hstep
      _ = ENNReal.ofReal C₁ * T ^ s * ∑' j, Nfun m k p 1 (G j) ^ p := ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal C₁ * T ^ s * N ^ p := by
          gcongr
          exact tsum_Nfun_dslice_le k hMx0.le hp 1 g
  -- `T < ∞`
  have hr1 : ENNReal.ofReal (2 ^ (-q)) < 1 := by
    rw [ENNReal.ofReal_lt_one]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hTt : T ≠ ⊤ := by
    have hle : ∀ j, ENNReal.ofReal (t j) ≤
        ENNReal.ofReal (Mx ^ q * B) * ENNReal.ofReal (2 ^ (-q)) ^ j := by
      intro j
      rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have e : ℓ j ^ q = Mx ^ q * (2 ^ (-q)) ^ j := by
        simp only [hℓ]
        rw [Real.div_rpow hMx0.le (by positivity), ← Real.rpow_natCast, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num), div_eq_mul_inv,
          ← Real.rpow_neg (by norm_num)]
        ring_nf
      simp only [ht]
      rw [e]
      calc Mx ^ q * (2 ^ (-q)) ^ j * b j ≤ Mx ^ q * (2 ^ (-q)) ^ j * B :=
            mul_le_mul_of_nonneg_left (hbB j) (by positivity)
        _ = Mx ^ q * B * (2 ^ (-q)) ^ j := by ring
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hle)
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hr1).ne')
  -- layer cake: `‖g‖_q^q ≤ 2^q T`
  have hlayer : ellpNorm m q g ^ q ≤ ENNReal.ofReal (2 ^ q) * T := by
    rw [ellpNorm, ← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
    rw [tsum_eq_sum (s := Fs) (fun x hx => by
      have : g x = 0 := by
        by_contra h
        exact hx ((hmemFs x).mpr h)
      simp [this, ENNReal.zero_rpow_of_pos hq0])]
    have hTx : T = ∑ x ∈ Fs, ∑' j, (if ℓ j ≤ g x then ENNReal.ofReal (ℓ j ^ q) * (m x : ℝ≥0∞)
        else 0) := by
      rw [hT, ← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
      refine tsum_congr fun j => ?_
      simp only [ht, hb]
      rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun x _ =>
        mul_nonneg (Real.rpow_nonneg (hℓ0 j).le _) (by positivity)), Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs
      · rw [ENNReal.ofReal_mul (Real.rpow_nonneg (hℓ0 j).le _), ENNReal.ofReal_coe_nnreal]
      · rfl
    rw [hTx, Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx => ?_
    have hgx : 0 < g x := lt_of_le_of_ne (hg0 x) (Ne.symm ((hmemFs x).mp hx))
    have hex : ∃ j, ℓ j ≤ g x := by
      obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (Mx / g x) (by norm_num : (1 : ℝ) < 2)
      refine ⟨j, ?_⟩
      simp only [hℓ]
      rw [div_le_iff₀ (by positivity)]
      rw [div_lt_iff₀ hgx] at hj
      linarith
    set j₀ := Nat.find hex with hj₀
    have hj₀spec : ℓ j₀ ≤ g x := Nat.find_spec hex
    have hj₀pos : j₀ ≠ 0 := by
      intro h0
      rw [h0] at hj₀spec
      simp only [hℓ, pow_zero, div_one] at hj₀spec
      linarith [hgM x]
    obtain ⟨i, hi⟩ : ∃ i, j₀ = i + 1 := ⟨j₀ - 1, by omega⟩
    have hlt : g x < ℓ i := by
      have := Nat.find_min hex (show i < j₀ by omega)
      push_neg at this
      exact this
    have hlt' : g x < 2 * ℓ j₀ := by
      rw [hi]
      have := hℓs i
      linarith
    calc ENNReal.ofReal |g x| ^ q * (m x : ℝ≥0∞)
        ≤ ENNReal.ofReal ((2 * ℓ j₀) ^ q) * (m x : ℝ≥0∞) := by
          gcongr
          rw [abs_of_nonneg (hg0 x), ENNReal.ofReal_rpow_of_nonneg (hg0 x) hq0.le]
          exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (hg0 x) hlt'.le hq0.le)
      _ = ENNReal.ofReal (2 ^ q) * (ENNReal.ofReal (ℓ j₀ ^ q) * (m x : ℝ≥0∞)) := by
          rw [Real.mul_rpow (by norm_num) (hℓ0 _).le, ENNReal.ofReal_mul (by positivity), mul_assoc]
      _ ≤ ENNReal.ofReal (2 ^ q) * ∑' j, (if ℓ j ≤ g x then
            ENNReal.ofReal (ℓ j ^ q) * (m x : ℝ≥0∞) else 0) := by
          gcongr
          refine le_trans (le_of_eq ?_) (ENNReal.le_tsum (f := fun j => if ℓ j ≤ g x then
            ENNReal.ofReal (ℓ j ^ q) * (m x : ℝ≥0∞) else 0) j₀)
          simp only [if_pos hj₀spec]
  -- conclusion
  by_cases hT0 : T = 0
  · have h0 : ellpNorm m q g ^ q = 0 := by
      have := hlayer
      rw [hT0, mul_zero] at this
      exact le_antisymm this (zero_le)
    have : ellpNorm m q g = 0 := by
      rcases (ENNReal.rpow_eq_zero_iff).mp h0 with ⟨h, _⟩ | ⟨_, h⟩
      · exact h
      · linarith
    rw [this]
    exact zero_le
  have hTs0 : T ^ s ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hT0) hTt).ne'
  have hTst : T ^ s ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hs0.le hTt
  have hTsplit : T = T ^ s * T ^ (1 - s) := by
    rw [← ENNReal.rpow_add _ _ hT0 hTt, add_sub_cancel, ENNReal.rpow_one]
  have h1 : T ^ (1 - s) ≤ ENNReal.ofReal (2 ^ q * C₁) * N ^ p := by
    have h := hsum
    rw [hTsplit] at h
    have h' : T ^ s * (ENNReal.ofReal (2 ^ (-q)) * T ^ (1 - s)) ≤
        T ^ s * (ENNReal.ofReal C₁ * N ^ p) := by
      calc T ^ s * (ENNReal.ofReal (2 ^ (-q)) * T ^ (1 - s))
          = ENNReal.ofReal (2 ^ (-q)) * (T ^ s * T ^ (1 - s)) := by ring
        _ ≤ ENNReal.ofReal C₁ * (T ^ s * T ^ (1 - s)) ^ s * N ^ p := h
        _ = T ^ s * (ENNReal.ofReal C₁ * N ^ p) := by rw [← hTsplit]; ring
    have h2 := (ENNReal.mul_le_mul_iff_right hTs0 hTst).mp h'
    have e : ENNReal.ofReal (2 ^ q) * ENNReal.ofReal (2 ^ (-q)) = 1 := by
      rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add (by norm_num), add_neg_cancel,
        Real.rpow_zero, ENNReal.ofReal_one]
    calc T ^ (1 - s) = ENNReal.ofReal (2 ^ q) * (ENNReal.ofReal (2 ^ (-q)) * T ^ (1 - s)) := by
          rw [← mul_assoc, e, one_mul]
      _ ≤ ENNReal.ofReal (2 ^ q) * (ENNReal.ofReal C₁ * N ^ p) := by gcongr
      _ = ENNReal.ofReal (2 ^ q * C₁) * N ^ p := by
          rw [ENNReal.ofReal_mul (by positivity)]
          ring
  have h2 : T ≤ D * N ^ q := by
    have hinv : 0 ≤ 1 / (1 - s) := by positivity
    calc T = (T ^ (1 - s)) ^ (1 / (1 - s)) := by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel h1s0.ne', ENNReal.rpow_one]
      _ ≤ (ENNReal.ofReal (2 ^ q * C₁) * N ^ p) ^ (1 / (1 - s)) := ENNReal.rpow_le_rpow h1 hinv
      _ = D * N ^ q := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hinv, ← ENNReal.rpow_mul, hD]
          congr 2
          rw [← h1s]
          field_simp
  have h3 : ellpNorm m q g ^ q ≤ (ENNReal.ofReal (2 ^ q) * D) * N ^ q :=
    hlayer.trans (by rw [mul_assoc]; gcongr)
  calc ellpNorm m q g = (ellpNorm m q g ^ q) ^ (1 / q) := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one]
    _ ≤ ((ENNReal.ofReal (2 ^ q) * D) * N ^ q) ^ (1 / q) :=
        ENNReal.rpow_le_rpow h3 (by positivity)
    _ = Cf * N := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          mul_one_div_cancel hq0.ne', ENNReal.rpow_one, hCf]


/-- [T2] `thm:abstract-GN` with `θ = 1` (Sobolev inequality) for finitely supported functions:
under `P(p,α)`, ultracontractivity `k_n ≤ C_U n^{-δ}`, `inf m > 0` and `pα < δ`,
`‖f‖_q ≤ C 𝒩_{p,1}(f)` with `1/q = 1/p - α/δ`. Proof by dyadic slicing. -/
theorem sobolev_of_P_fin {k : ℕ → V → V → ℝ≥0∞} (hk : IsAveraging m k) {p α δ CU m₀ : ℝ}
    (hp : 1 ≤ p) (hα : 0 < α) (hpαδ : p * α < δ) (hCU : 0 < CU)
    (hU : ∀ n : ℕ, 1 ≤ n → ∀ x y, k n x y ≤ ENNReal.ofReal (CU * (n : ℝ) ^ (-δ)))
    (hm₀ : 0 < m₀) (hm : ∀ x, m₀ ≤ (m x : ℝ)) (hP : PropP m k p α) :
    ∃ C : ℝ≥0, ∀ f : V → ℝ, (Function.support f).Finite →
      ellpNorm m (p * δ / (δ - p * α)) f ≤ C * Nfun m k p 1 f := by
  obtain ⟨CP, hCP⟩ := hP
  obtain ⟨C, hC⟩ := sobolev_unif hp hα hpαδ hCU hm₀ hm CP
  exact ⟨C, hC k hk hU hCP⟩

/-- Hölder interpolation of `ℓ^p` norms: `‖f‖_a ≤ ‖f‖_q^θ ‖f‖_b^{1-θ}` if `1/a = θ/q + (1-θ)/b`. -/
theorem ellpNorm_interp {a b q θ : ℝ} (ha : 0 < a) (hb : 0 < b) (hq : 0 < q) (hθ0 : 0 < θ)
    (hθ1 : θ < 1) (hrel : 1 / a = θ / q + (1 - θ) / b) (f : V → ℝ) :
    ellpNorm m a f ≤ ellpNorm m q f ^ θ * ellpNorm m b f ^ (1 - θ) := by
  have h1θ : 0 < 1 - θ := by linarith
  have hrel' : a * θ / q + a * (1 - θ) / b = 1 := by
    have : a * (θ / q + (1 - θ) / b) = 1 := by rw [← hrel]; field_simp
    calc a * θ / q + a * (1 - θ) / b = a * (θ / q + (1 - θ) / b) := by ring
      _ = 1 := this
  set u := q / (a * θ) with hu
  set v := b / (a * (1 - θ)) with hv
  have hu0 : 0 < u := by positivity
  have hv0 : 0 < v := by positivity
  have huv : u⁻¹ + v⁻¹ = 1 := by
    rw [hu, hv, inv_div, inv_div]
    linarith [hrel']
  have hH : u.HolderConjugate v := ⟨by rw [inv_one]; exact huv, hu0, hv0⟩
  set F : V → ℝ≥0∞ := fun x => ENNReal.ofReal |f x| with hF
  set X : V → ℝ≥0∞ := fun x => F x ^ (a * θ) * (m x : ℝ≥0∞) ^ (a * θ / q) with hX
  set Y : V → ℝ≥0∞ := fun x => F x ^ (a * (1 - θ)) * (m x : ℝ≥0∞) ^ (a * (1 - θ) / b) with hY
  have hXY : ∀ x, F x ^ a * (m x : ℝ≥0∞) = X x * Y x := by
    intro x
    simp only [hX, hY]
    have e1 : F x ^ a = F x ^ (a * θ) * F x ^ (a * (1 - θ)) := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity)]
      congr 1
      ring
    have e2 : (m x : ℝ≥0∞) = (m x : ℝ≥0∞) ^ (a * θ / q) * (m x : ℝ≥0∞) ^ (a * (1 - θ) / b) := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity), hrel',
        ENNReal.rpow_one]
    rw [e1]
    conv_lhs => rw [e2]
    ring
  have eu1 : a * θ * u = q := by rw [hu]; field_simp
  have eu2 : a * θ / q * u = 1 := by rw [hu]; field_simp
  have ev1 : a * (1 - θ) * v = b := by rw [hv]; field_simp
  have ev2 : a * (1 - θ) / b * v = 1 := by rw [hv]; field_simp
  have hXu : ∀ x, X x ^ u = F x ^ q * (m x : ℝ≥0∞) := by
    intro x
    simp only [hX]
    rw [ENNReal.mul_rpow_of_nonneg _ _ hu0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, eu1, eu2,
      ENNReal.rpow_one]
  have hYv : ∀ x, Y x ^ v = F x ^ b * (m x : ℝ≥0∞) := by
    intro x
    simp only [hY]
    rw [ENNReal.mul_rpow_of_nonneg _ _ hv0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ev1, ev2,
      ENNReal.rpow_one]
  have e3 : 1 / u = 1 / q * θ * a := by rw [hu]; field_simp
  have e4 : 1 / v = 1 / b * (1 - θ) * a := by rw [hv]; field_simp
  have hhold := tsum_mul_le_Lp_mul_Lq X Y hH
  simp_rw [hXu, hYv, ← hXY] at hhold
  have hS : ∑' x, F x ^ a * (m x : ℝ≥0∞) ≤ (ellpNorm m q f ^ θ * ellpNorm m b f ^ (1 - θ)) ^ a := by
    refine hhold.trans (le_of_eq ?_)
    rw [e3, e4, ENNReal.rpow_mul, ENNReal.rpow_mul, ENNReal.rpow_mul, ENNReal.rpow_mul,
      ← ENNReal.mul_rpow_of_nonneg _ _ ha.le]
    rfl
  calc ellpNorm m a f = (∑' x, F x ^ a * (m x : ℝ≥0∞)) ^ (1 / a) := rfl
    _ ≤ ((ellpNorm m q f ^ θ * ellpNorm m b f ^ (1 - θ)) ^ a) ^ (1 / a) :=
        ENNReal.rpow_le_rpow hS (by positivity)
    _ = _ := by rw [← ENNReal.rpow_mul, mul_one_div_cancel ha.ne', ENNReal.rpow_one]

/-- [T2] `thm:abstract-GN` for `0 < θ < 1`, `pα < δ`, finite `b`, finitely supported `f`:
`‖f‖_a ≤ C ‖f‖_b^{1-θ} 𝒩_{p,1}(f)^θ` when `1/a = θ(1/p - α/δ) + (1-θ)/b`. -/
theorem gn_of_P_fin {k : ℕ → V → V → ℝ≥0∞} (hk : IsAveraging m k) {p α δ CU m₀ a b θ : ℝ}
    (hp : 1 ≤ p) (hα : 0 < α) (hpαδ : p * α < δ) (hCU : 0 < CU)
    (hU : ∀ n : ℕ, 1 ≤ n → ∀ x y, k n x y ≤ ENNReal.ofReal (CU * (n : ℝ) ^ (-δ)))
    (hm₀ : 0 < m₀) (hm : ∀ x, m₀ ≤ (m x : ℝ)) (hP : PropP m k p α)
    (ha : 0 < a) (hb : 0 < b) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hrel : 1 / a = θ * (1 / p - α / δ) + (1 - θ) / b) :
    ∃ C : ℝ≥0, ∀ f : V → ℝ, (Function.support f).Finite →
      ellpNorm m a f ≤ C * ellpNorm m b f ^ (1 - θ) * Nfun m k p 1 f ^ θ := by
  obtain ⟨C, hC⟩ := sobolev_of_P_fin hk hp hα hpαδ hCU hU hm₀ hm hP
  have hp0 : 0 < p := by linarith
  have hδ : 0 < δ := lt_of_le_of_lt (mul_pos hp0 hα).le hpαδ
  have hδpα : 0 < δ - p * α := by linarith
  set q := p * δ / (δ - p * α) with hq
  have hq0 : 0 < q := by positivity
  have hq1 : θ / q = θ * (1 / p - α / δ) := by
    rw [hq]
    field_simp
  refine ⟨C ^ θ, fun f hf => ?_⟩
  have hi := ellpNorm_interp (m := m) ha hb hq0 hθ0 hθ1 (by rw [hq1]; exact hrel) f
  calc ellpNorm m a f ≤ ellpNorm m q f ^ θ * ellpNorm m b f ^ (1 - θ) := hi
    _ ≤ ((C : ℝ≥0∞) * Nfun m k p 1 f) ^ θ * ellpNorm m b f ^ (1 - θ) := by
        gcongr
        exact hC f hf
    _ = ((C ^ θ : ℝ≥0) : ℝ≥0∞) * ellpNorm m b f ^ (1 - θ) * Nfun m k p 1 f ^ θ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hθ0.le, ENNReal.coe_rpow_of_nonneg _ hθ0.le]
        ring


/-- Under `(WM_{p,α})`, the rescaled kernels `n ↦ k_{sn}` satisfy `P(p,α)` uniformly in `s`. -/
theorem propP_rescale_of_WM {k : ℕ → V → V → ℝ≥0∞} {p α : ℝ} (hα : 0 ≤ α) {CW : ℝ≥0}
    (hW : ∀ f : V → ℝ, MemEllp m p f → ∀ r s : ℕ, 1 ≤ s → s ≤ r →
      (s : ℝ≥0∞) ^ α * Nfun m k p r f ≤ CW * (r : ℝ≥0∞) ^ α * Nfun m k p s f)
    (s : ℕ) (hs : 1 ≤ s) :
    ∀ f : V → ℝ, MemEllp m p f → ∀ r : ℕ, 1 ≤ r →
      Nfun m (fun n => k (s * n)) p r f ≤ CW * (r : ℝ≥0∞) ^ α * Nfun m (fun n => k (s * n)) p 1 f := by
  intro f hf r hr
  have h := hW f hf (s * r) s hs (Nat.le_mul_of_pos_right s hr)
  have hs0 : (s : ℝ≥0∞) ^ α ≠ 0 :=
    (ENNReal.rpow_pos (Nat.cast_pos.mpr (by omega)) (ENNReal.natCast_ne_top s)).ne'
  have hst : (s : ℝ≥0∞) ^ α ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hα (ENNReal.natCast_ne_top s)
  have e1 : Nfun m (fun n => k (s * n)) p r f = Nfun m k p (s * r) f := rfl
  have e2 : Nfun m (fun n => k (s * n)) p 1 f = Nfun m k p s f := by
    show Nfun m k p (s * 1) f = _
    rw [mul_one]
  rw [e1, e2]
  rw [Nat.cast_mul, ENNReal.mul_rpow_of_nonneg _ _ hα] at h
  have h' : (s : ℝ≥0∞) ^ α * Nfun m k p (s * r) f ≤
      (s : ℝ≥0∞) ^ α * (CW * (r : ℝ≥0∞) ^ α * Nfun m k p s f) := by
    calc (s : ℝ≥0∞) ^ α * Nfun m k p (s * r) f
        ≤ CW * ((s : ℝ≥0∞) ^ α * (r : ℝ≥0∞) ^ α) * Nfun m k p s f := h
      _ = (s : ℝ≥0∞) ^ α * (CW * (r : ℝ≥0∞) ^ α * Nfun m k p s f) := by ring
  exact (ENNReal.mul_le_mul_iff_right hs0 hst).mp h'

/-- [T2] `eq:abstract-GN-WM` (θ = 1): under `(WM_{p,α})`, ultracontractivity, `inf m > 0` and
`pα < δ`, `‖f‖_q ≤ C 𝒩_{p,s}(f)` for every `s ≥ 1` (i.e. with `inf_s 𝒩_{p,s}`), finitely
supported `f`. -/
theorem sobolev_of_WM_fin {k : ℕ → V → V → ℝ≥0∞} (hk : IsAveraging m k) {p α δ CU m₀ : ℝ}
    (hp : 1 ≤ p) (hα : 0 < α) (hpαδ : p * α < δ) (hCU : 0 < CU)
    (hU : ∀ n : ℕ, 1 ≤ n → ∀ x y, k n x y ≤ ENNReal.ofReal (CU * (n : ℝ) ^ (-δ)))
    (hm₀ : 0 < m₀) (hm : ∀ x, m₀ ≤ (m x : ℝ)) (hW : WeakMonotone m k p α) :
    ∃ C : ℝ≥0, ∀ f : V → ℝ, (Function.support f).Finite → ∀ s : ℕ, 1 ≤ s →
      ellpNorm m (p * δ / (δ - p * α)) f ≤ C * Nfun m k p s f := by
  obtain ⟨CW, hCW⟩ := hW
  have hp0 : 0 < p := by linarith
  have hδ : 0 < δ := lt_of_le_of_lt (mul_pos hp0 hα).le hpαδ
  obtain ⟨C, hC⟩ := sobolev_unif hp hα hpαδ hCU hm₀ hm CW
  refine ⟨C, fun f hf s hs => ?_⟩
  have hk' : IsAveraging m (fun n => k (s * n)) := fun n x => hk (s * n) x
  have hU' : ∀ n : ℕ, 1 ≤ n → ∀ x y,
      (fun n => k (s * n)) n x y ≤ ENNReal.ofReal (CU * (n : ℝ) ^ (-δ)) := by
    intro n hn x y
    refine (hU (s * n) (Nat.one_le_iff_ne_zero.mpr (by positivity)) x y).trans ?_
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ hCU.le
    apply Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hn) _ (by linarith)
    push_cast
    nlinarith [(by exact_mod_cast hs : (1 : ℝ) ≤ s), (by exact_mod_cast hn : (1 : ℝ) ≤ n)]
  have h := hC _ hk' hU' (propP_rescale_of_WM hα.le hCW s hs) f hf
  have e2 : Nfun m (fun n => k (s * n)) p 1 f = Nfun m k p s f := by
    show Nfun m k p (s * 1) f = _
    rw [mul_one]
  rwa [e2] at h


/-- Truncation `t ↦ min((|t| - c)_+, L)` is `1`-Lipschitz. -/
theorem lipschitz_trunc (c L : ℝ) :
    LipschitzWith 1 (fun t : ℝ => min (max (|t| - c) 0) L) := by
  refine LipschitzWith.of_dist_le_mul fun a b => ?_
  simp only [Real.dist_eq, NNReal.coe_one, one_mul]
  have h1 := abs_min_sub_min_le_max (max (|a| - c) 0) L (max (|b| - c) 0) L
  rw [sub_self, abs_zero, max_eq_left (abs_nonneg (max (|a| - c) 0 - max (|b| - c) 0))] at h1
  have h2 := abs_max_sub_max_le_abs (|a| - c) (|b| - c) 0
  rw [show |a| - c - (|b| - c) = |a| - |b| by ring] at h2
  exact h1.trans (h2.trans (abs_abs_sub_abs_le_abs_sub a b))

/-- Extension from finitely supported functions to `ℓ^p`, using `inf m > 0`: an inequality
`‖g‖_q ≤ C 𝒩(g)` for finitely supported `g` holds for every `f ∈ ℓ^p`, provided `𝒩` decreases
under the truncations `min((|t| - c)_+, L)`. -/
theorem ellpNorm_le_of_fin {p q : ℝ} (hp : 0 < p) (hq : 0 < q) {m₀ : ℝ} (hm₀ : 0 < m₀)
    (hm : ∀ x, m₀ ≤ (m x : ℝ)) (Nf : (V → ℝ) → ℝ≥0∞) {C : ℝ≥0∞}
    (hfin : ∀ g : V → ℝ, (Function.support g).Finite → ellpNorm m q g ≤ C * Nf g)
    (f : V → ℝ) (hf : MemEllp m p f)
    (htr : ∀ c L : ℝ, 0 < c → 0 < L → Nf (fun x => min (max (|f x| - c) 0) L) ≤ Nf f) :
    ellpNorm m q f ≤ C * Nf f := by
  have hq' : 0 ≤ 1 / q := (one_div_pos.mpr hq).le
  have hroot : ∀ x : ℝ≥0∞, (x ^ q) ^ (1 / q) = x := fun x => by
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hq.ne', ENNReal.rpow_one]
  have hfp : ∑' x, ENNReal.ofReal |f x| ^ p * (m x : ℝ≥0∞) ≠ ⊤ := by
    have := hf
    unfold MemEllp ellpNorm at this
    rw [ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.mpr hp)] at this
    exact this.ne
  set fj : ℕ → V → ℝ := fun j x => min (max (|f x| - 1 / ((j : ℝ) + 1)) 0) ((j : ℝ) + 1)
    with hfj
  have hsupp : ∀ j, (Function.support (fj j)).Finite := by
    intro j
    have hc : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
    refine (ENNReal.finite_const_le_of_tsum_ne_top hfp
      (ε := ENNReal.ofReal ((1 / ((j : ℝ) + 1)) ^ p * m₀))
      (by simpa using mul_pos (Real.rpow_pos_of_pos hc p) hm₀)).subset ?_
    intro x hx
    simp only [Function.mem_support, Set.mem_setOf_eq] at hx ⊢
    have hlt : 1 / ((j : ℝ) + 1) < |f x| := by
      by_contra h
      push_neg at h
      apply hx
      simp only [hfj]
      rw [max_eq_right (by linarith), min_eq_left (by positivity)]
    rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) _)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul (Real.rpow_le_rpow hc.le hlt.le hp.le) (hm x)
      hm₀.le (Real.rpow_nonneg (abs_nonneg _) _))
  have hbound : ∀ j, ellpNorm m q (fj j) ^ q ≤ (C * Nf f) ^ q := by
    intro j
    have h1 : Nf (fj j) ≤ Nf f := htr _ _ (by positivity) (by positivity)
    exact ENNReal.rpow_le_rpow ((hfin _ (hsupp j)).trans (mul_le_mul_of_nonneg_left h1 (zero_le)))
      hq.le
  have htend : ∀ x, Filter.Tendsto (fun j => fj j x) Filter.atTop (nhds |f x|) := by
    intro x
    have h0 : Filter.Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h1 : Filter.Tendsto (fun j : ℕ => max (|f x| - 1 / ((j : ℝ) + 1)) 0) Filter.atTop
        (nhds |f x|) := by
      have := ((tendsto_const_nhds (x := |f x|)).sub h0).max (tendsto_const_nhds (x := (0 : ℝ)))
      rwa [sub_zero, max_eq_left (abs_nonneg _)] at this
    refine h1.congr' ?_
    obtain ⟨J, hJ⟩ := exists_nat_ge |f x|
    filter_upwards [Filter.eventually_ge_atTop J] with j hj
    simp only [hfj]
    have : (J : ℝ) ≤ j := by exact_mod_cast hj
    rw [min_eq_left]
    have h2 : max (|f x| - 1 / ((j : ℝ) + 1)) 0 ≤ |f x| :=
      max_le (by have : (0 : ℝ) ≤ 1 / ((j : ℝ) + 1) := by positivity
                 linarith) (abs_nonneg _)
    linarith
  have hS : ∀ S : Finset V, ∑ x ∈ S, ENNReal.ofReal |f x| ^ q * (m x : ℝ≥0∞) ≤ (C * Nf f) ^ q := by
    intro S
    have hT : Filter.Tendsto (fun j => ∑ x ∈ S, ENNReal.ofReal |fj j x| ^ q * (m x : ℝ≥0∞))
        Filter.atTop (nhds (∑ x ∈ S, ENNReal.ofReal |f x| ^ q * (m x : ℝ≥0∞))) := by
      refine tendsto_finsetSum _ fun x _ => ?_
      refine ENNReal.Tendsto.mul_const ?_ (Or.inr ENNReal.coe_ne_top)
      have := (htend x).abs
      rw [abs_abs] at this
      exact ((ENNReal.continuous_rpow_const (y := q)).tendsto _).comp
        (ENNReal.tendsto_ofReal this)
    refine le_of_tendsto' hT fun j => ?_
    refine le_trans ?_ (hbound j)
    rw [ellpNorm, ← ENNReal.rpow_mul, one_div_mul_cancel hq.ne', ENNReal.rpow_one]
    exact ENNReal.sum_le_tsum S
  have htsum : ∑' x, ENNReal.ofReal |f x| ^ q * (m x : ℝ≥0∞) ≤ (C * Nf f) ^ q := by
    rw [ENNReal.tsum_eq_iSup_sum]
    exact iSup_le hS
  calc ellpNorm m q f = (∑' x, ENNReal.ofReal |f x| ^ q * (m x : ℝ≥0∞)) ^ (1 / q) := rfl
    _ ≤ ((C * Nf f) ^ q) ^ (1 / q) := ENNReal.rpow_le_rpow htsum hq'
    _ = C * Nf f := hroot _

/-- [T2] `thm:abstract-GN` with `θ = 1` on `ℓ^p` (non-critical case `pα < δ`). -/
theorem sobolev_of_P {k : ℕ → V → V → ℝ≥0∞} (hk : IsAveraging m k) {p α δ CU m₀ : ℝ}
    (hp : 1 ≤ p) (hα : 0 < α) (hpαδ : p * α < δ) (hCU : 0 < CU)
    (hU : ∀ n : ℕ, 1 ≤ n → ∀ x y, k n x y ≤ ENNReal.ofReal (CU * (n : ℝ) ^ (-δ)))
    (hm₀ : 0 < m₀) (hm : ∀ x, m₀ ≤ (m x : ℝ)) (hP : PropP m k p α) :
    ∃ C : ℝ≥0, ∀ f : V → ℝ, MemEllp m p f →
      ellpNorm m (p * δ / (δ - p * α)) f ≤ C * Nfun m k p 1 f := by
  obtain ⟨C, hC⟩ := sobolev_of_P_fin hk hp hα hpαδ hCU hU hm₀ hm hP
  have hp0 : 0 < p := by linarith
  have hδ : 0 < δ := lt_of_le_of_lt (mul_pos hp0 hα).le hpαδ
  have hq0 : 0 < p * δ / (δ - p * α) := div_pos (mul_pos hp0 hδ) (by linarith)
  refine ⟨C, fun f hf => ellpNorm_le_of_fin hp0 hq0 hm₀ hm (Nfun m k p 1) hC f hf
    fun c L _ _ => ?_⟩
  have h := Nfun_comp_le (m := m) k hp0 (lipschitz_trunc c L) 1 f
  rw [ENNReal.coe_one, one_mul] at h
  exact h

/-- [T2] `eq:abstract-GN-WM` (θ = 1) on `ℓ^p`: `‖f‖_q ≤ C 𝒩_{p,s}(f)` for all `s ≥ 1`. -/
theorem sobolev_of_WM {k : ℕ → V → V → ℝ≥0∞} (hk : IsAveraging m k) {p α δ CU m₀ : ℝ}
    (hp : 1 ≤ p) (hα : 0 < α) (hpαδ : p * α < δ) (hCU : 0 < CU)
    (hU : ∀ n : ℕ, 1 ≤ n → ∀ x y, k n x y ≤ ENNReal.ofReal (CU * (n : ℝ) ^ (-δ)))
    (hm₀ : 0 < m₀) (hm : ∀ x, m₀ ≤ (m x : ℝ)) (hW : WeakMonotone m k p α) :
    ∃ C : ℝ≥0, ∀ f : V → ℝ, MemEllp m p f → ∀ s : ℕ, 1 ≤ s →
      ellpNorm m (p * δ / (δ - p * α)) f ≤ C * Nfun m k p s f := by
  obtain ⟨C, hC⟩ := sobolev_of_WM_fin hk hp hα hpαδ hCU hU hm₀ hm hW
  have hp0 : 0 < p := by linarith
  have hδ : 0 < δ := lt_of_le_of_lt (mul_pos hp0 hα).le hpαδ
  have hq0 : 0 < p * δ / (δ - p * α) := div_pos (mul_pos hp0 hδ) (by linarith)
  refine ⟨C, fun f hf s hs => ellpNorm_le_of_fin hp0 hq0 hm₀ hm (Nfun m k p s)
    (fun g hg => hC g hg s hs) f hf fun c L _ _ => ?_⟩
  have h := Nfun_comp_le (m := m) k hp0 (lipschitz_trunc c L) s f
  rw [ENNReal.coe_one, one_mul] at h
  exact h


theorem ellpNorm_trunc_le {b : ℝ} (hb : 0 < b) (f : V → ℝ) (c L : ℝ) (hc : 0 ≤ c) (hL : 0 ≤ L) :
    ellpNorm m b (fun x => min (max (|f x| - c) 0) L) ≤ ellpNorm m b f := by
  unfold ellpNorm
  apply ENNReal.rpow_le_rpow _ (one_div_pos.mpr hb).le
  refine ENNReal.tsum_le_tsum fun x => mul_le_mul_of_nonneg_right ?_ (zero_le)
  apply ENNReal.rpow_le_rpow _ hb.le
  apply ENNReal.ofReal_le_ofReal
  have h0 : 0 ≤ min (max (|f x| - c) 0) L := le_min (le_max_right _ _) hL
  rw [abs_of_nonneg h0]
  exact (min_le_left _ _).trans (max_le (by linarith) (abs_nonneg _))

/-- [T2] `thm:abstract-GN` (`0 < θ < 1`, `pα < δ`, finite `b`) on `ℓ^p`. -/
theorem gn_of_P {k : ℕ → V → V → ℝ≥0∞} (hk : IsAveraging m k) {p α δ CU m₀ a b θ : ℝ}
    (hp : 1 ≤ p) (hα : 0 < α) (hpαδ : p * α < δ) (hCU : 0 < CU)
    (hU : ∀ n : ℕ, 1 ≤ n → ∀ x y, k n x y ≤ ENNReal.ofReal (CU * (n : ℝ) ^ (-δ)))
    (hm₀ : 0 < m₀) (hm : ∀ x, m₀ ≤ (m x : ℝ)) (hP : PropP m k p α)
    (ha : 0 < a) (hb : 0 < b) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hrel : 1 / a = θ * (1 / p - α / δ) + (1 - θ) / b) :
    ∃ C : ℝ≥0, ∀ f : V → ℝ, MemEllp m p f →
      ellpNorm m a f ≤ C * ellpNorm m b f ^ (1 - θ) * Nfun m k p 1 f ^ θ := by
  obtain ⟨C, hC⟩ := gn_of_P_fin hk hp hα hpαδ hCU hU hm₀ hm hP ha hb hθ0 hθ1 hrel
  have hp0 : 0 < p := by linarith
  refine ⟨C, fun f hf => ?_⟩
  have h := ellpNorm_le_of_fin (m := m) hp0 ha hm₀ hm
    (fun g => ellpNorm m b g ^ (1 - θ) * Nfun m k p 1 g ^ θ) (C := C)
    (fun g hg => by rw [← mul_assoc]; exact hC g hg) f hf (fun c L hc hL => by
      have h1 := ellpNorm_trunc_le (m := m) hb f c L hc.le hL.le
      have h2 := Nfun_comp_le (m := m) k hp0 (lipschitz_trunc c L) 1 f
      rw [ENNReal.coe_one, one_mul] at h2
      exact mul_le_mul' (ENNReal.rpow_le_rpow h1 (by linarith))
        (ENNReal.rpow_le_rpow h2 hθ0.le))
  rw [← mul_assoc] at h
  exact h

/-- [T2] `eq:abstract-GN-WM` (`0 < θ < 1`, `pα < δ`, finite `b`) on `ℓ^p`:
`‖f‖_a ≤ C ‖f‖_b^{1-θ} 𝒩_{p,s}(f)^θ` for every `s ≥ 1`. -/
theorem gn_of_WM {k : ℕ → V → V → ℝ≥0∞} (hk : IsAveraging m k) {p α δ CU m₀ a b θ : ℝ}
    (hp : 1 ≤ p) (hα : 0 < α) (hpαδ : p * α < δ) (hCU : 0 < CU)
    (hU : ∀ n : ℕ, 1 ≤ n → ∀ x y, k n x y ≤ ENNReal.ofReal (CU * (n : ℝ) ^ (-δ)))
    (hm₀ : 0 < m₀) (hm : ∀ x, m₀ ≤ (m x : ℝ)) (hW : WeakMonotone m k p α)
    (ha : 0 < a) (hb : 0 < b) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hrel : 1 / a = θ * (1 / p - α / δ) + (1 - θ) / b) :
    ∃ C : ℝ≥0, ∀ f : V → ℝ, MemEllp m p f → ∀ s : ℕ, 1 ≤ s →
      ellpNorm m a f ≤ C * ellpNorm m b f ^ (1 - θ) * Nfun m k p s f ^ θ := by
  obtain ⟨C, hC⟩ := sobolev_of_WM hk hp hα hpαδ hCU hU hm₀ hm hW
  have hp0 : 0 < p := by linarith
  have hδ : 0 < δ := lt_of_le_of_lt (mul_pos hp0 hα).le hpαδ
  have hδpα : 0 < δ - p * α := by linarith
  set q := p * δ / (δ - p * α) with hq
  have hq0 : 0 < q := by positivity
  have hq1 : θ / q = θ * (1 / p - α / δ) := by
    rw [hq]
    field_simp
  refine ⟨C ^ θ, fun f hf s hs => ?_⟩
  have hi := ellpNorm_interp (m := m) ha hb hq0 hθ0 hθ1 (by rw [hq1]; exact hrel) f
  calc ellpNorm m a f ≤ ellpNorm m q f ^ θ * ellpNorm m b f ^ (1 - θ) := hi
    _ ≤ ((C : ℝ≥0∞) * Nfun m k p s f) ^ θ * ellpNorm m b f ^ (1 - θ) := by
        gcongr
        exact hC f hf s hs
    _ = ((C ^ θ : ℝ≥0) : ℝ≥0∞) * ellpNorm m b f ^ (1 - θ) * Nfun m k p s f ^ θ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hθ0.le, ENNReal.coe_rpow_of_nonneg _ hθ0.le]
        ring


theorem lipschitz_pos_part : LipschitzWith 1 (fun t : ℝ => max t 0) := by
  refine LipschitzWith.of_dist_le_mul fun a b => ?_
  simp only [Real.dist_eq, NNReal.coe_one, one_mul]
  exact abs_max_sub_max_le_abs a b 0

theorem lipschitz_neg_part : LipschitzWith 1 (fun t : ℝ => max (-t) 0) := by
  refine LipschitzWith.of_dist_le_mul fun a b => ?_
  simp only [Real.dist_eq, NNReal.coe_one, one_mul]
  have := abs_max_sub_max_le_abs (-a) (-b) 0
  rwa [show -a - -b = -(a - b) by ring, abs_neg] at this

/-- `𝒩_{1,n}(f) ≤ 𝒩_{1,n}(f⁺) + 𝒩_{1,n}(f⁻)`. -/
theorem Nfun_one_le_pos_neg (k : ℕ → V → V → ℝ≥0∞) (n : ℕ) (f : V → ℝ) :
    Nfun m k 1 n f ≤ Nfun m k 1 n (fun x => max (f x) 0) + Nfun m k 1 n (fun x => max (-f x) 0) := by
  simp only [Nfun, div_one, ENNReal.rpow_one]
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun x => ?_
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun y => ?_
  rw [← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (zero_le)
  rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have e : f x - f y = (max (f x) 0 - max (f y) 0) - (max (-f x) 0 - max (-f y) 0) := by
    rcases le_total (f x) 0 with h1 | h1 <;> rcases le_total (f y) 0 with h2 | h2 <;>
      simp [max_eq_left, max_eq_right, h1, h2] <;> linarith
  rw [e]
  exact abs_sub _ _

/-- [T2] `prop:critical-perimeter`, first assertion (abstract kernels, `𝒩_{1,1}` form, `inf m > 0`):
`P(1,α)` holds iff `𝒩_{1,n}(1_A) ≤ C n^α 𝒩_{1,1}(1_A)` uniformly over `n ≥ 1` and finite `A`. -/
theorem propP_one_iff_sets [Countable V] (k : ℕ → V → V → ℝ≥0∞) {α m₀ : ℝ} (hm₀ : 0 < m₀)
    (hm : ∀ x, m₀ ≤ (m x : ℝ)) :
    PropP m k 1 α ↔ ∃ C : ℝ≥0, ∀ n : ℕ, 1 ≤ n → ∀ A : Finset V,
      Nfun m k 1 n (fun x => if x ∈ A then 1 else 0) ≤
        C * (n : ℝ≥0∞) ^ α * Nfun m k 1 1 (fun x => if x ∈ A then 1 else 0) := by
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨C, fun n hn A => hC _ ?_ n hn⟩
    unfold MemEllp ellpNorm
    rw [div_one, ENNReal.rpow_one, tsum_eq_sum (s := A) (fun x hx => by simp [hx])]
    exact ENNReal.sum_lt_top.mpr fun x _ => ENNReal.mul_lt_top (by simp) ENNReal.coe_lt_top
  · rintro ⟨C, hC⟩
    refine ⟨2 * C, fun f hf n hn => ?_⟩
    have hf1 : ∑' x, ENNReal.ofReal |f x| * (m x : ℝ≥0∞) ≠ ⊤ := by
      have := hf
      unfold MemEllp ellpNorm at this
      simp only [div_one, ENNReal.rpow_one] at this
      exact this.ne
    have hnα : (n : ℝ≥0∞) ^ α ≠ ⊤ := by
      rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_rpow_of_pos (by exact_mod_cast hn)]
      exact ENNReal.ofReal_ne_top
    -- the set estimate for nonnegative `g` with `|g| ≤ |f|`
    have hpos : ∀ g : V → ℝ, (∀ x, 0 ≤ g x) → (∀ x, g x ≤ |f x|) →
        Nfun m k 1 n g ≤ C * (n : ℝ≥0∞) ^ α * Nfun m k 1 1 g := by
      intro g hg0 hgf
      have hfinite : ∀ t : ℝ, 0 < t → {x | t < g x}.Finite := by
        intro t ht
        refine (ENNReal.finite_const_le_of_tsum_ne_top hf1
          (ε := ENNReal.ofReal (t * m₀)) (by simpa using mul_pos ht hm₀)).subset ?_
        intro x hx
        simp only [Set.mem_setOf_eq] at hx ⊢
        rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (abs_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul (hx.le.trans (hgf x)) (hm x) hm₀.le
          (abs_nonneg _))
      have hlevel : ∀ t ∈ Set.Ioi (0 : ℝ),
          Nfun m k 1 n (Set.indicator {x | t < g x} (fun _ => (1 : ℝ))) ≤
            C * (n : ℝ≥0∞) ^ α * Nfun m k 1 1 (Set.indicator {x | t < g x} (fun _ => (1 : ℝ))) := by
        intro t ht
        set A := (hfinite t ht).toFinset with hA
        have hind : Set.indicator {x | t < g x} (fun _ => (1 : ℝ)) =
            fun x => if x ∈ A then 1 else 0 := by
          funext x
          simp only [Set.indicator_apply, Set.mem_setOf_eq, hA, Set.Finite.mem_toFinset]
        rw [hind]
        exact hC n hn A
      calc Nfun m k 1 n g
          = ∫⁻ t in Set.Ioi (0 : ℝ), Nfun m k 1 n (Set.indicator {x | t < g x} (fun _ => (1 : ℝ))) :=
            Nfun_one_coarea k n (fun x => hg0 x)
        _ ≤ ∫⁻ t in Set.Ioi (0 : ℝ), C * (n : ℝ≥0∞) ^ α *
              Nfun m k 1 1 (Set.indicator {x | t < g x} (fun _ => (1 : ℝ))) :=
            setLIntegral_mono' measurableSet_Ioi hlevel
        _ = C * (n : ℝ≥0∞) ^ α * Nfun m k 1 1 g := by
            rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.coe_ne_top hnα),
              Nfun_one_coarea k 1 (fun x => hg0 x)]
    have hp := hpos (fun x => max (f x) 0) (fun x => le_max_right _ _)
      (fun x => max_le (le_abs_self _) (abs_nonneg _))
    have hn' := hpos (fun x => max (-f x) 0) (fun x => le_max_right _ _)
      (fun x => max_le (neg_le_abs _) (abs_nonneg _))
    have h1 := Nfun_comp_le (m := m) k one_pos lipschitz_pos_part 1 f
    have h2 := Nfun_comp_le (m := m) k one_pos lipschitz_neg_part 1 f
    rw [ENNReal.coe_one, one_mul] at h1 h2
    calc Nfun m k 1 n f
        ≤ Nfun m k 1 n (fun x => max (f x) 0) + Nfun m k 1 n (fun x => max (-f x) 0) :=
          Nfun_one_le_pos_neg k n f
      _ ≤ C * (n : ℝ≥0∞) ^ α * Nfun m k 1 1 (fun x => max (f x) 0) +
            C * (n : ℝ≥0∞) ^ α * Nfun m k 1 1 (fun x => max (-f x) 0) := add_le_add hp hn'
      _ ≤ C * (n : ℝ≥0∞) ^ α * Nfun m k 1 1 f + C * (n : ℝ≥0∞) ^ α * Nfun m k 1 1 f := by
          gcongr
          · exact h1
          · exact h2
      _ = ((2 * C : ℝ≥0) : ℝ≥0∞) * (n : ℝ≥0∞) ^ α * Nfun m k 1 1 f := by
          push_cast
          ring


/-- [T2] `cor:abstract-GN-specializations` (iv), critical case `p = 1`, `α = δ`:
`|f(x)| ≤ C 𝒩_{1,1}(f)` for `f ∈ ℓ¹` (coarea and the lower bound `𝒩_{1,1}(1_A) ≥ c`). -/
theorem linfty_of_P_critical [Countable V] {k : ℕ → V → V → ℝ≥0∞} (hk : IsAveraging m k)
    {α CU m₀ : ℝ} (hα : 0 < α) (hCU : 0 < CU)
    (hU : ∀ n : ℕ, 1 ≤ n → ∀ x y, k n x y ≤ ENNReal.ofReal (CU * (n : ℝ) ^ (-α)))
    (hm₀ : 0 < m₀) (hm : ∀ x, m₀ ≤ (m x : ℝ)) (hP : PropP m k 1 α) :
    ∃ C : ℝ≥0, ∀ f : V → ℝ, MemEllp m 1 f → ∀ x, ENNReal.ofReal |f x| ≤ C * Nfun m k 1 1 f := by
  obtain ⟨C, hC⟩ := isoperimetric_of_P_le hk hα le_rfl hCU hU hm₀ hm hP
  have hC1 : ∀ A : Finset V, A.Nonempty → 1 ≤ C * Nfun m k 1 1 (fun x => if x ∈ A then 1 else 0) := by
    intro A hA
    have h := hC A hA
    rwa [div_self hα.ne', sub_self, Real.rpow_zero, ENNReal.ofReal_one] at h
  refine ⟨C, fun f hf x => ?_⟩
  set g : V → ℝ := fun x => |f x| with hgdef
  have hg0 : ∀ x, 0 ≤ g x := fun x => abs_nonneg _
  have hf1 : ∑' x, ENNReal.ofReal |f x| * (m x : ℝ≥0∞) ≠ ⊤ := by
    have := hf
    unfold MemEllp ellpNorm at this
    simp only [div_one, ENNReal.rpow_one] at this
    exact this.ne
  have hfinite : ∀ t : ℝ, 0 < t → {x | t < g x}.Finite := by
    intro t ht
    refine (ENNReal.finite_const_le_of_tsum_ne_top hf1
      (ε := ENNReal.ofReal (t * m₀)) (by simpa using mul_pos ht hm₀)).subset ?_
    intro y hy
    simp only [Set.mem_setOf_eq] at hy ⊢
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul hy.le (hm y) hm₀.le (abs_nonneg _))
  have hNg : Nfun m k 1 1 g ≤ Nfun m k 1 1 f := by
    have h := Nfun_comp_le (m := m) k one_pos lipschitzWith_one_norm 1 f
    have e : (fun x : ℝ => ‖x‖) ∘ f = g := by
      funext x
      simp [hgdef, Real.norm_eq_abs]
    rw [e, ENNReal.coe_one, one_mul] at h
    exact h
  have hlevel : ∀ t ∈ Set.Ioo (0 : ℝ) (g x),
      (1 : ℝ≥0∞) ≤ C * Nfun m k 1 1 (Set.indicator {y | t < g y} (fun _ => (1 : ℝ))) := by
    intro t ht
    set A := (hfinite t ht.1).toFinset with hA
    have hind : Set.indicator {y | t < g y} (fun _ => (1 : ℝ)) =
        fun y => if y ∈ A then 1 else 0 := by
      funext y
      simp only [Set.indicator_apply, Set.mem_setOf_eq, hA, Set.Finite.mem_toFinset]
    have hAne : A.Nonempty := ⟨x, by rw [hA, Set.Finite.mem_toFinset]; exact ht.2⟩
    rw [hind]
    exact hC1 A hAne
  calc ENNReal.ofReal |f x| = ∫⁻ t in Set.Ioo (0 : ℝ) (g x), (1 : ℝ≥0∞) := by
        rw [MeasureTheory.setLIntegral_const, one_mul, Real.volume_Ioo, sub_zero]
    _ ≤ ∫⁻ t in Set.Ioo (0 : ℝ) (g x),
          C * Nfun m k 1 1 (Set.indicator {y | t < g y} (fun _ => (1 : ℝ))) :=
        MeasureTheory.setLIntegral_mono' measurableSet_Ioo hlevel
    _ ≤ ∫⁻ t in Set.Ioi (0 : ℝ),
          C * Nfun m k 1 1 (Set.indicator {y | t < g y} (fun _ => (1 : ℝ))) :=
        MeasureTheory.lintegral_mono_set Set.Ioo_subset_Ioi_self
    _ = C * Nfun m k 1 1 g := by
        rw [MeasureTheory.lintegral_const_mul' _ _ ENNReal.coe_ne_top,
          Nfun_one_coarea k 1 (fun y => hg0 y)]
    _ ≤ C * Nfun m k 1 1 f := by gcongr


/-- De Giorgi's iteration lemma: if `y_{k+1} ≤ K B^k y_k^{1+ε}` and
`y_0 ≤ K^{-1/ε} B^{-1/ε²}`, then `y_k ≤ y_0 B^{-k/ε}`. -/
theorem deGiorgi_iter {y : ℕ → ℝ} {K B ε : ℝ} (hK : 0 < K) (hB : 1 < B) (hε : 0 < ε)
    (hy : ∀ k, 0 ≤ y k) (hrec : ∀ k, y (k + 1) ≤ K * B ^ (k : ℝ) * y k ^ (1 + ε))
    (hstart : y 0 ≤ K ^ (-1 / ε) * B ^ (-1 / ε ^ 2)) :
    ∀ k : ℕ, y k ≤ y 0 * B ^ (-(k : ℝ) / ε) := by
  have hB0 : 0 < B := by linarith
  have hy0 := hy 0
  have hKy : K * y 0 ^ ε ≤ B ^ (-1 / ε) := by
    have h1 : y 0 ^ ε ≤ (K ^ (-1 / ε) * B ^ (-1 / ε ^ 2)) ^ ε :=
      Real.rpow_le_rpow hy0 hstart hε.le
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hK.le,
      ← Real.rpow_mul hB0.le, show -1 / ε * ε = -1 by field_simp,
      show -1 / ε ^ 2 * ε = -1 / ε by field_simp, Real.rpow_neg_one] at h1
    calc K * y 0 ^ ε ≤ K * (K⁻¹ * B ^ (-1 / ε)) := mul_le_mul_of_nonneg_left h1 hK.le
      _ = B ^ (-1 / ε) := by field_simp
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hz0 : 0 ≤ y 0 * B ^ (-(k : ℝ) / ε) := by positivity
    have h1 : y k ^ (1 + ε) ≤ (y 0 * B ^ (-(k : ℝ) / ε)) ^ (1 + ε) :=
      Real.rpow_le_rpow (hy k) ih (by linarith)
    have e : K * B ^ (k : ℝ) * (y 0 * B ^ (-(k : ℝ) / ε)) ^ (1 + ε) =
        (K * y 0 ^ ε) * (y 0 * B ^ (-(k : ℝ) / ε)) := by
      rw [Real.mul_rpow hy0 (by positivity), Real.rpow_add' hy0 (by linarith), Real.rpow_one,
        ← Real.rpow_mul hB0.le, show -(k : ℝ) / ε * (1 + ε) = -(k : ℝ) / ε + -(k : ℝ) by
          field_simp; ring, Real.rpow_add hB0]
      have hBk : B ^ (k : ℝ) * B ^ (-(k : ℝ)) = 1 := by
        rw [← Real.rpow_add hB0, add_neg_cancel, Real.rpow_zero]
      calc K * B ^ (k : ℝ) * (y 0 * y 0 ^ ε * (B ^ (-(k : ℝ) / ε) * B ^ (-(k : ℝ))))
          = K * y 0 ^ ε * (y 0 * B ^ (-(k : ℝ) / ε)) * (B ^ (k : ℝ) * B ^ (-(k : ℝ))) := by ring
        _ = _ := by rw [hBk, mul_one]
    have e2 : y 0 * B ^ (-((k + 1 : ℕ) : ℝ) / ε) =
        B ^ (-1 / ε) * (y 0 * B ^ (-(k : ℝ) / ε)) := by
      rw [show -((k + 1 : ℕ) : ℝ) / ε = -1 / ε + -(k : ℝ) / ε by push_cast; ring,
        Real.rpow_add hB0]
      ring
    calc y (k + 1) ≤ K * B ^ (k : ℝ) * y k ^ (1 + ε) := hrec k
      _ ≤ K * B ^ (k : ℝ) * (y 0 * B ^ (-(k : ℝ) / ε)) ^ (1 + ε) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (K * y 0 ^ ε) * (y 0 * B ^ (-(k : ℝ) / ε)) := e
      _ ≤ B ^ (-1 / ε) * (y 0 * B ^ (-(k : ℝ) / ε)) := mul_le_mul_of_nonneg_right hKy hz0
      _ = _ := e2.symm

/-- Consequence: if moreover `y_k ≥ c > 0` for all `k`, then `y_0 > K^{-1/ε} B^{-1/ε²}`. -/
theorem deGiorgi_lower {y : ℕ → ℝ} {K B ε c : ℝ} (hK : 0 < K) (hB : 1 < B) (hε : 0 < ε)
    (hc : 0 < c) (hy : ∀ k, c ≤ y k) (hrec : ∀ k, y (k + 1) ≤ K * B ^ (k : ℝ) * y k ^ (1 + ε)) :
    K ^ (-1 / ε) * B ^ (-1 / ε ^ 2) < y 0 := by
  by_contra h
  push_neg at h
  have hB0 : 0 < B := by linarith
  have hit := deGiorgi_iter hK hB hε (fun k => hc.le.trans (hy k)) hrec h
  have hy0 : 0 < y 0 := hc.trans_le (hy 0)
  -- `B^{-k/ε} → 0`
  have hlt : B ^ (-1 / ε) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hB (by
    have : 0 < 1 / ε := by positivity
    linarith [show -1 / ε = -(1 / ε) by ring])
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hc hy0) hlt
  have e : B ^ (-(k : ℝ) / ε) = (B ^ (-1 / ε)) ^ k := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hB0.le]
    congr 1
    ring
  have := hit k
  rw [e] at this
  have h2 : y 0 * (B ^ (-1 / ε)) ^ k < c := by
    rw [lt_div_iff₀ hy0] at hk
    linarith
  linarith [hy k]


/-- [T2] `cor:abstract-GN-specializations` (iv), supercritical case `pα > δ`, finitely supported `f`:
`‖f‖_∞ ≤ C 𝒩_{p,1}(f)^{θ_b} ‖f‖_b^{1-θ_b}`, `θ_b = pδ/(pδ + b(pα - δ))`.
Proof: level estimate on the slices between `L(1 - 2^{-k})` and `L(1 - 2^{-k-1})`,
`L = |f(x)|`, and De Giorgi's iteration lemma. -/
theorem linfty_of_P_super_fin {k : ℕ → V → V → ℝ≥0∞} (hk : IsAveraging m k)
    {p α δ CU m₀ b : ℝ} (hp : 1 ≤ p) (hα : 0 < α) (hδ : 0 < δ) (hsup : δ < p * α) (hb : 0 < b)
    (hCU : 0 < CU)
    (hU : ∀ n : ℕ, 1 ≤ n → ∀ x y, k n x y ≤ ENNReal.ofReal (CU * (n : ℝ) ^ (-δ)))
    (hm₀ : 0 < m₀) (hm : ∀ x, m₀ ≤ (m x : ℝ)) (hP : PropP m k p α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : V → ℝ) (F : Finset V), (∀ y, f y ≠ 0 → y ∈ F) →
      Nfun m k p 1 f ≠ ⊤ → ∀ x,
      |f x| ≤ C * (Nfun m k p 1 f).toReal ^ (p * δ / (p * δ + b * (p * α - δ))) *
        (∑ y ∈ F, |f y| ^ b * (m y : ℝ)) ^ ((1 - p * δ / (p * δ + b * (p * α - δ))) / b) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨C₀', hC₀'0, hlev⟩ := level_estimate hk hp hα hδ hCU hU hm₀ hm hP
  set C₀ := C₀' + 1 with hC₀
  have hC₀0 : 0 < C₀ := by linarith
  set s := p * α / δ with hs
  set ε := s - 1 with hε
  have hε0 : 0 < ε := by
    rw [hε, hs, sub_pos, one_lt_div hδ]
    exact hsup
  set B : ℝ := 2 ^ p with hB
  have hB1 : 1 < B := Real.one_lt_rpow (by norm_num) hp0
  have hB0 : 0 < B := by linarith
  set A₀ : ℝ := C₀ * 4 ^ p with hA₀
  have hA₀0 : 0 < A₀ := by positivity
  set c₀ : ℝ := A₀ ^ (-1 / ε) * B ^ (-1 / ε ^ 2) with hc₀
  have hc₀0 : 0 < c₀ := by positivity
  set γ : ℝ := p / ε + b with hγ
  have hγ0 : 0 < γ := by positivity
  set θ : ℝ := p * δ / (p * δ + b * (p * α - δ)) with hθ
  have hpαδ : 0 < p * α - δ := by linarith
  have hθγ : θ = p / ε / γ := by
    rw [hθ, hγ, hε, hs]
    field_simp
    try ring
  have h1θ : (1 - θ) / b = 1 / γ := by
    rw [hθ, hγ, hε, hs]
    field_simp
    try ring
  set Cf : ℝ := (c₀⁻¹ * 2 ^ b) ^ (1 / γ) with hCf
  refine ⟨Cf, by positivity, fun f F hF hNtop x => ?_⟩
  set Nr := (Nfun m k p 1 f).toReal with hNr
  have hNr0 : 0 ≤ Nr := ENNReal.toReal_nonneg
  have hNeq : Nfun m k p 1 f = ENNReal.ofReal Nr := (ENNReal.ofReal_toReal hNtop).symm
  set S := ∑ y ∈ F, |f y| ^ b * (m y : ℝ) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun y _ => by positivity
  set L := |f x| with hL
  rcases (abs_nonneg (f x)).eq_or_lt with hL0 | hLpos
  · have hL00 : L = 0 := by rw [hL]; exact hL0.symm
    rw [hL00]
    positivity
  have hxF : x ∈ F := hF x (abs_pos.mp hLpos)
  -- levels and slices
  set t : ℕ → ℝ := fun j => L - L * (1 / 2) ^ j with ht
  set h : ℕ → ℝ := fun j => L * (1 / 2) ^ (j + 1) with hh
  have hh0 : ∀ j, 0 < h j := fun j => by positivity
  have hth : ∀ j, t (j + 1) = t j + h j := fun j => by
    simp only [ht, hh, pow_succ]
    ring
  have htL : ∀ j, t j < L ∨ j = 0 := fun j => by
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · exact Or.inr h0
    · left
      simp only [ht]
      have : 0 < L * (1 / 2) ^ j := by positivity
      linarith
  have ht0 : ∀ j, 0 ≤ t j := fun j => by
    simp only [ht]
    have : (1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith
  set G : ℕ → V → ℝ := fun j y => min (max (|f y| - t j) 0) (h j) with hG
  set a : ℕ → ℝ := fun j => ∑ y ∈ F.filter (fun y => t j < |f y|), (m y : ℝ) with ha
  -- the slice estimate
  have hslice : ∀ j, h j ^ p * a (j + 1) ≤ C₀ * a j ^ s * Nr ^ p := by
    intro j
    have hsupp : ∀ y, G j y ≠ 0 → y ∈ F.filter (fun y => t j < |f y|) := by
      intro y hy
      have hlt : t j < |f y| := by
        by_contra hle
        push_neg at hle
        apply hy
        simp only [hG]
        rw [max_eq_right (by linarith), min_eq_left (hh0 j).le]
      refine Finset.mem_filter.mpr ⟨hF y ?_, hlt⟩
      intro h0
      rw [h0, abs_zero] at hlt
      linarith [ht0 j]
    have hl := hlev (G j) (F.filter (fun y => t j < |f y|)) (h j) (hh0 j)
      (fun y => le_min (le_max_right _ _) (hh0 j).le) (fun y => min_le_right _ _) hsupp
    have hsub : a (j + 1) ≤ ∑ y ∈ (F.filter (fun y => t j < |f y|)).filter
        (fun y => h j ≤ G j y), (m y : ℝ) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun y _ _ => by positivity
      intro y hy
      obtain ⟨hyF, hyt⟩ := Finset.mem_filter.mp hy
      rw [hth j] at hyt
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hyF, by linarith [hh0 j]⟩, ?_⟩
      simp only [hG]
      rw [max_eq_left (by linarith [hh0 j]), min_eq_right (by linarith [hh0 j])]
    have hNG : Nfun m k p 1 (G j) ≤ Nfun m k p 1 f := by
      have h1 := Nfun_comp_le (m := m) k hp0 (lipschitz_trunc (t j) (h j)) 1 f
      rw [ENNReal.coe_one, one_mul] at h1
      exact h1
    have h2 : ENNReal.ofReal (h j ^ p * a (j + 1)) ≤ ENNReal.ofReal (C₀ * a j ^ s * Nr ^ p) := by
      calc ENNReal.ofReal (h j ^ p * a (j + 1))
          ≤ ENNReal.ofReal (h j ^ p * ∑ y ∈ (F.filter (fun y => t j < |f y|)).filter
              (fun y => h j ≤ G j y), (m y : ℝ)) :=
            ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hsub (by positivity))
        _ ≤ ENNReal.ofReal (C₀' * a j ^ (p * α / δ)) * Nfun m k p 1 (G j) ^ p := hl
        _ ≤ ENNReal.ofReal (C₀ * a j ^ s) * Nfun m k p 1 f ^ p := by
            apply mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (ENNReal.rpow_le_rpow hNG hp0.le)
            rw [← hs]
            exact mul_le_mul_of_nonneg_right (by linarith)
              (Real.rpow_nonneg (Finset.sum_nonneg fun y _ => by positivity) _)
        _ = ENNReal.ofReal (C₀ * a j ^ s * Nr ^ p) := by
            rw [hNeq, ENNReal.ofReal_rpow_of_nonneg hNr0 hp0.le,
              ← ENNReal.ofReal_mul (mul_nonneg hC₀0.le (Real.rpow_nonneg
                (Finset.sum_nonneg fun y _ => by positivity) _))]
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg hC₀0.le (Real.rpow_nonneg
      (Finset.sum_nonneg fun y _ => by positivity) _)) (Real.rpow_nonneg hNr0 _))).mp h2
  -- lower bound
  have hax : ∀ j, (m x : ℝ) ≤ a (j + 1) := fun j => by
    refine Finset.single_le_sum (f := fun y => (m y : ℝ)) (fun y _ => by positivity)
      (Finset.mem_filter.mpr ⟨hxF, ?_⟩)
    rcases htL (j + 1) with h1 | h1
    · exact h1
    · omega
  have hmx : m₀ ≤ (m x : ℝ) := hm x
  -- `Nr > 0`
  rcases hNr0.eq_or_lt with hN0 | hNpos
  · exfalso
    have h1 := hslice 1
    rw [← hN0, Real.zero_rpow hp0.ne', mul_zero] at h1
    have h2 : 0 < h 1 ^ p * a (1 + 1) :=
      mul_pos (Real.rpow_pos_of_pos (hh0 1) _) (by linarith [hax 1])
    linarith
  -- De Giorgi
  set K : ℝ := A₀ * (L / Nr) ^ (-p) with hK
  have hK0 : 0 < K := by positivity
  have hrec : ∀ j, a (j + 1 + 1) ≤ K * B ^ (j : ℝ) * a (j + 1) ^ (1 + ε) := by
    intro j
    have h1 := hslice (j + 1)
    have hhj : h (j + 1) ^ (-p) = L ^ (-p) * 4 ^ p * B ^ (j : ℝ) := by
      simp only [hh]
      rw [Real.mul_rpow hLpos.le (by positivity), ← Real.rpow_natCast (1 / 2 : ℝ),
        ← Real.rpow_mul (by norm_num), hB, ← Real.rpow_mul (by norm_num),
        show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
        one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), mul_assoc,
        ← Real.rpow_add (by norm_num)]
      congr 2
      push_cast
      ring
    have hpos : 0 < h (j + 1) ^ p := Real.rpow_pos_of_pos (hh0 _) _
    have e1 : a (j + 1 + 1) ≤ h (j + 1) ^ (-p) * (C₀ * a (j + 1) ^ s * Nr ^ p) := by
      rw [Real.rpow_neg (hh0 _).le, ← div_eq_inv_mul, le_div_iff₀ hpos]
      linarith
    calc a (j + 1 + 1) ≤ h (j + 1) ^ (-p) * (C₀ * a (j + 1) ^ s * Nr ^ p) := e1
      _ = K * B ^ (j : ℝ) * a (j + 1) ^ (1 + ε) := by
          rw [hhj, hK, hA₀, show 1 + ε = s by rw [hε]; ring,
            Real.div_rpow hLpos.le hNpos.le, Real.rpow_neg hLpos.le, Real.rpow_neg hNpos.le]
          field_simp
          try ring
  have hlow := deGiorgi_lower (y := fun j => a (j + 1)) hK0 hB1 hε0
    (hm₀.trans_le hmx) (fun j => hax j) hrec
  -- Chebyshev: `a 1 ≤ (2/L)^b S`
  have hcheb : a 1 ≤ (2 / L) ^ b * S := by
    simp only [ha, hS]
    rw [Finset.mul_sum]
    calc ∑ y ∈ F.filter (fun y => t 1 < |f y|), (m y : ℝ)
        ≤ ∑ y ∈ F.filter (fun y => t 1 < |f y|), (2 / L) ^ b * (|f y| ^ b * (m y : ℝ)) := by
          refine Finset.sum_le_sum fun y hy => ?_
          have hyt := (Finset.mem_filter.mp hy).2
          have ht1 : t 1 = L / 2 := by simp only [ht]; ring
          rw [ht1] at hyt
          have h1 : 1 ≤ (2 / L) ^ b * |f y| ^ b := by
            rw [← Real.mul_rpow (by positivity) (abs_nonneg _)]
            apply Real.one_le_rpow _ hb.le
            rw [div_mul_eq_mul_div, le_div_iff₀ hLpos]
            linarith
          calc (m y : ℝ) = 1 * (m y : ℝ) := (one_mul _).symm
            _ ≤ (2 / L) ^ b * |f y| ^ b * (m y : ℝ) :=
                mul_le_mul_of_nonneg_right h1 (by positivity)
            _ = _ := by ring
      _ ≤ ∑ y ∈ F, (2 / L) ^ b * (|f y| ^ b * (m y : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun y _ _ => by positivity
  -- algebra
  have hKe : K ^ (-1 / ε) * B ^ (-1 / ε ^ 2) = c₀ * (L / Nr) ^ (p / ε) := by
    rw [hK, Real.mul_rpow hA₀0.le (by positivity), ← Real.rpow_mul (by positivity),
      show -p * (-1 / ε) = p / ε by ring, hc₀]
    ring
  rw [hKe] at hlow
  have hmain : c₀ * (L / Nr) ^ (p / ε) < (2 / L) ^ b * S := lt_of_lt_of_le hlow hcheb
  have hLγ : L ^ γ < c₀⁻¹ * 2 ^ b * S * Nr ^ (p / ε) := by
    rw [Real.div_rpow hLpos.le hNpos.le, Real.div_rpow (by norm_num) hLpos.le] at hmain
    have hNpe : 0 < Nr ^ (p / ε) := Real.rpow_pos_of_pos hNpos _
    have hLb : 0 < L ^ b := Real.rpow_pos_of_pos hLpos _
    have e : L ^ γ = L ^ (p / ε) * L ^ b := by rw [hγ, Real.rpow_add hLpos]
    rw [e]
    have h3 : c₀ * L ^ (p / ε) * L ^ b < 2 ^ b * S * Nr ^ (p / ε) := by
      have := mul_lt_mul_of_pos_right hmain (mul_pos hNpe hLb)
      field_simp at this
      linarith
    calc L ^ (p / ε) * L ^ b = c₀⁻¹ * (c₀ * L ^ (p / ε) * L ^ b) := by field_simp
      _ < c₀⁻¹ * (2 ^ b * S * Nr ^ (p / ε)) := mul_lt_mul_of_pos_left h3 (inv_pos.mpr hc₀0)
      _ = _ := by ring
  have hfin : L ≤ Cf * Nr ^ θ * S ^ ((1 - θ) / b) := by
    have h4 : L = (L ^ γ) ^ (1 / γ) := by
      rw [← Real.rpow_mul hLpos.le, mul_one_div_cancel hγ0.ne', Real.rpow_one]
    rw [h4]
    calc (L ^ γ) ^ (1 / γ) ≤ (c₀⁻¹ * 2 ^ b * S * Nr ^ (p / ε)) ^ (1 / γ) :=
          Real.rpow_le_rpow (by positivity) hLγ.le (by positivity)
      _ = Cf * Nr ^ θ * S ^ ((1 - θ) / b) := by
          rw [Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by positivity) hS0, ← Real.rpow_mul hNr0, hCf, h1θ, hθγ,
            show p / ε * (1 / γ) = p / ε / γ by ring]
          ring
  exact hfin


/-- [T2] `thm:abstract-GN` in the supercritical case `pα > δ` with finite `a ≥ b`
(finitely supported `f`): `‖f‖_a ≤ C ‖f‖_b^{1-θ} 𝒩_{p,1}(f)^θ` with `θ = θ_b (1 - b/a)`, which
is the value of `θ` given by `eq:abstract-GN-parameters`. From the `L^∞` estimate by
`∑ |f|^a m ≤ ‖f‖_∞^{a-b} ∑ |f|^b m`. -/
theorem gn_of_P_super_fin {k : ℕ → V → V → ℝ≥0∞} (hk : IsAveraging m k)
    {p α δ CU m₀ b a : ℝ} (hp : 1 ≤ p) (hα : 0 < α) (hδ : 0 < δ) (hsup : δ < p * α) (hb : 0 < b)
    (hab : b ≤ a) (hCU : 0 < CU)
    (hU : ∀ n : ℕ, 1 ≤ n → ∀ x y, k n x y ≤ ENNReal.ofReal (CU * (n : ℝ) ^ (-δ)))
    (hm₀ : 0 < m₀) (hm : ∀ x, m₀ ≤ (m x : ℝ)) (hP : PropP m k p α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : V → ℝ) (F : Finset V), (∀ y, f y ≠ 0 → y ∈ F) →
      Nfun m k p 1 f ≠ ⊤ →
      (∑ y ∈ F, |f y| ^ a * (m y : ℝ)) ^ (1 / a) ≤
        C * (Nfun m k p 1 f).toReal ^ (p * δ / (p * δ + b * (p * α - δ)) * (1 - b / a)) *
          (∑ y ∈ F, |f y| ^ b * (m y : ℝ)) ^
            ((1 - p * δ / (p * δ + b * (p * α - δ)) * (1 - b / a)) / b) := by
  obtain ⟨C, hC0, hC⟩ := linfty_of_P_super_fin hk hp hα hδ hsup hb hCU hU hm₀ hm hP
  have ha : 0 < a := lt_of_lt_of_le hb hab
  set θb := p * δ / (p * δ + b * (p * α - δ)) with hθb
  have hden : 0 < p * δ + b * (p * α - δ) := by nlinarith
  have hθb0 : 0 ≤ θb := div_nonneg (by positivity) hden.le
  have hθb1 : θb ≤ 1 := by
    rw [hθb, div_le_one hden]
    nlinarith
  have hba : 0 ≤ 1 - b / a := by
    rw [sub_nonneg, div_le_one ha]
    exact hab
  refine ⟨C ^ (1 - b / a), by positivity, fun f F hF hN => ?_⟩
  set N := (Nfun m k p 1 f).toReal with hNdef
  set Sb := ∑ y ∈ F, |f y| ^ b * (m y : ℝ) with hSb
  have hN0 : 0 ≤ N := ENNReal.toReal_nonneg
  have hSb0 : 0 ≤ Sb := Finset.sum_nonneg fun y _ => by positivity
  set M := C * N ^ θb * Sb ^ ((1 - θb) / b) with hM
  have hM0 : 0 ≤ M := by positivity
  have hfM : ∀ y, |f y| ≤ M := fun y => hC f F hF hN y
  have hsum : ∑ y ∈ F, |f y| ^ a * (m y : ℝ) ≤ M ^ (a - b) * Sb := by
    rw [hSb, Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    have e : |f y| ^ a = |f y| ^ (a - b) * |f y| ^ b := by
      rw [← Real.rpow_add' (abs_nonneg _) (by linarith : a - b + b ≠ 0)]
      ring_nf
    rw [e, mul_assoc]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _) (hfM y)
      (by linarith)) (by positivity)
  calc (∑ y ∈ F, |f y| ^ a * (m y : ℝ)) ^ (1 / a)
      ≤ (M ^ (a - b) * Sb) ^ (1 / a) :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun y _ => by positivity) hsum (by positivity)
    _ = C ^ (1 - b / a) * N ^ (θb * (1 - b / a)) * Sb ^ ((1 - θb * (1 - b / a)) / b) := by
        rw [Real.mul_rpow (by positivity) hSb0, ← Real.rpow_mul hM0, hM,
          Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hC0 (by positivity),
          ← Real.rpow_mul hN0, ← Real.rpow_mul hSb0]
        have e1 : (a - b) * (1 / a) = 1 - b / a := by field_simp
        have hne : (1 - θb) / b * (1 - b / a) + 1 / a ≠ 0 := by
          have : 0 ≤ (1 - θb) / b * (1 - b / a) :=
            mul_nonneg (div_nonneg (by linarith) hb.le) hba
          have : 0 < 1 / a := by positivity
          linarith
        have e2 : (1 - θb) / b * (1 - b / a) + 1 / a = (1 - θb * (1 - b / a)) / b := by
          field_simp
          ring
        rw [e1, mul_assoc (C ^ (1 - b / a) * N ^ (θb * (1 - b / a))), ← Real.rpow_add' hSb0 hne, e2]

theorem memEllp_of_finsupp {p : ℝ} (hp : 0 < p) {f : V → ℝ} (F : Finset V)
    (hF : ∀ y, f y ≠ 0 → y ∈ F) : MemEllp m p f := by
  unfold MemEllp ellpNorm
  apply ENNReal.rpow_lt_top_of_nonneg (one_div_pos.mpr hp).le
  rw [tsum_eq_sum (s := F) (fun y hy => by
    have : f y = 0 := by
      by_contra h
      exact hy (hF y h)
    simp [this, ENNReal.zero_rpow_of_pos hp])]
  exact ENNReal.sum_ne_top.mpr fun y _ => ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top) ENNReal.coe_ne_top

/-- [T2] `eq:abstract-critical-GN`-type inequality in the critical case `p = 1`, `α = δ`, for
finite `a ≥ b` (finitely supported `f`): `‖f‖_a ≤ C 𝒩_{1,1}(f)^{1-b/a} ‖f‖_b^{b/a}`. -/
theorem gn_of_P_critical_one [Countable V] {k : ℕ → V → V → ℝ≥0∞} (hk : IsAveraging m k)
    {α CU m₀ a b : ℝ} (hα : 0 < α) (hb : 0 < b) (hab : b ≤ a) (hCU : 0 < CU)
    (hU : ∀ n : ℕ, 1 ≤ n → ∀ x y, k n x y ≤ ENNReal.ofReal (CU * (n : ℝ) ^ (-α)))
    (hm₀ : 0 < m₀) (hm : ∀ x, m₀ ≤ (m x : ℝ)) (hP : PropP m k 1 α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : V → ℝ) (F : Finset V), (∀ y, f y ≠ 0 → y ∈ F) →
      Nfun m k 1 1 f ≠ ⊤ →
      (∑ y ∈ F, |f y| ^ a * (m y : ℝ)) ^ (1 / a) ≤
        C * (Nfun m k 1 1 f).toReal ^ (1 - b / a) * (∑ y ∈ F, |f y| ^ b * (m y : ℝ)) ^ (1 / a) := by
  obtain ⟨C, hC⟩ := linfty_of_P_critical hk hα hCU hU hm₀ hm hP
  have ha : 0 < a := lt_of_lt_of_le hb hab
  have hba : 0 ≤ 1 - b / a := by
    rw [sub_nonneg, div_le_one ha]
    exact hab
  refine ⟨(C : ℝ) ^ (1 - b / a), by positivity, fun f F hF hN => ?_⟩
  set N := (Nfun m k 1 1 f).toReal with hNdef
  set Sb := ∑ y ∈ F, |f y| ^ b * (m y : ℝ) with hSb
  have hN0 : 0 ≤ N := ENNReal.toReal_nonneg
  have hSb0 : 0 ≤ Sb := Finset.sum_nonneg fun y _ => by positivity
  have hf1 := memEllp_of_finsupp (m := m) one_pos F hF
  have hfM : ∀ y, |f y| ≤ C * N := by
    intro y
    have h := hC f hf1 y
    have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hN) h
    rwa [ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_mul, ENNReal.coe_toReal] at h'
  have hsum : ∑ y ∈ F, |f y| ^ a * (m y : ℝ) ≤ (C * N) ^ (a - b) * Sb := by
    rw [hSb, Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    have e : |f y| ^ a = |f y| ^ (a - b) * |f y| ^ b := by
      rw [← Real.rpow_add' (abs_nonneg _) (by linarith : a - b + b ≠ 0)]
      ring_nf
    rw [e, mul_assoc]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _) (hfM y)
      (by linarith)) (by positivity)
  calc (∑ y ∈ F, |f y| ^ a * (m y : ℝ)) ^ (1 / a)
      ≤ ((C * N) ^ (a - b) * Sb) ^ (1 / a) :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun y _ => by positivity) hsum (by positivity)
    _ = (C : ℝ) ^ (1 - b / a) * N ^ (1 - b / a) * Sb ^ (1 / a) := by
        rw [Real.mul_rpow (by positivity) hSb0, ← Real.rpow_mul (by positivity),
          Real.mul_rpow (by positivity) hN0]
        congr 3 <;> field_simp

/-- [T2] `eq:abstract-critical-GN` (critical case `pα = δ`), for finitely supported `f` and
`a ≥ b + p`: `‖f‖_a ≤ C 𝒩_{p,1}(f)^{1-b/a} ‖f‖_b^{b/a}`. Dyadic slicing: with
`X_j = ℓ_j^a m(g ≥ ℓ_j)`, `Y_j = ℓ_j^b m(g ≥ ℓ_j)`, the level estimate gives
`2^{-a} X_j ≤ C X_{j+1}^σ Y_{j+1}^τ 𝒩(g_j)^p` with `σ + τ = 1`, `τ = p/(a-b)`, and the truncation
property `∑ 𝒩(g_j)^p ≤ 𝒩(g)^p` closes the estimate. -/
theorem gn_critical_fin {k : ℕ → V → V → ℝ≥0∞} (hk : IsAveraging m k) {p α δ CU m₀ a e : ℝ}
    (hp : 1 ≤ p) (hα : 0 < α) (hcrit : p * α = δ) (he : 0 < e) (hae : e + p ≤ a)
    (hCU : 0 < CU)
    (hU : ∀ n : ℕ, 1 ≤ n → ∀ x y, k n x y ≤ ENNReal.ofReal (CU * (n : ℝ) ^ (-δ)))
    (hm₀ : 0 < m₀) (hm : ∀ x, m₀ ≤ (m x : ℝ)) (hP : PropP m k p α) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : V → ℝ, (Function.support f).Finite →
      ellpNorm m a f ≤ C * Nfun m k p 1 f ^ (1 - e / a) * ellpNorm m e f ^ (e / a) := by
  have hp0 : 0 < p := by linarith
  have hδ : 0 < δ := by rw [← hcrit]; positivity
  have ha : 0 < a := by linarith
  have hae' : 0 < a - e := by linarith
  obtain ⟨C₀, hC₀0, hlev⟩ := level_estimate hk hp hα hδ hCU hU hm₀ hm hP
  have hs1 : p * α / δ = 1 := by rw [hcrit, div_self hδ.ne']
  set C₁ := C₀ + 1 with hC₁
  have hC₁0 : 0 < C₁ := by linarith
  set σ := (a - e - p) / (a - e) with hσ
  set τ := p / (a - e) with hτ
  have hσ0 : 0 ≤ σ := div_nonneg (by linarith) hae'.le
  have hτ0 : 0 < τ := div_pos hp0 hae'
  have hστ : σ + τ = 1 := by rw [hσ, hτ]; field_simp; ring
  have hexp : a * σ + e * τ = a - p := by rw [hσ, hτ]; field_simp; ring
  have hea : 0 < 1 - e / a := by rw [sub_pos, div_lt_one ha]; linarith
  set ce : ℝ≥0∞ := (1 - ENNReal.ofReal (2 ^ (-e)))⁻¹ with hce
  have hr1 : ENNReal.ofReal (2 ^ (-e)) < 1 := by
    rw [ENNReal.ofReal_lt_one]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hcet : ce ≠ ⊤ := ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hr1).ne'
  set D : ℝ≥0∞ := ENNReal.ofReal (2 ^ a * C₁) ^ (1 / τ) with hD
  have hDt : D ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  set K : ℝ≥0∞ := (ENNReal.ofReal (2 ^ a) * D * ce) ^ (1 / a) with hK
  have hKt : K ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity)
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hDt) hcet)
  refine ⟨K, hKt, fun f hf => ?_⟩
  -- reduce to `g = |f|`
  set g : V → ℝ := fun x => |f x| with hgdef
  have hg0 : ∀ x, 0 ≤ g x := fun x => abs_nonneg _
  have hgf : ∀ r, ellpNorm m r f = ellpNorm m r g := fun r => by
    unfold ellpNorm
    simp only [hgdef, abs_abs]
  have hNg : Nfun m k p 1 g ≤ Nfun m k p 1 f := by
    have h := Nfun_comp_le (m := m) k (p := p) hp0 lipschitzWith_one_norm 1 f
    have e' : (fun x : ℝ => ‖x‖) ∘ f = g := by
      funext x
      simp [hgdef, Real.norm_eq_abs]
    rw [e', ENNReal.coe_one, one_mul] at h
    exact h
  rw [hgf a, hgf e]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (ENNReal.rpow_le_rpow hNg hea.le) (zero_le)) (zero_le))
  have hgfin : (Function.support g).Finite := by
    have : Function.support g = Function.support f := by
      ext x
      simp [hgdef]
    rw [this]
    exact hf
  set Fs := hgfin.toFinset with hFs
  have hmemFs : ∀ x, x ∈ Fs ↔ g x ≠ 0 := fun x => by
    rw [hFs, Set.Finite.mem_toFinset, Function.mem_support]
  set N := Nfun m k p 1 g with hN
  -- levels
  set Mx : ℝ := 1 + ∑ x ∈ Fs, g x with hMx
  have hMx0 : 0 < Mx := by
    have := Finset.sum_nonneg (fun x (_ : x ∈ Fs) => hg0 x)
    linarith
  have hgM : ∀ x, g x < Mx := by
    intro x
    by_cases hx : x ∈ Fs
    · have := Finset.single_le_sum (fun y (_ : y ∈ Fs) => hg0 y) hx
      linarith
    · have : g x = 0 := by
        by_contra h
        exact hx ((hmemFs x).mpr h)
      linarith
  set ℓ : ℕ → ℝ := fun j => Mx / 2 ^ j with hℓ
  have hℓ0 : ∀ j, 0 < ℓ j := fun j => by positivity
  have hℓs : ∀ j, ℓ j = 2 * ℓ (j + 1) := fun j => lev_succ Mx j
  set μ : ℕ → ℝ := fun j => ∑ x ∈ Fs.filter (fun x => ℓ j ≤ g x), (m x : ℝ) with hμ
  have hμ0 : ∀ j, 0 ≤ μ j := fun j => Finset.sum_nonneg fun x _ => by positivity
  set B : ℝ := ∑ x ∈ Fs, (m x : ℝ) with hB
  have hμB : ∀ j, μ j ≤ B := fun j =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun x _ _ => by positivity
  set G : ℕ → V → ℝ := fun j x => dslice Mx j (g x) with hG
  -- per-slice estimate (critical: exponent `pα/δ = 1`)
  have hslice : ∀ j, ENNReal.ofReal (ℓ (j + 1) ^ p * μ j) ≤
      ENNReal.ofReal (C₁ * μ (j + 1)) * Nfun m k p 1 (G j) ^ p := by
    intro j
    set Fj := Fs.filter (fun x => ℓ (j + 1) < g x) with hFj
    have h := hlev (G j) Fj (ℓ (j + 1)) (hℓ0 _) (fun x => dslice_nonneg _ _ _)
      (fun x => dslice_le hMx0.le j _) (fun x hx => by
        have h1 := lt_of_dslice_ne_zero j hx
        refine Finset.mem_filter.mpr ⟨(hmemFs x).mpr ?_, h1⟩
        have := hℓ0 (j + 1)
        exact (lt_trans this h1).ne')
    rw [hs1, Real.rpow_one] at h
    have hsub1 : μ j ≤ ∑ x ∈ Fj.filter (fun x => ℓ (j + 1) ≤ G j x), (m x : ℝ) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ => by positivity
      intro x hx
      obtain ⟨hxF, hxl⟩ := Finset.mem_filter.mp hx
      have hlt : ℓ (j + 1) < g x := by
        have := hℓs j
        have := hℓ0 (j + 1)
        linarith
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hxF, hlt⟩, ?_⟩
      rw [hG]
      exact (dslice_eq_top hMx0.le j hxl).ge
    have hsub2 : ∑ x ∈ Fj, (m x : ℝ) ≤ μ (j + 1) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ => by positivity
      intro x hx
      obtain ⟨hxF, hxl⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hxF, hxl.le⟩
    calc ENNReal.ofReal (ℓ (j + 1) ^ p * μ j)
        ≤ ENNReal.ofReal (ℓ (j + 1) ^ p *
            ∑ x ∈ Fj.filter (fun x => ℓ (j + 1) ≤ G j x), (m x : ℝ)) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hsub1
            (Real.rpow_nonneg (hℓ0 _).le _))
      _ ≤ ENNReal.ofReal (C₀ * ∑ x ∈ Fj, (m x : ℝ)) * Nfun m k p 1 (G j) ^ p := h
      _ ≤ ENNReal.ofReal (C₁ * μ (j + 1)) * Nfun m k p 1 (G j) ^ p := by
          apply mul_le_mul_of_nonneg_right _ (zero_le)
          apply ENNReal.ofReal_le_ofReal
          exact mul_le_mul (by linarith) hsub2 (Finset.sum_nonneg fun x _ => by positivity)
            hC₁0.le
  set X : ℕ → ℝ := fun j => ℓ j ^ a * μ j with hX
  set Y : ℕ → ℝ := fun j => ℓ j ^ e * μ j with hY
  have hX0 : ∀ j, 0 ≤ X j := fun j => mul_nonneg (Real.rpow_nonneg (hℓ0 j).le _) (hμ0 j)
  have hY0 : ∀ j, 0 ≤ Y j := fun j => mul_nonneg (Real.rpow_nonneg (hℓ0 j).le _) (hμ0 j)
  set TX : ℝ≥0∞ := ∑' j, ENNReal.ofReal (X j) with hTX
  set TY : ℝ≥0∞ := ∑' j, ENNReal.ofReal (Y j) with hTY
  -- step
  have hstep : ∀ j, ENNReal.ofReal (2 ^ (-a) * X j) ≤
      ENNReal.ofReal C₁ * TX ^ σ * TY ^ τ * Nfun m k p 1 (G j) ^ p := by
    intro j
    have hl := hℓ0 (j + 1)
    have e1 : 2 ^ (-a) * X j = ℓ (j + 1) ^ (a - p) * (ℓ (j + 1) ^ p * μ j) := by
      simp only [hX]
      have h2 : (2 : ℝ) ^ (-a) * (2 * ℓ (j + 1)) ^ a = ℓ (j + 1) ^ a := by
        rw [Real.mul_rpow (by norm_num) hl.le, ← mul_assoc, ← Real.rpow_add (by norm_num),
          neg_add_cancel, Real.rpow_zero, one_mul]
      have h3 : ℓ (j + 1) ^ a = ℓ (j + 1) ^ (a - p) * ℓ (j + 1) ^ p := by
        rw [← Real.rpow_add hl]
        ring_nf
      rw [hℓs j, ← mul_assoc, h2, h3]
      ring
    have e2 : ℓ (j + 1) ^ (a - p) * μ (j + 1) = X (j + 1) ^ σ * Y (j + 1) ^ τ := by
      simp only [hX, hY]
      rw [Real.mul_rpow (Real.rpow_nonneg hl.le _) (hμ0 _),
        Real.mul_rpow (Real.rpow_nonneg hl.le _) (hμ0 _), ← Real.rpow_mul hl.le,
        ← Real.rpow_mul hl.le]
      calc ℓ (j + 1) ^ (a - p) * μ (j + 1)
          = ℓ (j + 1) ^ (a * σ + e * τ) * μ (j + 1) ^ (σ + τ) := by
            rw [hexp, hστ, Real.rpow_one]
        _ = _ := by
            rw [Real.rpow_add hl, Real.rpow_add' (hμ0 _) (by rw [hστ]; norm_num)]
            ring
    have hTX1 : ENNReal.ofReal (X (j + 1)) ≤ TX :=
      ENNReal.le_tsum (f := fun j => ENNReal.ofReal (X j)) (j + 1)
    have hTY1 : ENNReal.ofReal (Y (j + 1)) ≤ TY :=
      ENNReal.le_tsum (f := fun j => ENNReal.ofReal (Y j)) (j + 1)
    calc ENNReal.ofReal (2 ^ (-a) * X j)
        = ENNReal.ofReal (ℓ (j + 1) ^ (a - p)) * ENNReal.ofReal (ℓ (j + 1) ^ p * μ j) := by
          rw [e1, ENNReal.ofReal_mul (Real.rpow_nonneg hl.le _)]
      _ ≤ ENNReal.ofReal (ℓ (j + 1) ^ (a - p)) *
            (ENNReal.ofReal (C₁ * μ (j + 1)) * Nfun m k p 1 (G j) ^ p) := by
          gcongr
          exact hslice j
      _ = ENNReal.ofReal C₁ * ENNReal.ofReal (ℓ (j + 1) ^ (a - p) * μ (j + 1)) *
            Nfun m k p 1 (G j) ^ p := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hl.le _),
            ← ENNReal.ofReal_mul hC₁0.le]
          congr 2
          ring
      _ = ENNReal.ofReal C₁ * (ENNReal.ofReal (X (j + 1)) ^ σ * ENNReal.ofReal (Y (j + 1)) ^ τ) *
            Nfun m k p 1 (G j) ^ p := by
          rw [e2, ENNReal.ofReal_mul (Real.rpow_nonneg (hX0 _) _),
            ENNReal.ofReal_rpow_of_nonneg (hX0 _) hσ0, ENNReal.ofReal_rpow_of_nonneg (hY0 _) hτ0.le]
      _ ≤ ENNReal.ofReal C₁ * (TX ^ σ * TY ^ τ) * Nfun m k p 1 (G j) ^ p := by
          gcongr
      _ = ENNReal.ofReal C₁ * TX ^ σ * TY ^ τ * Nfun m k p 1 (G j) ^ p := by ring
  -- summed inequality
  have hsum : ENNReal.ofReal (2 ^ (-a)) * TX ≤ ENNReal.ofReal C₁ * TX ^ σ * TY ^ τ * N ^ p := by
    calc ENNReal.ofReal (2 ^ (-a)) * TX = ∑' j, ENNReal.ofReal (2 ^ (-a) * X j) := by
          rw [hTX, ← ENNReal.tsum_mul_left]
          refine tsum_congr fun j => ?_
          rw [ENNReal.ofReal_mul (p := 2 ^ (-a)) (by positivity)]
      _ ≤ ∑' j, ENNReal.ofReal C₁ * TX ^ σ * TY ^ τ * Nfun m k p 1 (G j) ^ p :=
          ENNReal.tsum_le_tsum hstep
      _ = ENNReal.ofReal C₁ * TX ^ σ * TY ^ τ * ∑' j, Nfun m k p 1 (G j) ^ p :=
          ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal C₁ * TX ^ σ * TY ^ τ * N ^ p := by
          gcongr
          exact tsum_Nfun_dslice_le k hMx0.le hp 1 g
  -- `TX < ∞`
  have hra : ENNReal.ofReal (2 ^ (-a)) < 1 := by
    rw [ENNReal.ofReal_lt_one]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hTXt : TX ≠ ⊤ := by
    have hle : ∀ j, ENNReal.ofReal (X j) ≤
        ENNReal.ofReal (Mx ^ a * B) * ENNReal.ofReal (2 ^ (-a)) ^ j := by
      intro j
      rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have e' : ℓ j ^ a = Mx ^ a * (2 ^ (-a)) ^ j := by
        simp only [hℓ]
        rw [Real.div_rpow hMx0.le (by positivity), ← Real.rpow_natCast, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num), div_eq_mul_inv,
          ← Real.rpow_neg (by norm_num)]
        ring_nf
      simp only [hX]
      rw [e']
      calc Mx ^ a * (2 ^ (-a)) ^ j * μ j ≤ Mx ^ a * (2 ^ (-a)) ^ j * B :=
            mul_le_mul_of_nonneg_left (hμB j) (by positivity)
        _ = Mx ^ a * B * (2 ^ (-a)) ^ j := by ring
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hle)
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hra).ne')
  -- layer cake identity for `T(ρ) = ∑_j ℓ_j^ρ μ_j`
  have hTx : ∀ ρ : ℝ, ∑' j, ENNReal.ofReal (ℓ j ^ ρ * μ j) =
      ∑ x ∈ Fs, ∑' j, (if ℓ j ≤ g x then ENNReal.ofReal (ℓ j ^ ρ) * (m x : ℝ≥0∞) else 0) := by
    intro ρ
    rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
    refine tsum_congr fun j => ?_
    simp only [hμ]
    rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun x _ =>
      mul_nonneg (Real.rpow_nonneg (hℓ0 j).le _) (by positivity)), Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs
    · rw [ENNReal.ofReal_mul (Real.rpow_nonneg (hℓ0 j).le _), ENNReal.ofReal_coe_nnreal]
    · rfl
  have hfind : ∀ x ∈ Fs, ∃ j, ℓ j ≤ g x := by
    intro x hx
    have hgx : 0 < g x := lt_of_le_of_ne (hg0 x) (Ne.symm ((hmemFs x).mp hx))
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (Mx / g x) (by norm_num : (1 : ℝ) < 2)
    refine ⟨j, ?_⟩
    simp only [hℓ]
    rw [div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ hgx] at hj
    linarith
  -- `‖g‖_a^a ≤ 2^a TX`
  have hlayer : ellpNorm m a g ^ a ≤ ENNReal.ofReal (2 ^ a) * TX := by
    rw [ellpNorm, ← ENNReal.rpow_mul, one_div_mul_cancel ha.ne', ENNReal.rpow_one]
    rw [tsum_eq_sum (s := Fs) (fun x hx => by
      have : g x = 0 := by
        by_contra h
        exact hx ((hmemFs x).mpr h)
      simp [this, ENNReal.zero_rpow_of_pos ha])]
    rw [hTX, show (fun j => ENNReal.ofReal (X j)) = fun j => ENNReal.ofReal (ℓ j ^ a * μ j) from
      rfl, hTx a, Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx => ?_
    have hex := hfind x hx
    set j₀ := Nat.find hex with hj₀
    have hj₀spec : ℓ j₀ ≤ g x := Nat.find_spec hex
    have hj₀pos : j₀ ≠ 0 := by
      intro h0
      rw [h0] at hj₀spec
      simp only [hℓ, pow_zero, div_one] at hj₀spec
      linarith [hgM x]
    obtain ⟨i, hi⟩ : ∃ i, j₀ = i + 1 := ⟨j₀ - 1, by omega⟩
    have hlt : g x < ℓ i := by
      have := Nat.find_min hex (show i < j₀ by omega)
      push_neg at this
      exact this
    have hlt' : g x < 2 * ℓ j₀ := by
      rw [hi]
      have := hℓs i
      linarith
    calc ENNReal.ofReal |g x| ^ a * (m x : ℝ≥0∞)
        ≤ ENNReal.ofReal ((2 * ℓ j₀) ^ a) * (m x : ℝ≥0∞) := by
          gcongr
          rw [abs_of_nonneg (hg0 x), ENNReal.ofReal_rpow_of_nonneg (hg0 x) ha.le]
          exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (hg0 x) hlt'.le ha.le)
      _ = ENNReal.ofReal (2 ^ a) * (ENNReal.ofReal (ℓ j₀ ^ a) * (m x : ℝ≥0∞)) := by
          rw [Real.mul_rpow (by norm_num) (hℓ0 _).le, ENNReal.ofReal_mul (by positivity), mul_assoc]
      _ ≤ ENNReal.ofReal (2 ^ a) * ∑' j, (if ℓ j ≤ g x then
            ENNReal.ofReal (ℓ j ^ a) * (m x : ℝ≥0∞) else 0) := by
          gcongr
          refine le_trans (le_of_eq ?_) (ENNReal.le_tsum (f := fun j => if ℓ j ≤ g x then
            ENNReal.ofReal (ℓ j ^ a) * (m x : ℝ≥0∞) else 0) j₀)
          simp only [if_pos hj₀spec]
  -- `TY ≤ c_e ‖g‖_e^e`
  have hrev : TY ≤ ce * ellpNorm m e g ^ e := by
    rw [ellpNorm, ← ENNReal.rpow_mul, one_div_mul_cancel he.ne', ENNReal.rpow_one]
    rw [tsum_eq_sum (s := Fs) (fun x hx => by
      have : g x = 0 := by
        by_contra h
        exact hx ((hmemFs x).mpr h)
      simp [this, ENNReal.zero_rpow_of_pos he])]
    rw [hTY, show (fun j => ENNReal.ofReal (Y j)) = fun j => ENNReal.ofReal (ℓ j ^ e * μ j) from
      rfl, hTx e, Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx => ?_
    have hex := hfind x hx
    set j₀ := Nat.find hex with hj₀
    have hj₀spec : ℓ j₀ ≤ g x := Nat.find_spec hex
    set F : ℕ → ℝ≥0∞ := fun j => if ℓ j ≤ g x then ENNReal.ofReal (ℓ j ^ e) * (m x : ℝ≥0∞)
      else 0 with hF
    have hsplit := (ENNReal.summable (f := fun i => F (i + j₀))).sum_add_tsum_nat_add'
    have hzero : ∑ i ∈ Finset.range j₀, F i = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hmin := Nat.find_min hex (Finset.mem_range.mp hi)
      simp only [hF, if_neg hmin]
    rw [← hsplit, hzero, zero_add]
    have hterm : ∀ i, F (i + j₀) ≤ ENNReal.ofReal (|g x| ^ e) * (m x : ℝ≥0∞) *
        ENNReal.ofReal (2 ^ (-e)) ^ i := by
      intro i
      have hl : ℓ (i + j₀) = ℓ j₀ / 2 ^ i := by
        simp only [hℓ]
        rw [pow_add]
        field_simp
      have hle : ℓ (i + j₀) ≤ g x / 2 ^ i := by
        rw [hl]
        exact div_le_div_of_nonneg_right hj₀spec (by positivity)
      have hpow : ℓ (i + j₀) ^ e ≤ |g x| ^ e * (2 ^ (-e)) ^ i := by
        calc ℓ (i + j₀) ^ e ≤ (g x / 2 ^ i) ^ e :=
              Real.rpow_le_rpow (hℓ0 _).le hle he.le
          _ = |g x| ^ e * (2 ^ (-e)) ^ i := by
              rw [abs_of_nonneg (hg0 x), Real.div_rpow (hg0 x) (by positivity),
                ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
                ← Real.rpow_mul (by norm_num), div_eq_mul_inv, ← Real.rpow_neg (by norm_num)]
              ring_nf
      simp only [hF]
      split_ifs
      · rw [← ENNReal.ofReal_pow (by positivity), mul_right_comm,
          ← ENNReal.ofReal_mul (by positivity)]
        exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hpow) (by positivity)
      · exact zero_le
    calc ∑' i, F (i + j₀) ≤ ∑' i, ENNReal.ofReal (|g x| ^ e) * (m x : ℝ≥0∞) *
          ENNReal.ofReal (2 ^ (-e)) ^ i := ENNReal.tsum_le_tsum hterm
      _ = ce * (ENNReal.ofReal |g x| ^ e * (m x : ℝ≥0∞)) := by
          rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, hce,
            ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) he.le]
          ring
  -- conclusion
  by_cases hTX0 : TX = 0
  · have h0 : ellpNorm m a g ^ a = 0 := by
      have := hlayer
      rw [hTX0, mul_zero] at this
      exact le_antisymm this (zero_le)
    have : ellpNorm m a g = 0 := by
      rcases (ENNReal.rpow_eq_zero_iff).mp h0 with ⟨h, _⟩ | ⟨_, h⟩
      · exact h
      · linarith
    rw [this]
    exact zero_le
  have hTXs0 : TX ^ σ ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hTX0) hTXt).ne'
  have hTXst : TX ^ σ ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hσ0 hTXt
  have hTXsplit : TX = TX ^ σ * TX ^ τ := by
    rw [← ENNReal.rpow_add _ _ hTX0 hTXt, hστ, ENNReal.rpow_one]
  have h1 : TX ^ τ ≤ ENNReal.ofReal (2 ^ a * C₁) * TY ^ τ * N ^ p := by
    have h' : TX ^ σ * (ENNReal.ofReal (2 ^ (-a)) * TX ^ τ) ≤
        TX ^ σ * (ENNReal.ofReal C₁ * TY ^ τ * N ^ p) := by
      calc TX ^ σ * (ENNReal.ofReal (2 ^ (-a)) * TX ^ τ)
          = ENNReal.ofReal (2 ^ (-a)) * (TX ^ σ * TX ^ τ) := by ring
        _ = ENNReal.ofReal (2 ^ (-a)) * TX := by rw [← hTXsplit]
        _ ≤ ENNReal.ofReal C₁ * TX ^ σ * TY ^ τ * N ^ p := hsum
        _ = TX ^ σ * (ENNReal.ofReal C₁ * TY ^ τ * N ^ p) := by ring
    have h2 := (ENNReal.mul_le_mul_iff_right hTXs0 hTXst).mp h'
    have e' : ENNReal.ofReal (2 ^ a) * ENNReal.ofReal (2 ^ (-a)) = 1 := by
      rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add (by norm_num), add_neg_cancel,
        Real.rpow_zero, ENNReal.ofReal_one]
    calc TX ^ τ = ENNReal.ofReal (2 ^ a) * (ENNReal.ofReal (2 ^ (-a)) * TX ^ τ) := by
          rw [← mul_assoc, e', one_mul]
      _ ≤ ENNReal.ofReal (2 ^ a) * (ENNReal.ofReal C₁ * TY ^ τ * N ^ p) := by gcongr
      _ = ENNReal.ofReal (2 ^ a * C₁) * TY ^ τ * N ^ p := by
          rw [ENNReal.ofReal_mul (by positivity)]
          ring
  have hinv : 0 ≤ 1 / τ := (one_div_pos.mpr hτ0).le
  have h2 : TX ≤ D * TY * N ^ (a - e) := by
    calc TX = (TX ^ τ) ^ (1 / τ) := by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel hτ0.ne', ENNReal.rpow_one]
      _ ≤ (ENNReal.ofReal (2 ^ a * C₁) * TY ^ τ * N ^ p) ^ (1 / τ) :=
          ENNReal.rpow_le_rpow h1 hinv
      _ = D * TY * N ^ (a - e) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hinv, ENNReal.mul_rpow_of_nonneg _ _ hinv,
            ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_one_div_cancel hτ0.ne', ENNReal.rpow_one,
            hD]
          congr 2
          rw [hτ]
          field_simp
  have h3 : ellpNorm m a g ^ a ≤ (ENNReal.ofReal (2 ^ a) * D * ce) *
      (N ^ (a - e) * ellpNorm m e g ^ e) := by
    calc ellpNorm m a g ^ a ≤ ENNReal.ofReal (2 ^ a) * TX := hlayer
      _ ≤ ENNReal.ofReal (2 ^ a) * (D * TY * N ^ (a - e)) := by gcongr
      _ ≤ ENNReal.ofReal (2 ^ a) * (D * (ce * ellpNorm m e g ^ e) * N ^ (a - e)) := by gcongr
      _ = _ := by ring
  have hia : 0 ≤ 1 / a := (one_div_pos.mpr ha).le
  calc ellpNorm m a g = (ellpNorm m a g ^ a) ^ (1 / a) := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel ha.ne', ENNReal.rpow_one]
    _ ≤ ((ENNReal.ofReal (2 ^ a) * D * ce) * (N ^ (a - e) * ellpNorm m e g ^ e)) ^ (1 / a) :=
        ENNReal.rpow_le_rpow h3 hia
    _ = K * N ^ (1 - e / a) * ellpNorm m e g ^ (e / a) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hia, ENNReal.mul_rpow_of_nonneg (N ^ (a - e)) _ hia,
          ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← hK,
          show (a - e) * (1 / a) = 1 - e / a by field_simp, show e * (1 / a) = e / a by ring,
          mul_assoc]

/-- [T2] `eq:abstract-critical-GN` for all `0 < b < a < ∞` (finitely supported `f`): for
`a < b + p`, interpolate between `b` and `b + p`. -/
theorem gn_critical_fin_all {k : ℕ → V → V → ℝ≥0∞} (hk : IsAveraging m k)
    {p α δ CU m₀ a e : ℝ} (hp : 1 ≤ p) (hα : 0 < α) (hcrit : p * α = δ) (he : 0 < e)
    (hea : e < a) (hCU : 0 < CU)
    (hU : ∀ n : ℕ, 1 ≤ n → ∀ x y, k n x y ≤ ENNReal.ofReal (CU * (n : ℝ) ^ (-δ)))
    (hm₀ : 0 < m₀) (hm : ∀ x, m₀ ≤ (m x : ℝ)) (hP : PropP m k p α) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : V → ℝ, (Function.support f).Finite →
      ellpNorm m a f ≤ C * Nfun m k p 1 f ^ (1 - e / a) * ellpNorm m e f ^ (e / a) := by
  have hp0 : 0 < p := by linarith
  have ha : 0 < a := by linarith
  rcases le_or_gt (e + p) a with hae | hae
  · exact gn_critical_fin hk hp hα hcrit he hae hCU hU hm₀ hm hP
  set q := e + p with hq
  have hq0 : 0 < q := by linarith
  obtain ⟨K, hKt, hK⟩ := gn_critical_fin (a := q) hk hp hα hcrit he le_rfl hCU hU hm₀ hm hP
  set lam := (1 / e - 1 / a) / (1 / e - 1 / q) with hlam
  have hden : 0 < 1 / e - 1 / q := by
    rw [sub_pos]
    exact one_div_lt_one_div_of_lt he (by linarith)
  have hnum : 0 < 1 / e - 1 / a := by
    rw [sub_pos]
    exact one_div_lt_one_div_of_lt he hea
  have hlam0 : 0 < lam := div_pos hnum hden
  have hlam1 : lam < 1 := by
    rw [hlam, div_lt_one hden, sub_lt_sub_iff_left]
    exact one_div_lt_one_div_of_lt ha hae
  have hqe : q - e ≠ 0 := by rw [hq]; linarith
  have hqe' : -e + q ≠ 0 := by rw [hq]; linarith
  have hrel : 1 / a = lam / q + (1 - lam) / e := by
    rw [hlam]
    field_simp
    try ring
  refine ⟨K ^ lam, ENNReal.rpow_ne_top_of_nonneg hlam0.le hKt, fun f hf => ?_⟩
  have hi := ellpNorm_interp (m := m) ha he hq0 hlam0 hlam1 hrel f
  have hx1 : (1 - e / q) * lam = 1 - e / a := by
    rw [hlam]
    field_simp
    try ring
  have hx2 : e / q * lam + (1 - lam) = e / a := by
    rw [hlam]
    field_simp
    try ring
  calc ellpNorm m a f ≤ ellpNorm m q f ^ lam * ellpNorm m e f ^ (1 - lam) := hi
    _ ≤ (K * Nfun m k p 1 f ^ (1 - e / q) * ellpNorm m e f ^ (e / q)) ^ lam *
          ellpNorm m e f ^ (1 - lam) := by
        gcongr
        exact hK f hf
    _ = K ^ lam * Nfun m k p 1 f ^ (1 - e / a) * ellpNorm m e f ^ (e / a) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hlam0.le, ENNReal.mul_rpow_of_nonneg _ _ hlam0.le,
          ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, hx1, mul_assoc,
          ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by linarith), hx2]

/-- [T2] `eq:abstract-critical-GN` on `ℓ^p` (the truncation argument of the paper):
`‖f‖_a ≤ C 𝒩_{p,1}(f)^{1-b/a} ‖f‖_b^{b/a}` for `pα = δ`, `0 < b < a < ∞`. -/
theorem gn_critical {k : ℕ → V → V → ℝ≥0∞} (hk : IsAveraging m k)
    {p α δ CU m₀ a e : ℝ} (hp : 1 ≤ p) (hα : 0 < α) (hcrit : p * α = δ) (he : 0 < e)
    (hea : e < a) (hCU : 0 < CU)
    (hU : ∀ n : ℕ, 1 ≤ n → ∀ x y, k n x y ≤ ENNReal.ofReal (CU * (n : ℝ) ^ (-δ)))
    (hm₀ : 0 < m₀) (hm : ∀ x, m₀ ≤ (m x : ℝ)) (hP : PropP m k p α) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : V → ℝ, MemEllp m p f →
      ellpNorm m a f ≤ C * Nfun m k p 1 f ^ (1 - e / a) * ellpNorm m e f ^ (e / a) := by
  obtain ⟨C, hCt, hC⟩ := gn_critical_fin_all hk hp hα hcrit he hea hCU hU hm₀ hm hP
  have hp0 : 0 < p := by linarith
  have ha : 0 < a := by linarith
  have hx : 0 ≤ 1 - e / a := by
    rw [sub_nonneg, div_le_one ha]
    exact hea.le
  refine ⟨C, hCt, fun f hf => ?_⟩
  have h := ellpNorm_le_of_fin (m := m) hp0 ha hm₀ hm
    (fun g => Nfun m k p 1 g ^ (1 - e / a) * ellpNorm m e g ^ (e / a)) (C := C)
    (fun g hg => by rw [← mul_assoc]; exact hC g hg) f hf (fun c L hc hL => by
      have h1 := ellpNorm_trunc_le (m := m) he f c L hc.le hL.le
      have h2 := Nfun_comp_le (m := m) k hp0 (lipschitz_trunc c L) 1 f
      rw [ENNReal.coe_one, one_mul] at h2
      exact mul_le_mul' (ENNReal.rpow_le_rpow h2 hx)
        (ENNReal.rpow_le_rpow h1 (by positivity)))
  rw [← mul_assoc] at h
  exact h

theorem ellpNorm_eq_ofReal_sum {q : ℝ} (hq : 0 < q) (f : V → ℝ) (F : Finset V)
    (hF : ∀ y, f y ≠ 0 → y ∈ F) :
    ellpNorm m q f = ENNReal.ofReal ((∑ y ∈ F, |f y| ^ q * (m y : ℝ)) ^ (1 / q)) := by
  unfold ellpNorm
  rw [tsum_eq_sum (s := F) (fun y hy => by
    have : f y = 0 := by
      by_contra h
      exact hy (hF y h)
    simp [this, ENNReal.zero_rpow_of_pos hq])]
  rw [← ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun y _ => by positivity)
    (by positivity)]
  congr 1
  rw [ENNReal.ofReal_sum_of_nonneg (fun y _ => by positivity)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq.le,
    ENNReal.ofReal_coe_nnreal]

/-- [T2] `thm:abstract-GN`, supercritical case `pα > δ` with finite `a > b`, on `ℓ^p`:
`‖f‖_a ≤ C 𝒩_{p,1}(f)^θ ‖f‖_b^{1-θ}`, `θ = pδ/(pδ + b(pα - δ)) · (1 - b/a)`. -/
theorem gn_of_P_super {k : ℕ → V → V → ℝ≥0∞} (hk : IsAveraging m k)
    {p α δ CU m₀ b a : ℝ} (hp : 1 ≤ p) (hα : 0 < α) (hδ : 0 < δ) (hsup : δ < p * α) (hb : 0 < b)
    (hab : b < a) (hCU : 0 < CU)
    (hU : ∀ n : ℕ, 1 ≤ n → ∀ x y, k n x y ≤ ENNReal.ofReal (CU * (n : ℝ) ^ (-δ)))
    (hm₀ : 0 < m₀) (hm : ∀ x, m₀ ≤ (m x : ℝ)) (hP : PropP m k p α) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : V → ℝ, MemEllp m p f →
      ellpNorm m a f ≤ C * Nfun m k p 1 f ^ (p * δ / (p * δ + b * (p * α - δ)) * (1 - b / a)) *
        ellpNorm m b f ^ (1 - p * δ / (p * δ + b * (p * α - δ)) * (1 - b / a)) := by
  obtain ⟨C, hC0, hC⟩ := gn_of_P_super_fin hk hp hα hδ hsup hb hab.le hCU hU hm₀ hm hP
  have hp0 : 0 < p := by linarith
  have ha : 0 < a := by linarith
  have hden : 0 < p * δ + b * (p * α - δ) := by
    have h1 : 0 < p * δ := mul_pos hp0 hδ
    have h2 : 0 < b * (p * α - δ) := mul_pos hb (by linarith)
    linarith
  have hba0 : 0 < 1 - b / a := by
    rw [sub_pos, div_lt_one ha]
    exact hab
  have hba1 : 1 - b / a ≤ 1 := by
    have : 0 ≤ b / a := div_nonneg hb.le ha.le
    linarith
  set θ := p * δ / (p * δ + b * (p * α - δ)) * (1 - b / a) with hθ
  have hq1 : p * δ / (p * δ + b * (p * α - δ)) ≤ 1 := by
    rw [div_le_one hden]
    have h2 : 0 < b * (p * α - δ) := mul_pos hb (by linarith)
    linarith
  have hθ0 : 0 < θ := mul_pos (div_pos (mul_pos hp0 hδ) hden) hba0
  have hθ1 : θ ≤ 1 := by
    calc θ ≤ 1 * 1 := mul_le_mul hq1 hba1 hba0.le zero_le_one
      _ = 1 := one_mul 1
  have h1θ : 0 ≤ 1 - θ := by linarith
  set C' : ℝ := max C 1 with hC'
  have hC'0 : 0 ≤ C' := le_max_of_le_right zero_le_one
  have hC'ne : ENNReal.ofReal C' ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    exact lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hfin : ∀ g : V → ℝ, (Function.support g).Finite →
      ellpNorm m a g ≤ ENNReal.ofReal C' * Nfun m k p 1 g ^ θ * ellpNorm m b g ^ (1 - θ) := by
    intro g hg
    set F := hg.toFinset with hFdef
    have hF : ∀ y, g y ≠ 0 → y ∈ F := fun y hy => hg.mem_toFinset.mpr hy
    by_cases h0 : ∀ y, g y = 0
    · have : ellpNorm m a g = 0 := by
        rw [ellpNorm_eq_ofReal_sum (m := m) ha g ∅ (fun y hy => absurd (h0 y) hy)]
        rw [Finset.sum_empty, Real.zero_rpow (one_div_pos.mpr ha).ne', ENNReal.ofReal_zero]
      rw [this]
      exact zero_le
    push_neg at h0
    obtain ⟨y₀, hy₀⟩ := h0
    have hSb0 : 0 ≤ ∑ y ∈ F, |g y| ^ b * (m y : ℝ) := Finset.sum_nonneg fun y _ => by positivity
    by_cases hN : Nfun m k p 1 g = ⊤
    · have hb0 : ellpNorm m b g ≠ 0 := by
        rw [ellpNorm_eq_ofReal_sum (m := m) hb g F hF]
        intro hz
        rw [ENNReal.ofReal_eq_zero] at hz
        have hpos : 0 < ∑ y ∈ F, |g y| ^ b * (m y : ℝ) :=
          Finset.sum_pos' (fun y _ => by positivity) ⟨y₀, hF y₀ hy₀,
            mul_pos (Real.rpow_pos_of_pos (abs_pos.mpr hy₀) _) (lt_of_lt_of_le hm₀ (hm y₀))⟩
        have := Real.rpow_pos_of_pos hpos (1 / b)
        linarith
      have hbt : ellpNorm m b g ≠ ⊤ := by
        rw [ellpNorm_eq_ofReal_sum (m := m) hb g F hF]
        exact ENNReal.ofReal_ne_top
      rw [hN, ENNReal.top_rpow_of_pos hθ0, ENNReal.mul_top hC'ne,
        ENNReal.top_mul (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hb0) hbt).ne']
      exact le_top
    · have h := hC g F hF hN
      have e1 : ENNReal.ofReal ((Nfun m k p 1 g).toReal ^ θ) = Nfun m k p 1 g ^ θ := by
        rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hθ0.le, ENNReal.ofReal_toReal hN]
      have e2 : ENNReal.ofReal ((∑ y ∈ F, |g y| ^ b * (m y : ℝ)) ^ ((1 - θ) / b)) =
          ENNReal.ofReal ((∑ y ∈ F, |g y| ^ b * (m y : ℝ)) ^ (1 / b)) ^ (1 - θ) := by
        rw [show (1 - θ) / b = 1 / b * (1 - θ) by ring, Real.rpow_mul hSb0,
          ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hSb0 _) h1θ]
      rw [ellpNorm_eq_ofReal_sum (m := m) ha g F hF, ellpNorm_eq_ofReal_sum (m := m) hb g F hF]
      calc ENNReal.ofReal ((∑ y ∈ F, |g y| ^ a * (m y : ℝ)) ^ (1 / a))
          ≤ ENNReal.ofReal (C * (Nfun m k p 1 g).toReal ^ θ *
              (∑ y ∈ F, |g y| ^ b * (m y : ℝ)) ^ ((1 - θ) / b)) := ENNReal.ofReal_le_ofReal h
        _ ≤ ENNReal.ofReal (C' * (Nfun m k p 1 g).toReal ^ θ *
              (∑ y ∈ F, |g y| ^ b * (m y : ℝ)) ^ ((1 - θ) / b)) := by
            apply ENNReal.ofReal_le_ofReal
            gcongr
            exact le_max_left _ _
        _ = ENNReal.ofReal C' * ENNReal.ofReal ((Nfun m k p 1 g).toReal ^ θ) *
              ENNReal.ofReal ((∑ y ∈ F, |g y| ^ b * (m y : ℝ)) ^ ((1 - θ) / b)) := by
            rw [ENNReal.ofReal_mul (mul_nonneg hC'0 (Real.rpow_nonneg ENNReal.toReal_nonneg _)),
              ENNReal.ofReal_mul hC'0]
        _ = _ := by rw [e1, e2]
  refine ⟨ENNReal.ofReal C', ENNReal.ofReal_ne_top, fun f hf => ?_⟩
  have h := ellpNorm_le_of_fin (m := m) hp0 ha hm₀ hm
    (fun g => Nfun m k p 1 g ^ θ * ellpNorm m b g ^ (1 - θ)) (C := ENNReal.ofReal C')
    (fun g hg => by rw [← mul_assoc]; exact hfin g hg) f hf (fun c L hc hL => by
      have h1 := ellpNorm_trunc_le (m := m) hb f c L hc.le hL.le
      have h2 := Nfun_comp_le (m := m) k hp0 (lipschitz_trunc c L) 1 f
      rw [ENNReal.coe_one, one_mul] at h2
      exact mul_le_mul' (ENNReal.rpow_le_rpow h2 hθ0.le) (ENNReal.rpow_le_rpow h1 h1θ))
  rw [← mul_assoc] at h
  exact h

/-- Under `inf m > 0`: `ℓ¹ ⊂ ℓ^p` for `p ≥ 1`. -/
theorem memEllp_of_memEllp_one {p m₀ : ℝ} (hp : 1 ≤ p) (hm₀ : 0 < m₀)
    (hm : ∀ x, m₀ ≤ (m x : ℝ)) {f : V → ℝ} (hf : MemEllp m 1 f) : MemEllp m p f := by
  have hp0 : 0 < p := by linarith
  unfold MemEllp ellpNorm at *
  simp only [div_one, ENNReal.rpow_one] at hf
  obtain ⟨S, hSdef⟩ : ∃ S, S = ∑' x, ENNReal.ofReal |f x| * (m x : ℝ≥0∞) := ⟨_, rfl⟩
  rw [← hSdef] at hf
  have hm0 : ENNReal.ofReal m₀ ≠ 0 := (ENNReal.ofReal_pos.mpr hm₀).ne'
  have hpt : ∀ x, ENNReal.ofReal |f x| ≤ S / ENNReal.ofReal m₀ := fun x => by
    rw [ENNReal.le_div_iff_mul_le (Or.inl hm0) (Or.inl ENNReal.ofReal_ne_top)]
    calc ENNReal.ofReal |f x| * ENNReal.ofReal m₀ ≤ ENNReal.ofReal |f x| * (m x : ℝ≥0∞) := by
          refine mul_le_mul_of_nonneg_left ?_ zero_le
          rw [← ENNReal.ofReal_coe_nnreal]
          exact ENNReal.ofReal_le_ofReal (hm x)
      _ ≤ S := by
          rw [hSdef]
          exact ENNReal.le_tsum (f := fun x => ENNReal.ofReal |f x| * (m x : ℝ≥0∞)) x
  obtain ⟨M, hMdef⟩ : ∃ M, M = S / ENNReal.ofReal m₀ := ⟨_, rfl⟩
  rw [← hMdef] at hpt
  have hMt : M ≠ ⊤ := by rw [hMdef]; exact ENNReal.div_ne_top hf.ne hm0
  apply ENNReal.rpow_lt_top_of_nonneg (one_div_pos.mpr hp0).le
  have hle : ∀ x, ENNReal.ofReal |f x| ^ p * (m x : ℝ≥0∞) ≤
      M ^ (p - 1) * (ENNReal.ofReal |f x| * (m x : ℝ≥0∞)) := fun x => by
    by_cases h0 : ENNReal.ofReal |f x| = 0
    · rw [h0, ENNReal.zero_rpow_of_pos hp0]
      simp
    · have hxt : ENNReal.ofReal |f x| ≠ ⊤ := ENNReal.ofReal_ne_top
      have e : ENNReal.ofReal |f x| ^ p =
          ENNReal.ofReal |f x| ^ (p - 1) * ENNReal.ofReal |f x| := by
        conv_lhs => rw [show p = (p - 1) + 1 by ring]
        rw [ENNReal.rpow_add _ _ h0 hxt, ENNReal.rpow_one]
      rw [e, mul_assoc]
      exact mul_le_mul_of_nonneg_right (ENNReal.rpow_le_rpow (hpt x) (by linarith)) zero_le
  refine ne_of_lt ?_
  calc ∑' x, ENNReal.ofReal |f x| ^ p * (m x : ℝ≥0∞)
      ≤ ∑' x, M ^ (p - 1) * (ENNReal.ofReal |f x| * (m x : ℝ≥0∞)) := ENNReal.tsum_le_tsum hle
    _ = M ^ (p - 1) * S := by rw [ENNReal.tsum_mul_left, hSdef]
    _ < ⊤ := (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) hMt) hf.ne).lt_top

/-- For `f ∈ ℓ^p` and `inf m > 0`, the truncations `min ((|f| - c)_+) L`, `c > 0`, are finitely
supported. -/
theorem trunc_support_finite {p m₀ : ℝ} (hp : 0 < p) (hm₀ : 0 < m₀)
    (hm : ∀ x, m₀ ≤ (m x : ℝ)) {f : V → ℝ} (hf : MemEllp m p f) {c : ℝ} (hc : 0 < c) {L : ℝ}
    (hL : 0 ≤ L) : (Function.support (fun x => min (max (|f x| - c) 0) L)).Finite := by
  have hfp : ∑' x, ENNReal.ofReal |f x| ^ p * (m x : ℝ≥0∞) ≠ ⊤ := by
    have := hf
    unfold MemEllp ellpNorm at this
    rw [ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.mpr hp)] at this
    exact this.ne
  refine (ENNReal.finite_const_le_of_tsum_ne_top hfp
    (ε := ENNReal.ofReal (c ^ p * m₀))
    (by simpa using mul_pos (Real.rpow_pos_of_pos hc p) hm₀)).subset ?_
  intro x hx
  simp only [Function.mem_support, Set.mem_setOf_eq] at hx ⊢
  have hlt : c < |f x| := by
    by_contra h
    push_neg at h
    apply hx
    rw [max_eq_right (by linarith), min_eq_left hL]
  rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) _)]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul (Real.rpow_le_rpow hc.le hlt.le hp.le) (hm x)
    hm₀.le (Real.rpow_nonneg (abs_nonneg _) _))

/-- [T2] `cor:abstract-GN-specializations` (iv), supercritical `L^∞` case on `ℓ^p`:
`‖f‖_∞ ≤ C 𝒩_{p,1}(f)^θ ‖f‖_b^{1-θ}`, `θ = pδ/(pδ + b(pα - δ))`, for `f ∈ ℓ^p ∩ ℓ^b` with
`𝒩_{p,1}(f) < ∞`. -/
theorem linfty_of_P_super {k : ℕ → V → V → ℝ≥0∞} (hk : IsAveraging m k)
    {p α δ CU m₀ b : ℝ} (hp : 1 ≤ p) (hα : 0 < α) (hδ : 0 < δ) (hsup : δ < p * α) (hb : 0 < b)
    (hCU : 0 < CU)
    (hU : ∀ n : ℕ, 1 ≤ n → ∀ x y, k n x y ≤ ENNReal.ofReal (CU * (n : ℝ) ^ (-δ)))
    (hm₀ : 0 < m₀) (hm : ∀ x, m₀ ≤ (m x : ℝ)) (hP : PropP m k p α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : V → ℝ, MemEllp m p f → MemEllp m b f → Nfun m k p 1 f ≠ ⊤ → ∀ x,
      |f x| ≤ C * (Nfun m k p 1 f).toReal ^ (p * δ / (p * δ + b * (p * α - δ))) *
        (ellpNorm m b f).toReal ^ (1 - p * δ / (p * δ + b * (p * α - δ))) := by
  obtain ⟨C, hC0, hC⟩ := linfty_of_P_super_fin hk hp hα hδ hsup hb hCU hU hm₀ hm hP
  have hp0 : 0 < p := by linarith
  have hden : 0 < p * δ + b * (p * α - δ) := by
    have h1 : 0 < p * δ := mul_pos hp0 hδ
    have h2 : 0 < b * (p * α - δ) := mul_pos hb (by linarith)
    linarith
  set θ := p * δ / (p * δ + b * (p * α - δ)) with hθ
  have hθ0 : 0 < θ := div_pos (mul_pos hp0 hδ) hden
  have hθ1 : θ ≤ 1 := by
    rw [hθ, div_le_one hden]
    have h2 : 0 < b * (p * α - δ) := mul_pos hb (by linarith)
    linarith
  refine ⟨C, hC0, fun f hf hfb hN x => ?_⟩
  refine le_of_forall_pos_le_add fun c hc => ?_
  have hL0 : (0 : ℝ) ≤ |f x| + 1 := by positivity
  obtain ⟨g, hg⟩ : ∃ g : V → ℝ, g = fun y => min (max (|f y| - c) 0) (|f x| + 1) := ⟨_, rfl⟩
  have hgfin : (Function.support g).Finite := by
    rw [hg]
    exact trunc_support_finite (m := m) hp0 hm₀ hm hf hc hL0
  have hF : ∀ y, g y ≠ 0 → y ∈ hgfin.toFinset := fun y hy => hgfin.mem_toFinset.mpr hy
  have hNg : Nfun m k p 1 g ≤ Nfun m k p 1 f := by
    have h2 := Nfun_comp_le (m := m) k hp0 (lipschitz_trunc c (|f x| + 1)) 1 f
    rw [ENNReal.coe_one, one_mul] at h2
    rw [hg]
    exact h2
  have hBg : ellpNorm m b g ≤ ellpNorm m b f := by
    rw [hg]
    exact ellpNorm_trunc_le (m := m) hb f c (|f x| + 1) hc.le hL0
  have h1 := hC g hgfin.toFinset hF (ne_top_of_le_ne_top hN hNg) x
  have hgx : |f x| - c ≤ |g x| := by
    have e : g x = max (|f x| - c) 0 := by
      rw [hg]
      exact min_eq_left (max_le (by linarith) (by positivity))
    calc |f x| - c ≤ max (|f x| - c) 0 := le_max_left _ _
      _ = g x := e.symm
      _ ≤ |g x| := le_abs_self _
  have hSb0 : 0 ≤ ∑ y ∈ hgfin.toFinset, |g y| ^ b * (m y : ℝ) :=
    Finset.sum_nonneg fun y _ => by positivity
  have hS : (∑ y ∈ hgfin.toFinset, |g y| ^ b * (m y : ℝ)) ^ ((1 - θ) / b) ≤
      (ellpNorm m b f).toReal ^ (1 - θ) := by
    have he := ellpNorm_eq_ofReal_sum (m := m) hb g hgfin.toFinset hF
    have hgB : (∑ y ∈ hgfin.toFinset, |g y| ^ b * (m y : ℝ)) ^ (1 / b) ≤
        (ellpNorm m b f).toReal := by
      have := ENNReal.toReal_mono hfb.ne hBg
      rwa [he, ENNReal.toReal_ofReal (Real.rpow_nonneg hSb0 _)] at this
    rw [show (1 - θ) / b = 1 / b * (1 - θ) by ring, Real.rpow_mul hSb0]
    exact Real.rpow_le_rpow (Real.rpow_nonneg hSb0 _) hgB (by linarith)
  have hNt : (Nfun m k p 1 g).toReal ≤ (Nfun m k p 1 f).toReal := ENNReal.toReal_mono hN hNg
  have h2 : |g x| ≤ C * (Nfun m k p 1 f).toReal ^ θ * (ellpNorm m b f).toReal ^ (1 - θ) := by
    refine h1.trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow ENNReal.toReal_nonneg hNt hθ0.le) hC0) hS
      (Real.rpow_nonneg hSb0 _) (mul_nonneg hC0 (Real.rpow_nonneg ENNReal.toReal_nonneg _))
  linarith

/-! ### Indicator identities, the kernel `α`-perimeter, Nash in all regimes, `b = ∞` -/

theorem tsum_abs_indicator_sub (A : Finset V) (F : V → V → ℝ≥0∞) :
    ∑' x, ∑' y, ENNReal.ofReal |(if x ∈ A then (1 : ℝ) else 0) - (if y ∈ A then 1 else 0)| *
        F x y =
      ∑' x, ∑' y, if x ∈ A ∧ y ∉ A then F x y + F y x else 0 := by
  have h1 : ∀ x y, ENNReal.ofReal |(if x ∈ A then (1 : ℝ) else 0) - (if y ∈ A then 1 else 0)| *
      F x y = (if x ∈ A ∧ y ∉ A then F x y else 0) + (if y ∈ A ∧ x ∉ A then F x y else 0) := by
    intro x y
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> simp [hx, hy]
  calc ∑' x, ∑' y, ENNReal.ofReal |(if x ∈ A then (1 : ℝ) else 0) - (if y ∈ A then 1 else 0)| *
        F x y
      = ∑' x, ∑' y, ((if x ∈ A ∧ y ∉ A then F x y else 0) +
          (if y ∈ A ∧ x ∉ A then F x y else 0)) :=
        tsum_congr fun x => tsum_congr fun y => h1 x y
    _ = ∑' x, ∑' y, (if x ∈ A ∧ y ∉ A then F x y else 0) +
          ∑' x, ∑' y, (if y ∈ A ∧ x ∉ A then F x y else 0) := by
        rw [← ENNReal.tsum_add]
        exact tsum_congr fun x => ENNReal.tsum_add
    _ = ∑' x, ∑' y, (if x ∈ A ∧ y ∉ A then F x y else 0) +
          ∑' x, ∑' y, (if x ∈ A ∧ y ∉ A then F y x else 0) := by
        rw [ENNReal.tsum_comm (f := fun x y => if y ∈ A ∧ x ∉ A then F x y else 0)]
    _ = _ := by
        rw [← ENNReal.tsum_add]
        refine tsum_congr fun x => ?_
        rw [← ENNReal.tsum_add]
        refine tsum_congr fun y => ?_
        split_ifs <;> simp

/-- `def:kernel-alpha-perimeter`: `𝒫_{α,k}(A) = ‖1_A‖_{1,α}` (for finite `A`). -/
noncomputable def kernelPerimeter (μ : V → ℝ≥0) (k : ℕ → V → V → ℝ≥0∞) (α : ℝ) (A : Finset V) :
    ℝ≥0∞ :=
  besov μ k 1 α (fun x => if x ∈ A then 1 else 0)

/-- `eq:kernel-alpha-perimeter`: `𝒩_{1,n}(1_A) = ∑_{x∈A, y∉A} (k_n(x,y) + k_n(y,x)) m(x)m(y)`. -/
theorem Nfun_one_indicator (k : ℕ → V → V → ℝ≥0∞) (n : ℕ) (A : Finset V) :
    Nfun m k 1 n (fun x => if x ∈ A then 1 else 0) =
      ∑' x, ∑' y, if x ∈ A ∧ y ∉ A then
        (k n x y + k n y x) * (m x : ℝ≥0∞) * (m y : ℝ≥0∞) else 0 := by
  simp only [Nfun, div_one, ENNReal.rpow_one]
  rw [tsum_abs_indicator_sub A (fun x y => k n x y * (m x : ℝ≥0∞) * (m y : ℝ≥0∞))]
  refine tsum_congr fun x => tsum_congr fun y => ?_
  split_ifs
  · ring
  · rfl

theorem kernelPerimeter_eq (k : ℕ → V → V → ℝ≥0∞) (α : ℝ) (A : Finset V) :
    kernelPerimeter m k α A = ⨆ (n : ℕ) (_ : 1 ≤ n), ((n : ℝ≥0∞) ^ α)⁻¹ *
      ∑' x, ∑' y, if x ∈ A ∧ y ∉ A then
        (k n x y + k n y x) * (m x : ℝ≥0∞) * (m y : ℝ≥0∞) else 0 := by
  simp only [kernelPerimeter, besov, Nfun_one_indicator (m := m)]

theorem Nfun_one_le_besov (k : ℕ → V → V → ℝ≥0∞) {p α : ℝ} (f : V → ℝ) :
    Nfun m k p 1 f ≤ besov m k p α f := by
  refine le_trans (le_of_eq ?_) (le_iSup₂ (f := fun (n : ℕ) (_ : 1 ≤ n) =>
    ((n : ℝ≥0∞) ^ α)⁻¹ * Nfun m k p n f) 1 le_rfl)
  simp

theorem besov_le_of_propP {k : ℕ → V → V → ℝ≥0∞} {p α : ℝ} {C : ℝ≥0}
    (hC : ∀ f : V → ℝ, MemEllp m p f → ∀ r : ℕ, 1 ≤ r →
      Nfun m k p r f ≤ C * (r : ℝ≥0∞) ^ α * Nfun m k p 1 f)
    (f : V → ℝ) (hf : MemEllp m p f) : besov m k p α f ≤ C * Nfun m k p 1 f := by
  refine iSup₂_le fun n hn => ?_
  have hpos : (n : ℝ≥0∞) ^ α ≠ 0 := by
    rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_rpow_of_pos (by exact_mod_cast hn)]
    exact (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (by exact_mod_cast hn) _)).ne'
  have htop : (n : ℝ≥0∞) ^ α ≠ ⊤ := by
    rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_rpow_of_pos (by exact_mod_cast hn)]
    exact ENNReal.ofReal_ne_top
  calc ((n : ℝ≥0∞) ^ α)⁻¹ * Nfun m k p n f
      ≤ ((n : ℝ≥0∞) ^ α)⁻¹ * (C * (n : ℝ≥0∞) ^ α * Nfun m k p 1 f) :=
        mul_le_mul_of_nonneg_left (hC f hf n hn) zero_le
    _ = C * Nfun m k p 1 f * (((n : ℝ≥0∞) ^ α)⁻¹ * (n : ℝ≥0∞) ^ α) := by ring
    _ = C * Nfun m k p 1 f := by rw [ENNReal.inv_mul_cancel hpos htop, mul_one]

/-- [T2] `eq:kernel-perimeter-comparison`: under `P(1,α)`,
`𝒩_{1,1}(1_A) ≤ 𝒫_{α,k}(A) ≤ C_P 𝒩_{1,1}(1_A)`. -/
theorem kernelPerimeter_comparison {k : ℕ → V → V → ℝ≥0∞} {α : ℝ} (hP : PropP m k 1 α) :
    ∃ C : ℝ≥0, ∀ A : Finset V,
      Nfun m k 1 1 (fun x => if x ∈ A then 1 else 0) ≤ kernelPerimeter m k α A ∧
        kernelPerimeter m k α A ≤ C * Nfun m k 1 1 (fun x => if x ∈ A then 1 else 0) := by
  obtain ⟨C, hC⟩ := hP
  refine ⟨C, fun A => ⟨Nfun_one_le_besov k _, besov_le_of_propP hC _ ?_⟩⟩
  exact memEllp_of_finsupp one_pos A (fun y hy => by by_contra h; exact hy (by simp [h]))

/-- [T2] `cor:kernel-isoperimetry` in the paper's form: `‖f‖_q ≤ C ‖f‖_{1,α}` on `ℓ¹`
(`α < δ`, `q = δ/(δ-α)`) and `m(A)^{1-α/δ} ≤ C 𝒫_{α,k}(A)` for nonempty finite `A`
(`α ≤ δ`; at `α = δ` this is `𝒫_{α,k}(A) ≥ c`). -/
theorem kernel_isoperimetry {k : ℕ → V → V → ℝ≥0∞} (hk : IsAveraging m k) {α δ CU m₀ : ℝ}
    (hα : 0 < α) (hαδ : α ≤ δ) (hCU : 0 < CU)
    (hU : ∀ n : ℕ, 1 ≤ n → ∀ x y, k n x y ≤ ENNReal.ofReal (CU * (n : ℝ) ^ (-δ)))
    (hm₀ : 0 < m₀) (hm : ∀ x, m₀ ≤ (m x : ℝ)) (hP : PropP m k 1 α) :
    (α < δ → ∃ C : ℝ≥0, ∀ f : V → ℝ, MemEllp m 1 f →
      ellpNorm m (δ / (δ - α)) f ≤ C * besov m k 1 α f) ∧
    ∃ C : ℝ≥0, ∀ A : Finset V, A.Nonempty →
      ENNReal.ofReal ((∑ x ∈ A, (m x : ℝ)) ^ (1 - α / δ)) ≤ C * kernelPerimeter m k α A := by
  refine ⟨fun hlt => ?_, ?_⟩
  · obtain ⟨C, hC⟩ := sobolev_of_P hk le_rfl hα (by linarith) hCU hU hm₀ hm hP
    refine ⟨C, fun f hf => ?_⟩
    have h := hC f hf
    rw [one_mul, one_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_left (Nfun_one_le_besov k f) zero_le)
  · obtain ⟨C, hC⟩ := isoperimetric_of_P_le hk hα hαδ hCU hU hm₀ hm hP
    exact ⟨C, fun A hA => (hC A hA).trans
      (mul_le_mul_of_nonneg_left (Nfun_one_le_besov k _) zero_le)⟩

/-- [T2] `cor:kernel-isoperimetry`, last sentence, in the paper's form: under `P(1,α)` and
`inf m > 0`, `‖f‖_q ≤ C ‖f‖_{1,α}` on `ℓ¹` iff `m(A)^{1/q} ≤ C 𝒫_{α,k}(A)` for finite `A`. -/
theorem sobolev_one_iff_perimeter [Countable V] {k : ℕ → V → V → ℝ≥0∞} {α q m₀ : ℝ}
    (hq : 1 < q) (hm₀ : 0 < m₀) (hm : ∀ x, m₀ ≤ (m x : ℝ)) (hP : PropP m k 1 α) :
    (∃ C : ℝ≥0, ∀ f : V → ℝ, MemEllp m 1 f → ellpNorm m q f ≤ C * besov m k 1 α f) ↔
      ∃ C : ℝ≥0, ∀ A : Finset V, ENNReal.ofReal ((∑ x ∈ A, (m x : ℝ)) ^ (1 / q)) ≤
        C * kernelPerimeter m k α A := by
  obtain ⟨CP, hCP⟩ := hP
  have hiff := sobolev_one_iff_isoperimetric (m := m) k hq hm₀ hm
  constructor
  · rintro ⟨C, hC⟩
    obtain ⟨C', hC'⟩ := hiff.mp ⟨C * CP, fun f hf => (hC f hf).trans (by
      rw [ENNReal.coe_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (besov_le_of_propP hCP f hf) zero_le)⟩
    exact ⟨C', fun A => (hC' A).trans (mul_le_mul_of_nonneg_left (Nfun_one_le_besov k _)
      zero_le)⟩
  · rintro ⟨C, hC⟩
    obtain ⟨C', hC'⟩ := hiff.mpr ⟨C * CP, fun A => (hC A).trans (by
      rw [ENNReal.coe_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (besov_le_of_propP hCP _
        (memEllp_of_finsupp one_pos A (fun y hy => by by_contra h; exact hy (by simp [h]))))
        zero_le)⟩
    exact ⟨C', fun f hf => (hC' f hf).trans (mul_le_mul_of_nonneg_left
      (Nfun_one_le_besov k f) zero_le)⟩

/-- [T2] `eq:abstract-Nash` (`cor:abstract-GN-specializations` (ii)) in every regime, on `ℓ^p`:
`‖f‖_p ≤ C 𝒩_{p,1}(f)^{η} ‖f‖_1^{1-η}`, `η = (p-1)δ/(p(α+δ) - δ)`, `p > 1`. -/
theorem nash_of_P {k : ℕ → V → V → ℝ≥0∞} (hk : IsAveraging m k)
    {p α δ CU m₀ : ℝ} (hp : 1 < p) (hα : 0 < α) (hδ : 0 < δ) (hCU : 0 < CU)
    (hU : ∀ n : ℕ, 1 ≤ n → ∀ x y, k n x y ≤ ENNReal.ofReal (CU * (n : ℝ) ^ (-δ)))
    (hm₀ : 0 < m₀) (hm : ∀ x, m₀ ≤ (m x : ℝ)) (hP : PropP m k p α) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : V → ℝ, MemEllp m p f →
      ellpNorm m p f ≤ C * Nfun m k p 1 f ^ ((p - 1) * δ / (p * (α + δ) - δ)) *
        ellpNorm m 1 f ^ (1 - (p - 1) * δ / (p * (α + δ) - δ)) := by
  have hp0 : 0 < p := by linarith
  have hD : 0 < p * (α + δ) - δ := by nlinarith
  have hpne : p ≠ 0 := hp0.ne'
  have hDne : p * (α + δ) - δ ≠ 0 := hD.ne'
  have hδne : δ ≠ 0 := hδ.ne'
  rcases lt_trichotomy (p * α) δ with hlt | heq | hgt
  · set η := (p - 1) * δ / (p * (α + δ) - δ) with hη
    have hη0 : 0 < η := div_pos (by nlinarith) hD
    have hη1 : η < 1 := by rw [hη, div_lt_one hD]; nlinarith
    have hrel : 1 / p = η * (1 / p - α / δ) + (1 - η) / 1 := by
      rw [hη]
      field_simp
      ring
    obtain ⟨C, hC⟩ := gn_of_P hk hp.le hα hlt hCU hU hm₀ hm hP hp0 one_pos hη0 hη1 hrel
    refine ⟨C, ENNReal.coe_ne_top, fun f hf => (hC f hf).trans (le_of_eq ?_)⟩
    ring
  · obtain ⟨C, hCt, hC⟩ := gn_critical hk hp.le hα heq one_pos hp hCU hU hm₀ hm hP
    have e1 : (p - 1) * δ / (p * (α + δ) - δ) = 1 - 1 / p := by
      rw [show p * (α + δ) - δ = p * δ by rw [mul_add, heq]; ring]
      field_simp
    refine ⟨C, hCt, fun f hf => (hC f hf).trans (le_of_eq ?_)⟩
    rw [e1, show 1 - (1 - 1 / p) = 1 / p by ring]
  · obtain ⟨C, hCt, hC⟩ := gn_of_P_super hk hp.le hα hδ hgt one_pos hp hCU hU hm₀ hm hP
    have e1 : p * δ / (p * δ + 1 * (p * α - δ)) * (1 - 1 / p) = (p - 1) * δ / (p * (α + δ) - δ) := by
      have h2 : p * δ + 1 * (p * α - δ) ≠ 0 := by nlinarith
      field_simp
      ring
    refine ⟨C, hCt, fun f hf => (hC f hf).trans (le_of_eq ?_)⟩
    rw [e1]

/-- The sup norm `‖f‖_∞ = sup_x |f(x)| ∈ [0,∞]`. -/
noncomputable def supNorm (f : V → ℝ) : ℝ≥0∞ := ⨆ x, ENNReal.ofReal |f x|

/-- `‖f‖_a ≤ ‖f‖_∞^{1-q/a} ‖f‖_q^{q/a}` for `0 < q ≤ a`. -/
theorem ellpNorm_le_sup_interp {q a : ℝ} (hq : 0 < q) (hqa : q ≤ a) (f : V → ℝ) :
    ellpNorm m a f ≤ supNorm f ^ (1 - q / a) * ellpNorm m q f ^ (q / a) := by
  have ha : 0 < a := lt_of_lt_of_le hq hqa
  have hpt : ∀ x, ENNReal.ofReal |f x| ^ a * (m x : ℝ≥0∞) ≤
      supNorm f ^ (a - q) * (ENNReal.ofReal |f x| ^ q * (m x : ℝ≥0∞)) := fun x => by
    have hle : ENNReal.ofReal |f x| ≤ supNorm f :=
      le_iSup (fun x => ENNReal.ofReal |f x|) x
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ zero_le
    calc ENNReal.ofReal |f x| ^ a = ENNReal.ofReal |f x| ^ ((a - q) + q) := by ring_nf
      _ = ENNReal.ofReal |f x| ^ (a - q) * ENNReal.ofReal |f x| ^ q :=
          ENNReal.rpow_add_of_nonneg _ _ (by linarith) hq.le
      _ ≤ supNorm f ^ (a - q) * ENNReal.ofReal |f x| ^ q :=
          mul_le_mul_of_nonneg_right (ENNReal.rpow_le_rpow hle (by linarith)) zero_le
  have hsum : ellpNorm m a f ^ a ≤ supNorm f ^ (a - q) * ellpNorm m q f ^ q := by
    have hr : ∀ b : ℝ, 0 < b →
        ellpNorm m b f ^ b = ∑' x, ENNReal.ofReal |f x| ^ b * (m x : ℝ≥0∞) := fun b hb => by
      rw [ellpNorm, ← ENNReal.rpow_mul, one_div_mul_cancel hb.ne', ENNReal.rpow_one]
    rw [hr a ha, hr q hq, ← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum hpt
  calc ellpNorm m a f = (ellpNorm m a f ^ a) ^ (1 / a) := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel ha.ne', ENNReal.rpow_one]
    _ ≤ (supNorm f ^ (a - q) * ellpNorm m q f ^ q) ^ (1 / a) :=
        ENNReal.rpow_le_rpow hsum (by positivity)
    _ = supNorm f ^ (1 - q / a) * ellpNorm m q f ^ (q / a) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          ← ENNReal.rpow_mul, show (a - q) * (1 / a) = 1 - q / a by field_simp,
          show q * (1 / a) = q / a by ring]

/-- [T2] `thm:abstract-GN` with `b = ∞` (subcritical `pα < δ`, the only case where `b = ∞` is
compatible with `eq:abstract-GN-parameters` for `p > 1`): for `a ≥ q = pδ/(δ-pα)`,
`‖f‖_a ≤ C ‖f‖_∞^{1-θ} 𝒩_{p,1}(f)^θ` with `θ = q/a`. -/
theorem gn_of_P_sup {k : ℕ → V → V → ℝ≥0∞} (hk : IsAveraging m k) {p α δ CU m₀ a : ℝ}
    (hp : 1 ≤ p) (hα : 0 < α) (hpαδ : p * α < δ) (hCU : 0 < CU)
    (hU : ∀ n : ℕ, 1 ≤ n → ∀ x y, k n x y ≤ ENNReal.ofReal (CU * (n : ℝ) ^ (-δ)))
    (hm₀ : 0 < m₀) (hm : ∀ x, m₀ ≤ (m x : ℝ)) (hP : PropP m k p α)
    (ha : p * δ / (δ - p * α) ≤ a) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : V → ℝ, MemEllp m p f →
      ellpNorm m a f ≤ C * supNorm f ^ (1 - p * δ / (δ - p * α) / a) *
        Nfun m k p 1 f ^ (p * δ / (δ - p * α) / a) := by
  have hp0 : 0 < p := by linarith
  have hδ : 0 < δ := by nlinarith
  have hq : 0 < p * δ / (δ - p * α) := div_pos (by positivity) (by linarith)
  have ha0 : 0 < a := lt_of_lt_of_le hq ha
  obtain ⟨C, hC⟩ := sobolev_of_P hk hp hα hpαδ hCU hU hm₀ hm hP
  set q := p * δ / (δ - p * α) with hqdef
  have hθ : 0 ≤ q / a := by positivity
  refine ⟨(C : ℝ≥0∞) ^ (q / a), ENNReal.rpow_ne_top_of_nonneg hθ ENNReal.coe_ne_top,
    fun f hf => ?_⟩
  calc ellpNorm m a f ≤ supNorm f ^ (1 - q / a) * ellpNorm m q f ^ (q / a) :=
        ellpNorm_le_sup_interp hq ha f
    _ ≤ supNorm f ^ (1 - q / a) * ((C : ℝ≥0∞) * Nfun m k p 1 f) ^ (q / a) :=
        mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow (hC f hf) hθ) zero_le
    _ = (C : ℝ≥0∞) ^ (q / a) * supNorm f ^ (1 - q / a) * Nfun m k p 1 f ^ (q / a) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hθ]
        ring

/-- [T2] `thm:abstract-GN` with `b = ∞` in the critical case `p = 1`, `α = δ`, `a = ∞`:
`‖f‖_∞ ≤ C ‖f‖_∞^{1-θ} 𝒩_{1,1}(f)^θ` for `0 < θ ≤ 1`, `f ∈ ℓ¹`. -/
theorem linfty_of_P_critical_interp [Countable V] {k : ℕ → V → V → ℝ≥0∞} (hk : IsAveraging m k)
    {α CU m₀ θ : ℝ} (hα : 0 < α) (hCU : 0 < CU)
    (hU : ∀ n : ℕ, 1 ≤ n → ∀ x y, k n x y ≤ ENNReal.ofReal (CU * (n : ℝ) ^ (-α)))
    (hm₀ : 0 < m₀) (hm : ∀ x, m₀ ≤ (m x : ℝ)) (hP : PropP m k 1 α) (hθ0 : 0 < θ)
    (hθ1 : θ ≤ 1) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : V → ℝ, MemEllp m 1 f →
      supNorm f ≤ C * supNorm f ^ (1 - θ) * Nfun m k 1 1 f ^ θ := by
  obtain ⟨C, hC⟩ := linfty_of_P_critical hk hα hCU hU hm₀ hm hP
  refine ⟨(C : ℝ≥0∞) ^ θ, ENNReal.rpow_ne_top_of_nonneg hθ0.le ENNReal.coe_ne_top, fun f hf => ?_⟩
  have hS : supNorm f ≤ C * Nfun m k 1 1 f := iSup_le fun x => hC f hf x
  calc supNorm f = supNorm f ^ (1 - θ) * supNorm f ^ θ := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) hθ0.le, sub_add_cancel,
          ENNReal.rpow_one]
    _ ≤ supNorm f ^ (1 - θ) * ((C : ℝ≥0∞) * Nfun m k 1 1 f) ^ θ :=
        mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow hS hθ0.le) zero_le
    _ = (C : ℝ≥0∞) ^ θ * supNorm f ^ (1 - θ) * Nfun m k 1 1 f ^ θ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hθ0.le]
        ring

/-- Set-to-function transfer at `p = 1` (proof of `prop:critical-perimeter`): if
`𝒩_{1,j}(1_A) ≤ K 𝒩_{1,l}(1_A)` for all finite `A`, then `𝒩_{1,j}(f) ≤ 2K 𝒩_{1,l}(f)` on `ℓ¹`
(under `inf m > 0`). -/
theorem Nfun_one_le_of_sets [Countable V] (k : ℕ → V → V → ℝ≥0∞) (j l : ℕ) {K : ℝ≥0∞}
    (hK : K ≠ ⊤) {m₀ : ℝ} (hm₀ : 0 < m₀) (hm : ∀ x, m₀ ≤ (m x : ℝ))
    (hsets : ∀ A : Finset V, Nfun m k 1 j (fun x => if x ∈ A then 1 else 0) ≤
      K * Nfun m k 1 l (fun x => if x ∈ A then 1 else 0))
    (f : V → ℝ) (hf : MemEllp m 1 f) : Nfun m k 1 j f ≤ 2 * K * Nfun m k 1 l f := by
  have hf1 : ∑' x, ENNReal.ofReal |f x| * (m x : ℝ≥0∞) ≠ ⊤ := by
    have := hf
    unfold MemEllp ellpNorm at this
    simp only [div_one, ENNReal.rpow_one] at this
    exact this.ne
  have hpos : ∀ g : V → ℝ, (∀ x, 0 ≤ g x) → (∀ x, g x ≤ |f x|) →
      Nfun m k 1 j g ≤ K * Nfun m k 1 l g := by
    intro g hg0 hgf
    have hfinite : ∀ t : ℝ, 0 < t → {x | t < g x}.Finite := by
      intro t ht
      refine (ENNReal.finite_const_le_of_tsum_ne_top hf1
        (ε := ENNReal.ofReal (t * m₀)) (by simpa using mul_pos ht hm₀)).subset ?_
      intro x hx
      simp only [Set.mem_setOf_eq] at hx ⊢
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul (hx.le.trans (hgf x)) (hm x) hm₀.le
        (abs_nonneg _))
    have hlevel : ∀ t ∈ Set.Ioi (0 : ℝ),
        Nfun m k 1 j (Set.indicator {x | t < g x} (fun _ => (1 : ℝ))) ≤
          K * Nfun m k 1 l (Set.indicator {x | t < g x} (fun _ => (1 : ℝ))) := by
      intro t ht
      set A := (hfinite t ht).toFinset with hA
      have hind : Set.indicator {x | t < g x} (fun _ => (1 : ℝ)) =
          fun x => if x ∈ A then 1 else 0 := by
        funext x
        simp only [Set.indicator_apply, Set.mem_setOf_eq, hA, Set.Finite.mem_toFinset]
      rw [hind]
      exact hsets A
    calc Nfun m k 1 j g
        = ∫⁻ t in Set.Ioi (0 : ℝ), Nfun m k 1 j (Set.indicator {x | t < g x} (fun _ => (1 : ℝ))) :=
          Nfun_one_coarea k j (fun x => hg0 x)
      _ ≤ ∫⁻ t in Set.Ioi (0 : ℝ), K *
            Nfun m k 1 l (Set.indicator {x | t < g x} (fun _ => (1 : ℝ))) :=
          setLIntegral_mono' measurableSet_Ioi hlevel
      _ = K * Nfun m k 1 l g := by
          rw [lintegral_const_mul' _ _ hK, Nfun_one_coarea k l (fun x => hg0 x)]
  have hp := hpos (fun x => max (f x) 0) (fun x => le_max_right _ _)
    (fun x => max_le (le_abs_self _) (abs_nonneg _))
  have hn' := hpos (fun x => max (-f x) 0) (fun x => le_max_right _ _)
    (fun x => max_le (neg_le_abs _) (abs_nonneg _))
  have h1 := Nfun_comp_le (m := m) k one_pos lipschitz_pos_part l f
  have h2 := Nfun_comp_le (m := m) k one_pos lipschitz_neg_part l f
  rw [ENNReal.coe_one, one_mul] at h1 h2
  calc Nfun m k 1 j f
      ≤ Nfun m k 1 j (fun x => max (f x) 0) + Nfun m k 1 j (fun x => max (-f x) 0) :=
        Nfun_one_le_pos_neg k j f
    _ ≤ K * Nfun m k 1 l (fun x => max (f x) 0) + K * Nfun m k 1 l (fun x => max (-f x) 0) :=
        add_le_add hp hn'
    _ ≤ K * Nfun m k 1 l f + K * Nfun m k 1 l f :=
        add_le_add (mul_le_mul_of_nonneg_left h1 zero_le) (mul_le_mul_of_nonneg_left h2 zero_le)
    _ = 2 * K * Nfun m k 1 l f := by ring

/-! ### Arithmetic slices and the Trudinger-type estimates (`cor:abstract-Trudinger`) -/

/-- The `k`-th arithmetic slice at step `h`: the part of `t` between `kh` and `(k+1)h`. -/
noncomputable def aslice (h : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  max ((k : ℝ) * h) (min t (((k : ℝ) + 1) * h)) - (k : ℝ) * h

theorem aslice_nonneg (h : ℝ) (k : ℕ) (t : ℝ) : 0 ≤ aslice h k t := by
  unfold aslice
  linarith [le_max_left ((k : ℝ) * h) (min t (((k : ℝ) + 1) * h))]

theorem aslice_le {h : ℝ} (hh : 0 ≤ h) (k : ℕ) (t : ℝ) : aslice h k t ≤ h := by
  unfold aslice
  have : max ((k : ℝ) * h) (min t (((k : ℝ) + 1) * h)) ≤ ((k : ℝ) + 1) * h :=
    max_le (by nlinarith) (min_le_right _ _)
  linarith

theorem aslice_eq_top {h : ℝ} (hh : 0 ≤ h) (k : ℕ) {t : ℝ} (ht : ((k : ℝ) + 1) * h ≤ t) :
    aslice h k t = h := by
  unfold aslice
  rw [min_eq_right ht, max_eq_right (by nlinarith)]
  ring

theorem lt_of_aslice_ne_zero {h : ℝ} (k : ℕ) {t : ℝ} (ht : aslice h k t ≠ 0) :
    (k : ℝ) * h < t := by
  by_contra hle
  push_neg at hle
  apply ht
  unfold aslice
  have : min t (((k : ℝ) + 1) * h) ≤ (k : ℝ) * h := (min_le_left _ _).trans hle
  rw [max_eq_left this]
  ring

theorem aslice_mono (h : ℝ) (k : ℕ) {a b : ℝ} (hab : a ≤ b) : aslice h k a ≤ aslice h k b := by
  unfold aslice
  have : min a (((k : ℝ) + 1) * h) ≤ min b (((k : ℝ) + 1) * h) := min_le_min_right _ hab
  linarith [max_le_max_left ((k : ℝ) * h) this]

theorem sum_aslice {h : ℝ} (hh : 0 ≤ h) (t : ℝ) (K : ℕ) :
    ∑ k ∈ Finset.range K, aslice h k t = max 0 (min t ((K : ℝ) * h)) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih]
    unfold aslice
    push_cast
    have hK : 0 ≤ (K : ℝ) * h := by positivity
    rcases le_total t ((K : ℝ) * h) with h1 | h1
    · have h1' : t ≤ ((K : ℝ) + 1) * h := by nlinarith
      rw [min_eq_left h1, min_eq_left h1', max_eq_left h1]
      ring
    · rw [min_eq_right h1, max_eq_right hK]
      rcases le_total t (((K : ℝ) + 1) * h) with h2 | h2
      · rw [min_eq_left h2, max_eq_right h1, max_eq_right (by linarith)]
        ring
      · rw [min_eq_right h2, max_eq_right (by nlinarith), max_eq_right (by nlinarith)]
        ring

theorem sum_aslice_le {h : ℝ} (hh : 0 ≤ h) {p : ℝ} (hp : 1 ≤ p) (K : ℕ) (a b : ℝ) :
    ∑ k ∈ Finset.range K, ENNReal.ofReal |aslice h k a - aslice h k b| ^ p ≤
      ENNReal.ofReal |a - b| ^ p := by
  have hp0 : 0 < p := by linarith
  wlog hab : a ≤ b generalizing a b
  · have := this b a (le_of_not_ge hab)
    rwa [show (fun k => ENNReal.ofReal |aslice h k b - aslice h k a| ^ p) =
      fun k => ENNReal.ofReal |aslice h k a - aslice h k b| ^ p by
        funext k; rw [abs_sub_comm], abs_sub_comm] at this
  have hd : ∀ k, |aslice h k a - aslice h k b| = aslice h k b - aslice h k a := fun k => by
    rw [abs_sub_comm, abs_of_nonneg (by linarith [aslice_mono h k hab])]
  have hclampL : ∀ c lo : ℝ, max lo (min b c) - max lo (min a c) ≤ b - a := by
    intro c lo
    have h1 : min b c - min a c ≤ b - a := by
      simp only [min_def]; split_ifs <;> linarith
    have h2 : max lo (min b c) - max lo (min a c) ≤ min b c - min a c := by
      simp only [max_def]; split_ifs <;> linarith [min_le_min_right c hab]
    linarith
  have hdle : ∀ k, aslice h k b - aslice h k a ≤ b - a := fun k => by
    unfold aslice
    linarith [hclampL (((k : ℝ) + 1) * h) ((k : ℝ) * h)]
  have hsum : ∑ k ∈ Finset.range K, (aslice h k b - aslice h k a) ≤ b - a := by
    rw [Finset.sum_sub_distrib, sum_aslice hh, sum_aslice hh]
    linarith [hclampL ((K : ℝ) * h) 0]
  have hpt : ∀ k, ENNReal.ofReal |aslice h k a - aslice h k b| ^ p ≤
      ENNReal.ofReal ((b - a) ^ (p - 1)) * ENNReal.ofReal (aslice h k b - aslice h k a) := by
    intro k
    have hΔ0 : 0 ≤ aslice h k b - aslice h k a := by linarith [aslice_mono h k hab]
    rw [hd, ENNReal.ofReal_rpow_of_nonneg hΔ0 hp0.le,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (by linarith) _)]
    apply ENNReal.ofReal_le_ofReal
    calc (aslice h k b - aslice h k a) ^ p
        = (aslice h k b - aslice h k a) ^ (p - 1) * (aslice h k b - aslice h k a) := by
          rw [← Real.rpow_add_one' hΔ0 (by linarith), sub_add_cancel]
      _ ≤ (b - a) ^ (p - 1) * (aslice h k b - aslice h k a) :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hΔ0 (hdle k) (by linarith)) hΔ0
  calc ∑ k ∈ Finset.range K, ENNReal.ofReal |aslice h k a - aslice h k b| ^ p
      ≤ ∑ k ∈ Finset.range K, ENNReal.ofReal ((b - a) ^ (p - 1)) *
          ENNReal.ofReal (aslice h k b - aslice h k a) := Finset.sum_le_sum fun k _ => hpt k
    _ = ENNReal.ofReal ((b - a) ^ (p - 1)) *
          ENNReal.ofReal (∑ k ∈ Finset.range K, (aslice h k b - aslice h k a)) := by
        rw [← Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun k _ => by
          linarith [aslice_mono h k hab])]
    _ ≤ ENNReal.ofReal ((b - a) ^ (p - 1)) * ENNReal.ofReal (b - a) := by
        gcongr
    _ = ENNReal.ofReal |a - b| ^ p := by
        rw [abs_sub_comm, abs_of_nonneg (by linarith),
          ← ENNReal.ofReal_mul (Real.rpow_nonneg (by linarith) _),
          ENNReal.ofReal_rpow_of_nonneg (by linarith) hp0.le, ← Real.rpow_add_one' (by linarith)
            (by linarith), sub_add_cancel]

theorem sum_Nfun_aslice_le (k : ℕ → V → V → ℝ≥0∞) {h : ℝ} (hh : 0 ≤ h) {p : ℝ} (hp : 1 ≤ p)
    (K n : ℕ) (f : V → ℝ) :
    ∑ j ∈ Finset.range K, Nfun m k p n (fun x => aslice h j (f x)) ^ p ≤ Nfun m k p n f ^ p := by
  have hp0 : 0 < p := by linarith
  have hpow : ∀ g : V → ℝ, Nfun m k p n g ^ p = ∑' x, ∑' y, ENNReal.ofReal |g x - g y| ^ p *
      (k n x y * (m x : ℝ≥0∞) * (m y : ℝ≥0∞)) := fun g => by
    rw [Nfun, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
  simp_rw [hpow]
  rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  refine ENNReal.tsum_le_tsum fun x => ?_
  rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  refine ENNReal.tsum_le_tsum fun y => ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (sum_aslice_le hh hp K (f x) (f y)) (zero_le)

theorem prod_le_avg_pow (K : ℕ) (hK : 1 ≤ K) (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i) :
    ∏ i ∈ Finset.range K, z i ≤ ((∑ i ∈ Finset.range K, z i) / K) ^ K := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hw : ∑ i ∈ Finset.range K, (1 / (K : ℝ)) = 1 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
  have h := Real.geom_mean_le_arith_mean_weighted (Finset.range K) (fun _ => 1 / (K : ℝ)) z
    (fun _ _ => by positivity) hw (fun i _ => hz i)
  have e1 : ∏ i ∈ Finset.range K, z i = (∏ i ∈ Finset.range K, z i ^ (1 / (K : ℝ))) ^ K := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hz i), one_div_mul_cancel hK0.ne', Real.rpow_one]
  have e2 : ∑ i ∈ Finset.range K, 1 / (K : ℝ) * z i = (∑ i ∈ Finset.range K, z i) / K := by
    rw [← Finset.mul_sum]
    ring
  rw [e1]
  rw [e2] at h
  exact pow_le_pow_left₀ (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hz i) _) h K

/-- [T2] Distribution estimate behind `cor:abstract-Trudinger` (critical case `pα = δ`): for
`g ≥ 0` supported in a finite `F`, every `t > 0` and every integer `K ≥ 1`,
`m(g ≥ t) ≤ m(F) (C 𝒩_{p,1}(g)^p K^{p-1} / t^p)^K`. Proof: the level estimate on the `K`
arithmetic slices of `g` at step `t/K`, multiplied together, and AM–GM with
`∑_j 𝒩(g_j)^p ≤ 𝒩(g)^p`. -/
theorem trudinger_distribution {k : ℕ → V → V → ℝ≥0∞} (hk : IsAveraging m k)
    {p α δ CU m₀ : ℝ} (hp : 1 ≤ p) (hα : 0 < α) (hcrit : p * α = δ) (hCU : 0 < CU)
    (hU : ∀ n : ℕ, 1 ≤ n → ∀ x y, k n x y ≤ ENNReal.ofReal (CU * (n : ℝ) ^ (-δ)))
    (hm₀ : 0 < m₀) (hm : ∀ x, m₀ ≤ (m x : ℝ)) (hP : PropP m k p α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : V → ℝ) (F : Finset V), (∀ x, 0 ≤ g x) → (∀ x, g x ≠ 0 → x ∈ F) →
      Nfun m k p 1 g ≠ ⊤ → ∀ t : ℝ, 0 < t → ∀ K : ℕ, 1 ≤ K →
        ∑ x ∈ F.filter (fun x => t ≤ g x), (m x : ℝ) ≤
          (∑ x ∈ F, (m x : ℝ)) *
            (C * (Nfun m k p 1 g).toReal ^ p * (K : ℝ) ^ (p - 1) / t ^ p) ^ K := by
  have hp0 : 0 < p := by linarith
  have hδ : 0 < δ := by rw [← hcrit]; positivity
  obtain ⟨C₀, hC₀0, hlev⟩ := level_estimate hk hp hα hδ hCU hU hm₀ hm hP
  have hs1 : p * α / δ = 1 := by rw [hcrit, div_self hδ.ne']
  refine ⟨C₀, hC₀0, fun g F hg0 hgF hN t ht K hK => ?_⟩
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  set h := t / K with hh
  have hh0 : 0 < h := div_pos ht hK0
  set A : ℕ → ℝ := fun j => ∑ x ∈ F.filter (fun x => (j : ℝ) * h ≤ g x), (m x : ℝ) with hA
  have hA0 : ∀ j, 0 ≤ A j := fun j => Finset.sum_nonneg fun x _ => by positivity
  set S : ℕ → V → ℝ := fun j x => aslice h j (g x) with hS
  have hNS : ∀ j, Nfun m k p 1 (S j) ≤ Nfun m k p 1 g := by
    intro j
    have h1 := sum_Nfun_aslice_le (m := m) k hh0.le hp (j + 1) 1 g
    have h2 : Nfun m k p 1 (S j) ^ p ≤ Nfun m k p 1 g ^ p :=
      le_trans (Finset.single_le_sum (f := fun i => Nfun m k p 1 (fun x => aslice h i (g x)) ^ p)
        (fun _ _ => zero_le) (Finset.mem_range.mpr (Nat.lt_succ_self j))) h1
    exact (ENNReal.rpow_le_rpow_iff hp0).mp h2
  have hNSt : ∀ j, Nfun m k p 1 (S j) ≠ ⊤ := fun j => ne_top_of_le_ne_top hN (hNS j)
  set Nj : ℕ → ℝ := fun j => (Nfun m k p 1 (S j)).toReal with hNj
  have hNj0 : ∀ j, 0 ≤ Nj j := fun j => ENNReal.toReal_nonneg
  -- one step
  have hstep : ∀ j, h ^ p * A (j + 1) ≤ C₀ * A j * Nj j ^ p := by
    intro j
    set Fj := F.filter (fun x => (j : ℝ) * h < g x) with hFj
    have hl := hlev (S j) Fj h hh0 (fun x => aslice_nonneg _ _ _) (fun x => aslice_le hh0.le j _)
      (fun x hx => by
        have h1 := lt_of_aslice_ne_zero j hx
        refine Finset.mem_filter.mpr ⟨hgF x ?_, h1⟩
        have : 0 ≤ (j : ℝ) * h := by positivity
        exact (lt_of_le_of_lt this h1).ne')
    rw [hs1, Real.rpow_one] at hl
    have hsub1 : A (j + 1) ≤ ∑ x ∈ Fj.filter (fun x => h ≤ S j x), (m x : ℝ) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ => by positivity
      intro x hx
      obtain ⟨hxF, hxl⟩ := Finset.mem_filter.mp hx
      push_cast at hxl
      have hlt : (j : ℝ) * h < g x := by nlinarith
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hxF, hlt⟩, ?_⟩
      rw [hS]
      exact (aslice_eq_top hh0.le j hxl).ge
    have hsub2 : ∑ x ∈ Fj, (m x : ℝ) ≤ A j := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ => by positivity
      intro x hx
      obtain ⟨hxF, hxl⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hxF, hxl.le⟩
    have hNp : Nfun m k p 1 (S j) ^ p = ENNReal.ofReal (Nj j ^ p) := by
      rw [hNj, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp0.le,
        ENNReal.ofReal_toReal (hNSt j)]
    rw [hNp, ← ENNReal.ofReal_mul (by positivity)] at hl
    have hl' := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hl
    calc h ^ p * A (j + 1) ≤ h ^ p * ∑ x ∈ Fj.filter (fun x => h ≤ S j x), (m x : ℝ) :=
          mul_le_mul_of_nonneg_left hsub1 (by positivity)
      _ ≤ C₀ * (∑ x ∈ Fj, (m x : ℝ)) * Nj j ^ p := hl'
      _ ≤ C₀ * A j * Nj j ^ p := by gcongr
  -- iterate
  have hiter : ∀ J, A J ≤ A 0 * ∏ i ∈ Finset.range J, (C₀ * Nj i ^ p / h ^ p) := by
    intro J
    induction J with
    | zero => simp
    | succ J ih =>
      rw [Finset.prod_range_succ]
      have h1 := hstep J
      have hhp : 0 < h ^ p := by positivity
      have h2 : A (J + 1) ≤ A J * (C₀ * Nj J ^ p / h ^ p) := by
        rw [mul_div_assoc', le_div_iff₀ hhp]
        nlinarith
      calc A (J + 1) ≤ A J * (C₀ * Nj J ^ p / h ^ p) := h2
        _ ≤ (A 0 * ∏ i ∈ Finset.range J, (C₀ * Nj i ^ p / h ^ p)) * (C₀ * Nj J ^ p / h ^ p) :=
            mul_le_mul_of_nonneg_right ih (by positivity)
        _ = _ := by ring
  -- AM–GM and the truncation property
  have hsumN : ∑ i ∈ Finset.range K, Nj i ^ p ≤ (Nfun m k p 1 g).toReal ^ p := by
    have h1 := sum_Nfun_aslice_le (m := m) k hh0.le hp K 1 g
    have e : ∀ i, Nfun m k p 1 (fun x => aslice h i (g x)) ^ p = ENNReal.ofReal (Nj i ^ p) := by
      intro i
      rw [hNj, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp0.le,
        ENNReal.ofReal_toReal (hNSt i)]
    simp_rw [e] at h1
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity),
      ← ENNReal.ofReal_toReal hN, ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp0.le] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
  have hprod : ∏ i ∈ Finset.range K, (C₀ * Nj i ^ p / h ^ p) ≤
      (C₀ * (Nfun m k p 1 g).toReal ^ p * (K : ℝ) ^ (p - 1) / t ^ p) ^ K := by
    have hg := prod_le_avg_pow K hK (fun i => C₀ * Nj i ^ p / h ^ p) (fun i => by positivity)
    refine hg.trans (pow_le_pow_left₀ (by positivity) ?_ K)
    have hKh : (K : ℝ) * h ^ p = t ^ p / (K : ℝ) ^ (p - 1) := by
      rw [hh, Real.div_rpow ht.le hK0.le, Real.rpow_sub hK0, Real.rpow_one]
      field_simp
    calc (∑ i ∈ Finset.range K, C₀ * Nj i ^ p / h ^ p) / K
        = C₀ * (∑ i ∈ Finset.range K, Nj i ^ p) / ((K : ℝ) * h ^ p) := by
          rw [← Finset.sum_div, ← Finset.mul_sum, div_div, mul_comm (h ^ p)]
      _ ≤ C₀ * (Nfun m k p 1 g).toReal ^ p / ((K : ℝ) * h ^ p) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsumN hC₀0) (by positivity)
      _ = C₀ * (Nfun m k p 1 g).toReal ^ p * (K : ℝ) ^ (p - 1) / t ^ p := by
          rw [hKh]
          have : (0 : ℝ) < (K : ℝ) ^ (p - 1) := by positivity
          have : (0 : ℝ) < t ^ p := by positivity
          field_simp
  have hA0F : A 0 ≤ ∑ x ∈ F, (m x : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun x _ _ => by positivity
  have hKt : (K : ℝ) * h = t := by rw [hh]; field_simp
  calc ∑ x ∈ F.filter (fun x => t ≤ g x), (m x : ℝ) = A K := by rw [hA]; simp only [hKt]
    _ ≤ A 0 * ∏ i ∈ Finset.range K, (C₀ * Nj i ^ p / h ^ p) := hiter K
    _ ≤ (∑ x ∈ F, (m x : ℝ)) *
          (C₀ * (Nfun m k p 1 g).toReal ^ p * (K : ℝ) ^ (p - 1) / t ^ p) ^ K :=
        mul_le_mul hA0F hprod (Finset.prod_nonneg fun i _ => by positivity)
          (Finset.sum_nonneg fun x _ => by positivity)

/-- [T2] `eq:abstract-critical-logarithmic` (critical case `pα = δ`, `p > 1`): if
`supp f ⊆ F` (finite), then `‖f‖_∞ ≤ C 𝒩_{p,1}(f) [log(e m(F)/m_*)]^{1-1/p}`. From
`trudinger_distribution` with `K = ⌈2 log(e m(F)/m_*)⌉`. -/
theorem critical_logarithmic {k : ℕ → V → V → ℝ≥0∞} (hk : IsAveraging m k)
    {p α δ CU m₀ : ℝ} (hp : 1 < p) (hα : 0 < α) (hcrit : p * α = δ) (hCU : 0 < CU)
    (hU : ∀ n : ℕ, 1 ≤ n → ∀ x y, k n x y ≤ ENNReal.ofReal (CU * (n : ℝ) ^ (-δ)))
    (hm₀ : 0 < m₀) (hm : ∀ x, m₀ ≤ (m x : ℝ)) (hP : PropP m k p α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : V → ℝ) (F : Finset V), (∀ x, f x ≠ 0 → x ∈ F) →
      Nfun m k p 1 f ≠ ⊤ → ∀ x, f x ≠ 0 → |f x| ≤ C * (Nfun m k p 1 f).toReal *
        Real.log (Real.exp 1 * (∑ y ∈ F, (m y : ℝ)) / m₀) ^ ((p - 1) / p) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨C₀, hC₀0, hD⟩ := trudinger_distribution hk hp.le hα hcrit hCU hU hm₀ hm hP
  refine ⟨(Real.exp 1 * C₀) ^ (1 / p) * 3, by positivity, fun f F hF hN x hx => ?_⟩
  set g : V → ℝ := fun y => |f y| with hgdef
  have hg0 : ∀ y, 0 ≤ g y := fun y => abs_nonneg _
  have hgF : ∀ y, g y ≠ 0 → y ∈ F := fun y hy => hF y (by simpa [hgdef] using hy)
  have hNg : Nfun m k p 1 g ≤ Nfun m k p 1 f := by
    have h := Nfun_comp_le (m := m) k (p := p) hp0 lipschitzWith_one_norm 1 f
    have e' : (fun x : ℝ => ‖x‖) ∘ f = g := by
      funext y
      simp [hgdef, Real.norm_eq_abs]
    rw [e', ENNReal.coe_one, one_mul] at h
    exact h
  have hNgt : Nfun m k p 1 g ≠ ⊤ := ne_top_of_le_ne_top hN hNg
  set N := (Nfun m k p 1 g).toReal with hNdef
  have hNN : N ≤ (Nfun m k p 1 f).toReal := ENNReal.toReal_mono hN hNg
  have hN0 : 0 ≤ N := ENNReal.toReal_nonneg
  set mF := ∑ y ∈ F, (m y : ℝ) with hmF
  have hxF : x ∈ F := hF x hx
  set t := |f x| with ht
  have ht0 : 0 < t := abs_pos.mpr hx
  have hmx : m₀ ≤ (m x : ℝ) := hm x
  have hmxF : (m x : ℝ) ≤ mF := Finset.single_le_sum (f := fun y => (m y : ℝ))
    (fun _ _ => by positivity) hxF
  have hmF0 : 0 < mF := lt_of_lt_of_le hm₀ (hmx.trans hmxF)
  have he1 : 1 < Real.exp 1 := by
    have := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
    linarith
  have hy0 : 0 < Real.exp 1 * mF / m₀ := by positivity
  set L := Real.log (Real.exp 1 * mF / m₀) with hL
  have hL1 : 1 ≤ L := by
    rw [hL, Real.le_log_iff_exp_le hy0, le_div_iff₀ hm₀]
    nlinarith [Real.exp_pos 1]
  set K := ⌈2 * L⌉₊ with hK
  have hKge : 2 * L ≤ K := Nat.le_ceil _
  have hKlt : (K : ℝ) < 2 * L + 1 := Nat.ceil_lt_add_one (by linarith)
  have hK1 : 1 ≤ K := by
    have : (1 : ℝ) ≤ K := by linarith
    exact_mod_cast this
  have hK0 : (0 : ℝ) < K := by linarith
  have hDist := hD g F hg0 hgF hNgt t ht0 K hK1
  have hlow : m₀ ≤ ∑ y ∈ F.filter (fun y => t ≤ g y), (m y : ℝ) :=
    hmx.trans (Finset.single_le_sum (f := fun y => (m y : ℝ)) (fun _ _ => by positivity)
      (Finset.mem_filter.mpr ⟨hxF, le_refl _⟩))
  have hkey : t ^ p ≤ Real.exp 1 * C₀ * N ^ p * (K : ℝ) ^ (p - 1) := by
    by_contra hcon
    push_neg at hcon
    set base := C₀ * N ^ p * (K : ℝ) ^ (p - 1) / t ^ p with hbase
    have htp : 0 < t ^ p := by positivity
    have hb0 : 0 ≤ base := by positivity
    have hb1 : base ≤ Real.exp (-1) := by
      rw [hbase, div_le_iff₀ htp, Real.exp_neg]
      have he := Real.exp_pos 1
      rw [inv_mul_eq_div, le_div_iff₀ he]
      linarith
    have h2L : Real.exp (2 * L) = (Real.exp 1 * mF / m₀) ^ 2 := by
      rw [show (2 : ℝ) * L = ((2 : ℕ) : ℝ) * L by norm_num, Real.exp_nat_mul, hL,
        Real.exp_log hy0]
    have hbK : base ^ K ≤ ((Real.exp 1 * mF / m₀) ^ 2)⁻¹ := by
      calc base ^ K ≤ Real.exp (-1) ^ K := pow_le_pow_left₀ hb0 hb1 K
        _ = Real.exp (-(K : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
        _ ≤ Real.exp (-(2 * L)) := Real.exp_le_exp.mpr (by linarith)
        _ = ((Real.exp 1 * mF / m₀) ^ 2)⁻¹ := by rw [Real.exp_neg, h2L]
    have h3 : m₀ ≤ mF * ((Real.exp 1 * mF / m₀) ^ 2)⁻¹ :=
      hlow.trans (hDist.trans (mul_le_mul_of_nonneg_left hbK hmF0.le))
    have h4 : mF * ((Real.exp 1 * mF / m₀) ^ 2)⁻¹ < m₀ := by
      have e' : mF * ((Real.exp 1 * mF / m₀) ^ 2)⁻¹ = m₀ ^ 2 / (Real.exp 1 ^ 2 * mF) := by
        field_simp
      rw [e', div_lt_iff₀ (by positivity)]
      have hmm : m₀ ≤ mF := hmx.trans hmxF
      have he2 : 1 < Real.exp 1 ^ 2 := by nlinarith
      calc m₀ ^ 2 = m₀ * m₀ := by ring
        _ ≤ m₀ * mF := mul_le_mul_of_nonneg_left hmm hm₀.le
        _ < m₀ * (Real.exp 1 ^ 2 * mF) := by
            apply mul_lt_mul_of_pos_left _ hm₀
            nlinarith
    linarith
  have hroot : t ≤ (Real.exp 1 * C₀) ^ (1 / p) * N * (K : ℝ) ^ ((p - 1) / p) := by
    calc t = (t ^ p) ^ (1 / p) := by
          rw [← Real.rpow_mul ht0.le, mul_one_div_cancel hp0.ne', Real.rpow_one]
      _ ≤ (Real.exp 1 * C₀ * N ^ p * (K : ℝ) ^ (p - 1)) ^ (1 / p) :=
          Real.rpow_le_rpow (by positivity) hkey (by positivity)
      _ = (Real.exp 1 * C₀) ^ (1 / p) * N * (K : ℝ) ^ ((p - 1) / p) := by
          rw [Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hN0,
            ← Real.rpow_mul hK0.le, mul_one_div_cancel hp0.ne', Real.rpow_one]
          congr 2
          ring
  have hKL : (K : ℝ) ^ ((p - 1) / p) ≤ 3 * L ^ ((p - 1) / p) := by
    have hx0 : 0 ≤ (p - 1) / p := div_nonneg (by linarith) hp0.le
    have hx1 : (p - 1) / p ≤ 1 := by rw [div_le_one hp0]; linarith
    calc (K : ℝ) ^ ((p - 1) / p) ≤ (3 * L) ^ ((p - 1) / p) :=
          Real.rpow_le_rpow hK0.le (by linarith) hx0
      _ = 3 ^ ((p - 1) / p) * L ^ ((p - 1) / p) := Real.mul_rpow (by norm_num) (by linarith)
      _ ≤ 3 * L ^ ((p - 1) / p) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          calc (3 : ℝ) ^ ((p - 1) / p) ≤ 3 ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) hx1
            _ = 3 := Real.rpow_one 3
  calc t ≤ (Real.exp 1 * C₀) ^ (1 / p) * N * (K : ℝ) ^ ((p - 1) / p) := hroot
    _ ≤ (Real.exp 1 * C₀) ^ (1 / p) * (Nfun m k p 1 f).toReal * (3 * L ^ ((p - 1) / p)) := by
        gcongr
    _ = (Real.exp 1 * C₀) ^ (1 / p) * 3 * (Nfun m k p 1 f).toReal * L ^ ((p - 1) / p) := by ring

theorem geom_sum_le_inv {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∑ i ∈ Finset.range n, r ^ i ≤ (1 - r)⁻¹ := by
  rw [geom_sum_eq hr1.ne n]
  have h1 : 0 < 1 - r := by linarith
  have hrn : 0 ≤ r ^ n := pow_nonneg hr0 n
  rw [show (r ^ n - 1) / (r - 1) = (1 - r ^ n) / (1 - r) by
    rw [div_eq_div_iff (by linarith) (by linarith)]; ring, inv_eq_one_div]
  exact div_le_div_of_nonneg_right (by linarith) h1.le

/-- [T2] `eq:abstract-Trudinger` (critical case `pα = δ`, `p > 1`): there are `c, C > 0` with
`∑_{x ∈ F} exp[c (|f(x)|/𝒩_{p,1}(f))^{p/(p-1)}] m(x) ≤ C m(F)` whenever `supp f ⊆ F`
(finite) and `0 < 𝒩_{p,1}(f) < ∞`. From `trudinger_distribution` at the levels
`t_n = 𝒩 (n/c)^{1-1/p}` with `K = n`. -/
theorem trudinger {k : ℕ → V → V → ℝ≥0∞} (hk : IsAveraging m k)
    {p α δ CU m₀ : ℝ} (hp : 1 < p) (hα : 0 < α) (hcrit : p * α = δ) (hCU : 0 < CU)
    (hU : ∀ n : ℕ, 1 ≤ n → ∀ x y, k n x y ≤ ENNReal.ofReal (CU * (n : ℝ) ^ (-δ)))
    (hm₀ : 0 < m₀) (hm : ∀ x, m₀ ≤ (m x : ℝ)) (hP : PropP m k p α) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ (f : V → ℝ) (F : Finset V), (∀ x, f x ≠ 0 → x ∈ F) →
      Nfun m k p 1 f ≠ ⊤ → 0 < (Nfun m k p 1 f).toReal →
      ∑ x ∈ F, Real.exp (c * (|f x| / (Nfun m k p 1 f).toReal) ^ (p / (p - 1))) * (m x : ℝ) ≤
        C * ∑ x ∈ F, (m x : ℝ) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  obtain ⟨C₀, hC₀0, hD⟩ := trudinger_distribution hk hp.le hα hcrit hCU hU hm₀ hm hP
  set q := p / (p - 1) with hq
  have hq0 : 0 < q := div_pos hp0 hp1
  have hpq : p / q = p - 1 := by rw [hq]; field_simp
  set c := (Real.exp (-2) / (C₀ + 1)) ^ (1 / (p - 1)) with hc
  have hc0 : 0 < c := by positivity
  have hcp : C₀ * c ^ (p - 1) ≤ Real.exp (-2) := by
    have e : c ^ (p - 1) = Real.exp (-2) / (C₀ + 1) := by
      rw [hc, ← Real.rpow_mul (by positivity), one_div_mul_cancel hp1.ne', Real.rpow_one]
    rw [e, mul_div_assoc']
    rw [div_le_iff₀ (by linarith)]
    nlinarith [Real.exp_pos (-2)]
  have he1 : 1 < Real.exp 1 := by
    have := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
    linarith
  set r := Real.exp (-1) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := by rw [hr]; exact Real.exp_lt_one_iff.mpr (by norm_num)
  refine ⟨c, Real.exp 1 * (1 + (1 - r)⁻¹), hc0, by positivity, fun f F hF hN hNpos => ?_⟩
  set Nf := (Nfun m k p 1 f).toReal with hNf
  set g : V → ℝ := fun y => |f y| with hgdef
  have hg0 : ∀ y, 0 ≤ g y := fun y => abs_nonneg _
  have hgF : ∀ y, g y ≠ 0 → y ∈ F := fun y hy => hF y (by simpa [hgdef] using hy)
  have hNg : Nfun m k p 1 g ≤ Nfun m k p 1 f := by
    have h := Nfun_comp_le (m := m) k (p := p) hp0 lipschitzWith_one_norm 1 f
    have e' : (fun x : ℝ => ‖x‖) ∘ f = g := by
      funext y
      simp [hgdef, Real.norm_eq_abs]
    rw [e', ENNReal.coe_one, one_mul] at h
    exact h
  have hNgt : Nfun m k p 1 g ≠ ⊤ := ne_top_of_le_ne_top hN hNg
  have hNN : (Nfun m k p 1 g).toReal ≤ Nf := ENNReal.toReal_mono hN hNg
  set mF := ∑ y ∈ F, (m y : ℝ) with hmF
  have hmF0 : 0 ≤ mF := Finset.sum_nonneg fun y _ => by positivity
  set v : V → ℝ := fun x => c * (g x / Nf) ^ q with hv
  have hv0 : ∀ x, 0 ≤ v x := fun x => by positivity
  set nx : V → ℕ := fun x => ⌊v x⌋₊ with hnx
  -- level sets
  have hlevel : ∀ n : ℕ, 1 ≤ n →
      ∑ x ∈ F.filter (fun x => n ≤ nx x), (m x : ℝ) ≤ mF * r ^ (2 * n) := by
    intro n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    set t := Nf * ((n : ℝ) / c) ^ (1 / q) with ht
    have ht0 : 0 < t := by positivity
    have hsub : ∑ x ∈ F.filter (fun x => n ≤ nx x), (m x : ℝ) ≤
        ∑ x ∈ F.filter (fun x => t ≤ g x), (m x : ℝ) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ => by positivity
      intro x hx
      obtain ⟨hxF, hxn⟩ := Finset.mem_filter.mp hx
      refine Finset.mem_filter.mpr ⟨hxF, ?_⟩
      have h1 : (n : ℝ) ≤ v x := le_trans (by exact_mod_cast hxn) (Nat.floor_le (hv0 x))
      have h2 : (n : ℝ) / c ≤ (g x / Nf) ^ q := by
        rw [div_le_iff₀ hc0]
        simp only [hv] at h1
        linarith
      have h3 : ((n : ℝ) / c) ^ (1 / q) ≤ g x / Nf := by
        calc ((n : ℝ) / c) ^ (1 / q) ≤ ((g x / Nf) ^ q) ^ (1 / q) :=
              Real.rpow_le_rpow (by positivity) h2 (by positivity)
          _ = g x / Nf := by
              rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hq0.ne', Real.rpow_one]
      rw [ht]
      rw [le_div_iff₀ hNpos] at h3
      linarith
    have hdist := hD g F hg0 hgF hNgt t ht0 n hn
    have hbase : C₀ * (Nfun m k p 1 g).toReal ^ p * (n : ℝ) ^ (p - 1) / t ^ p ≤ r ^ 2 := by
      have htp : t ^ p = Nf ^ p * ((n : ℝ) / c) ^ (p - 1) := by
        rw [ht, Real.mul_rpow hNpos.le (by positivity), ← Real.rpow_mul (by positivity)]
        congr 2
        rw [hq]
        field_simp
      rw [htp, div_le_iff₀ (by positivity)]
      have hr2 : r ^ 2 = Real.exp (-2) := by
        rw [hr, ← Real.exp_nat_mul]
        norm_num
      rw [hr2]
      have e2 : ((n : ℝ) / c) ^ (p - 1) = (n : ℝ) ^ (p - 1) / c ^ (p - 1) :=
        Real.div_rpow (by positivity) hc0.le _
      rw [e2]
      have hcp' : 0 < c ^ (p - 1) := by positivity
      have hNp : (Nfun m k p 1 g).toReal ^ p ≤ Nf ^ p :=
        Real.rpow_le_rpow ENNReal.toReal_nonneg hNN hp0.le
      have hnp : 0 < (n : ℝ) ^ (p - 1) := by positivity
      calc C₀ * (Nfun m k p 1 g).toReal ^ p * (n : ℝ) ^ (p - 1)
          ≤ C₀ * Nf ^ p * (n : ℝ) ^ (p - 1) := by gcongr
        _ = (C₀ * c ^ (p - 1)) * (Nf ^ p * ((n : ℝ) ^ (p - 1) / c ^ (p - 1))) := by
            field_simp
        _ ≤ Real.exp (-2) * (Nf ^ p * ((n : ℝ) ^ (p - 1) / c ^ (p - 1))) := by
            gcongr
    calc ∑ x ∈ F.filter (fun x => n ≤ nx x), (m x : ℝ)
        ≤ ∑ x ∈ F.filter (fun x => t ≤ g x), (m x : ℝ) := hsub
      _ ≤ mF * (C₀ * (Nfun m k p 1 g).toReal ^ p * (n : ℝ) ^ (p - 1) / t ^ p) ^ n := hdist
      _ ≤ mF * (r ^ 2) ^ n := by
          apply mul_le_mul_of_nonneg_left _ hmF0
          exact pow_le_pow_left₀ (by positivity) hbase n
      _ = mF * r ^ (2 * n) := by rw [pow_mul]
  -- pointwise exponential bound
  set M := F.sup nx with hM
  have hpt : ∀ x ∈ F, Real.exp (c * (|f x| / Nf) ^ q) ≤
      Real.exp 1 * ∑ n ∈ Finset.range (M + 1), (if n ≤ nx x then Real.exp 1 ^ n else 0) := by
    intro x hx
    have hnxM : nx x ≤ M := Finset.le_sup (f := nx) hx
    have h1 : c * (|f x| / Nf) ^ q < (nx x : ℝ) + 1 := Nat.lt_floor_add_one _
    calc Real.exp (c * (|f x| / Nf) ^ q) ≤ Real.exp ((nx x : ℝ) + 1) :=
          Real.exp_le_exp.mpr h1.le
      _ = Real.exp 1 * Real.exp 1 ^ nx x := by
          rw [Real.exp_add, ← Real.exp_nat_mul, mul_comm, mul_one]
      _ ≤ Real.exp 1 * ∑ n ∈ Finset.range (M + 1), (if n ≤ nx x then Real.exp 1 ^ n else 0) := by
          apply mul_le_mul_of_nonneg_left _ (Real.exp_pos 1).le
          refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun n =>
            if n ≤ nx x then Real.exp 1 ^ n else 0) (fun n _ => by positivity)
            (Finset.mem_range.mpr (Nat.lt_succ_of_le hnxM)))
          simp
  -- sum
  have hterm : ∀ n ∈ Finset.range (M + 1),
      Real.exp 1 ^ n * ∑ x ∈ F.filter (fun x => n ≤ nx x), (m x : ℝ) ≤
        mF * ((if n = 0 then 1 else 0) + r ^ n) := by
    intro n _
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [pow_zero, one_mul, if_true]
      have : ∑ x ∈ F.filter (fun x => 0 ≤ nx x), (m x : ℝ) ≤ mF :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun x _ _ => by positivity
      nlinarith [pow_nonneg hr0 0]
    · rw [if_neg hn.ne']
      have hl := hlevel n hn
      have hern : Real.exp 1 ^ n * r ^ (2 * n) = r ^ n := by
        rw [hr, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        push_cast
        ring
      calc Real.exp 1 ^ n * ∑ x ∈ F.filter (fun x => n ≤ nx x), (m x : ℝ)
          ≤ Real.exp 1 ^ n * (mF * r ^ (2 * n)) :=
            mul_le_mul_of_nonneg_left hl (by positivity)
        _ = mF * r ^ n := by rw [← hern]; ring
        _ ≤ mF * (0 + r ^ n) := by rw [zero_add]
  calc ∑ x ∈ F, Real.exp (c * (|f x| / Nf) ^ q) * (m x : ℝ)
      ≤ ∑ x ∈ F, Real.exp 1 *
          ∑ n ∈ Finset.range (M + 1), (if n ≤ nx x then Real.exp 1 ^ n else 0) * (m x : ℝ) :=
        Finset.sum_le_sum fun x hx => by
          rw [← Finset.sum_mul, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (hpt x hx) (by positivity)
    _ = Real.exp 1 * ∑ n ∈ Finset.range (M + 1),
          Real.exp 1 ^ n * ∑ x ∈ F.filter (fun x => n ≤ nx x), (m x : ℝ) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ => ?_
        split_ifs <;> simp
    _ ≤ Real.exp 1 * ∑ n ∈ Finset.range (M + 1), mF * ((if n = 0 then 1 else 0) + r ^ n) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (Real.exp_pos 1).le
    _ ≤ Real.exp 1 * (1 + (1 - r)⁻¹) * mF := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_eq' (Finset.range (M + 1)) 0,
          if_pos (Finset.mem_range.mpr (Nat.succ_pos M))]
        have hg := geom_sum_le_inv hr0 hr1 (M + 1)
        have he0 : 0 ≤ Real.exp 1 * mF := by positivity
        calc Real.exp 1 * (mF * (1 + ∑ i ∈ Finset.range (M + 1), r ^ i))
            = Real.exp 1 * mF * (1 + ∑ i ∈ Finset.range (M + 1), r ^ i) := by ring
          _ ≤ Real.exp 1 * mF * (1 + (1 - r)⁻¹) := by gcongr
          _ = Real.exp 1 * (1 + (1 - r)⁻¹) * mF := by ring

/-- [T2] `eq:abstract-supported-GN` (supercritical `pα > δ`): if `supp f ⊆ F` (finite), then
`‖f‖_∞ ≤ C 𝒩_{p,1}(f) m(F)^{α/δ - 1/p}`. -/
theorem linfty_supported_of_P {k : ℕ → V → V → ℝ≥0∞} (hk : IsAveraging m k)
    {p α δ CU m₀ : ℝ} (hp : 1 ≤ p) (hα : 0 < α) (hδ : 0 < δ) (hsup : δ < p * α) (hCU : 0 < CU)
    (hU : ∀ n : ℕ, 1 ≤ n → ∀ x y, k n x y ≤ ENNReal.ofReal (CU * (n : ℝ) ^ (-δ)))
    (hm₀ : 0 < m₀) (hm : ∀ x, m₀ ≤ (m x : ℝ)) (hP : PropP m k p α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : V → ℝ) (F : Finset V), (∀ y, f y ≠ 0 → y ∈ F) →
      Nfun m k p 1 f ≠ ⊤ → ∀ x,
      |f x| ≤ C * (Nfun m k p 1 f).toReal * (∑ y ∈ F, (m y : ℝ)) ^ (α / δ - 1 / p) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨C, hC0, hC⟩ := linfty_of_P_super_fin hk hp hα hδ hsup one_pos hCU hU hm₀ hm hP
  set θ : ℝ := p * δ / (p * δ + 1 * (p * α - δ)) with hθ
  have hpαδ : 0 < p * α - δ := by linarith
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ < 1 := by
    rw [hθ, div_lt_one (by positivity)]
    linarith
  have hexp : (1 - θ) / θ = α / δ - 1 / p := by
    rw [hθ]
    field_simp
    ring
  refine ⟨C ^ (1 / θ), by positivity, fun f F hF hN x => ?_⟩
  set Nr := (Nfun m k p 1 f).toReal with hNr
  have hNr0 : 0 ≤ Nr := ENNReal.toReal_nonneg
  set mF := ∑ y ∈ F, (m y : ℝ) with hmF
  have hmF0 : 0 ≤ mF := Finset.sum_nonneg fun y _ => by positivity
  -- a maximizing point
  rcases F.eq_empty_or_nonempty with hFe | hFne
  · have : f x = 0 := by
      by_contra h
      have := hF x h
      rw [hFe] at this
      exact absurd this (Finset.notMem_empty x)
    rw [this, abs_zero]
    positivity
  obtain ⟨x₀, hx₀F, hx₀⟩ := F.exists_max_image (fun y => |f y|) hFne
  set M := |f x₀| with hM
  have hfx : |f x| ≤ M := by
    by_cases hx : x ∈ F
    · exact hx₀ x hx
    · have : f x = 0 := by
        by_contra h
        exact hx (hF x h)
      rw [this, abs_zero]
      exact abs_nonneg _
  refine hfx.trans ?_
  rcases (abs_nonneg (f x₀)).eq_or_lt with hM0 | hMpos
  · rw [hM, ← hM0]
    positivity
  have h1 := hC f F hF hN x₀
  simp only [Real.rpow_one] at h1
  -- `∑ |f| m ≤ M m(F)`
  have hS : ∑ y ∈ F, |f y| * (m y : ℝ) ≤ M * mF := by
    rw [hmF, Finset.mul_sum]
    exact Finset.sum_le_sum fun y hy => mul_le_mul_of_nonneg_right (hx₀ y hy) (by positivity)
  have hS0 : 0 ≤ ∑ y ∈ F, |f y| * (m y : ℝ) := Finset.sum_nonneg fun y _ => by positivity
  rw [div_one] at h1
  have h2 : M ≤ C * Nr ^ θ * (M * mF) ^ (1 - θ) :=
    h1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hS0 hS (by linarith))
      (by positivity))
  rw [Real.mul_rpow hMpos.le hmF0] at h2
  have hsplit : M = M ^ θ * M ^ (1 - θ) := by
    rw [← Real.rpow_add hMpos, add_sub_cancel, Real.rpow_one]
  have h3 : M ^ θ ≤ C * Nr ^ θ * mF ^ (1 - θ) := by
    have hpos : 0 < M ^ (1 - θ) := Real.rpow_pos_of_pos hMpos _
    have : M ^ θ * M ^ (1 - θ) ≤ (C * Nr ^ θ * mF ^ (1 - θ)) * M ^ (1 - θ) := by
      rw [← hsplit]
      linarith [h2]
    exact le_of_mul_le_mul_right this hpos
  calc M = (M ^ θ) ^ (1 / θ) := by
        rw [← Real.rpow_mul hMpos.le, mul_one_div_cancel hθ0.ne', Real.rpow_one]
    _ ≤ (C * Nr ^ θ * mF ^ (1 - θ)) ^ (1 / θ) :=
        Real.rpow_le_rpow (by positivity) h3 (by positivity)
    _ = C ^ (1 / θ) * Nr * mF ^ (α / δ - 1 / p) := by
        rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hC0 (by positivity),
          ← Real.rpow_mul hNr0, ← Real.rpow_mul hmF0, mul_one_div_cancel hθ0.ne', Real.rpow_one,
          show (1 - θ) * (1 / θ) = (1 - θ) / θ by ring, hexp]

/-- [T2] `eq:abstract-Nash` in the supercritical case `pα > δ`, `p > 1`, finitely supported `f`:
`‖f‖_p ≤ C 𝒩_{p,1}(f)^{η} ‖f‖_1^{1-η}`, `η = (p-1)δ/(p(α+δ) - δ)`. -/
theorem nash_of_P_super_fin {k : ℕ → V → V → ℝ≥0∞} (hk : IsAveraging m k)
    {p α δ CU m₀ : ℝ} (hp : 1 < p) (hα : 0 < α) (hδ : 0 < δ) (hsup : δ < p * α) (hCU : 0 < CU)
    (hU : ∀ n : ℕ, 1 ≤ n → ∀ x y, k n x y ≤ ENNReal.ofReal (CU * (n : ℝ) ^ (-δ)))
    (hm₀ : 0 < m₀) (hm : ∀ x, m₀ ≤ (m x : ℝ)) (hP : PropP m k p α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : V → ℝ) (F : Finset V), (∀ y, f y ≠ 0 → y ∈ F) →
      Nfun m k p 1 f ≠ ⊤ →
      (∑ y ∈ F, |f y| ^ p * (m y : ℝ)) ^ (1 / p) ≤
        C * (Nfun m k p 1 f).toReal ^ ((p - 1) * δ / (p * (α + δ) - δ)) *
          (∑ y ∈ F, |f y| * (m y : ℝ)) ^ (1 - (p - 1) * δ / (p * (α + δ) - δ)) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨C, hC0, hC⟩ := linfty_of_P_super_fin hk hp.le hα hδ hsup one_pos hCU hU hm₀ hm hP
  set θ : ℝ := p * δ / (p * δ + 1 * (p * α - δ)) with hθ
  have hpαδ : 0 < p * α - δ := by linarith
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ < 1 := by
    rw [hθ, div_lt_one (by positivity)]
    linarith
  have hη : (p - 1) * δ / (p * (α + δ) - δ) = θ * ((p - 1) / p) := by
    rw [hθ]
    have : p * (α + δ) - δ ≠ 0 := by nlinarith
    field_simp
    ring
  have hη1 : 1 - (p - 1) * δ / (p * (α + δ) - δ) = (1 - θ) * ((p - 1) / p) + 1 / p := by
    rw [hη]
    field_simp
    ring
  refine ⟨C ^ ((p - 1) / p), by positivity, fun f F hF hN => ?_⟩
  set Nr := (Nfun m k p 1 f).toReal with hNr
  have hNr0 : 0 ≤ Nr := ENNReal.toReal_nonneg
  set S1 := ∑ y ∈ F, |f y| * (m y : ℝ) with hS1
  have hS10 : 0 ≤ S1 := Finset.sum_nonneg fun y _ => by positivity
  set M := C * Nr ^ θ * S1 ^ (1 - θ) with hM
  have hM0 : 0 ≤ M := by positivity
  have hbd : ∀ y, |f y| ≤ M := fun y => by
    have := hC f F hF hN y
    simp only [Real.rpow_one, div_one] at this
    exact this
  have hSp : ∑ y ∈ F, |f y| ^ p * (m y : ℝ) ≤ M ^ (p - 1) * S1 := by
    rw [hS1, Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    have e : |f y| ^ p = |f y| ^ (p - 1) * |f y| := by
      rw [← Real.rpow_add_one' (abs_nonneg _) (by linarith), sub_add_cancel]
    rw [e, mul_assoc]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _) (hbd y) (by linarith))
      (by positivity)
  calc (∑ y ∈ F, |f y| ^ p * (m y : ℝ)) ^ (1 / p)
      ≤ (M ^ (p - 1) * S1) ^ (1 / p) :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun y _ => by positivity) hSp (by positivity)
    _ = C ^ ((p - 1) / p) * Nr ^ (θ * ((p - 1) / p)) *
          S1 ^ ((1 - θ) * ((p - 1) / p) + 1 / p) := by
        rw [Real.mul_rpow (by positivity) hS10, ← Real.rpow_mul hM0, hM,
          Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hC0 (by positivity),
          ← Real.rpow_mul hNr0, ← Real.rpow_mul hS10, Real.rpow_add' hS10 (by
            have : 0 < (1 - θ) * ((p - 1) / p) + 1 / p := by
              have : 0 < 1 - θ := by linarith
              have : 0 < (p - 1) / p := div_pos (by linarith) hp0
              positivity
            linarith)]
        rw [show (p - 1) * (1 / p) = (p - 1) / p by ring]
        ring
    _ = _ := by rw [hη1, hη]


/-! ### Weak monotonicity versions: stacking the families `(k_{ns})_{n ≥ 1}` over `s`

Under `(WM_{p,α})` the families `(k_{ns})_{n ≥ 1}` satisfy `P(p,α)` with the same constant. To get
constants uniform in `s`, all of them are placed on disjoint copies of `V` (`ℕ × V`, slice `t`
carrying `s = t + 1`) and every theorem is applied once to the stacked kernel. -/

/-- The stacked kernel: `K_n((t,x),(t',y)) = k_{n(t+1)}(x,y)` if `t' = t`, and `0` otherwise. -/
noncomputable def wmStack (k : ℕ → V → V → ℝ≥0∞) : ℕ → ℕ × V → ℕ × V → ℝ≥0∞ :=
  fun n a b => if b.1 = a.1 then k (n * (a.1 + 1)) a.2 b.2 else 0

/-- The measure on the stack. -/
def wmMass (μ : V → ℝ≥0) : ℕ × V → ℝ≥0 := fun a => μ a.2

/-- `f` placed on slice `t`. -/
def wmEmbed (t : ℕ) (f : V → ℝ) : ℕ × V → ℝ := fun a => if a.1 = t then f a.2 else 0

theorem wmStack_isAveraging {k : ℕ → V → V → ℝ≥0∞} (hk : IsAveraging m k) :
    IsAveraging (wmMass m) (wmStack k) := by
  intro n a
  rw [tsum_prod']
  have e : ∀ t, ∑' y, wmStack k n a (t, y) * (wmMass m (t, y) : ℝ≥0∞) =
      if t = a.1 then ∑' y, k (n * (a.1 + 1)) a.2 y * (m y : ℝ≥0∞) else 0 := by
    intro t
    by_cases h : t = a.1
    · subst h
      simp [wmStack, wmMass]
    · simp [wmStack, wmMass, h]
  rw [tsum_congr e, tsum_ite_eq]
  exact hk _ _

theorem wmStack_ultra {k : ℕ → V → V → ℝ≥0∞} {CU δ : ℝ} (hδ : 0 ≤ δ)
    (hU : ∀ n : ℕ, 1 ≤ n → ∀ x y, k n x y ≤ ENNReal.ofReal (CU * (n : ℝ) ^ (-δ))) :
    ∀ n : ℕ, 1 ≤ n → ∀ a b, wmStack k n a b ≤ ENNReal.ofReal (CU * (n : ℝ) ^ (-δ)) := by
  intro n hn a b
  unfold wmStack
  split_ifs
  · have h1 : 1 ≤ n * (a.1 + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    refine (hU _ h1 _ _).trans ?_
    by_cases hCU : CU ≤ 0
    · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hCU (by positivity))]
      exact zero_le
    · push_neg at hCU
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul_of_nonneg_left _ hCU.le
      apply Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hn) _ (by linarith)
      exact_mod_cast Nat.le_mul_of_pos_right n (by omega)
  · exact zero_le

theorem Nfun_zero_fun (k : ℕ → V → V → ℝ≥0∞) {p : ℝ} (hp : 0 < p) (n : ℕ) :
    Nfun m k p n (fun _ => 0) = 0 := by
  simp [Nfun, ENNReal.zero_rpow_of_pos hp, hp]

theorem Nfun_wmStack_rpow (k : ℕ → V → V → ℝ≥0∞) {p : ℝ} (hp : 0 < p) (n : ℕ)
    (F : ℕ × V → ℝ) :
    Nfun (wmMass m) (wmStack k) p n F ^ p =
      ∑' t, Nfun m k p (n * (t + 1)) (fun y => F (t, y)) ^ p := by
  rw [Nfun, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one, tsum_prod']
  refine tsum_congr fun t => ?_
  rw [Nfun, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]
  refine tsum_congr fun x => ?_
  rw [tsum_prod']
  have e : ∀ t', ∑' y, ENNReal.ofReal |F (t, x) - F (t', y)| ^ p *
      (wmStack k n (t, x) (t', y) * (wmMass m (t, x) : ℝ≥0∞) * (wmMass m (t', y) : ℝ≥0∞)) =
      if t' = t then ∑' y, ENNReal.ofReal |F (t, x) - F (t, y)| ^ p *
        (k (n * (t + 1)) x y * (m x : ℝ≥0∞) * (m y : ℝ≥0∞)) else 0 := by
    intro t'
    by_cases h : t' = t
    · subst h
      simp [wmStack, wmMass]
    · simp [wmStack, wmMass, h]
  rw [tsum_congr e, tsum_ite_eq]

theorem ellpNorm_wmMass_rpow {p : ℝ} (hp : 0 < p) (F : ℕ × V → ℝ) :
    ellpNorm (wmMass m) p F ^ p = ∑' t, ellpNorm m p (fun y => F (t, y)) ^ p := by
  rw [ellpNorm, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one, tsum_prod']
  refine tsum_congr fun t => ?_
  rw [ellpNorm, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]
  rfl

theorem Nfun_wmEmbed (k : ℕ → V → V → ℝ≥0∞) {p : ℝ} (hp : 0 < p) (n t : ℕ) (f : V → ℝ) :
    Nfun (wmMass m) (wmStack k) p n (wmEmbed t f) = Nfun m k p (n * (t + 1)) f := by
  apply ENNReal.rpow_left_injective hp.ne'
  simp only
  rw [Nfun_wmStack_rpow k hp]
  have e : ∀ t', Nfun m k p (n * (t' + 1)) (fun y => wmEmbed t f (t', y)) ^ p =
      if t' = t then Nfun m k p (n * (t + 1)) f ^ p else 0 := by
    intro t'
    by_cases h : t' = t
    · subst h
      simp [wmEmbed]
    · simp only [wmEmbed, h, if_false]
      rw [Nfun_zero_fun k hp, ENNReal.zero_rpow_of_pos hp]
  rw [tsum_congr e, tsum_ite_eq]

theorem ellpNorm_wmEmbed {p : ℝ} (hp : 0 < p) (t : ℕ) (f : V → ℝ) :
    ellpNorm (wmMass m) p (wmEmbed t f) = ellpNorm m p f := by
  apply ENNReal.rpow_left_injective hp.ne'
  simp only
  rw [ellpNorm_wmMass_rpow hp]
  have e : ∀ t', ellpNorm m p (fun y => wmEmbed t f (t', y)) ^ p =
      if t' = t then ellpNorm m p f ^ p else 0 := by
    intro t'
    by_cases h : t' = t
    · subst h
      simp [wmEmbed]
    · simp only [wmEmbed, h, if_false]
      rw [ellpNorm, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]
      simp [ENNReal.zero_rpow_of_pos hp]
  rw [tsum_congr e, tsum_ite_eq]

theorem memEllp_wmEmbed {p : ℝ} (hp : 0 < p) (t : ℕ) {f : V → ℝ} (hf : MemEllp m p f) :
    MemEllp (wmMass m) p (wmEmbed t f) := by
  unfold MemEllp
  rw [ellpNorm_wmEmbed hp]
  exact hf

/-- `(WM_{p,α})` for `k` gives `P(p,α)` for the stacked kernel, with the same constant. -/
theorem propP_wmStack {k : ℕ → V → V → ℝ≥0∞} {p α : ℝ} (hp : 1 ≤ p) (hα : 0 ≤ α)
    (hW : WeakMonotone m k p α) : PropP (wmMass m) (wmStack k) p α := by
  obtain ⟨C, hC⟩ := hW
  have hp0 : 0 < p := by linarith
  have hq : 0 ≤ 1 / p := (one_div_pos.mpr hp0).le
  refine ⟨C, fun F hF r hr => ?_⟩
  have hsl : ∀ t, MemEllp m p (fun y => F (t, y)) := by
    intro t
    have hlt : ellpNorm (wmMass m) p F ^ p < ⊤ :=
      ENNReal.rpow_lt_top_of_nonneg hp0.le hF.ne
    rw [ellpNorm_wmMass_rpow hp0] at hlt
    have h1 : ellpNorm m p (fun y => F (t, y)) ^ p < ⊤ :=
      lt_of_le_of_lt (ENNReal.le_tsum (f := fun t => ellpNorm m p (fun y => F (t, y)) ^ p) t) hlt
    exact (ENNReal.rpow_lt_top_iff_of_pos hp0).mp h1
  have hslice : ∀ t, Nfun m k p (r * (t + 1)) (fun y => F (t, y)) ≤
      C * (r : ℝ≥0∞) ^ α * Nfun m k p (1 * (t + 1)) (fun y => F (t, y)) := by
    intro t
    have hs1 : 1 ≤ t + 1 := by omega
    have h := hC _ (hsl t) (r * (t + 1)) (t + 1) hs1 (Nat.le_mul_of_pos_left _ (by omega))
    rw [one_mul]
    have hs0 : ((t + 1 : ℕ) : ℝ≥0∞) ^ α ≠ 0 := by
      rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_rpow_of_pos (by positivity)]
      exact (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (by positivity) _)).ne'
    have hst : ((t + 1 : ℕ) : ℝ≥0∞) ^ α ≠ ⊤ := by
      rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_rpow_of_pos (by positivity)]
      exact ENNReal.ofReal_ne_top
    rw [Nat.cast_mul, ENNReal.mul_rpow_of_nonneg _ _ hα] at h
    have h' : ((t + 1 : ℕ) : ℝ≥0∞) ^ α * Nfun m k p (r * (t + 1)) (fun y => F (t, y)) ≤
        ((t + 1 : ℕ) : ℝ≥0∞) ^ α *
          (C * (r : ℝ≥0∞) ^ α * Nfun m k p (t + 1) (fun y => F (t, y))) := by
      refine h.trans (le_of_eq ?_)
      ring
    exact (ENNReal.mul_le_mul_iff_right hs0 hst).mp h'
  have hroot : ∀ X : ℝ≥0∞, (X ^ p) ^ (1 / p) = X := fun X => by
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
  calc Nfun (wmMass m) (wmStack k) p r F
      = (∑' t, Nfun m k p (r * (t + 1)) (fun y => F (t, y)) ^ p) ^ (1 / p) := by
        rw [← Nfun_wmStack_rpow k hp0, hroot]
    _ ≤ (∑' t, (C * (r : ℝ≥0∞) ^ α * Nfun m k p (1 * (t + 1)) (fun y => F (t, y))) ^ p) ^
          (1 / p) :=
        ENNReal.rpow_le_rpow (ENNReal.tsum_le_tsum fun t =>
          ENNReal.rpow_le_rpow (hslice t) hp0.le) hq
    _ = C * (r : ℝ≥0∞) ^ α *
          (∑' t, Nfun m k p (1 * (t + 1)) (fun y => F (t, y)) ^ p) ^ (1 / p) := by
        simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
        rw [ENNReal.tsum_mul_left, ENNReal.mul_rpow_of_nonneg _ _ hq,
          ← ENNReal.mul_rpow_of_nonneg _ _ hp0.le, hroot]
    _ = C * (r : ℝ≥0∞) ^ α * Nfun (wmMass m) (wmStack k) p 1 F := by
        rw [← Nfun_wmStack_rpow k hp0, hroot]

theorem wmMass_lower {m₀ : ℝ} (hm : ∀ x, m₀ ≤ (m x : ℝ)) : ∀ a, m₀ ≤ (wmMass m a : ℝ) :=
  fun a => hm a.2

theorem Nfun_wmEmbed_one (k : ℕ → V → V → ℝ≥0∞) {p : ℝ} (hp : 0 < p) {s : ℕ} (hs : 1 ≤ s)
    (f : V → ℝ) : Nfun (wmMass m) (wmStack k) p 1 (wmEmbed (s - 1) f) = Nfun m k p s f := by
  rw [Nfun_wmEmbed k hp, one_mul, Nat.sub_add_cancel hs]

theorem wmEmbed_self (t : ℕ) (f : V → ℝ) (x : V) : wmEmbed t f (t, x) = f x := by
  simp [wmEmbed]

theorem supNorm_wmEmbed (t : ℕ) (f : V → ℝ) : supNorm (wmEmbed t f) = supNorm f := by
  unfold supNorm
  apply le_antisymm
  · refine iSup_le fun a => ?_
    unfold wmEmbed
    split_ifs
    · exact le_iSup (fun x => ENNReal.ofReal |f x|) a.2
    · simp
  · refine iSup_le fun x => ?_
    refine le_trans (le_of_eq ?_) (le_iSup (fun a => ENNReal.ofReal |wmEmbed t f a|) (t, x))
    simp [wmEmbed]

/-- The inclusion of `V` as slice `t`. -/
def wmEmb (t : ℕ) : V ↪ ℕ × V := ⟨fun x => (t, x), fun x y h => by simpa using h⟩

theorem wmEmbed_support {t : ℕ} {f : V → ℝ} {F : Finset V} (hF : ∀ x, f x ≠ 0 → x ∈ F) :
    ∀ a, wmEmbed t f a ≠ 0 → a ∈ F.map (wmEmb t) := by
  intro a ha
  unfold wmEmbed at ha
  split_ifs at ha with h
  · rw [Finset.mem_map]
    exact ⟨a.2, hF _ ha, Prod.ext (by exact h.symm) rfl⟩
  · exact absurd rfl ha

theorem sum_map_wmEmb (t : ℕ) (F : Finset V) (g : ℕ × V → ℝ) :
    ∑ a ∈ F.map (wmEmb t), g a = ∑ x ∈ F, g (t, x) := by
  rw [Finset.sum_map]
  rfl

/-- [T2] `thm:abstract-GN`, critical case, under `(WM_{p,α})`: for every `s ≥ 1`,
`‖f‖_a ≤ C 𝒩_{p,s}(f)^{1-e/a} ‖f‖_e^{e/a}`, with `C` independent of `s`. -/
theorem gn_critical_WM {k : ℕ → V → V → ℝ≥0∞} (hk : IsAveraging m k)
    {p α δ CU m₀ a e : ℝ} (hp : 1 ≤ p) (hα : 0 < α) (hcrit : p * α = δ) (he : 0 < e)
    (hea : e < a) (hCU : 0 < CU)
    (hU : ∀ n : ℕ, 1 ≤ n → ∀ x y, k n x y ≤ ENNReal.ofReal (CU * (n : ℝ) ^ (-δ)))
    (hm₀ : 0 < m₀) (hm : ∀ x, m₀ ≤ (m x : ℝ)) (hW : WeakMonotone m k p α) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : V → ℝ, MemEllp m p f → ∀ s : ℕ, 1 ≤ s →
      ellpNorm m a f ≤ C * Nfun m k p s f ^ (1 - e / a) * ellpNorm m e f ^ (e / a) := by
  have hp0 : 0 < p := by linarith
  have hδ : 0 ≤ δ := by rw [← hcrit]; exact (mul_pos hp0 hα).le
  obtain ⟨C, hC, h⟩ := gn_critical (wmStack_isAveraging hk) hp hα hcrit he hea hCU
    (wmStack_ultra hδ hU) hm₀ (wmMass_lower hm) (propP_wmStack hp hα.le hW)
  refine ⟨C, hC, fun f hf s hs => ?_⟩
  have h1 := h _ (memEllp_wmEmbed hp0 (s - 1) hf)
  rwa [ellpNorm_wmEmbed (p := a) (by linarith), ellpNorm_wmEmbed he,
    Nfun_wmEmbed_one k hp0 hs] at h1

/-- [T2] `thm:abstract-GN`, supercritical case, under `(WM_{p,α})`, uniformly in `s ≥ 1`. -/
theorem gn_of_P_super_WM {k : ℕ → V → V → ℝ≥0∞} (hk : IsAveraging m k)
    {p α δ CU m₀ b a : ℝ} (hp : 1 ≤ p) (hα : 0 < α) (hδ : 0 < δ) (hsup : δ < p * α) (hb : 0 < b)
    (hab : b < a) (hCU : 0 < CU)
    (hU : ∀ n : ℕ, 1 ≤ n → ∀ x y, k n x y ≤ ENNReal.ofReal (CU * (n : ℝ) ^ (-δ)))
    (hm₀ : 0 < m₀) (hm : ∀ x, m₀ ≤ (m x : ℝ)) (hW : WeakMonotone m k p α) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : V → ℝ, MemEllp m p f → ∀ s : ℕ, 1 ≤ s →
      ellpNorm m a f ≤ C * Nfun m k p s f ^ (p * δ / (p * δ + b * (p * α - δ)) * (1 - b / a)) *
        ellpNorm m b f ^ (1 - p * δ / (p * δ + b * (p * α - δ)) * (1 - b / a)) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨C, hC, h⟩ := gn_of_P_super (wmStack_isAveraging hk) hp hα hδ hsup hb hab hCU
    (wmStack_ultra hδ.le hU) hm₀ (wmMass_lower hm) (propP_wmStack hp hα.le hW)
  refine ⟨C, hC, fun f hf s hs => ?_⟩
  have h1 := h _ (memEllp_wmEmbed hp0 (s - 1) hf)
  rwa [ellpNorm_wmEmbed (p := a) (by linarith), ellpNorm_wmEmbed hb,
    Nfun_wmEmbed_one k hp0 hs] at h1

/-- [T2] `cor:abstract-consequences` (ii), Nash inequality, under `(WM_{p,α})`,
uniformly in `s ≥ 1`. -/
theorem nash_of_P_WM {k : ℕ → V → V → ℝ≥0∞} (hk : IsAveraging m k)
    {p α δ CU m₀ : ℝ} (hp : 1 < p) (hα : 0 < α) (hδ : 0 < δ) (hCU : 0 < CU)
    (hU : ∀ n : ℕ, 1 ≤ n → ∀ x y, k n x y ≤ ENNReal.ofReal (CU * (n : ℝ) ^ (-δ)))
    (hm₀ : 0 < m₀) (hm : ∀ x, m₀ ≤ (m x : ℝ)) (hW : WeakMonotone m k p α) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : V → ℝ, MemEllp m p f → ∀ s : ℕ, 1 ≤ s →
      ellpNorm m p f ≤ C * Nfun m k p s f ^ ((p - 1) * δ / (p * (α + δ) - δ)) *
        ellpNorm m 1 f ^ (1 - (p - 1) * δ / (p * (α + δ) - δ)) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨C, hC, h⟩ := nash_of_P (wmStack_isAveraging hk) hp hα hδ hCU
    (wmStack_ultra hδ.le hU) hm₀ (wmMass_lower hm) (propP_wmStack hp.le hα.le hW)
  refine ⟨C, hC, fun f hf s hs => ?_⟩
  have h1 := h _ (memEllp_wmEmbed hp0 (s - 1) hf)
  rwa [ellpNorm_wmEmbed hp0, ellpNorm_wmEmbed one_pos, Nfun_wmEmbed_one k hp0 hs] at h1

/-- [T2] `thm:abstract-GN`, `b = ∞`, `pα < δ`, under `(WM_{p,α})`, uniformly in `s ≥ 1`. -/
theorem gn_of_P_sup_WM {k : ℕ → V → V → ℝ≥0∞} (hk : IsAveraging m k) {p α δ CU m₀ a : ℝ}
    (hp : 1 ≤ p) (hα : 0 < α) (hpαδ : p * α < δ) (hCU : 0 < CU)
    (hU : ∀ n : ℕ, 1 ≤ n → ∀ x y, k n x y ≤ ENNReal.ofReal (CU * (n : ℝ) ^ (-δ)))
    (hm₀ : 0 < m₀) (hm : ∀ x, m₀ ≤ (m x : ℝ)) (hW : WeakMonotone m k p α)
    (ha : p * δ / (δ - p * α) ≤ a) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : V → ℝ, MemEllp m p f → ∀ s : ℕ, 1 ≤ s →
      ellpNorm m a f ≤ C * supNorm f ^ (1 - p * δ / (δ - p * α) / a) *
        Nfun m k p s f ^ (p * δ / (δ - p * α) / a) := by
  have hp0 : 0 < p := by linarith
  have hδ : 0 < δ := lt_trans (mul_pos hp0 hα) hpαδ
  have ha0 : 0 < a := lt_of_lt_of_le (div_pos (mul_pos hp0 hδ) (by linarith)) ha
  obtain ⟨C, hC, h⟩ := gn_of_P_sup (wmStack_isAveraging hk) hp hα hpαδ hCU
    (wmStack_ultra hδ.le hU) hm₀ (wmMass_lower hm) (propP_wmStack hp hα.le hW) ha
  refine ⟨C, hC, fun f hf s hs => ?_⟩
  have h1 := h _ (memEllp_wmEmbed hp0 (s - 1) hf)
  rwa [ellpNorm_wmEmbed ha0, supNorm_wmEmbed, Nfun_wmEmbed_one k hp0 hs] at h1

/-- [T2] `cor:abstract-Linfty`, supercritical case, under `(WM_{p,α})`, uniformly in `s ≥ 1`. -/
theorem linfty_of_P_super_WM {k : ℕ → V → V → ℝ≥0∞} (hk : IsAveraging m k)
    {p α δ CU m₀ b : ℝ} (hp : 1 ≤ p) (hα : 0 < α) (hδ : 0 < δ) (hsup : δ < p * α) (hb : 0 < b)
    (hCU : 0 < CU)
    (hU : ∀ n : ℕ, 1 ≤ n → ∀ x y, k n x y ≤ ENNReal.ofReal (CU * (n : ℝ) ^ (-δ)))
    (hm₀ : 0 < m₀) (hm : ∀ x, m₀ ≤ (m x : ℝ)) (hW : WeakMonotone m k p α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : V → ℝ, MemEllp m p f → MemEllp m b f → ∀ s : ℕ, 1 ≤ s →
      Nfun m k p s f ≠ ⊤ → ∀ x,
      |f x| ≤ C * (Nfun m k p s f).toReal ^ (p * δ / (p * δ + b * (p * α - δ))) *
        (ellpNorm m b f).toReal ^ (1 - p * δ / (p * δ + b * (p * α - δ))) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨C, hC0, h⟩ := linfty_of_P_super (wmStack_isAveraging hk) hp hα hδ hsup hb hCU
    (wmStack_ultra hδ.le hU) hm₀ (wmMass_lower hm) (propP_wmStack hp hα.le hW)
  refine ⟨C, hC0, fun f hf hfb s hs hN x => ?_⟩
  have h1 := h _ (memEllp_wmEmbed hp0 (s - 1) hf) (memEllp_wmEmbed hb (s - 1) hfb)
    (by rw [Nfun_wmEmbed_one k hp0 hs]; exact hN) (s - 1, x)
  rwa [wmEmbed_self, ellpNorm_wmEmbed hb, Nfun_wmEmbed_one k hp0 hs] at h1

/-- [T2] `cor:abstract-Linfty`, critical case `p = 1`, `α = δ`, under `(WM_{1,α})`,
uniformly in `s ≥ 1`. -/
theorem linfty_of_P_critical_WM [Countable V] {k : ℕ → V → V → ℝ≥0∞} (hk : IsAveraging m k)
    {α CU m₀ : ℝ} (hα : 0 < α) (hCU : 0 < CU)
    (hU : ∀ n : ℕ, 1 ≤ n → ∀ x y, k n x y ≤ ENNReal.ofReal (CU * (n : ℝ) ^ (-α)))
    (hm₀ : 0 < m₀) (hm : ∀ x, m₀ ≤ (m x : ℝ)) (hW : WeakMonotone m k 1 α) :
    ∃ C : ℝ≥0, ∀ f : V → ℝ, MemEllp m 1 f → ∀ s : ℕ, 1 ≤ s → ∀ x,
      ENNReal.ofReal |f x| ≤ C * Nfun m k 1 s f := by
  obtain ⟨C, h⟩ := linfty_of_P_critical (wmStack_isAveraging hk) hα hCU
    (wmStack_ultra hα.le hU) hm₀ (wmMass_lower hm) (propP_wmStack le_rfl hα.le hW)
  refine ⟨C, fun f hf s hs x => ?_⟩
  have h1 := h _ (memEllp_wmEmbed one_pos (s - 1) hf) (s - 1, x)
  rwa [wmEmbed_self, Nfun_wmEmbed_one k one_pos hs] at h1

/-- [T2] `thm:abstract-GN`, `b = ∞`, critical case `p = 1`, under `(WM_{1,α})`. -/
theorem linfty_of_P_critical_interp_WM [Countable V] {k : ℕ → V → V → ℝ≥0∞}
    (hk : IsAveraging m k) {α CU m₀ θ : ℝ} (hα : 0 < α) (hCU : 0 < CU)
    (hU : ∀ n : ℕ, 1 ≤ n → ∀ x y, k n x y ≤ ENNReal.ofReal (CU * (n : ℝ) ^ (-α)))
    (hm₀ : 0 < m₀) (hm : ∀ x, m₀ ≤ (m x : ℝ)) (hW : WeakMonotone m k 1 α) (hθ0 : 0 < θ)
    (hθ1 : θ ≤ 1) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : V → ℝ, MemEllp m 1 f → ∀ s : ℕ, 1 ≤ s →
      supNorm f ≤ C * supNorm f ^ (1 - θ) * Nfun m k 1 s f ^ θ := by
  obtain ⟨C, hC, h⟩ := linfty_of_P_critical_interp (wmStack_isAveraging hk) hα hCU
    (wmStack_ultra hα.le hU) hm₀ (wmMass_lower hm) (propP_wmStack le_rfl hα.le hW) hθ0 hθ1
  refine ⟨C, hC, fun f hf s hs => ?_⟩
  have h1 := h _ (memEllp_wmEmbed one_pos (s - 1) hf)
  rwa [supNorm_wmEmbed, Nfun_wmEmbed_one k one_pos hs] at h1

/-- [T2] `cor:abstract-supported`, under `(WM_{p,α})`, uniformly in `s ≥ 1`. -/
theorem linfty_supported_of_P_WM {k : ℕ → V → V → ℝ≥0∞} (hk : IsAveraging m k)
    {p α δ CU m₀ : ℝ} (hp : 1 ≤ p) (hα : 0 < α) (hδ : 0 < δ) (hsup : δ < p * α) (hCU : 0 < CU)
    (hU : ∀ n : ℕ, 1 ≤ n → ∀ x y, k n x y ≤ ENNReal.ofReal (CU * (n : ℝ) ^ (-δ)))
    (hm₀ : 0 < m₀) (hm : ∀ x, m₀ ≤ (m x : ℝ)) (hW : WeakMonotone m k p α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : V → ℝ) (F : Finset V), (∀ y, f y ≠ 0 → y ∈ F) →
      ∀ s : ℕ, 1 ≤ s → Nfun m k p s f ≠ ⊤ → ∀ x,
      |f x| ≤ C * (Nfun m k p s f).toReal * (∑ y ∈ F, (m y : ℝ)) ^ (α / δ - 1 / p) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨C, hC0, h⟩ := linfty_supported_of_P (wmStack_isAveraging hk) hp hα hδ hsup hCU
    (wmStack_ultra hδ.le hU) hm₀ (wmMass_lower hm) (propP_wmStack hp hα.le hW)
  refine ⟨C, hC0, fun f F hF s hs hN x => ?_⟩
  have h1 := h (wmEmbed (s - 1) f) (F.map (wmEmb (s - 1))) (wmEmbed_support hF)
    (by rw [Nfun_wmEmbed_one k hp0 hs]; exact hN) (s - 1, x)
  rw [wmEmbed_self, Nfun_wmEmbed_one k hp0 hs, sum_map_wmEmb] at h1
  exact h1

/-- [T2] `cor:abstract-Trudinger`, logarithmic estimate, under `(WM_{p,α})`. -/
theorem critical_logarithmic_WM {k : ℕ → V → V → ℝ≥0∞} (hk : IsAveraging m k)
    {p α δ CU m₀ : ℝ} (hp : 1 < p) (hα : 0 < α) (hcrit : p * α = δ) (hCU : 0 < CU)
    (hU : ∀ n : ℕ, 1 ≤ n → ∀ x y, k n x y ≤ ENNReal.ofReal (CU * (n : ℝ) ^ (-δ)))
    (hm₀ : 0 < m₀) (hm : ∀ x, m₀ ≤ (m x : ℝ)) (hW : WeakMonotone m k p α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : V → ℝ) (F : Finset V), (∀ x, f x ≠ 0 → x ∈ F) →
      ∀ s : ℕ, 1 ≤ s → Nfun m k p s f ≠ ⊤ → ∀ x, f x ≠ 0 → |f x| ≤ C * (Nfun m k p s f).toReal *
        Real.log (Real.exp 1 * (∑ y ∈ F, (m y : ℝ)) / m₀) ^ ((p - 1) / p) := by
  have hp0 : 0 < p := by linarith
  have hδ : 0 ≤ δ := by rw [← hcrit]; exact (mul_pos hp0 hα).le
  obtain ⟨C, hC0, h⟩ := critical_logarithmic (wmStack_isAveraging hk) hp hα hcrit hCU
    (wmStack_ultra hδ hU) hm₀ (wmMass_lower hm) (propP_wmStack hp.le hα.le hW)
  refine ⟨C, hC0, fun f F hF s hs hN x hx => ?_⟩
  have h1 := h (wmEmbed (s - 1) f) (F.map (wmEmb (s - 1))) (wmEmbed_support hF)
    (by rw [Nfun_wmEmbed_one k hp0 hs]; exact hN) (s - 1, x) (by rw [wmEmbed_self]; exact hx)
  rw [wmEmbed_self, Nfun_wmEmbed_one k hp0 hs, sum_map_wmEmb] at h1
  exact h1

/-- [T2] `cor:abstract-Trudinger`, exponential integrability, under `(WM_{p,α})`:
the constants `c, C` do not depend on `s ≥ 1`. -/
theorem trudinger_WM {k : ℕ → V → V → ℝ≥0∞} (hk : IsAveraging m k)
    {p α δ CU m₀ : ℝ} (hp : 1 < p) (hα : 0 < α) (hcrit : p * α = δ) (hCU : 0 < CU)
    (hU : ∀ n : ℕ, 1 ≤ n → ∀ x y, k n x y ≤ ENNReal.ofReal (CU * (n : ℝ) ^ (-δ)))
    (hm₀ : 0 < m₀) (hm : ∀ x, m₀ ≤ (m x : ℝ)) (hW : WeakMonotone m k p α) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ (f : V → ℝ) (F : Finset V), (∀ x, f x ≠ 0 → x ∈ F) →
      ∀ s : ℕ, 1 ≤ s → Nfun m k p s f ≠ ⊤ → 0 < (Nfun m k p s f).toReal →
      ∑ x ∈ F, Real.exp (c * (|f x| / (Nfun m k p s f).toReal) ^ (p / (p - 1))) * (m x : ℝ) ≤
        C * ∑ x ∈ F, (m x : ℝ) := by
  have hp0 : 0 < p := by linarith
  have hδ : 0 ≤ δ := by rw [← hcrit]; exact (mul_pos hp0 hα).le
  obtain ⟨c, C, hc, hC0, h⟩ := trudinger (wmStack_isAveraging hk) hp hα hcrit hCU
    (wmStack_ultra hδ hU) hm₀ (wmMass_lower hm) (propP_wmStack hp.le hα.le hW)
  refine ⟨c, C, hc, hC0, fun f F hF s hs hN hpos => ?_⟩
  have h1 := h (wmEmbed (s - 1) f) (F.map (wmEmb (s - 1))) (wmEmbed_support hF)
    (by rw [Nfun_wmEmbed_one k hp0 hs]; exact hN) (by rw [Nfun_wmEmbed_one k hp0 hs]; exact hpos)
  rw [Nfun_wmEmbed_one k hp0 hs, sum_map_wmEmb, sum_map_wmEmb] at h1
  simp only [wmEmbed_self] at h1
  exact h1

end AbstractGN

namespace WeightedGraph

variable {V : Type} (G : WeightedGraph V) [DecidableEq V]

theorem heatK_ultra {df dw : ℝ} (hSG : G.SubGaussian df dw) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ n : ℕ, 1 ≤ n → ∀ x y,
      G.heatK n x y ≤ ENNReal.ofReal (c₁ * (n : ℝ) ^ (-(df / dw))) := by
  obtain ⟨hdf, hdw, c₁, c₂, c₃, c₄, h1, h2, h3, h4, hup, hlow⟩ := hSG
  refine ⟨c₁, h1, fun n hn x y => ?_⟩
  simp only [heatK]
  rw [← ENNReal.ofReal_coe_nnreal]
  apply ENNReal.ofReal_le_ofReal
  refine (hup n hn x y).trans ?_
  have : Real.exp (-c₂ * ((G.dist x y : ℝ) / (n : ℝ) ^ (1 / dw)) ^ (dw / (dw - 1))) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ ((G.dist x y : ℝ) / (n : ℝ) ^ (1 / dw)) ^ (dw / (dw - 1)) := by positivity
    nlinarith
  calc c₁ * (n : ℝ) ^ (-(df / dw)) *
        Real.exp (-c₂ * ((G.dist x y : ℝ) / (n : ℝ) ^ (1 / dw)) ^ (dw / (dw - 1)))
      ≤ c₁ * (n : ℝ) ^ (-(df / dw)) * 1 := by gcongr
    _ = _ := mul_one _

/-! ### `prop:critical-perimeter`: bounded perimeters force `α_1^H = d_f/d_w` -/

/-- `𝒩^H_{1,n}(1_A) ≥ (1 - c) m(A)` when `P^n 1_A ≤ c` on `A`. -/
theorem NH_one_indicator_ge (A : Finset V) (n : ℕ) {c : ℝ≥0∞}
    (hc : ∀ x ∈ A, ∑ y ∈ A, (G.transN n x y : ℝ≥0∞) ≤ c) :
    (1 - c) * ∑ x ∈ A, (G.m x : ℝ≥0∞) ≤ G.NH 1 n (fun x => if x ∈ A then 1 else 0) := by
  set g : V → ℝ := fun x => if x ∈ A then 1 else 0 with hg
  have hNH : G.NH 1 n g = ∑' x, ∑' y, ENNReal.ofReal |g x - g y| *
      ((G.transN n x y : ℝ≥0∞) * G.m x) := by
    have h := G.NH_rpow_eq one_pos n g
    rw [ENNReal.rpow_one] at h
    rw [h]
    simp_rw [ENNReal.rpow_one, G.heatK_mul_m_mul_m]
  rw [hNH, Finset.mul_sum]
  refine le_trans ?_ (ENNReal.sum_le_tsum A)
  refine Finset.sum_le_sum fun x hx => ?_
  have e1 : ∑' y, (G.transN n x y : ℝ≥0∞) = ∑' y, (if y ∈ A then (G.transN n x y : ℝ≥0∞) else 0) +
      ∑' y, (if y ∈ A then 0 else (G.transN n x y : ℝ≥0∞)) := by
    rw [← ENNReal.tsum_add]
    exact tsum_congr fun y => by split_ifs <;> simp
  have e2 : ∑' y, (if y ∈ A then (G.transN n x y : ℝ≥0∞) else 0) =
      ∑ y ∈ A, (G.transN n x y : ℝ≥0∞) := by
    rw [tsum_eq_sum (s := A) (fun y hy => by simp [hy])]
    exact Finset.sum_congr rfl fun y hy => by simp [hy]
  have hrest : 1 - c ≤ ∑' y, (if y ∈ A then 0 else (G.transN n x y : ℝ≥0∞)) := by
    rw [tsub_le_iff_right]
    calc (1 : ℝ≥0∞) = ∑' y, (G.transN n x y : ℝ≥0∞) := (G.tsum_transN n x).symm
      _ = _ := e1
      _ ≤ ∑' y, (if y ∈ A then 0 else (G.transN n x y : ℝ≥0∞)) + c := by
          rw [e2, add_comm]
          gcongr
          exact hc x hx
  calc (1 - c) * (G.m x : ℝ≥0∞)
      ≤ (∑' y, (if y ∈ A then 0 else (G.transN n x y : ℝ≥0∞))) * G.m x :=
        mul_le_mul_of_nonneg_right hrest (zero_le)
    _ = ∑' y, (if y ∈ A then 0 else (G.transN n x y : ℝ≥0∞)) * G.m x := ENNReal.tsum_mul_right.symm
    _ ≤ ∑' y, ENNReal.ofReal |g x - g y| * ((G.transN n x y : ℝ≥0∞) * G.m x) := by
        refine ENNReal.tsum_le_tsum fun y => ?_
        by_cases hy : y ∈ A
        · simp [hy]
        · simp [hg, hx, hy]

/-- [T1] `prop:critical-perimeter`, last assertion: under (LB) and (SG_{d_f,d_w}), if finite sets
`A_j` have unbounded measure and bounded `‖∇_1 1_{A_j}‖_1` (`= 2 Per(A_j)`), then `d_f/d_w` is
admissible at `p = 1` and every admissible `α ≥ 0` satisfies `α ≥ d_f/d_w`; i.e.
`α_1^H = d_f/d_w`, attained. -/
theorem alpha_one_of_bounded_perimeter (hconn : G.Connected) {ε : ℝ≥0} (hLB : G.DiagLB ε)
    {df dw : ℝ} (hSG : G.SubGaussian df dw) (A : ℕ → Finset V)
    (hA : ∀ K : ℝ, ∃ j, K ≤ ∑ x ∈ A j, (G.m x : ℝ))
    (hPer : ∃ B : ℝ, ∀ j, G.gradNorm 1 (fun x => if x ∈ A j then 1 else 0) ≤ ENNReal.ofReal B) :
    PropP G.m G.heatK 1 (df / dw) ∧
      ∀ α : ℝ, 0 ≤ α → PropP G.m G.heatK 1 α → df / dw ≤ α := by
  have hdf : 0 < df := hSG.1
  have hdw0 : 0 < dw := by linarith [hSG.2.1]
  refine ⟨?_, fun α hα0 hP => ?_⟩
  · have h := (G.heat_weakMonotone_sigma hconn hLB hSG le_rfl).propP
    rwa [show sigma 1 df / dw = df / dw by unfold sigma; ring] at h
  obtain ⟨B, hB⟩ := hPer
  obtain ⟨C, hC⟩ := hP
  obtain ⟨c₁, hc₁, hU⟩ := G.heatK_ultra hSG
  set δ := df / dw with hδ
  have hδ0 : 0 < δ := div_pos hdf hdw0
  by_contra hlt
  push_neg at hlt
  set e := 1 - α / δ with he
  have he0 : 0 < e := by rw [he, sub_pos, div_lt_one hδ0]; exact hlt
  set K : ℝ := 2 * (C : ℝ) * max B 0 * 2 ^ α * (2 * c₁) ^ (α / δ) with hK
  have hK0 : 0 ≤ K := by positivity
  obtain ⟨j, hj⟩ := hA (max (max 1 (1 / (2 * c₁))) ((K + 1) ^ (1 / e)))
  set M := ∑ x ∈ A j, (G.m x : ℝ) with hM
  have hM1 : 1 ≤ M := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hj
  have hM0 : 0 < M := by linarith
  have hMc : 1 / (2 * c₁) ≤ M := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hj
  have hMK : (K + 1) ^ (1 / e) ≤ M := le_trans (le_max_right _ _) hj
  set n := ⌈(2 * c₁ * M) ^ (1 / δ)⌉₊ with hn
  have hx1 : 1 ≤ (2 * c₁ * M) ^ (1 / δ) := by
    apply Real.one_le_rpow _ (by positivity)
    rw [div_le_iff₀ (by positivity)] at hMc
    linarith
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr
    (Nat.pos_iff_ne_zero.mp (Nat.ceil_pos.mpr (by linarith)))
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hnδ : 2 * c₁ * M ≤ (n : ℝ) ^ δ := by
    calc 2 * c₁ * M = ((2 * c₁ * M) ^ (1 / δ)) ^ δ := by
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hδ0.ne', Real.rpow_one]
      _ ≤ (n : ℝ) ^ δ := Real.rpow_le_rpow (by positivity) (Nat.le_ceil _) hδ0.le
  have hnle : (n : ℝ) ≤ 2 * (2 * c₁ * M) ^ (1 / δ) := by
    have := Nat.ceil_lt_add_one (show 0 ≤ (2 * c₁ * M) ^ (1 / δ) by positivity)
    linarith
  -- `P^n 1_A ≤ 1/2` on `A`
  have hsmall : ∀ x ∈ A j, ∑ y ∈ A j, (G.transN n x y : ℝ≥0∞) ≤ ENNReal.ofReal (1 / 2) := by
    intro x _
    calc ∑ y ∈ A j, (G.transN n x y : ℝ≥0∞)
        = ∑ y ∈ A j, G.heatK n x y * (G.m y : ℝ≥0∞) := by
          refine Finset.sum_congr rfl fun y _ => ?_
          simp only [heatK]
          rw [← ENNReal.coe_mul, G.heatKernel_mul_m]
      _ ≤ ∑ y ∈ A j, ENNReal.ofReal (c₁ * (n : ℝ) ^ (-(df / dw))) * (G.m y : ℝ≥0∞) :=
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (hU n hn1 x y) (zero_le)
      _ = ENNReal.ofReal (c₁ * (n : ℝ) ^ (-δ) * M) := by
          rw [← Finset.mul_sum, hM, ENNReal.ofReal_mul (p := c₁ * (n : ℝ) ^ (-δ)) (by positivity),
            ENNReal.ofReal_sum_of_nonneg (fun y _ => by positivity)]
          simp_rw [ENNReal.ofReal_coe_nnreal]
          rfl
      _ ≤ ENNReal.ofReal (1 / 2) := by
          apply ENNReal.ofReal_le_ofReal
          rw [Real.rpow_neg hn0.le, ← div_eq_mul_inv, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          linarith
  have hlow := G.NH_one_indicator_ge (A j) n hsmall
  have hup := hC (fun x => if x ∈ A j then 1 else 0) (by
      unfold MemEllp ellpNorm
      rw [div_one, ENNReal.rpow_one, tsum_eq_sum (s := A j) (fun x hx => by simp [hx])]
      exact ENNReal.sum_lt_top.mpr fun x _ => ENNReal.mul_lt_top (by simp) ENNReal.coe_lt_top)
    n hn1
  have hgrad : Nfun G.m G.heatK 1 1 (fun x => if x ∈ A j then 1 else 0) ≤ ENNReal.ofReal (max B 0) :=
    ((G.NH_one one_pos _).trans_le (hB j)).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have hchain : ENNReal.ofReal (M / 2) ≤ ENNReal.ofReal ((C : ℝ) * (n : ℝ) ^ α * max B 0) := by
    calc ENNReal.ofReal (M / 2) = (1 - ENNReal.ofReal (1 / 2)) * ∑ x ∈ A j, (G.m x : ℝ≥0∞) := by
          have e : (1 : ℝ≥0∞) - ENNReal.ofReal (1 / 2) = ENNReal.ofReal (1 / 2) := by
            rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]
            norm_num
          have eM : ∑ x ∈ A j, (G.m x : ℝ≥0∞) = ENNReal.ofReal M := by
            rw [hM, ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
            simp_rw [ENNReal.ofReal_coe_nnreal]
          rw [e, eM, ← ENNReal.ofReal_mul (p := 1 / 2) (by norm_num), hM]
          congr 1
          ring
      _ ≤ G.NH 1 n (fun x => if x ∈ A j then 1 else 0) := hlow
      _ ≤ C * (n : ℝ≥0∞) ^ α * Nfun G.m G.heatK 1 1 (fun x => if x ∈ A j then 1 else 0) := hup
      _ ≤ C * (n : ℝ≥0∞) ^ α * ENNReal.ofReal (max B 0) := by gcongr
      _ = ENNReal.ofReal ((C : ℝ) * (n : ℝ) ^ α * max B 0) := by
          rw [ENNReal.ofReal_mul (p := (C : ℝ) * (n : ℝ) ^ α) (by positivity),
            ENNReal.ofReal_mul (p := (C : ℝ)) (by positivity), ENNReal.ofReal_coe_nnreal,
            ← ENNReal.ofReal_rpow_of_pos hn0, ENNReal.ofReal_natCast]
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hchain
  have hnα : (n : ℝ) ^ α ≤ 2 ^ α * (2 * c₁) ^ (α / δ) * M ^ (α / δ) := by
    calc (n : ℝ) ^ α ≤ (2 * (2 * c₁ * M) ^ (1 / δ)) ^ α := Real.rpow_le_rpow hn0.le hnle hα0
      _ = 2 ^ α * (2 * c₁) ^ (α / δ) * M ^ (α / δ) := by
          rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul (by positivity),
            Real.mul_rpow (by positivity) hM0.le, show 1 / δ * α = α / δ by ring]
          ring
  have hMineq : M ≤ K * M ^ (α / δ) := by
    have h1 : M / 2 ≤ (C : ℝ) * (2 ^ α * (2 * c₁) ^ (α / δ) * M ^ (α / δ)) * max B 0 :=
      hreal.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hnα (by positivity)) (by positivity))
    rw [hK]
    nlinarith
  have hMe : M ^ e ≤ K := by
    have hsplit : M = M ^ e * M ^ (α / δ) := by
      rw [← Real.rpow_add hM0, he, sub_add_cancel, Real.rpow_one]
    have hpos : 0 < M ^ (α / δ) := Real.rpow_pos_of_pos hM0 _
    have : M ^ e * M ^ (α / δ) ≤ K * M ^ (α / δ) := hsplit ▸ hMineq
    exact le_of_mul_le_mul_right this hpos
  have hMe' : K + 1 ≤ M ^ e := by
    calc K + 1 = ((K + 1) ^ (1 / e)) ^ e := by
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel he0.ne', Real.rpow_one]
      _ ≤ M ^ e := Real.rpow_le_rpow (by positivity) hMK he0.le
  linarith

/-- [T1] Discrete `L¹` Sobolev inequality from Theorems B and the Sobolev principle: under (LB),
(SG_{d_f,d_w}) and edge smoothing with `θ = κ/d_w` (e.g. (wBE(κ))), if `d_w - κ < d_f` then
`‖f‖_{d_f/(d_f - d_w + κ)} ≤ C ‖∇_1 f‖_1` for `f ∈ ℓ¹`. No external hypothesis. -/
theorem sobolev_heat [Countable V] {ε : ℝ≥0} (hLB : G.DiagLB ε) {df dw κ : ℝ}
    (hSG : G.SubGaussian df dw) (hκ0 : 0 < κ) (hκ : κ < dw) (hES : G.EdgeSmoothing (κ / dw))
    (hdim : dw - κ < df) :
    ∃ C : ℝ≥0, ∀ f : V → ℝ, MemEllp G.m 1 f →
      ellpNorm G.m (df / (df - dw + κ)) f ≤ C * G.gradNorm 1 f := by
  have hdw : 2 ≤ dw := hSG.2.1
  have hdw0 : 0 < dw := by linarith
  obtain ⟨m₀, hm₀, hmle⟩ := G.mass_lower_of_SG hLB hSG
  obtain ⟨c₁, hc₁, hU⟩ := G.heatK_ultra hSG
  have hP := G.thmB_propP_one hdw hκ0 hκ hES
  have hb : beta 1 κ dw = 1 - κ / dw := by unfold beta; ring
  rw [hb] at hP
  have hα : 0 < 1 - κ / dw := by rw [sub_pos, div_lt_one hdw0]; exact hκ
  have hαδ : 1 - κ / dw < df / dw := by
    rw [show 1 - κ / dw = (dw - κ) / dw by field_simp]
    exact div_lt_div_of_pos_right hdim hdw0
  obtain ⟨C, hC⟩ := sobolev_one_of_P (m := G.m) (k := G.heatK) G.heatK_isAveraging hα hαδ hc₁
    hU (by exact_mod_cast hm₀ : (0 : ℝ) < m₀) (fun x => by exact_mod_cast hmle x) hP
  refine ⟨C, fun f hf => ?_⟩
  have hexp : df / dw / (df / dw - (1 - κ / dw)) = df / (df - dw + κ) := by
    have h1 : df - dw + κ ≠ 0 := by linarith
    field_simp
    ring
  have h := hC f hf
  rw [hexp] at h
  rw [← G.NH_one one_pos]
  exact h

/-- [T2] `thm:abstract-GN` (θ = 1) for heat kernels: under (LB), (SG_{d_f,d_w}) and `P(p,α)`
with `pα < d_f/d_w`, `‖f‖_q ≤ C ‖∇_p f‖_p` for finitely supported `f`,
`1/q = 1/p - α d_w/d_f`. -/
theorem sobolev_heat_p {ε : ℝ≥0} (hLB : G.DiagLB ε) {df dw : ℝ} (hSG : G.SubGaussian df dw)
    {p α : ℝ} (hp : 1 ≤ p) (hα : 0 < α) (hpα : p * α < df / dw)
    (hP : PropP G.m G.heatK p α) :
    ∃ C : ℝ≥0, ∀ f : V → ℝ, MemEllp G.m p f →
      ellpNorm G.m (p * (df / dw) / (df / dw - p * α)) f ≤ C * G.gradNorm p f := by
  obtain ⟨m₀, hm₀, hmle⟩ := G.mass_lower_of_SG hLB hSG
  obtain ⟨c₁, hc₁, hU⟩ := G.heatK_ultra hSG
  obtain ⟨C, hC⟩ := sobolev_of_P (m := G.m) (k := G.heatK) G.heatK_isAveraging hp hα hpα hc₁
    hU (by exact_mod_cast hm₀ : (0 : ℝ) < m₀) (fun x => by exact_mod_cast hmle x) hP
  refine ⟨C, fun f hf => ?_⟩
  rw [← G.NH_one (by linarith : (0 : ℝ) < p)]
  exact hC f hf

/-- [T2] Sobolev inequality from Theorem A: under (LB) and (SG_{d_f,d_w}) with `d_f > d_w`,
for `1 ≤ p ≤ 2`, `‖f‖_q ≤ C ‖∇_p f‖_p` with `1/q = 1/p - d_w/(p d_f)` (finitely supported `f`). -/
theorem sobolev_heat_thmA {ε : ℝ≥0} (hLB : G.DiagLB ε) {df dw : ℝ} (hSG : G.SubGaussian df dw)
    (hdim : dw < df) {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    ∃ C : ℝ≥0, ∀ f : V → ℝ, MemEllp G.m p f →
      ellpNorm G.m (p * (df / dw) / (df / dw - 1)) f ≤ C * G.gradNorm p f := by
  have hp0 : 0 < p := by linarith
  have hdw0 : 0 < dw := by linarith [hSG.2.1]
  have hP : PropP G.m G.heatK p (1 / p) :=
    G.thmA_propP hp1 (by rw [min_eq_left hp2]) (fun h => absurd h (not_lt.mpr hp2))
  have hpα : p * (1 / p) < df / dw := by
    rw [mul_one_div_cancel hp0.ne', one_lt_div hdw0]
    exact hdim
  obtain ⟨C, hC⟩ := G.sobolev_heat_p hLB hSG hp1 (one_div_pos.mpr hp0) hpα hP
  refine ⟨C, fun f hf => ?_⟩
  have h := hC f hf
  rwa [mul_one_div_cancel hp0.ne'] at h


/-- [T2] `thm:abstract-GN` for heat kernels (`δ = d_f/d_w`, `0 < θ < 1`, finitely supported `f`):
`‖f‖_a ≤ C ‖f‖_b^{1-θ} ‖∇_p f‖_p^θ`, `1/a = θ(1/p - α d_w/d_f) + (1-θ)/b`, under (LB),
(SG_{d_f,d_w}) and `P(p,α)` with `pα < d_f/d_w`. -/
theorem gn_heat_p {ε : ℝ≥0} (hLB : G.DiagLB ε) {df dw : ℝ} (hSG : G.SubGaussian df dw)
    {p α a b θ : ℝ} (hp : 1 ≤ p) (hα : 0 < α) (hpα : p * α < df / dw)
    (hP : PropP G.m G.heatK p α) (ha : 0 < a) (hb : 0 < b) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hrel : 1 / a = θ * (1 / p - α / (df / dw)) + (1 - θ) / b) :
    ∃ C : ℝ≥0, ∀ f : V → ℝ, MemEllp G.m p f →
      ellpNorm G.m a f ≤ C * ellpNorm G.m b f ^ (1 - θ) * G.gradNorm p f ^ θ := by
  obtain ⟨m₀, hm₀, hmle⟩ := G.mass_lower_of_SG hLB hSG
  obtain ⟨c₁, hc₁, hU⟩ := G.heatK_ultra hSG
  obtain ⟨C, hC⟩ := gn_of_P (m := G.m) (k := G.heatK) G.heatK_isAveraging hp hα hpα hc₁
    hU (by exact_mod_cast hm₀ : (0 : ℝ) < m₀) (fun x => by exact_mod_cast hmle x) hP ha hb hθ0
    hθ1 hrel
  refine ⟨C, fun f hf => ?_⟩
  rw [← G.NH_one (by linarith : (0 : ℝ) < p)]
  exact hC f hf

/-- [T2] Critical Gagliardo–Nirenberg inequality for heat kernels (`eq:abstract-critical-GN`,
e.g. `eq:critical-product-GN`): under (LB), (SG_{d_f,d_w}) and `P(p,α)` with
`pα = d_f/d_w`, for `0 < b < a < ∞`, `‖f‖_a ≤ C ‖∇_p f‖_p^{1-b/a} ‖f‖_b^{b/a}` (finitely
supported `f`). -/
theorem gn_heat_critical {ε : ℝ≥0} (hLB : G.DiagLB ε) {df dw : ℝ} (hSG : G.SubGaussian df dw)
    {p α a b : ℝ} (hp : 1 ≤ p) (hα : 0 < α) (hcrit : p * α = df / dw)
    (hP : PropP G.m G.heatK p α) (hb : 0 < b) (hba : b < a) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : V → ℝ, (Function.support f).Finite →
      ellpNorm G.m a f ≤ C * G.gradNorm p f ^ (1 - b / a) * ellpNorm G.m b f ^ (b / a) := by
  obtain ⟨m₀, hm₀, hmle⟩ := G.mass_lower_of_SG hLB hSG
  obtain ⟨c₁, hc₁, hU⟩ := G.heatK_ultra hSG
  obtain ⟨C, hCt, hC⟩ := gn_critical_fin_all (m := G.m) (k := G.heatK) G.heatK_isAveraging hp hα
    hcrit hb hba hc₁ hU (by exact_mod_cast hm₀ : (0 : ℝ) < m₀) (fun x => by exact_mod_cast hmle x)
    hP
  refine ⟨C, hCt, fun f hf => ?_⟩
  rw [← G.NH_one (by linarith : (0 : ℝ) < p)]
  exact hC f hf

/-- [T2] Critical heat-kernel Gagliardo–Nirenberg inequality on `ℓ^p`. -/
theorem gn_heat_critical_ellp {ε : ℝ≥0} (hLB : G.DiagLB ε) {df dw : ℝ}
    (hSG : G.SubGaussian df dw) {p α a b : ℝ} (hp : 1 ≤ p) (hα : 0 < α) (hcrit : p * α = df / dw)
    (hP : PropP G.m G.heatK p α) (hb : 0 < b) (hba : b < a) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : V → ℝ, MemEllp G.m p f →
      ellpNorm G.m a f ≤ C * G.gradNorm p f ^ (1 - b / a) * ellpNorm G.m b f ^ (b / a) := by
  obtain ⟨m₀, hm₀, hmle⟩ := G.mass_lower_of_SG hLB hSG
  obtain ⟨c₁, hc₁, hU⟩ := G.heatK_ultra hSG
  obtain ⟨C, hCt, hC⟩ := gn_critical (m := G.m) (k := G.heatK) G.heatK_isAveraging hp hα
    hcrit hb hba hc₁ hU (by exact_mod_cast hm₀ : (0 : ℝ) < m₀) (fun x => by exact_mod_cast hmle x)
    hP
  refine ⟨C, hCt, fun f hf => ?_⟩
  rw [← G.NH_one (by linarith : (0 : ℝ) < p)]
  exact hC f hf

/-- [T2] `thm:abstract-GN` for heat kernels, supercritical case `pα > d_f/d_w`, finite `a > b`,
on `ℓ^p`: `‖f‖_a ≤ C ‖∇_p f‖_p^θ ‖f‖_b^{1-θ}`, `θ = pδ/(pδ + b(pα - δ)) (1 - b/a)`, `δ = d_f/d_w`. -/
theorem gn_heat_super_ellp {ε : ℝ≥0} (hLB : G.DiagLB ε) {df dw : ℝ}
    (hSG : G.SubGaussian df dw) {p α a b : ℝ} (hp : 1 ≤ p) (hα : 0 < α)
    (hsup : df / dw < p * α) (hP : PropP G.m G.heatK p α) (hb : 0 < b) (hba : b < a) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : V → ℝ, MemEllp G.m p f →
      ellpNorm G.m a f ≤ C * G.gradNorm p f ^
          (p * (df / dw) / (p * (df / dw) + b * (p * α - df / dw)) * (1 - b / a)) *
        ellpNorm G.m b f ^
          (1 - p * (df / dw) / (p * (df / dw) + b * (p * α - df / dw)) * (1 - b / a)) := by
  obtain ⟨m₀, hm₀, hmle⟩ := G.mass_lower_of_SG hLB hSG
  obtain ⟨c₁, hc₁, hU⟩ := G.heatK_ultra hSG
  have hδ : 0 < df / dw := div_pos hSG.1 (by linarith [hSG.2.1])
  obtain ⟨C, hCt, hC⟩ := gn_of_P_super (m := G.m) (k := G.heatK) G.heatK_isAveraging hp hα
    hδ hsup hb hba hc₁ hU (by exact_mod_cast hm₀ : (0 : ℝ) < m₀)
    (fun x => by exact_mod_cast hmle x) hP
  refine ⟨C, hCt, fun f hf => ?_⟩
  rw [← G.NH_one (by linarith : (0 : ℝ) < p)]
  exact hC f hf

/-- [T2] `eq:abstract-GN-WM` (θ = 1) for heat kernels: under (LB), (SG_{d_f,d_w}) and
`(WM_{p,α})` with `pα < d_f/d_w`, `‖f‖_q ≤ C inf_{s ≥ 1} 𝒩^H_{p,s}(f)` (finitely supported `f`). -/
theorem sobolev_heat_WM {ε : ℝ≥0} (hLB : G.DiagLB ε) {df dw : ℝ} (hSG : G.SubGaussian df dw)
    {p α : ℝ} (hp : 1 ≤ p) (hα : 0 < α) (hpα : p * α < df / dw)
    (hW : WeakMonotone G.m G.heatK p α) :
    ∃ C : ℝ≥0, ∀ f : V → ℝ, MemEllp G.m p f → ∀ s : ℕ, 1 ≤ s →
      ellpNorm G.m (p * (df / dw) / (df / dw - p * α)) f ≤ C * G.NH p s f := by
  obtain ⟨m₀, hm₀, hmle⟩ := G.mass_lower_of_SG hLB hSG
  obtain ⟨c₁, hc₁, hU⟩ := G.heatK_ultra hSG
  exact sobolev_of_WM (m := G.m) (k := G.heatK) G.heatK_isAveraging hp hα hpα hc₁
    hU (by exact_mod_cast hm₀ : (0 : ℝ) < m₀) (fun x => by exact_mod_cast hmle x) hW

/-- [T2] `cor:strongly-recurrent-inequalities`, `eq:strongly-recurrent-L1-Sobolev`: under (LB),
(SG_{d_f,d_w}) with `d_f < d_w` and edge smoothing with `θ = (d_w - d_f)/d_w` (e.g. from
(wBE(d_w - d_f)), Theorem C), `‖f‖_∞ ≤ C ‖∇_1 f‖_1` on `ℓ¹`. -/
theorem linfty_sobolev_heat [Countable V] {ε : ℝ≥0} (hLB : G.DiagLB ε) {df dw : ℝ}
    (hSG : G.SubGaussian df dw) (hdfw : df < dw) (hES : G.EdgeSmoothing ((dw - df) / dw)) :
    ∃ C : ℝ≥0, ∀ f : V → ℝ, MemEllp G.m 1 f → ∀ x,
      ENNReal.ofReal |f x| ≤ C * G.gradNorm 1 f := by
  have hdw : 2 ≤ dw := hSG.2.1
  have hdw0 : 0 < dw := by linarith
  have hdf : 0 < df := hSG.1
  obtain ⟨m₀, hm₀, hmle⟩ := G.mass_lower_of_SG hLB hSG
  obtain ⟨c₁, hc₁, hU⟩ := G.heatK_ultra hSG
  have hP := G.thmB_propP_one hdw (by linarith : 0 < dw - df) (by linarith) hES
  have hb : beta 1 (dw - df) dw = df / dw := by
    unfold beta
    field_simp
    ring
  rw [hb] at hP
  obtain ⟨C, hC⟩ := linfty_of_P_critical (m := G.m) (k := G.heatK) G.heatK_isAveraging
    (div_pos hdf hdw0) hc₁ hU (by exact_mod_cast hm₀ : (0 : ℝ) < m₀)
    (fun x => by exact_mod_cast hmle x) hP
  refine ⟨C, fun f hf x => ?_⟩
  rw [← G.NH_one one_pos]
  exact hC f hf x

/-- [T2] The same under the hypotheses of Theorem C (local Poisson estimate and temporal
regularity). -/
theorem linfty_sobolev_thmC [Countable V] {ε : ℝ≥0} (hLB : G.DiagLB ε) {df dw : ℝ}
    (hSG : G.SubGaussian df dw) (hdfw : df < dw) (hP : G.LocalPoissonEst dw df)
    (hT : G.TemporalReg) :
    ∃ C : ℝ≥0, ∀ f : V → ℝ, MemEllp G.m 1 f → ∀ x,
      ENNReal.ofReal |f x| ≤ C * G.gradNorm 1 f := by
  have hdw0 : 0 < dw := by linarith [hSG.2.1]
  exact G.linfty_sobolev_heat hLB hSG hdfw
    (WeakBE.edgeSmoothing G hdw0 (G.wBE_of_poisson hdw0 (by linarith) hP hT))

/-- [T2] `cor:strongly-recurrent-inequalities`, `eq:strongly-recurrent-infinity-GN` (finitely
supported `f`): under (LB), (SG_{d_f,d_w}) with `d_f < d_w`, edge smoothing with
`θ = (d_w - d_f)/d_w` and `RieszThorinHyp`, for `1 < p ≤ 2`,
`‖f‖_∞ ≤ C ‖∇_p f‖_p^{d_f/(d_f+(p-1)κ)} ‖f‖_p^{(p-1)κ/(d_f+(p-1)κ)}`, `κ = d_w - d_f`. -/
theorem linfty_gn_heat {ε : ℝ≥0} (hLB : G.DiagLB ε) {df dw : ℝ} (hSG : G.SubGaussian df dw)
    (hdfw : df < dw) (hES : G.EdgeSmoothing ((dw - df) / dw)) (hRT : RieszThorinHyp)
    {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : V → ℝ) (F : Finset V), (∀ y, f y ≠ 0 → y ∈ F) →
      G.gradNorm p f ≠ ⊤ → ∀ x,
      |f x| ≤ C * (G.gradNorm p f).toReal ^ (df / (df + (p - 1) * (dw - df))) *
        (∑ y ∈ F, |f y| ^ p * (G.m y : ℝ)) ^ ((1 - df / (df + (p - 1) * (dw - df))) / p) := by
  have hdw : 2 ≤ dw := hSG.2.1
  have hdw0 : 0 < dw := by linarith
  have hdf : 0 < df := hSG.1
  have hp0 : 0 < p := by linarith
  obtain ⟨m₀, hm₀, hmle⟩ := G.mass_lower_of_SG hLB hSG
  obtain ⟨c₁, hc₁, hU⟩ := G.heatK_ultra hSG
  have hP := G.thmB_propP hdw (by linarith : 0 < dw - df) (by linarith) hES hp1.le hp2 hRT
  have hβ0 : 0 < beta p (dw - df) dw := by
    unfold beta
    have hk : (dw - df) / dw ≤ 1 := (div_le_one hdw0).mpr (by linarith)
    have h2p : 1 - 2 / p ≤ 0 := by
      rw [sub_nonpos, le_div_iff₀ hp0]
      linarith
    have hm := mul_le_mul_of_nonpos_left hk h2p
    have h1p : 1 / p < 1 := (div_lt_one hp0).mpr hp1
    have e : 2 / p = 2 * (1 / p) := by ring
    rw [mul_one] at hm
    linarith
  have hsup : df / dw < p * beta p (dw - df) dw := by
    unfold beta
    rw [div_lt_iff₀ hdw0]
    have : p * (1 / p + (1 - 2 / p) * ((dw - df) / dw)) * dw = dw + (p - 2) * (dw - df) := by
      field_simp
      try ring
    rw [this]
    nlinarith
  obtain ⟨C, hC0, hC⟩ := linfty_of_P_super_fin (m := G.m) (k := G.heatK) G.heatK_isAveraging
    hp1.le hβ0 (div_pos hdf hdw0) hsup hp0 hc₁ hU (by exact_mod_cast hm₀ : (0 : ℝ) < m₀)
    (fun x => by exact_mod_cast hmle x) hP
  have hθ : p * (df / dw) / (p * (df / dw) + p * (p * beta p (dw - df) dw - df / dw)) =
      df / (df + (p - 1) * (dw - df)) := by
    have e1 : p * beta p (dw - df) dw - df / dw = (p - 1) * (dw - df) / dw := by
      unfold beta
      field_simp
      ring
    have hden : 0 < df + (p - 1) * (dw - df) := by
      have := mul_pos (sub_pos.mpr hp1) (sub_pos.mpr hdfw)
      linarith
    rw [e1, show p * (df / dw) + p * ((p - 1) * (dw - df) / dw) =
        p * (df + (p - 1) * (dw - df)) / dw by ring, show p * (df / dw) = p * df / dw by ring,
      div_div_div_cancel_right₀ hdw0.ne', mul_div_mul_left _ _ hp0.ne']
  refine ⟨C, hC0, fun f F hF hgrad x => ?_⟩
  have hN : Nfun G.m G.heatK p 1 f = G.gradNorm p f := G.NH_one hp0 f
  have h := hC f F hF (by rw [hN]; exact hgrad) x
  rw [hθ, hN] at h
  exact h

/-- [T2] `cor:strongly-recurrent-inequalities`, `eq:strongly-recurrent-Nash` (finitely supported
`f`): `‖f‖_p ≤ C ‖∇_p f‖_p^{η_p} ‖f‖_1^{1-η_p}`, `η_p = (p-1)d_f/(p d_f + (p-1)κ)`,
`κ = d_w - d_f`, `1 < p ≤ 2`, same hypotheses as `linfty_gn_heat`. -/
theorem nash_heat_sr {ε : ℝ≥0} (hLB : G.DiagLB ε) {df dw : ℝ} (hSG : G.SubGaussian df dw)
    (hdfw : df < dw) (hES : G.EdgeSmoothing ((dw - df) / dw)) (hRT : RieszThorinHyp)
    {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : V → ℝ) (F : Finset V), (∀ y, f y ≠ 0 → y ∈ F) →
      G.gradNorm p f ≠ ⊤ →
      (∑ y ∈ F, |f y| ^ p * (G.m y : ℝ)) ^ (1 / p) ≤
        C * (G.gradNorm p f).toReal ^ ((p - 1) * df / (p * df + (p - 1) * (dw - df))) *
          (∑ y ∈ F, |f y| * (G.m y : ℝ)) ^ (1 - (p - 1) * df / (p * df + (p - 1) * (dw - df))) := by
  have hdw : 2 ≤ dw := hSG.2.1
  have hdw0 : 0 < dw := by linarith
  have hdf : 0 < df := hSG.1
  have hp0 : 0 < p := by linarith
  obtain ⟨m₀, hm₀, hmle⟩ := G.mass_lower_of_SG hLB hSG
  obtain ⟨c₁, hc₁, hU⟩ := G.heatK_ultra hSG
  have hP := G.thmB_propP hdw (by linarith : 0 < dw - df) (by linarith) hES hp1.le hp2 hRT
  have hβ0 : 0 < beta p (dw - df) dw := by
    unfold beta
    have hk : (dw - df) / dw ≤ 1 := (div_le_one hdw0).mpr (by linarith)
    have h2p : 1 - 2 / p ≤ 0 := by
      rw [sub_nonpos, le_div_iff₀ hp0]
      linarith
    have hm := mul_le_mul_of_nonpos_left hk h2p
    have h1p : 1 / p < 1 := (div_lt_one hp0).mpr hp1
    have e : 2 / p = 2 * (1 / p) := by ring
    rw [mul_one] at hm
    linarith
  have hsup : df / dw < p * beta p (dw - df) dw := by
    unfold beta
    rw [div_lt_iff₀ hdw0]
    have : p * (1 / p + (1 - 2 / p) * ((dw - df) / dw)) * dw = dw + (p - 2) * (dw - df) := by
      field_simp
      try ring
    rw [this]
    nlinarith
  obtain ⟨C, hC0, hC⟩ := nash_of_P_super_fin (m := G.m) (k := G.heatK) G.heatK_isAveraging
    hp1 hβ0 (div_pos hdf hdw0) hsup hc₁ hU (by exact_mod_cast hm₀ : (0 : ℝ) < m₀)
    (fun x => by exact_mod_cast hmle x) hP
  have hη : (p - 1) * (df / dw) / (p * (beta p (dw - df) dw + df / dw) - df / dw) =
      (p - 1) * df / (p * df + (p - 1) * (dw - df)) := by
    have e1 : p * (beta p (dw - df) dw + df / dw) - df / dw =
        (p * df + (p - 1) * (dw - df)) / dw := by
      unfold beta
      field_simp
      ring
    rw [e1, mul_div_assoc', div_div_div_cancel_right₀ hdw0.ne']
  refine ⟨C, hC0, fun f F hF hgrad => ?_⟩
  have hN : Nfun G.m G.heatK p 1 f = G.gradNorm p f := G.NH_one hp0 f
  have h := hC f F hF (by rw [hN]; exact hgrad)
  rw [hη, hN] at h
  exact h

/-- [T2] `cor:strongly-recurrent-inequalities`, `eq:strongly-recurrent-supported`, `1 < p ≤ 2`:
`‖f‖_p ≤ C m(Ω)^{(d_f + (p-1)κ)/(p d_f)} ‖∇_p f‖_p` for `supp f ⊆ Ω` (finite). -/
theorem supported_heat_sr {ε : ℝ≥0} (hLB : G.DiagLB ε) {df dw : ℝ} (hSG : G.SubGaussian df dw)
    (hdfw : df < dw) (hES : G.EdgeSmoothing ((dw - df) / dw)) (hRT : RieszThorinHyp)
    {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : V → ℝ) (F : Finset V), (∀ y, f y ≠ 0 → y ∈ F) →
      G.gradNorm p f ≠ ⊤ →
      (∑ y ∈ F, |f y| ^ p * (G.m y : ℝ)) ^ (1 / p) ≤
        C * (∑ y ∈ F, (G.m y : ℝ)) ^ ((df + (p - 1) * (dw - df)) / (p * df)) *
          (G.gradNorm p f).toReal := by
  have hdw : 2 ≤ dw := hSG.2.1
  have hdw0 : 0 < dw := by linarith
  have hdf : 0 < df := hSG.1
  have hp0 : 0 < p := by linarith
  obtain ⟨m₀, hm₀, hmle⟩ := G.mass_lower_of_SG hLB hSG
  obtain ⟨c₁, hc₁, hU⟩ := G.heatK_ultra hSG
  have hP := G.thmB_propP hdw (by linarith : 0 < dw - df) (by linarith) hES hp1.le hp2 hRT
  have hβ0 : 0 < beta p (dw - df) dw := by
    unfold beta
    have hk : (dw - df) / dw ≤ 1 := (div_le_one hdw0).mpr (by linarith)
    have h2p : 1 - 2 / p ≤ 0 := by
      rw [sub_nonpos, le_div_iff₀ hp0]
      linarith
    have hm := mul_le_mul_of_nonpos_left hk h2p
    have h1p : 1 / p < 1 := (div_lt_one hp0).mpr hp1
    have e : 2 / p = 2 * (1 / p) := by ring
    rw [mul_one] at hm
    linarith
  have hsup : df / dw < p * beta p (dw - df) dw := by
    unfold beta
    rw [div_lt_iff₀ hdw0]
    have : p * (1 / p + (1 - 2 / p) * ((dw - df) / dw)) * dw = dw + (p - 2) * (dw - df) := by
      field_simp
      try ring
    rw [this]
    nlinarith
  obtain ⟨C, hC0, hC⟩ := linfty_supported_of_P (m := G.m) (k := G.heatK) G.heatK_isAveraging
    hp1.le hβ0 (div_pos hdf hdw0) hsup hc₁ hU (by exact_mod_cast hm₀ : (0 : ℝ) < m₀)
    (fun x => by exact_mod_cast hmle x) hP
  have hexp : beta p (dw - df) dw / (df / dw) - 1 / p + 1 / p =
      (df + (p - 1) * (dw - df)) / (p * df) := by
    unfold beta
    field_simp
    ring
  refine ⟨C, hC0, fun f F hF hgrad => ?_⟩
  have hN : Nfun G.m G.heatK p 1 f = G.gradNorm p f := G.NH_one hp0 f
  set Nr := (G.gradNorm p f).toReal with hNr
  have hNr0 : 0 ≤ Nr := ENNReal.toReal_nonneg
  set mF := ∑ y ∈ F, (G.m y : ℝ) with hmF
  have hmF0 : 0 ≤ mF := Finset.sum_nonneg fun y _ => by positivity
  set M := C * Nr * mF ^ (beta p (dw - df) dw / (df / dw) - 1 / p) with hM
  have hM0 : 0 ≤ M := by positivity
  have hbd : ∀ y, |f y| ≤ M := fun y => by
    have h := hC f F hF (by rw [hN]; exact hgrad) y
    rwa [hN] at h
  have hSp : ∑ y ∈ F, |f y| ^ p * (G.m y : ℝ) ≤ M ^ p * mF := by
    rw [hmF, Finset.mul_sum]
    exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (abs_nonneg _) (hbd y) hp0.le) (by positivity)
  calc (∑ y ∈ F, |f y| ^ p * (G.m y : ℝ)) ^ (1 / p)
      ≤ (M ^ p * mF) ^ (1 / p) :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun y _ => by positivity) hSp (by positivity)
    _ = M * mF ^ (1 / p) := by
        rw [Real.mul_rpow (by positivity) hmF0, ← Real.rpow_mul hM0, mul_one_div_cancel hp0.ne',
          Real.rpow_one]
    _ = C * mF ^ ((df + (p - 1) * (dw - df)) / (p * df)) * Nr := by
        rw [hM, ← hexp, Real.rpow_add' hmF0 (by
          rw [hexp]
          have : 0 < (df + (p - 1) * (dw - df)) / (p * df) := by
            have := mul_pos (sub_pos.mpr hp1) (sub_pos.mpr hdfw)
            apply div_pos (by linarith) (by positivity)
          linarith)]
        ring

/-- Truncation estimates used to pass from finitely supported functions to `ℓ^p`. -/
theorem gradNorm_trunc_le {p : ℝ} (hp : 1 ≤ p) {f : V → ℝ} (S' : Finset V) {η : ℝ}
    (hη : 0 < η)
    (h : ellpNorm G.m p ((fun x => if x ∈ S' then f x else 0) - f) ≤ ENNReal.ofReal (η / 2)) :
    G.gradNorm p (fun x => if x ∈ S' then f x else 0) ≤ G.gradNorm p f + ENNReal.ofReal η := by
  have hp0 : 0 < p := by linarith
  set g : V → ℝ := fun x => if x ∈ S' then f x else 0 with hg
  rw [← G.NH_one hp0, ← G.NH_one hp0]
  calc G.NH p 1 g = G.NH p 1 (f + (g - f)) := by
        congr 1
        ext y
        simp
    _ ≤ G.NH p 1 f + G.NH p 1 (g - f) := G.NH_add_fun_le hp 1 f (g - f)
    _ ≤ G.NH p 1 f + 2 * ellpNorm G.m p (g - f) :=
        add_le_add le_rfl (G.NH_le_two_ellpNorm hp 1 _)
    _ ≤ G.NH p 1 f + ENNReal.ofReal η := by
        apply add_le_add le_rfl
        calc 2 * ellpNorm G.m p (g - f) ≤ 2 * ENNReal.ofReal (η / 2) :=
              mul_le_mul_of_nonneg_left h (by positivity)
          _ = ENNReal.ofReal η := by
              rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
              congr 1
              ring

theorem sum_trunc_le_toReal {b : ℝ} (hb : 0 < b) {f : V → ℝ} (hf : MemEllp G.m b f)
    (S' : Finset V) :
    ∑ y ∈ S', |f y| ^ b * (G.m y : ℝ) ≤ (ellpNorm G.m b f).toReal ^ b := by
  have hq : 0 < 1 / b := one_div_pos.mpr hb
  have hfin : ∑' y, ENNReal.ofReal |f y| ^ b * (G.m y : ℝ≥0∞) ≠ ⊤ :=
    ((ENNReal.rpow_lt_top_iff_of_pos hq).mp hf).ne
  rw [ENNReal.toReal_rpow, ellpNorm, ← ENNReal.rpow_mul, one_div_mul_cancel hb.ne',
    ENNReal.rpow_one]
  have e : ∑ y ∈ S', |f y| ^ b * (G.m y : ℝ) =
      (∑ y ∈ S', ENNReal.ofReal |f y| ^ b * (G.m y : ℝ≥0∞)).toReal := by
    rw [ENNReal.toReal_sum (fun y _ => ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg hb.le ENNReal.ofReal_ne_top) ENNReal.coe_ne_top)]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (abs_nonneg _),
      ENNReal.coe_toReal]
  rw [e]
  exact ENNReal.toReal_mono hfin (ENNReal.sum_le_tsum S')

/-- `eq:strongly-recurrent-infinity-GN` on `ℓ^p` (extension of `linfty_gn_heat` from finitely
supported functions by truncation): `‖f‖_∞ ≤ C ‖∇_p f‖_p^θ ‖f‖_p^{1-θ}`,
`θ = d_f/(d_f + (p-1)κ)`, `κ = d_w - d_f`. -/
theorem linfty_gn_heat_ellp {ε : ℝ≥0} (hLB : G.DiagLB ε) {df dw : ℝ}
    (hSG : G.SubGaussian df dw) (hdfw : df < dw) (hES : G.EdgeSmoothing ((dw - df) / dw))
    (hRT : RieszThorinHyp) {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : V → ℝ, MemEllp G.m p f → ∀ x,
      |f x| ≤ C * (G.gradNorm p f).toReal ^ (df / (df + (p - 1) * (dw - df))) *
        (ellpNorm G.m p f).toReal ^ (1 - df / (df + (p - 1) * (dw - df))) := by
  obtain ⟨C, hC0, hC⟩ := G.linfty_gn_heat hLB hSG hdfw hES hRT hp1 hp2
  refine ⟨C, hC0, fun f hf x => ?_⟩
  have hp0 : 0 < p := by linarith
  have hdf : 0 < df := hSG.1
  set θ := df / (df + (p - 1) * (dw - df)) with hθ
  have hden : 0 < df + (p - 1) * (dw - df) := by nlinarith
  have hθ0 : 0 < θ := div_pos hdf hden
  have hθ1 : θ ≤ 1 := by
    rw [hθ, div_le_one hden]
    nlinarith
  have hgradfin : G.gradNorm p f ≠ ⊤ := by
    rw [← G.NH_one hp0]
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (by norm_num) hf.ne)
      (G.NH_le_two_ellpNorm hp1.le 1 f)
  set N := (G.gradNorm p f).toReal with hN
  set L := (ellpNorm G.m p f).toReal with hL
  have key : ∀ η : ℝ, 0 < η → |f x| ≤ C * (N + η) ^ θ * L ^ (1 - θ) := by
    intro η hη
    obtain ⟨S, hS⟩ := exists_trunc_approx hp0 hf (δ := ENNReal.ofReal (η / 2))
      (ENNReal.ofReal_pos.mpr (by positivity))
    set S' := insert x S with hS'
    set g : V → ℝ := fun y => if y ∈ S' then f y else 0 with hg
    have happ := hS S' (Finset.subset_insert _ _)
    have hgsupp : ∀ y, g y ≠ 0 → y ∈ S' := by
      intro y hy
      by_contra h
      exact hy (by simp [hg, h])
    have hgrad := G.gradNorm_trunc_le hp1.le S' hη happ
    have hsum_top : G.gradNorm p f + ENNReal.ofReal η ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨hgradfin, ENNReal.ofReal_ne_top⟩
    have h1 := hC g S' hgsupp (ne_top_of_le_ne_top hsum_top hgrad) x
    have hgx : g x = f x := by simp [hg, hS']
    rw [hgx] at h1
    have hNg : (G.gradNorm p g).toReal ≤ N + η := by
      have := ENNReal.toReal_mono hsum_top hgrad
      rwa [ENNReal.toReal_add hgradfin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hη.le] at this
    have hSum : ∑ y ∈ S', |g y| ^ p * (G.m y : ℝ) ≤ L ^ p := by
      calc ∑ y ∈ S', |g y| ^ p * (G.m y : ℝ) = ∑ y ∈ S', |f y| ^ p * (G.m y : ℝ) :=
            Finset.sum_congr rfl fun y hy => by simp [hg, hy]
        _ ≤ L ^ p := G.sum_trunc_le_toReal hp0 hf S'
    have hexp : 0 ≤ (1 - θ) / p := div_nonneg (by linarith) hp0.le
    calc |f x| ≤ C * (G.gradNorm p g).toReal ^ θ *
          (∑ y ∈ S', |g y| ^ p * (G.m y : ℝ)) ^ ((1 - θ) / p) := h1
      _ ≤ C * (N + η) ^ θ * (L ^ p) ^ ((1 - θ) / p) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow ENNReal.toReal_nonneg hNg hθ0.le) hC0)
            (Real.rpow_le_rpow (Finset.sum_nonneg fun y _ => by positivity) hSum hexp)
            (by positivity) (by positivity)
      _ = C * (N + η) ^ θ * L ^ (1 - θ) := by
          rw [← Real.rpow_mul ENNReal.toReal_nonneg]
          congr 2
          field_simp
  have hc : Continuous (fun η : ℝ => C * (N + η) ^ θ * L ^ (1 - θ)) := by
    have h1 : Continuous (fun η : ℝ => (N + η) ^ θ) :=
      (Real.continuous_rpow_const hθ0.le).comp (continuous_const.add continuous_id)
    exact (continuous_const.mul h1).mul continuous_const
  have h := ge_of_tendsto ((hc.tendsto 0).mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall (s := Set.Ioi (0 : ℝ)) fun η hη => key η hη)
  simpa using h

/-- `eq:strongly-recurrent-Nash` on `ℓ^1 ∩ ℓ^p` (extension of `nash_heat_sr` by truncation):
`‖f‖_p ≤ C ‖∇_p f‖_p^η ‖f‖_1^{1-η}`, `η = (p-1)d_f/(p d_f + (p-1)κ)`. -/
theorem nash_heat_sr_ellp {ε : ℝ≥0} (hLB : G.DiagLB ε) {df dw : ℝ} (hSG : G.SubGaussian df dw)
    (hdfw : df < dw) (hES : G.EdgeSmoothing ((dw - df) / dw)) (hRT : RieszThorinHyp)
    {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : V → ℝ, MemEllp G.m p f → MemEllp G.m 1 f →
      (ellpNorm G.m p f).toReal ≤
        C * (G.gradNorm p f).toReal ^ ((p - 1) * df / (p * df + (p - 1) * (dw - df))) *
          (ellpNorm G.m 1 f).toReal ^ (1 - (p - 1) * df / (p * df + (p - 1) * (dw - df))) := by
  obtain ⟨C, hC0, hC⟩ := G.nash_heat_sr hLB hSG hdfw hES hRT hp1 hp2
  refine ⟨C, hC0, fun f hf hf1 => ?_⟩
  have hp0 : 0 < p := by linarith
  have hdf : 0 < df := hSG.1
  set θ := (p - 1) * df / (p * df + (p - 1) * (dw - df)) with hθ
  have hden : 0 < p * df + (p - 1) * (dw - df) := by nlinarith
  have hθ0 : 0 < θ := div_pos (by nlinarith) hden
  have hθ1 : θ ≤ 1 := by
    rw [hθ, div_le_one hden]
    nlinarith
  have hgradfin : G.gradNorm p f ≠ ⊤ := by
    rw [← G.NH_one hp0]
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (by norm_num) hf.ne)
      (G.NH_le_two_ellpNorm hp1.le 1 f)
  set N := (G.gradNorm p f).toReal with hN
  set L1 := (ellpNorm G.m 1 f).toReal with hL1
  have hq : 0 < 1 / p := one_div_pos.mpr hp0
  have key : ∀ η : ℝ, 0 < η → (ellpNorm G.m p f).toReal ≤ C * (N + η) ^ θ * L1 ^ (1 - θ) := by
    intro η hη
    set X := C * (N + η) ^ θ * L1 ^ (1 - θ) with hX
    have hX0 : 0 ≤ X := by positivity
    obtain ⟨S, hS⟩ := exists_trunc_approx hp0 hf (δ := ENNReal.ofReal (η / 2))
      (ENNReal.ofReal_pos.mpr (by positivity))
    have hfinite : ∀ s0 : Finset V, ∑ y ∈ s0, ENNReal.ofReal |f y| ^ p * (G.m y : ℝ≥0∞) ≤
        ENNReal.ofReal (X ^ p) := by
      intro s0
      set S' := S ∪ s0 with hS'
      set g : V → ℝ := fun y => if y ∈ S' then f y else 0 with hg
      have happ := hS S' Finset.subset_union_left
      have hgsupp : ∀ y, g y ≠ 0 → y ∈ S' := by
        intro y hy
        by_contra h
        exact hy (by simp [hg, h])
      have hgrad := G.gradNorm_trunc_le hp1.le S' hη happ
      have hsum_top : G.gradNorm p f + ENNReal.ofReal η ≠ ⊤ :=
        ENNReal.add_ne_top.mpr ⟨hgradfin, ENNReal.ofReal_ne_top⟩
      have h1 := hC g S' hgsupp (ne_top_of_le_ne_top hsum_top hgrad)
      have hNg : (G.gradNorm p g).toReal ≤ N + η := by
        have := ENNReal.toReal_mono hsum_top hgrad
        rwa [ENNReal.toReal_add hgradfin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hη.le]
          at this
      have hS1 : ∑ y ∈ S', |g y| * (G.m y : ℝ) ≤ L1 := by
        have := G.sum_trunc_le_toReal one_pos hf1 S'
        simp only [Real.rpow_one] at this
        calc ∑ y ∈ S', |g y| * (G.m y : ℝ) = ∑ y ∈ S', |f y| * (G.m y : ℝ) :=
              Finset.sum_congr rfl fun y hy => by simp [hg, hy]
          _ ≤ L1 := this
      have h2 : (∑ y ∈ S', |g y| ^ p * (G.m y : ℝ)) ^ (1 / p) ≤ X := by
        refine h1.trans ?_
        apply mul_le_mul (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow ENNReal.toReal_nonneg hNg hθ0.le) hC0)
          (Real.rpow_le_rpow (Finset.sum_nonneg fun y _ => by positivity) hS1 (by linarith))
          (by positivity) (by positivity)
      have h3 : ∑ y ∈ s0, |f y| ^ p * (G.m y : ℝ) ≤ X ^ p := by
        have hsub : ∑ y ∈ s0, |f y| ^ p * (G.m y : ℝ) ≤ ∑ y ∈ S', |g y| ^ p * (G.m y : ℝ) := by
          calc ∑ y ∈ s0, |f y| ^ p * (G.m y : ℝ) = ∑ y ∈ s0, |g y| ^ p * (G.m y : ℝ) :=
                Finset.sum_congr rfl fun y hy => by
                  have hyS : y ∈ S ∨ y ∈ s0 := Or.inr hy
                  simp [hg, hS', hyS]
            _ ≤ ∑ y ∈ S', |g y| ^ p * (G.m y : ℝ) :=
                Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
                  (fun y _ _ => by positivity)
        have h4 : (∑ y ∈ S', |g y| ^ p * (G.m y : ℝ)) ≤ X ^ p := by
          have hnn : 0 ≤ ∑ y ∈ S', |g y| ^ p * (G.m y : ℝ) :=
            Finset.sum_nonneg fun y _ => by positivity
          calc ∑ y ∈ S', |g y| ^ p * (G.m y : ℝ)
              = ((∑ y ∈ S', |g y| ^ p * (G.m y : ℝ)) ^ (1 / p)) ^ p := by
                rw [← Real.rpow_mul hnn, one_div_mul_cancel hp0.ne', Real.rpow_one]
            _ ≤ X ^ p := Real.rpow_le_rpow (by positivity) h2 hp0.le
        exact hsub.trans h4
      calc ∑ y ∈ s0, ENNReal.ofReal |f y| ^ p * (G.m y : ℝ≥0∞)
          = ENNReal.ofReal (∑ y ∈ s0, |f y| ^ p * (G.m y : ℝ)) := by
            rw [ENNReal.ofReal_sum_of_nonneg (fun y _ => by positivity)]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _)
              hp0.le, ENNReal.ofReal_coe_nnreal]
        _ ≤ ENNReal.ofReal (X ^ p) := ENNReal.ofReal_le_ofReal h3
    have htsum : ∑' y, ENNReal.ofReal |f y| ^ p * (G.m y : ℝ≥0∞) ≤ ENNReal.ofReal (X ^ p) :=
      by rw [ENNReal.tsum_eq_iSup_sum]; exact iSup_le hfinite
    have hnorm : ellpNorm G.m p f ≤ ENNReal.ofReal X := by
      unfold ellpNorm
      calc (∑' y, ENNReal.ofReal |f y| ^ p * (G.m y : ℝ≥0∞)) ^ (1 / p)
          ≤ ENNReal.ofReal (X ^ p) ^ (1 / p) := ENNReal.rpow_le_rpow htsum hq.le
        _ = ENNReal.ofReal X := by
            rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hq.le, ← Real.rpow_mul hX0,
              mul_one_div_cancel hp0.ne', Real.rpow_one]
    exact ENNReal.toReal_le_of_le_ofReal hX0 hnorm
  have hc : Continuous (fun η : ℝ => C * (N + η) ^ θ * L1 ^ (1 - θ)) := by
    have h1 : Continuous (fun η : ℝ => (N + η) ^ θ) :=
      (Real.continuous_rpow_const hθ0.le).comp (continuous_const.add continuous_id)
    exact (continuous_const.mul h1).mul continuous_const
  have h := ge_of_tendsto ((hc.tendsto 0).mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall (s := Set.Ioi (0 : ℝ)) fun η hη => key η hη)
  simpa using h

/-- [T1] The corresponding isoperimetric inequality: `m(A)^{(d_f - d_w + κ)/d_f} ≤ C ‖∇_1 1_A‖_1`
for finite `A` (`‖∇_1 1_A‖_1 = 2 Per(A)`). -/
theorem isoperimetric_heat {ε : ℝ≥0} (hLB : G.DiagLB ε) {df dw κ : ℝ}
    (hSG : G.SubGaussian df dw) (hκ0 : 0 < κ) (hκ : κ < dw) (hES : G.EdgeSmoothing (κ / dw))
    (hdim : dw - κ < df) :
    ∃ C : ℝ≥0, ∀ A : Finset V, ENNReal.ofReal ((∑ x ∈ A, (G.m x : ℝ)) ^ ((df - dw + κ) / df)) ≤
      C * G.gradNorm 1 (fun x => if x ∈ A then 1 else 0) := by
  have hdw : 2 ≤ dw := hSG.2.1
  have hdw0 : 0 < dw := by linarith
  have hdf : 0 < df := hSG.1
  obtain ⟨m₀, hm₀, hmle⟩ := G.mass_lower_of_SG hLB hSG
  obtain ⟨c₁, hc₁, hU⟩ := G.heatK_ultra hSG
  have hP := G.thmB_propP_one hdw hκ0 hκ hES
  have hb : beta 1 κ dw = 1 - κ / dw := by unfold beta; ring
  rw [hb] at hP
  have hα : 0 < 1 - κ / dw := by rw [sub_pos, div_lt_one hdw0]; exact hκ
  have hαδ : 1 - κ / dw < df / dw := by
    rw [show 1 - κ / dw = (dw - κ) / dw by field_simp]
    exact div_lt_div_of_pos_right hdim hdw0
  obtain ⟨C, hC⟩ := isoperimetric_of_P (m := G.m) (k := G.heatK) G.heatK_isAveraging hα hαδ hc₁
    hU (by exact_mod_cast hm₀ : (0 : ℝ) < m₀) (fun x => by exact_mod_cast hmle x) hP
  refine ⟨C, fun A => ?_⟩
  have hexp : 1 - (1 - κ / dw) / (df / dw) = (df - dw + κ) / df := by
    field_simp
    ring
  have h := hC A
  rw [hexp] at h
  rw [← G.NH_one one_pos]
  exact h


/-- Hölder over the edges meeting `S ⊇ supp u`, for `1 ≤ p < 2`:
`‖∇_p u‖_p^p ≤ (2 m(S))^{1-p/2} (‖∇₂ u‖₂²)^{p/2}`. -/
theorem gradNorm_rpow_le_holder {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p < 2) (u : V → ℝ) (S : Finset V)
    (hS : ∀ x, u x ≠ 0 → x ∈ S) :
    G.gradNorm p u ^ p ≤ ENNReal.ofReal (2 * ∑ x ∈ S, (G.m x : ℝ)) ^ (1 - p / 2) *
      (G.gradNorm 2 u ^ (2 : ℝ)) ^ (p / 2) := by
  have hp0 : 0 < p := by linarith
  have hpne : p ≠ 0 := hp0.ne'
  set P := 2 / (2 - p) with hP
  set Q := 2 / p with hQ
  have hP0 : 0 < P := div_pos (by norm_num) (by linarith)
  have hQ0 : 0 < Q := div_pos (by norm_num) hp0
  have hPQ : P⁻¹ + Q⁻¹ = 1 := by rw [hP, hQ, inv_div, inv_div]; ring
  have hH : P.HolderConjugate Q := ⟨by rw [inv_one]; exact hPQ, hP0, hQ0⟩
  have h1P : 1 / P = 1 - p / 2 := by rw [hP, one_div_div]; ring
  have h1Q : 1 / Q = p / 2 := by rw [hQ, one_div_div]
  set ind : V × V → ℝ≥0∞ := fun z => if z.1 ∈ S ∨ z.2 ∈ S then 1 else 0 with hind
  set X : V × V → ℝ≥0∞ := fun z => ((G.c z.1 z.2 : ℝ≥0∞) * ind z) ^ (1 / P) with hX
  set Y : V × V → ℝ≥0∞ := fun z =>
    (G.c z.1 z.2 : ℝ≥0∞) ^ (1 / Q) * ENNReal.ofReal |u z.1 - u z.2| ^ p with hY
  have hpow : ∀ q : ℝ, 0 < q → G.gradNorm q u ^ q =
      ∑' z : V × V, (G.c z.1 z.2 : ℝ≥0∞) * ENNReal.ofReal |u z.1 - u z.2| ^ q := fun q hq => by
    rw [gradNorm, ← ENNReal.rpow_mul, one_div_mul_cancel hq.ne', ENNReal.rpow_one]
    exact (ENNReal.tsum_prod
      (f := fun x y => (G.c x y : ℝ≥0∞) * ENNReal.ofReal |u x - u y| ^ q)).symm
  have hXY : ∀ z : V × V, (G.c z.1 z.2 : ℝ≥0∞) * ENNReal.ofReal |u z.1 - u z.2| ^ p =
      X z * Y z := by
    intro z
    by_cases hz : z.1 ∈ S ∨ z.2 ∈ S
    · simp only [hX, hY, hind, if_pos hz, mul_one]
      rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (one_div_pos.mpr hP0).le
        (one_div_pos.mpr hQ0).le, show 1 / P + 1 / Q = 1 by rw [one_div, one_div]; exact hPQ,
        ENNReal.rpow_one]
    · have h1 : u z.1 = 0 := by
        by_contra h
        exact hz (Or.inl (hS _ h))
      have h2 : u z.2 = 0 := by
        by_contra h
        exact hz (Or.inr (hS _ h))
      simp [hX, hY, hind, hz, h1, h2, ENNReal.zero_rpow_of_pos hp0,
        ENNReal.zero_rpow_of_pos (one_div_pos.mpr hP0)]
  have hXP : ∀ z, X z ^ P = (G.c z.1 z.2 : ℝ≥0∞) * ind z := fun z => by
    simp only [hX]
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hP0.ne', ENNReal.rpow_one]
  have hYQ : ∀ z, Y z ^ Q =
      (G.c z.1 z.2 : ℝ≥0∞) * ENNReal.ofReal |u z.1 - u z.2| ^ (2 : ℝ) := fun z => by
    simp only [hY]
    rw [ENNReal.mul_rpow_of_nonneg _ _ hQ0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      one_div_mul_cancel hQ0.ne', ENNReal.rpow_one]
    congr 2
    rw [hQ]
    field_simp
  have hhold := tsum_mul_le_Lp_mul_Lq X Y hH
  simp_rw [hXP, hYQ] at hhold
  have hmS : ∑ x ∈ S, (G.m x : ℝ≥0∞) = ENNReal.ofReal (∑ x ∈ S, (G.m x : ℝ)) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
    simp
  have hside1 : ∑' z : V × V, (G.c z.1 z.2 : ℝ≥0∞) * (if z.1 ∈ S then 1 else 0) =
      ∑ x ∈ S, (G.m x : ℝ≥0∞) := by
    rw [ENNReal.tsum_prod (f := fun x y => (G.c x y : ℝ≥0∞) * (if x ∈ S then 1 else 0))]
    simp_rw [ENNReal.tsum_mul_right, ← G.m_eq_tsum]
    rw [tsum_eq_sum (s := S) (fun x hx => by simp [hx])]
    exact Finset.sum_congr rfl fun x hx => by simp [hx]
  have hside2 : ∑' z : V × V, (G.c z.1 z.2 : ℝ≥0∞) * (if z.2 ∈ S then 1 else 0) =
      ∑ x ∈ S, (G.m x : ℝ≥0∞) := by
    rw [ENNReal.tsum_prod (f := fun x y => (G.c x y : ℝ≥0∞) * (if y ∈ S then 1 else 0)),
      ENNReal.tsum_comm]
    simp_rw [ENNReal.tsum_mul_right]
    have e : ∀ y, ∑' x, (G.c x y : ℝ≥0∞) = G.m y := fun y => by
      rw [G.m_eq_tsum]
      exact tsum_congr fun x => by rw [G.symm]
    simp_rw [e]
    rw [tsum_eq_sum (s := S) (fun x hx => by simp [hx])]
    exact Finset.sum_congr rfl fun x hx => by simp [hx]
  have hind_le : ∑' z : V × V, (G.c z.1 z.2 : ℝ≥0∞) * ind z ≤
      ENNReal.ofReal (2 * ∑ x ∈ S, (G.m x : ℝ)) := by
    have hle : ∀ z : V × V, (G.c z.1 z.2 : ℝ≥0∞) * ind z ≤
        (G.c z.1 z.2 : ℝ≥0∞) * (if z.1 ∈ S then 1 else 0) +
          (G.c z.1 z.2 : ℝ≥0∞) * (if z.2 ∈ S then 1 else 0) := by
      intro z
      by_cases h1 : z.1 ∈ S
      · simp [hind, h1]
      · by_cases h2 : z.2 ∈ S
        · simp [hind, h1, h2]
        · simp [hind, h1, h2]
    calc ∑' z : V × V, (G.c z.1 z.2 : ℝ≥0∞) * ind z
        ≤ ∑' z : V × V, ((G.c z.1 z.2 : ℝ≥0∞) * (if z.1 ∈ S then 1 else 0) +
          (G.c z.1 z.2 : ℝ≥0∞) * (if z.2 ∈ S then 1 else 0)) := tsum_le_tsum hle
      _ = ∑ x ∈ S, (G.m x : ℝ≥0∞) + ∑ x ∈ S, (G.m x : ℝ≥0∞) := by
          rw [ENNReal.tsum_add, hside1, hside2]
      _ = ENNReal.ofReal (2 * ∑ x ∈ S, (G.m x : ℝ)) := by
          rw [hmS, ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          ring
  rw [hpow p hp0, hpow 2 (by norm_num)]
  calc ∑' z : V × V, (G.c z.1 z.2 : ℝ≥0∞) * ENNReal.ofReal |u z.1 - u z.2| ^ p
      = ∑' z, X z * Y z := tsum_congr hXY
    _ ≤ (∑' z : V × V, (G.c z.1 z.2 : ℝ≥0∞) * ind z) ^ (1 / P) *
        (∑' z : V × V, (G.c z.1 z.2 : ℝ≥0∞) * ENNReal.ofReal |u z.1 - u z.2| ^ (2 : ℝ)) ^
          (1 / Q) := hhold
    _ ≤ ENNReal.ofReal (2 * ∑ x ∈ S, (G.m x : ℝ)) ^ (1 / P) *
        (∑' z : V × V, (G.c z.1 z.2 : ℝ≥0∞) * ENNReal.ofReal |u z.1 - u z.2| ^ (2 : ℝ)) ^
          (1 / Q) :=
        mul_le_mul_of_nonneg_right (ENNReal.rpow_le_rpow hind_le (one_div_pos.mpr hP0).le)
          (by positivity)
    _ = _ := by rw [h1P, h1Q]

/-- [T1] Lower bound `α_p^H ≥ 1/2` for `1 ≤ p ≤ 2` in `eq:critical-heat-bounds`. -/
theorem heat_lower_half [Nonempty V] (hconn : G.Connected) {ε : ℝ≥0} (hLB : G.DiagLB ε)
    {df dw : ℝ} (hSG : G.SubGaussian df dw) {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) {α : ℝ}
    (hα : 0 ≤ α) (hP : PropP G.m G.heatK p α) : 1 / 2 ≤ α := by
  rcases eq_or_lt_of_le hp2 with rfl | hp2'
  · exact G.heat_lower_inv_p hconn hLB hSG le_rfl hα hP
  have hp0 : 0 < p := by linarith
  have hdw0 : 0 < dw := by linarith [hSG.2.1]
  have hdf : 0 < df := hSG.1
  obtain ⟨o⟩ := ‹Nonempty V›
  obtain ⟨C, c, hC, hc, hcut⟩ := G.heat_cutoff hconn hLB hSG le_rfl G.edgeSmoothing_zero o
  set Cc := max (2 * C) 1 with hCc
  have hCc1 : 1 ≤ Cc := le_max_right _ _
  have hCCc : 2 * C ≤ Cc := le_max_left _ _
  have hB := (G.critical_comparison hconn hLB hSG hp1 hα).mp hP
  have key : dw / 2 ≤ dw * α := by
    refine G.le_of_ballAdmissible_of_cutoffs hdf (G.volGrowth_of_SG hLB hSG) hp1 hB
      (c := c * (1 / 2) ^ p) (Cc := Cc) (by positivity) (by linarith) (fun K => ?_)
    set R := max K 1 with hR
    have hR1 : 1 ≤ R := le_max_right _ _
    have hR0 : 0 < R := by linarith
    obtain ⟨h, S, hsupp, hsub, hmS, hinner, hhalf, hh0, hgrad, -⟩ := hcut R hR1
    refine ⟨R, le_max_left _ _, hR1, h, S, hsupp, ?_, ?_, ?_⟩
    · exact hmS.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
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
    · have h1 := G.gradNorm_rpow_le_holder hp1 hp2' h S hsupp
      have hmS0 : 0 ≤ ∑ x ∈ S, (G.m x : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
      have h2 : G.gradNorm p h ^ p ≤ ENNReal.ofReal ((2 * (C * R ^ df)) ^ (1 - p / 2) *
          (C * R ^ (df - dw)) ^ (p / 2)) := by
        rw [ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by linarith),
          ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by linarith)]
        refine h1.trans (mul_le_mul' (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal
          (by linarith)) (by linarith)) (ENNReal.rpow_le_rpow hgrad (by linarith)))
      have hY0 : 0 ≤ Cc * R ^ (df / p - dw / 2) := by positivity
      rw [← ENNReal.rpow_le_rpow_iff hp0, ENNReal.ofReal_rpow_of_nonneg hY0 hp0.le]
      refine h2.trans (ENNReal.ofReal_le_ofReal ?_)
      have eE : (df / p - dw / 2) * p = df * (1 - p / 2) + (df - dw) * (p / 2) := by
        field_simp
        ring
      have e1 : (2 * (C * R ^ df)) ^ (1 - p / 2) * (C * R ^ (df - dw)) ^ (p / 2) =
          ((2 * C) ^ (1 - p / 2) * C ^ (p / 2)) *
            R ^ (df * (1 - p / 2) + (df - dw) * (p / 2)) := by
        rw [← mul_assoc, Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow hC.le (by positivity), ← Real.rpow_mul hR0.le, ← Real.rpow_mul hR0.le,
          Real.rpow_add hR0]
        ring
      have e2 : (Cc * R ^ (df / p - dw / 2)) ^ p =
          Cc ^ p * R ^ (df * (1 - p / 2) + (df - dw) * (p / 2)) := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hR0.le, eE]
      rw [e1, e2]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      calc (2 * C) ^ (1 - p / 2) * C ^ (p / 2) ≤ (2 * C) ^ (1 - p / 2) * (2 * C) ^ (p / 2) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hC.le (by linarith) (by linarith))
              (by positivity)
        _ = 2 * C := by
            rw [← Real.rpow_add (by positivity)]
            norm_num
        _ ≤ Cc := hCCc
        _ ≤ Cc ^ p := by
            calc Cc = Cc ^ (1 : ℝ) := (Real.rpow_one Cc).symm
              _ ≤ Cc ^ p := Real.rpow_le_rpow_of_exponent_le hCc1 hp1
  have h2 : dw * (1 / 2) ≤ dw * α := by linarith
  exact le_of_mul_le_mul_left h2 hdw0



/-- The heat kernel critical exponent `α_p^H = inf {α ≥ 0 : P(p, α)}` (`def:critical-exponents`). -/
noncomputable def critH (p : ℝ) : ℝ := sInf {α : ℝ | 0 ≤ α ∧ PropP G.m G.heatK p α}

/-- The ball critical exponent `α_p^B`. -/
noncomputable def critB (p : ℝ) : ℝ := sInf {a : ℝ | 0 ≤ a ∧ G.BallAdmissible p a}

theorem critH_le {p α : ℝ} (hα : 0 ≤ α) (hP : PropP G.m G.heatK p α) : G.critH p ≤ α :=
  csInf_le ⟨0, fun _ ha => ha.1⟩ ⟨hα, hP⟩

theorem le_critH {p α L : ℝ} (hα : 0 ≤ α) (hP : PropP G.m G.heatK p α)
    (hlow : ∀ β : ℝ, 0 ≤ β → PropP G.m G.heatK p β → L ≤ β) : L ≤ G.critH p :=
  le_csInf ⟨α, hα, hP⟩ fun β hβ => hlow β hβ.1 hβ.2

theorem critB_le {p a : ℝ} (ha : 0 ≤ a) (hA : G.BallAdmissible p a) : G.critB p ≤ a :=
  csInf_le ⟨0, fun _ ha => ha.1⟩ ⟨ha, hA⟩

theorem le_critB {p a L : ℝ} (ha : 0 ≤ a) (hA : G.BallAdmissible p a)
    (hlow : ∀ b : ℝ, 0 ≤ b → G.BallAdmissible p b → L ≤ b) : L ≤ G.critB p :=
  le_csInf ⟨a, ha, hA⟩ fun b hb => hlow b hb.1 hb.2

theorem sigma_nonneg {p df : ℝ} (hp : 1 ≤ p) (hdf : 0 < df) : 0 ≤ sigma p df := by
  unfold sigma
  have hp0 : 0 < p := by linarith
  have : -1 < (df - 1) / p := by
    rw [lt_div_iff₀ hp0]
    linarith
  linarith

/-- [T1] `eq:critical-two-and-limit`: under (LB) and (SG_{d_f,d_w}),
`α_2^H = 1/2`, `α_2^B = d_w/2` (both attained), `α_p^H → 1/d_w` and `α_p^B → 1` as `p → ∞`. -/
theorem critical_two_and_limit [Nonempty V] (hconn : G.Connected) {ε : ℝ≥0}
    (hLB : G.DiagLB ε) {df dw : ℝ} (hSG : G.SubGaussian df dw) :
    (WeakMonotone G.m G.heatK 2 (1 / 2) ∧ G.critH 2 = 1 / 2) ∧
    (G.BallAdmissible 2 (dw / 2) ∧ G.critB 2 = dw / 2) ∧
    Filter.Tendsto G.critH Filter.atTop (nhds (1 / dw)) ∧
    Filter.Tendsto G.critB Filter.atTop (nhds 1) := by
  have hdw0 : 0 < dw := by linarith [hSG.2.1]
  have hdf : 0 < df := hSG.1
  have hWM2 : WeakMonotone G.m G.heatK 2 (1 / 2) := by
    have h := G.thmA_weakMonotone (by norm_num : (1 : ℝ) ≤ 2) hLB
      (fun h => absurd h (lt_irrefl 2))
    rwa [min_self] at h
  have hlow2 : ∀ β : ℝ, 0 ≤ β → PropP G.m G.heatK 2 β → 1 / 2 ≤ β := fun β hβ hP =>
    G.heat_lower_half hconn hLB hSG (by norm_num) le_rfl hβ hP
  have hB2 : G.BallAdmissible 2 (dw / 2) := by
    have h := (G.critical_comparison hconn hLB hSG (by norm_num : (1 : ℝ) ≤ 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2)).mp hWM2.propP
    rwa [show dw * (1 / 2) = dw / 2 by ring] at h
  have hlowB : ∀ p : ℝ, 1 ≤ p → ∀ L : ℝ, (∀ β : ℝ, 0 ≤ β → PropP G.m G.heatK p β → L ≤ β) →
      ∀ b : ℝ, 0 ≤ b → G.BallAdmissible p b → dw * L ≤ b := by
    intro p hp L hL b hb hA
    have hA' : G.BallAdmissible p (dw * (b / dw)) := by rwa [mul_div_cancel₀ _ hdw0.ne']
    have h := hL (b / dw) (div_nonneg hb hdw0.le)
      ((G.critical_comparison hconn hLB hSG hp (div_nonneg hb hdw0.le)).mpr hA')
    rw [le_div_iff₀ hdw0] at h
    linarith
  -- admissibility at `σ_p/d_w` and `σ_p`
  have hσH : ∀ p : ℝ, 1 ≤ p → PropP G.m G.heatK p (sigma p df / dw) := fun p hp =>
    (G.heat_weakMonotone_sigma hconn hLB hSG hp).propP
  have hσB : ∀ p : ℝ, 1 ≤ p → G.BallAdmissible p (sigma p df) := by
    intro p hp
    have h := (G.critical_comparison hconn hLB hSG hp
      (div_nonneg (sigma_nonneg hp hdf) hdw0.le)).mp (hσH p hp)
    rwa [mul_div_cancel₀ _ hdw0.ne'] at h
  have hsig : Filter.Tendsto (fun p : ℝ => sigma p df) Filter.atTop (nhds 1) := by
    have h1 : Filter.Tendsto (fun p : ℝ => (df - 1) / p) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop Filter.tendsto_id
    have h2 := h1.const_add 1
    simp only [add_zero] at h2
    exact h2
  refine ⟨⟨hWM2, le_antisymm (G.critH_le (by norm_num) hWM2.propP)
      (G.le_critH (by norm_num) hWM2.propP hlow2)⟩,
    ⟨hB2, le_antisymm (G.critB_le (by positivity) hB2)
      (by
        have h := G.le_critB (by positivity) hB2 (hlowB 2 (by norm_num) (1 / 2) hlow2)
        rwa [show dw * (1 / 2) = dw / 2 by ring] at h)⟩, ?_, ?_⟩
  · have hup : Filter.Tendsto (fun p : ℝ => sigma p df / dw) Filter.atTop (nhds (1 / dw)) :=
      hsig.div_const dw
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with p hp
      exact G.le_critH (div_nonneg (sigma_nonneg hp hdf) hdw0.le) (hσH p hp)
        (fun β hβ hP => G.inv_dw_le_of_propP hconn hLB hSG hp hβ hP)
    · filter_upwards [Filter.eventually_ge_atTop 1] with p hp
      exact G.critH_le (div_nonneg (sigma_nonneg hp hdf) hdw0.le) (hσH p hp)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsig ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with p hp
      exact G.le_critB (sigma_nonneg hp hdf) (hσB p hp)
        (fun b _ hA => G.one_le_of_ballAdmissible hconn hdf (G.volGrowth_of_SG hLB hSG) hp hA)
    · filter_upwards [Filter.eventually_ge_atTop 1] with p hp
      exact G.critB_le (sigma_nonneg hp hdf) (hσB p hp)


end WeightedGraph



/-! ## `prop:critical-p-comparison`: `P(p,α) ⇒ P(q, pα/q)` and `(WM_{p,α}) ⇒ (WM_{q,pα/q})`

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
  refine ne_of_lt (lt_of_le_of_lt (ENNReal.tsum_le_tsum fun x => ?_)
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
(proof of `prop:critical-p-comparison`): if `L 𝒩_{p,j}^p ≤ K 𝒩_{p,l}^p` on `ℓ^p`, then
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
            (Measurable.ennreal_tsum fun y => (hmeas x y).mul_const _).aemeasurable)]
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
    simp_rw [e, ENNReal.tsum_add, ENNReal.tsum_mul_left]
    rw [mul_add]
  have hsplit2 : ∀ n t, Nfun m k p n (u t) ^ p + Nfun m k p n (v t) ^ p ≤ 2 * Φ n t := by
    intro n t
    rw [Nfun_rpow_eq' m k hp0, Nfun_rpow_eq' m k hp0, ← ENNReal.tsum_add]
    simp only [hΦ]
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun x => ?_
    rw [← ENNReal.tsum_add, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun y => ?_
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
      exact ENNReal.tsum_le_tsum fun x => ENNReal.tsum_le_tsum fun y =>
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

/-- [T2] `prop:critical-p-comparison`, `eq:P-p-comparison`: `P(p,α) ⇒ P(q, pα/q)` for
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

/-- [T2] `prop:critical-p-comparison`, `eq:WM-p-comparison`: `(WM_{p,α}) ⇒ (WM_{q,pα/q})` for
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

/-! ## Tensor products (`prop:tensor-product`) [T1]

`G ⊗ H` on `V × W` with conductances `c((x,x'),(y,y')) = c(x,y) c'(x',y')`, so that
`m = m ⊗ m'`, `π = π ⊗ π'` and `π_n = π_n ⊗ π'_n`; under (LB) its graph distance is the maximum
of the coordinate distances. The `N`-fold power `G^{⊗N}` is obtained by iteration. -/

namespace WeightedGraph

section Tensor

variable {V W : Type} [DecidableEq V] [DecidableEq W] (G : WeightedGraph V) (H : WeightedGraph W)

theorem sum_product_mul (x : V × W) (f : V → V → ℝ≥0) (g : W → W → ℝ≥0) :
    ∑ y ∈ G.nbr x.1 ×ˢ H.nbr x.2, f x.1 y.1 * g x.2 y.2 =
      (∑ a ∈ G.nbr x.1, f x.1 a) * (∑ b ∈ H.nbr x.2, g x.2 b) := by
  rw [Finset.sum_mul_sum, Finset.sum_product]

/-- The tensor product `G ⊗ H`. -/
def tensor : WeightedGraph (V × W) where
  c x y := G.c x.1 y.1 * H.c x.2 y.2
  symm x y := by rw [G.symm, H.symm]
  nbr x := G.nbr x.1 ×ˢ H.nbr x.2
  c_eq_zero x y hy := by
    rw [Finset.mem_product, not_and_or] at hy
    rcases hy with h | h
    · rw [G.c_eq_zero _ _ h, zero_mul]
    · rw [H.c_eq_zero _ _ h, mul_zero]
  mass_pos x := by
    rw [G.sum_product_mul H x G.c H.c]
    exact mul_pos (G.mass_pos x.1) (H.mass_pos x.2)

theorem tensor_c (x y : V × W) : (G.tensor H).c x y = G.c x.1 y.1 * H.c x.2 y.2 := rfl

theorem tensor_m (x : V × W) : (G.tensor H).m x = G.m x.1 * H.m x.2 := by
  show ∑ y ∈ G.nbr x.1 ×ˢ H.nbr x.2, G.c x.1 y.1 * H.c x.2 y.2 = _
  rw [G.sum_product_mul H x G.c H.c]
  rfl

theorem tensor_trans (x y : V × W) :
    (G.tensor H).trans x y = G.trans x.1 y.1 * H.trans x.2 y.2 := by
  unfold trans
  rw [tensor_m]
  exact mul_div_mul_comm _ _ _ _

theorem tensor_transN (n : ℕ) : ∀ x y : V × W,
    (G.tensor H).transN n x y = G.transN n x.1 y.1 * H.transN n x.2 y.2 := by
  induction n with
  | zero =>
    intro x y
    simp only [transN]
    by_cases h1 : x.1 = y.1 <;> by_cases h2 : x.2 = y.2 <;> simp [h1, h2, Prod.ext_iff]
  | succ n ih =>
    intro x y
    simp only [transN]
    rw [Finset.sum_mul_sum]
    show ∑ z ∈ G.nbr x.1 ×ˢ H.nbr x.2, (G.tensor H).trans x z * (G.tensor H).transN n z y = _
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [tensor_trans, ih]
    ring

theorem tensor_heatKernel (n : ℕ) (x y : V × W) :
    (G.tensor H).heatKernel n x y = G.heatKernel n x.1 y.1 * H.heatKernel n x.2 y.2 := by
  unfold heatKernel
  rw [tensor_transN, tensor_m]
  exact mul_div_mul_comm _ _ _ _

theorem tensor_DiagLB {ε ε' : ℝ≥0} (hG : G.DiagLB ε) (hH : H.DiagLB ε') :
    (G.tensor H).DiagLB (ε * ε') :=
  ⟨mul_pos hG.1 hH.1, fun x => by
    rw [tensor_trans]
    exact mul_le_mul' (hG.2 x.1) (hH.2 x.2)⟩

end Tensor

section TensorDist

variable {V : Type} [DecidableEq V] (G : WeightedGraph V)

theorem c_self_ne_zero {ε : ℝ≥0} (hLB : G.DiagLB ε) (x : V) : G.c x x ≠ 0 := by
  intro h
  have h1 := hLB.2 x
  rw [trans, h, zero_div] at h1
  exact absurd h1 (not_le.mpr hLB.1)

theorem exists_step (hconn : G.Connected) {ε : ℝ≥0} (hLB : G.DiagLB ε) {a b : V} {k : ℕ}
    (h : G.dist a b ≤ k + 1) : ∃ a₁, G.c a a₁ ≠ 0 ∧ G.dist a₁ b ≤ k := by
  by_cases hab : a = b
  · subst hab
    exact ⟨a, G.c_self_ne_zero hLB a, by rw [G.dist_self']; exact Nat.zero_le _⟩
  obtain ⟨p, hp⟩ := SimpleGraph.Connected.exists_walk_length_eq_dist hconn a b
  cases p with
  | nil => exact absurd rfl hab
  | cons hadj q =>
    refine ⟨_, hadj.2, ?_⟩
    have h1 : G.dist _ b ≤ q.length := SimpleGraph.dist_le q
    rw [SimpleGraph.Walk.length_cons] at hp
    have h2 : q.length + 1 = G.dist a b := hp
    omega

end TensorDist

section TensorDist2

variable {V W : Type} [DecidableEq V] [DecidableEq W] (G : WeightedGraph V) (H : WeightedGraph W)

theorem tensor_walk (hG : G.Connected) (hH : H.Connected) {ε ε' : ℝ≥0} (hLG : G.DiagLB ε)
    (hLH : H.DiagLB ε') (k : ℕ) : ∀ (a b : V) (a' b' : W), G.dist a b ≤ k → H.dist a' b' ≤ k →
      ∃ w : (G.tensor H).toSimpleGraph.Walk (a, a') (b, b'), w.length ≤ k := by
  induction k with
  | zero =>
    intro a b a' b' h1 h2
    have e1 : a = b := (SimpleGraph.Connected.preconnected hG a b).dist_eq_zero_iff.mp
      (by have : G.dist a b = 0 := by omega
          exact this)
    have e2 : a' = b' := (SimpleGraph.Connected.preconnected hH a' b').dist_eq_zero_iff.mp
      (by have : H.dist a' b' = 0 := by omega
          exact this)
    subst e1
    subst e2
    exact ⟨SimpleGraph.Walk.nil, le_refl _⟩
  | succ k ih =>
    intro a b a' b' h1 h2
    obtain ⟨a₁, ha₁, hd1⟩ := G.exists_step hG hLG h1
    obtain ⟨a₁', ha₁', hd2⟩ := H.exists_step hH hLH h2
    obtain ⟨w, hw⟩ := ih a₁ b a₁' b' hd1 hd2
    by_cases he : (a, a') = (a₁, a₁')
    · simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨w, by omega⟩
    · have hadj : (G.tensor H).toSimpleGraph.Adj (a, a') (a₁, a₁') := ⟨he, mul_ne_zero ha₁ ha₁'⟩
      exact ⟨SimpleGraph.Walk.cons hadj w, by rw [SimpleGraph.Walk.length_cons]; omega⟩

theorem tensor_connected (hG : G.Connected) (hH : H.Connected) {ε ε' : ℝ≥0}
    (hLG : G.DiagLB ε) (hLH : H.DiagLB ε') : (G.tensor H).Connected := by
  haveI : Nonempty V := SimpleGraph.Connected.nonempty hG
  haveI : Nonempty W := SimpleGraph.Connected.nonempty hH
  show (G.tensor H).toSimpleGraph.Connected
  refine SimpleGraph.Connected.mk (fun x y => ?_)
  obtain ⟨w, -⟩ := G.tensor_walk H hG hH hLG hLH (max (G.dist x.1 y.1) (H.dist x.2 y.2))
    x.1 y.1 x.2 y.2 (le_max_left _ _) (le_max_right _ _)
  exact w.reachable

theorem tensor_dist_le (hG : G.Connected) (hH : H.Connected) {ε ε' : ℝ≥0}
    (hLG : G.DiagLB ε) (hLH : H.DiagLB ε') (x y : V × W) :
    (G.tensor H).dist x y ≤ max (G.dist x.1 y.1) (H.dist x.2 y.2) := by
  obtain ⟨w, hw⟩ := G.tensor_walk H hG hH hLG hLH (max (G.dist x.1 y.1) (H.dist x.2 y.2))
    x.1 y.1 x.2 y.2 (le_max_left _ _) (le_max_right _ _)
  exact (SimpleGraph.dist_le w).trans hw

theorem walk_tensor_proj (hG : G.Connected) (hH : H.Connected) {u v : V × W}
    (w : (G.tensor H).toSimpleGraph.Walk u v) :
    G.dist u.1 v.1 ≤ w.length ∧ H.dist u.2 v.2 ≤ w.length := by
  induction w with
  | nil => simp [dist_self']
  | @cons u v' v hadj w ih =>
    have hc : G.c u.1 v'.1 * H.c u.2 v'.2 ≠ 0 := hadj.2
    have h1 := G.dist_le_one_of_c_ne_zero (left_ne_zero_of_mul hc)
    have h2 := H.dist_le_one_of_c_ne_zero (right_ne_zero_of_mul hc)
    have t1 := G.dist_triangle hG u.1 v'.1 v.1
    have t2 := H.dist_triangle hH u.2 v'.2 v.2
    rw [SimpleGraph.Walk.length_cons]
    constructor <;> omega

/-- Under (LB), the distance of `G ⊗ H` is the maximum of the coordinate distances
(`eq:product-distance-balls`). -/
theorem tensor_dist (hG : G.Connected) (hH : H.Connected) {ε ε' : ℝ≥0}
    (hLG : G.DiagLB ε) (hLH : H.DiagLB ε') (x y : V × W) :
    (G.tensor H).dist x y = max (G.dist x.1 y.1) (H.dist x.2 y.2) := by
  refine le_antisymm (G.tensor_dist_le H hG hH hLG hLH x y) ?_
  obtain ⟨w, hw⟩ := SimpleGraph.Connected.exists_walk_length_eq_dist
    (G.tensor_connected H hG hH hLG hLH) x y
  have h := G.walk_tensor_proj H hG hH w
  have hw' : w.length = (G.tensor H).dist x y := hw
  exact max_le (hw' ▸ h.1) (hw' ▸ h.2)

end TensorDist2

section TensorSG

theorem sg_upper_combine {a₁ b₁ a₂ b₂ N1 N2 X1 X2 XN P1 P2 : ℝ} (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁)
    (ha₂ : 0 ≤ a₂) (hb₂ : 0 ≤ b₂) (hN1 : 0 ≤ N1) (hN2 : 0 ≤ N2) (hX1 : 0 ≤ X1) (hX2 : 0 ≤ X2)
    (hXN : XN = X1 ∨ XN = X2) (hP1 : 0 ≤ P1) (hP2 : 0 ≤ P2)
    (u1 : P1 ≤ a₁ * N1 * Real.exp (-a₂ * X1)) (u2 : P2 ≤ b₁ * N2 * Real.exp (-b₂ * X2)) :
    P1 * P2 ≤ a₁ * b₁ * (N1 * N2) * Real.exp (-min a₂ b₂ * XN) := by
  have hE : Real.exp (-a₂ * X1) * Real.exp (-b₂ * X2) ≤ Real.exp (-min a₂ b₂ * XN) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have m1 := mul_le_mul_of_nonneg_right (min_le_left a₂ b₂) hX1
    have m2 := mul_le_mul_of_nonneg_right (min_le_right a₂ b₂) hX2
    have m3 : 0 ≤ min a₂ b₂ * X1 := mul_nonneg (le_min ha₂ hb₂) hX1
    have m4 : 0 ≤ min a₂ b₂ * X2 := mul_nonneg (le_min ha₂ hb₂) hX2
    rcases hXN with h | h <;> rw [h] <;> nlinarith
  calc P1 * P2 ≤ (a₁ * N1 * Real.exp (-a₂ * X1)) * (b₁ * N2 * Real.exp (-b₂ * X2)) :=
        mul_le_mul u1 u2 hP2 (by positivity)
    _ = a₁ * b₁ * (N1 * N2) * (Real.exp (-a₂ * X1) * Real.exp (-b₂ * X2)) := by ring
    _ ≤ a₁ * b₁ * (N1 * N2) * Real.exp (-min a₂ b₂ * XN) :=
        mul_le_mul_of_nonneg_left hE (by positivity)

theorem sg_lower_combine {e e' a₃ b₃ a₄ b₄ N1 N2 X1 X2 XN S1 S2 T1 T2 : ℝ} (he : 0 ≤ e)
    (he' : 0 ≤ e') (ha₃ : 0 ≤ a₃) (hb₃ : 0 ≤ b₃) (ha₄ : 0 ≤ a₄) (hb₄ : 0 ≤ b₄) (hN1 : 0 ≤ N1)
    (hN2 : 0 ≤ N2) (hX1 : X1 ≤ XN) (hX2 : X2 ≤ XN)
    (l1 : a₃ * N1 * Real.exp (-a₄ * X1) ≤ S1) (l2 : b₃ * N2 * Real.exp (-b₄ * X2) ≤ S2)
    (s1 : e * S1 ≤ T1) (s2 : e' * S2 ≤ T2) :
    e * e' * (a₃ * b₃) * (N1 * N2) * Real.exp (-(a₄ + b₄) * XN) ≤ T1 * T2 := by
  have hE : Real.exp (-(a₄ + b₄) * XN) ≤ Real.exp (-a₄ * X1) * Real.exp (-b₄ * X2) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hX1 ha₄, mul_le_mul_of_nonneg_left hX2 hb₄]
  have hS1 : 0 ≤ S1 := le_trans (by positivity) l1
  have hS2 : 0 ≤ S2 := le_trans (by positivity) l2
  calc e * e' * (a₃ * b₃) * (N1 * N2) * Real.exp (-(a₄ + b₄) * XN)
      ≤ e * e' * (a₃ * b₃) * (N1 * N2) * (Real.exp (-a₄ * X1) * Real.exp (-b₄ * X2)) :=
        mul_le_mul_of_nonneg_left hE (by positivity)
    _ = (e * (a₃ * N1 * Real.exp (-a₄ * X1))) * (e' * (b₃ * N2 * Real.exp (-b₄ * X2))) := by
        ring
    _ ≤ (e * S1) * (e' * S2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left l1 he) (mul_le_mul_of_nonneg_left l2 he')
          (by positivity) (by positivity)
    _ ≤ T1 * T2 := mul_le_mul s1 s2 (by positivity) (le_trans (by positivity) s1)

variable {V W : Type} [DecidableEq V] [DecidableEq W] (G : WeightedGraph V) (H : WeightedGraph W)

theorem heatKernel_succ_ge_avg {ε : ℝ≥0} (hLB : G.DiagLB ε) (n : ℕ) (x y : V) :
    (ε : ℝ) / (1 + ε) * ((G.heatKernel n x y : ℝ) + G.heatKernel (n + 1) x y) ≤
      G.heatKernel (n + 1) x y := by
  have h := G.heatKernel_succ_ge hLB n x y
  have h' : (ε : ℝ) * G.heatKernel n x y ≤ G.heatKernel (n + 1) x y := by exact_mod_cast h
  have hε : (0 : ℝ) ≤ ε := ε.2
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

/-- [T1] `prop:tensor-product`, sub-Gaussian part: (SG_{d_f,d_w}) and (SG_{d_f',d_w}) for
connected factors with (LB) give (SG_{d_f+d_f',d_w}) for `G ⊗ H`. -/
theorem tensor_SG (hG : G.Connected) (hH : H.Connected) {ε ε' : ℝ≥0} (hLG : G.DiagLB ε)
    (hLH : H.DiagLB ε') {df₁ df₂ dw : ℝ} (h1 : G.SubGaussian df₁ dw)
    (h2 : H.SubGaussian df₂ dw) : (G.tensor H).SubGaussian (df₁ + df₂) dw := by
  obtain ⟨hdf1, hdw, a₁, a₂, a₃, a₄, ha₁, ha₂, ha₃, ha₄, up1, low1⟩ := h1
  obtain ⟨hdf2, -, b₁, b₂, b₃, b₄, hb₁, hb₂, hb₃, hb₄, up2, low2⟩ := h2
  have hγ0 : 0 ≤ dw / (dw - 1) := div_nonneg (by linarith) (by linarith)
  have hk : ∀ (n : ℕ) (x y : V × W), ((G.tensor H).heatKernel n x y : ℝ) =
      (G.heatKernel n x.1 y.1 : ℝ) * H.heatKernel n x.2 y.2 := fun n x y => by
    rw [tensor_heatKernel]
    push_cast
    ring
  have hpow : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ^ (-((df₁ + df₂) / dw)) =
      (n : ℝ) ^ (-(df₁ / dw)) * (n : ℝ) ^ (-(df₂ / dw)) := fun n hn => by
    rw [← Real.rpow_add (Nat.cast_pos.mpr (by omega))]
    congr 1
    ring
  have hX : ∀ (n : ℕ) (d e : ℕ), d ≤ e → ((d : ℝ) / (n : ℝ) ^ (1 / dw)) ^ (dw / (dw - 1)) ≤
      ((e : ℝ) / (n : ℝ) ^ (1 / dw)) ^ (dw / (dw - 1)) := fun n d e hde =>
    Real.rpow_le_rpow (by positivity)
      (div_le_div_of_nonneg_right (by exact_mod_cast hde) (by positivity)) hγ0
  refine ⟨by linarith, hdw, a₁ * b₁, min a₂ b₂, (ε : ℝ) / (1 + ε) * ((ε' : ℝ) / (1 + ε')) *
    (a₃ * b₃), a₄ + b₄, by positivity, lt_min ha₂ hb₂, ?_, by linarith, ?_, ?_⟩
  · have hε : (0 : ℝ) < ε := by exact_mod_cast hLG.1
    have hε' : (0 : ℝ) < ε' := by exact_mod_cast hLH.1
    exact mul_pos (mul_pos (div_pos hε (by linarith)) (div_pos hε' (by linarith)))
      (mul_pos ha₃ hb₃)
  · intro n hn x y
    rw [hk n x y, G.tensor_dist H hG hH hLG hLH x y, hpow n hn]
    refine sg_upper_combine ha₁.le hb₁.le ha₂.le hb₂.le (by positivity) (by positivity)
      (by positivity) (by positivity) ?_ (by positivity) (by positivity)
      (up1 n hn x.1 y.1) (up2 n hn x.2 y.2)
    rcases max_choice (G.dist x.1 y.1) (H.dist x.2 y.2) with h | h
    · left; rw [h]
    · right; rw [h]
  · intro n hn x y hdn
    rw [G.tensor_dist H hG hH hLG hLH x y] at hdn
    rw [G.tensor_dist H hG hH hLG hLH x y, hpow n hn]
    have hd1 : G.dist x.1 y.1 ≤ n := le_trans (le_max_left _ _) hdn
    have hd2 : H.dist x.2 y.2 ≤ n := le_trans (le_max_right _ _) hdn
    have h3 := sg_lower_combine (by positivity) (by positivity) ha₃.le hb₃.le ha₄.le hb₄.le
      (by positivity) (by positivity)
      (hX n _ _ (le_max_left (G.dist x.1 y.1) (H.dist x.2 y.2)))
      (hX n _ _ (le_max_right (G.dist x.1 y.1) (H.dist x.2 y.2)))
      (low1 n hn x.1 y.1 hd1) (low2 n hn x.2 y.2 hd2)
      (G.heatKernel_succ_ge_avg hLG n x.1 y.1)
      (H.heatKernel_succ_ge_avg hLH n x.2 y.2)
    refine h3.trans ?_
    rw [hk n x y, hk (n + 1) x y]
    have : (0 : ℝ) ≤ (G.heatKernel n x.1 y.1 : ℝ) * H.heatKernel n x.2 y.2 := by positivity
    linarith

end TensorSG

section TensorBE

theorem sum_eq_of_support {α : Type*} [DecidableEq α] (s t : Finset α) (f : α → ℝ)
    (hs : ∀ x ∉ s, f x = 0) (ht : ∀ x ∉ t, f x = 0) : ∑ x ∈ s, f x = ∑ x ∈ t, f x :=
  (Finset.sum_subset Finset.subset_union_left (fun x _ hx => hs x hx)).trans
    (Finset.sum_subset Finset.subset_union_right (fun x _ hx => ht x hx)).symm

variable {V W : Type} [DecidableEq V] [DecidableEq W] (G : WeightedGraph V) (H : WeightedGraph W)

theorem tensor_Pn_sum (k : ℕ) (F : V × W → ℝ) (a : V) (b : W) :
    (G.tensor H).Pn k F (a, b) = ∑ a' ∈ G.reach k a, ∑ b' ∈ H.reach k b,
      (G.transN k a a' : ℝ) * H.transN k b b' * F (a', b') := by
  rw [Pn_eq_sum, sum_eq_of_support _ (G.reach k a ×ˢ H.reach k b)]
  · rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => ?_
    rw [tensor_transN]
    push_cast
    ring
  · intro y hy
    rw [(G.tensor H).transN_eq_zero_of_not_mem_reach k _ y hy]
    simp
  · intro y hy
    rw [Finset.mem_product, not_and_or] at hy
    rw [tensor_transN]
    rcases hy with h | h
    · rw [G.transN_eq_zero_of_not_mem_reach k a y.1 h]
      simp
    · rw [H.transN_eq_zero_of_not_mem_reach k b y.2 h]
      simp

theorem tensor_Pn_fst (k : ℕ) (F : V × W → ℝ) (a : V) (b : W) :
    (G.tensor H).Pn k F (a, b) =
      ∑ b' ∈ H.reach k b, (H.transN k b b' : ℝ) * G.Pn k (fun a' => F (a', b')) a := by
  rw [tensor_Pn_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b' _ => ?_
  rw [G.Pn_eq_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a' _ => by ring

theorem tensor_Pn_snd (k : ℕ) (F : V × W → ℝ) (a : V) (b : W) :
    (G.tensor H).Pn k F (a, b) =
      ∑ a' ∈ G.reach k a, (G.transN k a a' : ℝ) * H.Pn k (fun b' => F (a', b')) b := by
  rw [tensor_Pn_sum]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [H.Pn_eq_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b' _ => by ring

theorem abs_sum_transN_sub_le {U : Type} [DecidableEq U] (K : WeightedGraph U) (k : ℕ) (u : U)
    (A B : U → ℝ) (L : ℝ) (h : ∀ z, |A z - B z| ≤ L) :
    |∑ z ∈ K.reach k u, (K.transN k u z : ℝ) * A z -
      ∑ z ∈ K.reach k u, (K.transN k u z : ℝ) * B z| ≤ L := by
  rw [← Finset.sum_sub_distrib]
  calc |∑ z ∈ K.reach k u, ((K.transN k u z : ℝ) * A z - (K.transN k u z : ℝ) * B z)|
      ≤ ∑ z ∈ K.reach k u, |(K.transN k u z : ℝ) * A z - (K.transN k u z : ℝ) * B z| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ z ∈ K.reach k u, (K.transN k u z : ℝ) * L := Finset.sum_le_sum fun z _ => by
        rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (h z) (by positivity)
    _ = L := by rw [← Finset.sum_mul, K.sum_reach_transN, one_mul]

/-- [T1] `prop:tensor-product`, regularity part: (wBE(κ)) for both connected factors with (LB)
gives (wBE(κ)) for `G ⊗ H` (change one coordinate at a time). -/
theorem tensor_wBE (hG : G.Connected) (hH : H.Connected) {ε ε' : ℝ≥0} (hLG : G.DiagLB ε)
    (hLH : H.DiagLB ε') {dw κ : ℝ} (hκ : 0 ≤ κ) (h1 : G.WeakBE dw κ) (h2 : H.WeakBE dw κ) :
    (G.tensor H).WeakBE dw κ := by
  obtain ⟨C1, hC1⟩ := h1
  obtain ⟨C2, hC2⟩ := h2
  refine ⟨max C1 0 + max C2 0, fun F M hM n hn x y => ?_⟩
  obtain ⟨x1, x2⟩ := x
  obtain ⟨y1, y2⟩ := y
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM (x1, x2))
  have hmono : ∀ d e : ℕ, d ≤ e → min 1 (((d : ℝ) / (n : ℝ) ^ (1 / dw)) ^ κ) ≤
      min 1 (((e : ℝ) / (n : ℝ) ^ (1 / dw)) ^ κ) := fun d e h =>
    min_le_min le_rfl (Real.rpow_le_rpow (by positivity)
      (div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)) hκ)
  have hA : |(G.tensor H).Pn n F (x1, x2) - (G.tensor H).Pn n F (y1, x2)| ≤
      C1 * min 1 (((G.dist x1 y1 : ℝ) / (n : ℝ) ^ (1 / dw)) ^ κ) * M := by
    rw [tensor_Pn_fst, tensor_Pn_fst]
    exact H.abs_sum_transN_sub_le n x2 _ _ _ fun b' =>
      hC1 (fun a' => F (a', b')) M (fun a' => hM _) n hn x1 y1
  have hB : |(G.tensor H).Pn n F (y1, x2) - (G.tensor H).Pn n F (y1, y2)| ≤
      C2 * min 1 (((H.dist x2 y2 : ℝ) / (n : ℝ) ^ (1 / dw)) ^ κ) * M := by
    rw [tensor_Pn_snd, tensor_Pn_snd]
    exact G.abs_sum_transN_sub_le n y1 _ _ _ fun a' =>
      hC2 (fun b' => F (a', b')) M (fun b' => hM _) n hn x2 y2
  rw [G.tensor_dist H hG hH hLG hLH]
  simp only
  set mN := min 1 ((((max (G.dist x1 y1) (H.dist x2 y2) : ℕ) : ℝ) / (n : ℝ) ^ (1 / dw)) ^ κ)
    with hmN
  have hm1 := hmono _ _ (le_max_left (G.dist x1 y1) (H.dist x2 y2))
  have hm2 := hmono _ _ (le_max_right (G.dist x1 y1) (H.dist x2 y2))
  have hm10 : 0 ≤ min 1 (((G.dist x1 y1 : ℝ) / (n : ℝ) ^ (1 / dw)) ^ κ) :=
    le_min zero_le_one (by positivity)
  have hm20 : 0 ≤ min 1 (((H.dist x2 y2 : ℝ) / (n : ℝ) ^ (1 / dw)) ^ κ) :=
    le_min zero_le_one (by positivity)
  have hb1 : C1 * min 1 (((G.dist x1 y1 : ℝ) / (n : ℝ) ^ (1 / dw)) ^ κ) * M ≤
      max C1 0 * mN * M := by
    apply mul_le_mul_of_nonneg_right _ hM0
    calc C1 * min 1 (((G.dist x1 y1 : ℝ) / (n : ℝ) ^ (1 / dw)) ^ κ)
        ≤ max C1 0 * min 1 (((G.dist x1 y1 : ℝ) / (n : ℝ) ^ (1 / dw)) ^ κ) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hm10
      _ ≤ max C1 0 * mN := mul_le_mul_of_nonneg_left hm1 (le_max_right _ _)
  have hb2 : C2 * min 1 (((H.dist x2 y2 : ℝ) / (n : ℝ) ^ (1 / dw)) ^ κ) * M ≤
      max C2 0 * mN * M := by
    apply mul_le_mul_of_nonneg_right _ hM0
    calc C2 * min 1 (((H.dist x2 y2 : ℝ) / (n : ℝ) ^ (1 / dw)) ^ κ)
        ≤ max C2 0 * min 1 (((H.dist x2 y2 : ℝ) / (n : ℝ) ^ (1 / dw)) ^ κ) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hm20
      _ ≤ max C2 0 * mN := mul_le_mul_of_nonneg_left hm2 (le_max_right _ _)
  calc |(G.tensor H).Pn n F (x1, x2) - (G.tensor H).Pn n F (y1, y2)|
      ≤ |(G.tensor H).Pn n F (x1, x2) - (G.tensor H).Pn n F (y1, x2)| +
        |(G.tensor H).Pn n F (y1, x2) - (G.tensor H).Pn n F (y1, y2)| := abs_sub_le _ _ _
    _ ≤ max C1 0 * mN * M + max C2 0 * mN * M := add_le_add (hA.trans hb1) (hB.trans hb2)
    _ = (max C1 0 + max C2 0) * mN * M := by ring

/-- [T1] `prop:tensor-product` for two factors: if `G`, `H` are connected with (LB),
(SG_{d_f,d_w}), (SG_{d_f',d_w}) and (wBE(κ)), then `G ⊗ H` is connected with (LB),
(V_{d_f+d_f'}), (SG_{d_f+d_f',d_w}) and (wBE(κ)). Iterating gives `G^{⊗N}` with `N d_f`. -/
theorem tensor_product (hG : G.Connected) (hH : H.Connected) {ε ε' : ℝ≥0} (hLG : G.DiagLB ε)
    (hLH : H.DiagLB ε') {df₁ df₂ dw κ : ℝ} (hSG1 : G.SubGaussian df₁ dw)
    (hSG2 : H.SubGaussian df₂ dw) (hκ : 0 ≤ κ) (hw1 : G.WeakBE dw κ) (hw2 : H.WeakBE dw κ) :
    (G.tensor H).Connected ∧ (G.tensor H).DiagLB (ε * ε') ∧
      (G.tensor H).VolGrowth (df₁ + df₂) ∧ (G.tensor H).SubGaussian (df₁ + df₂) dw ∧
      (G.tensor H).WeakBE dw κ := by
  have hSG := G.tensor_SG H hG hH hLG hLH hSG1 hSG2
  have hLB := G.tensor_DiagLB H hLG hLH
  exact ⟨G.tensor_connected H hG hH hLG hLH, hLB, (G.tensor H).volGrowth_of_SG hLB hSG, hSG,
    G.tensor_wBE H hG hH hLG hLH hκ hw1 hw2⟩

end TensorBE

section TensorIneq

/-- [T2] Sobolev inequality from (wBE(κ)) (Theorem B + `cor:abstract-GN-specializations` (i)):
under (LB), (SG_{D,d_w}) and (wBE(κ)), `0 < κ < d_w`, for `1 ≤ p ≤ 2` with
`d_w + (p-2)κ < D`, `‖f‖_q ≤ C ‖∇_p f‖_p` with `q = pD/(D - d_w - (p-2)κ)`. -/
theorem sobolev_heat_wBE {V : Type} [DecidableEq V] (G : WeightedGraph V) (hconn : G.Connected)
    {ε : ℝ≥0} (hLB : G.DiagLB ε) {D dw κ : ℝ} (hSG : G.SubGaussian D dw) (hκ0 : 0 < κ)
    (hκ : κ < dw) (hwBE : G.WeakBE dw κ) {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2)
    (hRT : 1 < p → RieszThorinHyp) (hdim : dw + (p - 2) * κ < D) :
    ∃ C : ℝ≥0, ∀ f : V → ℝ, MemEllp G.m p f →
      ellpNorm G.m (p * D / (D - dw - (p - 2) * κ)) f ≤ C * G.gradNorm p f := by
  have hdw : 2 ≤ dw := hSG.2.1
  have hdw0 : 0 < dw := by linarith
  have hp0 : 0 < p := by linarith
  have hW := G.heat_weakMonotone_beta hconn hLB hSG hdw hκ0 hκ hwBE hp1 hp2 hRT
  have hpβ : p * beta p κ dw = (dw + (p - 2) * κ) / dw := by
    unfold beta
    field_simp
    try ring
  have hβ0 : 0 < beta p κ dw := by
    have : 0 < p * beta p κ dw := by
      rw [hpβ]
      apply div_pos _ hdw0
      nlinarith
    exact pos_of_mul_pos_right this hp0.le
  have hpα : p * beta p κ dw < D / dw := by
    rw [hpβ]
    exact div_lt_div_of_pos_right hdim hdw0
  obtain ⟨C, hC⟩ := G.sobolev_heat_p hLB hSG hp1 hβ0 hpα hW.propP
  have hden : 0 < D - dw - (p - 2) * κ := by linarith
  have e : p * (D / dw) / (D / dw - p * beta p κ dw) = p * D / (D - dw - (p - 2) * κ) := by
    rw [hpβ, div_sub_div_same, show D - (dw + (p - 2) * κ) = D - dw - (p - 2) * κ by ring]
    field_simp
  rw [e] at hC
  exact ⟨C, hC⟩

variable {V W : Type} [DecidableEq V] [DecidableEq W] (G : WeightedGraph V) (H : WeightedGraph W)

/-- [T2] `cor:strongly-recurrent-products`, `eq:strongly-recurrent-product-Sobolev`, for two
factors: `‖F‖_q ≤ C ‖∇_p^{(2)} F‖_p` on `G ⊗ H` with `q = pD/(D - d_w - (p-2)κ)`,
`D = d_f + d_f'`. (For `G ⊗ G` with `κ = d_w - d_f` this is `q_{p,2}`.) -/
theorem sobolev_tensor (hG : G.Connected) (hH : H.Connected) {ε ε' : ℝ≥0}
    (hLG : G.DiagLB ε) (hLH : H.DiagLB ε') {df₁ df₂ dw κ : ℝ} (hSG1 : G.SubGaussian df₁ dw)
    (hSG2 : H.SubGaussian df₂ dw) (hκ0 : 0 < κ) (hκ : κ < dw) (hw1 : G.WeakBE dw κ)
    (hw2 : H.WeakBE dw κ) {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (hRT : 1 < p → RieszThorinHyp)
    (hdim : dw + (p - 2) * κ < df₁ + df₂) :
    ∃ C : ℝ≥0, ∀ F : V × W → ℝ, MemEllp (G.tensor H).m p F →
      ellpNorm (G.tensor H).m (p * (df₁ + df₂) / (df₁ + df₂ - dw - (p - 2) * κ)) F ≤
        C * (G.tensor H).gradNorm p F := by
  obtain ⟨hc, hLB, -, hSG, hw⟩ := G.tensor_product H hG hH hLG hLH hSG1 hSG2 hκ0.le hw1 hw2
  exact sobolev_heat_wBE (G.tensor H) hc hLB hSG hκ0 hκ hw hp1 hp2 hRT hdim

/-- [T2] `eq:product-set-isoperimetry` for `G ⊗ G`: if `G` is connected with (LB),
(SG_{d_f,d_w}), `d_f < d_w` and (wBE(d_w - d_f)), then `m₂(A)^{1/2} ≤ C ‖∇₁ 1_A‖₁` on
`G ⊗ G` (and `‖∇₁ 1_A‖₁ = 2 Per(A)`). -/
theorem isoperimetric_tensor_self (hG : G.Connected) {ε : ℝ≥0} (hLG : G.DiagLB ε)
    {df dw : ℝ} (hSG : G.SubGaussian df dw) (hdfw : df < dw) (hw : G.WeakBE dw (dw - df)) :
    ∃ C : ℝ≥0, ∀ A : Finset (V × V),
      ENNReal.ofReal ((∑ x ∈ A, ((G.tensor G).m x : ℝ)) ^ ((1 : ℝ) / 2)) ≤
        C * (G.tensor G).gradNorm 1 (fun x => if x ∈ A then 1 else 0) := by
  have hdf : 0 < df := hSG.1
  have hdw0 : 0 < dw := by linarith [hSG.2.1]
  obtain ⟨-, hLB, -, hSG2, hw2⟩ := G.tensor_product G hG hG hLG hLG hSG hSG
    (by linarith : (0 : ℝ) ≤ dw - df) hw hw
  have h := (G.tensor G).isoperimetric_heat hLB hSG2 (by linarith : (0 : ℝ) < dw - df)
    (by linarith : dw - df < dw) (WeakBE.edgeSmoothing (G.tensor G) hdw0 hw2)
    (by linarith : dw - (dw - df) < df + df)
  have e : (df + df - dw + (dw - df)) / (df + df) = (1 : ℝ) / 2 := by
    field_simp
    ring
  rw [e] at h
  exact h

end TensorIneq

section TensorCrit

theorem tsum_prod' {V W : Type} (f : V × W → ℝ≥0∞) : ∑' x, f x = ∑' a, ∑' b, f (a, b) :=
  ENNReal.tsum_prod (f := fun a b => f (a, b))

variable {V W : Type} [DecidableEq V] [DecidableEq W] (G : WeightedGraph V) (H : WeightedGraph W)

theorem NH_rpow_eq' {U : Type} [DecidableEq U] (K : WeightedGraph U) {p : ℝ} (hp : 0 < p)
    (n : ℕ) (f : U → ℝ) : K.NH p n f ^ p =
      ∑' x, ∑' y, ENNReal.ofReal |f x - f y| ^ p * ((K.transN n x y : ℝ≥0∞) * K.m x) := by
  rw [K.NH_rpow_eq hp]
  simp_rw [heatK_mul_m_mul_m]

theorem gradNorm_rpow_eq {U : Type} (K : WeightedGraph U) {p : ℝ} (hp : 0 < p) (f : U → ℝ) :
    K.gradNorm p f ^ p = ∑' x, ∑' y, (K.c x y : ℝ≥0∞) * ENNReal.ofReal |f x - f y| ^ p := by
  rw [gradNorm, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]

theorem tsum_m_mul_transN {U : Type} [DecidableEq U] (K : WeightedGraph U) (n : ℕ) (y : U) :
    ∑' x, (K.m x : ℝ≥0∞) * K.transN n x y = K.m y := by
  simp_rw [K.m_mul_transN n _ y]
  rw [ENNReal.tsum_mul_left, K.tsum_transN, mul_one]

/-- Coordinate telescoping and Minkowski (proof of `prop:critical-tensor`):
`𝒩^{G⊗H}_{p,n}(F) ≤ (∑_b m'(b) 𝒩^G_{p,n}(F(·,b))^p)^{1/p} + (∑_a m(a) 𝒩^H_{p,n}(F(a,·))^p)^{1/p}`. -/
theorem tensor_NH_le {p : ℝ} (hp : 1 ≤ p) (n : ℕ) (F : V × W → ℝ) :
    (G.tensor H).NH p n F ≤
      (∑' b, (H.m b : ℝ≥0∞) * G.NH p n (fun a => F (a, b)) ^ p) ^ (1 / p) +
        (∑' a, (G.m a : ℝ≥0∞) * H.NH p n (fun b => F (a, b)) ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  have hq : 0 ≤ 1 / p := (one_div_pos.mpr hp0).le
  have hpow : ∀ c w : ℝ≥0∞, (c * w ^ (1 / p)) ^ p = c ^ p * w := fun c w => by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
      ENNReal.rpow_one]
  obtain ⟨w, hw⟩ : ∃ w : V × W → V × W → ℝ≥0∞, ∀ x y,
      w x y = ((G.tensor H).transN n x y : ℝ≥0∞) * (G.tensor H).m x := ⟨_, fun _ _ => rfl⟩
  have hwE : ∀ x y, w x y = (G.transN n x.1 y.1 : ℝ≥0∞) * H.transN n x.2 y.2 *
      ((G.m x.1 : ℝ≥0∞) * H.m x.2) := fun x y => by
    rw [hw, tensor_transN, tensor_m, ENNReal.coe_mul, ENNReal.coe_mul]
  have hNH : (G.tensor H).NH p n F =
      (∑' x, ∑' y, ENNReal.ofReal |F x - F y| ^ p * w x y) ^ (1 / p) := by
    simp_rw [hw]
    rw [← (G.tensor H).NH_rpow_eq' hp0, ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne',
      ENNReal.rpow_one]
  have hle : ∀ x y, ENNReal.ofReal |F x - F y| ^ p * w x y ≤
      (ENNReal.ofReal |F x - F (y.1, x.2)| * w x y ^ (1 / p) +
        ENNReal.ofReal |F (y.1, x.2) - F y| * w x y ^ (1 / p)) ^ p := by
    intro x y
    rw [← add_mul, hpow]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply ENNReal.rpow_le_rpow _ hp0.le
    rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    calc |F x - F y| = |(F x - F (y.1, x.2)) + (F (y.1, x.2) - F y)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
  have hA : ∑' x, ∑' y, ENNReal.ofReal |F x - F (y.1, x.2)| ^ p * w x y =
      ∑' b, (H.m b : ℝ≥0∞) * G.NH p n (fun a => F (a, b)) ^ p := by
    simp_rw [hwE, G.NH_rpow_eq' hp0]
    simp_rw [tsum_prod']
    rw [ENNReal.tsum_comm]
    refine tsum_congr fun b => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun a => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun a' => ?_
    have e : ∀ b', ENNReal.ofReal |F (a, b) - F (a', b)| ^ p *
        ((G.transN n a a' : ℝ≥0∞) * H.transN n b b' * ((G.m a : ℝ≥0∞) * H.m b)) =
        ((H.m b : ℝ≥0∞) * (ENNReal.ofReal |F (a, b) - F (a', b)| ^ p *
          ((G.transN n a a' : ℝ≥0∞) * G.m a))) * H.transN n b b' := fun b' => by ring
    rw [tsum_congr e, ENNReal.tsum_mul_left, H.tsum_transN, mul_one]
  have hB : ∑' x, ∑' y, ENNReal.ofReal |F (y.1, x.2) - F y| ^ p * w x y =
      ∑' a, (G.m a : ℝ≥0∞) * H.NH p n (fun b => F (a, b)) ^ p := by
    simp_rw [hwE, H.NH_rpow_eq' hp0]
    simp_rw [tsum_prod']
    calc ∑' a, ∑' b, ∑' a', ∑' b', ENNReal.ofReal |F (a', b) - F (a', b')| ^ p *
          ((G.transN n a a' : ℝ≥0∞) * H.transN n b b' * ((G.m a : ℝ≥0∞) * H.m b))
        = ∑' a, ∑' a', ∑' b, ∑' b', ENNReal.ofReal |F (a', b) - F (a', b')| ^ p *
          ((G.transN n a a' : ℝ≥0∞) * H.transN n b b' * ((G.m a : ℝ≥0∞) * H.m b)) :=
          tsum_congr fun a => ENNReal.tsum_comm
      _ = ∑' a', ∑' a, ∑' b, ∑' b', ENNReal.ofReal |F (a', b) - F (a', b')| ^ p *
          ((G.transN n a a' : ℝ≥0∞) * H.transN n b b' * ((G.m a : ℝ≥0∞) * H.m b)) :=
          ENNReal.tsum_comm
      _ = ∑' a', ∑' b, ∑' a, ∑' b', ENNReal.ofReal |F (a', b) - F (a', b')| ^ p *
          ((G.transN n a a' : ℝ≥0∞) * H.transN n b b' * ((G.m a : ℝ≥0∞) * H.m b)) :=
          tsum_congr fun a' => ENNReal.tsum_comm
      _ = ∑' a', ∑' b, ∑' b', ∑' a, ENNReal.ofReal |F (a', b) - F (a', b')| ^ p *
          ((G.transN n a a' : ℝ≥0∞) * H.transN n b b' * ((G.m a : ℝ≥0∞) * H.m b)) :=
          tsum_congr fun a' => tsum_congr fun b => ENNReal.tsum_comm
      _ = _ := by
          refine tsum_congr fun a' => ?_
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun b => ?_
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun b' => ?_
          have e : ∀ a, ENNReal.ofReal |F (a', b) - F (a', b')| ^ p *
              ((G.transN n a a' : ℝ≥0∞) * H.transN n b b' * ((G.m a : ℝ≥0∞) * H.m b)) =
              (ENNReal.ofReal |F (a', b) - F (a', b')| ^ p *
                ((H.transN n b b' : ℝ≥0∞) * H.m b)) * ((G.m a : ℝ≥0∞) * G.transN n a a') :=
            fun a => by ring
          rw [tsum_congr e, ENNReal.tsum_mul_left, G.tsum_m_mul_transN]
          ring
  rw [hNH]
  calc (∑' x, ∑' y, ENNReal.ofReal |F x - F y| ^ p * w x y) ^ (1 / p)
      ≤ (∑' x, ∑' y, (ENNReal.ofReal |F x - F (y.1, x.2)| * w x y ^ (1 / p) +
          ENNReal.ofReal |F (y.1, x.2) - F y| * w x y ^ (1 / p)) ^ p) ^ (1 / p) :=
        ENNReal.rpow_le_rpow (tsum_le_tsum fun x => tsum_le_tsum fun y => hle x y) hq
    _ ≤ (∑' x, ∑' y, (ENNReal.ofReal |F x - F (y.1, x.2)| * w x y ^ (1 / p)) ^ p) ^ (1 / p) +
        (∑' x, ∑' y, (ENNReal.ofReal |F (y.1, x.2) - F y| * w x y ^ (1 / p)) ^ p) ^ (1 / p) := by
        rw [tsum_tsum_eq_prod (fun x y => (ENNReal.ofReal |F x - F (y.1, x.2)| * w x y ^ (1 / p) +
            ENNReal.ofReal |F (y.1, x.2) - F y| * w x y ^ (1 / p)) ^ p),
          tsum_tsum_eq_prod (fun x y => (ENNReal.ofReal |F x - F (y.1, x.2)| * w x y ^ (1 / p)) ^ p),
          tsum_tsum_eq_prod (fun x y => (ENNReal.ofReal |F (y.1, x.2) - F y| * w x y ^ (1 / p)) ^ p)]
        exact tsum_Lp_add_le hp _ _
    _ = _ := by
        simp_rw [hpow]
        rw [hA, hB]

theorem tsum_weighted_rpow_le {U : Type} {p : ℝ} (hp : 0 < p) (μ N gr : U → ℝ≥0∞) (c : ℝ≥0∞)
    (h : ∀ u, N u ≤ c * gr u) :
    (∑' u, μ u * N u ^ p) ^ (1 / p) ≤ c * (∑' u, μ u * gr u ^ p) ^ (1 / p) := by
  have hq : 0 ≤ 1 / p := (one_div_pos.mpr hp).le
  have h1 : ∑' u, μ u * N u ^ p ≤ c ^ p * ∑' u, μ u * gr u ^ p := by
    rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun u => ?_
    calc μ u * N u ^ p ≤ μ u * (c * gr u) ^ p :=
          mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow (h u) hp.le) (by positivity)
      _ = c ^ p * (μ u * gr u ^ p) := by rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le]; ring
  calc (∑' u, μ u * N u ^ p) ^ (1 / p) ≤ (c ^ p * ∑' u, μ u * gr u ^ p) ^ (1 / p) :=
        ENNReal.rpow_le_rpow h1 hq
    _ = c * (∑' u, μ u * gr u ^ p) ^ (1 / p) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hq, ← ENNReal.rpow_mul, mul_one_div_cancel hp.ne',
          ENNReal.rpow_one]

theorem tensor_gradNorm_fst {ε' : ℝ≥0} (hLH : H.DiagLB ε') {p : ℝ} (hp : 0 < p)
    (F : V × W → ℝ) :
    (ε' : ℝ≥0∞) * ∑' b, (H.m b : ℝ≥0∞) * G.gradNorm p (fun a => F (a, b)) ^ p ≤
      (G.tensor H).gradNorm p F ^ p := by
  have hcb : ∀ b, (ε' : ℝ≥0∞) * H.m b ≤ H.c b b := fun b => by
    rw [← H.m_mul_trans b b, ENNReal.coe_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hLH.2 b) (by positivity)
  rw [(G.tensor H).gradNorm_rpow_eq hp]
  simp_rw [G.gradNorm_rpow_eq hp, tsum_prod', tensor_c]
  calc _ = ∑' a, ∑' b, ∑' a', (ε' : ℝ≥0∞) * ((H.m b : ℝ≥0∞) * ((G.c a a' : ℝ≥0∞) *
          ENNReal.ofReal |F (a, b) - F (a', b)| ^ p)) := by
        simp_rw [← ENNReal.tsum_mul_left]
        exact ENNReal.tsum_comm
    _ ≤ ∑' a, ∑' b, ∑' a', ((G.c a a' * H.c b b : ℝ≥0) : ℝ≥0∞) *
          ENNReal.ofReal |F (a, b) - F (a', b)| ^ p :=
        tsum_le_tsum fun a => tsum_le_tsum fun b => tsum_le_tsum fun a' => by
          rw [ENNReal.coe_mul]
          calc (ε' : ℝ≥0∞) * ((H.m b : ℝ≥0∞) * ((G.c a a' : ℝ≥0∞) *
                ENNReal.ofReal |F (a, b) - F (a', b)| ^ p))
              = (G.c a a' : ℝ≥0∞) * ((ε' : ℝ≥0∞) * H.m b) *
                  ENNReal.ofReal |F (a, b) - F (a', b)| ^ p := by ring
            _ ≤ (G.c a a' : ℝ≥0∞) * H.c b b * ENNReal.ofReal |F (a, b) - F (a', b)| ^ p := by
                gcongr
                exact hcb b
    _ ≤ _ := tsum_le_tsum fun a => tsum_le_tsum fun b => tsum_le_tsum fun a' =>
        ENNReal.le_tsum (f := fun b' => ((G.c a a' * H.c b b' : ℝ≥0) : ℝ≥0∞) *
          ENNReal.ofReal |F (a, b) - F (a', b')| ^ p) b

theorem tensor_gradNorm_snd {ε : ℝ≥0} (hLG : G.DiagLB ε) {p : ℝ} (hp : 0 < p)
    (F : V × W → ℝ) :
    (ε : ℝ≥0∞) * ∑' a, (G.m a : ℝ≥0∞) * H.gradNorm p (fun b => F (a, b)) ^ p ≤
      (G.tensor H).gradNorm p F ^ p := by
  have hca : ∀ a, (ε : ℝ≥0∞) * G.m a ≤ G.c a a := fun a => by
    rw [← G.m_mul_trans a a, ENNReal.coe_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hLG.2 a) (by positivity)
  rw [(G.tensor H).gradNorm_rpow_eq hp]
  simp_rw [H.gradNorm_rpow_eq hp, tsum_prod', tensor_c]
  calc _ = ∑' a, ∑' b, ∑' b', (ε : ℝ≥0∞) * ((G.m a : ℝ≥0∞) * ((H.c b b' : ℝ≥0∞) *
          ENNReal.ofReal |F (a, b) - F (a, b')| ^ p)) := by
        simp_rw [← ENNReal.tsum_mul_left]
    _ ≤ ∑' a, ∑' b, ∑' b', ((G.c a a * H.c b b' : ℝ≥0) : ℝ≥0∞) *
          ENNReal.ofReal |F (a, b) - F (a, b')| ^ p :=
        tsum_le_tsum fun a => tsum_le_tsum fun b => tsum_le_tsum fun b' => by
          rw [ENNReal.coe_mul]
          calc (ε : ℝ≥0∞) * ((G.m a : ℝ≥0∞) * ((H.c b b' : ℝ≥0∞) *
                ENNReal.ofReal |F (a, b) - F (a, b')| ^ p))
              = ((ε : ℝ≥0∞) * G.m a) * H.c b b' *
                  ENNReal.ofReal |F (a, b) - F (a, b')| ^ p := by ring
            _ ≤ (G.c a a : ℝ≥0∞) * H.c b b' * ENNReal.ofReal |F (a, b) - F (a, b')| ^ p := by
                gcongr
                exact hca a
    _ ≤ _ := tsum_le_tsum fun a => tsum_le_tsum fun b =>
        ENNReal.le_tsum (f := fun a' => ∑' b', ((G.c a a' * H.c b b' : ℝ≥0) : ℝ≥0∞) *
          ENNReal.ofReal |F (a, b) - F (a', b')| ^ p) a

/-- [T1] `prop:critical-tensor`, first half (heat kernel functionals): under (LB) on both
factors, an exponent admissible for `G` and for `H` is admissible for `G ⊗ H`. -/
theorem propP_tensor {ε ε' : ℝ≥0} (hLG : G.DiagLB ε) (hLH : H.DiagLB ε') {p α : ℝ}
    (hp : 1 ≤ p) (hPG : PropP G.m G.heatK p α) (hPH : PropP H.m H.heatK p α) :
    PropP (G.tensor H).m (G.tensor H).heatK p α := by
  have hp0 : 0 < p := by linarith
  have hq : 0 < 1 / p := one_div_pos.mpr hp0
  obtain ⟨C1, hC1⟩ := hPG
  obtain ⟨C2, hC2⟩ := hPH
  have hε0 : (ε : ℝ≥0∞) ≠ 0 := by exact_mod_cast hLG.1.ne'
  have hε'0 : (ε' : ℝ≥0∞) ≠ 0 := by exact_mod_cast hLH.1.ne'
  set K' : ℝ≥0∞ := (max C1 C2 : ℝ≥0∞) *
    (((ε' : ℝ≥0∞)⁻¹) ^ (1 / p) + ((ε : ℝ≥0∞)⁻¹) ^ (1 / p)) with hK'
  have hK'top : K' ≠ ⊤ := by
    apply ENNReal.mul_ne_top ENNReal.coe_ne_top
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.rpow_ne_top_of_nonneg hq.le
      (ENNReal.inv_ne_top.mpr hε'0), ENNReal.rpow_ne_top_of_nonneg hq.le
      (ENNReal.inv_ne_top.mpr hε0)⟩
  refine ⟨K'.toNNReal, fun F hF r hr => ?_⟩
  rw [ENNReal.coe_toNNReal hK'top]
  show (G.tensor H).NH p r F ≤ K' * (r : ℝ≥0∞) ^ α * (G.tensor H).NH p 1 F
  rw [(G.tensor H).NH_one hp0]
  have hFsum : ∑' x, ENNReal.ofReal |F x| ^ p * ((G.tensor H).m x : ℝ≥0∞) < ⊤ := by
    have h := hF
    unfold MemEllp ellpNorm at h
    exact (ENNReal.rpow_lt_top_iff_of_pos hq).mp h
  have hsec1 : ∀ b, MemEllp G.m p (fun a => F (a, b)) := by
    intro b
    unfold MemEllp ellpNorm
    have h1 : (H.m b : ℝ≥0∞) * ∑' a, ENNReal.ofReal |F (a, b)| ^ p * (G.m a : ℝ≥0∞) ≤
        ∑' x, ENNReal.ofReal |F x| ^ p * ((G.tensor H).m x : ℝ≥0∞) := by
      rw [tsum_prod', ENNReal.tsum_comm, ← ENNReal.tsum_mul_left]
      refine le_trans (le_of_eq (tsum_congr fun a => ?_))
        (ENNReal.le_tsum (f := fun b' => ∑' a, ENNReal.ofReal |F (a, b')| ^ p *
          ((G.tensor H).m (a, b') : ℝ≥0∞)) b)
      rw [tensor_m, ENNReal.coe_mul]
      ring
    have hmb : (H.m b : ℝ≥0∞) ≠ 0 := by exact_mod_cast (H.m_pos b).ne'
    exact ENNReal.rpow_lt_top_of_nonneg hq.le
      (ENNReal.lt_top_of_mul_ne_top_right (h1.trans_lt hFsum).ne hmb).ne
  have hsec2 : ∀ a, MemEllp H.m p (fun b => F (a, b)) := by
    intro a
    unfold MemEllp ellpNorm
    have h1 : (G.m a : ℝ≥0∞) * ∑' b, ENNReal.ofReal |F (a, b)| ^ p * (H.m b : ℝ≥0∞) ≤
        ∑' x, ENNReal.ofReal |F x| ^ p * ((G.tensor H).m x : ℝ≥0∞) := by
      rw [tsum_prod', ← ENNReal.tsum_mul_left]
      refine le_trans (le_of_eq (tsum_congr fun b => ?_))
        (ENNReal.le_tsum (f := fun a' => ∑' b, ENNReal.ofReal |F (a', b)| ^ p *
          ((G.tensor H).m (a', b) : ℝ≥0∞)) a)
      rw [tensor_m, ENNReal.coe_mul]
      ring
    have hma : (G.m a : ℝ≥0∞) ≠ 0 := by exact_mod_cast (G.m_pos a).ne'
    exact ENNReal.rpow_lt_top_of_nonneg hq.le
      (ENNReal.lt_top_of_mul_ne_top_right (h1.trans_lt hFsum).ne hma).ne
  set c : ℝ≥0∞ := (max C1 C2 : ℝ≥0∞) * (r : ℝ≥0∞) ^ α with hc
  have hA : ∀ b, G.NH p r (fun a => F (a, b)) ≤ c * G.gradNorm p (fun a => F (a, b)) := by
    intro b
    have h := hC1 _ (hsec1 b) r hr
    rw [← G.NH_one hp0]
    calc G.NH p r (fun a => F (a, b)) ≤ C1 * (r : ℝ≥0∞) ^ α * G.NH p 1 (fun a => F (a, b)) := h
      _ ≤ c * G.NH p 1 (fun a => F (a, b)) := by
          rw [hc]
          gcongr
          exact_mod_cast le_max_left C1 C2
  have hB : ∀ a, H.NH p r (fun b => F (a, b)) ≤ c * H.gradNorm p (fun b => F (a, b)) := by
    intro a
    have h := hC2 _ (hsec2 a) r hr
    rw [← H.NH_one hp0]
    calc H.NH p r (fun b => F (a, b)) ≤ C2 * (r : ℝ≥0∞) ^ α * H.NH p 1 (fun b => F (a, b)) := h
      _ ≤ c * H.NH p 1 (fun b => F (a, b)) := by
          rw [hc]
          gcongr
          exact_mod_cast le_max_right C1 C2
  set g := (G.tensor H).gradNorm p F with hg
  have hS1 : ∑' b, (H.m b : ℝ≥0∞) * G.gradNorm p (fun a => F (a, b)) ^ p ≤
      (ε' : ℝ≥0∞)⁻¹ * g ^ p := by
    have h := G.tensor_gradNorm_fst H hLH hp0 F
    calc ∑' b, (H.m b : ℝ≥0∞) * G.gradNorm p (fun a => F (a, b)) ^ p
        = (ε' : ℝ≥0∞)⁻¹ * ((ε' : ℝ≥0∞) *
            ∑' b, (H.m b : ℝ≥0∞) * G.gradNorm p (fun a => F (a, b)) ^ p) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hε'0 ENNReal.coe_ne_top, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)
  have hS2 : ∑' a, (G.m a : ℝ≥0∞) * H.gradNorm p (fun b => F (a, b)) ^ p ≤
      (ε : ℝ≥0∞)⁻¹ * g ^ p := by
    have h := G.tensor_gradNorm_snd H hLG hp0 F
    calc ∑' a, (G.m a : ℝ≥0∞) * H.gradNorm p (fun b => F (a, b)) ^ p
        = (ε : ℝ≥0∞)⁻¹ * ((ε : ℝ≥0∞) *
            ∑' a, (G.m a : ℝ≥0∞) * H.gradNorm p (fun b => F (a, b)) ^ p) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hε0 ENNReal.coe_ne_top, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)
  have hroot : ∀ e : ℝ≥0∞, (e * g ^ p) ^ (1 / p) = e ^ (1 / p) * g := fun e => by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le, ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne',
      ENNReal.rpow_one]
  calc (G.tensor H).NH p r F
      ≤ (∑' b, (H.m b : ℝ≥0∞) * G.NH p r (fun a => F (a, b)) ^ p) ^ (1 / p) +
        (∑' a, (G.m a : ℝ≥0∞) * H.NH p r (fun b => F (a, b)) ^ p) ^ (1 / p) :=
        G.tensor_NH_le H hp r F
    _ ≤ c * (∑' b, (H.m b : ℝ≥0∞) * G.gradNorm p (fun a => F (a, b)) ^ p) ^ (1 / p) +
        c * (∑' a, (G.m a : ℝ≥0∞) * H.gradNorm p (fun b => F (a, b)) ^ p) ^ (1 / p) :=
        add_le_add (tsum_weighted_rpow_le hp0 _ _ _ c hA) (tsum_weighted_rpow_le hp0 _ _ _ c hB)
    _ ≤ c * ((ε' : ℝ≥0∞)⁻¹ * g ^ p) ^ (1 / p) + c * ((ε : ℝ≥0∞)⁻¹ * g ^ p) ^ (1 / p) :=
        add_le_add (mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow hS1 hq.le) (by positivity))
          (mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow hS2 hq.le) (by positivity))
    _ = K' * (r : ℝ≥0∞) ^ α * g := by
        rw [hroot, hroot, hK', hc]
        ring


theorem wsum_Lp_le {ι : Type*} {p : ℝ} (hp : 1 ≤ p) (w : ι → ℝ≥0∞) (a b c : ι → ℝ)
    (h : ∀ i, |a i| ≤ |b i| + |c i|) :
    (∑' i, ENNReal.ofReal |a i| ^ p * w i) ^ (1 / p) ≤
      (∑' i, ENNReal.ofReal |b i| ^ p * w i) ^ (1 / p) +
        (∑' i, ENNReal.ofReal |c i| ^ p * w i) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  have hq : 0 ≤ 1 / p := (one_div_pos.mpr hp0).le
  have hpow : ∀ c w : ℝ≥0∞, (c * w ^ (1 / p)) ^ p = c ^ p * w := fun c w => by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
      ENNReal.rpow_one]
  have hle : ∀ i, ENNReal.ofReal |a i| ^ p * w i ≤
      (ENNReal.ofReal |b i| * w i ^ (1 / p) + ENNReal.ofReal |c i| * w i ^ (1 / p)) ^ p := by
    intro i
    rw [← add_mul, hpow]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply ENNReal.rpow_le_rpow _ hp0.le
    rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (h i)
  calc (∑' i, ENNReal.ofReal |a i| ^ p * w i) ^ (1 / p)
      ≤ (∑' i, (ENNReal.ofReal |b i| * w i ^ (1 / p) +
          ENNReal.ofReal |c i| * w i ^ (1 / p)) ^ p) ^ (1 / p) :=
        ENNReal.rpow_le_rpow (tsum_le_tsum hle) hq
    _ ≤ (∑' i, (ENNReal.ofReal |b i| * w i ^ (1 / p)) ^ p) ^ (1 / p) +
        (∑' i, (ENNReal.ofReal |c i| * w i ^ (1 / p)) ^ p) ^ (1 / p) := tsum_Lp_add_le hp _ _
    _ = _ := by simp_rw [hpow]

theorem ofReal_abs_mul_rpow {p : ℝ} (hp : 0 < p) (s t : ℝ) :
    ENNReal.ofReal |s * t| ^ p = ENNReal.ofReal |s| ^ p * ENNReal.ofReal |t| ^ p := by
  rw [abs_mul, ENNReal.ofReal_mul (abs_nonneg _), ENNReal.mul_rpow_of_nonneg _ _ hp.le]

theorem ellpNorm_rpow {U : Type} (μ : U → ℝ≥0) {p : ℝ} (hp : 0 < p) (f : U → ℝ) :
    ellpNorm μ p f ^ p = ∑' x, ENNReal.ofReal |f x| ^ p * (μ x : ℝ≥0∞) := by
  rw [ellpNorm, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]

/-- The two coordinate pieces of `f ⊗ h`: `(f(x) - f(y)) h(x')` and `f(y)(h(x') - h(y'))`. -/
theorem tensor_piece_u {p : ℝ} (hp : 0 < p) (n : ℕ) (f : V → ℝ) (h : W → ℝ) :
    ∑' x : V × W, ∑' y : V × W, ENNReal.ofReal |(f x.1 - f y.1) * h x.2| ^ p *
      ((G.transN n x.1 y.1 : ℝ≥0∞) * H.transN n x.2 y.2 * ((G.m x.1 : ℝ≥0∞) * H.m x.2)) =
      G.NH p n f ^ p * ellpNorm H.m p h ^ p := by
  rw [G.NH_rpow_eq' hp, ellpNorm_rpow _ hp, ← ENNReal.tsum_mul_right]
  simp_rw [tsum_prod', ofReal_abs_mul_rpow hp]
  refine tsum_congr fun a => ?_
  calc ∑' b, ∑' a', ∑' b', ENNReal.ofReal |f a - f a'| ^ p * ENNReal.ofReal |h b| ^ p *
        ((G.transN n a a' : ℝ≥0∞) * H.transN n b b' * ((G.m a : ℝ≥0∞) * H.m b))
      = ∑' b, ∑' a', ENNReal.ofReal |f a - f a'| ^ p * ((G.transN n a a' : ℝ≥0∞) * G.m a) *
          (ENNReal.ofReal |h b| ^ p * (H.m b : ℝ≥0∞)) := by
        refine tsum_congr fun b => tsum_congr fun a' => ?_
        have e : ∀ b', ENNReal.ofReal |f a - f a'| ^ p * ENNReal.ofReal |h b| ^ p *
            ((G.transN n a a' : ℝ≥0∞) * H.transN n b b' * ((G.m a : ℝ≥0∞) * H.m b)) =
            (ENNReal.ofReal |f a - f a'| ^ p * ((G.transN n a a' : ℝ≥0∞) * G.m a) *
              (ENNReal.ofReal |h b| ^ p * (H.m b : ℝ≥0∞))) * H.transN n b b' :=
          fun b' => by ring
        rw [tsum_congr e, ENNReal.tsum_mul_left, H.tsum_transN, mul_one]
    _ = ∑' a', ∑' b, ENNReal.ofReal |f a - f a'| ^ p * ((G.transN n a a' : ℝ≥0∞) * G.m a) *
          (ENNReal.ofReal |h b| ^ p * (H.m b : ℝ≥0∞)) := ENNReal.tsum_comm
    _ = _ := by
        rw [← ENNReal.tsum_mul_right]
        refine tsum_congr fun a' => ?_
        rw [ENNReal.tsum_mul_left]

theorem tensor_piece_v {p : ℝ} (hp : 0 < p) (n : ℕ) (f : V → ℝ) (h : W → ℝ) :
    ∑' x : V × W, ∑' y : V × W, ENNReal.ofReal |f y.1 * (h x.2 - h y.2)| ^ p *
      ((G.transN n x.1 y.1 : ℝ≥0∞) * H.transN n x.2 y.2 * ((G.m x.1 : ℝ≥0∞) * H.m x.2)) =
      ellpNorm G.m p f ^ p * H.NH p n h ^ p := by
  rw [H.NH_rpow_eq' hp, ellpNorm_rpow _ hp, ← ENNReal.tsum_mul_right]
  simp_rw [tsum_prod', ofReal_abs_mul_rpow hp]
  calc ∑' a, ∑' b, ∑' a', ∑' b', ENNReal.ofReal |f a'| ^ p * ENNReal.ofReal |h b - h b'| ^ p *
        ((G.transN n a a' : ℝ≥0∞) * H.transN n b b' * ((G.m a : ℝ≥0∞) * H.m b))
      = ∑' a, ∑' a', ∑' b, ∑' b', ENNReal.ofReal |f a'| ^ p * ENNReal.ofReal |h b - h b'| ^ p *
        ((G.transN n a a' : ℝ≥0∞) * H.transN n b b' * ((G.m a : ℝ≥0∞) * H.m b)) :=
        tsum_congr fun a => ENNReal.tsum_comm
    _ = ∑' a', ∑' a, ∑' b, ∑' b', ENNReal.ofReal |f a'| ^ p * ENNReal.ofReal |h b - h b'| ^ p *
        ((G.transN n a a' : ℝ≥0∞) * H.transN n b b' * ((G.m a : ℝ≥0∞) * H.m b)) :=
        ENNReal.tsum_comm
    _ = ∑' a', ∑' b, ∑' a, ∑' b', ENNReal.ofReal |f a'| ^ p * ENNReal.ofReal |h b - h b'| ^ p *
        ((G.transN n a a' : ℝ≥0∞) * H.transN n b b' * ((G.m a : ℝ≥0∞) * H.m b)) :=
        tsum_congr fun a' => ENNReal.tsum_comm
    _ = ∑' a', ∑' b, ∑' b', ∑' a, ENNReal.ofReal |f a'| ^ p * ENNReal.ofReal |h b - h b'| ^ p *
        ((G.transN n a a' : ℝ≥0∞) * H.transN n b b' * ((G.m a : ℝ≥0∞) * H.m b)) :=
        tsum_congr fun a' => tsum_congr fun b => ENNReal.tsum_comm
    _ = _ := by
        refine tsum_congr fun a' => ?_
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun b => ?_
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun b' => ?_
        have e : ∀ a, ENNReal.ofReal |f a'| ^ p * ENNReal.ofReal |h b - h b'| ^ p *
            ((G.transN n a a' : ℝ≥0∞) * H.transN n b b' * ((G.m a : ℝ≥0∞) * H.m b)) =
            (ENNReal.ofReal |f a'| ^ p * ENNReal.ofReal |h b - h b'| ^ p *
              ((H.transN n b b' : ℝ≥0∞) * H.m b)) * ((G.m a : ℝ≥0∞) * G.transN n a a') :=
          fun a => by ring
        rw [tsum_congr e, ENNReal.tsum_mul_left, G.tsum_m_mul_transN]
        ring

theorem tensor_NH_eq_w {p : ℝ} (hp : 0 < p) (n : ℕ) (F : V × W → ℝ) :
    (G.tensor H).NH p n F = (∑' x : V × W, ∑' y : V × W, ENNReal.ofReal |F x - F y| ^ p *
      ((G.transN n x.1 y.1 : ℝ≥0∞) * H.transN n x.2 y.2 * ((G.m x.1 : ℝ≥0∞) * H.m x.2))) ^
        (1 / p) := by
  have h1 := (G.tensor H).NH_rpow_eq' hp n F
  have h2 : ∑' x : V × W, ∑' y : V × W, ENNReal.ofReal |F x - F y| ^ p *
      (((G.tensor H).transN n x y : ℝ≥0∞) * (G.tensor H).m x) =
      ∑' x : V × W, ∑' y : V × W, ENNReal.ofReal |F x - F y| ^ p *
      ((G.transN n x.1 y.1 : ℝ≥0∞) * H.transN n x.2 y.2 * ((G.m x.1 : ℝ≥0∞) * H.m x.2)) := by
    refine tsum_congr fun x => tsum_congr fun y => ?_
    rw [tensor_transN, tensor_m, ENNReal.coe_mul, ENNReal.coe_mul]
  rw [h2] at h1
  rw [← h1, ← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]

theorem tsum_tsum_eq_prod' {U : Type} (F : U → U → ℝ≥0∞) :
    ∑' x, ∑' y, F x y = ∑' q : U × U, F q.1 q.2 := tsum_tsum_eq_prod F

/-- `𝒩^{G⊗H}_{p,n}(f ⊗ h) ≤ 𝒩^G_{p,n}(f) ‖h‖_p + ‖f‖_p 𝒩^H_{p,n}(h)` and
`𝒩^G_{p,n}(f) ‖h‖_p ≤ 𝒩^{G⊗H}_{p,n}(f ⊗ h) + ‖f‖_p 𝒩^H_{p,n}(h)`. -/
theorem tensor_NH_prod_bounds {p : ℝ} (hp : 1 ≤ p) (n : ℕ) (f : V → ℝ) (h : W → ℝ) :
    (G.tensor H).NH p n (fun x => f x.1 * h x.2) ≤
        G.NH p n f * ellpNorm H.m p h + ellpNorm G.m p f * H.NH p n h ∧
      G.NH p n f * ellpNorm H.m p h ≤
        (G.tensor H).NH p n (fun x => f x.1 * h x.2) + ellpNorm G.m p f * H.NH p n h := by
  have hp0 : 0 < p := by linarith
  have hq : 0 < 1 / p := one_div_pos.mpr hp0
  set w : (V × W) × (V × W) → ℝ≥0∞ := fun q => (G.transN n q.1.1 q.2.1 : ℝ≥0∞) *
    H.transN n q.1.2 q.2.2 * ((G.m q.1.1 : ℝ≥0∞) * H.m q.1.2) with hw
  have hroot : ∀ A B : ℝ≥0∞, (A ^ p * B ^ p) ^ (1 / p) = A * B := fun A B => by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne',
      ENNReal.rpow_one]
  have hU := G.tensor_piece_u H hp0 n f h
  have hV := G.tensor_piece_v H hp0 n f h
  rw [tsum_tsum_eq_prod' (fun (x y : V × W) => ENNReal.ofReal |(f x.1 - f y.1) * h x.2| ^ p *
    ((G.transN n x.1 y.1 : ℝ≥0∞) * H.transN n x.2 y.2 * ((G.m x.1 : ℝ≥0∞) * H.m x.2)))] at hU
  rw [tsum_tsum_eq_prod' (fun (x y : V × W) => ENNReal.ofReal |f y.1 * (h x.2 - h y.2)| ^ p *
    ((G.transN n x.1 y.1 : ℝ≥0∞) * H.transN n x.2 y.2 * ((G.m x.1 : ℝ≥0∞) * H.m x.2)))] at hV
  have hT := G.tensor_NH_eq_w H hp0 n (fun x => f x.1 * h x.2)
  rw [tsum_tsum_eq_prod' (fun (x y : V × W) => ENNReal.ofReal |(fun x : V × W => f x.1 * h x.2) x -
    (fun x : V × W => f x.1 * h x.2) y| ^ p * ((G.transN n x.1 y.1 : ℝ≥0∞) * H.transN n x.2 y.2 *
      ((G.m x.1 : ℝ≥0∞) * H.m x.2)))] at hT
  constructor
  · rw [hT, ← hroot (G.NH p n f), ← hroot (ellpNorm G.m p f), ← hU, ← hV]
    apply wsum_Lp_le hp
    intro q
    calc |f q.1.1 * h q.1.2 - f q.2.1 * h q.2.2|
        = |(f q.1.1 - f q.2.1) * h q.1.2 + f q.2.1 * (h q.1.2 - h q.2.2)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
  · rw [hT, ← hroot (G.NH p n f), ← hroot (ellpNorm G.m p f), ← hU, ← hV]
    apply wsum_Lp_le hp
    intro q
    calc |(f q.1.1 - f q.2.1) * h q.1.2|
        = |(f q.1.1 * h q.1.2 - f q.2.1 * h q.2.2) + (-(f q.2.1 * (h q.1.2 - h q.2.2)))| := by
          congr 1; ring
      _ ≤ _ := by
          rw [← abs_neg (f q.2.1 * (h q.1.2 - h q.2.2))]
          exact abs_add_le _ _


theorem tent_ratio (hconn : H.Connected) {df : ℝ} (hdf : 0 < df) (hV : H.VolGrowth df) {p : ℝ}
    (hp : 1 ≤ p) (o : W) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ R : ℝ, 2 ≤ R →
      H.gradNorm p (H.tent o R) ≤ ENNReal.ofReal (K / R) * ellpNorm H.m p (H.tent o R) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨cV, CV, hcV, hVol⟩ := hV
  have hcV' : (0 : ℝ) < cV := by exact_mod_cast hcV
  set X : ℝ := (2 : ℝ) ^ (1 + p + df) * CV / cV with hX
  have hX0 : 0 ≤ X := by positivity
  set K : ℝ := X ^ (1 / p) with hK
  refine ⟨K, by positivity, fun R hR => ?_⟩
  have hR0 : 0 < R := by linarith
  have hg := H.gradNorm_tent_le hconn hp0 o hR0
  have hVR := (hVol o R (by linarith)).2
  have hVR2 := (hVol o (R / 2) (by linarith)).1
  have hl : ENNReal.ofReal ((1 / 2) ^ p) * H.Vol o (R / 2) ≤ ellpNorm H.m p (H.tent o R) ^ p := by
    rw [ellpNorm_rpow _ hp0, H.Vol_eq_tsum, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun x => ?_
    split_ifs with hx
    · apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [← ENNReal.ofReal_rpow_of_nonneg (by norm_num) hp0.le]
      apply ENNReal.rpow_le_rpow _ hp0.le
      apply ENNReal.ofReal_le_ofReal
      rw [abs_of_nonneg (H.tent_nonneg o R x)]
      exact H.half_le_tent o hR0 hx
    · simp
  have key : H.gradNorm p (H.tent o R) ^ p ≤
      ENNReal.ofReal ((K / R) ^ p) * ellpNorm H.m p (H.tent o R) ^ p := by
    refine hg.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hl (by positivity)))
    calc ENNReal.ofReal (R ^ (-p)) * (2 * H.Vol o R)
        ≤ ENNReal.ofReal (R ^ (-p)) * (2 * ((CV : ℝ≥0∞) * ENNReal.ofReal (R ^ df))) := by
          gcongr
      _ ≤ ENNReal.ofReal ((K / R) ^ p) * (ENNReal.ofReal ((1 / 2) ^ p) *
          ((cV : ℝ≥0∞) * ENNReal.ofReal ((R / 2) ^ df))) := by
          rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal (p := cV),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          apply le_of_eq
          congr 1
          have eK : (K / R) ^ p = X / R ^ p := by
            rw [Real.div_rpow (by positivity) hR0.le, hK, ← Real.rpow_mul hX0,
              one_div_mul_cancel hp0.ne', Real.rpow_one]
          have e2 : (2 : ℝ) ^ (1 + p + df) = 2 * 2 ^ p * 2 ^ df := by
            rw [Real.rpow_add (by norm_num), Real.rpow_add (by norm_num), Real.rpow_one]
          rw [eK, hX, e2, Real.div_rpow (by norm_num) (by norm_num), Real.one_rpow,
            Real.div_rpow hR0.le (by norm_num), Real.rpow_neg hR0.le]
          have : (0 : ℝ) < R ^ p := by positivity
          have : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
          have : (0 : ℝ) < (2 : ℝ) ^ df := by positivity
          field_simp
          try ring
      _ ≤ ENNReal.ofReal ((K / R) ^ p) * (ENNReal.ofReal ((1 / 2) ^ p) * H.Vol o (R / 2)) := by
          gcongr
  have h := rpow_root_le hp0 (by positivity) key
  rwa [← Real.rpow_mul (by positivity), mul_one_div_cancel hp0.ne', Real.rpow_one] at h

theorem ellpNorm_tensor_rpow {p : ℝ} (hp : 0 < p) (f : V → ℝ) (h : W → ℝ) :
    ellpNorm (G.tensor H).m p (fun x => f x.1 * h x.2) ^ p =
      ellpNorm G.m p f ^ p * ellpNorm H.m p h ^ p := by
  rw [ellpNorm_rpow _ hp, ellpNorm_rpow _ hp, ellpNorm_rpow _ hp, tsum_prod',
    ← ENNReal.tsum_mul_right]
  refine tsum_congr fun a => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun b => ?_
  rw [ofReal_abs_mul_rpow hp, tensor_m, ENNReal.coe_mul]
  ring

/-- [T1] `prop:critical-tensor`, second half: if `H` is connected with (V_{d_f}), an exponent
admissible for the heat kernel functionals of `G ⊗ H` is admissible for `G` (test on
`f ⊗ h_R` with tent functions `h_R` and let `R → ∞`). -/
theorem propP_of_tensor [Nonempty W] (hHc : H.Connected) {df : ℝ} (hdf : 0 < df)
    (hV : H.VolGrowth df) {p α : ℝ} (hp : 1 ≤ p)
    (hP : PropP (G.tensor H).m (G.tensor H).heatK p α) : PropP G.m G.heatK p α := by
  have hp0 : 0 < p := by linarith
  have hq : 0 < 1 / p := one_div_pos.mpr hp0
  obtain ⟨o⟩ := ‹Nonempty W›
  obtain ⟨K, hK0, hK⟩ := H.tent_ratio hHc hdf hV hp o
  obtain ⟨C, hC⟩ := hP
  refine ⟨C, fun f hf r hr => ?_⟩
  show G.NH p r f ≤ C * (r : ℝ≥0∞) ^ α * G.NH p 1 f
  have hfin : ellpNorm G.m p f ≠ ⊤ := hf.ne
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hrα : (r : ℝ≥0∞) ^ α = ENNReal.ofReal ((r : ℝ) ^ α) := by
    rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_rpow_of_pos hr0]
  set Y := (C : ℝ≥0∞) * (r : ℝ≥0∞) ^ α * G.NH p 1 f with hY
  apply ENNReal.le_of_forall_pos_le_add
  intro δ hδ _
  have hδ' : (0 : ℝ) < δ := by exact_mod_cast hδ
  set A : ℝ := (ellpNorm G.m p f).toReal * ((C : ℝ) * (r : ℝ) ^ α + r) * K with hA
  have hA0 : 0 ≤ A := by positivity
  set R : ℝ := max 2 (A / δ + 1) with hR
  have hR2 : 2 ≤ R := le_max_left _ _
  have hR0 : 0 < R := by linarith
  have hAR : A / R ≤ δ := by
    rw [div_le_iff₀ hR0]
    have h1 : A / δ + 1 ≤ R := le_max_right _ _
    have h2 : A / δ * δ = A := div_mul_cancel₀ A hδ'.ne'
    nlinarith
  set h := H.tent o R with hh
  have hhm : MemEllp H.m p h := H.memEllp_tent hV hp0 o (by linarith)
  have hhtop : ellpNorm H.m p h ≠ ⊤ := hhm.ne
  have hpos : ellpNorm H.m p h ≠ 0 := by
    intro h0
    have h1 : ellpNorm H.m p h ^ p = 0 := by rw [h0, ENNReal.zero_rpow_of_pos hp0]
    rw [ellpNorm_rpow _ hp0, ENNReal.tsum_eq_zero] at h1
    have h2 := h1 o
    have ht : h o = 1 := by
      simp only [hh, tent, dist_self', Nat.cast_zero, zero_div, sub_zero]
      norm_num
    rw [ht] at h2
    simp at h2
    exact (H.m_pos o).ne' h2
  have hFm : MemEllp (G.tensor H).m p (fun x => f x.1 * h x.2) := by
    unfold MemEllp
    have e := G.ellpNorm_tensor_rpow H hp0 f h
    have hlt : ellpNorm (G.tensor H).m p (fun x => f x.1 * h x.2) ^ p < ⊤ := by
      rw [e]
      exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hp0.le hfin)
        (ENNReal.rpow_lt_top_of_nonneg hp0.le hhtop)
    exact (ENNReal.rpow_lt_top_iff_of_pos hp0).mp hlt
  obtain ⟨-, hL⟩ := G.tensor_NH_prod_bounds H hp r f h
  obtain ⟨hU1, -⟩ := G.tensor_NH_prod_bounds H hp 1 f h
  have hPT : (G.tensor H).NH p r (fun x => f x.1 * h x.2) ≤
      C * (r : ℝ≥0∞) ^ α * (G.tensor H).NH p 1 (fun x => f x.1 * h x.2) := hC _ hFm r hr
  have hHr : H.NH p r h ≤ r * H.NH p 1 h := by
    have := H.NH_mul_le hp r 1 h
    simpa using this
  have hgrad : H.NH p 1 h ≤ ENNReal.ofReal (K / R) * ellpNorm H.m p h := by
    rw [H.NH_one hp0]
    exact hK R hR2
  have hsmall : ellpNorm G.m p f * ((C : ℝ≥0∞) * (r : ℝ≥0∞) ^ α + r) *
      ENNReal.ofReal (K / R) ≤ δ := by
    rw [hrα, ← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_coe_nnreal (p := C),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast r,
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_coe_nnreal (p := δ)]
    apply ENNReal.ofReal_le_ofReal
    calc (ellpNorm G.m p f).toReal * ((C : ℝ) * (r : ℝ) ^ α + r) * (K / R) = A / R := by
          rw [hA]; ring
      _ ≤ δ := hAR
  have key : ellpNorm H.m p h * G.NH p r f ≤ ellpNorm H.m p h * (Y + δ) := by
    calc ellpNorm H.m p h * G.NH p r f = G.NH p r f * ellpNorm H.m p h := mul_comm _ _
      _ ≤ (G.tensor H).NH p r (fun x => f x.1 * h x.2) + ellpNorm G.m p f * H.NH p r h := hL
      _ ≤ C * (r : ℝ≥0∞) ^ α * (G.NH p 1 f * ellpNorm H.m p h +
            ellpNorm G.m p f * H.NH p 1 h) + ellpNorm G.m p f * (r * H.NH p 1 h) := by
          gcongr
          exact hPT.trans (mul_le_mul_of_nonneg_left hU1 (by positivity))
      _ = Y * ellpNorm H.m p h + ellpNorm G.m p f * ((C : ℝ≥0∞) * (r : ℝ≥0∞) ^ α + r) *
            H.NH p 1 h := by rw [hY]; ring
      _ ≤ Y * ellpNorm H.m p h + ellpNorm G.m p f * ((C : ℝ≥0∞) * (r : ℝ≥0∞) ^ α + r) *
            (ENNReal.ofReal (K / R) * ellpNorm H.m p h) := by gcongr
      _ = ellpNorm H.m p h * (Y + ellpNorm G.m p f * ((C : ℝ≥0∞) * (r : ℝ≥0∞) ^ α + r) *
            ENNReal.ofReal (K / R)) := by ring
      _ ≤ ellpNorm H.m p h * (Y + δ) := by gcongr
  exact (ENNReal.mul_le_mul_iff_right hpos hhtop).mp key

/-- [T1] `prop:critical-tensor` (heat kernel functionals, two factors): if `G`, `H` are
connected with (LB) and `H` has (V_{d_f}), then `P(p,α)` holds on `G` and on `H` iff it holds on
`G ⊗ H` together with `H`; in particular `G ⊗ G` and `G` have the same admissible exponents. -/
theorem propP_tensor_self_iff [Nonempty V] (hGc : G.Connected) {ε : ℝ≥0} (hLG : G.DiagLB ε)
    {df : ℝ} (hdf : 0 < df) (hV : G.VolGrowth df) {p α : ℝ} (hp : 1 ≤ p) :
    PropP (G.tensor G).m (G.tensor G).heatK p α ↔ PropP G.m G.heatK p α :=
  ⟨fun h => G.propP_of_tensor G hGc hdf hV hp h, fun h => G.propP_tensor G hLG hLG hp h h⟩


/-- Critical exponents (and their attainment) are preserved by `G ↦ G ⊗ G`. -/
theorem critH_tensor_self [Nonempty V] (hGc : G.Connected) {ε : ℝ≥0} (hLG : G.DiagLB ε)
    {df : ℝ} (hdf : 0 < df) (hV : G.VolGrowth df) {p : ℝ} (hp : 1 ≤ p) :
    (G.tensor G).critH p = G.critH p := by
  unfold critH
  congr 1
  ext α
  simp only [Set.mem_setOf_eq, G.propP_tensor_self_iff hGc hLG hdf hV hp]

/-- [T1] `prop:critical-tensor`, ball-averaged functionals, under (LB) and (SG_{d_f,d_w})
(via `prop:critical-comparison` on both graphs). -/
theorem ballAdmissible_tensor_self_iff [Nonempty V] (hGc : G.Connected) {ε : ℝ≥0}
    (hLG : G.DiagLB ε) {df dw : ℝ} (hSG : G.SubGaussian df dw) {p a : ℝ} (hp : 1 ≤ p)
    (ha : 0 ≤ a) : (G.tensor G).BallAdmissible p a ↔ G.BallAdmissible p a := by
  have hdw0 : 0 < dw := by linarith [hSG.2.1]
  have hTc := G.tensor_connected G hGc hGc hLG hLG
  have hTL := G.tensor_DiagLB G hLG hLG
  have hTS := G.tensor_SG G hGc hGc hLG hLG hSG hSG
  have hα : 0 ≤ a / dw := div_nonneg ha hdw0.le
  have e : dw * (a / dw) = a := mul_div_cancel₀ _ hdw0.ne'
  have h1 := (G.tensor G).critical_comparison hTc hTL hTS hp hα
  have h2 := G.critical_comparison hGc hLG hSG hp hα
  rw [e] at h1 h2
  rw [← h1, ← h2]
  exact G.propP_tensor_self_iff hGc hLG hSG.1 (G.volGrowth_of_SG hLG hSG) hp

theorem critB_tensor_self [Nonempty V] (hGc : G.Connected) {ε : ℝ≥0} (hLG : G.DiagLB ε)
    {df dw : ℝ} (hSG : G.SubGaussian df dw) {p : ℝ} (hp : 1 ≤ p) :
    (G.tensor G).critB p = G.critB p := by
  unfold critB
  congr 1
  ext a
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨ha, h⟩
    exact ⟨ha, (G.ballAdmissible_tensor_self_iff hGc hLG hSG hp ha).mp h⟩
  · rintro ⟨ha, h⟩
    exact ⟨ha, (G.ballAdmissible_tensor_self_iff hGc hLG hSG hp ha).mpr h⟩

/-- [T2] `eq:critical-product-GN` (the exceptional case `(N,p,d_f,d_w) = (2,2,1,2)` of
`cor:strongly-recurrent-products`): if `G` is connected with (LB) and (SG_{1,2}), then on
`G ⊗ G`, for `2 < q < ∞`, `‖F‖_q ≤ C ‖∇₂ F‖₂^{1-2/q} ‖F‖₂^{2/q}` for `F ∈ ℓ²`.
Only Theorem A at `p = 2` is needed (`α = 1/2 = δ/2` with `δ = 2 d_f/d_w = 1`). -/
theorem critical_product_gn (hG : G.Connected) {ε : ℝ≥0} (hLG : G.DiagLB ε)
    (hSG : G.SubGaussian 1 2) {q : ℝ} (hq : 2 < q) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ F : V × V → ℝ, MemEllp (G.tensor G).m 2 F →
      ellpNorm (G.tensor G).m q F ≤
        C * (G.tensor G).gradNorm 2 F ^ (1 - 2 / q) * ellpNorm (G.tensor G).m 2 F ^ (2 / q) := by
  have hLB := G.tensor_DiagLB G hLG hLG
  have hSG2 := G.tensor_SG G hG hG hLG hLG hSG hSG
  have hP : PropP (G.tensor G).m (G.tensor G).heatK 2 (1 / 2) :=
    ((G.tensor G).thmA_weakMonotone (by norm_num) hLB (fun h => absurd h (lt_irrefl 2))).propP
      |>.mono (by norm_num [min_self])
  exact (G.tensor G).gn_heat_critical_ellp hLB hSG2 (by norm_num) (by norm_num)
    (by norm_num) hP (by norm_num) hq

/-- [T2] `eq:critical-product-logarithmic`: in the exceptional case `(d_f,d_w) = (1,2)`, on
`G ⊗ G`, for `F` supported in a finite `Ω`,
`‖F‖_∞ ≤ C ‖∇₂ F‖₂ [log(e m₂(Ω)/m_*)]^{1/2}`, with `m_* ≤ inf m₂`. -/
theorem critical_product_log (hG : G.Connected) {ε : ℝ≥0} (hLG : G.DiagLB ε)
    (hSG : G.SubGaussian 1 2) :
    ∃ C m₀ : ℝ, 0 ≤ C ∧ 0 < m₀ ∧ (∀ x, m₀ ≤ ((G.tensor G).m x : ℝ)) ∧
      ∀ (F : V × V → ℝ) (Ω : Finset (V × V)), (∀ x, F x ≠ 0 → x ∈ Ω) →
        (G.tensor G).gradNorm 2 F ≠ ⊤ → ∀ x, F x ≠ 0 →
          |F x| ≤ C * ((G.tensor G).gradNorm 2 F).toReal *
            Real.log (Real.exp 1 * (∑ y ∈ Ω, ((G.tensor G).m y : ℝ)) / m₀) ^ ((2 - 1) / (2 : ℝ)) := by
  have hLB := G.tensor_DiagLB G hLG hLG
  have hSG2 := G.tensor_SG G hG hG hLG hLG hSG hSG
  obtain ⟨m₀, hm₀, hmle⟩ := (G.tensor G).mass_lower_of_SG hLB hSG2
  obtain ⟨c₁, hc₁, hU⟩ := (G.tensor G).heatK_ultra hSG2
  have hP : PropP (G.tensor G).m (G.tensor G).heatK 2 (1 / 2) :=
    ((G.tensor G).thmA_weakMonotone (by norm_num) hLB (fun h => absurd h (lt_irrefl 2))).propP
      |>.mono (by norm_num [min_self])
  obtain ⟨C, hC0, hC⟩ := critical_logarithmic (m := (G.tensor G).m) (k := (G.tensor G).heatK)
    (G.tensor G).heatK_isAveraging (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (2 : ℝ) * (1 / 2) = (1 + 1) / 2) hc₁ hU (by exact_mod_cast hm₀ : (0 : ℝ) < m₀)
    (fun x => by exact_mod_cast hmle x) hP
  refine ⟨C, m₀, hC0, by exact_mod_cast hm₀, fun x => by exact_mod_cast hmle x,
    fun F Ω hF hN x hx => ?_⟩
  have hN' : (G.tensor G).NH 2 1 F ≠ ⊤ := by rw [(G.tensor G).NH_one (by norm_num)]; exact hN
  have h := hC F Ω hF hN' x hx
  rwa [show Nfun (G.tensor G).m (G.tensor G).heatK 2 1 F = (G.tensor G).gradNorm 2 F from
    (G.tensor G).NH_one (by norm_num) F] at h

end TensorCrit

section Poincare

variable {V : Type} [DecidableEq V] (G : WeightedGraph V)

/-- Local Poincaré inequality `eq:critical-local-Poincare`, in the (weaker) form with an
arbitrary constant `a` in place of the ball mean `f_B`:
`∑_{z ∈ B(w,r)} |f(z) - a|^p m(z) ≤ C r^{pσ} ∑_{z ∈ B(w,Ar)} |∇_p f(z)|^p m(z)`. -/
def LocalPoincare (p σ A : ℝ) : Prop :=
  ∃ CP : ℝ, 0 ≤ CP ∧ ∀ (f : V → ℝ) (w : V) (r : ℝ), 1 ≤ r → ∃ a : ℝ,
    ∑' z, (if (G.dist w z : ℝ) ≤ r then ENNReal.ofReal |f z - a| ^ p * (G.m z : ℝ≥0∞) else 0) ≤
      ENNReal.ofReal (CP * r ^ (p * σ)) * ∑' z, (if (G.dist w z : ℝ) ≤ A * r then
        ∑' y, (G.c z y : ℝ≥0∞) * ENNReal.ofReal |f z - f y| ^ p else 0)

theorem ite_eq_ind_mul (P : Prop) [Decidable P] (X : ℝ≥0∞) :
    (if P then X else 0) = (if P then 1 else 0) * X := by
  split_ifs <;> simp

theorem rpow_sub_le_two {p : ℝ} (hp : 1 ≤ p) (s t a : ℝ) :
    ENNReal.ofReal |s - t| ^ p ≤
      2 ^ (p - 1) * (ENNReal.ofReal |s - a| ^ p + ENNReal.ofReal |t - a| ^ p) := by
  have hp0 : 0 < p := by linarith
  have h1 : |s - t| ≤ |s - a| + |t - a| := by
    calc |s - t| = |(s - a) + (a - t)| := by congr 1; ring
      _ ≤ |s - a| + |a - t| := abs_add_le _ _
      _ = |s - a| + |t - a| := by rw [abs_sub_comm a t]
  calc ENNReal.ofReal |s - t| ^ p ≤ (ENNReal.ofReal |s - a| + ENNReal.ofReal |t - a|) ^ p := by
        rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
        exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal h1) hp0.le
    _ ≤ 2 ^ (p - 1) * (ENNReal.ofReal |s - a| ^ p + ENNReal.ofReal |t - a| ^ p) :=
        ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp

/-- [T1] `prop:critical-Poincare`, direct half: under (V_{d_f}), a local Poincaré inequality
with exponent `σ` makes `σ` admissible for the ball averaged functionals. The maximal-net
covering of the paper is replaced by averaging over the centre `w ∈ B(x,r)`. -/
theorem ballAdmissible_of_poincare (hconn : G.Connected) {df : ℝ} (hdf : 0 < df)
    (hV : G.VolGrowth df) {p σ A : ℝ} (hp : 1 ≤ p) (hA : 1 ≤ A) (hP : G.LocalPoincare p σ A) :
    G.BallAdmissible p σ := by
  have hp0 : 0 < p := by linarith
  obtain ⟨cV, CV, hcV, hVol⟩ := hV
  obtain ⟨CP, hCP0, hCP⟩ := hP
  have hcV' : (0 : ℝ) < cV := by exact_mod_cast hcV
  set K : ℝ := (2 : ℝ) ^ p * ((CV : ℝ) / cV) * (CP * 2 ^ (p * σ)) * (CV * (2 * A) ^ df) / cV
    with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨(K ^ (1 / p)).toNNReal, fun f hf r hr => ?_⟩
  have hr0 : 0 < r := by linarith
  choose a ha using fun w => hCP f w (2 * r) (by linarith)
  set I : ℝ → V → V → ℝ≥0∞ := fun s u v => if (G.dist u v : ℝ) ≤ s then 1 else 0 with hI
  have hIsymm : ∀ s u v, I s u v = I s v u := fun s u v => by simp only [hI, G.dist_comm' u v]
  have hImono : ∀ {s t : ℝ}, s ≤ t → ∀ u v, I s u v ≤ I t u v := by
    intro s t hst u v
    simp only [hI]
    split_ifs with h1 h2 <;> first | exact le_rfl | exact zero_le | exact absurd (h1.trans hst) h2
  have hItri : ∀ x w y, I r x w * I r x y ≤ I (2 * r) w y * I r y x := by
    intro x w y
    simp only [hI]
    by_cases h1 : (G.dist x w : ℝ) ≤ r
    · by_cases h2 : (G.dist x y : ℝ) ≤ r
      · have t := G.dist_triangle hconn w x y
        rw [G.dist_comm' w x] at t
        have t' : (G.dist w y : ℝ) ≤ G.dist x w + G.dist x y := by exact_mod_cast t
        rw [if_pos h1, if_pos h2, if_pos (by linarith), if_pos (by rw [G.dist_comm']; exact h2)]
      · rw [if_neg h2, mul_zero]
        exact zero_le
    · rw [if_neg h1, zero_mul]
      exact zero_le
  have hVolI : ∀ u s, G.Vol u s = ∑' v, I s u v * (G.m v : ℝ≥0∞) := fun u s => by
    rw [G.Vol_eq_tsum]
    exact tsum_congr fun v => ite_eq_ind_mul _ _
  have hVup : ∀ u (s : ℝ), 1 ≤ s → ∑' v, I s u v * (G.m v : ℝ≥0∞) ≤
      ENNReal.ofReal (CV * s ^ df) := fun u s hs => by
    rw [← hVolI, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_coe_nnreal]
    exact (hVol u s hs).2
  have hVlow : ∀ u, ENNReal.ofReal (cV * r ^ df) ≤ ∑' v, I r u v * (G.m v : ℝ≥0∞) := fun u => by
    rw [← hVolI, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_coe_nnreal]
    exact (hVol u r hr).1
  -- notation
  set D : V → V → ℝ≥0∞ := fun x y => ENNReal.ofReal |f x - f y| ^ p with hD
  set E : V → V → ℝ≥0∞ := fun w z => ENNReal.ofReal |f z - a w| ^ p with hE
  set g : V → ℝ≥0∞ := fun z => ∑' y, (G.c z y : ℝ≥0∞) * D z y with hg
  set Ψ : ℝ≥0∞ := ∑' w, (G.m w : ℝ≥0∞) * ∑' z, I (2 * r) w z * (E w z * G.m z) with hΨ
  -- the Poincaré step
  have hΨle : Ψ ≤ ENNReal.ofReal (CP * (2 * r) ^ (p * σ)) * ENNReal.ofReal (CV * (A * (2 * r)) ^ df) *
      ∑' z, g z := by
    have hw : ∀ w, ∑' z, I (2 * r) w z * (E w z * G.m z) ≤
        ENNReal.ofReal (CP * (2 * r) ^ (p * σ)) * ∑' z, I (A * (2 * r)) w z * g z := by
      intro w
      calc ∑' z, I (2 * r) w z * (E w z * G.m z)
          = ∑' z, (if (G.dist w z : ℝ) ≤ 2 * r then
              ENNReal.ofReal |f z - a w| ^ p * (G.m z : ℝ≥0∞) else 0) :=
            tsum_congr fun z => (ite_eq_ind_mul _ _).symm
        _ ≤ _ := ha w
        _ = _ := by
            congr 1
            exact tsum_congr fun z => ite_eq_ind_mul _ _
    calc Ψ ≤ ∑' w, (G.m w : ℝ≥0∞) * (ENNReal.ofReal (CP * (2 * r) ^ (p * σ)) *
          ∑' z, I (A * (2 * r)) w z * g z) :=
          tsum_le_tsum fun w => mul_le_mul_of_nonneg_left (hw w) (by positivity)
      _ = ENNReal.ofReal (CP * (2 * r) ^ (p * σ)) *
          ∑' z, g z * ∑' w, I (A * (2 * r)) z w * (G.m w : ℝ≥0∞) := by
          simp_rw [← ENNReal.tsum_mul_left]
          rw [ENNReal.tsum_comm]
          refine tsum_congr fun z => tsum_congr fun w => ?_
          rw [hIsymm _ z w]
          ring
      _ ≤ ENNReal.ofReal (CP * (2 * r) ^ (p * σ)) *
          ∑' z, g z * ENNReal.ofReal (CV * (A * (2 * r)) ^ df) := by
          gcongr with z
          exact hVup z _ (by nlinarith)
      _ = _ := by rw [ENNReal.tsum_mul_right]; ring
  -- the averaging step
  have hX : ENNReal.ofReal (cV * r ^ df) * G.Xfun p r f ≤
      2 ^ p * ENNReal.ofReal (CV * r ^ df) * Ψ := by
    have hXI : G.Xfun p r f = ∑' x, ∑' y, I r x y * (D x y * ((G.m x : ℝ≥0∞) * G.m y)) := by
      unfold Xfun
      exact tsum_congr fun x => tsum_congr fun y => ite_eq_ind_mul _ _
    have hpt : ∀ x y, ENNReal.ofReal (cV * r ^ df) * (I r x y * (D x y * ((G.m x : ℝ≥0∞) * G.m y))) ≤
        2 ^ (p - 1) * (∑' w, I r x w * G.m w * I r x y * G.m x * G.m y * E w x +
          ∑' w, I r x w * G.m w * I r x y * G.m x * G.m y * E w y) := by
      intro x y
      calc ENNReal.ofReal (cV * r ^ df) * (I r x y * (D x y * ((G.m x : ℝ≥0∞) * G.m y)))
          ≤ (∑' w, I r x w * (G.m w : ℝ≥0∞)) * (I r x y * (D x y * ((G.m x : ℝ≥0∞) * G.m y))) :=
            mul_le_mul_of_nonneg_right (hVlow x) (by positivity)
        _ = ∑' w, I r x w * G.m w * I r x y * G.m x * G.m y * D x y := by
            rw [← ENNReal.tsum_mul_right]
            exact tsum_congr fun w => by ring
        _ ≤ ∑' w, I r x w * G.m w * I r x y * G.m x * G.m y *
              (2 ^ (p - 1) * (E w x + E w y)) :=
            tsum_le_tsum fun w => mul_le_mul_of_nonneg_left (rpow_sub_le_two hp _ _ _)
              (by positivity)
        _ = _ := by
            rw [← ENNReal.tsum_add, ← ENNReal.tsum_mul_left]
            exact tsum_congr fun w => by ring
    have hS1 : ∑' x, ∑' y, ∑' w, I r x w * G.m w * I r x y * G.m x * G.m y * E w x ≤
        ENNReal.ofReal (CV * r ^ df) * Ψ := by
      calc ∑' x, ∑' y, ∑' w, I r x w * G.m w * I r x y * G.m x * G.m y * E w x
          = ∑' x, ∑' w, I r x w * G.m w * G.m x * E w x * ∑' y, I r x y * (G.m y : ℝ≥0∞) := by
            refine tsum_congr fun x => ?_
            rw [ENNReal.tsum_comm]
            refine tsum_congr fun w => ?_
            rw [← ENNReal.tsum_mul_left]
            exact tsum_congr fun y => by ring
        _ ≤ ∑' x, ∑' w, I r x w * G.m w * G.m x * E w x * ENNReal.ofReal (CV * r ^ df) := by
            gcongr with x w
            exact hVup x r hr
        _ = ENNReal.ofReal (CV * r ^ df) *
            ∑' w, (G.m w : ℝ≥0∞) * ∑' x, I r w x * (E w x * G.m x) := by
            rw [ENNReal.tsum_comm, ← ENNReal.tsum_mul_left]
            refine tsum_congr fun w => ?_
            rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
            exact tsum_congr fun x => by rw [hIsymm r x w]; ring
        _ ≤ ENNReal.ofReal (CV * r ^ df) * Ψ := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            refine tsum_le_tsum fun w => mul_le_mul_of_nonneg_left
              (tsum_le_tsum fun x => ?_) (by positivity)
            exact mul_le_mul_of_nonneg_right (hImono (by linarith) w x) (by positivity)
    have hS2 : ∑' x, ∑' y, ∑' w, I r x w * G.m w * I r x y * G.m x * G.m y * E w y ≤
        ENNReal.ofReal (CV * r ^ df) * Ψ := by
      calc ∑' x, ∑' y, ∑' w, I r x w * G.m w * I r x y * G.m x * G.m y * E w y
          ≤ ∑' x, ∑' y, ∑' w, I (2 * r) w y * I r y x * G.m w * G.m x * G.m y * E w y := by
            refine tsum_le_tsum fun x => tsum_le_tsum fun y => tsum_le_tsum fun w => ?_
            calc I r x w * G.m w * I r x y * G.m x * G.m y * E w y
                = (I r x w * I r x y) * (G.m w * G.m x * G.m y * E w y) := by ring
              _ ≤ (I (2 * r) w y * I r y x) * (G.m w * G.m x * G.m y * E w y) :=
                  mul_le_mul_of_nonneg_right (hItri x w y) (by positivity)
              _ = _ := by ring
        _ = ∑' w, ∑' y, I (2 * r) w y * G.m w * G.m y * E w y *
              ∑' x, I r y x * (G.m x : ℝ≥0∞) := by
            rw [ENNReal.tsum_comm]
            calc ∑' y, ∑' x, ∑' w, I (2 * r) w y * I r y x * G.m w * G.m x * G.m y * E w y
                = ∑' y, ∑' w, ∑' x, I (2 * r) w y * I r y x * G.m w * G.m x * G.m y * E w y :=
                  tsum_congr fun y => ENNReal.tsum_comm
              _ = ∑' w, ∑' y, ∑' x, I (2 * r) w y * I r y x * G.m w * G.m x * G.m y * E w y :=
                  ENNReal.tsum_comm
              _ = _ := by
                  refine tsum_congr fun w => tsum_congr fun y => ?_
                  rw [← ENNReal.tsum_mul_left]
                  exact tsum_congr fun x => by ring
        _ ≤ ∑' w, ∑' y, I (2 * r) w y * G.m w * G.m y * E w y * ENNReal.ofReal (CV * r ^ df) := by
            gcongr with w y
            exact hVup y r hr
        _ = ENNReal.ofReal (CV * r ^ df) * Ψ := by
            rw [hΨ, ← ENNReal.tsum_mul_left]
            refine tsum_congr fun w => ?_
            rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
            exact tsum_congr fun y => by ring
    calc ENNReal.ofReal (cV * r ^ df) * G.Xfun p r f
        = ∑' x, ∑' y, ENNReal.ofReal (cV * r ^ df) *
            (I r x y * (D x y * ((G.m x : ℝ≥0∞) * G.m y))) := by
          rw [hXI, ← ENNReal.tsum_mul_left]
          exact tsum_congr fun x => by rw [← ENNReal.tsum_mul_left]
      _ ≤ ∑' x, ∑' y, 2 ^ (p - 1) * (∑' w, I r x w * G.m w * I r x y * G.m x * G.m y * E w x +
            ∑' w, I r x w * G.m w * I r x y * G.m x * G.m y * E w y) :=
          tsum_le_tsum fun x => tsum_le_tsum fun y => hpt x y
      _ = 2 ^ (p - 1) * (∑' x, ∑' y, ∑' w, I r x w * G.m w * I r x y * G.m x * G.m y * E w x +
            ∑' x, ∑' y, ∑' w, I r x w * G.m w * I r x y * G.m x * G.m y * E w y) := by
          rw [← ENNReal.tsum_add, ← ENNReal.tsum_mul_left]
          refine tsum_congr fun x => ?_
          rw [← ENNReal.tsum_add, ← ENNReal.tsum_mul_left]
      _ ≤ 2 ^ (p - 1) * (ENNReal.ofReal (CV * r ^ df) * Ψ + ENNReal.ofReal (CV * r ^ df) * Ψ) := by
          gcongr
      _ = 2 ^ p * ENNReal.ofReal (CV * r ^ df) * Ψ := by
          have h2 : (2 : ℝ≥0∞) ^ p = 2 ^ (p - 1) * 2 ^ (1 : ℝ) := by
            rw [← ENNReal.rpow_add _ _ (by norm_num) (by norm_num)]
            congr 1
            ring
          rw [h2, ENNReal.rpow_one]
          ring
  -- combine
  have hB := G.Bfun_rpow_le hp0 (L := ENNReal.ofReal (cV * r ^ df)) (fun x => by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_coe_nnreal]
    exact (hVol x r hr).1) f
  have hL0 : ENNReal.ofReal (cV * r ^ df) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    positivity
  have hXle : G.Xfun p r f ≤ (ENNReal.ofReal (cV * r ^ df))⁻¹ *
      (2 ^ p * ENNReal.ofReal (CV * r ^ df) * Ψ) := by
    calc G.Xfun p r f = (ENNReal.ofReal (cV * r ^ df))⁻¹ *
          (ENNReal.ofReal (cV * r ^ df) * G.Xfun p r f) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hL0 ENNReal.ofReal_ne_top, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left hX (by positivity)
  have hpow : G.Bfun p r f ^ p ≤ ENNReal.ofReal (K * r ^ (p * σ)) * G.gradNorm p f ^ p := by
    rw [G.gradNorm_rpow_eq hp0]
    have hgdef : ∑' x, ∑' y, (G.c x y : ℝ≥0∞) * ENNReal.ofReal |f x - f y| ^ p = ∑' z, g z := rfl
    rw [hgdef]
    refine hB.trans ((mul_le_mul_of_nonneg_left hXle (by positivity)).trans ?_)
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hΨle (by positivity)) (by positivity)) (by positivity)).trans
      (le_of_eq ?_)
    have h2p : (2 : ℝ≥0∞) ^ p = ENNReal.ofReal (2 ^ p) := by
      rw [← ENNReal.ofReal_ofNat 2, ENNReal.ofReal_rpow_of_nonneg (by norm_num) hp0.le]
    rw [h2p, ← ENNReal.ofReal_inv_of_pos (by positivity)]
    simp only [← mul_assoc]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    have e1 : (2 * r) ^ (p * σ) = 2 ^ (p * σ) * r ^ (p * σ) :=
      Real.mul_rpow (by norm_num) hr0.le
    have e2 : (A * 2 * r) ^ df = (2 * A) ^ df * r ^ df := by
      rw [show A * 2 * r = (2 * A) * r by ring, Real.mul_rpow (by positivity) hr0.le]
    rw [e1, e2, hK]
    have : (0 : ℝ) < r ^ df := by positivity
    field_simp
    try ring
  have h := rpow_root_le hp0 (by positivity) hpow
  refine h.trans (le_of_eq ?_)
  rw [Real.mul_rpow hK0 (by positivity), ← Real.rpow_mul hr0.le,
    show p * σ * (1 / p) = σ by field_simp, ENNReal.ofReal_mul (by positivity)]
  rfl

/-- [T1] `prop:critical-Poincare`, both halves: local Poincaré with exponent `σ` and cutoff
functions as in `eq:critical-cutoffs` give `α_p^B = σ`, attained. -/
theorem critB_eq_of_poincare_cutoffs (hconn : G.Connected) {df : ℝ} (hdf : 0 < df)
    (hV : G.VolGrowth df) {p σ A : ℝ} (hp : 1 ≤ p) (hA : 1 ≤ A) (hσ : 0 ≤ σ)
    (hP : G.LocalPoincare p σ A) {c Cc : ℝ} (hc : 0 < c) (hCc : 0 < Cc)
    (hcut : ∀ K : ℝ, ∃ R : ℝ, K ≤ R ∧ 1 ≤ R ∧ ∃ (f : V → ℝ) (S : Finset V),
      (∀ x, f x ≠ 0 → x ∈ S) ∧ ∑ x ∈ S, (G.m x : ℝ) ≤ Cc * R ^ df ∧
      c * R ^ df ≤ ∑ x ∈ S, |f x| ^ p * (G.m x : ℝ) ∧
      G.gradNorm p f ≤ ENNReal.ofReal (Cc * R ^ (df / p - σ))) :
    G.BallAdmissible p σ ∧ G.critB p = σ := by
  have hB := G.ballAdmissible_of_poincare hconn hdf hV hp hA hP
  refine ⟨hB, le_antisymm (G.critB_le hσ hB) (G.le_critB hσ hB fun b _ hb => ?_)⟩
  exact G.le_of_ballAdmissible_of_cutoffs hdf hV hp hb hc hCc hcut

end Poincare

section Gaussian

variable {V : Type} [DecidableEq V] (G : WeightedGraph V)

/-- [T1] `thm:cayley-WM`, abstract form: under (LB), Gaussian estimates (SG_{D,2}) and
(wBE(1)) (for Cayley graphs these are Hebisch–Saloff-Coste, T3), for every `1 ≤ p < ∞`:
(WM_{p,1/2}), `α_p^H = 1/2`, `1` is ball-admissible and `α_p^B = 1`. For `1 < p ≤ 2` the
interpolation hypothesis `RieszThorinHyp` is used; for `p > 2`, `NPSSBound p` (Theorem A). -/
theorem gaussian_WM [Nonempty V] (hconn : G.Connected) {ε : ℝ≥0} (hLB : G.DiagLB ε) {D : ℝ}
    (hSG : G.SubGaussian D 2) (hwBE : G.WeakBE 2 1) {p : ℝ} (hp : 1 ≤ p)
    (hRT : 1 < p → p ≤ 2 → RieszThorinHyp) (hN : 2 < p → NPSSBound p) :
    WeakMonotone G.m G.heatK p (1 / 2) ∧ G.critH p = 1 / 2 ∧ G.BallAdmissible p 1 ∧
      G.critB p = 1 := by
  have hp0 : 0 < p := by linarith
  have hWM : WeakMonotone G.m G.heatK p (1 / 2) := by
    rcases le_or_gt p 2 with hp2 | hp2
    · have h := G.heat_weakMonotone_beta hconn hLB hSG (le_refl 2) one_pos (by norm_num) hwBE
        hp hp2 (fun h => hRT h hp2)
      have e : beta p 1 2 = 1 / 2 := by
        unfold beta
        field_simp
        ring
      rwa [e] at h
    · have h := G.thmA_weakMonotone hp hLB hN
      rwa [min_eq_right hp2.le] at h
  have hlow : ∀ β : ℝ, 0 ≤ β → PropP G.m G.heatK p β → 1 / 2 ≤ β := fun β hβ hP =>
    G.inv_dw_le_of_propP hconn hLB hSG hp hβ hP
  have hB : G.BallAdmissible p 1 := by
    have h := (G.critical_comparison hconn hLB hSG hp (by norm_num : (0 : ℝ) ≤ 1 / 2)).mp
      hWM.propP
    rwa [show (2 : ℝ) * (1 / 2) = 1 by norm_num] at h
  refine ⟨hWM, le_antisymm (G.critH_le (by norm_num) hWM.propP)
    (G.le_critH (by norm_num) hWM.propP hlow), hB, le_antisymm (G.critB_le zero_le_one hB)
    (G.le_critB zero_le_one hB fun b _ hb => ?_)⟩
  exact G.one_le_of_ballAdmissible hconn hSG.1 (G.volGrowth_of_SG hLB hSG) hp hb

/-- Group Sobolev inequality (`sec:examples-cayley`): under the hypotheses of `gaussian_WM`,
`‖f‖_{pD/(D-p)} ≤ C ‖∇_p f‖_p` for `1 ≤ p < D`. -/
theorem gaussian_sobolev [Nonempty V] (hconn : G.Connected) {ε : ℝ≥0} (hLB : G.DiagLB ε)
    {D : ℝ} (hSG : G.SubGaussian D 2) (hwBE : G.WeakBE 2 1) {p : ℝ} (hp : 1 ≤ p) (hpD : p < D)
    (hRT : 1 < p → p ≤ 2 → RieszThorinHyp) (hN : 2 < p → NPSSBound p) :
    ∃ C : ℝ≥0, ∀ f : V → ℝ, MemEllp G.m p f →
      ellpNorm G.m (p * D / (D - p)) f ≤ C * G.gradNorm p f := by
  obtain ⟨hWM, -⟩ := G.gaussian_WM hconn hLB hSG hwBE hp hRT hN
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

/-- The lazy Cayley graph of `sec:examples-cayley`: `c_{xx} = 1/2`, `c_{x,xa} = 1/(2|S|)` for
`a ∈ S`, so that `m ≡ 1` and `P f(x) = f(x)/2 + (2|S|)⁻¹ ∑_{a ∈ S} f(xa)`. -/
def cayley (S : Finset Γ) (hS1 : (1 : Γ) ∉ S) (hSs : ∀ a ∈ S, a⁻¹ ∈ S) :
    WeightedGraph Γ where
  c x y := if x = y then 1 / 2 else if x⁻¹ * y ∈ S then 1 / (2 * S.card) else 0
  symm x y := by
    by_cases h : x = y
    · subst h
      rfl
    rw [if_neg h, if_neg (Ne.symm h)]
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
  rw [Finset.sum_insert hxnot, if_pos rfl]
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
    rw [if_neg hne1, if_pos (by simpa using ha)]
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
  rw [if_pos rfl]

/-- [T1] `thm:cayley-WM`: for the lazy Cayley graph of a group of polynomial growth with
connected Cayley graph, given the Gaussian heat kernel and gradient estimates of
Hebisch–Saloff-Coste (as the T3 hypotheses `SubGaussian D 2` and `WeakBE 2 1`):
`α_p^H = 1/2` and `α_p^B = 1`, attained, with (WM_{p,1/2}). -/
theorem cayley_WM (S : Finset Γ) (hS1 : (1 : Γ) ∉ S) (hSs : ∀ a ∈ S, a⁻¹ ∈ S)
    (hne : S.Nonempty) (hconn : (cayley S hS1 hSs).Connected) {D : ℝ}
    (hSG : (cayley S hS1 hSs).SubGaussian D 2) (hwBE : (cayley S hS1 hSs).WeakBE 2 1) {p : ℝ}
    (hp : 1 ≤ p) (hRT : 1 < p → p ≤ 2 → RieszThorinHyp) (hN : 2 < p → NPSSBound p) :
    WeakMonotone (cayley S hS1 hSs).m (cayley S hS1 hSs).heatK p (1 / 2) ∧
      (cayley S hS1 hSs).critH p = 1 / 2 ∧ (cayley S hS1 hSs).BallAdmissible p 1 ∧
      (cayley S hS1 hSs).critB p = 1 := by
  haveI : Nonempty Γ := ⟨1⟩
  exact (cayley S hS1 hSs).gaussian_WM hconn (cayley_DiagLB S hS1 hSs hne) hSG hwBE hp hRT hN

end Cayley

section RoughIsom

variable {V : Type} [DecidableEq V] (G : WeightedGraph V)

theorem m_le_Vol (x : V) {r : ℝ} (hr : 0 ≤ r) : (G.m x : ℝ≥0∞) ≤ G.Vol x r := by
  rw [G.Vol_eq_tsum]
  refine le_trans (le_of_eq ?_) (ENNReal.le_tsum x)
  rw [if_pos (by rw [dist_self']; push_cast; exact hr)]

/-- `ℬ_{p,r}` as a weighted pair sum. -/
theorem Bfun_rpow_pair {p : ℝ} (hp : 0 < p) (r : ℝ) (u : V → ℝ) :
    G.Bfun p r u ^ p = ∑' x, ∑' y, ENNReal.ofReal |u x - u y| ^ p *
      ((G.m x : ℝ≥0∞) / G.Vol x r * (if (G.dist x y : ℝ) ≤ r then (G.m y : ℝ≥0∞) else 0)) := by
  rw [G.Bfun_rpow p r hp]
  refine tsum_congr fun x => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun y => ?_
  split_ifs <;> ring

theorem wsum2_Lp_le {ι : Type*} {p : ℝ} (hp : 1 ≤ p) (w : ι → ι → ℝ≥0∞) (a b c : ι → ι → ℝ)
    (h : ∀ x y, |a x y| ≤ |b x y| + |c x y|) :
    (∑' x, ∑' y, ENNReal.ofReal |a x y| ^ p * w x y) ^ (1 / p) ≤
      (∑' x, ∑' y, ENNReal.ofReal |b x y| ^ p * w x y) ^ (1 / p) +
        (∑' x, ∑' y, ENNReal.ofReal |c x y| ^ p * w x y) ^ (1 / p) := by
  have e : ∀ F : ι → ι → ℝ, ∑' x, ∑' y, ENNReal.ofReal |F x y| ^ p * w x y =
      ∑' q : ι × ι, ENNReal.ofReal |F q.1 q.2| ^ p * w q.1 q.2 := fun F =>
    tsum_tsum_eq_prod (fun x y => ENNReal.ofReal |F x y| ^ p * w x y)
  rw [e a, e b, e c]
  exact wsum_Lp_le (ι := ι × ι) hp _ _ _ _ (fun q => h q.1 q.2)

/-- Minkowski's inequality for `ℬ_{p,r}`. -/
theorem Bfun_add_le {p : ℝ} (hp : 1 ≤ p) (r : ℝ) (u v : V → ℝ) :
    G.Bfun p r (u + v) ≤ G.Bfun p r u + G.Bfun p r v := by
  have hp0 : 0 < p := by linarith
  have hroot : ∀ w : V → ℝ, G.Bfun p r w = (G.Bfun p r w ^ p) ^ (1 / p) := fun w => by
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
  rw [hroot (u + v), hroot u, hroot v, G.Bfun_rpow_pair hp0, G.Bfun_rpow_pair hp0,
    G.Bfun_rpow_pair hp0]
  exact wsum2_Lp_le hp (fun x y => (G.m x : ℝ≥0∞) / G.Vol x r *
    (if (G.dist x y : ℝ) ≤ r then (G.m y : ℝ≥0∞) else 0))
    (fun x y => (u + v) x - (u + v) y) (fun x y => u x - u y) (fun x y => v x - v y)
    (fun x y => by
      show |(u + v) x - (u + v) y| ≤ |u x - u y| + |v x - v y|
      calc |(u + v) x - (u + v) y| = |(u x - u y) + (v x - v y)| := by
            simp only [Pi.add_apply]; congr 1; ring
        _ ≤ _ := abs_add_le _ _)

/-- `ℬ_{p,r}(u) ≤ C ‖u‖_p` under `(V_{d_f})`, uniformly in `r ≥ 1`. -/
theorem Bfun_le_ellp {df : ℝ} (hV : G.VolGrowth df) {p : ℝ} (hp : 1 ≤ p) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (u : V → ℝ) (r : ℝ), 1 ≤ r → G.Bfun p r u ≤ C * ellpNorm G.m p u := by
  have hp0 : 0 < p := by linarith
  obtain ⟨cV, CV, hcV, hVol⟩ := hV
  have hcV0 : (cV : ℝ≥0∞) ≠ 0 := by exact_mod_cast hcV.ne'
  set K : ℝ≥0∞ := 2 ^ (p - 1) * (1 + (CV : ℝ≥0∞) / cV) with hK
  have hKt : K ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith)
    (by norm_num)) (ENNReal.add_ne_top.mpr ⟨by norm_num, ENNReal.div_ne_top ENNReal.coe_ne_top
      hcV0⟩)
  refine ⟨K ^ (1 / p), ENNReal.rpow_ne_top_of_nonneg (by positivity) hKt, fun u r hr => ?_⟩
  have hr0 : 0 < r := by linarith
  have hV0 : ∀ x, G.Vol x r ≠ 0 := fun x => by
    have := (hVol x r hr).1
    exact (lt_of_lt_of_le (ENNReal.mul_pos hcV0 (by simpa using Real.rpow_pos_of_pos hr0 df))
      this).ne'
  have hVt : ∀ x, G.Vol x r ≠ ⊤ := fun x => ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top) (hVol x r hr).2
  have hpow : G.Bfun p r u ^ p ≤ K * ellpNorm G.m p u ^ p := by
    rw [G.Bfun_rpow_pair hp0, ellpNorm_rpow _ hp0]
    set w : V → V → ℝ≥0∞ := fun x y => (G.m x : ℝ≥0∞) / G.Vol x r *
      (if (G.dist x y : ℝ) ≤ r then (G.m y : ℝ≥0∞) else 0) with hw
    have h1 : ∀ x y, ENNReal.ofReal |u x - u y| ^ p * w x y ≤
        2 ^ (p - 1) * (ENNReal.ofReal |u x| ^ p * w x y + ENNReal.ofReal |u y| ^ p * w x y) := by
      intro x y
      have := rpow_sub_le_two hp (u x) (u y) 0
      simp only [sub_zero] at this
      calc ENNReal.ofReal |u x - u y| ^ p * w x y
          ≤ 2 ^ (p - 1) * (ENNReal.ofReal |u x| ^ p + ENNReal.ofReal |u y| ^ p) * w x y :=
            mul_le_mul_of_nonneg_right this (by positivity)
        _ = _ := by ring
    have hsum1 : ∑' x, ∑' y, ENNReal.ofReal |u x| ^ p * w x y =
        ∑' x, ENNReal.ofReal |u x| ^ p * (G.m x : ℝ≥0∞) := by
      refine tsum_congr fun x => ?_
      rw [ENNReal.tsum_mul_left]
      congr 1
      simp only [hw]
      rw [ENNReal.tsum_mul_left, ← G.Vol_eq_tsum, ENNReal.div_mul_cancel (hV0 x) (hVt x)]
    have hsum2 : ∑' x, ∑' y, ENNReal.ofReal |u y| ^ p * w x y ≤
        (CV : ℝ≥0∞) / cV * ∑' x, ENNReal.ofReal |u x| ^ p * (G.m x : ℝ≥0∞) := by
      rw [ENNReal.tsum_comm, ← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun y => ?_
      rw [ENNReal.tsum_mul_left]
      have hb : ∑' x, w x y ≤ (CV : ℝ≥0∞) / cV * (G.m y : ℝ≥0∞) := by
        have hle : ∀ x, w x y ≤ ((cV : ℝ≥0∞) * ENNReal.ofReal (r ^ df))⁻¹ *
            (if (G.dist y x : ℝ) ≤ r then (G.m x : ℝ≥0∞) else 0) * G.m y := by
          intro x
          simp only [hw]
          rw [G.dist_comm' x y]
          split_ifs
          · rw [div_eq_mul_inv]
            calc (G.m x : ℝ≥0∞) * (G.Vol x r)⁻¹ * (G.m y : ℝ≥0∞)
                = (G.Vol x r)⁻¹ * (G.m x : ℝ≥0∞) * G.m y := by ring
              _ ≤ ((cV : ℝ≥0∞) * ENNReal.ofReal (r ^ df))⁻¹ * (G.m x : ℝ≥0∞) * G.m y := by
                  gcongr
                  exact (hVol x r hr).1
          · simp
        calc ∑' x, w x y ≤ ∑' x, ((cV : ℝ≥0∞) * ENNReal.ofReal (r ^ df))⁻¹ *
              (if (G.dist y x : ℝ) ≤ r then (G.m x : ℝ≥0∞) else 0) * G.m y :=
              tsum_le_tsum hle
          _ = ((cV : ℝ≥0∞) * ENNReal.ofReal (r ^ df))⁻¹ * G.Vol y r * G.m y := by
              rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, ← G.Vol_eq_tsum]
          _ ≤ ((cV : ℝ≥0∞) * ENNReal.ofReal (r ^ df))⁻¹ *
              ((CV : ℝ≥0∞) * ENNReal.ofReal (r ^ df)) * G.m y := by
              gcongr
              exact (hVol y r hr).2
          _ = (CV : ℝ≥0∞) / cV * (G.m y : ℝ≥0∞) := by
              have h0 : ENNReal.ofReal (r ^ df) ≠ 0 := by
                simpa using Real.rpow_pos_of_pos hr0 df
              rw [ENNReal.mul_inv (Or.inl hcV0) (Or.inl ENNReal.coe_ne_top), div_eq_mul_inv]
              calc (cV : ℝ≥0∞)⁻¹ * (ENNReal.ofReal (r ^ df))⁻¹ *
                    ((CV : ℝ≥0∞) * ENNReal.ofReal (r ^ df)) * G.m y
                  = (CV : ℝ≥0∞) * (cV : ℝ≥0∞)⁻¹ *
                    ((ENNReal.ofReal (r ^ df))⁻¹ * ENNReal.ofReal (r ^ df)) * G.m y := by ring
                _ = _ := by rw [ENNReal.inv_mul_cancel h0 ENNReal.ofReal_ne_top, mul_one]
      calc ENNReal.ofReal |u y| ^ p * ∑' x, w x y
          ≤ ENNReal.ofReal |u y| ^ p * ((CV : ℝ≥0∞) / cV * (G.m y : ℝ≥0∞)) := by gcongr
        _ = _ := by ring
    calc ∑' x, ∑' y, ENNReal.ofReal |u x - u y| ^ p * w x y
        ≤ ∑' x, ∑' y, 2 ^ (p - 1) *
            (ENNReal.ofReal |u x| ^ p * w x y + ENNReal.ofReal |u y| ^ p * w x y) :=
          tsum_le_tsum fun x => tsum_le_tsum fun y => h1 x y
      _ = 2 ^ (p - 1) * (∑' x, ∑' y, ENNReal.ofReal |u x| ^ p * w x y +
            ∑' x, ∑' y, ENNReal.ofReal |u y| ^ p * w x y) := by
          rw [← ENNReal.tsum_add, ← ENNReal.tsum_mul_left]
          refine tsum_congr fun x => ?_
          rw [← ENNReal.tsum_add, ← ENNReal.tsum_mul_left]
      _ ≤ 2 ^ (p - 1) * (∑' x, ENNReal.ofReal |u x| ^ p * (G.m x : ℝ≥0∞) +
            (CV : ℝ≥0∞) / cV * ∑' x, ENNReal.ofReal |u x| ^ p * (G.m x : ℝ≥0∞)) := by
          rw [hsum1]
          gcongr
      _ = K * ∑' x, ENNReal.ofReal |u x| ^ p * (G.m x : ℝ≥0∞) := by rw [hK]; ring
  calc G.Bfun p r u = (G.Bfun p r u ^ p) ^ (1 / p) := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
    _ ≤ (K * ellpNorm G.m p u ^ p) ^ (1 / p) := ENNReal.rpow_le_rpow hpow (by positivity)
    _ = K ^ (1 / p) * ellpNorm G.m p u := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          mul_one_div_cancel hp0.ne', ENNReal.rpow_one]

theorem tsum_comp_le {α β : Type*} [DecidableEq β] (Φ : α → β) (h : β → ℝ≥0∞) (Fib : ℝ≥0∞)
    (hFib : ∀ b, ∑' a, (if Φ a = b then (1 : ℝ≥0∞) else 0) ≤ Fib) :
    ∑' a, h (Φ a) ≤ Fib * ∑' b, h b := by
  calc ∑' a, h (Φ a) = ∑' a, ∑' b, (if Φ a = b then (1 : ℝ≥0∞) else 0) * h b := by
        refine tsum_congr fun a => ?_
        rw [tsum_eq_single (Φ a) (fun b hb => by simp [Ne.symm hb])]
        simp
    _ = ∑' b, (∑' a, if Φ a = b then (1 : ℝ≥0∞) else 0) * h b := by
        rw [ENNReal.tsum_comm]
        exact tsum_congr fun b => ENNReal.tsum_mul_right
    _ ≤ ∑' b, Fib * h b := tsum_le_tsum fun b => mul_le_mul_of_nonneg_right (hFib b) zero_le
    _ = Fib * ∑' b, h b := ENNReal.tsum_mul_left

/-- Bounded fibres: if `Φ x = Φ y` forces `d(x,y) ≤ D`, the fibres of `Φ` have at most
`V(D)/m_*` points. -/
theorem fiber_le {df : ℝ} (hV : G.VolGrowth df) {m₀ : ℝ≥0} (hm₀ : 0 < m₀)
    (hm : ∀ x, m₀ ≤ G.m x) {β : Type*} [DecidableEq β] (Φ : V → β) {D : ℝ} (hD : 1 ≤ D)
    (hΦ : ∀ x y, Φ x = Φ y → (G.dist x y : ℝ) ≤ D) :
    ∃ Fib : ℝ≥0∞, Fib ≠ ⊤ ∧ ∀ b, ∑' x, (if Φ x = b then (1 : ℝ≥0∞) else 0) ≤ Fib := by
  obtain ⟨cV, CV, hcV, hVol⟩ := hV
  have hm0 : (m₀ : ℝ≥0∞) ≠ 0 := by exact_mod_cast hm₀.ne'
  refine ⟨(CV : ℝ≥0∞) * ENNReal.ofReal (D ^ df) / m₀, ENNReal.div_ne_top
    (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top) hm0, fun b => ?_⟩
  by_cases hb : ∃ x₀, Φ x₀ = b
  · obtain ⟨x₀, hx₀⟩ := hb
    have hle : ∀ x, (if Φ x = b then (1 : ℝ≥0∞) else 0) ≤
        (if (G.dist x₀ x : ℝ) ≤ D then (G.m x : ℝ≥0∞) else 0) / m₀ := by
      intro x
      by_cases hx : Φ x = b
      · rw [if_pos hx, if_pos (hΦ x₀ x (hx₀.trans hx.symm))]
        rw [ENNReal.le_div_iff_mul_le (Or.inl hm0) (Or.inl ENNReal.coe_ne_top), one_mul]
        exact_mod_cast hm x
      · rw [if_neg hx]
        exact zero_le
    calc ∑' x, (if Φ x = b then (1 : ℝ≥0∞) else 0)
        ≤ ∑' x, (if (G.dist x₀ x : ℝ) ≤ D then (G.m x : ℝ≥0∞) else 0) / m₀ := tsum_le_tsum hle
      _ = G.Vol x₀ D / m₀ := by
          rw [G.Vol_eq_tsum]
          simp only [div_eq_mul_inv]
          rw [ENNReal.tsum_mul_right]
      _ ≤ (CV : ℝ≥0∞) * ENNReal.ofReal (D ^ df) / m₀ := by
          gcongr
          exact (hVol x₀ D hD).2
  · push_neg at hb
    have : ∑' x, (if Φ x = b then (1 : ℝ≥0∞) else 0) = 0 :=
      ENNReal.tsum_eq_zero.mpr fun x => if_neg (hb x)
    rw [this]
    exact zero_le

/-- `ℓ^p` sums over `V` bound `ℓ^p` sums of compositions, under bounded fibres. -/
theorem ellp_comp_le {V' : Type} [DecidableEq V'] (G' : WeightedGraph V') {df : ℝ}
    (hV : G.VolGrowth df) (hV' : G'.VolGrowth df) {m₀ : ℝ≥0} (hm₀ : 0 < m₀)
    (hm : ∀ x, m₀ ≤ G.m x) (Ψ : V' → V) {D : ℝ} (hD : 1 ≤ D)
    (hΨ : ∀ x y, Ψ x = Ψ y → (G'.dist x y : ℝ) ≤ D) {m₀' : ℝ≥0} (hm₀' : 0 < m₀')
    (hm' : ∀ x, m₀' ≤ G'.m x) {p : ℝ} (hp : 0 < p) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ f : V → ℝ,
      ellpNorm G'.m p (f ∘ Ψ) ≤ K * ellpNorm G.m p f := by
  obtain ⟨Fib, hFt, hFib⟩ := G'.fiber_le hV' hm₀' hm' Ψ hD hΨ
  obtain ⟨cV', CV', hcV', hVol'⟩ := hV'
  have hm0 : (m₀ : ℝ≥0∞) ≠ 0 := by exact_mod_cast hm₀.ne'
  set K₀ : ℝ≥0∞ := (CV' : ℝ≥0∞) * Fib / m₀ with hK₀
  have hK₀t : K₀ ≠ ⊤ := ENNReal.div_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hFt) hm0
  refine ⟨K₀ ^ (1 / p), ENNReal.rpow_ne_top_of_nonneg (by positivity) hK₀t, fun f => ?_⟩
  have hmup : ∀ x', (G'.m x' : ℝ≥0∞) ≤ CV' := fun x' => by
    have h1 := G'.m_le_Vol x' (zero_le_one)
    have h2 := (hVol' x' 1 le_rfl).2
    rw [Real.one_rpow, ENNReal.ofReal_one, mul_one] at h2
    exact h1.trans h2
  have hpow : ellpNorm G'.m p (f ∘ Ψ) ^ p ≤ K₀ * ellpNorm G.m p f ^ p := by
    rw [ellpNorm_rpow _ hp, ellpNorm_rpow _ hp]
    calc ∑' x', ENNReal.ofReal |(f ∘ Ψ) x'| ^ p * (G'.m x' : ℝ≥0∞)
        ≤ ∑' x', (CV' : ℝ≥0∞) * ENNReal.ofReal |f (Ψ x')| ^ p := tsum_le_tsum fun x' => by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right (hmup x') zero_le
      _ = (CV' : ℝ≥0∞) * ∑' x', ENNReal.ofReal |f (Ψ x')| ^ p := ENNReal.tsum_mul_left
      _ ≤ (CV' : ℝ≥0∞) * (Fib * ∑' x, ENNReal.ofReal |f x| ^ p) := by
          gcongr
          exact tsum_comp_le Ψ (fun x => ENNReal.ofReal |f x| ^ p) Fib hFib
      _ ≤ (CV' : ℝ≥0∞) * (Fib * ∑' x, ENNReal.ofReal |f x| ^ p * ((G.m x : ℝ≥0∞) / m₀)) := by
          gcongr with x
          have : (1 : ℝ≥0∞) ≤ (G.m x : ℝ≥0∞) / m₀ := by
            rw [ENNReal.le_div_iff_mul_le (Or.inl hm0) (Or.inl ENNReal.coe_ne_top), one_mul]
            exact_mod_cast hm x
          calc ENNReal.ofReal |f x| ^ p = ENNReal.ofReal |f x| ^ p * 1 := (mul_one _).symm
            _ ≤ _ := mul_le_mul_of_nonneg_left this zero_le
      _ = K₀ * ∑' x, ENNReal.ofReal |f x| ^ p * (G.m x : ℝ≥0∞) := by
          simp only [div_eq_mul_inv, hK₀, ← ENNReal.tsum_mul_left]
          exact tsum_congr fun x => by ring
  calc ellpNorm G'.m p (f ∘ Ψ) = (ellpNorm G'.m p (f ∘ Ψ) ^ p) ^ (1 / p) := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]
    _ ≤ (K₀ * ellpNorm G.m p f ^ p) ^ (1 / p) := ENNReal.rpow_le_rpow hpow (by positivity)
    _ = K₀ ^ (1 / p) * ellpNorm G.m p f := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          mul_one_div_cancel hp.ne', ENNReal.rpow_one]

theorem m_le_of_VolGrowth {df : ℝ} (hV : G.VolGrowth df) :
    ∃ M : ℝ≥0, ∀ x, (G.m x : ℝ≥0∞) ≤ M := by
  obtain ⟨cV, CV, hcV, hVol⟩ := hV
  refine ⟨CV, fun x => ?_⟩
  have h1 := G.m_le_Vol x (zero_le_one)
  have h2 := (hVol x 1 le_rfl).2
  rw [Real.one_rpow, ENNReal.ofReal_one, mul_one] at h2
  exact h1.trans h2

theorem tsum_comp2_le {α β : Type*} [DecidableEq β] (Φ : α → β) (F : β → β → ℝ≥0∞)
    (Fib : ℝ≥0∞) (hFib : ∀ b, ∑' a, (if Φ a = b then (1 : ℝ≥0∞) else 0) ≤ Fib) :
    ∑' a, ∑' a', F (Φ a) (Φ a') ≤ Fib * Fib * ∑' b, ∑' b', F b b' := by
  calc ∑' a, ∑' a', F (Φ a) (Φ a') ≤ ∑' a, Fib * ∑' b', F (Φ a) b' :=
        tsum_le_tsum fun a => tsum_comp_le Φ (F (Φ a)) Fib hFib
    _ = Fib * ∑' a, ∑' b', F (Φ a) b' := ENNReal.tsum_mul_left
    _ ≤ Fib * (Fib * ∑' b, ∑' b', F b b') :=
        mul_le_mul_of_nonneg_left (tsum_comp_le Φ (fun b => ∑' b', F b b') Fib hFib) zero_le
    _ = _ := (mul_assoc _ _ _).symm

theorem ofReal_affine_rpow_le {A B r a : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hr : 1 ≤ r)
    (ha : 0 ≤ a) :
    ENNReal.ofReal ((A * r + B) ^ a) ≤ ENNReal.ofReal ((A + B) ^ a) * ENNReal.ofReal (r ^ a) := by
  have hr0 : 0 ≤ r := by linarith
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by linarith) _), ← Real.mul_rpow (by linarith) hr0]
  exact ENNReal.ofReal_le_ofReal
    (Real.rpow_le_rpow (add_nonneg (mul_nonneg hA hr0) hB) (by nlinarith) ha)

/-- Transfer of ball averaged functionals along a coarsely Lipschitz map with bounded fibres
(`eq:BL-pair-sum` and bounded fibres): `ℬ^G_{p,r}(g ∘ Φ) ≤ K ℬ^{G'}_{p,Ar+B}(g)`. -/
theorem Bfun_comp_le {V' : Type} [DecidableEq V'] (G' : WeightedGraph V') {df : ℝ}
    (hdf : 0 ≤ df) (hV : G.VolGrowth df) (hV' : G'.VolGrowth df) {m₀ : ℝ≥0} (hm₀ : 0 < m₀)
    (hm : ∀ x, m₀ ≤ G.m x) {m₀' : ℝ≥0} (hm₀' : 0 < m₀') (hm' : ∀ x, m₀' ≤ G'.m x)
    (Φ : V → V') {A B : ℝ} (hA : 1 ≤ A) (hB : 0 ≤ B)
    (hup : ∀ x y, (G'.dist (Φ x) (Φ y) : ℝ) ≤ A * G.dist x y + B)
    {D : ℝ} (hD : 1 ≤ D) (hΦ : ∀ x y, Φ x = Φ y → (G.dist x y : ℝ) ≤ D) {p : ℝ} (hp : 0 < p) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ (g : V' → ℝ) (r : ℝ), 1 ≤ r →
      G.Bfun p r (g ∘ Φ) ≤ K * G'.Bfun p (A * r + B) g := by
  obtain ⟨Fib, hFt, hFib⟩ := G.fiber_le hV hm₀ hm Φ hD hΦ
  obtain ⟨M, hM⟩ := G.m_le_of_VolGrowth hV
  obtain ⟨cV, CV, hcV, hVol⟩ := hV
  obtain ⟨cV', CV', hcV', hVol'⟩ := hV'
  have hc0 : (cV : ℝ≥0∞) ≠ 0 := by exact_mod_cast hcV.ne'
  have hc0' : (cV' : ℝ≥0∞) ≠ 0 := by exact_mod_cast hcV'.ne'
  have h00 : (m₀' : ℝ≥0∞) * m₀' ≠ 0 := mul_ne_zero (by exact_mod_cast hm₀'.ne')
    (by exact_mod_cast hm₀'.ne')
  have h0t : (m₀' : ℝ≥0∞) * m₀' ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top
  set K₀ : ℝ≥0∞ := (cV : ℝ≥0∞)⁻¹ * ((CV' : ℝ≥0∞) * ENNReal.ofReal ((A + B) ^ df)) *
    (((M : ℝ≥0∞) * M) * (Fib * Fib) * ((m₀' : ℝ≥0∞) * m₀')⁻¹) with hK₀
  have hK₀t : K₀ ≠ ⊤ := by
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hc0)
      (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top))
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top
        ENNReal.coe_ne_top) (ENNReal.mul_ne_top hFt hFt)) (ENNReal.inv_ne_top.mpr h00))
  refine ⟨K₀ ^ (1 / p), ENNReal.rpow_ne_top_of_nonneg (by positivity) hK₀t, fun g r hr => ?_⟩
  have hr0 : 0 < r := by linarith
  set R : ℝ := A * r + B with hRdef
  have hR1 : 1 ≤ R := by nlinarith
  have hR0 : 0 < R := by linarith
  obtain ⟨F, hF⟩ : ∃ F : V' → V' → ℝ≥0∞, ∀ a b, F a b =
      if (G'.dist a b : ℝ) ≤ R then ENNReal.ofReal |g a - g b| ^ p else 0 :=
    ⟨_, fun _ _ => rfl⟩
  -- Step 1
  have h1 : G.Bfun p r (g ∘ Φ) ^ p ≤ ((cV : ℝ≥0∞) * ENNReal.ofReal (r ^ df))⁻¹ *
      G.Xfun p r (g ∘ Φ) := G.Bfun_rpow_le hp (fun x => (hVol x r hr).1) _
  -- Step 2
  have h2 : G.Xfun p r (g ∘ Φ) ≤ ((M : ℝ≥0∞) * M) * ∑' x, ∑' y, F (Φ x) (Φ y) := by
    rw [Xfun, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun x => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun y => ?_
    by_cases hxy : (G.dist x y : ℝ) ≤ r
    · have hd : (G'.dist (Φ x) (Φ y) : ℝ) ≤ R :=
        (hup x y).trans (by
          rw [hRdef]
          linarith [mul_le_mul_of_nonneg_left hxy (by linarith : (0 : ℝ) ≤ A)])
      rw [if_pos hxy, hF, if_pos hd, mul_comm ((M : ℝ≥0∞) * M)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul' (hM x) (hM y)) zero_le
    · rw [if_neg hxy]
      exact zero_le
  -- Step 3
  have h3 := tsum_comp2_le Φ F Fib hFib
  -- Step 4
  have hmm : ∀ a b, (1 : ℝ≥0∞) ≤ ((m₀' : ℝ≥0∞) * m₀')⁻¹ * ((G'.m a : ℝ≥0∞) * G'.m b) := by
    intro a b
    rw [← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (Or.inl h00) (Or.inl h0t), one_mul]
    exact mul_le_mul' (by exact_mod_cast hm' a) (by exact_mod_cast hm' b)
  have h4 : ∑' a, ∑' b, F a b ≤ ((m₀' : ℝ≥0∞) * m₀')⁻¹ * G'.Xfun p R g := by
    rw [Xfun, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun a => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun b => ?_
    rw [hF]
    split_ifs with hab
    · calc ENNReal.ofReal |g a - g b| ^ p = ENNReal.ofReal |g a - g b| ^ p * 1 := (mul_one _).symm
        _ ≤ ENNReal.ofReal |g a - g b| ^ p *
            (((m₀' : ℝ≥0∞) * m₀')⁻¹ * ((G'.m a : ℝ≥0∞) * G'.m b)) :=
          mul_le_mul_of_nonneg_left (hmm a b) zero_le
        _ = _ := by ring
    · simp
  -- Step 5
  have hV0 : ∀ x, G'.Vol x R ≠ 0 := fun x => by
    have hpos : 0 < (cV' : ℝ≥0∞) * ENNReal.ofReal (R ^ df) :=
      ENNReal.mul_pos hc0' (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hR0 _)).ne'
    exact (lt_of_lt_of_le hpos (hVol' x R hR1).1).ne'
  have h5 : G'.Xfun p R g ≤ ((CV' : ℝ≥0∞) * ENNReal.ofReal (R ^ df)) * G'.Bfun p R g ^ p :=
    G'.Xfun_le_Bfun hp (fun x => (hVol' x R hR1).2)
      (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top) hV0 g
  -- Step 6: constants
  have hx0 : ENNReal.ofReal (r ^ df) ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hr0 _)).ne'
  have hxt : ENNReal.ofReal (r ^ df) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hRle : ENNReal.ofReal (R ^ df) ≤ ENNReal.ofReal ((A + B) ^ df) * ENNReal.ofReal (r ^ df) :=
    ofReal_affine_rpow_le (by linarith) hB hr hdf
  have hLU : ((cV : ℝ≥0∞) * ENNReal.ofReal (r ^ df))⁻¹ * ((CV' : ℝ≥0∞) * ENNReal.ofReal (R ^ df))
      ≤ (cV : ℝ≥0∞)⁻¹ * ((CV' : ℝ≥0∞) * ENNReal.ofReal ((A + B) ^ df)) := by
    calc ((cV : ℝ≥0∞) * ENNReal.ofReal (r ^ df))⁻¹ * ((CV' : ℝ≥0∞) * ENNReal.ofReal (R ^ df))
        = (cV : ℝ≥0∞)⁻¹ * (ENNReal.ofReal (r ^ df))⁻¹ *
            ((CV' : ℝ≥0∞) * ENNReal.ofReal (R ^ df)) := by
          rw [ENNReal.mul_inv (Or.inl hc0) (Or.inl ENNReal.coe_ne_top)]
      _ ≤ (cV : ℝ≥0∞)⁻¹ * (ENNReal.ofReal (r ^ df))⁻¹ *
            ((CV' : ℝ≥0∞) * (ENNReal.ofReal ((A + B) ^ df) * ENNReal.ofReal (r ^ df))) := by
          gcongr
      _ = (cV : ℝ≥0∞)⁻¹ * ((CV' : ℝ≥0∞) * ENNReal.ofReal ((A + B) ^ df)) *
            ((ENNReal.ofReal (r ^ df))⁻¹ * ENNReal.ofReal (r ^ df)) := by ring
      _ = _ := by rw [ENNReal.inv_mul_cancel hx0 hxt, mul_one]
  have hpow : G.Bfun p r (g ∘ Φ) ^ p ≤ K₀ * G'.Bfun p R g ^ p := by
    calc G.Bfun p r (g ∘ Φ) ^ p
        ≤ ((cV : ℝ≥0∞) * ENNReal.ofReal (r ^ df))⁻¹ * (((M : ℝ≥0∞) * M) * ((Fib * Fib) *
            (((m₀' : ℝ≥0∞) * m₀')⁻¹ * (((CV' : ℝ≥0∞) * ENNReal.ofReal (R ^ df)) *
              G'.Bfun p R g ^ p)))) := by
          refine h1.trans (mul_le_mul_of_nonneg_left (h2.trans ?_) zero_le)
          refine mul_le_mul_of_nonneg_left (h3.trans ?_) zero_le
          refine mul_le_mul_of_nonneg_left (h4.trans ?_) zero_le
          exact mul_le_mul_of_nonneg_left h5 zero_le
      _ = (((cV : ℝ≥0∞) * ENNReal.ofReal (r ^ df))⁻¹ *
            ((CV' : ℝ≥0∞) * ENNReal.ofReal (R ^ df))) *
            (((M : ℝ≥0∞) * M) * (Fib * Fib) * ((m₀' : ℝ≥0∞) * m₀')⁻¹) *
              G'.Bfun p R g ^ p := by ring
      _ ≤ K₀ * G'.Bfun p R g ^ p := by
          rw [hK₀]
          gcongr
  calc G.Bfun p r (g ∘ Φ) = (G.Bfun p r (g ∘ Φ) ^ p) ^ (1 / p) := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]
    _ ≤ (K₀ * G'.Bfun p R g ^ p) ^ (1 / p) := ENNReal.rpow_le_rpow hpow (by positivity)
    _ = K₀ ^ (1 / p) * G'.Bfun p R g := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          mul_one_div_cancel hp.ne', ENNReal.rpow_one]

/-- `‖f - f ∘ T‖_p ≤ K ℬ_{p,R}(f)` when `T` moves points by at most `R`. -/
theorem ellp_sub_comp_le {df : ℝ} (hV : G.VolGrowth df) {m₀ : ℝ≥0} (hm₀ : 0 < m₀)
    (hm : ∀ x, m₀ ≤ G.m x) (T : V → V) {R : ℝ} (hR : 1 ≤ R)
    (hT : ∀ x, (G.dist x (T x) : ℝ) ≤ R) {p : ℝ} (hp : 0 < p) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ f : V → ℝ,
      ellpNorm G.m p (fun x => f x - f (T x)) ≤ K * G.Bfun p R f := by
  obtain ⟨cV, CV, hcV, hVol⟩ := hV
  have hm0 : (m₀ : ℝ≥0∞) ≠ 0 := by exact_mod_cast hm₀.ne'
  have hc0 : (cV : ℝ≥0∞) ≠ 0 := by exact_mod_cast hcV.ne'
  set U : ℝ≥0∞ := (CV : ℝ≥0∞) * ENNReal.ofReal (R ^ df) with hU
  have hUt : U ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
  set K₀ : ℝ≥0∞ := U * (m₀ : ℝ≥0∞)⁻¹ with hK₀
  have hK₀t : K₀ ≠ ⊤ := ENNReal.mul_ne_top hUt (ENNReal.inv_ne_top.mpr hm0)
  refine ⟨K₀ ^ (1 / p), ENNReal.rpow_ne_top_of_nonneg (by positivity) hK₀t, fun f => ?_⟩
  have hR0 : 0 < R := by linarith
  have hV0 : ∀ x, G.Vol x R ≠ 0 := fun x => by
    have hpos : 0 < (cV : ℝ≥0∞) * ENNReal.ofReal (R ^ df) :=
      ENNReal.mul_pos hc0 (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hR0 _)).ne'
    exact (lt_of_lt_of_le hpos (hVol x R hR).1).ne'
  have hpow : ellpNorm G.m p (fun x => f x - f (T x)) ^ p ≤ K₀ * G.Bfun p R f ^ p := by
    rw [ellpNorm_rpow _ hp, G.Bfun_rpow p R hp, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun x => ?_
    dsimp only
    have h1 : (1 : ℝ≥0∞) ≤ U / G.Vol x R := by
      rw [ENNReal.le_div_iff_mul_le (Or.inl (hV0 x)) (Or.inr hUt), one_mul]
      exact (hVol x R hR).2
    have h2 : (1 : ℝ≥0∞) ≤ (G.m (T x) : ℝ≥0∞) / m₀ := by
      rw [ENNReal.le_div_iff_mul_le (Or.inl hm0) (Or.inl ENNReal.coe_ne_top), one_mul]
      exact_mod_cast hm (T x)
    calc ENNReal.ofReal |f x - f (T x)| ^ p * (G.m x : ℝ≥0∞)
        = ENNReal.ofReal |f x - f (T x)| ^ p * (G.m x : ℝ≥0∞) * 1 * 1 := by ring
      _ ≤ ENNReal.ofReal |f x - f (T x)| ^ p * (G.m x : ℝ≥0∞) * (U / G.Vol x R) *
            ((G.m (T x) : ℝ≥0∞) / m₀) := mul_le_mul' (mul_le_mul' le_rfl h1) h2
      _ = K₀ * ((G.m x : ℝ≥0∞) / G.Vol x R *
            (ENNReal.ofReal |f x - f (T x)| ^ p * (G.m (T x) : ℝ≥0∞))) := by
          simp only [div_eq_mul_inv, hK₀]
          ring
      _ ≤ K₀ * ((G.m x : ℝ≥0∞) / G.Vol x R * ∑' y, if (G.dist x y : ℝ) ≤ R then
            ENNReal.ofReal |f x - f y| ^ p * (G.m y : ℝ≥0∞) else 0) := by
          gcongr
          refine le_trans ?_ (ENNReal.le_tsum (T x))
          rw [if_pos (hT x)]
  calc ellpNorm G.m p (fun x => f x - f (T x))
      = (ellpNorm G.m p (fun x => f x - f (T x)) ^ p) ^ (1 / p) := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]
    _ ≤ (K₀ * G.Bfun p R f ^ p) ^ (1 / p) := ENNReal.rpow_le_rpow hpow (by positivity)
    _ = K₀ ^ (1 / p) * G.Bfun p R f := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          mul_one_div_cancel hp.ne', ENNReal.rpow_one]

/-- [T1] Under (LB) and (SG), `σ_p` is admissible for the ball averaged functionals. -/
theorem ballAdmissible_sigma (hconn : G.Connected) {ε : ℝ≥0} (hLB : G.DiagLB ε) {df dw : ℝ}
    (hSG : G.SubGaussian df dw) {p : ℝ} (hp : 1 ≤ p) : G.BallAdmissible p (sigma p df) := by
  have hdw0 : 0 < dw := by linarith [hSG.2.1]
  have h := (G.critical_comparison hconn hLB hSG hp
    (div_nonneg (sigma_nonneg hp hSG.1) hdw0.le)).mp
    (G.heat_weakMonotone_sigma hconn hLB hSG hp).propP
  rwa [mul_div_cancel₀ _ hdw0.ne'] at h

/-- A rough isometry in the sense of Kanai, recorded as a pair of coarse inverses
`Φ : V → V'`, `Ψ : V' → V` with common constants `A ≥ 1`, `B ≥ 0`. -/
structure IsRoughIsomPair {V' : Type} (G' : WeightedGraph V') (Φ : V → V') (Ψ : V' → V)
    (A B : ℝ) : Prop where
  one_le : 1 ≤ A
  nonneg : 0 ≤ B
  up : ∀ x y, (G'.dist (Φ x) (Φ y) : ℝ) ≤ A * G.dist x y + B
  low : ∀ x y, (G.dist x y : ℝ) ≤ A * ((G'.dist (Φ x) (Φ y) : ℝ) + B)
  up' : ∀ x y, (G.dist (Ψ x) (Ψ y) : ℝ) ≤ A * G'.dist x y + B
  low' : ∀ x y, (G'.dist x y : ℝ) ≤ A * ((G.dist (Ψ x) (Ψ y) : ℝ) + B)
  inv : ∀ x, (G.dist x (Ψ (Φ x)) : ℝ) ≤ B
  inv' : ∀ x, (G'.dist x (Φ (Ψ x)) : ℝ) ≤ B

theorem IsRoughIsomPair.symm' {V' : Type} {G' : WeightedGraph V'} {Φ : V → V'} {Ψ : V' → V}
    {A B : ℝ} (h : G.IsRoughIsomPair G' Φ Ψ A B) : G'.IsRoughIsomPair G Ψ Φ A B :=
  ⟨h.one_le, h.nonneg, h.up', h.low', h.up, h.low, h.inv', h.inv⟩

theorem IsRoughIsomPair.fiber {V' : Type} [DecidableEq V'] {G' : WeightedGraph V'} {Φ : V → V'} {Ψ : V' → V}
    {A B : ℝ} (h : G.IsRoughIsomPair G' Φ Ψ A B) :
    ∀ x y, Φ x = Φ y → (G.dist x y : ℝ) ≤ A * B + 1 := fun x y hxy => by
  have h1 := h.low x y
  rw [hxy, G'.dist_self'] at h1
  push_cast at h1
  linarith

/-- [T1] `prop:critical-rough-isometry` (the (LB)+(SG) case): ball admissibility transfers along
rough isometries between graphs with the same `d_f`, `d_w`. -/
theorem ballAdmissible_of_roughIsom {V' : Type} [DecidableEq V'] {G' : WeightedGraph V'}
    (hconn : G.Connected) (hconn' : G'.Connected) {ε ε' : ℝ≥0} (hLB : G.DiagLB ε)
    (hLB' : G'.DiagLB ε') {df dw : ℝ} (hSG : G.SubGaussian df dw)
    (hSG' : G'.SubGaussian df dw) {Φ : V → V'} {Ψ : V' → V} {A B : ℝ}
    (h : G.IsRoughIsomPair G' Φ Ψ A B) {p α : ℝ} (hp : 1 ≤ p) (hα : 0 ≤ α)
    (hadm : G'.BallAdmissible p α) : G.BallAdmissible p α := by
  have hp0 : 0 < p := by linarith
  have hdf : 0 < df := hSG.1
  have hA := h.one_le
  have hB := h.nonneg
  have hV := G.volGrowth_of_SG hLB hSG
  have hV' := G'.volGrowth_of_SG hLB' hSG'
  obtain ⟨m₀, hm₀, hm⟩ := G.mass_lower_of_SG hLB hSG
  obtain ⟨m₀', hm₀', hm'⟩ := G'.mass_lower_of_SG hLB' hSG'
  have hD : (1 : ℝ) ≤ A * B + 1 := by nlinarith
  have hΦf := h.fiber
  have hΨf := (h.symm').fiber
  obtain ⟨Kt, hKt, htr⟩ :=
    G.Bfun_comp_le G' hdf.le hV hV' hm₀ hm hm₀' hm' Φ hA hB h.up hD hΦf hp0
  obtain ⟨Kt', hKt', htr'⟩ :=
    G'.Bfun_comp_le G hdf.le hV' hV hm₀' hm' hm₀ hm Ψ hA hB h.up' hD hΨf hp0
  obtain ⟨Ke, hKe, hell⟩ := G.ellp_comp_le G' hV hV' hm₀ hm Ψ hD hΨf hm₀' hm' hp0
  have hR0 : (1 : ℝ) ≤ max 1 B := le_max_left _ _
  obtain ⟨Ka, hKa, happ⟩ := G.ellp_sub_comp_le hV hm₀ hm (fun x => Ψ (Φ x)) hR0
    (fun x => (h.inv x).trans (le_max_right _ _)) hp0
  obtain ⟨Kb, hKb, hBl⟩ := G.Bfun_le_ellp hV hp
  obtain ⟨Cσ, hσ⟩ := G.ballAdmissible_sigma hconn hLB hSG hp
  obtain ⟨Cc, hc⟩ := G'.ball_heat_comparison hconn' hLB' hSG' hp
  obtain ⟨Ca, hCa⟩ := hadm
  set K1 : ℝ≥0∞ := Kb * Ka * Cσ * ENNReal.ofReal ((max 1 B) ^ sigma p df) with hK1
  set K2 : ℝ≥0∞ := Kt * Ca * ENNReal.ofReal ((A + B) ^ α) * Cc * Kt' * Cσ *
    ENNReal.ofReal ((A * 1 + B) ^ sigma p df) with hK2
  have hK1t : K1 ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top hKb hKa)
    ENNReal.coe_ne_top) ENNReal.ofReal_ne_top
  have hK2t : K2 ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top hKt ENNReal.coe_ne_top)
      ENNReal.ofReal_ne_top) ENNReal.coe_ne_top) hKt') ENNReal.coe_ne_top) ENNReal.ofReal_ne_top
  refine ⟨(K1 + K2).toNNReal, fun f hf r hr => ?_⟩
  rw [ENNReal.coe_toNNReal (ENNReal.add_ne_top.mpr ⟨hK1t, hK2t⟩)]
  have hgm : MemEllp G'.m p (f ∘ Ψ) :=
    lt_of_le_of_lt (hell f) (ENNReal.mul_ne_top hKe hf.ne).lt_top
  have hsplit : f = (fun x => f x - f (Ψ (Φ x))) + (f ∘ Ψ) ∘ Φ := by
    funext x
    simp only [Pi.add_apply, Function.comp_apply, sub_add_cancel]
  have hX : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (r ^ α) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_rpow hr hα)
  have hT1 : G.Bfun p r (fun x => f x - f (Ψ (Φ x))) ≤ K1 * G.gradNorm p f := by
    calc G.Bfun p r (fun x => f x - f (Ψ (Φ x)))
        ≤ Kb * ellpNorm G.m p (fun x => f x - f (Ψ (Φ x))) := hBl _ r hr
      _ ≤ Kb * (Ka * G.Bfun p (max 1 B) f) := mul_le_mul_of_nonneg_left (happ f) zero_le
      _ ≤ Kb * (Ka * (Cσ * ENNReal.ofReal ((max 1 B) ^ sigma p df) * G.gradNorm p f)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hσ f hf _ hR0) zero_le) zero_le
      _ = K1 * G.gradNorm p f := by rw [hK1]; ring
  have hgrad : G'.gradNorm p (f ∘ Ψ) ≤
      Cc * (Kt' * (Cσ * ENNReal.ofReal ((A * 1 + B) ^ sigma p df) * G.gradNorm p f)) := by
    have h1 := (hc (f ∘ Ψ) 1 le_rfl).2
    rw [G'.NH_one hp0] at h1
    simp only [Nat.cast_one, Real.one_rpow] at h1
    calc G'.gradNorm p (f ∘ Ψ) ≤ Cc * G'.Bfun p 1 (f ∘ Ψ) := h1
      _ ≤ Cc * (Kt' * G.Bfun p (A * 1 + B) f) :=
          mul_le_mul_of_nonneg_left (htr' f 1 le_rfl) zero_le
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (hσ f hf _ (by linarith)) zero_le) zero_le
  have hT2 : G.Bfun p r ((f ∘ Ψ) ∘ Φ) ≤ K2 * ENNReal.ofReal (r ^ α) * G.gradNorm p f := by
    calc G.Bfun p r ((f ∘ Ψ) ∘ Φ) ≤ Kt * G'.Bfun p (A * r + B) (f ∘ Ψ) := htr (f ∘ Ψ) r hr
      _ ≤ Kt * (Ca * ENNReal.ofReal ((A * r + B) ^ α) * G'.gradNorm p (f ∘ Ψ)) :=
          mul_le_mul_of_nonneg_left (hCa _ hgm _ (by nlinarith)) zero_le
      _ ≤ Kt * (Ca * (ENNReal.ofReal ((A + B) ^ α) * ENNReal.ofReal (r ^ α)) *
            (Cc * (Kt' * (Cσ * ENNReal.ofReal ((A * 1 + B) ^ sigma p df) *
              G.gradNorm p f)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul' (mul_le_mul_of_nonneg_left
            (ofReal_affine_rpow_le (by linarith) hB hr hα) zero_le) hgrad) zero_le
      _ = K2 * ENNReal.ofReal (r ^ α) * G.gradNorm p f := by rw [hK2]; ring
  calc G.Bfun p r f = G.Bfun p r ((fun x => f x - f (Ψ (Φ x))) + (f ∘ Ψ) ∘ Φ) :=
        congrArg (G.Bfun p r) hsplit
    _ ≤ G.Bfun p r (fun x => f x - f (Ψ (Φ x))) + G.Bfun p r ((f ∘ Ψ) ∘ Φ) :=
        G.Bfun_add_le hp r _ _
    _ ≤ K1 * G.gradNorm p f + K2 * ENNReal.ofReal (r ^ α) * G.gradNorm p f := add_le_add hT1 hT2
    _ ≤ K1 * ENNReal.ofReal (r ^ α) * G.gradNorm p f +
          K2 * ENNReal.ofReal (r ^ α) * G.gradNorm p f :=
        add_le_add (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right zero_le hX)
          zero_le) le_rfl
    _ = (K1 + K2) * ENNReal.ofReal (r ^ α) * G.gradNorm p f := by ring

/-- [T1] `prop:critical-rough-isometry`: admissible ball exponents coincide. -/
theorem ballAdmissible_roughIsom_iff {V' : Type} [DecidableEq V'] {G' : WeightedGraph V'}
    (hconn : G.Connected) (hconn' : G'.Connected) {ε ε' : ℝ≥0} (hLB : G.DiagLB ε)
    (hLB' : G'.DiagLB ε') {df dw : ℝ} (hSG : G.SubGaussian df dw)
    (hSG' : G'.SubGaussian df dw) {Φ : V → V'} {Ψ : V' → V} {A B : ℝ}
    (h : G.IsRoughIsomPair G' Φ Ψ A B) {p α : ℝ} (hp : 1 ≤ p) (hα : 0 ≤ α) :
    G.BallAdmissible p α ↔ G'.BallAdmissible p α :=
  ⟨fun hG => G'.ballAdmissible_of_roughIsom hconn' hconn hLB' hLB hSG' hSG h.symm' hp hα hG,
   fun hG' => G.ballAdmissible_of_roughIsom hconn hconn' hLB hLB' hSG hSG' h hp hα hG'⟩

/-- [T1] `prop:critical-rough-isometry`: admissible heat exponents coincide. -/
theorem propP_roughIsom_iff {V' : Type} [DecidableEq V'] {G' : WeightedGraph V'}
    (hconn : G.Connected) (hconn' : G'.Connected) {ε ε' : ℝ≥0} (hLB : G.DiagLB ε)
    (hLB' : G'.DiagLB ε') {df dw : ℝ} (hSG : G.SubGaussian df dw)
    (hSG' : G'.SubGaussian df dw) {Φ : V → V'} {Ψ : V' → V} {A B : ℝ}
    (h : G.IsRoughIsomPair G' Φ Ψ A B) {p α : ℝ} (hp : 1 ≤ p) (hα : 0 ≤ α) :
    PropP G.m G.heatK p α ↔ PropP G'.m G'.heatK p α := by
  have hdw0 : 0 < dw := by linarith [hSG.2.1]
  rw [G.critical_comparison hconn hLB hSG hp hα, G'.critical_comparison hconn' hLB' hSG' hp hα]
  exact G.ballAdmissible_roughIsom_iff hconn hconn' hLB hLB' hSG hSG' h hp
    (mul_nonneg hdw0.le hα)

/-- [T1] `prop:critical-rough-isometry`: the critical exponents coincide. -/
theorem crit_roughIsom {V' : Type} [DecidableEq V'] {G' : WeightedGraph V'}
    (hconn : G.Connected) (hconn' : G'.Connected) {ε ε' : ℝ≥0} (hLB : G.DiagLB ε)
    (hLB' : G'.DiagLB ε') {df dw : ℝ} (hSG : G.SubGaussian df dw)
    (hSG' : G'.SubGaussian df dw) {Φ : V → V'} {Ψ : V' → V} {A B : ℝ}
    (h : G.IsRoughIsomPair G' Φ Ψ A B) {p : ℝ} (hp : 1 ≤ p) :
    G.critB p = G'.critB p ∧ G.critH p = G'.critH p := by
  constructor
  · unfold critB
    congr 1
    ext a
    simp only [Set.mem_setOf_eq]
    exact ⟨fun ⟨ha, hA⟩ => ⟨ha, (G.ballAdmissible_roughIsom_iff hconn hconn' hLB hLB' hSG hSG'
      h hp ha).mp hA⟩, fun ⟨ha, hA⟩ => ⟨ha, (G.ballAdmissible_roughIsom_iff hconn hconn' hLB
      hLB' hSG hSG' h hp ha).mpr hA⟩⟩
  · unfold critH
    congr 1
    ext a
    simp only [Set.mem_setOf_eq]
    exact ⟨fun ⟨ha, hA⟩ => ⟨ha, (G.propP_roughIsom_iff hconn hconn' hLB hLB' hSG hSG'
      h hp ha).mp hA⟩, fun ⟨ha, hA⟩ => ⟨ha, (G.propP_roughIsom_iff hconn hconn' hLB
      hLB' hSG hSG' h hp ha).mpr hA⟩⟩

/-! ### The `(p₀)` case of `prop:critical-rough-isometry` -/

theorem eq_or_adj_of_dist_le_one (hconn : G.Connected) {x y : V} (h : (G.dist x y : ℝ) ≤ 1) :
    x = y ∨ G.toSimpleGraph.Adj x y := by
  have h' : G.dist x y ≤ 1 := by exact_mod_cast h
  rcases (by omega : G.dist x y = 0 ∨ G.dist x y = 1) with h0 | h1
  · exact Or.inl ((hconn.preconnected x y).dist_eq_zero_iff.mp h0)
  · exact Or.inr (SimpleGraph.dist_eq_one_iff_adj.mp h1)

theorem edgeLB_mass {ε : ℝ≥0} (hE : G.EdgeLB ε) {x y : V} (h : G.toSimpleGraph.Adj x y) :
    ε * G.m y ≤ G.c x y := by
  have h1 := hE.2 y x h.symm
  rw [trans, le_div_iff₀ (G.m_pos y)] at h1
  rw [G.symm x y]
  exact h1

/-- `rem:controlled-weight-comparison`: under `(p₀)` and `(V_{d_f})`, `inf m > 0`. -/
theorem mass_lower_of_edgeLB (hconn : G.Connected) {ε : ℝ≥0} (hE : G.EdgeLB ε) {df : ℝ}
    (hV : G.VolGrowth df) : ∃ m₀ : ℝ≥0, 0 < m₀ ∧ ∀ x, m₀ ≤ G.m x := by
  obtain ⟨cV, CV, hcV, hVol⟩ := hV
  refine ⟨cV * ε / (ε + 1), div_pos (mul_pos hcV hE.1) (by positivity), fun x => ?_⟩
  have hkey : (ε : ℝ≥0∞) * G.Vol x 1 ≤ (ε : ℝ≥0∞) * G.m x + G.m x := by
    rw [G.Vol_eq_tsum, ← ENNReal.tsum_mul_left]
    calc ∑' y, (ε : ℝ≥0∞) * (if (G.dist x y : ℝ) ≤ 1 then (G.m y : ℝ≥0∞) else 0)
        ≤ ∑' y, ((ε : ℝ≥0∞) * (if y = x then (G.m x : ℝ≥0∞) else 0) +
            (G.m x : ℝ≥0∞) * (G.trans x y : ℝ≥0∞)) := by
          refine tsum_le_tsum fun y => ?_
          split_ifs with hd hyx
          · subst hyx
            exact le_self_add
          · rcases G.eq_or_adj_of_dist_le_one hconn hd with hxy | hadj
            · exact absurd hxy.symm hyx
            · rw [mul_zero, zero_add]
              have h1 := G.edgeLB_mass hE hadj
              have h2 : G.m x * G.trans x y = G.c x y := by
                unfold trans
                rw [mul_comm]
                exact div_mul_cancel₀ _ (G.m_pos x).ne'
              rw [← h2] at h1
              have h1' := ENNReal.coe_le_coe.mpr h1
              push_cast at h1'
              exact h1'
          · simp
          · simp
      _ = (ε : ℝ≥0∞) * G.m x + G.m x := by
          rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, tsum_ite_eq, ENNReal.tsum_mul_left,
            G.tsum_trans, mul_one]
  have hlow : (cV : ℝ≥0∞) ≤ G.Vol x 1 := by
    have := (hVol x 1 le_rfl).1
    rwa [Real.one_rpow, ENNReal.ofReal_one, mul_one] at this
  have h3 : ((ε * cV : ℝ≥0) : ℝ≥0∞) ≤ (((ε + 1) * G.m x : ℝ≥0) : ℝ≥0∞) := by
    push_cast
    calc (ε : ℝ≥0∞) * cV ≤ ε * G.Vol x 1 := mul_le_mul_of_nonneg_left hlow zero_le
      _ ≤ ε * G.m x + G.m x := hkey
      _ = (ε + 1) * G.m x := by ring
  have h4 : ε * cV ≤ (ε + 1) * G.m x := ENNReal.coe_le_coe.mp h3
  rw [div_le_iff₀ (by positivity)]
  calc cV * ε = ε * cV := mul_comm _ _
    _ ≤ (ε + 1) * G.m x := h4
    _ = G.m x * (ε + 1) := mul_comm _ _

/-- Under `(p₀)`: `ℬ_{p,1}(f) ≤ C ‖∇_p f‖_p`. -/
theorem Bfun_one_le_gradNorm (hconn : G.Connected) {ε : ℝ≥0} (hE : G.EdgeLB ε) {p : ℝ}
    (hp : 0 < p) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : V → ℝ, G.Bfun p 1 f ≤ C * G.gradNorm p f := by
  have hε0 : (ε : ℝ≥0∞) ≠ 0 := by exact_mod_cast hE.1.ne'
  have hK₀t : (ε : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hε0
  refine ⟨((ε : ℝ≥0∞)⁻¹) ^ (1 / p), ENNReal.rpow_ne_top_of_nonneg (by positivity) hK₀t,
    fun f => ?_⟩
  have hpow : G.Bfun p 1 f ^ p ≤ (ε : ℝ≥0∞)⁻¹ * G.gradNorm p f ^ p := by
    rw [G.Bfun_rpow p 1 hp, gradNorm, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne',
      ENNReal.rpow_one, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun x => ?_
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun y => ?_
    have hmV : (G.m x : ℝ≥0∞) / G.Vol x 1 ≤ 1 :=
      ENNReal.div_le_of_le_mul (by rw [one_mul]; exact G.m_le_Vol x zero_le_one)
    split_ifs with hd
    · rcases G.eq_or_adj_of_dist_le_one hconn hd with hxy | hadj
      · subst hxy
        simp [ENNReal.zero_rpow_of_pos hp]
      · have hmy : (G.m y : ℝ≥0∞) ≤ (ε : ℝ≥0∞)⁻¹ * G.c x y := by
          rw [← ENNReal.div_eq_inv_mul,
            ENNReal.le_div_iff_mul_le (Or.inl hε0) (Or.inl ENNReal.coe_ne_top), mul_comm]
          exact_mod_cast G.edgeLB_mass hE hadj
        calc (G.m x : ℝ≥0∞) / G.Vol x 1 * (ENNReal.ofReal |f x - f y| ^ p * G.m y)
            ≤ 1 * (ENNReal.ofReal |f x - f y| ^ p * ((ε : ℝ≥0∞)⁻¹ * G.c x y)) :=
              mul_le_mul' hmV (mul_le_mul_of_nonneg_left hmy zero_le)
          _ = (ε : ℝ≥0∞)⁻¹ * ((G.c x y : ℝ≥0∞) * ENNReal.ofReal |f x - f y| ^ p) := by ring
    · simp
  calc G.Bfun p 1 f = (G.Bfun p 1 f ^ p) ^ (1 / p) := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]
    _ ≤ ((ε : ℝ≥0∞)⁻¹ * G.gradNorm p f ^ p) ^ (1 / p) := ENNReal.rpow_le_rpow hpow (by positivity)
    _ = ((ε : ℝ≥0∞)⁻¹) ^ (1 / p) * G.gradNorm p f := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          mul_one_div_cancel hp.ne', ENNReal.rpow_one]

/-- Under `inf m > 0` and `(V_{d_f})`: `‖∇_p g‖_p ≤ C ℬ_{p,1}(g)`. -/
theorem gradNorm_le_Bfun_one {df : ℝ} (hV : G.VolGrowth df) {m₀ : ℝ≥0} (hm₀ : 0 < m₀)
    (hm : ∀ x, m₀ ≤ G.m x) {p : ℝ} (hp : 0 < p) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ g : V → ℝ, G.gradNorm p g ≤ C * G.Bfun p 1 g := by
  obtain ⟨cV, CV, hcV, hVol⟩ := hV
  have hm0 : (m₀ : ℝ≥0∞) ≠ 0 := by exact_mod_cast hm₀.ne'
  set K₀ : ℝ≥0∞ := (CV : ℝ≥0∞) * (m₀ : ℝ≥0∞)⁻¹ with hK₀
  have hK₀t : K₀ ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.inv_ne_top.mpr hm0)
  refine ⟨K₀ ^ (1 / p), ENNReal.rpow_ne_top_of_nonneg (by positivity) hK₀t, fun g => ?_⟩
  have hV1 : ∀ x, G.Vol x 1 ≤ CV := fun x => by
    have h2 := (hVol x 1 le_rfl).2
    rwa [Real.one_rpow, ENNReal.ofReal_one, mul_one] at h2
  have hV0 : ∀ x, G.Vol x 1 ≠ 0 := fun x =>
    (lt_of_lt_of_le (by exact_mod_cast G.m_pos x) (G.m_le_Vol x zero_le_one)).ne'
  have hVt : ∀ x, G.Vol x 1 ≠ ⊤ := fun x => ne_top_of_le_ne_top ENNReal.coe_ne_top (hV1 x)
  have hpow : G.gradNorm p g ^ p ≤ K₀ * G.Bfun p 1 g ^ p := by
    rw [gradNorm, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one,
      G.Bfun_rpow p 1 hp, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun x => ?_
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun y => ?_
    by_cases hc : G.c x y = 0
    · rw [hc]
      simp
    · have hd : (G.dist x y : ℝ) ≤ 1 := by exact_mod_cast G.dist_le_one_of_c_ne_zero hc
      rw [if_pos hd]
      have hcm : (G.c x y : ℝ≥0∞) ≤ G.m x := by
        have hy : y ∈ G.nbr x := by
          by_contra hy
          exact hc (G.c_eq_zero x y hy)
        have := Finset.single_le_sum (f := fun z => G.c x z) (fun z _ => zero_le) hy
        exact ENNReal.coe_le_coe.mpr this
      have h2 : (1 : ℝ≥0∞) ≤ (G.m y : ℝ≥0∞) / m₀ := by
        rw [ENNReal.le_div_iff_mul_le (Or.inl hm0) (Or.inl ENNReal.coe_ne_top), one_mul]
        exact_mod_cast hm y
      have hmx : (G.m x : ℝ≥0∞) ≤ K₀ * ((G.m x : ℝ≥0∞) / G.Vol x 1 * G.m y) := by
        calc (G.m x : ℝ≥0∞) = (G.m x : ℝ≥0∞) / G.Vol x 1 * G.Vol x 1 :=
              (ENNReal.div_mul_cancel (hV0 x) (hVt x)).symm
          _ ≤ (G.m x : ℝ≥0∞) / G.Vol x 1 * CV := mul_le_mul_of_nonneg_left (hV1 x) zero_le
          _ ≤ (G.m x : ℝ≥0∞) / G.Vol x 1 * CV * ((G.m y : ℝ≥0∞) / m₀) :=
              le_mul_of_one_le_right zero_le h2
          _ = _ := by
              simp only [div_eq_mul_inv, hK₀]
              ring
      calc (G.c x y : ℝ≥0∞) * ENNReal.ofReal |g x - g y| ^ p
          ≤ K₀ * ((G.m x : ℝ≥0∞) / G.Vol x 1 * G.m y) * ENNReal.ofReal |g x - g y| ^ p :=
            mul_le_mul_of_nonneg_right (hcm.trans hmx) zero_le
        _ = K₀ * ((G.m x : ℝ≥0∞) / G.Vol x 1 * (ENNReal.ofReal |g x - g y| ^ p * G.m y)) := by
            ring
  calc G.gradNorm p g = (G.gradNorm p g ^ p) ^ (1 / p) := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]
    _ ≤ (K₀ * G.Bfun p 1 g ^ p) ^ (1 / p) := ENNReal.rpow_le_rpow hpow (by positivity)
    _ = K₀ ^ (1 / p) * G.Bfun p 1 g := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          mul_one_div_cancel hp.ne', ENNReal.rpow_one]

/-- Under `(p₀)` and `(V_{d_f})` (Theorem D at `s = 1`): `ℬ_{p,R}(f) ≤ C_R ‖∇_p f‖_p`. -/
theorem Bfun_fixed_of_edgeLB (hconn : G.Connected) {ε : ℝ≥0} (hE : G.EdgeLB ε) {df : ℝ}
    (hdf : 0 < df) (hV : G.VolGrowth df) {p : ℝ} (hp : 1 ≤ p) {R : ℝ} (hR : 1 ≤ R) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : V → ℝ, MemEllp G.m p f → G.Bfun p R f ≤ C * G.gradNorm p f := by
  obtain ⟨Cw, hCw⟩ := G.ball_weakMonotone hconn hdf (G.mass_lower_of_edgeLB hconn hE hV) hV hp
  obtain ⟨Ce, hCe, hBe⟩ := G.Bfun_one_le_gradNorm hconn hE (by linarith : (0 : ℝ) < p)
  refine ⟨Cw * ENNReal.ofReal (R ^ sigma p df) * Ce, ENNReal.mul_ne_top (ENNReal.mul_ne_top
    ENNReal.coe_ne_top ENNReal.ofReal_ne_top) hCe, fun f hf => ?_⟩
  have h := hCw f hf R 1 le_rfl hR
  rw [Real.one_rpow, ENNReal.ofReal_one, one_mul] at h
  calc G.Bfun p R f ≤ Cw * ENNReal.ofReal (R ^ sigma p df) * G.Bfun p 1 f := h
    _ ≤ Cw * ENNReal.ofReal (R ^ sigma p df) * (Ce * G.gradNorm p f) :=
        mul_le_mul_of_nonneg_left (hBe f) zero_le
    _ = _ := by ring

/-- The core of `prop:critical-rough-isometry`: `inf m > 0`, `(V_{d_f})` on both graphs and a
fixed-scale bound `ℬ_{p,R} ≲_R ‖∇_p ·‖_p` on `G` transfer ball admissibility from `G'` to `G`. -/
theorem ballAdmissible_of_roughIsom_core {V' : Type} [DecidableEq V'] {G' : WeightedGraph V'}
    {df : ℝ} (hdf : 0 ≤ df) (hV : G.VolGrowth df) (hV' : G'.VolGrowth df)
    {m₀ : ℝ≥0} (hm₀ : 0 < m₀) (hm : ∀ x, m₀ ≤ G.m x) {m₀' : ℝ≥0} (hm₀' : 0 < m₀')
    (hm' : ∀ x, m₀' ≤ G'.m x) {p : ℝ} (hp : 1 ≤ p)
    (hfix : ∀ R : ℝ, 1 ≤ R → ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ f : V → ℝ, MemEllp G.m p f → G.Bfun p R f ≤ C * G.gradNorm p f)
    {Φ : V → V'} {Ψ : V' → V} {A B : ℝ} (h : G.IsRoughIsomPair G' Φ Ψ A B) {α : ℝ}
    (hα : 0 ≤ α) (hadm : G'.BallAdmissible p α) : G.BallAdmissible p α := by
  have hp0 : 0 < p := by linarith
  have hA := h.one_le
  have hB := h.nonneg
  have hD : (1 : ℝ) ≤ A * B + 1 := by nlinarith
  have hΦf := h.fiber
  have hΨf := (h.symm').fiber
  obtain ⟨Kt, hKt, htr⟩ :=
    G.Bfun_comp_le G' hdf hV hV' hm₀ hm hm₀' hm' Φ hA hB h.up hD hΦf hp0
  obtain ⟨Kt', hKt', htr'⟩ :=
    G'.Bfun_comp_le G hdf hV' hV hm₀' hm' hm₀ hm Ψ hA hB h.up' hD hΨf hp0
  obtain ⟨Ke, hKe, hell⟩ := G.ellp_comp_le G' hV hV' hm₀ hm Ψ hD hΨf hm₀' hm' hp0
  have hR0 : (1 : ℝ) ≤ max 1 B := le_max_left _ _
  obtain ⟨Ka, hKa, happ⟩ := G.ellp_sub_comp_le hV hm₀ hm (fun x => Ψ (Φ x)) hR0
    (fun x => (h.inv x).trans (le_max_right _ _)) hp0
  obtain ⟨Kb, hKb, hBl⟩ := G.Bfun_le_ellp hV hp
  obtain ⟨C1, hC1t, hC1⟩ := hfix (max 1 B) hR0
  obtain ⟨C2, hC2t, hC2⟩ := hfix (A * 1 + B) (by linarith)
  obtain ⟨Cg, hCgt, hCg⟩ := G'.gradNorm_le_Bfun_one hV' hm₀' hm' hp0
  obtain ⟨Ca, hCa⟩ := hadm
  set K1 : ℝ≥0∞ := Kb * Ka * C1 with hK1
  set K2 : ℝ≥0∞ := Kt * Ca * ENNReal.ofReal ((A + B) ^ α) * Cg * Kt' * C2 with hK2
  have hK1t : K1 ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top hKb hKa) hC1t
  have hK2t : K2 ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top hKt ENNReal.coe_ne_top) ENNReal.ofReal_ne_top)
      hCgt) hKt') hC2t
  refine ⟨(K1 + K2).toNNReal, fun f hf r hr => ?_⟩
  rw [ENNReal.coe_toNNReal (ENNReal.add_ne_top.mpr ⟨hK1t, hK2t⟩)]
  have hgm : MemEllp G'.m p (f ∘ Ψ) :=
    lt_of_le_of_lt (hell f) (ENNReal.mul_ne_top hKe hf.ne).lt_top
  have hsplit : f = (fun x => f x - f (Ψ (Φ x))) + (f ∘ Ψ) ∘ Φ := by
    funext x
    simp only [Pi.add_apply, Function.comp_apply, sub_add_cancel]
  have hX : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (r ^ α) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_rpow hr hα)
  have hT1 : G.Bfun p r (fun x => f x - f (Ψ (Φ x))) ≤ K1 * G.gradNorm p f := by
    calc G.Bfun p r (fun x => f x - f (Ψ (Φ x)))
        ≤ Kb * ellpNorm G.m p (fun x => f x - f (Ψ (Φ x))) := hBl _ r hr
      _ ≤ Kb * (Ka * G.Bfun p (max 1 B) f) := mul_le_mul_of_nonneg_left (happ f) zero_le
      _ ≤ Kb * (Ka * (C1 * G.gradNorm p f)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hC1 f hf) zero_le) zero_le
      _ = K1 * G.gradNorm p f := by rw [hK1]; ring
  have hgrad : G'.gradNorm p (f ∘ Ψ) ≤ Cg * (Kt' * (C2 * G.gradNorm p f)) := by
    calc G'.gradNorm p (f ∘ Ψ) ≤ Cg * G'.Bfun p 1 (f ∘ Ψ) := hCg _
      _ ≤ Cg * (Kt' * G.Bfun p (A * 1 + B) f) :=
          mul_le_mul_of_nonneg_left (htr' f 1 le_rfl) zero_le
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hC2 f hf) zero_le) zero_le
  have hT2 : G.Bfun p r ((f ∘ Ψ) ∘ Φ) ≤ K2 * ENNReal.ofReal (r ^ α) * G.gradNorm p f := by
    calc G.Bfun p r ((f ∘ Ψ) ∘ Φ) ≤ Kt * G'.Bfun p (A * r + B) (f ∘ Ψ) := htr (f ∘ Ψ) r hr
      _ ≤ Kt * (Ca * ENNReal.ofReal ((A * r + B) ^ α) * G'.gradNorm p (f ∘ Ψ)) :=
          mul_le_mul_of_nonneg_left (hCa _ hgm _ (by nlinarith)) zero_le
      _ ≤ Kt * (Ca * (ENNReal.ofReal ((A + B) ^ α) * ENNReal.ofReal (r ^ α)) *
            (Cg * (Kt' * (C2 * G.gradNorm p f)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul' (mul_le_mul_of_nonneg_left
            (ofReal_affine_rpow_le (by linarith) hB hr hα) zero_le) hgrad) zero_le
      _ = K2 * ENNReal.ofReal (r ^ α) * G.gradNorm p f := by rw [hK2]; ring
  calc G.Bfun p r f = G.Bfun p r ((fun x => f x - f (Ψ (Φ x))) + (f ∘ Ψ) ∘ Φ) :=
        congrArg (G.Bfun p r) hsplit
    _ ≤ G.Bfun p r (fun x => f x - f (Ψ (Φ x))) + G.Bfun p r ((f ∘ Ψ) ∘ Φ) :=
        G.Bfun_add_le hp r _ _
    _ ≤ K1 * G.gradNorm p f + K2 * ENNReal.ofReal (r ^ α) * G.gradNorm p f := add_le_add hT1 hT2
    _ ≤ K1 * ENNReal.ofReal (r ^ α) * G.gradNorm p f +
          K2 * ENNReal.ofReal (r ^ α) * G.gradNorm p f :=
        add_le_add (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right zero_le hX)
          zero_le) le_rfl
    _ = (K1 + K2) * ENNReal.ofReal (r ^ α) * G.gradNorm p f := by ring

/-- [T1] `thm:critical-bounds`, upper half of `eq:critical-ball-bounds`: under (p₀) and
(V_{d_f}), `σ_p = 1 + (d_f - 1)/p` is admissible for the ball averaged functionals (Theorem D at
`s = 1` and `ℬ_{p,1} ≲ ‖∇_p ·‖_p`). -/
theorem ballAdmissible_sigma_of_edgeLB (hconn : G.Connected) {ε : ℝ≥0} (hE : G.EdgeLB ε)
    {df : ℝ} (hdf : 0 < df) (hV : G.VolGrowth df) {p : ℝ} (hp : 1 ≤ p) :
    G.BallAdmissible p (sigma p df) := by
  obtain ⟨Cw, hCw⟩ := G.ball_weakMonotone hconn hdf (G.mass_lower_of_edgeLB hconn hE hV) hV hp
  obtain ⟨Ce, hCe, hBe⟩ := G.Bfun_one_le_gradNorm hconn hE (by linarith : (0 : ℝ) < p)
  refine ⟨((Cw : ℝ≥0∞) * Ce).toNNReal, fun f hf r hr => ?_⟩
  rw [ENNReal.coe_toNNReal (ENNReal.mul_ne_top ENNReal.coe_ne_top hCe)]
  have h := hCw f hf r 1 le_rfl hr
  rw [Real.one_rpow, ENNReal.ofReal_one, one_mul] at h
  calc G.Bfun p r f ≤ Cw * ENNReal.ofReal (r ^ sigma p df) * G.Bfun p 1 f := h
    _ ≤ Cw * ENNReal.ofReal (r ^ sigma p df) * (Ce * G.gradNorm p f) :=
        mul_le_mul_of_nonneg_left (hBe f) zero_le
    _ = (Cw : ℝ≥0∞) * Ce * ENNReal.ofReal (r ^ sigma p df) * G.gradNorm p f := by ring

/-- [T1] `eq:critical-ball-bounds`: under (p₀) and (V_{d_f}), `1 ≤ α_p^B ≤ σ_p`. -/
theorem critB_bounds_of_edgeLB [Nonempty V] (hconn : G.Connected) {ε : ℝ≥0} (hE : G.EdgeLB ε)
    {df : ℝ} (hdf : 0 < df) (hV : G.VolGrowth df) {p : ℝ} (hp : 1 ≤ p) :
    1 ≤ G.critB p ∧ G.critB p ≤ sigma p df := by
  have hσ := G.ballAdmissible_sigma_of_edgeLB hconn hE hdf hV hp
  have hσ0 : 0 ≤ sigma p df := sigma_nonneg hp hdf
  exact ⟨G.le_critB hσ0 hσ (fun b _ hb => G.one_le_of_ballAdmissible hconn hdf hV hp hb),
    G.critB_le hσ0 hσ⟩

/-- [T1] `prop:critical-rough-isometry`, the `(p₀)` case: if `G`, `G'` satisfy `(p₀)` and
`(V_{d_f})` with the same `d_f`, rough isometries preserve ball admissibility. -/
theorem ballAdmissible_roughIsom_iff_edge {V' : Type} [DecidableEq V'] {G' : WeightedGraph V'}
    (hconn : G.Connected) (hconn' : G'.Connected) {ε ε' : ℝ≥0} (hE : G.EdgeLB ε)
    (hE' : G'.EdgeLB ε') {df : ℝ} (hdf : 0 < df) (hV : G.VolGrowth df) (hV' : G'.VolGrowth df)
    {Φ : V → V'} {Ψ : V' → V} {A B : ℝ} (h : G.IsRoughIsomPair G' Φ Ψ A B) {p α : ℝ}
    (hp : 1 ≤ p) (hα : 0 ≤ α) : G.BallAdmissible p α ↔ G'.BallAdmissible p α := by
  obtain ⟨m₀, hm₀, hm⟩ := G.mass_lower_of_edgeLB hconn hE hV
  obtain ⟨m₀', hm₀', hm'⟩ := G'.mass_lower_of_edgeLB hconn' hE' hV'
  exact ⟨fun hG => G'.ballAdmissible_of_roughIsom_core hdf.le hV' hV hm₀' hm' hm₀ hm hp
      (fun R hR => G'.Bfun_fixed_of_edgeLB hconn' hE' hdf hV' hp hR) h.symm' hα hG,
    fun hG' => G.ballAdmissible_of_roughIsom_core hdf.le hV hV' hm₀ hm hm₀' hm' hp
      (fun R hR => G.Bfun_fixed_of_edgeLB hconn hE hdf hV hp hR) h hα hG'⟩

/-- [T1] `prop:critical-rough-isometry`, the `(p₀)` case: `α_p^B(G) = α_p^B(G')`. -/
theorem critB_roughIsom_edge {V' : Type} [DecidableEq V'] {G' : WeightedGraph V'}
    (hconn : G.Connected) (hconn' : G'.Connected) {ε ε' : ℝ≥0} (hE : G.EdgeLB ε)
    (hE' : G'.EdgeLB ε') {df : ℝ} (hdf : 0 < df) (hV : G.VolGrowth df) (hV' : G'.VolGrowth df)
    {Φ : V → V'} {Ψ : V' → V} {A B : ℝ} (h : G.IsRoughIsomPair G' Φ Ψ A B) {p : ℝ}
    (hp : 1 ≤ p) : G.critB p = G'.critB p := by
  unfold critB
  congr 1
  ext a
  simp only [Set.mem_setOf_eq]
  exact ⟨fun ⟨ha, hA⟩ => ⟨ha, (G.ballAdmissible_roughIsom_iff_edge hconn hconn' hE hE' hdf hV
    hV' h hp ha).mp hA⟩, fun ⟨ha, hA⟩ => ⟨ha, (G.ballAdmissible_roughIsom_iff_edge hconn hconn'
    hE hE' hdf hV hV' h hp ha).mpr hA⟩⟩

/-- [T1] Heat kernel weak monotonicity `(WM_{p,α})` gives the two-scale ball inequality
`s^{d_w α} ℬ_{p,r}(f) ≤ C r^{d_w α} ℬ_{p,s}(f)` for real `r ≥ s ≥ 1`, under (LB) and (SG)
(the argument in the proof of `thm:cayley-WM`, with `n = ⌈r^{d_w}⌉`, `k = ⌊s^{d_w}⌋`). -/
theorem ball_twoScale_of_heatWM (hconn : G.Connected) {ε : ℝ≥0} (hLB : G.DiagLB ε) {df dw : ℝ}
    (hSG : G.SubGaussian df dw) {p α : ℝ} (hp : 1 ≤ p) (hα : 0 ≤ α)
    (hW : WeakMonotone G.m G.heatK p α) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : V → ℝ, MemEllp G.m p f → ∀ r s : ℝ, 1 ≤ s → s ≤ r →
      ENNReal.ofReal (s ^ (dw * α)) * G.Bfun p r f ≤
        C * ENNReal.ofReal (r ^ (dw * α)) * G.Bfun p s f := by
  have hp0 : 0 < p := by linarith
  have hdw : 2 ≤ dw := hSG.2.1
  have hdw0 : 0 < dw := by linarith
  obtain ⟨Cc, hc⟩ := G.ball_heat_comparison hconn hLB hSG hp
  obtain ⟨Cb, hCb⟩ := G.Bfun_le_Bfun (G.volGrowth_of_SG hLB hSG) hp0
  obtain ⟨Cw, hCw⟩ := hW
  set K : ℝ≥0∞ := ENNReal.ofReal (2 ^ α) * Cb * Cc * Cw * ENNReal.ofReal (2 ^ α) * Cc * Cb with hK
  have hKt : K ≠ ⊤ := by
    rw [hK]
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.coe_ne_top)
        ENNReal.coe_ne_top) ENNReal.coe_ne_top) ENNReal.ofReal_ne_top) ENNReal.coe_ne_top)
      ENNReal.coe_ne_top
  refine ⟨K, hKt, fun f hf r s hs hsr => ?_⟩
  have hr : 1 ≤ r := hs.trans hsr
  have hr0 : 0 < r := by linarith
  have hs0 : 0 < s := by linarith
  have h2le : (2 : ℝ) ^ (1 / dw) ≤ 2 :=
    calc (2 : ℝ) ^ (1 / dw) ≤ 2 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by rw [div_le_one hdw0]; linarith)
      _ = 2 := Real.rpow_one 2
  -- the large time `n`
  set n := ⌈r ^ dw⌉₊ with hn
  have hrdw : 1 ≤ r ^ dw := Real.one_le_rpow hr hdw0.le
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (by
    rw [hn]; exact (Nat.ceil_pos.mpr (by linarith)).ne')
  have hn_ge : r ^ dw ≤ n := Nat.le_ceil _
  have hn_le : (n : ℝ) ≤ 2 * r ^ dw := by
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ r ^ dw)
    rw [← hn] at this
    linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hρ1 : r ≤ (n : ℝ) ^ (1 / dw) := by
    calc r = (r ^ dw) ^ (1 / dw) := by
          rw [← Real.rpow_mul hr0.le, mul_one_div_cancel hdw0.ne', Real.rpow_one]
      _ ≤ (n : ℝ) ^ (1 / dw) := Real.rpow_le_rpow (by positivity) hn_ge (by positivity)
  have hρ2 : (n : ℝ) ^ (1 / dw) ≤ 2 * r := by
    calc (n : ℝ) ^ (1 / dw) ≤ (2 * r ^ dw) ^ (1 / dw) :=
          Real.rpow_le_rpow hn0.le hn_le (by positivity)
      _ = 2 ^ (1 / dw) * r := by
          rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hr0.le,
            mul_one_div_cancel hdw0.ne', Real.rpow_one]
      _ ≤ 2 * r := by gcongr
  have hnα : (n : ℝ≥0∞) ^ α ≤ ENNReal.ofReal (2 ^ α) * ENNReal.ofReal (r ^ (dw * α)) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast,
      ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg n) hα]
    apply ENNReal.ofReal_le_ofReal
    calc (n : ℝ) ^ α ≤ (2 * r ^ dw) ^ α := Real.rpow_le_rpow hn0.le hn_le hα
      _ = 2 ^ α * r ^ (dw * α) := by
          rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hr0.le]
  -- the small time `k`
  set k := ⌊s ^ dw⌋₊ with hk
  have hsdw : 1 ≤ s ^ dw := Real.one_le_rpow hs hdw0.le
  have hk1 : 1 ≤ k := by
    rw [hk]
    exact Nat.le_floor (by exact_mod_cast hsdw)
  have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hk_le : (k : ℝ) ≤ s ^ dw := Nat.floor_le (by linarith)
  have hk_ge : s ^ dw ≤ 2 * k := by
    have := Nat.lt_floor_add_one (s ^ dw)
    rw [← hk] at this
    linarith
  have hk0 : (0 : ℝ) < k := by linarith
  have hkn : k ≤ n := by
    have : (k : ℝ) ≤ n :=
      calc (k : ℝ) ≤ s ^ dw := hk_le
        _ ≤ r ^ dw := Real.rpow_le_rpow hs0.le hsr hdw0.le
        _ ≤ n := hn_ge
    exact_mod_cast this
  have hκ1 : (k : ℝ) ^ (1 / dw) ≤ s := by
    calc (k : ℝ) ^ (1 / dw) ≤ (s ^ dw) ^ (1 / dw) :=
          Real.rpow_le_rpow hk0.le hk_le (by positivity)
      _ = s := by rw [← Real.rpow_mul hs0.le, mul_one_div_cancel hdw0.ne', Real.rpow_one]
  have hκ2 : s ≤ 2 * (k : ℝ) ^ (1 / dw) := by
    calc s = (s ^ dw) ^ (1 / dw) := by
          rw [← Real.rpow_mul hs0.le, mul_one_div_cancel hdw0.ne', Real.rpow_one]
      _ ≤ (2 * (k : ℝ)) ^ (1 / dw) := Real.rpow_le_rpow (by positivity) hk_ge (by positivity)
      _ = 2 ^ (1 / dw) * (k : ℝ) ^ (1 / dw) := Real.mul_rpow (by norm_num) hk0.le
      _ ≤ 2 * (k : ℝ) ^ (1 / dw) := by gcongr
  have hκ0 : 1 ≤ (k : ℝ) ^ (1 / dw) := Real.one_le_rpow hk1' (by positivity)
  have hsk : ENNReal.ofReal (s ^ (dw * α)) ≤ ENNReal.ofReal (2 ^ α) * (k : ℝ≥0∞) ^ α := by
    rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg k) hα,
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc s ^ (dw * α) = (s ^ dw) ^ α := Real.rpow_mul hs0.le _ _
      _ ≤ (2 * (k : ℝ)) ^ α := Real.rpow_le_rpow (by positivity) hk_ge hα
      _ = 2 ^ α * (k : ℝ) ^ α := Real.mul_rpow (by norm_num) hk0.le
  have hBr : G.Bfun p r f ≤ Cb * (Cc * G.NH p n f) :=
    (hCb f r _ hr hρ1 hρ2).trans (mul_le_mul_of_nonneg_left (hc f n hn1).1 zero_le)
  have hNk : G.NH p k f ≤ Cc * (Cb * G.Bfun p s f) :=
    (hc f k hk1).2.trans (mul_le_mul_of_nonneg_left (hCb f _ s hκ0 hκ1 hκ2) zero_le)
  have hWM : (k : ℝ≥0∞) ^ α * G.NH p n f ≤ Cw * (n : ℝ≥0∞) ^ α * G.NH p k f :=
    hCw f hf n k hk1 hkn
  calc ENNReal.ofReal (s ^ (dw * α)) * G.Bfun p r f
      ≤ ENNReal.ofReal (2 ^ α) * (k : ℝ≥0∞) ^ α * (Cb * (Cc * G.NH p n f)) :=
        mul_le_mul' hsk hBr
    _ = ENNReal.ofReal (2 ^ α) * Cb * Cc * ((k : ℝ≥0∞) ^ α * G.NH p n f) := by ring
    _ ≤ ENNReal.ofReal (2 ^ α) * Cb * Cc * (Cw * (ENNReal.ofReal (2 ^ α) *
          ENNReal.ofReal (r ^ (dw * α))) * (Cc * (Cb * G.Bfun p s f))) :=
        mul_le_mul_of_nonneg_left (hWM.trans (mul_le_mul' (mul_le_mul_of_nonneg_left hnα
          zero_le) hNk)) zero_le
    _ = K * ENNReal.ofReal (r ^ (dw * α)) * G.Bfun p s f := by rw [hK]; ring

/-- [T1] `thm:cayley-WM`, first display, in the abstract Gaussian setting: under (LB),
`(SG_{D,2})` and `(wBE(1))`, `r^{-1} ℬ_{p,r}(f) ≤ C s^{-1} ℬ_{p,s}(f)` for `r ≥ s ≥ 1`. -/
theorem gaussian_ball_twoScale [Nonempty V] (hconn : G.Connected) {ε : ℝ≥0} (hLB : G.DiagLB ε)
    {D : ℝ} (hSG : G.SubGaussian D 2) (hwBE : G.WeakBE 2 1) {p : ℝ} (hp : 1 ≤ p)
    (hRT : 1 < p → p ≤ 2 → RieszThorinHyp) (hN : 2 < p → NPSSBound p) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : V → ℝ, MemEllp G.m p f → ∀ r s : ℝ, 1 ≤ s → s ≤ r →
      ENNReal.ofReal s * G.Bfun p r f ≤ C * ENNReal.ofReal r * G.Bfun p s f := by
  obtain ⟨C, hCt, hC⟩ := G.ball_twoScale_of_heatWM hconn hLB hSG hp (by norm_num)
    (G.gaussian_WM hconn hLB hSG hwBE hp hRT hN).1
  refine ⟨C, hCt, fun f hf r s hs hsr => ?_⟩
  have h := hC f hf r s hs hsr
  rwa [show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one, Real.rpow_one] at h

end RoughIsom

section Cayley2

variable {Γ : Type} [Group Γ] [DecidableEq Γ]

/-- [T1] `thm:cayley-WM`, first display: `r^{-1} ℬ_{p,r}(f) ≤ C_p s^{-1} ℬ_{p,s}(f)` for
`r ≥ s ≥ 1` on the lazy Cayley graph (Gaussian bounds as T3 hypotheses). -/
theorem cayley_ball_twoScale (S : Finset Γ) (hS1 : (1 : Γ) ∉ S) (hSs : ∀ a ∈ S, a⁻¹ ∈ S)
    (hne : S.Nonempty) (hconn : (cayley S hS1 hSs).Connected) {D : ℝ}
    (hSG : (cayley S hS1 hSs).SubGaussian D 2) (hwBE : (cayley S hS1 hSs).WeakBE 2 1) {p : ℝ}
    (hp : 1 ≤ p) (hRT : 1 < p → p ≤ 2 → RieszThorinHyp) (hN : 2 < p → NPSSBound p) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : Γ → ℝ, MemEllp (cayley S hS1 hSs).m p f →
      ∀ r s : ℝ, 1 ≤ s → s ≤ r →
        ENNReal.ofReal s * (cayley S hS1 hSs).Bfun p r f ≤
          C * ENNReal.ofReal r * (cayley S hS1 hSs).Bfun p s f := by
  haveI : Nonempty Γ := ⟨1⟩
  exact (cayley S hS1 hSs).gaussian_ball_twoScale hconn (cayley_DiagLB S hS1 hSs hne) hSG hwBE hp
    hRT hN

end Cayley2

section FractalExamples

variable {V : Type} [DecidableEq V] (G : WeightedGraph V)

open scoped Pointwise in
/-- [T1] Under (LB) and (SG_{d_f,d_w}): `α_p^B = d_w α_p^H` (`prop:critical-comparison`). -/
theorem critB_eq_dw_mul_critH (hconn : G.Connected) {ε : ℝ≥0} (hLB : G.DiagLB ε) {df dw : ℝ}
    (hSG : G.SubGaussian df dw) {p : ℝ} (hp : 1 ≤ p) : G.critB p = dw * G.critH p := by
  have hdw0 : 0 < dw := by linarith [hSG.2.1]
  have hset : {a : ℝ | 0 ≤ a ∧ G.BallAdmissible p a} =
      dw • {α : ℝ | 0 ≤ α ∧ PropP G.m G.heatK p α} := by
    ext a
    simp only [Set.mem_setOf_eq, Set.mem_smul_set, smul_eq_mul]
    constructor
    · rintro ⟨ha, hA⟩
      refine ⟨a / dw, ⟨div_nonneg ha hdw0.le, ?_⟩, mul_div_cancel₀ a hdw0.ne'⟩
      rw [G.critical_comparison hconn hLB hSG hp (div_nonneg ha hdw0.le),
        mul_div_cancel₀ a hdw0.ne']
      exact hA
    · rintro ⟨α, ⟨hα, hP⟩, rfl⟩
      exact ⟨mul_nonneg hdw0.le hα, (G.critical_comparison hconn hLB hSG hp hα).mp hP⟩
  unfold critB critH
  rw [hset, Real.sInf_smul_of_nonneg hdw0.le, smul_eq_mul]

/-- [T1] Vicsek-type graphs (`sec:examples-fractals`, `eq:critical-Vicsek`), abstract form:
under (LB), (SG_{d_f,d_w}) and the cutoff functions of the Vicsek example,
`α_p^H = σ_p/d_w` and `α_p^B = σ_p = (d_f + p - 1)/p`, both attained, with weak monotonicity
of both families at these exponents. -/
theorem critical_vicsek_type [Nonempty V] (hconn : G.Connected) {ε : ℝ≥0} (hLB : G.DiagLB ε)
    {df dw : ℝ} (hSG : G.SubGaussian df dw) {p : ℝ} (hp : 1 ≤ p) {c Cc : ℝ} (hc : 0 < c)
    (hCc : 0 < Cc)
    (hcut : ∀ K : ℝ, ∃ R : ℝ, K ≤ R ∧ 1 ≤ R ∧ ∃ (f : V → ℝ) (S : Finset V),
      (∀ x, f x ≠ 0 → x ∈ S) ∧ ∑ x ∈ S, (G.m x : ℝ) ≤ Cc * R ^ df ∧
      c * R ^ df ≤ ∑ x ∈ S, |f x| ^ p * (G.m x : ℝ) ∧
      G.gradNorm p f ≤ ENNReal.ofReal (Cc * R ^ (df / p - sigma p df))) :
    WeakMonotone G.m G.heatK p (sigma p df / dw) ∧ G.critH p = sigma p df / dw ∧
      G.BallAdmissible p (sigma p df) ∧ G.critB p = sigma p df ∧
      ∃ C : ℝ≥0, ∀ f : V → ℝ, MemEllp G.m p f → ∀ r s : ℝ, 1 ≤ s → s ≤ r →
        ENNReal.ofReal (s ^ sigma p df) * G.Bfun p r f ≤
          C * ENNReal.ofReal (r ^ sigma p df) * G.Bfun p s f := by
  have hdw0 : 0 < dw := by linarith [hSG.2.1]
  obtain ⟨hWM, hlow⟩ := G.critical_of_cutoffs hconn hLB hSG hp hc hCc hcut
  have hσ0 : 0 ≤ sigma p df / dw := div_nonneg (sigma_nonneg hp hSG.1) hdw0.le
  have hH : G.critH p = sigma p df / dw :=
    le_antisymm (G.critH_le hσ0 hWM.propP) (G.le_critH hσ0 hWM.propP hlow)
  refine ⟨hWM, hH, G.ballAdmissible_sigma hconn hLB hSG hp, ?_,
    G.ball_weakMonotone hconn hSG.1 (G.mass_lower_of_SG hLB hSG) (G.volGrowth_of_SG hLB hSG) hp⟩
  rw [G.critB_eq_dw_mul_critH hconn hLB hSG hp, hH, mul_div_cancel₀ _ hdw0.ne']

/-- [T1] Gasket-type graphs at `p = 1` (`eq:critical-gasket`, first half), abstract form:
under (LB), (SG_{d_f,d_w}) and finite sets of unbounded measure with bounded perimeter,
`α_1^H = d_f/d_w` and `α_1^B = d_f`, both attained. -/
theorem critical_gasket_type_one (hconn : G.Connected) {ε : ℝ≥0} (hLB : G.DiagLB ε)
    {df dw : ℝ} (hSG : G.SubGaussian df dw) (A : ℕ → Finset V)
    (hA : ∀ K : ℝ, ∃ j, K ≤ ∑ x ∈ A j, (G.m x : ℝ))
    (hPer : ∃ B : ℝ, ∀ j, G.gradNorm 1 (fun x => if x ∈ A j then 1 else 0) ≤ ENNReal.ofReal B) :
    PropP G.m G.heatK 1 (df / dw) ∧ G.critH 1 = df / dw ∧
      G.BallAdmissible 1 df ∧ G.critB 1 = df := by
  have hdw0 : 0 < dw := by linarith [hSG.2.1]
  obtain ⟨hP, hlow⟩ := G.alpha_one_of_bounded_perimeter hconn hLB hSG A hA hPer
  have h0 : 0 ≤ df / dw := div_nonneg hSG.1.le hdw0.le
  have hH : G.critH 1 = df / dw := le_antisymm (G.critH_le h0 hP) (G.le_critH h0 hP hlow)
  have hB : G.BallAdmissible 1 df := by
    have h := (G.critical_comparison hconn hLB hSG le_rfl h0).mp hP
    rwa [mul_div_cancel₀ _ hdw0.ne'] at h
  refine ⟨hP, hH, hB, ?_⟩
  rw [G.critB_eq_dw_mul_critH hconn hLB hSG le_rfl, hH, mul_div_cancel₀ _ hdw0.ne']

theorem beta_nonneg_of_le_two {p κ dw : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (hdw0 : 0 < dw)
    (hκ0 : 0 ≤ κ) (hκ : κ ≤ dw) : 0 ≤ beta p κ dw := by
  unfold beta
  have hp0 : 0 < p := by linarith
  have hθ0 : 0 ≤ κ / dw := div_nonneg hκ0 hdw0.le
  have hθ1 : κ / dw ≤ 1 := by rw [div_le_one hdw0]; exact hκ
  have ht1 : 1 ≤ 2 / p := by rw [le_div_iff₀ hp0]; linarith
  have ht2 : 2 / p ≤ 2 := by rw [div_le_iff₀ hp0]; linarith
  have hinv : 1 / p = (2 / p) / 2 := by ring
  rw [hinv]
  nlinarith [mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr hθ1)]

/-- [T1] Strongly recurrent graphs, `1 ≤ p ≤ 2` (the gasket and carpet examples): under (LB),
(SG_{d_f,d_w}) with `d_f < d_w`, and (wBE(κ)), `κ = d_w - d_f`,
`1/2 ≤ α_p^H ≤ β_p(κ)` with `β_p(κ)` admissible, and `α_p^B = d_w α_p^H`. -/
theorem critical_strongly_recurrent_le_two [Nonempty V] (hconn : G.Connected) {ε : ℝ≥0}
    (hLB : G.DiagLB ε) {df dw : ℝ} (hSG : G.SubGaussian df dw) (hfw : df < dw)
    (hwBE : G.WeakBE dw (dw - df)) {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2)
    (hRT : 1 < p → RieszThorinHyp) :
    PropP G.m G.heatK p (beta p (dw - df) dw) ∧ 1 / 2 ≤ G.critH p ∧
      G.critH p ≤ beta p (dw - df) dw ∧ G.critB p = dw * G.critH p := by
  have hdw0 : 0 < dw := by linarith [hSG.2.1]
  have hβ0 := beta_nonneg_of_le_two hp1 hp2 hdw0 (by linarith : (0 : ℝ) ≤ dw - df)
    (by linarith [hSG.1])
  have hP := (G.heat_weakMonotone_beta hconn hLB hSG hSG.2.1 (by linarith) (by linarith [hSG.1])
    hwBE hp1 hp2 hRT).propP
  exact ⟨hP, G.le_critH hβ0 hP (fun b hb hPb => G.heat_lower_half hconn hLB hSG hp1 hp2 hb hPb),
    G.critH_le hβ0 hP, G.critB_eq_dw_mul_critH hconn hLB hSG hp1⟩

/-- [T1] `eq:critical-strongly-recurrent-large-p`: under (LB), (SG_{d_f,d_w}) and (wBE(κ)),
`κ = d_w - d_f ≥ 0`, for `2 ≤ p < ∞`:
`max{1/d_w, β_p(κ)} ≤ α_p^H ≤ min{1/2, (d_f + p - 1)/(p d_w)}`. -/
theorem critical_strongly_recurrent_ge_two [Nonempty V] (hconn : G.Connected) {ε : ℝ≥0}
    (hLB : G.DiagLB ε) {df dw : ℝ} (hSG : G.SubGaussian df dw) (hfw : df ≤ dw)
    (hwBE : G.WeakBE dw (dw - df)) {p : ℝ} (hp : 2 ≤ p) (hN : 2 < p → NPSSBound p) :
    max (1 / dw) (beta p (dw - df) dw) ≤ G.critH p ∧
      G.critH p ≤ min (1 / 2) (sigma p df / dw) := by
  have hdw0 : 0 < dw := by linarith [hSG.2.1]
  have hp1 : 1 ≤ p := by linarith
  have hσ0 : 0 ≤ sigma p df / dw := div_nonneg (sigma_nonneg hp1 hSG.1) hdw0.le
  have hσP := (G.heat_weakMonotone_sigma hconn hLB hSG hp1).propP
  have hhalf : PropP G.m G.heatK p (1 / 2) := by
    have h := (G.thmA_weakMonotone hp1 hLB hN).propP
    rwa [min_eq_right hp] at h
  refine ⟨G.le_critH hσ0 hσP (fun b hb hPb => max_le
      (G.inv_dw_le_of_propP hconn hLB hSG hp1 hb hPb)
      (G.heat_lower_beta hconn hLB hSG (by linarith) hwBE hp hb hPb)),
    le_min (G.critH_le (by norm_num) hhalf) (G.critH_le hσ0 hσP)⟩

end FractalExamples

section Kanai

variable {V : Type} [DecidableEq V] (G : WeightedGraph V)

/-- A rough isometry in the sense of Kanai: `A⁻¹ d(x,y) - B ≤ d'(Φx,Φy) ≤ A d(x,y) + B`,
and every vertex of `V'` lies within `D₀` of `Φ(V)`. -/
structure IsRoughIsometry {V' : Type} (G' : WeightedGraph V') (Φ : V → V') (A B D₀ : ℝ) :
    Prop where
  one_le : 1 ≤ A
  nonneg : 0 ≤ B
  dense_nonneg : 0 ≤ D₀
  up : ∀ x y, (G'.dist (Φ x) (Φ y) : ℝ) ≤ A * G.dist x y + B
  low : ∀ x y, (G.dist x y : ℝ) / A - B ≤ G'.dist (Φ x) (Φ y)
  dense : ∀ x', ∃ x, (G'.dist x' (Φ x) : ℝ) ≤ D₀

/-- [T1] A rough isometry has a coarse inverse (Kanai): there are `Ψ` and `B₁` such that
`(Φ, Ψ)` is a coarse-inverse pair with constants `A`, `B₁`. -/
theorem IsRoughIsometry.exists_pair {V' : Type} [DecidableEq V'] {G' : WeightedGraph V'}
    (hconn' : G'.Connected) {Φ : V → V'} {A B D₀ : ℝ} (h : G.IsRoughIsometry G' Φ A B D₀) :
    ∃ (Ψ : V' → V) (B₁ : ℝ), G.IsRoughIsomPair G' Φ Ψ A B₁ := by
  choose Ψ hΨ using h.dense
  have hA := h.one_le
  have hB := h.nonneg
  have hD := h.dense_nonneg
  have hA0 : 0 < A := by linarith
  have hlow : ∀ x y, (G.dist x y : ℝ) ≤ A * ((G'.dist (Φ x) (Φ y) : ℝ) + B) := fun x y => by
    have h1 := h.low x y
    have h2 : (G.dist x y : ℝ) / A ≤ G'.dist (Φ x) (Φ y) + B := by linarith
    rwa [div_le_iff₀ hA0, mul_comm] at h2
  have tri : ∀ a b c : V', (G'.dist a c : ℝ) ≤ G'.dist a b + G'.dist b c := fun a b c => by
    exact_mod_cast G'.dist_triangle hconn' a b c
  have hsym : ∀ a b : V', (G'.dist a b : ℝ) = G'.dist b a := fun a b => by
    exact_mod_cast G'.dist_comm' a b
  obtain ⟨B₁, hB₁⟩ : ∃ B₁ : ℝ, B₁ = A * (2 * D₀ + B) + B := ⟨_, rfl⟩
  have hAp : 1 * (2 * D₀ + B) ≤ A * (2 * D₀ + B) :=
    mul_le_mul_of_nonneg_right hA (by linarith)
  have hB₁0 : 0 ≤ B₁ := by linarith
  have hB₁2 : 2 * D₀ + B ≤ B₁ := by linarith
  have hAB₁ : 1 * B₁ ≤ A * B₁ := mul_le_mul_of_nonneg_right hA hB₁0
  have hmid : ∀ x' y', (G'.dist (Φ (Ψ x')) (Φ (Ψ y')) : ℝ) ≤ G'.dist x' y' + 2 * D₀ :=
    fun x' y' => by
      have h1 := tri (Φ (Ψ x')) x' (Φ (Ψ y'))
      have h2 := tri x' y' (Φ (Ψ y'))
      have h3 := hΨ x'
      have h4 := hΨ y'
      rw [hsym (Φ (Ψ x')) x'] at h1
      linarith
  have hmid' : ∀ x' y', (G'.dist x' y' : ℝ) ≤ G'.dist (Φ (Ψ x')) (Φ (Ψ y')) + 2 * D₀ :=
    fun x' y' => by
      have h1 := tri x' (Φ (Ψ x')) y'
      have h2 := tri (Φ (Ψ x')) (Φ (Ψ y')) y'
      have h3 := hΨ x'
      have h4 := hΨ y'
      rw [hsym (Φ (Ψ y')) y'] at h2
      linarith
  refine ⟨Ψ, B₁, ⟨hA, hB₁0, fun x y => ?_, fun x y => ?_, fun x' y' => ?_, fun x' y' => ?_,
    fun x => ?_, fun x' => ?_⟩⟩
  · linarith [h.up x y]
  · calc (G.dist x y : ℝ) ≤ A * ((G'.dist (Φ x) (Φ y) : ℝ) + B) := hlow x y
      _ ≤ A * ((G'.dist (Φ x) (Φ y) : ℝ) + B₁) :=
          mul_le_mul_of_nonneg_left (by linarith) hA0.le
  · calc (G.dist (Ψ x') (Ψ y') : ℝ) ≤ A * ((G'.dist (Φ (Ψ x')) (Φ (Ψ y')) : ℝ) + B) := hlow _ _
      _ ≤ A * ((G'.dist x' y' : ℝ) + 2 * D₀ + B) :=
          mul_le_mul_of_nonneg_left (by linarith [hmid x' y']) hA0.le
      _ = A * G'.dist x' y' + A * (2 * D₀ + B) := by ring
      _ ≤ A * G'.dist x' y' + B₁ := by linarith
  · have h1 := hmid' x' y'
    have h2 := h.up (Ψ x') (Ψ y')
    calc (G'.dist x' y' : ℝ) ≤ A * G.dist (Ψ x') (Ψ y') + B + 2 * D₀ := by linarith
      _ ≤ A * G.dist (Ψ x') (Ψ y') + A * B₁ := by linarith
      _ = A * ((G.dist (Ψ x') (Ψ y') : ℝ) + B₁) := by ring
  · have h1 := hlow x (Ψ (Φ x))
    have h2 := hΨ (Φ x)
    have h3 : A * ((G'.dist (Φ x) (Φ (Ψ (Φ x))) : ℝ) + B) ≤ A * (2 * D₀ + B) :=
      mul_le_mul_of_nonneg_left (by linarith) hA0.le
    linarith
  · exact (hΨ x').trans (by linarith)

/-- [T1] `prop:critical-rough-isometry` for Kanai rough isometries, (LB)+(SG) case. -/
theorem crit_roughIsometry {V' : Type} [DecidableEq V'] {G' : WeightedGraph V'}
    (hconn : G.Connected) (hconn' : G'.Connected) {ε ε' : ℝ≥0} (hLB : G.DiagLB ε)
    (hLB' : G'.DiagLB ε') {df dw : ℝ} (hSG : G.SubGaussian df dw)
    (hSG' : G'.SubGaussian df dw) {Φ : V → V'} {A B D₀ : ℝ}
    (h : G.IsRoughIsometry G' Φ A B D₀) {p : ℝ} (hp : 1 ≤ p) :
    (∀ α : ℝ, 0 ≤ α → (G.BallAdmissible p α ↔ G'.BallAdmissible p α)) ∧
      (∀ α : ℝ, 0 ≤ α → (PropP G.m G.heatK p α ↔ PropP G'.m G'.heatK p α)) ∧
      G.critB p = G'.critB p ∧ G.critH p = G'.critH p := by
  obtain ⟨Ψ, B₁, hpair⟩ := IsRoughIsometry.exists_pair G hconn' h
  exact ⟨fun α hα => G.ballAdmissible_roughIsom_iff hconn hconn' hLB hLB' hSG hSG' hpair hp hα,
    fun α hα => G.propP_roughIsom_iff hconn hconn' hLB hLB' hSG hSG' hpair hp hα,
    G.crit_roughIsom hconn hconn' hLB hLB' hSG hSG' hpair hp⟩

/-- [T1] `prop:critical-rough-isometry` for Kanai rough isometries, (p₀)+(V_{d_f}) case. -/
theorem critB_roughIsometry_edge {V' : Type} [DecidableEq V'] {G' : WeightedGraph V'}
    (hconn : G.Connected) (hconn' : G'.Connected) {ε ε' : ℝ≥0} (hE : G.EdgeLB ε)
    (hE' : G'.EdgeLB ε') {df : ℝ} (hdf : 0 < df) (hV : G.VolGrowth df) (hV' : G'.VolGrowth df)
    {Φ : V → V'} {A B D₀ : ℝ} (h : G.IsRoughIsometry G' Φ A B D₀) {p : ℝ} (hp : 1 ≤ p) :
    (∀ α : ℝ, 0 ≤ α → (G.BallAdmissible p α ↔ G'.BallAdmissible p α)) ∧
      G.critB p = G'.critB p := by
  obtain ⟨Ψ, B₁, hpair⟩ := IsRoughIsometry.exists_pair G hconn' h
  exact ⟨fun α hα => G.ballAdmissible_roughIsom_iff_edge hconn hconn' hE hE' hdf hV hV' hpair hp hα,
    G.critB_roughIsom_edge hconn hconn' hE hE' hdf hV hV' hpair hp⟩

end Kanai

section HeatEllp

variable {V : Type} [DecidableEq V] (G : WeightedGraph V)

/-- [T2] `eq:strongly-recurrent-Nash` for `f ∈ ℓ¹` (no `ℓ^p` hypothesis: `ℓ¹ ⊂ ℓ^p` since
`inf m > 0`). -/
theorem nash_heat_sr_ellp_one {ε : ℝ≥0} (hLB : G.DiagLB ε) {df dw : ℝ}
    (hSG : G.SubGaussian df dw) (hdfw : df < dw) (hES : G.EdgeSmoothing ((dw - df) / dw))
    (hRT : RieszThorinHyp) {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : V → ℝ, MemEllp G.m 1 f →
      (ellpNorm G.m p f).toReal ≤
        C * (G.gradNorm p f).toReal ^ ((p - 1) * df / (p * df + (p - 1) * (dw - df))) *
          (ellpNorm G.m 1 f).toReal ^ (1 - (p - 1) * df / (p * df + (p - 1) * (dw - df))) := by
  obtain ⟨C, hC0, hC⟩ := G.nash_heat_sr_ellp hLB hSG hdfw hES hRT hp1 hp2
  obtain ⟨m₀, hm₀, hmle⟩ := G.mass_lower_of_SG hLB hSG
  exact ⟨C, hC0, fun f hf1 => hC f (memEllp_of_memEllp_one (m := G.m) hp1.le
    (by exact_mod_cast hm₀ : (0 : ℝ) < m₀) (fun x => by exact_mod_cast hmle x) hf1) hf1⟩

/-- [T2] `eq:strongly-recurrent-L2-Nash`: `‖f‖_2^{2+2d_w/d_f} ≤ C ‖∇_2 f‖_2^2 ‖f‖_1^{2d_w/d_f}`
for `f ∈ ℓ¹` (`‖∇_2 f‖_2^2` is the Dirichlet form `𝓔(f,f)` up to the normalising factor). -/
theorem nash_L2_sr {ε : ℝ≥0} (hLB : G.DiagLB ε) {df dw : ℝ} (hSG : G.SubGaussian df dw)
    (hdfw : df < dw) (hES : G.EdgeSmoothing ((dw - df) / dw)) (hRT : RieszThorinHyp) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : V → ℝ, MemEllp G.m 1 f →
      (ellpNorm G.m 2 f).toReal ^ (2 + 2 * dw / df) ≤
        C * (G.gradNorm 2 f).toReal ^ (2 : ℝ) * (ellpNorm G.m 1 f).toReal ^ (2 * dw / df) := by
  have hdf : 0 < df := hSG.1
  have hdf0 : df ≠ 0 := hdf.ne'
  have hdw0 : 0 < dw := by linarith
  have hs0 : df + dw ≠ 0 := (by linarith : (0 : ℝ) < df + dw).ne'
  obtain ⟨C, hC0, hC⟩ := G.nash_heat_sr_ellp_one hLB hSG hdfw hES hRT (p := 2) (by norm_num)
    le_rfl
  have hq0 : 0 ≤ 2 + 2 * dw / df := by positivity
  refine ⟨C ^ (2 + 2 * dw / df), Real.rpow_nonneg hC0 _, fun f hf => ?_⟩
  have h := hC f hf
  have es : 2 * df + (2 - 1) * (dw - df) = df + dw := by ring
  have e1 : (2 - 1) * df / (2 * df + (2 - 1) * (dw - df)) * (2 + 2 * dw / df) = 2 := by
    rw [es]
    field_simp
    ring
  have e2 : (1 - (2 - 1) * df / (2 * df + (2 - 1) * (dw - df))) * (2 + 2 * dw / df) =
      2 * dw / df := by
    rw [es]
    field_simp
    ring
  calc (ellpNorm G.m 2 f).toReal ^ (2 + 2 * dw / df)
      ≤ (C * (G.gradNorm 2 f).toReal ^ ((2 - 1) * df / (2 * df + (2 - 1) * (dw - df))) *
          (ellpNorm G.m 1 f).toReal ^ (1 - (2 - 1) * df / (2 * df + (2 - 1) * (dw - df)))) ^
            (2 + 2 * dw / df) := Real.rpow_le_rpow ENNReal.toReal_nonneg h hq0
    _ = C ^ (2 + 2 * dw / df) * (G.gradNorm 2 f).toReal ^ (2 : ℝ) *
          (ellpNorm G.m 1 f).toReal ^ (2 * dw / df) := by
        rw [Real.mul_rpow (mul_nonneg hC0 (Real.rpow_nonneg ENNReal.toReal_nonneg _))
            (Real.rpow_nonneg ENNReal.toReal_nonneg _),
          Real.mul_rpow hC0 (Real.rpow_nonneg ENNReal.toReal_nonneg _),
          ← Real.rpow_mul ENNReal.toReal_nonneg, ← Real.rpow_mul ENNReal.toReal_nonneg, e1, e2]

/-- [T2] `eq:strongly-recurrent-Faber-Krahn`: `‖f‖_2^2 ≤ C m(Ω)^{d_w/d_f} ‖∇_2 f‖_2^2` for
`supp f ⊆ Ω` finite. -/
theorem faber_krahn_sr {ε : ℝ≥0} (hLB : G.DiagLB ε) {df dw : ℝ} (hSG : G.SubGaussian df dw)
    (hdfw : df < dw) (hES : G.EdgeSmoothing ((dw - df) / dw)) (hRT : RieszThorinHyp) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : V → ℝ) (F : Finset V), (∀ y, f y ≠ 0 → y ∈ F) →
      G.gradNorm 2 f ≠ ⊤ →
      ∑ y ∈ F, |f y| ^ (2 : ℝ) * (G.m y : ℝ) ≤
        C * (∑ y ∈ F, (G.m y : ℝ)) ^ (dw / df) * (G.gradNorm 2 f).toReal ^ (2 : ℝ) := by
  have hdf0 : df ≠ 0 := hSG.1.ne'
  obtain ⟨C, hC0, hC⟩ := G.supported_heat_sr hLB hSG hdfw hES hRT (p := 2) (by norm_num) le_rfl
  refine ⟨C ^ (2 : ℝ), Real.rpow_nonneg hC0 _, fun f F hF hg => ?_⟩
  have h := hC f F hF hg
  have hS0 : 0 ≤ ∑ y ∈ F, |f y| ^ (2 : ℝ) * (G.m y : ℝ) :=
    Finset.sum_nonneg fun y _ => by positivity
  have hM0 : 0 ≤ ∑ y ∈ F, (G.m y : ℝ) := Finset.sum_nonneg fun y _ => by positivity
  have e : (df + (2 - 1) * (dw - df)) / (2 * df) * 2 = dw / df := by
    field_simp
    ring
  calc ∑ y ∈ F, |f y| ^ (2 : ℝ) * (G.m y : ℝ)
      = ((∑ y ∈ F, |f y| ^ (2 : ℝ) * (G.m y : ℝ)) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) := by
        rw [← Real.rpow_mul hS0, show (1 / 2 : ℝ) * 2 = 1 by norm_num, Real.rpow_one]
    _ ≤ (C * (∑ y ∈ F, (G.m y : ℝ)) ^ ((df + (2 - 1) * (dw - df)) / (2 * df)) *
          (G.gradNorm 2 f).toReal) ^ (2 : ℝ) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hS0 _) h (by norm_num)
    _ = C ^ (2 : ℝ) * (∑ y ∈ F, (G.m y : ℝ)) ^ (dw / df) * (G.gradNorm 2 f).toReal ^ (2 : ℝ) := by
        rw [Real.mul_rpow (mul_nonneg hC0 (Real.rpow_nonneg hM0 _)) ENNReal.toReal_nonneg,
          Real.mul_rpow hC0 (Real.rpow_nonneg hM0 _), ← Real.rpow_mul hM0, e]

/-- [T2] Heat kernel version of `linfty_of_P_super`: under (LB), (SG_{d_f,d_w}) and `P(p,α)`
with `pα > d_f/d_w`, `‖f‖_∞ ≤ C ‖∇_p f‖_p^θ ‖f‖_b^{1-θ}` for `f ∈ ℓ^p ∩ ℓ^b`. -/
theorem linfty_heat_super_ellp {ε : ℝ≥0} (hLB : G.DiagLB ε) {df dw : ℝ}
    (hSG : G.SubGaussian df dw) {p α b : ℝ} (hp : 1 ≤ p) (hα : 0 < α)
    (hsup : df / dw < p * α) (hP : PropP G.m G.heatK p α) (hb : 0 < b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : V → ℝ, MemEllp G.m p f → MemEllp G.m b f → ∀ x,
      |f x| ≤ C * (G.gradNorm p f).toReal ^
          (p * (df / dw) / (p * (df / dw) + b * (p * α - df / dw))) *
        (ellpNorm G.m b f).toReal ^
          (1 - p * (df / dw) / (p * (df / dw) + b * (p * α - df / dw))) := by
  obtain ⟨m₀, hm₀, hmle⟩ := G.mass_lower_of_SG hLB hSG
  obtain ⟨c₁, hc₁, hU⟩ := G.heatK_ultra hSG
  have hδ : 0 < df / dw := div_pos hSG.1 (by linarith [hSG.2.1])
  obtain ⟨C, hC0, hC⟩ := linfty_of_P_super (m := G.m) (k := G.heatK) G.heatK_isAveraging hp hα
    hδ hsup hb hc₁ hU (by exact_mod_cast hm₀ : (0 : ℝ) < m₀) (fun x => by exact_mod_cast hmle x)
    hP
  refine ⟨C, hC0, fun f hf hfb x => ?_⟩
  have hp0 : 0 < p := by linarith
  have hN : Nfun G.m G.heatK p 1 f ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (by norm_num) hf.ne) (G.NH_le_two_ellpNorm hp 1 f)
  have h := hC f hf hfb hN x
  rwa [show Nfun G.m G.heatK p 1 f = G.gradNorm p f from G.NH_one hp0 f] at h

end HeatEllp

section TensorBall

/-! ### Ball half of `prop:critical-tensor` under (LB) and (V_{d_f}) -/

variable {V W : Type} [DecidableEq V] [DecidableEq W] (G : WeightedGraph V) (H : WeightedGraph W)

/-- The averaging weight of `ℬ_{p,r}`: `m(a) 1_{d(a,a') ≤ r} m(a') / V(a,r)`. -/
noncomputable def ballW (r : ℝ) (a a' : V) : ℝ≥0∞ :=
  (G.m a : ℝ≥0∞) / G.Vol a r * (if (G.dist a a' : ℝ) ≤ r then (G.m a' : ℝ≥0∞) else 0)

theorem Bfun_rpow_ballW {p : ℝ} (hp : 0 < p) (r : ℝ) (u : V → ℝ) :
    G.Bfun p r u ^ p = ∑' x, ∑' y, ENNReal.ofReal |u x - u y| ^ p * G.ballW r x y :=
  G.Bfun_rpow_pair hp r u

theorem Vol_ne_zero (x : V) {r : ℝ} (hr : 0 ≤ r) : G.Vol x r ≠ 0 :=
  (lt_of_lt_of_le (by exact_mod_cast G.m_pos x) (G.m_le_Vol x hr)).ne'

theorem Vol_ne_top {df : ℝ} (hV : G.VolGrowth df) (x : V) {r : ℝ} (hr : 1 ≤ r) :
    G.Vol x r ≠ ⊤ := by
  obtain ⟨cV, CV, hcV, hVol⟩ := hV
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top)
    (hVol x r hr).2

theorem ballW_row {df : ℝ} (hV : G.VolGrowth df) {r : ℝ} (hr : 1 ≤ r) (a : V) :
    ∑' a', G.ballW r a a' = G.m a := by
  simp only [ballW]
  rw [ENNReal.tsum_mul_left, ← G.Vol_eq_tsum,
    ENNReal.div_mul_cancel (G.Vol_ne_zero a (by linarith)) (G.Vol_ne_top hV a hr)]

theorem ballW_col {df : ℝ} (hV : G.VolGrowth df) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ r : ℝ, 1 ≤ r → ∀ a', ∑' a, G.ballW r a a' ≤ K * G.m a' := by
  obtain ⟨cV, CV, hcV, hVol⟩ := hV
  have hc0 : (cV : ℝ≥0∞) ≠ 0 := by exact_mod_cast hcV.ne'
  refine ⟨(cV : ℝ≥0∞)⁻¹ * CV, ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hc0) ENNReal.coe_ne_top,
    fun r hr a' => ?_⟩
  have hr0 : 0 < r := by linarith
  have hx0 : ENNReal.ofReal (r ^ df) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hr0 _)).ne'
  have hterm : ∀ a, G.ballW r a a' ≤ ((cV : ℝ≥0∞) * ENNReal.ofReal (r ^ df))⁻¹ * G.m a' *
      (if (G.dist a' a : ℝ) ≤ r then (G.m a : ℝ≥0∞) else 0) := by
    intro a
    simp only [ballW]
    rw [G.dist_comm' a a']
    split_ifs
    · calc (G.m a : ℝ≥0∞) / G.Vol a r * G.m a'
          ≤ (G.m a : ℝ≥0∞) / ((cV : ℝ≥0∞) * ENNReal.ofReal (r ^ df)) * G.m a' :=
            mul_le_mul_of_nonneg_right (ENNReal.div_le_div_left (hVol a r hr).1 _) zero_le
        _ = _ := by rw [div_eq_mul_inv]; ring
    · simp
  calc ∑' a, G.ballW r a a'
      ≤ ∑' a, ((cV : ℝ≥0∞) * ENNReal.ofReal (r ^ df))⁻¹ * G.m a' *
          (if (G.dist a' a : ℝ) ≤ r then (G.m a : ℝ≥0∞) else 0) := ENNReal.tsum_le_tsum hterm
    _ = ((cV : ℝ≥0∞) * ENNReal.ofReal (r ^ df))⁻¹ * G.m a' * G.Vol a' r := by
        rw [ENNReal.tsum_mul_left, G.Vol_eq_tsum]
    _ ≤ ((cV : ℝ≥0∞) * ENNReal.ofReal (r ^ df))⁻¹ * G.m a' *
          ((CV : ℝ≥0∞) * ENNReal.ofReal (r ^ df)) :=
        mul_le_mul_of_nonneg_left (hVol a' r hr).2 zero_le
    _ = (cV : ℝ≥0∞)⁻¹ * CV * G.m a' := by
        rw [ENNReal.mul_inv (Or.inl hc0) (Or.inl ENNReal.coe_ne_top)]
        calc (cV : ℝ≥0∞)⁻¹ * (ENNReal.ofReal (r ^ df))⁻¹ * G.m a' *
              ((CV : ℝ≥0∞) * ENNReal.ofReal (r ^ df))
            = (cV : ℝ≥0∞)⁻¹ * CV * G.m a' *
                ((ENNReal.ofReal (r ^ df))⁻¹ * ENNReal.ofReal (r ^ df)) := by ring
          _ = _ := by rw [ENNReal.inv_mul_cancel hx0 ENNReal.ofReal_ne_top, mul_one]

theorem tensor_Vol (hG : G.Connected) (hH : H.Connected) {ε ε' : ℝ≥0} (hLG : G.DiagLB ε)
    (hLH : H.DiagLB ε') (x : V × W) (r : ℝ) :
    (G.tensor H).Vol x r = G.Vol x.1 r * H.Vol x.2 r := by
  rw [(G.tensor H).Vol_eq_tsum, G.Vol_eq_tsum, H.Vol_eq_tsum, tsum_prod',
    ← ENNReal.tsum_mul_right]
  refine tsum_congr fun a => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun b => ?_
  rw [G.tensor_dist H hG hH hLG hLH, tensor_m, ENNReal.coe_mul, Nat.cast_max]
  simp only [max_le_iff]
  by_cases h1 : (G.dist x.1 a : ℝ) ≤ r <;> by_cases h2 : (H.dist x.2 b : ℝ) ≤ r <;>
    simp [h1, h2]

theorem tensor_ballW (hG : G.Connected) (hH : H.Connected) {ε ε' : ℝ≥0} (hLG : G.DiagLB ε)
    (hLH : H.DiagLB ε') {r : ℝ} (hr : 0 ≤ r) (x y : V × W) :
    (G.tensor H).ballW r x y = G.ballW r x.1 y.1 * H.ballW r x.2 y.2 := by
  simp only [ballW]
  rw [G.tensor_Vol H hG hH hLG hLH, G.tensor_dist H hG hH hLG hLH, tensor_m, tensor_m,
    ENNReal.coe_mul, ENNReal.coe_mul, Nat.cast_max]
  simp only [max_le_iff]
  have hV1 := G.Vol_ne_zero x.1 hr
  have hV2 := H.Vol_ne_zero x.2 hr
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, ENNReal.mul_inv (Or.inl hV1) (Or.inr hV2)]
  by_cases h1 : (G.dist x.1 y.1 : ℝ) ≤ r <;> by_cases h2 : (H.dist x.2 y.2 : ℝ) ≤ r <;>
    simp [h1, h2] <;> ring

/-- Coordinate telescoping and Minkowski for the ball functionals of `G ⊗ H`:
`ℬ^{G⊗H}_{p,r}(F) ≤ (∑_b m'(b) ℬ^G_{p,r}(F(·,b))^p)^{1/p} + K^{1/p} (∑_a m(a) ℬ^H_{p,r}(F(a,·))^p)^{1/p}`,
`K` the column bound of the ball weights of `G`. -/
theorem tensor_Bfun_le (hG : G.Connected) (hH : H.Connected) {ε ε' : ℝ≥0} (hLG : G.DiagLB ε)
    (hLH : H.DiagLB ε') {df' : ℝ} (hV' : H.VolGrowth df') {p : ℝ} (hp : 1 ≤ p) {K : ℝ≥0∞}
    (hK : ∀ r : ℝ, 1 ≤ r → ∀ a', ∑' a, G.ballW r a a' ≤ K * G.m a') {r : ℝ} (hr : 1 ≤ r)
    (F : V × W → ℝ) :
    (G.tensor H).Bfun p r F ≤
      (∑' b, (H.m b : ℝ≥0∞) * G.Bfun p r (fun a => F (a, b)) ^ p) ^ (1 / p) +
        K ^ (1 / p) * (∑' a, (G.m a : ℝ≥0∞) * H.Bfun p r (fun b => F (a, b)) ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  have hq : 0 ≤ 1 / p := (one_div_pos.mpr hp0).le
  have hr0 : (0 : ℝ) ≤ r := by linarith
  have hpow : ∀ c w : ℝ≥0∞, (c * w ^ (1 / p)) ^ p = c ^ p * w := fun c w => by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
      ENNReal.rpow_one]
  obtain ⟨w, hw⟩ : ∃ w : V × W → V × W → ℝ≥0∞, ∀ x y,
      w x y = G.ballW r x.1 y.1 * H.ballW r x.2 y.2 := ⟨_, fun _ _ => rfl⟩
  have e : (G.tensor H).Bfun p r F ^ p = ∑' x, ∑' y, ENNReal.ofReal |F x - F y| ^ p * w x y := by
    rw [(G.tensor H).Bfun_rpow_ballW hp0 r F]
    exact tsum_congr fun x => tsum_congr fun y => by rw [hw, G.tensor_ballW H hG hH hLG hLH hr0]
  have hNH : (G.tensor H).Bfun p r F =
      (∑' x, ∑' y, ENNReal.ofReal |F x - F y| ^ p * w x y) ^ (1 / p) := by
    rw [← e, ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
  have hle : ∀ x y, ENNReal.ofReal |F x - F y| ^ p * w x y ≤
      (ENNReal.ofReal |F x - F (y.1, x.2)| * w x y ^ (1 / p) +
        ENNReal.ofReal |F (y.1, x.2) - F y| * w x y ^ (1 / p)) ^ p := by
    intro x y
    rw [← add_mul, hpow]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply ENNReal.rpow_le_rpow _ hp0.le
    rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    calc |F x - F y| = |(F x - F (y.1, x.2)) + (F (y.1, x.2) - F y)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
  have hA : ∑' x, ∑' y, ENNReal.ofReal |F x - F (y.1, x.2)| ^ p * w x y =
      ∑' b, (H.m b : ℝ≥0∞) * G.Bfun p r (fun a => F (a, b)) ^ p := by
    simp_rw [hw, G.Bfun_rpow_ballW hp0]
    simp_rw [tsum_prod']
    rw [ENNReal.tsum_comm]
    refine tsum_congr fun b => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun a => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun a' => ?_
    have e' : ∀ b', ENNReal.ofReal |F (a, b) - F (a', b)| ^ p *
        (G.ballW r a a' * H.ballW r b b') =
        (ENNReal.ofReal |F (a, b) - F (a', b)| ^ p * G.ballW r a a') * H.ballW r b b' :=
      fun b' => by ring
    rw [tsum_congr e', ENNReal.tsum_mul_left, H.ballW_row hV' hr, mul_comm]
  have hB : ∑' x, ∑' y, ENNReal.ofReal |F (y.1, x.2) - F y| ^ p * w x y ≤
      K * ∑' a, (G.m a : ℝ≥0∞) * H.Bfun p r (fun b => F (a, b)) ^ p := by
    simp_rw [hw, H.Bfun_rpow_ballW hp0]
    simp_rw [tsum_prod']
    calc ∑' a, ∑' b, ∑' a', ∑' b', ENNReal.ofReal |F (a', b) - F (a', b')| ^ p *
          (G.ballW r a a' * H.ballW r b b')
        = ∑' a, ∑' a', ∑' b, ∑' b', ENNReal.ofReal |F (a', b) - F (a', b')| ^ p *
          (G.ballW r a a' * H.ballW r b b') := tsum_congr fun a => ENNReal.tsum_comm
      _ = ∑' a', ∑' a, ∑' b, ∑' b', ENNReal.ofReal |F (a', b) - F (a', b')| ^ p *
          (G.ballW r a a' * H.ballW r b b') := ENNReal.tsum_comm
      _ = ∑' a', ∑' b, ∑' a, ∑' b', ENNReal.ofReal |F (a', b) - F (a', b')| ^ p *
          (G.ballW r a a' * H.ballW r b b') := tsum_congr fun a' => ENNReal.tsum_comm
      _ = ∑' a', ∑' b, ∑' b', ∑' a, ENNReal.ofReal |F (a', b) - F (a', b')| ^ p *
          (G.ballW r a a' * H.ballW r b b') :=
          tsum_congr fun a' => tsum_congr fun b => ENNReal.tsum_comm
      _ ≤ ∑' a', ∑' b, ∑' b', (ENNReal.ofReal |F (a', b) - F (a', b')| ^ p * H.ballW r b b') *
            (K * G.m a') := by
          refine ENNReal.tsum_le_tsum fun a' => ENNReal.tsum_le_tsum fun b =>
            ENNReal.tsum_le_tsum fun b' => ?_
          have e' : ∀ a, ENNReal.ofReal |F (a', b) - F (a', b')| ^ p *
              (G.ballW r a a' * H.ballW r b b') =
              (ENNReal.ofReal |F (a', b) - F (a', b')| ^ p * H.ballW r b b') * G.ballW r a a' :=
            fun a => by ring
          rw [tsum_congr e', ENNReal.tsum_mul_left]
          exact mul_le_mul_of_nonneg_left (hK r hr a') zero_le
      _ = K * ∑' a', (G.m a' : ℝ≥0∞) * ∑' b, ∑' b',
            ENNReal.ofReal |F (a', b) - F (a', b')| ^ p * H.ballW r b b' := by
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun a' => ?_
          rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
          refine tsum_congr fun b => ?_
          rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
          refine tsum_congr fun b' => ?_
          ring
  rw [hNH]
  calc (∑' x, ∑' y, ENNReal.ofReal |F x - F y| ^ p * w x y) ^ (1 / p)
      ≤ (∑' x, ∑' y, (ENNReal.ofReal |F x - F (y.1, x.2)| * w x y ^ (1 / p) +
          ENNReal.ofReal |F (y.1, x.2) - F y| * w x y ^ (1 / p)) ^ p) ^ (1 / p) :=
        ENNReal.rpow_le_rpow (ENNReal.tsum_le_tsum fun x => ENNReal.tsum_le_tsum fun y => hle x y) hq
    _ ≤ (∑' x, ∑' y, (ENNReal.ofReal |F x - F (y.1, x.2)| * w x y ^ (1 / p)) ^ p) ^ (1 / p) +
        (∑' x, ∑' y, (ENNReal.ofReal |F (y.1, x.2) - F y| * w x y ^ (1 / p)) ^ p) ^ (1 / p) := by
        rw [tsum_tsum_eq_prod (fun x y => (ENNReal.ofReal |F x - F (y.1, x.2)| * w x y ^ (1 / p) +
            ENNReal.ofReal |F (y.1, x.2) - F y| * w x y ^ (1 / p)) ^ p),
          tsum_tsum_eq_prod (fun x y => (ENNReal.ofReal |F x - F (y.1, x.2)| * w x y ^ (1 / p)) ^ p),
          tsum_tsum_eq_prod (fun x y => (ENNReal.ofReal |F (y.1, x.2) - F y| * w x y ^ (1 / p)) ^ p)]
        exact tsum_Lp_add_le hp _ _
    _ = (∑' b, (H.m b : ℝ≥0∞) * G.Bfun p r (fun a => F (a, b)) ^ p) ^ (1 / p) +
        (∑' x, ∑' y, ENNReal.ofReal |F (y.1, x.2) - F y| ^ p * w x y) ^ (1 / p) := by
        simp_rw [hpow]
        rw [hA]
    _ ≤ (∑' b, (H.m b : ℝ≥0∞) * G.Bfun p r (fun a => F (a, b)) ^ p) ^ (1 / p) +
        (K * ∑' a, (G.m a : ℝ≥0∞) * H.Bfun p r (fun b => F (a, b)) ^ p) ^ (1 / p) :=
        add_le_add le_rfl (ENNReal.rpow_le_rpow hB hq)
    _ = _ := by rw [ENNReal.mul_rpow_of_nonneg _ _ hq]

/-- [T1] `prop:critical-tensor`, ball functionals, first half: under (LB) and (V_{d_f}) on both
factors, an exponent admissible for `G` and for `H` is admissible for `G ⊗ H`. -/
theorem ballAdmissible_tensor (hG : G.Connected) (hH : H.Connected) {ε ε' : ℝ≥0}
    (hLG : G.DiagLB ε) (hLH : H.DiagLB ε') {df df' : ℝ} (hV : G.VolGrowth df)
    (hV' : H.VolGrowth df') {p α : ℝ} (hp : 1 ≤ p) (hBG : G.BallAdmissible p α)
    (hBH : H.BallAdmissible p α) : (G.tensor H).BallAdmissible p α := by
  have hp0 : 0 < p := by linarith
  have hq : 0 < 1 / p := one_div_pos.mpr hp0
  obtain ⟨K, hKt, hK⟩ := G.ballW_col hV
  obtain ⟨C1, hC1⟩ := hBG
  obtain ⟨C2, hC2⟩ := hBH
  have hε0 : (ε : ℝ≥0∞) ≠ 0 := by exact_mod_cast hLG.1.ne'
  have hε'0 : (ε' : ℝ≥0∞) ≠ 0 := by exact_mod_cast hLH.1.ne'
  set K' : ℝ≥0∞ := (max C1 C2 : ℝ≥0∞) *
    (((ε' : ℝ≥0∞)⁻¹) ^ (1 / p) + K ^ (1 / p) * ((ε : ℝ≥0∞)⁻¹) ^ (1 / p)) with hK'
  have hK'top : K' ≠ ⊤ := by
    apply ENNReal.mul_ne_top ENNReal.coe_ne_top
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.rpow_ne_top_of_nonneg hq.le
      (ENNReal.inv_ne_top.mpr hε'0), ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hq.le hKt)
        (ENNReal.rpow_ne_top_of_nonneg hq.le (ENNReal.inv_ne_top.mpr hε0))⟩
  refine ⟨K'.toNNReal, fun F hF r hr => ?_⟩
  rw [ENNReal.coe_toNNReal hK'top]
  have hFsum : ∑' x, ENNReal.ofReal |F x| ^ p * ((G.tensor H).m x : ℝ≥0∞) < ⊤ := by
    have h := hF
    unfold MemEllp ellpNorm at h
    exact (ENNReal.rpow_lt_top_iff_of_pos hq).mp h
  have hsec1 : ∀ b, MemEllp G.m p (fun a => F (a, b)) := by
    intro b
    unfold MemEllp ellpNorm
    have h1 : (H.m b : ℝ≥0∞) * ∑' a, ENNReal.ofReal |F (a, b)| ^ p * (G.m a : ℝ≥0∞) ≤
        ∑' x, ENNReal.ofReal |F x| ^ p * ((G.tensor H).m x : ℝ≥0∞) := by
      rw [tsum_prod', ENNReal.tsum_comm, ← ENNReal.tsum_mul_left]
      refine le_trans (le_of_eq (tsum_congr fun a => ?_))
        (ENNReal.le_tsum (f := fun b' => ∑' a, ENNReal.ofReal |F (a, b')| ^ p *
          ((G.tensor H).m (a, b') : ℝ≥0∞)) b)
      rw [tensor_m, ENNReal.coe_mul]
      ring
    have hmb : (H.m b : ℝ≥0∞) ≠ 0 := by exact_mod_cast (H.m_pos b).ne'
    exact ENNReal.rpow_lt_top_of_nonneg hq.le
      (ENNReal.lt_top_of_mul_ne_top_right (h1.trans_lt hFsum).ne hmb).ne
  have hsec2 : ∀ a, MemEllp H.m p (fun b => F (a, b)) := by
    intro a
    unfold MemEllp ellpNorm
    have h1 : (G.m a : ℝ≥0∞) * ∑' b, ENNReal.ofReal |F (a, b)| ^ p * (H.m b : ℝ≥0∞) ≤
        ∑' x, ENNReal.ofReal |F x| ^ p * ((G.tensor H).m x : ℝ≥0∞) := by
      rw [tsum_prod', ← ENNReal.tsum_mul_left]
      refine le_trans (le_of_eq (tsum_congr fun b => ?_))
        (ENNReal.le_tsum (f := fun a' => ∑' b, ENNReal.ofReal |F (a', b)| ^ p *
          ((G.tensor H).m (a', b) : ℝ≥0∞)) a)
      rw [tensor_m, ENNReal.coe_mul]
      ring
    have hma : (G.m a : ℝ≥0∞) ≠ 0 := by exact_mod_cast (G.m_pos a).ne'
    exact ENNReal.rpow_lt_top_of_nonneg hq.le
      (ENNReal.lt_top_of_mul_ne_top_right (h1.trans_lt hFsum).ne hma).ne
  set c : ℝ≥0∞ := (max C1 C2 : ℝ≥0∞) * ENNReal.ofReal (r ^ α) with hc
  have hA : ∀ b, G.Bfun p r (fun a => F (a, b)) ≤ c * G.gradNorm p (fun a => F (a, b)) := by
    intro b
    calc G.Bfun p r (fun a => F (a, b))
        ≤ C1 * ENNReal.ofReal (r ^ α) * G.gradNorm p (fun a => F (a, b)) := hC1 _ (hsec1 b) r hr
      _ ≤ c * G.gradNorm p (fun a => F (a, b)) := by
          rw [hc]
          gcongr
          exact_mod_cast le_max_left C1 C2
  have hB : ∀ a, H.Bfun p r (fun b => F (a, b)) ≤ c * H.gradNorm p (fun b => F (a, b)) := by
    intro a
    calc H.Bfun p r (fun b => F (a, b))
        ≤ C2 * ENNReal.ofReal (r ^ α) * H.gradNorm p (fun b => F (a, b)) := hC2 _ (hsec2 a) r hr
      _ ≤ c * H.gradNorm p (fun b => F (a, b)) := by
          rw [hc]
          gcongr
          exact_mod_cast le_max_right C1 C2
  set g := (G.tensor H).gradNorm p F with hg
  have hS1 : ∑' b, (H.m b : ℝ≥0∞) * G.gradNorm p (fun a => F (a, b)) ^ p ≤
      (ε' : ℝ≥0∞)⁻¹ * g ^ p := by
    have h := G.tensor_gradNorm_fst H hLH hp0 F
    calc ∑' b, (H.m b : ℝ≥0∞) * G.gradNorm p (fun a => F (a, b)) ^ p
        = (ε' : ℝ≥0∞)⁻¹ * ((ε' : ℝ≥0∞) *
            ∑' b, (H.m b : ℝ≥0∞) * G.gradNorm p (fun a => F (a, b)) ^ p) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hε'0 ENNReal.coe_ne_top, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)
  have hS2 : ∑' a, (G.m a : ℝ≥0∞) * H.gradNorm p (fun b => F (a, b)) ^ p ≤
      (ε : ℝ≥0∞)⁻¹ * g ^ p := by
    have h := G.tensor_gradNorm_snd H hLG hp0 F
    calc ∑' a, (G.m a : ℝ≥0∞) * H.gradNorm p (fun b => F (a, b)) ^ p
        = (ε : ℝ≥0∞)⁻¹ * ((ε : ℝ≥0∞) *
            ∑' a, (G.m a : ℝ≥0∞) * H.gradNorm p (fun b => F (a, b)) ^ p) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hε0 ENNReal.coe_ne_top, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)
  have hroot : ∀ e : ℝ≥0∞, (e * g ^ p) ^ (1 / p) = e ^ (1 / p) * g := fun e => by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le, ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne',
      ENNReal.rpow_one]
  calc (G.tensor H).Bfun p r F
      ≤ (∑' b, (H.m b : ℝ≥0∞) * G.Bfun p r (fun a => F (a, b)) ^ p) ^ (1 / p) +
        K ^ (1 / p) * (∑' a, (G.m a : ℝ≥0∞) * H.Bfun p r (fun b => F (a, b)) ^ p) ^ (1 / p) :=
        G.tensor_Bfun_le H hG hH hLG hLH hV' hp hK hr F
    _ ≤ c * (∑' b, (H.m b : ℝ≥0∞) * G.gradNorm p (fun a => F (a, b)) ^ p) ^ (1 / p) +
        K ^ (1 / p) * (c * (∑' a, (G.m a : ℝ≥0∞) * H.gradNorm p (fun b => F (a, b)) ^ p) ^
          (1 / p)) :=
        add_le_add (tsum_weighted_rpow_le hp0 _ _ _ c hA)
          (mul_le_mul_of_nonneg_left (tsum_weighted_rpow_le hp0 _ _ _ c hB) zero_le)
    _ ≤ c * ((ε' : ℝ≥0∞)⁻¹ * g ^ p) ^ (1 / p) +
        K ^ (1 / p) * (c * ((ε : ℝ≥0∞)⁻¹ * g ^ p) ^ (1 / p)) :=
        add_le_add (mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow hS1 hq.le) zero_le)
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (ENNReal.rpow_le_rpow hS2 hq.le) zero_le) zero_le)
    _ = K' * ENNReal.ofReal (r ^ α) * g := by
        rw [hroot, hroot, hK', hc]
        ring

theorem tensor_gradNorm_prod_le {p : ℝ} (hp : 1 ≤ p) (f : V → ℝ) (h : W → ℝ) :
    (G.tensor H).gradNorm p (fun x => f x.1 * h x.2) ≤
      G.gradNorm p f * ellpNorm H.m p h + ellpNorm G.m p f * H.gradNorm p h := by
  have hp0 : 0 < p := by linarith
  have h1 := (G.tensor_NH_prod_bounds H hp 1 f h).1
  rwa [(G.tensor H).NH_one hp0, G.NH_one hp0, H.NH_one hp0] at h1

/-- Lower bound for `ℬ^{G⊗H}_{p,r}(f ⊗ h)`:
`ℬ^G_{p,r}(f) ‖h‖_p ≤ ℬ^{G⊗H}_{p,r}(f ⊗ h) + K^{1/p} ‖f‖_p ℬ^H_{p,r}(h)`. -/
theorem tensor_Bfun_prod_lower (hG : G.Connected) (hH : H.Connected) {ε ε' : ℝ≥0}
    (hLG : G.DiagLB ε) (hLH : H.DiagLB ε') {df' : ℝ} (hV' : H.VolGrowth df') {p : ℝ}
    (hp : 1 ≤ p) {K : ℝ≥0∞} (hK : ∀ r : ℝ, 1 ≤ r → ∀ a', ∑' a, G.ballW r a a' ≤ K * G.m a')
    {r : ℝ} (hr : 1 ≤ r) (f : V → ℝ) (h : W → ℝ) :
    G.Bfun p r f * ellpNorm H.m p h ≤
      (G.tensor H).Bfun p r (fun x => f x.1 * h x.2) +
        K ^ (1 / p) * ellpNorm G.m p f * H.Bfun p r h := by
  have hp0 : 0 < p := by linarith
  have hq : 0 ≤ 1 / p := (one_div_pos.mpr hp0).le
  have hr0 : (0 : ℝ) ≤ r := by linarith
  have hroot : ∀ X : ℝ≥0∞, (X ^ p) ^ (1 / p) = X := fun X => by
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
  obtain ⟨w, hw⟩ : ∃ w : V × W → V × W → ℝ≥0∞, ∀ x y,
      w x y = G.ballW r x.1 y.1 * H.ballW r x.2 y.2 := ⟨_, fun _ _ => rfl⟩
  have e : (G.tensor H).Bfun p r (fun x => f x.1 * h x.2) ^ p =
      ∑' x, ∑' y, ENNReal.ofReal |f x.1 * h x.2 - f y.1 * h y.2| ^ p * w x y := by
    rw [(G.tensor H).Bfun_rpow_ballW hp0 r]
    exact tsum_congr fun x => tsum_congr fun y => by
      simp only [hw, G.tensor_ballW H hG hH hLG hLH hr0]
  have habs : ∀ x y : V × W, |(f x.1 - f y.1) * h x.2| ≤
      |f x.1 * h x.2 - f y.1 * h y.2| + |f y.1 * (h x.2 - h y.2)| := fun x y => by
    calc |(f x.1 - f y.1) * h x.2|
        = |(f x.1 * h x.2 - f y.1 * h y.2) + (-(f y.1 * (h x.2 - h y.2)))| := by
          congr 1; ring
      _ ≤ |f x.1 * h x.2 - f y.1 * h y.2| + |-(f y.1 * (h x.2 - h y.2))| := abs_add_le _ _
      _ = _ := by rw [abs_neg]
  have hu : ∑' x, ∑' y, ENNReal.ofReal |(f x.1 - f y.1) * h x.2| ^ p * w x y =
      G.Bfun p r f ^ p * ellpNorm H.m p h ^ p := by
    rw [G.Bfun_rpow_ballW hp0, ellpNorm_rpow _ hp0, ← ENNReal.tsum_mul_right]
    simp_rw [hw, tsum_prod']
    refine tsum_congr fun a => ?_
    rw [ENNReal.tsum_comm, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun a' => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun b => ?_
    have e' : ∀ b', ENNReal.ofReal |(f a - f a') * h b| ^ p * (G.ballW r a a' * H.ballW r b b') =
        (ENNReal.ofReal |f a - f a'| ^ p * G.ballW r a a' * ENNReal.ofReal |h b| ^ p) *
          H.ballW r b b' := fun b' => by
      rw [ofReal_abs_mul_rpow hp0]
      ring
    rw [tsum_congr e', ENNReal.tsum_mul_left, H.ballW_row hV' hr]
    ring
  have hv : ∑' x, ∑' y, ENNReal.ofReal |f y.1 * (h x.2 - h y.2)| ^ p * w x y ≤
      K * ellpNorm G.m p f ^ p * H.Bfun p r h ^ p := by
    rw [H.Bfun_rpow_ballW hp0, ellpNorm_rpow _ hp0]
    simp_rw [hw, tsum_prod']
    calc ∑' a, ∑' b, ∑' a', ∑' b', ENNReal.ofReal |f a' * (h b - h b')| ^ p *
          (G.ballW r a a' * H.ballW r b b')
        = ∑' a, ∑' a', ∑' b, ∑' b', ENNReal.ofReal |f a' * (h b - h b')| ^ p *
          (G.ballW r a a' * H.ballW r b b') := tsum_congr fun a => ENNReal.tsum_comm
      _ = ∑' a', ∑' a, ∑' b, ∑' b', ENNReal.ofReal |f a' * (h b - h b')| ^ p *
          (G.ballW r a a' * H.ballW r b b') := ENNReal.tsum_comm
      _ = ∑' a', (∑' a, G.ballW r a a') * (ENNReal.ofReal |f a'| ^ p *
            ∑' b, ∑' b', ENNReal.ofReal |h b - h b'| ^ p * H.ballW r b b') := by
          refine tsum_congr fun a' => ?_
          rw [← ENNReal.tsum_mul_right]
          refine tsum_congr fun a => ?_
          rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
          refine tsum_congr fun b => ?_
          rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
          refine tsum_congr fun b' => ?_
          rw [ofReal_abs_mul_rpow hp0]
          ring
      _ ≤ ∑' a', (K * G.m a') * (ENNReal.ofReal |f a'| ^ p *
            ∑' b, ∑' b', ENNReal.ofReal |h b - h b'| ^ p * H.ballW r b b') :=
          ENNReal.tsum_le_tsum fun a' => mul_le_mul_of_nonneg_right (hK r hr a') zero_le
      _ = K * (∑' a', ENNReal.ofReal |f a'| ^ p * (G.m a' : ℝ≥0∞)) *
            ∑' b, ∑' b', ENNReal.ofReal |h b - h b'| ^ p * H.ballW r b b' := by
          rw [mul_assoc, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
          refine tsum_congr fun a' => ?_
          ring
  calc G.Bfun p r f * ellpNorm H.m p h
      = (G.Bfun p r f ^ p * ellpNorm H.m p h ^ p) ^ (1 / p) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hq, hroot, hroot]
    _ = (∑' x, ∑' y, ENNReal.ofReal |(f x.1 - f y.1) * h x.2| ^ p * w x y) ^ (1 / p) := by
        rw [hu]
    _ ≤ (∑' x, ∑' y, ENNReal.ofReal |f x.1 * h x.2 - f y.1 * h y.2| ^ p * w x y) ^ (1 / p) +
        (∑' x, ∑' y, ENNReal.ofReal |f y.1 * (h x.2 - h y.2)| ^ p * w x y) ^ (1 / p) :=
        wsum2_Lp_le hp w (fun x y => (f x.1 - f y.1) * h x.2)
          (fun x y => f x.1 * h x.2 - f y.1 * h y.2) (fun x y => f y.1 * (h x.2 - h y.2)) habs
    _ ≤ (G.tensor H).Bfun p r (fun x => f x.1 * h x.2) +
        (K * ellpNorm G.m p f ^ p * H.Bfun p r h ^ p) ^ (1 / p) := by
        rw [← e, hroot]
        exact add_le_add le_rfl (ENNReal.rpow_le_rpow hv hq)
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hq, ENNReal.mul_rpow_of_nonneg _ _ hq, hroot, hroot]

/-- `ℬ_{p,r}(h_R) ≤ (K r/R) ‖h_R‖_p` for tent functions, `1 ≤ r ≤ R`, `R ≥ 2`, under (V_{d_f}). -/
theorem tent_Bfun_ratio (hconn : H.Connected) {df : ℝ} (hdf : 0 < df) (hV : H.VolGrowth df)
    {p : ℝ} (hp : 1 ≤ p) (o : W) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ R r : ℝ, 2 ≤ R → 1 ≤ r → r ≤ R →
      H.Bfun p r (H.tent o R) ≤ ENNReal.ofReal (K * r / R) * ellpNorm H.m p (H.tent o R) := by
  have hp0 : 0 < p := by linarith
  have hV0 := hV
  obtain ⟨cV, CV, hcV, hVol⟩ := hV0
  have hcV' : (0 : ℝ) < cV := by exact_mod_cast hcV
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = (2 : ℝ) ^ p * (4 : ℝ) ^ df * CV / cV := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = X ^ (1 / p) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  refine ⟨K, hK0, fun R r hR hr hrR => ?_⟩
  have hR0 : 0 < R := by linarith
  have hr0 : 0 < r := by linarith
  have hterm : ∀ x y, ENNReal.ofReal |H.tent o R x - H.tent o R y| ^ p * H.ballW r x y ≤
      ENNReal.ofReal ((r / R) ^ p) *
        (if (H.dist o x : ℝ) ≤ 2 * R then H.ballW r x y else 0) := by
    intro x y
    by_cases hd : (H.dist x y : ℝ) ≤ r
    · by_cases hx : (H.dist o x : ℝ) ≤ 2 * R
      · rw [if_pos hx]
        apply mul_le_mul_of_nonneg_right _ zero_le
        rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
        apply ENNReal.ofReal_le_ofReal
        apply Real.rpow_le_rpow (abs_nonneg _) _ hp0.le
        calc |H.tent o R x - H.tent o R y| ≤ (H.dist x y : ℝ) / R :=
              H.abs_tent_sub_le hconn o hR0 x y
          _ ≤ r / R := div_le_div_of_nonneg_right hd hR0.le
      · push_neg at hx
        have hy : R ≤ (H.dist o y : ℝ) := by
          have h1 : H.dist o x ≤ H.dist o y + H.dist y x := H.dist_triangle hconn o y x
          have h2 : (H.dist o x : ℝ) ≤ H.dist o y + H.dist y x := by exact_mod_cast h1
          rw [H.dist_comm' y x] at h2
          linarith
        rw [H.tent_eq_zero o hR0 (by linarith : R ≤ (H.dist o x : ℝ)), H.tent_eq_zero o hR0 hy]
        simp [ENNReal.zero_rpow_of_pos hp0]
    · simp [ballW, hd]
  have hsum : H.Bfun p r (H.tent o R) ^ p ≤ ENNReal.ofReal ((r / R) ^ p) * H.Vol o (2 * R) := by
    rw [H.Bfun_rpow_ballW hp0, H.Vol_eq_tsum, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun x => ?_
    calc ∑' y, ENNReal.ofReal |H.tent o R x - H.tent o R y| ^ p * H.ballW r x y
        ≤ ∑' y, ENNReal.ofReal ((r / R) ^ p) *
            (if (H.dist o x : ℝ) ≤ 2 * R then H.ballW r x y else 0) :=
          ENNReal.tsum_le_tsum fun y => hterm x y
      _ = ENNReal.ofReal ((r / R) ^ p) *
            (if (H.dist o x : ℝ) ≤ 2 * R then (H.m x : ℝ≥0∞) else 0) := by
          rw [ENNReal.tsum_mul_left]
          by_cases hx : (H.dist o x : ℝ) ≤ 2 * R
          · simp only [if_pos hx]
            rw [H.ballW_row hV hr]
          · simp [hx]
  have hl : ENNReal.ofReal ((1 / 2) ^ p) * H.Vol o (R / 2) ≤
      ellpNorm H.m p (H.tent o R) ^ p := by
    rw [ellpNorm_rpow _ hp0, H.Vol_eq_tsum, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun x => ?_
    split_ifs with hx
    · apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [← ENNReal.ofReal_rpow_of_nonneg (by norm_num) hp0.le]
      apply ENNReal.rpow_le_rpow _ hp0.le
      apply ENNReal.ofReal_le_ofReal
      rw [abs_of_nonneg (H.tent_nonneg o R x)]
      exact H.half_le_tent o hR0 hx
    · simp
  have eK : (K * r / R) ^ p = X * (r / R) ^ p := by
    rw [show K * r / R = K * (r / R) by ring, Real.mul_rpow hK0 (by positivity), hK,
      ← Real.rpow_mul hX0, one_div_mul_cancel hp0.ne', Real.rpow_one]
  have h1 : (1 / 2 : ℝ) ^ p * 2 ^ p = 1 := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num)]
    norm_num
  have h2 : (4 : ℝ) ^ df * (R / 2) ^ df = (2 * R) ^ df := by
    rw [← Real.mul_rpow (by norm_num) (by positivity)]
    congr 1
    ring
  have hreal : (r / R) ^ p * ((CV : ℝ) * (2 * R) ^ df) =
      (K * r / R) ^ p * ((1 / 2) ^ p * ((cV : ℝ) * (R / 2) ^ df)) := by
    rw [eK, hX]
    have key : (2 : ℝ) ^ p * 4 ^ df * CV / cV * (r / R) ^ p * ((1 / 2) ^ p * (cV * (R / 2) ^ df)) =
        ((1 / 2) ^ p * 2 ^ p) * ((cV : ℝ) / cV) * ((r / R) ^ p * (CV * (4 ^ df * (R / 2) ^ df))) := by
      ring
    rw [key, h1, div_self hcV'.ne', h2]
    ring
  have key : H.Bfun p r (H.tent o R) ^ p ≤
      ENNReal.ofReal ((K * r / R) ^ p) * ellpNorm H.m p (H.tent o R) ^ p := by
    refine hsum.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hl zero_le))
    calc ENNReal.ofReal ((r / R) ^ p) * H.Vol o (2 * R)
        ≤ ENNReal.ofReal ((r / R) ^ p) * ((CV : ℝ≥0∞) * ENNReal.ofReal ((2 * R) ^ df)) :=
          mul_le_mul_of_nonneg_left (hVol o (2 * R) (by linarith)).2 zero_le
      _ = ENNReal.ofReal ((K * r / R) ^ p) * (ENNReal.ofReal ((1 / 2) ^ p) *
            ((cV : ℝ≥0∞) * ENNReal.ofReal ((R / 2) ^ df))) := by
          rw [← ENNReal.ofReal_coe_nnreal (p := CV), ← ENNReal.ofReal_coe_nnreal (p := cV),
            ← ENNReal.ofReal_mul (NNReal.coe_nonneg CV), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (NNReal.coe_nonneg cV), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity), hreal]
      _ ≤ ENNReal.ofReal ((K * r / R) ^ p) * (ENNReal.ofReal ((1 / 2) ^ p) * H.Vol o (R / 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (hVol o (R / 2) (by linarith)).1 zero_le) zero_le
  have h := rpow_root_le hp0 (by positivity) key
  rwa [← Real.rpow_mul (by positivity), mul_one_div_cancel hp0.ne', Real.rpow_one] at h

/-- [T1] `prop:critical-tensor`, ball functionals, second half: if `H` is connected with
(V_{d_f'}), an exponent admissible for the ball functionals of `G ⊗ H` is admissible for `G`
(test on `f ⊗ h_R` and let `R → ∞`). -/
theorem ballAdmissible_of_tensor [Nonempty W] (hG : G.Connected) (hH : H.Connected)
    {ε ε' : ℝ≥0} (hLG : G.DiagLB ε) (hLH : H.DiagLB ε') {df df' : ℝ} (hV : G.VolGrowth df)
    (hdf' : 0 < df') (hV' : H.VolGrowth df') {p α : ℝ} (hp : 1 ≤ p)
    (hB : (G.tensor H).BallAdmissible p α) : G.BallAdmissible p α := by
  have hp0 : 0 < p := by linarith
  have hq : 0 < 1 / p := one_div_pos.mpr hp0
  obtain ⟨o⟩ := ‹Nonempty W›
  obtain ⟨Kt, hKt0, hKt⟩ := H.tent_ratio hH hdf' hV' hp o
  obtain ⟨Kb, hKb0, hKb⟩ := H.tent_Bfun_ratio hH hdf' hV' hp o
  obtain ⟨Kc, hKct, hKc⟩ := G.ballW_col hV
  have hKc' : Kc ^ (1 / p) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hq.le hKct
  obtain ⟨C, hC⟩ := hB
  refine ⟨C, fun f hf r hr => ?_⟩
  have hfin : ellpNorm G.m p f ≠ ⊤ := hf.ne
  have hr0 : 0 < r := by linarith
  set Y := (C : ℝ≥0∞) * ENNReal.ofReal (r ^ α) * G.gradNorm p f with hY
  apply ENNReal.le_of_forall_pos_le_add
  intro δ hδ _
  have hδ' : (0 : ℝ) < δ := by exact_mod_cast hδ
  have hk0 : 0 ≤ (Kc ^ (1 / p)).toReal := ENNReal.toReal_nonneg
  set A : ℝ := (ellpNorm G.m p f).toReal *
    ((C : ℝ) * r ^ α * Kt + (Kc ^ (1 / p)).toReal * (Kb * r)) with hA
  have hA0 : 0 ≤ A := by positivity
  set R : ℝ := max (max 2 r) (A / δ + 1) with hR
  have hR2 : 2 ≤ R := (le_max_left _ _).trans (le_max_left _ _)
  have hrR : r ≤ R := (le_max_right _ _).trans (le_max_left _ _)
  have hR0 : 0 < R := by linarith
  have hAR : A / R ≤ δ := by
    rw [div_le_iff₀ hR0]
    have h1 : A / δ + 1 ≤ R := le_max_right _ _
    have h2 : A / δ * δ = A := div_mul_cancel₀ A hδ'.ne'
    nlinarith
  set h := H.tent o R with hh
  have hhm : MemEllp H.m p h := H.memEllp_tent hV' hp0 o (by linarith)
  have hhtop : ellpNorm H.m p h ≠ ⊤ := hhm.ne
  have hpos : ellpNorm H.m p h ≠ 0 := by
    intro h0
    have h1 : ellpNorm H.m p h ^ p = 0 := by rw [h0, ENNReal.zero_rpow_of_pos hp0]
    rw [ellpNorm_rpow _ hp0, ENNReal.tsum_eq_zero] at h1
    have h2 := h1 o
    have ht : h o = 1 := by
      simp only [hh, tent, dist_self', Nat.cast_zero, zero_div, sub_zero]
      norm_num
    rw [ht] at h2
    simp at h2
    exact (H.m_pos o).ne' h2
  have hFm : MemEllp (G.tensor H).m p (fun x => f x.1 * h x.2) := by
    unfold MemEllp
    have e := G.ellpNorm_tensor_rpow H hp0 f h
    have hlt : ellpNorm (G.tensor H).m p (fun x => f x.1 * h x.2) ^ p < ⊤ := by
      rw [e]
      exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hp0.le hfin)
        (ENNReal.rpow_lt_top_of_nonneg hp0.le hhtop)
    exact (ENNReal.rpow_lt_top_iff_of_pos hp0).mp hlt
  have hlow := G.tensor_Bfun_prod_lower H hG hH hLG hLH hV' hp hKc hr f h
  have hBT : (G.tensor H).Bfun p r (fun x => f x.1 * h x.2) ≤
      C * ENNReal.ofReal (r ^ α) * (G.tensor H).gradNorm p (fun x => f x.1 * h x.2) :=
    hC _ hFm r hr
  have hgr := G.tensor_gradNorm_prod_le H hp f h
  have hgradh : H.gradNorm p h ≤ ENNReal.ofReal (Kt / R) * ellpNorm H.m p h := hKt R hR2
  have hBh : H.Bfun p r h ≤ ENNReal.ofReal (Kb * r / R) * ellpNorm H.m p h :=
    hKb R r hR2 hr hrR
  have conv : ∀ a c x y k z : ℝ, 0 ≤ a → 0 ≤ c → 0 ≤ x → 0 ≤ y → 0 ≤ k → 0 ≤ z →
      ENNReal.ofReal a * (ENNReal.ofReal c * ENNReal.ofReal x * ENNReal.ofReal y +
        ENNReal.ofReal k * ENNReal.ofReal z) = ENNReal.ofReal (a * (c * x * y + k * z)) := by
    intro a c x y k z ha hc hx hy hk hz
    rw [ENNReal.ofReal_mul ha, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hc, ENNReal.ofReal_mul hk]
  have hsmall : ellpNorm G.m p f * ((C : ℝ≥0∞) * ENNReal.ofReal (r ^ α) *
      ENNReal.ofReal (Kt / R) + Kc ^ (1 / p) * ENNReal.ofReal (Kb * r / R)) ≤ δ := by
    rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_coe_nnreal (p := C),
      ← ENNReal.ofReal_toReal hKc', conv _ _ _ _ _ _ ENNReal.toReal_nonneg (NNReal.coe_nonneg C)
        (by positivity) (by positivity) ENNReal.toReal_nonneg (by positivity),
      ← ENNReal.ofReal_coe_nnreal (p := δ)]
    apply ENNReal.ofReal_le_ofReal
    calc (ellpNorm G.m p f).toReal * ((C : ℝ) * r ^ α * (Kt / R) +
          (Kc ^ (1 / p)).toReal * (Kb * r / R)) = A / R := by
          rw [hA]
          ring
      _ ≤ δ := hAR
  have key : ellpNorm H.m p h * G.Bfun p r f ≤ ellpNorm H.m p h * (Y + δ) := by
    calc ellpNorm H.m p h * G.Bfun p r f = G.Bfun p r f * ellpNorm H.m p h := mul_comm _ _
      _ ≤ (G.tensor H).Bfun p r (fun x => f x.1 * h x.2) +
            Kc ^ (1 / p) * ellpNorm G.m p f * H.Bfun p r h := hlow
      _ ≤ C * ENNReal.ofReal (r ^ α) * (G.gradNorm p f * ellpNorm H.m p h +
            ellpNorm G.m p f * (ENNReal.ofReal (Kt / R) * ellpNorm H.m p h)) +
            Kc ^ (1 / p) * ellpNorm G.m p f * (ENNReal.ofReal (Kb * r / R) * ellpNorm H.m p h) :=
          add_le_add (hBT.trans (mul_le_mul_of_nonneg_left (hgr.trans (add_le_add le_rfl
            (mul_le_mul_of_nonneg_left hgradh zero_le))) zero_le))
            (mul_le_mul_of_nonneg_left hBh zero_le)
      _ = ellpNorm H.m p h * (Y + ellpNorm G.m p f * ((C : ℝ≥0∞) * ENNReal.ofReal (r ^ α) *
            ENNReal.ofReal (Kt / R) + Kc ^ (1 / p) * ENNReal.ofReal (Kb * r / R))) := by
          rw [hY]
          ring
      _ ≤ ellpNorm H.m p h * (Y + δ) := by gcongr
  exact (ENNReal.mul_le_mul_iff_right hpos hhtop).mp key

/-- [T1] `prop:critical-tensor`, ball functionals: under (LB) and (V_{d_f}), `G ⊗ G` and `G`
have the same admissible exponents for the ball averaged functionals. -/
theorem ballAdmissible_tensor_self_iff' [Nonempty V] (hGc : G.Connected) {ε : ℝ≥0}
    (hLG : G.DiagLB ε) {df : ℝ} (hdf : 0 < df) (hV : G.VolGrowth df) {p a : ℝ} (hp : 1 ≤ p) :
    (G.tensor G).BallAdmissible p a ↔ G.BallAdmissible p a :=
  ⟨fun h => G.ballAdmissible_of_tensor G hGc hGc hLG hLG hV hdf hV hp h,
    fun h => G.ballAdmissible_tensor G hGc hGc hLG hLG hV hV hp h h⟩

/-- [T1] `α_p^B(G ⊗ G) = α_p^B(G)` under (LB) and (V_{d_f}). -/
theorem critB_tensor_self' [Nonempty V] (hGc : G.Connected) {ε : ℝ≥0} (hLG : G.DiagLB ε)
    {df : ℝ} (hdf : 0 < df) (hV : G.VolGrowth df) {p : ℝ} (hp : 1 ≤ p) :
    (G.tensor G).critB p = G.critB p := by
  unfold critB
  congr 1
  ext a
  simp only [Set.mem_setOf_eq]
  exact and_congr_right fun _ => G.ballAdmissible_tensor_self_iff' hGc hLG hdf hV hp

end TensorBall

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
  · simp only [Finset.mem_coe, hx, if_true, true_and]
    refine tsum_congr fun y => ?_
    simp [Set.indicator_apply]
  · simp [hx]

/-- `‖∇_1 1_A‖_1 = 2 Per(A)` (`sec:WM-p-ge-two`, before `eq:heat-kernel-perimeter-comparison`). -/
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

/-- `𝒩^H_{1,n}(1_A) = 2 ∑_{x ∈ A} P^n 1_{A^c}(x) m(x)` (proof of `prop:critical-perimeter`),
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

/-- [T2] `prop:critical-perimeter`, first assertion, in the paper's form: under `inf m > 0`,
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

/-- [T2] `eq:strongly-recurrent-supported` at `p = 1`: `‖f‖_1 ≤ C m(Ω) ‖∇_1 f‖_1` for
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
    simp only [ballW, ballK, if_true]
    split_ifs
    · rw [div_eq_mul_inv]
      ring
    · simp
  rw [Nfun, ← e, ← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]

theorem gradNorm_eq_Nfun_ballK {p : ℝ} (hp : 0 < p) (r : ℝ) (f : V → ℝ) :
    G.gradNorm p f = Nfun G.m (G.ballK r) p 1 f := by
  rw [← G.NH_one hp]
  rfl

/-- [T2] `prop:critical-p-comparison` for the ball averaged functionals: admissibility of `α` at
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

/-- [T2] `eq:critical-p-comparison` (ball half): `q α_q^B ≤ p α_p^B`, when some exponent is
ball-admissible at `p`. -/
theorem critB_p_comparison [Countable V] {p q : ℝ} (hq1 : 1 ≤ q) (hqp : q < p)
    (hne : ∃ a : ℝ, 0 ≤ a ∧ G.BallAdmissible p a) : q * G.critB q ≤ p * G.critB p := by
  obtain ⟨a, ha, hA⟩ := hne
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have h : q * G.critB q / p ≤ G.critB p := by
    refine G.le_critB ha hA fun b hb hB => ?_
    have h1 := G.critB_le (by positivity) (G.ballAdmissible_p_comparison hq1 hqp hB)
    rw [div_le_iff₀ hp0]
    rw [le_div_iff₀ hq0] at h1
    linarith
  rw [div_le_iff₀ hp0] at h
  linarith

/-- [T2] `eq:critical-p-comparison` (heat half): `q α_q^H ≤ p α_p^H`, when some exponent is
admissible at `p`. -/
theorem critH_p_comparison [Countable V] {p q : ℝ} (hq1 : 1 ≤ q) (hqp : q < p)
    (hne : ∃ a : ℝ, 0 ≤ a ∧ PropP G.m G.heatK p a) : q * G.critH q ≤ p * G.critH p := by
  obtain ⟨a, ha, hA⟩ := hne
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have h : q * G.critH q / p ≤ G.critH p := by
    refine G.le_critH ha hA fun b hb hB => ?_
    have h1 := G.critH_le (by positivity) (propP_p_comparison (m := G.m) G.heatK hq1 hqp hB)
    rw [div_le_iff₀ hp0]
    rw [le_div_iff₀ hq0] at h1
    linarith
  rw [div_le_iff₀ hp0] at h
  linarith

/-- [T2] `prop:critical-perimeter`, ball half: under `inf m > 0`, `α` is admissible for the ball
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

/-! ### `N`-fold tensor powers (`prop:tensor-product`, `prop:critical-tensor`,
`cor:strongly-recurrent-products` for every `N ≥ 1`)

`G.tpow n` is `G^{⊗(n+1)}` on `TPow V n = (…(V × V) × …) × V` (`n + 1` factors), defined by
`G.tpow 0 = G` and `G.tpow (n+1) = G.tpow n ⊗ G`. -/

section TensorPow

/-- `TPow V n = V^{n+1}`, associated to the left. -/
def TPow (V : Type) : ℕ → Type
  | 0 => V
  | n + 1 => TPow V n × V

instance TPow.instDecidableEq {V : Type} [DecidableEq V] : ∀ n, DecidableEq (TPow V n)
  | 0 => inferInstanceAs (DecidableEq V)
  | n + 1 => letI := TPow.instDecidableEq (V := V) n; inferInstanceAs (DecidableEq (TPow V n × V))

/-- Controlled weights `(p₀)` pass to products: `π ≥ min(ε₀, ε_L) min(ε₀', ε_L')` across edges. -/
theorem tensor_EdgeLB {V W : Type} [DecidableEq V] [DecidableEq W] (G : WeightedGraph V)
    (H : WeightedGraph W) {ε₀ ε ε₀' ε' : ℝ≥0} (hEG : G.EdgeLB ε₀) (hLG : G.DiagLB ε)
    (hEH : H.EdgeLB ε₀') (hLH : H.DiagLB ε') :
    (G.tensor H).EdgeLB (min ε₀ ε * min ε₀' ε') := by
  refine ⟨mul_pos (lt_min hEG.1 hLG.1) (lt_min hEH.1 hLH.1), fun x y hxy => ?_⟩
  have hxy' : x ≠ y ∧ G.c x.1 y.1 * H.c x.2 y.2 ≠ 0 := hxy
  have hc1 := left_ne_zero_of_mul hxy'.2
  have hc2 := right_ne_zero_of_mul hxy'.2
  rw [tensor_trans]
  have k1 : min ε₀ ε ≤ G.trans x.1 y.1 := by
    by_cases h : x.1 = y.1
    · rw [← h]
      exact (min_le_right _ _).trans (hLG.2 _)
    · exact (min_le_left _ _).trans (hEG.2 _ _ (by show x.1 ≠ y.1 ∧ G.c x.1 y.1 ≠ 0; exact ⟨h, hc1⟩))
  have k2 : min ε₀' ε' ≤ H.trans x.2 y.2 := by
    by_cases h : x.2 = y.2
    · rw [← h]
      exact (min_le_right _ _).trans (hLH.2 _)
    · exact (min_le_left _ _).trans (hEH.2 _ _ (by show x.2 ≠ y.2 ∧ H.c x.2 y.2 ≠ 0; exact ⟨h, hc2⟩))
  exact mul_le_mul' k1 k2

/-- `(V_{d_f})` and `(V_{d_f'})` give `(V_{d_f + d_f'})` for `G ⊗ H` (under (LB)). -/
theorem tensor_VolGrowth {V W : Type} [DecidableEq V] [DecidableEq W] (G : WeightedGraph V)
    (H : WeightedGraph W) (hG : G.Connected) (hH : H.Connected) {ε ε' : ℝ≥0}
    (hLG : G.DiagLB ε) (hLH : H.DiagLB ε') {df df' : ℝ} (hV : G.VolGrowth df)
    (hV' : H.VolGrowth df') : (G.tensor H).VolGrowth (df + df') := by
  obtain ⟨c1, C1, hc1, h1⟩ := hV
  obtain ⟨c2, C2, hc2, h2⟩ := hV'
  refine ⟨c1 * c2, C1 * C2, mul_pos hc1 hc2, fun x r hr => ?_⟩
  have hr0 : 0 < r := by linarith
  rw [G.tensor_Vol H hG hH hLG hLH, Real.rpow_add hr0,
    ENNReal.ofReal_mul (Real.rpow_nonneg hr0.le _), ENNReal.coe_mul, ENNReal.coe_mul]
  obtain ⟨a1, b1⟩ := h1 x.1 r hr
  obtain ⟨a2, b2⟩ := h2 x.2 r hr
  constructor
  · calc (c1 : ℝ≥0∞) * c2 * (ENNReal.ofReal (r ^ df) * ENNReal.ofReal (r ^ df'))
        = ((c1 : ℝ≥0∞) * ENNReal.ofReal (r ^ df)) * ((c2 : ℝ≥0∞) * ENNReal.ofReal (r ^ df')) := by
          ring
      _ ≤ G.Vol x.1 r * H.Vol x.2 r := mul_le_mul' a1 a2
  · calc G.Vol x.1 r * H.Vol x.2 r
        ≤ ((C1 : ℝ≥0∞) * ENNReal.ofReal (r ^ df)) * ((C2 : ℝ≥0∞) * ENNReal.ofReal (r ^ df')) :=
          mul_le_mul' b1 b2
      _ = (C1 : ℝ≥0∞) * C2 * (ENNReal.ofReal (r ^ df) * ENNReal.ofReal (r ^ df')) := by ring

variable {V : Type} [DecidableEq V] (G : WeightedGraph V)

/-- The tensor power `G^{⊗(n+1)}`. -/
def tpow : (n : ℕ) → WeightedGraph (TPow V n)
  | 0 => G
  | n + 1 => (tpow n).tensor G

theorem tpow_DiagLB {ε : ℝ≥0} (hLG : G.DiagLB ε) : ∀ n : ℕ, (G.tpow n).DiagLB (ε ^ (n + 1))
  | 0 => by rw [zero_add, pow_one]; exact hLG
  | n + 1 => by
      have h := (G.tpow n).tensor_DiagLB G (tpow_DiagLB hLG n) hLG
      rw [pow_succ ε (n + 1)]
      exact h

theorem tpow_connected (hG : G.Connected) {ε : ℝ≥0} (hLG : G.DiagLB ε) :
    ∀ n : ℕ, (G.tpow n).Connected
  | 0 => hG
  | n + 1 => (G.tpow n).tensor_connected G (tpow_connected hG hLG n) hG (G.tpow_DiagLB hLG n) hLG

theorem tpow_VolGrowth (hG : G.Connected) {ε : ℝ≥0} (hLG : G.DiagLB ε) {df : ℝ}
    (hV : G.VolGrowth df) : ∀ n : ℕ, (G.tpow n).VolGrowth (((n : ℝ) + 1) * df)
  | 0 => by
      have e : (((0 : ℕ) : ℝ) + 1) * df = df := by simp
      rw [e]
      exact hV
  | n + 1 => by
      have h := tensor_VolGrowth (G.tpow n) G (G.tpow_connected hG hLG n) hG (G.tpow_DiagLB hLG n)
        hLG (tpow_VolGrowth hG hLG hV n) hV
      have e : ((n : ℝ) + 1) * df + df = (((n + 1 : ℕ) : ℝ) + 1) * df := by push_cast; ring
      rw [← e]
      exact h

/-- [T1] Controlled weights for `G^{⊗(n+1)}`: `π ≥ min(ε₀, ε_L)^{n+1}` across edges. -/
theorem tpow_EdgeLB {ε₀ ε : ℝ≥0} (hEG : G.EdgeLB ε₀) (hLG : G.DiagLB ε) :
    ∀ n : ℕ, (G.tpow n).EdgeLB (min ε₀ ε ^ (n + 1))
  | 0 => by
      rw [zero_add, pow_one]
      exact ⟨lt_min hEG.1 hLG.1, fun x y h => (min_le_left _ _).trans (hEG.2 x y h)⟩
  | n + 1 => by
      have h := (G.tpow n).tensor_EdgeLB G (tpow_EdgeLB hEG hLG n) (G.tpow_DiagLB hLG n) hEG hLG
      have e : min (min ε₀ ε ^ (n + 1)) (ε ^ (n + 1)) * min ε₀ ε = min ε₀ ε ^ (n + 1 + 1) := by
        rw [min_eq_left (pow_le_pow_left₀ zero_le (min_le_right _ _) _), ← pow_succ]
      rw [← e]
      exact h

/-- [T1] `prop:tensor-product` for `N = n + 1` factors: `G^{⊗N}` is connected, has controlled
weights (`(LB)` with `ε_L^N` and `(p₀)` with `min(ε₀, ε_L)^N`), and satisfies `(V_{N d_f})`,
`(SG_{N d_f, d_w})` and `(wBE(κ))`. -/
theorem tpow_product (hG : G.Connected) {ε ε₀ : ℝ≥0} (hLG : G.DiagLB ε) (hEG : G.EdgeLB ε₀)
    {df dw κ : ℝ} (hSG : G.SubGaussian df dw) (hκ : 0 ≤ κ) (hw : G.WeakBE dw κ) :
    ∀ n : ℕ, (G.tpow n).Connected ∧ (G.tpow n).DiagLB (ε ^ (n + 1)) ∧
      (G.tpow n).EdgeLB (min ε₀ ε ^ (n + 1)) ∧
      (G.tpow n).VolGrowth (((n : ℝ) + 1) * df) ∧
      (G.tpow n).SubGaussian (((n : ℝ) + 1) * df) dw ∧ (G.tpow n).WeakBE dw κ
  | 0 => by
      have e : (((0 : ℕ) : ℝ) + 1) * df = df := by simp
      rw [e]
      exact ⟨hG, G.tpow_DiagLB hLG 0, G.tpow_EdgeLB hEG hLG 0, G.volGrowth_of_SG hLG hSG, hSG, hw⟩
  | n + 1 => by
      obtain ⟨h1, h2, -, -, h4, h5⟩ := tpow_product hG hLG hEG hSG hκ hw n
      obtain ⟨-, -, h3, h4', h5'⟩ := (G.tpow n).tensor_product G h1 hG h2 hLG h4 hSG hκ h5 hw
      have e : ((n : ℝ) + 1) * df + df = (((n + 1 : ℕ) : ℝ) + 1) * df := by push_cast; ring
      rw [← e]
      exact ⟨G.tpow_connected hG hLG (n + 1), G.tpow_DiagLB hLG (n + 1),
        G.tpow_EdgeLB hEG hLG (n + 1), h3, h4', h5'⟩

/-- [T1] `prop:critical-tensor`, heat functionals, `N = n + 1` factors: under (LB) and
`(V_{d_f})`, `G^{⊗N}` and `G` have the same admissible exponents. -/
theorem propP_tpow_iff [Nonempty V] (hG : G.Connected) {ε : ℝ≥0} (hLG : G.DiagLB ε) {df : ℝ}
    (hdf : 0 < df) (hV : G.VolGrowth df) {p α : ℝ} (hp : 1 ≤ p) :
    ∀ n : ℕ, PropP (G.tpow n).m (G.tpow n).heatK p α ↔ PropP G.m G.heatK p α
  | 0 => Iff.rfl
  | n + 1 =>
      ⟨fun h => (propP_tpow_iff hG hLG hdf hV hp n).mp
          ((G.tpow n).propP_of_tensor G hG hdf hV hp h),
        fun h => (G.tpow n).propP_tensor G (G.tpow_DiagLB hLG n) hLG hp
          ((propP_tpow_iff hG hLG hdf hV hp n).mpr h) h⟩

theorem critH_tpow [Nonempty V] (hG : G.Connected) {ε : ℝ≥0} (hLG : G.DiagLB ε) {df : ℝ}
    (hdf : 0 < df) (hV : G.VolGrowth df) {p : ℝ} (hp : 1 ≤ p) (n : ℕ) :
    (G.tpow n).critH p = G.critH p := by
  unfold critH
  congr 1
  ext α
  simp only [Set.mem_setOf_eq, G.propP_tpow_iff hG hLG hdf hV hp n]

/-- [T1] `prop:critical-tensor`, ball functionals, `N = n + 1` factors. -/
theorem ballAdmissible_tpow_iff [Nonempty V] (hG : G.Connected) {ε : ℝ≥0} (hLG : G.DiagLB ε)
    {df : ℝ} (hdf : 0 < df) (hV : G.VolGrowth df) {p a : ℝ} (hp : 1 ≤ p) :
    ∀ n : ℕ, (G.tpow n).BallAdmissible p a ↔ G.BallAdmissible p a
  | 0 => Iff.rfl
  | n + 1 =>
      ⟨fun h => (ballAdmissible_tpow_iff hG hLG hdf hV hp n).mp
          ((G.tpow n).ballAdmissible_of_tensor G (G.tpow_connected hG hLG n) hG
            (G.tpow_DiagLB hLG n) hLG (G.tpow_VolGrowth hG hLG hV n) hdf hV hp h),
        fun h => (G.tpow n).ballAdmissible_tensor G (G.tpow_connected hG hLG n) hG
          (G.tpow_DiagLB hLG n) hLG (G.tpow_VolGrowth hG hLG hV n) hV hp
          ((ballAdmissible_tpow_iff hG hLG hdf hV hp n).mpr h) h⟩

theorem critB_tpow [Nonempty V] (hG : G.Connected) {ε : ℝ≥0} (hLG : G.DiagLB ε) {df : ℝ}
    (hdf : 0 < df) (hV : G.VolGrowth df) {p : ℝ} (hp : 1 ≤ p) (n : ℕ) :
    (G.tpow n).critB p = G.critB p := by
  unfold critB
  congr 1
  ext a
  simp only [Set.mem_setOf_eq]
  exact and_congr_right fun _ => G.ballAdmissible_tpow_iff hG hLG hdf hV hp n

end TensorPow

section TensorPowIneq

/-- [T2] Nash inequality from (wBE(κ)) (Theorem B + `cor:abstract-consequences` (ii)): under
(LB), (SG_{D,d_w}) and (wBE(κ)), `0 < κ < d_w`, for `1 < p ≤ 2` and `f ∈ ℓ¹`,
`‖f‖_p ≤ C ‖∇_p f‖_p^η ‖f‖_1^{1-η}` with `η = (p-1)D/((p-1)D + d_w + (p-2)κ)`. -/
theorem nash_heat_wBE {V : Type} [DecidableEq V] (G : WeightedGraph V) (hconn : G.Connected)
    {ε : ℝ≥0} (hLB : G.DiagLB ε) {D dw κ : ℝ} (hSG : G.SubGaussian D dw) (hκ0 : 0 < κ)
    (hκ : κ < dw) (hwBE : G.WeakBE dw κ) {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hRT : RieszThorinHyp) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : V → ℝ, MemEllp G.m 1 f →
      ellpNorm G.m p f ≤ C * G.gradNorm p f ^ ((p - 1) * D / ((p - 1) * D + dw + (p - 2) * κ)) *
        ellpNorm G.m 1 f ^ (1 - (p - 1) * D / ((p - 1) * D + dw + (p - 2) * κ)) := by
  have hdw : 2 ≤ dw := hSG.2.1
  have hdw0 : 0 < dw := by linarith
  have hp0 : 0 < p := by linarith
  have hD : 0 < D := hSG.1
  have hW := G.heat_weakMonotone_beta hconn hLB hSG hdw hκ0 hκ hwBE hp1.le hp2 (fun _ => hRT)
  have hpβ : p * beta p κ dw = (dw + (p - 2) * κ) / dw := by
    unfold beta
    field_simp
    try ring
  have hβ0 : 0 < beta p κ dw := by
    have : 0 < p * beta p κ dw := by
      rw [hpβ]
      apply div_pos _ hdw0
      nlinarith
    exact pos_of_mul_pos_right this hp0.le
  obtain ⟨m₀, hm₀, hmle⟩ := G.mass_lower_of_SG hLB hSG
  obtain ⟨c₁, hc₁, hU⟩ := G.heatK_ultra hSG
  have hm₀' : (0 : ℝ) < m₀ := by exact_mod_cast hm₀
  have hmle' : ∀ x, (m₀ : ℝ) ≤ (G.m x : ℝ) := fun x => by exact_mod_cast hmle x
  obtain ⟨C, hC, h⟩ := nash_of_P (m := G.m) (k := G.heatK) G.heatK_isAveraging hp1 hβ0
    (div_pos hD hdw0) hc₁ hU hm₀' hmle' hW.propP
  have hden : 0 < (p - 1) * D + dw + (p - 2) * κ := by nlinarith
  have e1 : p * (beta p κ dw + D / dw) - D / dw = ((p - 1) * D + dw + (p - 2) * κ) / dw := by
    rw [mul_add, hpβ]
    field_simp
    try ring
  have e : (p - 1) * (D / dw) / (p * (beta p κ dw + D / dw) - D / dw) =
      (p - 1) * D / ((p - 1) * D + dw + (p - 2) * κ) := by
    rw [e1]
    field_simp
  rw [e] at h
  refine ⟨C, hC, fun f hf1 => ?_⟩
  have hf := memEllp_of_memEllp_one (m := G.m) hp1.le hm₀' hmle' hf1
  have h1 := h f hf
  rwa [show Nfun G.m G.heatK p 1 f = G.gradNorm p f from G.NH_one hp0 f] at h1

variable {V : Type} [DecidableEq V] (G : WeightedGraph V)

/-- [T2] `eq:strongly-recurrent-product-Sobolev` for `N = n + 1` factors:
`‖F‖_{q_{p,N}} ≤ C ‖∇_p^{(N)} F‖_p`, `q_{p,N} = pNd_f/((N-1)d_f - (p-1)κ)`, `κ = d_w - d_f`,
whenever `(N-1)d_f > (p-1)κ`. -/
theorem sobolev_tpow (hG : G.Connected) {ε ε₀ : ℝ≥0} (hLG : G.DiagLB ε) (hEG : G.EdgeLB ε₀)
    {df dw : ℝ} (hSG : G.SubGaussian df dw) (hdfw : df < dw) (hw : G.WeakBE dw (dw - df))
    {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (hRT : 1 < p → RieszThorinHyp) (n : ℕ)
    (hdim : (p - 1) * (dw - df) < n * df) :
    ∃ C : ℝ≥0, ∀ F : TPow V n → ℝ, MemEllp (G.tpow n).m p F →
      ellpNorm (G.tpow n).m (p * ((n + 1) * df) / (n * df - (p - 1) * (dw - df))) F ≤
        C * (G.tpow n).gradNorm p F := by
  obtain ⟨hc, hLB, -, -, hSG', hw'⟩ :=
    G.tpow_product hG hLG hEG hSG (by linarith : (0 : ℝ) ≤ dw - df) hw n
  have hdf : 0 < df := hSG.1
  have h := sobolev_heat_wBE (G.tpow n) hc hLB hSG' (by linarith) (by linarith) hw' hp1 hp2 hRT
    (by nlinarith)
  have e : ((n : ℝ) + 1) * df - dw - (p - 2) * (dw - df) = n * df - (p - 1) * (dw - df) := by ring
  rw [e] at h
  exact h

/-- [T2] `eq:product-set-isoperimetry` for `N = n + 1 ≥ 2` factors:
`m_N(A)^{(N-1)/N} ≤ C Per_{G^{⊗N}}(A)`. -/
theorem isoperimetric_tpow (hG : G.Connected) {ε ε₀ : ℝ≥0} (hLG : G.DiagLB ε)
    (hEG : G.EdgeLB ε₀) {df dw : ℝ} (hSG : G.SubGaussian df dw) (hdfw : df < dw)
    (hw : G.WeakBE dw (dw - df)) (n : ℕ) (hn : 1 ≤ n) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ A : Finset (TPow V n),
      ENNReal.ofReal ((∑ x ∈ A, ((G.tpow n).m x : ℝ)) ^ ((n : ℝ) / (n + 1))) ≤
        C * (G.tpow n).Per (A : Set (TPow V n)) := by
  obtain ⟨-, hLB, -, -, hSG', hw'⟩ :=
    G.tpow_product hG hLG hEG hSG (by linarith : (0 : ℝ) ≤ dw - df) hw n
  have hdf : 0 < df := hSG.1
  have hdw0 : 0 < dw := by linarith [hSG.2.1]
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨C, hC⟩ := (G.tpow n).isoperimetric_heat hLB hSG' (by linarith : (0 : ℝ) < dw - df)
    (by linarith : dw - df < dw) (WeakBE.edgeSmoothing (G.tpow n) hdw0 hw') (by nlinarith)
  have e : (((n : ℝ) + 1) * df - dw + (dw - df)) / (((n : ℝ) + 1) * df) = (n : ℝ) / (n + 1) := by
    field_simp
    ring
  refine ⟨(C : ℝ≥0∞) * 2, ENNReal.mul_ne_top ENNReal.coe_ne_top (by norm_num), fun A => ?_⟩
  have h := hC A
  rw [e, (G.tpow n).gradNorm_one_indicator A] at h
  rw [mul_assoc]
  exact h

/-- [T2] `eq:product-p-Nash` for `N = n + 1` factors: for `1 < p ≤ 2` and `F ∈ ℓ¹`,
`‖F‖_p ≤ C ‖∇_p^{(N)} F‖_p^{η} ‖F‖_1^{1-η}`, `η = (p-1)Nd_f/((p-1)Nd_f + d_f + (p-1)κ)`,
`κ = d_w - d_f`. -/
theorem nash_tpow (hG : G.Connected) {ε ε₀ : ℝ≥0} (hLG : G.DiagLB ε) (hEG : G.EdgeLB ε₀)
    {df dw : ℝ} (hSG : G.SubGaussian df dw) (hdfw : df < dw) (hw : G.WeakBE dw (dw - df))
    (hRT : RieszThorinHyp) {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (n : ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ F : TPow V n → ℝ, MemEllp (G.tpow n).m 1 F →
      ellpNorm (G.tpow n).m p F ≤
        C * (G.tpow n).gradNorm p F ^ ((p - 1) * ((n + 1) * df) /
            ((p - 1) * ((n + 1) * df) + df + (p - 1) * (dw - df))) *
          ellpNorm (G.tpow n).m 1 F ^ (1 - (p - 1) * ((n + 1) * df) /
            ((p - 1) * ((n + 1) * df) + df + (p - 1) * (dw - df))) := by
  obtain ⟨hc, hLB, -, -, hSG', hw'⟩ :=
    G.tpow_product hG hLG hEG hSG (by linarith : (0 : ℝ) ≤ dw - df) hw n
  have hdf : 0 < df := hSG.1
  have h := nash_heat_wBE (G.tpow n) hc hLB hSG' (by linarith) (by linarith) hw' hp1 hp2 hRT
  have e : (p - 1) * (((n : ℝ) + 1) * df) + dw + (p - 2) * (dw - df) =
      (p - 1) * (((n : ℝ) + 1) * df) + df + (p - 1) * (dw - df) := by ring
  rw [e] at h
  exact h

end TensorPowIneq

end WeightedGraph

end WeakMono


/-! ## Axiom check (each line prints the axioms a main theorem depends on) -/

#print axioms WeakMono.WeightedGraph.thmA_weakMonotone
#print axioms WeakMono.WeightedGraph.thmA_propP
#print axioms WeakMono.WeightedGraph.thmB_propP
#print axioms WeakMono.WeightedGraph.ball_weakMonotone
#print axioms WeakMono.WeightedGraph.besov_eq_gradNorm
#print axioms WeakMono.WeightedGraph.volGrowth_of_SG
#print axioms WeakMono.WeightedGraph.ball_heat_comparison
#print axioms WeakMono.WeightedGraph.heat_weakMonotone_sigma
#print axioms WeakMono.WeightedGraph.critical_comparison
#print axioms WeakMono.isoperimetric_of_P
#print axioms WeakMono.sobolev_one_of_P
#print axioms WeakMono.WeightedGraph.sobolev_heat
#print axioms WeakMono.WeightedGraph.isoperimetric_heat
#print axioms WeakMono.WeightedGraph.thmB_propP_one
#print axioms WeakMono.WeightedGraph.heat_weakMonotone_beta
#print axioms WeakMono.WeightedGraph.heat_weakMonotone_lazy
#print axioms WeakMono.WeightedGraph.NH_lazy_monotone
#print axioms WeakMono.WeightedGraph.thmC_weakMonotone
#print axioms WeakMono.propP_p_comparison
#print axioms WeakMono.WeightedGraph.one_le_of_ballAdmissible
#print axioms WeakMono.WeightedGraph.inv_dw_le_of_propP
#print axioms WeakMono.sobolev_of_P_fin
#print axioms WeakMono.gn_of_P_fin
#print axioms WeakMono.sobolev_of_WM_fin
#print axioms WeakMono.sobolev_of_P
#print axioms WeakMono.sobolev_of_WM
#print axioms WeakMono.gn_of_P
#print axioms WeakMono.gn_of_WM
#print axioms WeakMono.sobolev_one_iff_isoperimetric
#print axioms WeakMono.propP_one_iff_sets
#print axioms WeakMono.linfty_of_P_critical
#print axioms WeakMono.linfty_of_P_super_fin
#print axioms WeakMono.linfty_supported_of_P
#print axioms WeakMono.nash_of_P_super_fin
#print axioms WeakMono.WeightedGraph.linfty_gn_heat
#print axioms WeakMono.WeightedGraph.nash_heat_sr
#print axioms WeakMono.WeightedGraph.supported_heat_sr
#print axioms WeakMono.WeightedGraph.critical_of_cutoffs
#print axioms WeakMono.WeightedGraph.linfty_sobolev_thmC
#print axioms WeakMono.WeightedGraph.le_of_ballAdmissible_of_cutoffs
#print axioms WeakMono.WeightedGraph.alpha_one_of_bounded_perimeter
#print axioms WeakMono.WeightedGraph.wBE_of_harnack
#print axioms WeakMono.WeightedGraph.heat_weakMonotone_of_harnack
#print axioms WeakMono.WeightedGraph.sobolev_heat_p
#print axioms WeakMono.WeightedGraph.sobolev_heat_thmA
#print axioms WeakMono.WeightedGraph.gn_heat_p
#print axioms WeakMono.WeightedGraph.sobolev_heat_WM
#print axioms WeakMono.weakMonotone_p_comparison
#print axioms WeakMono.WeightedGraph.energy_decay
#print axioms WeakMono.WeightedGraph.tail_of_SG
#print axioms WeakMono.WeightedGraph.heat_cutoff
#print axioms WeakMono.WeightedGraph.heat_lower_of_edgeSmoothing
#print axioms WeakMono.WeightedGraph.heat_lower_inv_p
#print axioms WeakMono.WeightedGraph.heat_lower_beta
#print axioms WeakMono.WeightedGraph.critical_dw_df_one
#print axioms WeakMono.WeightedGraph.critical_dw_df_one_ball
#print axioms WeakMono.WeightedGraph.critical_dw_df_one_of_poisson
#print axioms WeakMono.WeightedGraph.critical_of_cutoffs
#print axioms WeakMono.WeightedGraph.gradNorm_rpow_le_holder
#print axioms WeakMono.WeightedGraph.heat_lower_half
#print axioms WeakMono.WeightedGraph.critical_two_and_limit
#print axioms WeakMono.WeightedGraph.tensor_SG
#print axioms WeakMono.WeightedGraph.tensor_wBE
#print axioms WeakMono.WeightedGraph.tensor_product
#print axioms WeakMono.WeightedGraph.tensor_dist
#print axioms WeakMono.WeightedGraph.sobolev_heat_wBE
#print axioms WeakMono.WeightedGraph.sobolev_tensor
#print axioms WeakMono.WeightedGraph.isoperimetric_tensor_self
#print axioms WeakMono.WeightedGraph.propP_tensor
#print axioms WeakMono.WeightedGraph.propP_of_tensor
#print axioms WeakMono.WeightedGraph.propP_tensor_self_iff
#print axioms WeakMono.WeightedGraph.critH_tensor_self
#print axioms WeakMono.WeightedGraph.linfty_gn_heat_ellp
#print axioms WeakMono.WeightedGraph.nash_heat_sr_ellp
#print axioms WeakMono.WeightedGraph.ballAdmissible_tensor_self_iff
#print axioms WeakMono.WeightedGraph.critB_tensor_self
#print axioms WeakMono.WeightedGraph.ballAdmissible_of_poincare
#print axioms WeakMono.WeightedGraph.critB_eq_of_poincare_cutoffs
#print axioms WeakMono.WeightedGraph.gaussian_WM
#print axioms WeakMono.WeightedGraph.cayley_WM
#print axioms WeakMono.WeightedGraph.cayley_m
#print axioms WeakMono.WeightedGraph.gaussian_sobolev
#print axioms WeakMono.WeightedGraph.gaussian_isoperimetric
#print axioms WeakMono.gn_of_P_super_fin
#print axioms WeakMono.gn_of_P_critical_one
#print axioms WeakMono.gn_critical_fin
#print axioms WeakMono.gn_critical_fin_all
#print axioms WeakMono.WeightedGraph.gn_heat_critical
#print axioms WeakMono.WeightedGraph.critical_product_gn
#print axioms WeakMono.gn_critical
#print axioms WeakMono.WeightedGraph.gn_heat_critical_ellp
#print axioms WeakMono.trudinger_distribution
#print axioms WeakMono.critical_logarithmic
#print axioms WeakMono.trudinger
#print axioms WeakMono.WeightedGraph.critical_product_log
#print axioms WeakMono.WeightedGraph.Bfun_add_le
#print axioms WeakMono.WeightedGraph.Bfun_le_ellp
#print axioms WeakMono.WeightedGraph.Bfun_comp_le
#print axioms WeakMono.WeightedGraph.ellp_comp_le
#print axioms WeakMono.WeightedGraph.ellp_sub_comp_le
#print axioms WeakMono.WeightedGraph.ballAdmissible_sigma
#print axioms WeakMono.WeightedGraph.ballAdmissible_of_roughIsom
#print axioms WeakMono.WeightedGraph.ballAdmissible_roughIsom_iff
#print axioms WeakMono.WeightedGraph.propP_roughIsom_iff
#print axioms WeakMono.WeightedGraph.crit_roughIsom
#print axioms WeakMono.WeightedGraph.mass_lower_of_edgeLB
#print axioms WeakMono.WeightedGraph.Bfun_one_le_gradNorm
#print axioms WeakMono.WeightedGraph.gradNorm_le_Bfun_one
#print axioms WeakMono.WeightedGraph.ballAdmissible_of_roughIsom_core
#print axioms WeakMono.WeightedGraph.ballAdmissible_roughIsom_iff_edge
#print axioms WeakMono.WeightedGraph.critB_roughIsom_edge
#print axioms WeakMono.gn_of_P_super
#print axioms WeakMono.WeightedGraph.gn_heat_super_ellp
#print axioms WeakMono.WeightedGraph.ball_twoScale_of_heatWM
#print axioms WeakMono.WeightedGraph.gaussian_ball_twoScale
#print axioms WeakMono.WeightedGraph.cayley_ball_twoScale
#print axioms WeakMono.WeightedGraph.critB_eq_dw_mul_critH
#print axioms WeakMono.WeightedGraph.critical_vicsek_type
#print axioms WeakMono.WeightedGraph.critical_gasket_type_one
#print axioms WeakMono.WeightedGraph.critical_strongly_recurrent_le_two
#print axioms WeakMono.WeightedGraph.critical_strongly_recurrent_ge_two
#print axioms WeakMono.WeightedGraph.IsRoughIsometry.exists_pair
#print axioms WeakMono.WeightedGraph.crit_roughIsometry
#print axioms WeakMono.WeightedGraph.critB_roughIsometry_edge
#print axioms WeakMono.memEllp_of_memEllp_one
#print axioms WeakMono.linfty_of_P_super
#print axioms WeakMono.WeightedGraph.nash_heat_sr_ellp_one
#print axioms WeakMono.WeightedGraph.nash_L2_sr
#print axioms WeakMono.WeightedGraph.faber_krahn_sr
#print axioms WeakMono.WeightedGraph.linfty_heat_super_ellp
#print axioms WeakMono.WeightedGraph.tensor_Bfun_le
#print axioms WeakMono.WeightedGraph.ballAdmissible_tensor
#print axioms WeakMono.WeightedGraph.tensor_Bfun_prod_lower
#print axioms WeakMono.WeightedGraph.tent_Bfun_ratio
#print axioms WeakMono.WeightedGraph.ballAdmissible_of_tensor
#print axioms WeakMono.WeightedGraph.ballAdmissible_tensor_self_iff'
#print axioms WeakMono.WeightedGraph.critB_tensor_self'
#print axioms WeakMono.WeightedGraph.ballAdmissible_sigma_of_edgeLB
#print axioms WeakMono.WeightedGraph.critB_bounds_of_edgeLB
#print axioms WeakMono.tsum_abs_indicator_sub
#print axioms WeakMono.Nfun_one_indicator
#print axioms WeakMono.kernelPerimeter_eq
#print axioms WeakMono.Nfun_one_le_besov
#print axioms WeakMono.besov_le_of_propP
#print axioms WeakMono.kernelPerimeter_comparison
#print axioms WeakMono.kernel_isoperimetry
#print axioms WeakMono.sobolev_one_iff_perimeter
#print axioms WeakMono.nash_of_P
#print axioms WeakMono.ellpNorm_le_sup_interp
#print axioms WeakMono.gn_of_P_sup
#print axioms WeakMono.linfty_of_P_critical_interp
#print axioms WeakMono.Nfun_one_le_of_sets
#print axioms WeakMono.wmStack_isAveraging
#print axioms WeakMono.wmStack_ultra
#print axioms WeakMono.Nfun_wmStack_rpow
#print axioms WeakMono.Nfun_wmEmbed
#print axioms WeakMono.ellpNorm_wmEmbed
#print axioms WeakMono.propP_wmStack
#print axioms WeakMono.gn_critical_WM
#print axioms WeakMono.gn_of_P_super_WM
#print axioms WeakMono.nash_of_P_WM
#print axioms WeakMono.gn_of_P_sup_WM
#print axioms WeakMono.linfty_of_P_super_WM
#print axioms WeakMono.linfty_of_P_critical_WM
#print axioms WeakMono.linfty_of_P_critical_interp_WM
#print axioms WeakMono.linfty_supported_of_P_WM
#print axioms WeakMono.critical_logarithmic_WM
#print axioms WeakMono.trudinger_WM
#print axioms WeakMono.Kop_abs_lt_top
#print axioms WeakMono.Kop_summable
#print axioms WeakMono.WeightedGraph.Per_eq_tsum
#print axioms WeakMono.WeightedGraph.gradNorm_one_indicator
#print axioms WeakMono.WeightedGraph.NH_one_indicator_eq
#print axioms WeakMono.WeightedGraph.propP_one_iff_perimeter
#print axioms WeakMono.WeightedGraph.supported_heat_sr_one
#print axioms WeakMono.WeightedGraph.Bfun_eq_Nfun_ballK
#print axioms WeakMono.WeightedGraph.gradNorm_eq_Nfun_ballK
#print axioms WeakMono.WeightedGraph.ballAdmissible_p_comparison
#print axioms WeakMono.WeightedGraph.critB_p_comparison
#print axioms WeakMono.WeightedGraph.critH_p_comparison
#print axioms WeakMono.WeightedGraph.ballAdmissible_one_iff_perimeter
#print axioms WeakMono.WeightedGraph.bridge_identity_of_supp
#print axioms WeakMono.WeightedGraph.bridge_L2_s_tsum
#print axioms WeakMono.WeightedGraph.tensor_EdgeLB
#print axioms WeakMono.WeightedGraph.tensor_VolGrowth
#print axioms WeakMono.WeightedGraph.tpow_DiagLB
#print axioms WeakMono.WeightedGraph.tpow_connected
#print axioms WeakMono.WeightedGraph.tpow_VolGrowth
#print axioms WeakMono.WeightedGraph.tpow_EdgeLB
#print axioms WeakMono.WeightedGraph.tpow_product
#print axioms WeakMono.WeightedGraph.propP_tpow_iff
#print axioms WeakMono.WeightedGraph.critH_tpow
#print axioms WeakMono.WeightedGraph.ballAdmissible_tpow_iff
#print axioms WeakMono.WeightedGraph.critB_tpow
#print axioms WeakMono.WeightedGraph.nash_heat_wBE
#print axioms WeakMono.WeightedGraph.sobolev_tpow
#print axioms WeakMono.WeightedGraph.isoperimetric_tpow
#print axioms WeakMono.WeightedGraph.nash_tpow
#check @WeakMono.kernelPerimeter
#check @WeakMono.supNorm
#check @WeakMono.wmStack
#check @WeakMono.wmMass
#check @WeakMono.wmEmbed
#check @WeakMono.wmEmb
#check @WeakMono.WeightedGraph.ballK
#check @WeakMono.WeightedGraph.TPow
#check @WeakMono.WeightedGraph.tpow
