import WeakMono.Basic.GagliardoNirenberg

/-!
# Indicators, kernel perimeters and Nash inequalities

Definition 2.9 and the Nash inequality of Corollary 2.7.
-/

open scoped ENNReal NNReal
open MeasureTheory

noncomputable section

namespace WeakMono

section AbstractGN

variable {V : Type} {m : V → ℝ≥0}

variable [DecidableEq V]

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
        rw [← tsum_add]
        exact tsum_congr fun x => tsum_add
    _ = ∑' x, ∑' y, (if x ∈ A ∧ y ∉ A then F x y else 0) +
          ∑' x, ∑' y, (if x ∈ A ∧ y ∉ A then F y x else 0) := by
        rw [tsum_comm (f := fun x y => if y ∈ A ∧ x ∉ A then F x y else 0)]
    _ = _ := by
        rw [← tsum_add]
        refine tsum_congr fun x => ?_
        rw [← tsum_add]
        refine tsum_congr fun y => ?_
        split_ifs <;> simp

/-- Definition 2.9: `𝒫_{α,k}(A) = ‖1_A‖_{1,α}` (for finite `A`). -/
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

omit [DecidableEq V] in
theorem Nfun_one_le_besov (k : ℕ → V → V → ℝ≥0∞) {p α : ℝ} (f : V → ℝ) :
    Nfun m k p 1 f ≤ besov m k p α f := by
  refine le_trans (le_of_eq ?_) (le_iSup₂ (f := fun (n : ℕ) (_ : 1 ≤ n) =>
    ((n : ℝ≥0∞) ^ α)⁻¹ * Nfun m k p n f) 1 le_rfl)
  simp

omit [DecidableEq V] in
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

/-- `eq:kernel-perimeter-comparison`: under `P(1,α)`,
`𝒩_{1,1}(1_A) ≤ 𝒫_{α,k}(A) ≤ C_P 𝒩_{1,1}(1_A)`. -/
theorem kernelPerimeter_comparison {k : ℕ → V → V → ℝ≥0∞} {α : ℝ} (hP : PropP m k 1 α) :
    ∃ C : ℝ≥0, ∀ A : Finset V,
      Nfun m k 1 1 (fun x => if x ∈ A then 1 else 0) ≤ kernelPerimeter m k α A ∧
        kernelPerimeter m k α A ≤ C * Nfun m k 1 1 (fun x => if x ∈ A then 1 else 0) := by
  obtain ⟨C, hC⟩ := hP
  refine ⟨C, fun A => ⟨Nfun_one_le_besov k _, besov_le_of_propP hC _ ?_⟩⟩
  exact memEllp_of_finsupp one_pos A (fun y hy => by by_contra h; exact hy (by simp [h]))

/-- Corollary 2.10 in the paper's form: `‖f‖_q ≤ C ‖f‖_{1,α}` on `ℓ¹`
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

/-- Corollary 2.10, last sentence, in the paper's form: under `P(1,α)` and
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

/-- `eq:abstract-Nash` (Corollary 2.7 (ii)) in every regime, on `ℓ^p`:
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

omit [DecidableEq V] in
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
    exact tsum_le_tsum hpt
  calc ellpNorm m a f = (ellpNorm m a f ^ a) ^ (1 / a) := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel ha.ne', ENNReal.rpow_one]
    _ ≤ (supNorm f ^ (a - q) * ellpNorm m q f ^ q) ^ (1 / a) :=
        ENNReal.rpow_le_rpow hsum (by positivity)
    _ = supNorm f ^ (1 - q / a) * ellpNorm m q f ^ (q / a) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          ← ENNReal.rpow_mul, show (a - q) * (1 / a) = 1 - q / a by field_simp,
          show q * (1 / a) = q / a by ring]

/-- Theorem 2.6 with `b = ∞` (subcritical `pα < δ`, the only case where `b = ∞` is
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

/-- Theorem 2.6 with `b = ∞` in the critical case `p = 1`, `α = δ`, `a = ∞`:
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

/-- Set-to-function transfer at `p = 1` (proof of Proposition 7.8): if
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
      simp only [Set.mem_ofPred_eq] at hx ⊢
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
        simp only [Set.indicator_apply, Set.mem_ofPred_eq, hA, Set.Finite.mem_toFinset]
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

end AbstractGN
end WeakMono
