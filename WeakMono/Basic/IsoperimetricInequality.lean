import WeakMono.Basic.WeightedGraph

/-!
# The `L¹` Sobolev and isoperimetric inequalities

The case `p = 1` of Section 2.2 for abstract averaging kernels.
-/

open scoped ENNReal NNReal
open MeasureTheory

noncomputable section

namespace WeakMono

/-! ## Section 2.2: the `L¹` Sobolev and isoperimetric inequalities

Corollary 2.7 (i) at `p = 1` and the forward direction of
Corollary 2.10, proved directly (weak estimate + coarea), without the BCLS principle:
under `P(1, α)`, `inf m > 0` and `k_n ≤ C_U n^{-δ}` with `0 < α < δ`,
`m(A)^{1 - α/δ} ≤ C 𝒩_{1,1}(1_A)` and `‖f‖_{δ/(δ-α)} ≤ C 𝒩_{1,1}(f)`. -/

section AbstractGN

variable {V : Type} {m : V → ℝ≥0}

/-- Hölder's inequality for `[0,∞]`-valued series. -/
theorem tsum_mul_le_Lp_mul_Lq {ι : Type*} (f g : ι → ℝ≥0∞) {p q : ℝ}
    (hpq : p.HolderConjugate q) :
    ∑' i, f i * g i ≤ (∑' i, f i ^ p) ^ (1 / p) * (∑' i, g i ^ q) ^ (1 / q) := by
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun s => (ENNReal.inner_le_Lp_mul_Lq s f g hpq).trans ?_
  have hp : 0 ≤ 1 / p := (one_div_pos.mpr hpq.pos).le
  have hq : 0 ≤ 1 / q := (one_div_pos.mpr hpq.symm.pos).le
  gcongr
  · exact sum_le_tsum s
  · exact sum_le_tsum s

variable [DecidableEq V]

/-- Isoperimetric inequality from `P(1,α)` and ultracontractivity. -/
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
      _ ≤ _ := sum_le_tsum A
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
      _ ≤ _ := sum_le_tsum A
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

omit [DecidableEq V] in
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

/-- `L¹` Sobolev inequality (Corollary 2.7 (i) at `p = 1`):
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
    simp only [Set.mem_ofPred_eq] at hx ⊢
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul hx.le (hm x) hm₀.le (abs_nonneg _))
  -- `‖f‖_∞ < ∞`, hence `f ∈ ℓ^q`
  have hfin : ∑' x, ENNReal.ofReal (F x) ^ q * (m x : ℝ≥0∞) ≠ ⊤ := by
    set B := (∑' x, ENNReal.ofReal |f x| * (m x : ℝ≥0∞)).toReal / m₀ with hB
    have hFB : ∀ x, F x ≤ B := by
      intro x
      have h1 : ENNReal.ofReal |f x| * (m x : ℝ≥0∞) ≤ ∑' x, ENNReal.ofReal |f x| * (m x : ℝ≥0∞) :=
        le_tsum (f := fun x => ENNReal.ofReal |f x| * (m x : ℝ≥0∞)) x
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
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hle)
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
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, hA, Set.Finite.mem_toFinset]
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

/-- Converse direction of Corollary 2.10 (Federer–Fleming–Maz'ya): for any kernel,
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
    simp only [Set.mem_ofPred_eq] at hx ⊢
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul hx.le (hm x) hm₀.le (abs_nonneg _))
  -- `‖f‖_∞ < ∞`, hence `f ∈ ℓ^q`
  have hfin : ∑' x, ENNReal.ofReal (F x) ^ q * (m x : ℝ≥0∞) ≠ ⊤ := by
    set B := (∑' x, ENNReal.ofReal |f x| * (m x : ℝ≥0∞)).toReal / m₀ with hB
    have hFB : ∀ x, F x ≤ B := by
      intro x
      have h1 : ENNReal.ofReal |f x| * (m x : ℝ≥0∞) ≤ ∑' x, ENNReal.ofReal |f x| * (m x : ℝ≥0∞) :=
        le_tsum (f := fun x => ENNReal.ofReal |f x| * (m x : ℝ≥0∞)) x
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
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hle)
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
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, hA, Set.Finite.mem_toFinset]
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

/-- Corollary 2.10 ("equivalent up to constants"), in the `𝒩_{1,1}` form:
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

end AbstractGN
end WeakMono
