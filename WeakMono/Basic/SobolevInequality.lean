import WeakMono.Basic.IsoperimetricInequality

/-!
# Sobolev inequalities for averaging kernels

Theorem 2.6 with `θ = 1` and `pα < δ`.
-/

open scoped ENNReal NNReal
open MeasureTheory

noncomputable section

namespace WeakMono

section AbstractGN

variable {V : Type} {m : V → ℝ≥0}

variable [DecidableEq V]

/-! ### Sobolev inequalities for `p ≥ 1` (Theorem 2.6 with `θ = 1`, `pα < δ`)

Direct proof by dyadic slicing (Maz'ya's truncation method), replacing the appeal to
[BCLS, Theorems 3.1–3.3] by the elementary truncation property `(H_p)` of `𝒩_{p,1}`. -/

omit [DecidableEq V] in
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
      _ ≤ _ := sum_le_tsum E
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

omit [DecidableEq V] in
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
  push Not at h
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
          ENNReal.ofReal (dslice M j b - dslice M j a) := tsum_le_tsum hpt
    _ = ENNReal.ofReal ((b - a) ^ (p - 1)) *
          ∑' j, ENNReal.ofReal (dslice M j b - dslice M j a) := ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal ((b - a) ^ (p - 1)) * ENNReal.ofReal (b - a) := by gcongr
    _ = ENNReal.ofReal |a - b| ^ p := by
        rw [abs_sub_comm, abs_of_nonneg (by linarith),
          ← ENNReal.ofReal_mul (Real.rpow_nonneg (by linarith) _),
          ENNReal.ofReal_rpow_of_nonneg (by linarith) hp0.le, ← Real.rpow_add_one' (by linarith)
            (by linarith), sub_add_cancel]

omit [DecidableEq V] in
/-- `(H_p)` for `𝒩_{p,n}`: `∑_j 𝒩_{p,n}(slice_j ∘ f)^p ≤ 𝒩_{p,n}(f)^p`. -/
theorem tsum_Nfun_dslice_le (k : ℕ → V → V → ℝ≥0∞) {M : ℝ} (hM : 0 ≤ M) {p : ℝ} (hp : 1 ≤ p)
    (n : ℕ) (f : V → ℝ) :
    ∑' j, Nfun m k p n (fun x => dslice M j (f x)) ^ p ≤ Nfun m k p n f ^ p := by
  have hp0 : 0 < p := by linarith
  have hpow : ∀ g : V → ℝ, Nfun m k p n g ^ p = ∑' x, ∑' y, ENNReal.ofReal |g x - g y| ^ p *
      (k n x y * (m x : ℝ≥0∞) * (m y : ℝ≥0∞)) := fun g => by
    rw [Nfun, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
  simp_rw [hpow]
  rw [tsum_comm]
  refine tsum_le_tsum fun x => ?_
  rw [tsum_comm]
  refine tsum_le_tsum fun y => ?_
  rw [ENNReal.tsum_mul_right]
  exact mul_le_mul_of_nonneg_right (tsum_dslice_le hM hp (f x) (f y)) (zero_le)

/-- Theorem 2.6 with `θ = 1` (Sobolev inequality) for finitely supported functions:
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
    have hT1 : ENNReal.ofReal (t (j + 1)) ≤ T := le_tsum (f := fun j => ENNReal.ofReal (t j)) (j + 1)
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
          tsum_le_tsum hstep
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
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hle)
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
      rw [hT, ← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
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
      push Not at this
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
          refine le_trans (le_of_eq ?_) (le_tsum (f := fun j => if ℓ j ≤ g x then
            ENNReal.ofReal (ℓ j ^ q) * (m x : ℝ≥0∞) else 0) j₀)
          simp only [ite_eq_left hj₀spec]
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

/-- Theorem 2.6 with `θ = 1` (Sobolev inequality) for finitely supported functions:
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

omit [DecidableEq V] in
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

/-- Theorem 2.6 for `0 < θ < 1`, `pα < δ`, finite `b`, finitely supported `f`:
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

omit [DecidableEq V] in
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

/-- `eq:abstract-GN-WM` (θ = 1): under `(WM_{p,α})`, ultracontractivity, `inf m > 0` and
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

omit [DecidableEq V] in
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
    simp only [Function.mem_support, Set.mem_ofPred_eq] at hx ⊢
    have hlt : 1 / ((j : ℝ) + 1) < |f x| := by
      by_contra h
      push Not at h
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
    exact sum_le_tsum S
  have htsum : ∑' x, ENNReal.ofReal |f x| ^ q * (m x : ℝ≥0∞) ≤ (C * Nf f) ^ q := by
    rw [tsum_eq_iSup_sum]
    exact iSup_le hS
  calc ellpNorm m q f = (∑' x, ENNReal.ofReal |f x| ^ q * (m x : ℝ≥0∞)) ^ (1 / q) := rfl
    _ ≤ ((C * Nf f) ^ q) ^ (1 / q) := ENNReal.rpow_le_rpow htsum hq'
    _ = C * Nf f := hroot _

/-- Theorem 2.6 with `θ = 1` on `ℓ^p` (non-critical case `pα < δ`). -/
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

/-- `eq:abstract-GN-WM` (θ = 1) on `ℓ^p`: `‖f‖_q ≤ C 𝒩_{p,s}(f)` for all `s ≥ 1`. -/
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

omit [DecidableEq V] in
theorem ellpNorm_trunc_le {b : ℝ} (hb : 0 < b) (f : V → ℝ) (c L : ℝ) (hc : 0 ≤ c) (hL : 0 ≤ L) :
    ellpNorm m b (fun x => min (max (|f x| - c) 0) L) ≤ ellpNorm m b f := by
  unfold ellpNorm
  apply ENNReal.rpow_le_rpow _ (one_div_pos.mpr hb).le
  refine tsum_le_tsum fun x => mul_le_mul_of_nonneg_right ?_ (zero_le)
  apply ENNReal.rpow_le_rpow _ hb.le
  apply ENNReal.ofReal_le_ofReal
  have h0 : 0 ≤ min (max (|f x| - c) 0) L := le_min (le_max_right _ _) hL
  rw [abs_of_nonneg h0]
  exact (min_le_left _ _).trans (max_le (by linarith) (abs_nonneg _))

/-- Theorem 2.6 (`0 < θ < 1`, `pα < δ`, finite `b`) on `ℓ^p`. -/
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

/-- `eq:abstract-GN-WM` (`0 < θ < 1`, `pα < δ`, finite `b`) on `ℓ^p`:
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

omit [DecidableEq V] in
/-- `𝒩_{1,n}(f) ≤ 𝒩_{1,n}(f⁺) + 𝒩_{1,n}(f⁻)`. -/
theorem Nfun_one_le_pos_neg (k : ℕ → V → V → ℝ≥0∞) (n : ℕ) (f : V → ℝ) :
    Nfun m k 1 n f ≤ Nfun m k 1 n (fun x => max (f x) 0) + Nfun m k 1 n (fun x => max (-f x) 0) := by
  simp only [Nfun, div_one, ENNReal.rpow_one]
  rw [← tsum_add]
  refine tsum_le_tsum fun x => ?_
  rw [← tsum_add]
  refine tsum_le_tsum fun y => ?_
  rw [← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (zero_le)
  rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have e : f x - f y = (max (f x) 0 - max (f y) 0) - (max (-f x) 0 - max (-f y) 0) := by
    rcases le_total (f x) 0 with h1 | h1 <;> rcases le_total (f y) 0 with h2 | h2 <;>
      simp [h1, h2] <;> linarith
  rw [e]
  exact abs_sub _ _

/-- Proposition 7.8, first assertion (abstract kernels, `𝒩_{1,1}` form, `inf m > 0`):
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
        simp only [Set.mem_ofPred_eq] at hx ⊢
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
          simp only [Set.indicator_apply, Set.mem_ofPred_eq, hA, Set.Finite.mem_toFinset]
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

/-- Corollary 2.7 (iv), critical case `p = 1`, `α = δ`:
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
    simp only [Set.mem_ofPred_eq] at hy ⊢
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
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, hA, Set.Finite.mem_toFinset]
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

end AbstractGN
end WeakMono
