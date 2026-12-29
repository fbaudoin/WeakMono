import WeakMono.Basic.BridgeOperator
import WeakMono.Basic.BallAverages
import WeakMono.RieszThorin

/-!
# Heat kernel dilations

Lemma 4.7 and the interpolated bridge estimate of Lemma 4.12.
-/

open scoped ENNReal NNReal
open MeasureTheory

noncomputable section

namespace WeakMono

namespace WeightedGraph

variable {V : Type} (G : WeightedGraph V)

section BallHeat

variable [DecidableEq V]

/-! ### Theorem B, second part: heat kernel dilations (Lemma 4.7) -/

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
theorem heatKernel_exact_lower_uniform {df dw c₃ c₄ : ℝ} (hdf : 0 < df) (hdw : 2 ≤ dw)
    (h3 : 0 < c₃) (h4 : 0 < c₄) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (V : Type) [DecidableEq V] (G : WeightedGraph V) (c₁ c₂ : ℝ),
      G.DiagLB ε → G.SubGaussianWith df dw c₁ c₂ c₃ c₄ → ∀ N : ℕ, 2 ≤ N → ∀ x y, G.dist x y ≤ N - 1 →
      c * (N : ℝ) ^ (-(df / dw)) *
        Real.exp (-C * ((G.dist x y : ℝ) / (N : ℝ) ^ (1 / dw)) ^ (dw / (dw - 1))) ≤
          (G.heatKernel N x y : ℝ) := by
  have hε0 : (0 : ℝ) < ε := by exact_mod_cast hε
  have hdw0 : 0 < dw := by linarith
  set θ := dw / (dw - 1) with hθ
  have hθ0 : 0 ≤ θ := div_nonneg hdw0.le (by linarith)
  refine ⟨ε / (1 + ε) * c₃, c₄ * (2 : ℝ) ^ (θ / dw), by positivity, by positivity, ?_⟩
  intro V _ G c₁ c₂ ⟨_, hεx⟩ ⟨_, hlow⟩ N hN x y hxy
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

/-- `eq:exact-HK-lower` on a fixed graph. -/
theorem heatKernel_exact_lower {ε : ℝ≥0} (hLB : G.DiagLB ε) {df dw : ℝ}
    (hSG : G.SubGaussian df dw) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ N : ℕ, 2 ≤ N → ∀ x y, G.dist x y ≤ N - 1 →
      c * (N : ℝ) ^ (-(df / dw)) *
        Real.exp (-C * ((G.dist x y : ℝ) / (N : ℝ) ^ (1 / dw)) ^ (dw / (dw - 1))) ≤
          (G.heatKernel N x y : ℝ) := by
  obtain ⟨hdf, hdw, c₁, c₂, c₃, c₄, -, -, h3, h4, h⟩ := hSG
  obtain ⟨c, C, hc, hC, H⟩ := heatKernel_exact_lower_uniform hdf hdw h3 h4 hLB.1
  exact ⟨c, C, hc, hC, H V G c₁ c₂ hLB h⟩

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

/-- Lemma 4.7 with `λ = κ`: `[1 + (d/s^{1/d_w})^κ] p_s ≤ C p_{As}`. -/
theorem heatKernel_dilation_uniform {df dw c₁ c₂ c₃ c₄ : ℝ} (hdf : 0 < df) (hdw : 2 ≤ dw)
    (h1 : 0 < c₁) (h2 : 0 < c₂) (h3 : 0 < c₃) (h4 : 0 < c₄) {ε : ℝ≥0} (hε : 0 < ε) {κ : ℝ}
    (hκ : 0 ≤ κ) :
    ∃ (C : ℝ) (A : ℕ), 0 ≤ C ∧ 2 ≤ A ∧ ∀ (V : Type) [DecidableEq V] (G : WeightedGraph V),
      G.Connected → G.DiagLB ε → G.SubGaussianWith df dw c₁ c₂ c₃ c₄ → ∀ s : ℕ, 1 ≤ s → ∀ x y,
      (1 + ((G.dist x y : ℝ) / (s : ℝ) ^ (1 / dw)) ^ κ) * G.heatKernel s x y ≤
        C * G.heatKernel (A * s) x y := by
  obtain ⟨c, C', hc, hC', hexact'⟩ := heatKernel_exact_lower_uniform hdf hdw h3 h4 hε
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
  refine ⟨c₁ / c * (A : ℝ) ^ (df / dw) * (1 + Kc), A, by positivity, hA2, ?_⟩
  intro V _ G hconn hLB hSG s hs x y
  have hexact := hexact' V G c₁ c₂ hLB hSG
  obtain ⟨hup, hlow⟩ := hSG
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

/-- Lemma 4.7 on a fixed graph. -/
theorem heatKernel_dilation (hconn : G.Connected) {ε : ℝ≥0} (hLB : G.DiagLB ε) {df dw : ℝ}
    (hSG : G.SubGaussian df dw) {κ : ℝ} (hκ : 0 ≤ κ) :
    ∃ (C : ℝ) (A : ℕ), 0 ≤ C ∧ 2 ≤ A ∧ ∀ s : ℕ, 1 ≤ s → ∀ x y,
      (1 + ((G.dist x y : ℝ) / (s : ℝ) ^ (1 / dw)) ^ κ) * G.heatKernel s x y ≤
        C * G.heatKernel (A * s) x y := by
  obtain ⟨hdf, hdw, c₁, c₂, c₃, c₄, h1, h2, h3, h4, h⟩ := hSG
  obtain ⟨C, A, hC, hA, H⟩ := heatKernel_dilation_uniform hdf hdw h1 h2 h3 h4 hLB.1 hκ
  exact ⟨C, A, hC, hA, H V G hconn hLB h⟩

/-- Lemma 4.12: under (wBE(κ)),
`‖w_s^{2/q-1} T_{n,s} J‖_{L^q(ν_s)} ≤ 2 n^{1/q} (C n^{1-κ/d_w})^{1-2/q} ‖J‖_{L^q(ν_{ns})}`. -/
theorem bridge_Lq_s_uniform {dw κ : ℝ} (hdw : 2 ≤ dw) (hκ0 : 0 < κ) (hκ : κ < dw) (C₁ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (V : Type) [DecidableEq V] (G : WeightedGraph V),
      G.WeakBEWith dw κ C₁ → ∀ n s : ℕ, 1 ≤ n → 1 ≤ s → ∀ (S : Finset V) (J : V → V → ℝ),
      (∀ a b, J b a = -J a b) → (∀ a b, J a b ≠ 0 → a ∈ S ∧ b ∈ S) → ∀ q : ℝ, 2 ≤ q →
      (∑ u ∈ G.nbhd (n * s) S, ∑ v ∈ G.nbhd (n * s) S,
          |G.bridgeT n s J u v| ^ q * ((1 + ((G.dist u v : ℝ) / (s : ℝ) ^ (1 / dw)) ^ κ) ^ (2 - q) *
            ((G.m u : ℝ) * G.transN s u v))) ^ (1 / q) ≤
        2 * Real.sqrt n ^ (2 / q) * (C * (n : ℝ) ^ (1 - κ / dw)) ^ (1 - 2 / q) *
          (∑ a ∈ S, ∑ b ∈ S, |J a b| ^ q * ((G.m a : ℝ) * G.transN (n * s) a b)) ^ (1 / q) := by
  classical
  obtain ⟨C₀, hC₀0, hC₀'⟩ := bridgeT_wBE_le_uniform hdw hκ0 hκ C₁
  refine ⟨C₀, hC₀0, ?_⟩
  intro V _ G hwBE n s hn hs S J hJa hJ q hq
  have hC₀ := hC₀' V G hwBE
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
    simp only [hA_def, hext_def, dite_eq_right h1, dite_eq_right h2]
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
    rw [dite_eq_left (by simp only [Prod.mk.eta]; exact x.2)]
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
  have hmain := rieszThorin_finite _ _ μ ν hμ hν T (Real.sqrt n) (C₀ * (n : ℝ) ^ (1 - κ / dw))
    (Real.sqrt_nonneg _) (by positivity) hL2 hLinf q hq
    (fun x => J x.1.1 x.1.2)
  have hAJ : A (fun x => J x.1.1 x.1.2) = J := by
    funext a b
    simp only [hA_def, hext_def]
    by_cases h1 : (a, b) ∈ S ×ˢ S
    · have h2 : (b, a) ∈ S ×ˢ S :=
        Finset.mem_product.mpr ⟨(Finset.mem_product.mp h1).2, (Finset.mem_product.mp h1).1⟩
      rw [dite_eq_left h1, dite_eq_left h2, hJa]
      ring
    · have h2 : (b, a) ∉ S ×ˢ S := fun hm =>
        h1 (Finset.mem_product.mpr ⟨(Finset.mem_product.mp hm).2, (Finset.mem_product.mp hm).1⟩)
      have hz : J a b = 0 := by
        by_contra hne
        exact h1 (Finset.mem_product.mpr (hJ a b hne))
      rw [dite_eq_right h1, dite_eq_right h2, hz]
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

/-- Lemma 4.12 for finitely supported data on a fixed graph. -/
theorem bridge_Lq_s {dw κ : ℝ} (hdw : 2 ≤ dw) (hκ0 : 0 < κ) (hκ : κ < dw)
    (hwBE : G.WeakBE dw κ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n s : ℕ, 1 ≤ n → 1 ≤ s → ∀ (S : Finset V) (J : V → V → ℝ),
      (∀ a b, J b a = -J a b) → (∀ a b, J a b ≠ 0 → a ∈ S ∧ b ∈ S) → ∀ q : ℝ, 2 ≤ q →
      (∑ u ∈ G.nbhd (n * s) S, ∑ v ∈ G.nbhd (n * s) S,
          |G.bridgeT n s J u v| ^ q * ((1 + ((G.dist u v : ℝ) / (s : ℝ) ^ (1 / dw)) ^ κ) ^ (2 - q) *
            ((G.m u : ℝ) * G.transN s u v))) ^ (1 / q) ≤
        2 * Real.sqrt n ^ (2 / q) * (C * (n : ℝ) ^ (1 - κ / dw)) ^ (1 - 2 / q) *
          (∑ a ∈ S, ∑ b ∈ S, |J a b| ^ q * ((G.m a : ℝ) * G.transN (n * s) a b)) ^ (1 / q) := by
  obtain ⟨C₁, h⟩ := hwBE
  obtain ⟨C, hC, H⟩ := bridge_Lq_s_uniform hdw hκ0 hκ C₁
  exact ⟨C, hC, H V G h⟩

end BallHeat
end WeightedGraph
end WeakMono
