import WeakMono.Basic.BallKernels

/-!
# Tensor powers

Propositions 7.9 and 8.6 for `N` factors, and the product inequalities of Corollary 8.7.
-/

open scoped ENNReal NNReal
open MeasureTheory

noncomputable section

namespace WeakMono

namespace WeightedGraph

/-! ### `N`-fold tensor powers (Proposition 8.6, Proposition 7.9,
Corollary 8.7 for every `N ≥ 1`)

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

omit [DecidableEq V] in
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

/-- Controlled weights for `G^{⊗(n+1)}`: `π ≥ min(ε₀, ε_L)^{n+1}` across edges. -/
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

/-- Proposition 8.6 for `N = n + 1` factors: `G^{⊗N}` is connected, has controlled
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

/-- Proposition 7.9, heat functionals, `N = n + 1` factors: under (LB) and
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
  simp only [Set.mem_ofPred_eq, G.propP_tpow_iff hG hLG hdf hV hp n]

/-- Proposition 7.9, ball functionals, `N = n + 1` factors. -/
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
    (G.tpow n).critB p = G.critB p :=
  (G.tpow n).critB_congr fun _ _ => G.ballAdmissible_tpow_iff hG hLG hdf hV hp n

end TensorPow

section TensorPowIneq

/-- Nash inequality from (wBE(κ)) (Theorem B + Corollary 2.7 (ii)): under
(LB), (SG_{D,d_w}) and (wBE(κ)), `0 < κ < d_w`, for `1 < p ≤ 2` and `f ∈ ℓ¹`,
`‖f‖_p ≤ C ‖∇_p f‖_p^η ‖f‖_1^{1-η}` with `η = (p-1)D/((p-1)D + d_w + (p-2)κ)`. -/
theorem nash_heat_wBE {V : Type} [DecidableEq V] (G : WeightedGraph V) (hconn : G.Connected)
    {ε : ℝ≥0} (hLB : G.DiagLB ε) {D dw κ : ℝ} (hSG : G.SubGaussian D dw) (hκ0 : 0 < κ)
    (hκ : κ < dw) (hwBE : G.WeakBE dw κ) {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : V → ℝ, MemEllp G.m 1 f →
      ellpNorm G.m p f ≤ C * G.gradNorm p f ^ ((p - 1) * D / ((p - 1) * D + dw + (p - 2) * κ)) *
        ellpNorm G.m 1 f ^ (1 - (p - 1) * D / ((p - 1) * D + dw + (p - 2) * κ)) := by
  have hdw : 2 ≤ dw := hSG.2.1
  have hdw0 : 0 < dw := by linarith
  have hp0 : 0 < p := by linarith
  have hD : 0 < D := hSG.1
  have hW := G.heat_weakMonotone_beta hconn hLB hSG hdw hκ0 hκ hwBE hp1.le hp2
  have hpβ : p * beta p κ dw = (dw + (p - 2) * κ) / dw := by
    unfold beta
    field_simp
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
    ring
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

/-- `eq:strongly-recurrent-product-Sobolev` for `N = n + 1` factors:
`‖F‖_{q_{p,N}} ≤ C ‖∇_p^{(N)} F‖_p`, `q_{p,N} = pNd_f/((N-1)d_f - (p-1)κ)`, `κ = d_w - d_f`,
whenever `(N-1)d_f > (p-1)κ`. -/
theorem sobolev_tpow (hG : G.Connected) {ε ε₀ : ℝ≥0} (hLG : G.DiagLB ε) (hEG : G.EdgeLB ε₀)
    {df dw : ℝ} (hSG : G.SubGaussian df dw) (hdfw : df < dw) (hw : G.WeakBE dw (dw - df))
    {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (n : ℕ)
    (hdim : (p - 1) * (dw - df) < n * df) :
    ∃ C : ℝ≥0, ∀ F : TPow V n → ℝ, MemEllp (G.tpow n).m p F →
      ellpNorm (G.tpow n).m (p * ((n + 1) * df) / (n * df - (p - 1) * (dw - df))) F ≤
        C * (G.tpow n).gradNorm p F := by
  obtain ⟨hc, hLB, -, -, hSG', hw'⟩ :=
    G.tpow_product hG hLG hEG hSG (by linarith : (0 : ℝ) ≤ dw - df) hw n
  have hdf : 0 < df := hSG.1
  have h := sobolev_heat_wBE (G.tpow n) hc hLB hSG' (by linarith) (by linarith) hw' hp1 hp2
    (by nlinarith)
  have e : ((n : ℝ) + 1) * df - dw - (p - 2) * (dw - df) = n * df - (p - 1) * (dw - df) := by ring
  rw [e] at h
  exact h

/-- `eq:product-set-isoperimetry` for `N = n + 1 ≥ 2` factors:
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

/-- `eq:product-p-Nash` for `N = n + 1` factors: for `1 < p ≤ 2` and `F ∈ ℓ¹`,
`‖F‖_p ≤ C ‖∇_p^{(N)} F‖_p^{η} ‖F‖_1^{1-η}`, `η = (p-1)Nd_f/((p-1)Nd_f + d_f + (p-1)κ)`,
`κ = d_w - d_f`. -/
theorem nash_tpow (hG : G.Connected) {ε ε₀ : ℝ≥0} (hLG : G.DiagLB ε) (hEG : G.EdgeLB ε₀)
    {df dw : ℝ} (hSG : G.SubGaussian df dw) (hdfw : df < dw) (hw : G.WeakBE dw (dw - df))
    {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (n : ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ F : TPow V n → ℝ, MemEllp (G.tpow n).m 1 F →
      ellpNorm (G.tpow n).m p F ≤
        C * (G.tpow n).gradNorm p F ^ ((p - 1) * ((n + 1) * df) /
            ((p - 1) * ((n + 1) * df) + df + (p - 1) * (dw - df))) *
          ellpNorm (G.tpow n).m 1 F ^ (1 - (p - 1) * ((n + 1) * df) /
            ((p - 1) * ((n + 1) * df) + df + (p - 1) * (dw - df))) := by
  obtain ⟨hc, hLB, -, -, hSG', hw'⟩ :=
    G.tpow_product hG hLG hEG hSG (by linarith : (0 : ℝ) ≤ dw - df) hw n
  have hdf : 0 < df := hSG.1
  have h := nash_heat_wBE (G.tpow n) hc hLB hSG' (by linarith) (by linarith) hw' hp1 hp2
  have e : (p - 1) * (((n : ℝ) + 1) * df) + dw + (p - 2) * (dw - df) =
      (p - 1) * (((n : ℝ) + 1) * df) + df + (p - 1) * (dw - df) := by ring
  rw [e] at h
  exact h

end TensorPowIneq

end WeightedGraph

end WeakMono
