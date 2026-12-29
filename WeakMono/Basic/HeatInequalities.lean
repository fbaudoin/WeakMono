import WeakMono.Basic.CriticalCutoffs
import WeakMono.Basic.ExponentialIntegrability

/-!
# Functional inequalities for heat kernels

The inequalities of Section 2.2 for heat kernels, and Proposition 7.8 for sets of bounded perimeter.
-/

open scoped ENNReal NNReal
open MeasureTheory

noncomputable section

namespace WeakMono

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

/-! ### Proposition 7.8: bounded perimeters force `α_1^H = d_f/d_w` -/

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
  refine le_trans ?_ (sum_le_tsum A)
  refine Finset.sum_le_sum fun x hx => ?_
  have e1 : ∑' y, (G.transN n x y : ℝ≥0∞) = ∑' y, (if y ∈ A then (G.transN n x y : ℝ≥0∞) else 0) +
      ∑' y, (if y ∈ A then 0 else (G.transN n x y : ℝ≥0∞)) := by
    rw [← tsum_add]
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
        refine tsum_le_tsum fun y => ?_
        by_cases hy : y ∈ A
        · simp [hy]
        · simp [hg, hx, hy]

/-- Proposition 7.8, last assertion: under (LB) and (SG_{d_f,d_w}), if finite sets
`A_j` have unbounded measure and bounded `‖∇_1 1_{A_j}‖_1` (`= 2 Per(A_j)`), then `d_f/d_w` is
admissible at `p = 1` and every admissible `α ≥ 0` satisfies `α ≥ d_f/d_w`. The equalities for
both critical exponents are in `critical_one_of_bounded_perimeter`. -/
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
  push Not at hlt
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

/-- Discrete `L¹` Sobolev inequality from Theorems B and the Sobolev principle: under (LB),
(SG_{d_f,d_w}) and edge smoothing with `θ = κ/d_w` (e.g. (wBE(κ))), if `d_w - κ < d_f` then
`‖f‖_{d_f/(d_f - d_w + κ)} ≤ C ‖∇_1 f‖_1` for `f ∈ ℓ¹`. -/
theorem sobolev_heat [Countable V] {ε : ℝ≥0} (hLB : G.DiagLB ε) {df dw κ : ℝ}
    (hSG : G.SubGaussian df dw) (hκ0 : 0 < κ) (hκ : κ < dw) (hES : G.EdgeSmoothing (κ / dw))
    (hdim : dw - κ < df) :
    ∃ C : ℝ≥0, ∀ f : V → ℝ, MemEllp G.m 1 f →
      ellpNorm G.m (df / (df - dw + κ)) f ≤ C * G.gradNorm 1 f := by
  have hdw : 2 ≤ dw := hSG.2.1
  have hdw0 : 0 < dw := by linarith
  obtain ⟨m₀, hm₀, hmle⟩ := G.mass_lower_of_SG hLB hSG
  obtain ⟨c₁, hc₁, hU⟩ := G.heatK_ultra hSG
  have hP := G.thmB_propP hdw hκ0 hκ hES le_rfl one_le_two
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

/-- Theorem 2.6 (θ = 1) for heat kernels: under (LB), (SG_{d_f,d_w}) and `P(p,α)`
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

/-- Sobolev inequality from Theorem A: under (LB) and (SG_{d_f,d_w}) with `d_f > d_w`,
for `1 ≤ p ≤ 2`, `‖f‖_q ≤ C ‖∇_p f‖_p` with `1/q = 1/p - d_w/(p d_f)` (finitely supported `f`). -/
theorem sobolev_heat_thmA {ε : ℝ≥0} (hLB : G.DiagLB ε) {df dw : ℝ} (hSG : G.SubGaussian df dw)
    (hdim : dw < df) {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    ∃ C : ℝ≥0, ∀ f : V → ℝ, MemEllp G.m p f →
      ellpNorm G.m (p * (df / dw) / (df / dw - 1)) f ≤ C * G.gradNorm p f := by
  have hp0 : 0 < p := by linarith
  have hdw0 : 0 < dw := by linarith [hSG.2.1]
  have hP : PropP G.m G.heatK p (1 / p) :=
    G.thmA_propP hp1 (by rw [min_eq_left hp2])
  have hpα : p * (1 / p) < df / dw := by
    rw [mul_one_div_cancel hp0.ne', one_lt_div hdw0]
    exact hdim
  obtain ⟨C, hC⟩ := G.sobolev_heat_p hLB hSG hp1 (one_div_pos.mpr hp0) hpα hP
  refine ⟨C, fun f hf => ?_⟩
  have h := hC f hf
  rwa [mul_one_div_cancel hp0.ne'] at h

/-- Theorem 2.6 for heat kernels (`δ = d_f/d_w`, `0 < θ < 1`, finitely supported `f`):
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

/-- Critical Gagliardo–Nirenberg inequality for heat kernels (`eq:abstract-critical-GN`,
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

/-- Critical heat-kernel Gagliardo–Nirenberg inequality on `ℓ^p`. -/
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

/-- Theorem 2.6 for heat kernels, supercritical case `pα > d_f/d_w`, finite `a > b`,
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

/-- `eq:abstract-GN-WM` (θ = 1) for heat kernels: under (LB), (SG_{d_f,d_w}) and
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

/-- Corollary 8.2, `eq:strongly-recurrent-L1-Sobolev`: under (LB),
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
  have hP := G.thmB_propP hdw (by linarith : 0 < dw - df) (by linarith) hES le_rfl one_le_two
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

/-- The same under the hypotheses of Theorem C (local Poisson estimate and temporal
regularity). -/
theorem linfty_sobolev_thmC [Countable V] {ε : ℝ≥0} (hLB : G.DiagLB ε) {df dw : ℝ}
    (hSG : G.SubGaussian df dw) (hdfw : df < dw) (hP : G.LocalPoissonEst dw df)
    (hT : G.TemporalReg) :
    ∃ C : ℝ≥0, ∀ f : V → ℝ, MemEllp G.m 1 f → ∀ x,
      ENNReal.ofReal |f x| ≤ C * G.gradNorm 1 f := by
  have hdw0 : 0 < dw := by linarith [hSG.2.1]
  exact G.linfty_sobolev_heat hLB hSG hdfw
    (WeakBE.edgeSmoothing G hdw0 (G.wBE_of_poisson hdw0 (by linarith) hP hT))

/-- Corollary 8.2, `eq:strongly-recurrent-infinity-GN` (finitely
supported `f`): under (LB), (SG_{d_f,d_w}) with `d_f < d_w`, edge smoothing with
`θ = (d_w - d_f)/d_w`, for `1 < p ≤ 2`,
`‖f‖_∞ ≤ C ‖∇_p f‖_p^{d_f/(d_f+(p-1)κ)} ‖f‖_p^{(p-1)κ/(d_f+(p-1)κ)}`, `κ = d_w - d_f`. -/
theorem linfty_gn_heat {ε : ℝ≥0} (hLB : G.DiagLB ε) {df dw : ℝ} (hSG : G.SubGaussian df dw)
    (hdfw : df < dw) (hES : G.EdgeSmoothing ((dw - df) / dw)) 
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
  have hP := G.thmB_propP hdw (by linarith : 0 < dw - df) (by linarith) hES hp1.le hp2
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

/-- Corollary 8.2, `eq:strongly-recurrent-Nash` (finitely supported
`f`): `‖f‖_p ≤ C ‖∇_p f‖_p^{η_p} ‖f‖_1^{1-η_p}`, `η_p = (p-1)d_f/(p d_f + (p-1)κ)`,
`κ = d_w - d_f`, `1 < p ≤ 2`, same hypotheses as `linfty_gn_heat`. -/
theorem nash_heat_sr {ε : ℝ≥0} (hLB : G.DiagLB ε) {df dw : ℝ} (hSG : G.SubGaussian df dw)
    (hdfw : df < dw) (hES : G.EdgeSmoothing ((dw - df) / dw)) 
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
  have hP := G.thmB_propP hdw (by linarith : 0 < dw - df) (by linarith) hES hp1.le hp2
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

/-- Corollary 8.2, `eq:strongly-recurrent-supported`, `1 < p ≤ 2`:
`‖f‖_p ≤ C m(Ω)^{(d_f + (p-1)κ)/(p d_f)} ‖∇_p f‖_p` for `supp f ⊆ Ω` (finite). -/
theorem supported_heat_sr {ε : ℝ≥0} (hLB : G.DiagLB ε) {df dw : ℝ} (hSG : G.SubGaussian df dw)
    (hdfw : df < dw) (hES : G.EdgeSmoothing ((dw - df) / dw)) 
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
  have hP := G.thmB_propP hdw (by linarith : 0 < dw - df) (by linarith) hES hp1.le hp2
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

omit [DecidableEq V] in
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
  exact ENNReal.toReal_mono hfin (sum_le_tsum S')

/-- `eq:strongly-recurrent-infinity-GN` on `ℓ^p` (extension of `linfty_gn_heat` from finitely
supported functions by truncation): `‖f‖_∞ ≤ C ‖∇_p f‖_p^θ ‖f‖_p^{1-θ}`,
`θ = d_f/(d_f + (p-1)κ)`, `κ = d_w - d_f`. -/
theorem linfty_gn_heat_ellp {ε : ℝ≥0} (hLB : G.DiagLB ε) {df dw : ℝ}
    (hSG : G.SubGaussian df dw) (hdfw : df < dw) (hES : G.EdgeSmoothing ((dw - df) / dw))
    {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : V → ℝ, MemEllp G.m p f → ∀ x,
      |f x| ≤ C * (G.gradNorm p f).toReal ^ (df / (df + (p - 1) * (dw - df))) *
        (ellpNorm G.m p f).toReal ^ (1 - df / (df + (p - 1) * (dw - df))) := by
  obtain ⟨C, hC0, hC⟩ := G.linfty_gn_heat hLB hSG hdfw hES hp1 hp2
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
    (hdfw : df < dw) (hES : G.EdgeSmoothing ((dw - df) / dw)) 
    {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : V → ℝ, MemEllp G.m p f → MemEllp G.m 1 f →
      (ellpNorm G.m p f).toReal ≤
        C * (G.gradNorm p f).toReal ^ ((p - 1) * df / (p * df + (p - 1) * (dw - df))) *
          (ellpNorm G.m 1 f).toReal ^ (1 - (p - 1) * df / (p * df + (p - 1) * (dw - df))) := by
  obtain ⟨C, hC0, hC⟩ := G.nash_heat_sr hLB hSG hdfw hES hp1 hp2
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
      by rw [tsum_eq_iSup_sum]; exact iSup_le hfinite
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

/-- The corresponding isoperimetric inequality: `m(A)^{(d_f - d_w + κ)/d_f} ≤ C ‖∇_1 1_A‖_1`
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
  have hP := G.thmB_propP hdw hκ0 hκ hES le_rfl one_le_two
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
    exact (tsum_prod
      (f := fun x y => (G.c x y : ℝ≥0∞) * ENNReal.ofReal |u x - u y| ^ q)).symm
  have hXY : ∀ z : V × V, (G.c z.1 z.2 : ℝ≥0∞) * ENNReal.ofReal |u z.1 - u z.2| ^ p =
      X z * Y z := by
    intro z
    by_cases hz : z.1 ∈ S ∨ z.2 ∈ S
    · simp only [hX, hY, hind, ite_eq_left hz, mul_one]
      rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (one_div_pos.mpr hP0).le
        (one_div_pos.mpr hQ0).le, show 1 / P + 1 / Q = 1 by rw [one_div, one_div]; exact hPQ,
        ENNReal.rpow_one]
    · have h1 : u z.1 = 0 := by
        by_contra h
        exact hz (Or.inl (hS _ h))
      have h2 : u z.2 = 0 := by
        by_contra h
        exact hz (Or.inr (hS _ h))
      simp [hX, hY, hind, hz, h1, h2, ENNReal.zero_rpow_of_pos hp0]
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
    rw [tsum_prod (f := fun x y => (G.c x y : ℝ≥0∞) * (if x ∈ S then 1 else 0))]
    simp_rw [ENNReal.tsum_mul_right, ← G.m_eq_tsum]
    rw [tsum_eq_sum (s := S) (fun x hx => by simp [hx])]
    exact Finset.sum_congr rfl fun x hx => by simp [hx]
  have hside2 : ∑' z : V × V, (G.c z.1 z.2 : ℝ≥0∞) * (if z.2 ∈ S then 1 else 0) =
      ∑ x ∈ S, (G.m x : ℝ≥0∞) := by
    rw [tsum_prod (f := fun x y => (G.c x y : ℝ≥0∞) * (if y ∈ S then 1 else 0)),
      tsum_comm]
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
          rw [tsum_add, hside1, hside2]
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

/-- Lower bound `α_p^H ≥ 1/2` for `1 ≤ p ≤ 2` in `eq:critical-heat-bounds`. -/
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

end WeightedGraph
end WeakMono
