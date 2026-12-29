import WeakMono.Basic.BallAverages

/-!
# Comparison of ball averages with heat kernels

Proposition 3.7 and Theorem 6.3 of the paper. The volume and heat kernel bounds are also stated
with constants chosen before the graph.
-/

open scoped ENNReal NNReal
open MeasureTheory

noncomputable section

namespace WeakMono

namespace WeightedGraph

variable {V : Type} (G : WeightedGraph V)

/-! ## Section 6.2: comparison with heat kernel functionals under (LB) and (SG) -/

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

omit [DecidableEq V] in
theorem dist_le_jIdx {R : ℝ} (hR : 0 < R) (x y : V) :
    (G.dist x y : ℝ) ≤ 2 ^ (G.jIdx R x y) * R := by
  unfold jIdx
  rw [dite_eq_left hR]
  exact Nat.find_spec (exists_two_pow_ge _ R hR)

omit [DecidableEq V] in
theorem lt_dist_of_jIdx {R : ℝ} (hR : 0 < R) (x y : V) (hj : 1 ≤ G.jIdx R x y) :
    2 ^ (G.jIdx R x y - 1) * R < G.dist x y := by
  unfold jIdx at hj ⊢
  rw [dite_eq_left hR] at hj ⊢
  have := Nat.find_min (exists_two_pow_ge (G.dist x y : ℝ) R hR)
    (by omega : Nat.find (exists_two_pow_ge (G.dist x y : ℝ) R hR) - 1 <
      Nat.find (exists_two_pow_ge (G.dist x y : ℝ) R hR))
  push Not at this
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
theorem NH_rpow_le_annuli {df dw c₁ c₂ c₃ c₄ : ℝ} (hdw : 2 ≤ dw) (h1 : 0 < c₁) (h2 : 0 < c₂)
    (hSG : G.SubGaussianWith df dw c₁ c₂ c₃ c₄) :
    ∀ n : ℕ, 1 ≤ n → ∀ (p : ℝ), 0 < p → ∀ f : V → ℝ,
      G.NH p n f ^ p ≤ ENNReal.ofReal (c₁ * ((n : ℝ) ^ (1 / dw)) ^ (-df)) *
        ∑' j : ℕ, ENNReal.ofReal (if j = 0 then 1 else
          Real.exp (-c₂ * ((2 : ℝ) ^ (j - 1)) ^ (dw / (dw - 1)))) *
            G.Xfun p (2 ^ j * (n : ℝ) ^ (1 / dw)) f := by
  obtain ⟨hup, hlow⟩ := hSG
  intro n hn p hp f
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
              tsum_congr fun x => tsum_comm
          _ = _ := tsum_comm
    _ = A * ∑' j : ℕ, ENNReal.ofReal (b j) * ∑' x, ∑' y,
          (if G.jIdx R x y = j then F x y else 0) := by
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun j => ?_
        rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun x => ?_
        rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun y => ?_
        by_cases h : j = G.jIdx R x y
        · rw [ite_eq_left h, ite_eq_left h.symm]
        · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
          simp
    _ ≤ A * ∑' j : ℕ, ENNReal.ofReal (b j) * G.Xfun p (2 ^ j * R) f := by
        refine mul_le_mul_of_nonneg_left (tsum_le_tsum fun j =>
          mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
        unfold Xfun
        refine tsum_le_tsum fun x => tsum_le_tsum fun y => ?_
        by_cases h1 : G.jIdx R x y = j
        · have hd : (G.dist x y : ℝ) ≤ 2 ^ j * R := h1 ▸ G.dist_le_jIdx hR x y
          rw [ite_eq_left h1, ite_eq_left hd]
        · rw [ite_eq_right h1]
          positivity

/-- `p_{2n}(x,y) ≥ c n^{-d_f/d_w}` for `d(x,y) ≤ n^{1/d_w}` (`eq:exact-HK-lower`), with one
constant for all graphs with the same constants in (LB) and in the lower sub-Gaussian bound. -/
theorem heatKernel_two_mul_ge_uniform {df dw c₃ c₄ : ℝ} (hdf : 0 < df) (hdw : 2 ≤ dw)
    (h3 : 0 < c₃) (h4 : 0 < c₄) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ c₅ : ℝ, 0 < c₅ ∧ ∀ (V : Type) [DecidableEq V] (G : WeightedGraph V) (c₁ c₂ : ℝ),
      G.DiagLB ε → G.SubGaussianWith df dw c₁ c₂ c₃ c₄ →
      ∀ n : ℕ, 1 ≤ n → ∀ x y, (G.dist x y : ℝ) ≤ (n : ℝ) ^ (1 / dw) →
        c₅ * ((n : ℝ) ^ (1 / dw)) ^ (-df) ≤ (G.heatKernel (2 * n) x y : ℝ) := by
  have hε0 : (0 : ℝ) < ε := by exact_mod_cast hε
  refine ⟨ε / (1 + ε) * c₃ * Real.exp (-c₄) * 2 ^ (-(df / dw)), by positivity, ?_⟩
  intro V _ G c₁ c₂ ⟨_, hεx⟩ ⟨_, hlow⟩ n hn x y hxy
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

/-- `p_{2n}(x,y) ≥ c n^{-d_f/d_w}` for `d(x,y) ≤ n^{1/d_w}` on a fixed graph. -/
theorem heatKernel_two_mul_ge {ε : ℝ≥0} (hLB : G.DiagLB ε) {df dw : ℝ}
    (hSG : G.SubGaussian df dw) :
    ∃ c₅ : ℝ, 0 < c₅ ∧ ∀ n : ℕ, 1 ≤ n → ∀ x y, (G.dist x y : ℝ) ≤ (n : ℝ) ^ (1 / dw) →
      c₅ * ((n : ℝ) ^ (1 / dw)) ^ (-df) ≤ (G.heatKernel (2 * n) x y : ℝ) := by
  obtain ⟨hdf, hdw, c₁, c₂, c₃, c₄, -, -, h3, h4, h⟩ := hSG
  obtain ⟨c, hc, H⟩ := heatKernel_two_mul_ge_uniform hdf hdw h3 h4 hLB.1
  exact ⟨c, hc, H V G c₁ c₂ hLB h⟩

theorem Xfun_le_NH_two_mul_uniform {df dw c₃ c₄ : ℝ} (hdf : 0 < df) (hdw : 2 ≤ dw)
    (h3 : 0 < c₃) (h4 : 0 < c₄) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ c₅ : ℝ, 0 < c₅ ∧ ∀ (V : Type) [DecidableEq V] (G : WeightedGraph V) (c₁ c₂ : ℝ),
      G.DiagLB ε → G.SubGaussianWith df dw c₁ c₂ c₃ c₄ → ∀ n : ℕ, 1 ≤ n → ∀ (p : ℝ), 0 < p → ∀ f : V → ℝ,
      G.Xfun p ((n : ℝ) ^ (1 / dw)) f ≤
        ENNReal.ofReal ((c₅ * ((n : ℝ) ^ (1 / dw)) ^ (-df))⁻¹) * G.NH p (2 * n) f ^ p := by
  obtain ⟨c₅, hc₅, hlow'⟩ := heatKernel_two_mul_ge_uniform hdf hdw h3 h4 hε
  refine ⟨c₅, hc₅, ?_⟩
  intro V _ G c₁ c₂ hLB hSG n hn p hp f
  have hlow := hlow' V G c₁ c₂ hLB hSG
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

/-- The preceding comparison on a fixed graph. -/
theorem Xfun_le_NH_two_mul {ε : ℝ≥0} (hLB : G.DiagLB ε) {df dw : ℝ}
    (hSG : G.SubGaussian df dw) :
    ∃ c₅ : ℝ, 0 < c₅ ∧ ∀ n : ℕ, 1 ≤ n → ∀ (p : ℝ), 0 < p → ∀ f : V → ℝ,
      G.Xfun p ((n : ℝ) ^ (1 / dw)) f ≤
        ENNReal.ofReal ((c₅ * ((n : ℝ) ^ (1 / dw)) ^ (-df))⁻¹) * G.NH p (2 * n) f ^ p := by
  obtain ⟨hdf, hdw, c₁, c₂, c₃, c₄, -, -, h3, h4, h⟩ := hSG
  obtain ⟨c, hc, H⟩ := Xfun_le_NH_two_mul_uniform hdf hdw h3 h4 hLB.1
  exact ⟨c, hc, H V G c₁ c₂ hLB h⟩

theorem rpow_root_le {p : ℝ} (hp : 0 < p) {A B : ℝ≥0∞} {K : ℝ} (hK : 0 ≤ K)
    (h : A ^ p ≤ ENNReal.ofReal K * B ^ p) : A ≤ ENNReal.ofReal (K ^ (1 / p)) * B := by
  rw [← ENNReal.rpow_le_rpow_iff hp, ENNReal.mul_rpow_of_nonneg _ _ hp.le,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) hp.le, ← Real.rpow_mul hK,
    one_div_mul_cancel hp.ne', Real.rpow_one]
  exact h

/-- Proposition 3.7, mass bound (`eq:uniform-atom-lower-bound`), with a bound that depends
only on the constants in (LB) and in the upper sub-Gaussian estimate. -/
theorem mass_lower_uniform {df dw c₁ : ℝ} (hdw : 2 ≤ dw) (h1 : 0 < c₁) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ m₀ : ℝ≥0, 0 < m₀ ∧ ∀ (V : Type) [DecidableEq V] (G : WeightedGraph V) (c₂ c₃ c₄ : ℝ),
      G.DiagLB ε → G.SubGaussianWith df dw c₁ c₂ c₃ c₄ → ∀ x, m₀ ≤ G.m x := by
  have hε0 : (0 : ℝ) < ε := by exact_mod_cast hε
  refine ⟨(ε / c₁ : ℝ).toNNReal, by simpa using div_pos hε0 h1, ?_⟩
  intro V _ G c₂ c₃ c₄ ⟨_, hεx⟩ ⟨hup, _⟩ x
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

/-- Proposition 3.7, mass bound on a fixed graph: (LB) + (SG) ⇒ `inf m > 0`. -/
theorem mass_lower_of_SG {ε : ℝ≥0} (hLB : G.DiagLB ε) {df dw : ℝ}
    (hSG : G.SubGaussian df dw) : ∃ m₀ : ℝ≥0, 0 < m₀ ∧ ∀ x, m₀ ≤ G.m x := by
  obtain ⟨_, hdw, c₁, c₂, c₃, c₄, h1, -, -, -, h⟩ := hSG
  obtain ⟨m₀, hm₀, H⟩ := mass_lower_uniform (df := df) hdw h1 hLB.1
  exact ⟨m₀, hm₀, H V G c₂ c₃ c₄ hLB h⟩

/-- Proposition 3.7, upper bound `V(x,r) ≤ C r^{d_f}`, where `C` depends only on the
exponents and on the constants in the lower sub-Gaussian estimate. -/
theorem vol_upper_uniform {df dw c₃ c₄ : ℝ} (hdf : 0 < df) (hdw : 2 ≤ dw) (h3 : 0 < c₃)
    (h4 : 0 < c₄) :
    ∃ CV : ℝ≥0, ∀ (V : Type) [DecidableEq V] (G : WeightedGraph V) (c₁ c₂ : ℝ),
      G.SubGaussianWith df dw c₁ c₂ c₃ c₄ →
      ∀ x (r : ℝ), 1 ≤ r → G.Vol x r ≤ (CV : ℝ≥0∞) * ENNReal.ofReal (r ^ df) := by
  have hdw0 : 0 < dw := by linarith
  set CVr : ℝ := 2 * 2 ^ (df / dw) * Real.exp c₄ / c₃ with hCVr
  refine ⟨CVr.toNNReal, ?_⟩
  intro V _ G c₁ c₂ ⟨_, hlow⟩ x r hr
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
          rw [tsum_add, G.tsum_transN, G.tsum_transN]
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

/-- Proposition 3.7, upper bound on a fixed graph: (SG) ⇒ `V(x,r) ≤ C r^{d_f}`. -/
theorem vol_upper_of_SG {df dw : ℝ} (hSG : G.SubGaussian df dw) :
    ∃ CV : ℝ≥0, ∀ x (r : ℝ), 1 ≤ r → G.Vol x r ≤ (CV : ℝ≥0∞) * ENNReal.ofReal (r ^ df) := by
  obtain ⟨hdf, hdw, c₁, c₂, c₃, c₄, -, -, h3, h4, h⟩ := hSG
  obtain ⟨CV, H⟩ := vol_upper_uniform hdf hdw h3 h4
  exact ⟨CV, H V G c₁ c₂ h⟩

omit [DecidableEq V] in
theorem jIdx_eq_zero {R : ℝ} (hR : 0 < R) {x y : V} (h : (G.dist x y : ℝ) ≤ R) :
    G.jIdx R x y = 0 := by
  by_contra hne
  have := G.lt_dist_of_jIdx hR x y (Nat.one_le_iff_ne_zero.mpr hne)
  have h2 : R ≤ 2 ^ (G.jIdx R x y - 1) * R :=
    le_mul_of_one_le_left hR.le (one_le_pow₀ (by norm_num))
  linarith

/-- Proposition 3.7, lower bound `V(x,r) ≥ c r^{d_f}`, where `c` depends only on the
exponents and on the constants in (LB) and (SG). -/
theorem vol_lower_uniform {df dw c₁ c₂ c₃ c₄ : ℝ} (hdf : 0 < df) (hdw : 2 ≤ dw) (h1 : 0 < c₁)
    (h2 : 0 < c₂) (h3 : 0 < c₃) (h4 : 0 < c₄) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ cV : ℝ≥0, 0 < cV ∧ ∀ (V : Type) [DecidableEq V] (G : WeightedGraph V),
      G.DiagLB ε → G.SubGaussianWith df dw c₁ c₂ c₃ c₄ →
      ∀ x (r : ℝ), 1 ≤ r → (cV : ℝ≥0∞) * ENNReal.ofReal (r ^ df) ≤ G.Vol x r := by
  obtain ⟨m₀, hm₀, hmle'⟩ := mass_lower_uniform (df := df) hdw h1 hε
  obtain ⟨CV, hCV'⟩ := vol_upper_uniform hdf hdw h3 h4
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
  refine ⟨cr.toNNReal, by simpa using hcr0, ?_⟩
  intro V _ G hLB hSG x r hr
  have hmle := hmle' V G c₂ c₃ c₄ hLB hSG
  have hCV := hCV' V G c₁ c₂ hSG
  obtain ⟨hup, hlow⟩ := hSG
  have hr0 : 0 < r := by linarith
  have hcrE : (cr.toNNReal : ℝ≥0∞) * ENNReal.ofReal (r ^ df) = ENNReal.ofReal (cr * r ^ df) := by
    rw [ENNReal.ofReal_mul hcr0.le]
    rfl
  rw [hcrE]
  rcases lt_or_ge r (2 * K) with hrK | hrK
  · have hx : (G.m x : ℝ≥0∞) ≤ G.Vol x r := by
      rw [G.Vol_eq_tsum]
      refine le_trans (le_of_eq ?_) (le_tsum _ x)
      rw [ite_eq_left (by rw [dist_self']; push_cast; linarith)]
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
        rw [← tsum_comm]
        refine tsum_congr fun y => ?_
        by_cases hy : r < (G.dist x y : ℝ)
        · rw [ite_eq_left hy]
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
            · rw [ite_eq_left (by omega), ite_eq_left hj]
            · rw [ite_eq_right (by omega), ite_eq_right hj]
          simp_rw [e]
          exact (tsum_ite_eq (G.jIdx r x y - 1) (fun _ => (G.transN n x y : ℝ≥0∞))).symm
        · rw [ite_eq_right hy]
          have h0 := G.jIdx_eq_zero hr0 (le_of_not_gt hy)
          symm
          exact tsum_eq_zero_iff.mpr fun j => by rw [ite_eq_right (by omega)]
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
                rw [ite_eq_left hj, ite_eq_left hd1]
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
              · rw [ite_eq_right hj]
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
            · rw [ite_eq_left h, ite_eq_right (not_lt.mpr h), add_zero]
            · rw [ite_eq_right h, ite_eq_left (lt_of_not_ge h), zero_add]
        _ ≤ _ := by
            rw [tsum_add]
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

/-- Proposition 3.7, lower bound on a fixed graph: (LB) + (SG) ⇒ `V(x,r) ≥ c r^{d_f}`. -/
theorem vol_lower_of_SG {ε : ℝ≥0} (hLB : G.DiagLB ε) {df dw : ℝ}
    (hSG : G.SubGaussian df dw) :
    ∃ cV : ℝ≥0, 0 < cV ∧ ∀ x (r : ℝ), 1 ≤ r →
      (cV : ℝ≥0∞) * ENNReal.ofReal (r ^ df) ≤ G.Vol x r := by
  obtain ⟨hdf, hdw, c₁, c₂, c₃, c₄, h1, h2, h3, h4, h⟩ := hSG
  obtain ⟨cV, hcV, H⟩ := vol_lower_uniform hdf hdw h1 h2 h3 h4 hLB.1
  exact ⟨cV, hcV, H V G hLB h⟩

/-- Sub-Gaussian tail: `∑_{d(x,y) > r} π_n(x,y) ≤ D/K` when `K n^{1/d_w} ≤ r ≤ 2K n^{1/d_w}`
(extracted from the proof of Proposition 3.7). -/
theorem tail_uniform {df dw c₁ c₂ c₃ c₄ : ℝ} (hdf : 0 < df) (hdw : 2 ≤ dw) (h1 : 0 < c₁)
    (h2 : 0 < c₂) (h3 : 0 < c₃) (h4 : 0 < c₄) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (V : Type) [DecidableEq V] (G : WeightedGraph V),
      G.SubGaussianWith df dw c₁ c₂ c₃ c₄ → ∀ K : ℝ, 1 ≤ K → ∀ n : ℕ, 1 ≤ n → ∀ r : ℝ, 1 ≤ r →
      K * (n : ℝ) ^ (1 / dw) ≤ r → r ≤ 2 * K * (n : ℝ) ^ (1 / dw) → ∀ x,
        ∑' y, (if r < (G.dist x y : ℝ) then (G.transN n x y : ℝ≥0∞) else 0) ≤
          ENNReal.ofReal (D / K) := by
  obtain ⟨CV, hCV'⟩ := vol_upper_uniform hdf hdw h3 h4
  have hdw0 : 0 < dw := by linarith
  set θ := dw / (dw - 1) with hθ
  have hθ1 : 1 ≤ θ := by rw [hθ, le_div_iff₀ (by linarith)]; linarith
  set Kd := ⌈df⌉₊ + 1 with hKd
  set D : ℝ := c₁ * CV * 2 ^ df * ((Kd.factorial : ℝ) * 2 ^ Kd / c₂ ^ Kd) with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨D, hD0, ?_⟩
  intro V _ G hSG K hK1 n hn1 r hr hKr hr2K x
  have hCV := hCV' V G c₁ c₂ hSG
  obtain ⟨hup, hlow⟩ := hSG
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
    rw [← tsum_comm]
    refine tsum_congr fun y => ?_
    by_cases hy : r < (G.dist x y : ℝ)
    · rw [ite_eq_left hy]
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
        · rw [ite_eq_left (by omega), ite_eq_left hj]
        · rw [ite_eq_right (by omega), ite_eq_right hj]
      simp_rw [e]
      exact (tsum_ite_eq (G.jIdx r x y - 1) (fun _ => (G.transN n x y : ℝ≥0∞))).symm
    · rw [ite_eq_right hy]
      have h0 := G.jIdx_eq_zero hr0 (le_of_not_gt hy)
      symm
      exact tsum_eq_zero_iff.mpr fun j => by rw [ite_eq_right (by omega)]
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
            rw [ite_eq_left hj, ite_eq_left hd1]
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
          · rw [ite_eq_right hj]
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

/-- Proposition 3.7: (LB) + (SG) ⇒ (V_{d_f}). -/
theorem volGrowth_of_SG {ε : ℝ≥0} (hLB : G.DiagLB ε) {df dw : ℝ}
    (hSG : G.SubGaussian df dw) : G.VolGrowth df := by
  obtain ⟨cV, hcV, hlow⟩ := G.vol_lower_of_SG hLB hSG
  obtain ⟨CV, hup⟩ := G.vol_upper_of_SG hSG
  exact ⟨cV, CV, hcV, fun x r hr => ⟨hlow x r hr, hup x r hr⟩⟩

/-- Theorem 6.3, first part: `𝒩^H_{p,n} ≃ ℬ_{p,n^{1/d_w}}` under (LB) and (SG). The constant
depends only on `p`, the exponents and the constants in (LB) and (SG). -/
theorem ball_heat_comparison_uniform {df dw c₁ c₂ c₃ c₄ : ℝ} (hdf : 0 < df) (hdw : 2 ≤ dw)
    (h1 : 0 < c₁) (h2 : 0 < c₂) (h3 : 0 < c₃) (h4 : 0 < c₄) {ε : ℝ≥0} (hε : 0 < ε)
    {p : ℝ} (hp : 1 ≤ p) :
    ∃ C : ℝ≥0, ∀ (V : Type) [DecidableEq V] (G : WeightedGraph V),
      G.Connected → G.DiagLB ε → G.SubGaussianWith df dw c₁ c₂ c₃ c₄ → ∀ (f : V → ℝ) (n : ℕ), 1 ≤ n →
      G.Bfun p ((n : ℝ) ^ (1 / dw)) f ≤ C * G.NH p n f ∧
        G.NH p n f ≤ C * G.Bfun p ((n : ℝ) ^ (1 / dw)) f := by
  classical
  have hp0 : 0 < p := by linarith
  have hdw0 : 0 < dw := by linarith
  obtain ⟨m₀, hm₀, hm⟩ := mass_lower_uniform (df := df) hdw h1 hε
  obtain ⟨cV, hcV, hVl⟩ := vol_lower_uniform hdf hdw h1 h2 h3 h4 hε
  obtain ⟨CV, hVu⟩ := vol_upper_uniform hdf hdw h3 h4
  obtain ⟨Kx, hKx0, hscale'⟩ := Xfun_scale_uniform (CV := CV) hdf hm₀ hcV hp
  obtain ⟨c₅, hc₅, hlowX'⟩ := Xfun_le_NH_two_mul_uniform hdf hdw h3 h4 hε
  have hcV' : (0 : ℝ) < cV := by exact_mod_cast hcV
  set e := p - 1 + 2 * df with he
  have he0 : 0 ≤ e := by rw [he]; linarith
  have hθ1 : 1 ≤ dw / (dw - 1) := by rw [le_div_iff₀ (by linarith)]; linarith
  obtain ⟨M, hM0, hM⟩ := exp_two_pow_bound h2 hθ1 he0
  set K1 : ℝ := 2 * c₁ * (Kx * (1 + M)) * CV with hK1
  set K2 : ℝ := 2 ^ p / (cV * c₅) with hK2
  have hK10 : 0 ≤ K1 := by positivity
  have hK20 : 0 ≤ K2 := by positivity
  refine ⟨(max (K1 ^ (1 / p)) (K2 ^ (1 / p))).toNNReal, ?_⟩
  intro V _ G hconn hLB hSG f n hn
  have hVG (x : V) (r : ℝ) (hr : 1 ≤ r) := And.intro (hVl V G hLB hSG x r hr)
    (hVu V G c₁ c₂ hSG x r hr)
  have hscale := hscale' V G hconn (hm V G c₂ c₃ c₄ hLB hSG) hVG
  have hann := G.NH_rpow_le_annuli hdw h1 h2 hSG
  have hlowX := hlowX' V G c₁ c₂ hLB hSG
  have hVolU : ∀ x (R : ℝ), 1 ≤ R → G.Vol x R ≤ ENNReal.ofReal (CV * R ^ df) := by
    intro x R hR
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_coe_nnreal]
    exact (hVG x R hR).2
  have hVolL : ∀ x (R : ℝ), 1 ≤ R → ENNReal.ofReal (cV * R ^ df) ≤ G.Vol x R := by
    intro x R hR
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_coe_nnreal]
    exact (hVG x R hR).1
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
    · simp only [↓reduceIte, pow_zero, Real.one_rpow, mul_one, one_mul]
      nlinarith [mul_nonneg hKx0 hM0]
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      rw [ite_eq_right (by omega), show i + 1 - 1 = i by omega]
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

/-- Theorem 6.3, `eq:heat-WM-from-balls`: under (LB) and (SG) the heat kernel functionals
satisfy `(WM_{p,σ_p/d_w})` for every `p ≥ 1`. The constant depends only on `p`, the exponents
and the constants in (LB) and (SG). -/
theorem heat_weakMonotone_sigma_uniform {df dw c₁ c₂ c₃ c₄ : ℝ} (hdf : 0 < df) (hdw : 2 ≤ dw)
    (h1 : 0 < c₁) (h2 : 0 < c₂) (h3 : 0 < c₃) (h4 : 0 < c₄) {ε : ℝ≥0} (hε : 0 < ε)
    {p : ℝ} (hp : 1 ≤ p) :
    ∃ C : ℝ≥0, ∀ (V : Type) [DecidableEq V] (G : WeightedGraph V),
      G.Connected → G.DiagLB ε → G.SubGaussianWith df dw c₁ c₂ c₃ c₄ →
      WeakMonotoneWith G.m G.heatK p (sigma p df / dw) C := by
  have hdw0 : 0 < dw := by linarith
  obtain ⟨m₀, hm₀, hm⟩ := mass_lower_uniform (df := df) hdw h1 hε
  obtain ⟨cV, hcV, hVl⟩ := vol_lower_uniform hdf hdw h1 h2 h3 h4 hε
  obtain ⟨CV, hVu⟩ := vol_upper_uniform hdf hdw h3 h4
  obtain ⟨Cc, hc'⟩ := ball_heat_comparison_uniform hdf hdw h1 h2 h3 h4 hε hp
  obtain ⟨CD, hD'⟩ := ball_weakMonotone_uniform (CV := CV) hdf hm₀ hcV hp
  refine ⟨Cc * CD * Cc, ?_⟩
  intro V _ G hconn hLB hSG f hf r s hs hsr
  have hc := hc' V G hconn hLB hSG
  have hD := hD' V G hconn (hm V G c₂ c₃ c₄ hLB hSG) (fun x r hr =>
    ⟨hVl V G hLB hSG x r hr, hVu V G c₁ c₂ hSG x r hr⟩)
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

/-- Theorem 6.3, first part, on a fixed graph. -/
theorem ball_heat_comparison (hconn : G.Connected) {ε : ℝ≥0} (hLB : G.DiagLB ε) {df dw : ℝ}
    (hSG : G.SubGaussian df dw) {p : ℝ} (hp : 1 ≤ p) :
    ∃ C : ℝ≥0, ∀ (f : V → ℝ) (n : ℕ), 1 ≤ n →
      G.Bfun p ((n : ℝ) ^ (1 / dw)) f ≤ C * G.NH p n f ∧
        G.NH p n f ≤ C * G.Bfun p ((n : ℝ) ^ (1 / dw)) f := by
  obtain ⟨hdf, hdw, c₁, c₂, c₃, c₄, h1, h2, h3, h4, h⟩ := hSG
  obtain ⟨C, H⟩ := ball_heat_comparison_uniform hdf hdw h1 h2 h3 h4 hLB.1 hp
  exact ⟨C, H V G hconn hLB h⟩

/-- Theorem 6.3, second part, on a fixed graph. -/
theorem heat_weakMonotone_sigma (hconn : G.Connected) {ε : ℝ≥0} (hLB : G.DiagLB ε)
    {df dw : ℝ} (hSG : G.SubGaussian df dw) {p : ℝ} (hp : 1 ≤ p) :
    WeakMonotone G.m G.heatK p (sigma p df / dw) := by
  obtain ⟨hdf, hdw, c₁, c₂, c₃, c₄, h1, h2, h3, h4, h⟩ := hSG
  obtain ⟨C, H⟩ := heat_weakMonotone_sigma_uniform hdf hdw h1 h2 h3 h4 hLB.1 hp
  exact ⟨C, H V G hconn hLB h⟩

/-- Ball admissibility (`eq:critical-ball-definition`): `ℬ_{p,r}(f) ≤ C r^α ‖∇_p f‖_p`. -/
def BallAdmissible (p α : ℝ) : Prop :=
  ∃ C : ℝ≥0, ∀ f : V → ℝ, MemEllp G.m p f → ∀ r : ℝ, 1 ≤ r →
    G.Bfun p r f ≤ C * ENNReal.ofReal (r ^ α) * G.gradNorm p f

omit [DecidableEq V] in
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

/-- Proposition 7.2: under (LB) and (SG), `α` is admissible for the heat kernel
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

end BallHeat
end WeightedGraph
end WeakMono
