import WeakMono.Basic.RoughIsometry

/-!
# Ball averages on tensor products

The ball average half of Proposition 7.9.
-/

open scoped ENNReal NNReal
open MeasureTheory

noncomputable section

namespace WeakMono

namespace WeightedGraph

section TensorBall

/-! ### Ball half of Proposition 7.9 under (LB) and (V_{d_f}) -/

variable {V W : Type} [DecidableEq V] [DecidableEq W] (G : WeightedGraph V) (H : WeightedGraph W)

/-- The averaging weight of `ℬ_{p,r}`: `m(a) 1_{d(a,a') ≤ r} m(a') / V(a,r)`. -/
noncomputable def ballW (r : ℝ) (a a' : V) : ℝ≥0∞ :=
  (G.m a : ℝ≥0∞) / G.Vol a r * (if (G.dist a a' : ℝ) ≤ r then (G.m a' : ℝ≥0∞) else 0)

omit [DecidableEq V] in
theorem Bfun_rpow_ballW {p : ℝ} (hp : 0 < p) (r : ℝ) (u : V → ℝ) :
    G.Bfun p r u ^ p = ∑' x, ∑' y, ENNReal.ofReal |u x - u y| ^ p * G.ballW r x y :=
  G.Bfun_rpow_pair hp r u

omit [DecidableEq V] in
theorem Vol_ne_zero (x : V) {r : ℝ} (hr : 0 ≤ r) : G.Vol x r ≠ 0 :=
  (lt_of_lt_of_le (by exact_mod_cast G.m_pos x) (G.m_le_Vol x hr)).ne'

omit [DecidableEq V] in
theorem Vol_ne_top {df : ℝ} (hV : G.VolGrowth df) (x : V) {r : ℝ} (hr : 1 ≤ r) :
    G.Vol x r ≠ ⊤ := by
  obtain ⟨cV, CV, hcV, hVol⟩ := hV
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top)
    (hVol x r hr).2

omit [DecidableEq V] in
theorem ballW_row {df : ℝ} (hV : G.VolGrowth df) {r : ℝ} (hr : 1 ≤ r) (a : V) :
    ∑' a', G.ballW r a a' = G.m a := by
  simp only [ballW]
  rw [ENNReal.tsum_mul_left, ← G.Vol_eq_tsum,
    ENNReal.div_mul_cancel (G.Vol_ne_zero a (by linarith)) (G.Vol_ne_top hV a hr)]

omit [DecidableEq V] in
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
          (if (G.dist a' a : ℝ) ≤ r then (G.m a : ℝ≥0∞) else 0) := tsum_le_tsum hterm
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
    simp [h1, h2]
  ring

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
    rw [tsum_comm]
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
          (G.ballW r a a' * H.ballW r b b') := tsum_congr fun a => tsum_comm
      _ = ∑' a', ∑' a, ∑' b, ∑' b', ENNReal.ofReal |F (a', b) - F (a', b')| ^ p *
          (G.ballW r a a' * H.ballW r b b') := tsum_comm
      _ = ∑' a', ∑' b, ∑' a, ∑' b', ENNReal.ofReal |F (a', b) - F (a', b')| ^ p *
          (G.ballW r a a' * H.ballW r b b') := tsum_congr fun a' => tsum_comm
      _ = ∑' a', ∑' b, ∑' b', ∑' a, ENNReal.ofReal |F (a', b) - F (a', b')| ^ p *
          (G.ballW r a a' * H.ballW r b b') :=
          tsum_congr fun a' => tsum_congr fun b => tsum_comm
      _ ≤ ∑' a', ∑' b, ∑' b', (ENNReal.ofReal |F (a', b) - F (a', b')| ^ p * H.ballW r b b') *
            (K * G.m a') := by
          refine tsum_le_tsum fun a' => tsum_le_tsum fun b =>
            tsum_le_tsum fun b' => ?_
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
        ENNReal.rpow_le_rpow (tsum_le_tsum fun x => tsum_le_tsum fun y => hle x y) hq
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

/-- Proposition 7.9, ball functionals, first half: under (LB) and (V_{d_f}) on both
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
      rw [tsum_prod', tsum_comm, ← ENNReal.tsum_mul_left]
      refine le_trans (le_of_eq (tsum_congr fun a => ?_))
        (le_tsum (f := fun b' => ∑' a, ENNReal.ofReal |F (a, b')| ^ p *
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
        (le_tsum (f := fun a' => ∑' b, ENNReal.ofReal |F (a', b)| ^ p *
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
    rw [tsum_comm, ← ENNReal.tsum_mul_right]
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
          (G.ballW r a a' * H.ballW r b b') := tsum_congr fun a => tsum_comm
      _ = ∑' a', ∑' a, ∑' b, ∑' b', ENNReal.ofReal |f a' * (h b - h b')| ^ p *
          (G.ballW r a a' * H.ballW r b b') := tsum_comm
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
          tsum_le_tsum fun a' => mul_le_mul_of_nonneg_right (hK r hr a') zero_le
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

omit [DecidableEq W] in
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
      · rw [ite_eq_left hx]
        apply mul_le_mul_of_nonneg_right _ zero_le
        rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
        apply ENNReal.ofReal_le_ofReal
        apply Real.rpow_le_rpow (abs_nonneg _) _ hp0.le
        calc |H.tent o R x - H.tent o R y| ≤ (H.dist x y : ℝ) / R :=
              H.abs_tent_sub_le hconn o hR0 x y
          _ ≤ r / R := div_le_div_of_nonneg_right hd hR0.le
      · push Not at hx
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
    refine tsum_le_tsum fun x => ?_
    calc ∑' y, ENNReal.ofReal |H.tent o R x - H.tent o R y| ^ p * H.ballW r x y
        ≤ ∑' y, ENNReal.ofReal ((r / R) ^ p) *
            (if (H.dist o x : ℝ) ≤ 2 * R then H.ballW r x y else 0) :=
          tsum_le_tsum fun y => hterm x y
      _ = ENNReal.ofReal ((r / R) ^ p) *
            (if (H.dist o x : ℝ) ≤ 2 * R then (H.m x : ℝ≥0∞) else 0) := by
          rw [ENNReal.tsum_mul_left]
          by_cases hx : (H.dist o x : ℝ) ≤ 2 * R
          · simp only [ite_eq_left hx]
            rw [H.ballW_row hV hr]
          · simp [hx]
  have hl : ENNReal.ofReal ((1 / 2) ^ p) * H.Vol o (R / 2) ≤
      ellpNorm H.m p (H.tent o R) ^ p := by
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

/-- Proposition 7.9, ball functionals, second half: if `H` is connected with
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
    rw [ellpNorm_rpow _ hp0, tsum_eq_zero_iff] at h1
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

/-- Proposition 7.9, ball functionals: under (LB) and (V_{d_f}), `G ⊗ G` and `G`
have the same admissible exponents for the ball averaged functionals. -/
theorem ballAdmissible_tensor_self_iff' [Nonempty V] (hGc : G.Connected) {ε : ℝ≥0}
    (hLG : G.DiagLB ε) {df : ℝ} (hdf : 0 < df) (hV : G.VolGrowth df) {p a : ℝ} (hp : 1 ≤ p) :
    (G.tensor G).BallAdmissible p a ↔ G.BallAdmissible p a :=
  ⟨fun h => G.ballAdmissible_of_tensor G hGc hGc hLG hLG hV hdf hV hp h,
    fun h => G.ballAdmissible_tensor G hGc hGc hLG hLG hV hV hp h h⟩

/-- `α_p^B(G ⊗ G) = α_p^B(G)` under (LB) and (V_{d_f}). -/
theorem critB_tensor_self' [Nonempty V] (hGc : G.Connected) {ε : ℝ≥0} (hLG : G.DiagLB ε)
    {df : ℝ} (hdf : 0 < df) (hV : G.VolGrowth df) {p : ℝ} (hp : 1 ≤ p) :
    (G.tensor G).critB p = G.critB p :=
  (G.tensor G).critB_congr fun _ _ => G.ballAdmissible_tensor_self_iff' hGc hLG hdf hV hp

end TensorBall

end WeightedGraph
end WeakMono
