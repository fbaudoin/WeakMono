import WeakMono.Basic.HeatKernelDilation

/-!
# Weak monotonicity from weak Bakry–Émery estimates

The second part of Theorem B, and the deduction of Theorem C from the local Poisson and temporal
estimates.
-/

open scoped ENNReal NNReal
open MeasureTheory

noncomputable section

namespace WeakMono

namespace WeightedGraph

variable {V : Type} (G : WeightedGraph V)

section BallHeat

variable [DecidableEq V]

/-! ### Theorem B, second part: weak monotonicity at all scales -/

/-- Weight `1 + (d(u,v)/s^{1/d_w})^κ` of the scale-`s` bridge estimate. -/
noncomputable def dilW (dw κ : ℝ) (s : ℕ) (u v : V) : ℝ :=
  1 + ((G.dist u v : ℝ) / (s : ℝ) ^ (1 / dw)) ^ κ

omit [DecidableEq V] in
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
    rw [ite_eq_left ⟨ha, hb⟩, mul_dualJ hp]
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

/-- Core estimate of Theorem 4.6 at scale `s`: for finitely supported `f`,
`(∑_{S×S} |Df|^p ν_{ns})^{1/p} ≤ K n^{β_p(κ)} (∑_{R×R} |Df|^p w_s^{2-p} ν_s)^{1/p}`. -/
theorem thmB_key_s {dw κ : ℝ} (hdw : 2 ≤ dw) (hκ0 : 0 < κ) (hκ : κ < dw) (C₁ : ℝ)
    {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (V : Type) [DecidableEq V] (G : WeightedGraph V),
      G.WeakBEWith dw κ C₁ → ∀ n s : ℕ, 1 ≤ n → 1 ≤ s → ∀ f : V → ℝ, (Function.support f).Finite →
      ∀ S : Finset V,
      (∑ a ∈ S, ∑ b ∈ S, |f a - f b| ^ p * ((G.m a : ℝ) * G.transN (n * s) a b)) ^ (1 / p) ≤
        K * (n : ℝ) ^ (1 / p + (1 - 2 / p) * (κ / dw)) *
          (∑ u ∈ G.nbhd (n * s) S, ∑ v ∈ G.nbhd (n * s) S,
            |f u - f v| ^ p * (G.dilW dw κ s u v ^ (2 - p) *
              ((G.m u : ℝ) * G.transN s u v))) ^ (1 / p) := by
  classical
  have hp0 : 0 < p := by linarith
  rcases hp1.lt_or_eq with hp1 | hp1
  · obtain ⟨C, hC0, hC'⟩ := bridge_Lq_s_uniform hdw hκ0 hκ C₁
    set q := p / (p - 1) with hq
    have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp1
    have hpq1 : 1 / p + 1 / q = 1 := by
      have := hpq.inv_add_inv_eq_one
      simpa [one_div] using this
    have hq0 : 0 < q := by rw [hq]; exact div_pos hp0 (by linarith)
    have hq2 : 2 ≤ q := by
      rw [hq, le_div_iff₀ (by linarith)]
      linarith
    refine ⟨2 * C ^ (1 - 2 / q), by positivity, ?_⟩
    intro V _ G hwBE n s hn hs f hf S
    have hC := hC' V G hwBE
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
      rw [ite_eq_left ⟨ha, hb⟩, hq, abs_dualJ_rpow hp1]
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
    obtain ⟨C₀, hC₀0, hC₀'⟩ := bridgeT_wBE_le_uniform hdw hκ0 hκ C₁
    refine ⟨C₀, hC₀0, ?_⟩
    intro V _ G hwBE n s hn hs f hf S
    have hC₀ := hC₀' V G hwBE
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

/-- Theorem 4.6 for finitely supported functions:
`𝒩_{p,ns}(f) ≤ K n^{β_p(κ)} 𝒩_{p,s}(f)`. -/
theorem heatWM_fin {df dw c₁ c₂ c₃ c₄ : ℝ} (hdf : 0 < df) (hdw : 2 ≤ dw)
    (h1 : 0 < c₁) (h2 : 0 < c₂) (h3 : 0 < c₃) (h4 : 0 < c₄) {ε : ℝ≥0} (hε : 0 < ε) {κ : ℝ}
    (hκ0 : 0 < κ) (hκ : κ < dw) (C₁ : ℝ) {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (V : Type) [DecidableEq V] (G : WeightedGraph V),
      G.Connected → G.DiagLB ε → G.SubGaussianWith df dw c₁ c₂ c₃ c₄ →
      G.WeakBEWith dw κ C₁ → ∀ n s : ℕ, 1 ≤ n → 1 ≤ s → ∀ f : V → ℝ, (Function.support f).Finite →
      G.NH p (n * s) f ≤ ENNReal.ofReal (K * (n : ℝ) ^ beta p κ dw) * G.NH p s f := by
  classical
  obtain ⟨K, hK0, hK'⟩ := thmB_key_s hdw hκ0 hκ C₁ hp1 hp2
  obtain ⟨Cd, A, hCd0, hA2, hdil'⟩ :=
    heatKernel_dilation_uniform hdf hdw h1 h2 h3 h4 hε hκ0.le
  have hp0 : 0 < p := by linarith
  have hq : 0 ≤ 1 / p := (one_div_pos.mpr hp0).le
  have hroot : ∀ x : ℝ≥0∞, (x ^ p) ^ (1 / p) = x := fun x => by
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
  refine ⟨K * Cd ^ (1 / p) * A, by positivity, ?_⟩
  intro V _ G hconn hLB hSG hwBE n s hn hs f hf
  have hK := hK' V G hwBE
  have hdil := hdil' V G hconn hLB hSG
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

/-- Theorem B, second part (Theorem 4.6): under (LB), `(SG_{d_f,d_w})` and (wBE(κ)), the heat
kernel functionals satisfy `(WM_{p,β_p(κ)})` for `1 ≤ p ≤ 2`. The constant depends only on
`p`, `κ`, `d_f`, `d_w` and the constants in the three hypotheses. -/
theorem thmB_weakMonotone_uniform {df dw c₁ c₂ c₃ c₄ : ℝ} (hdf : 0 < df) (hdw : 2 ≤ dw)
    (h1 : 0 < c₁) (h2 : 0 < c₂) (h3 : 0 < c₃) (h4 : 0 < c₄) {ε : ℝ≥0} (hε : 0 < ε) {κ : ℝ}
    (hκ0 : 0 < κ) (hκ : κ < dw) (CB : ℝ) {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    ∃ C : ℝ≥0, ∀ (V : Type) [DecidableEq V] (G : WeightedGraph V),
      G.Connected → G.DiagLB ε → G.SubGaussianWith df dw c₁ c₂ c₃ c₄ →
      G.WeakBEWith dw κ CB → WeakMonotoneWith G.m G.heatK p (beta p κ dw) C := by
  classical
  obtain ⟨K, hK0, hK'⟩ := heatWM_fin hdf hdw h1 h2 h3 h4 hε hκ0 hκ CB hp1 hp2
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
    exact (ENNReal.rpow_pos (ENNReal.coe_pos.mpr hε) ENNReal.coe_ne_top).ne'
  have hC₁t : C₁ ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.coe_ne_top
  set D : ℝ≥0∞ := C₁⁻¹ * 2 * ENNReal.ofReal K * ENNReal.ofReal (2 ^ β) with hD
  have hDt : D ≠ ⊤ := by
    rw [hD]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top
      (ENNReal.inv_ne_top.mpr hC₁0) (by norm_num)) ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
  refine ⟨D.toNNReal, ?_⟩
  intro V _ G hconn hLB hSG hwBE f hf r s hs hsr
  have hK := hK' V G hconn hLB hSG hwBE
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

/-- Theorem B, second part, on a fixed graph. -/
theorem heat_weakMonotone_beta (hconn : G.Connected) {ε : ℝ≥0} (hLB : G.DiagLB ε)
    {df dw : ℝ} (hSG : G.SubGaussian df dw) {κ : ℝ} (_hdw : 2 ≤ dw) (hκ0 : 0 < κ)
    (hκ : κ < dw) (hwBE : G.WeakBE dw κ) {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    WeakMonotone G.m G.heatK p (beta p κ dw) := by
  obtain ⟨hdf, hdw, c₁, c₂, c₃, c₄, h1, h2, h3, h4, h⟩ := hSG
  obtain ⟨CB, hB⟩ := hwBE
  obtain ⟨C, H⟩ := thmB_weakMonotone_uniform hdf hdw h1 h2 h3 h4 hLB.1 hκ0 hκ CB hp1 hp2
  exact ⟨C, H V G hconn hLB h hB⟩

/-- Theorem B, second part, with the hypotheses listed in the paper. -/
theorem thmB_weakMonotone (hconn : G.Connected) {ε : ℝ≥0} (hLB : G.DiagLB ε)
    {df dw κ p : ℝ} (hSG : G.SubGaussian df dw) (hκ₀ : 0 < κ) (hκ : κ < dw)
    (hwBE : G.WeakBE dw κ) (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) :
    WeakMonotone G.m G.heatK p (beta p κ dw) :=
  G.heat_weakMonotone_beta hconn hLB hSG hSG.2.1 hκ₀ hκ hwBE hp₁ hp₂

/-! ### Theorem C (Theorem 5.3), from the local Poisson and temporal estimates -/

/-- The estimate of Lemma 5.6 with its constant displayed. -/
def LocalPoissonEstWith (dw df C : ℝ) : Prop :=
  ∀ R : ℝ, 1 ≤ R → ∀ x y, (G.dist x y : ℝ) ≤ R → ∀ (u : V → ℝ) (M L : ℝ),
    (∀ z, |u z| ≤ M) → (∀ z, |u z - G.Pn 1 u z| ≤ L) →
      |u x - u y| ≤ C * (G.dist x y : ℝ) ^ (dw - df) * (R ^ (df - dw) * M + R ^ df * L)

/-- The estimate `‖L P^n‖_{∞→∞} ≤ C/n` with its constant displayed. -/
def TemporalRegWith (C : ℝ) : Prop :=
  ∀ (f : V → ℝ) (M : ℝ), (∀ x, |f x| ≤ M) → ∀ n : ℕ, 1 ≤ n → ∀ x,
    |G.Pn n f x - G.Pn (n + 1) f x| ≤ C / n * M

/-- The estimate of Lemma 5.6, with `L = I - P`:
`|u(x) - u(y)| ≤ C r^{d_w-d_f} (R^{d_f-d_w} ‖u‖_∞ + R^{d_f} ‖Lu‖_∞)` for `r = d(x,y) ≤ R`.
It is proved for strongly recurrent sub-Gaussian graphs in `localPoissonEst_of_subGaussian`. -/
def LocalPoissonEst (dw df : ℝ) : Prop :=
  ∃ C : ℝ, ∀ R : ℝ, 1 ≤ R → ∀ x y, (G.dist x y : ℝ) ≤ R → ∀ (u : V → ℝ) (M L : ℝ),
    (∀ z, |u z| ≤ M) → (∀ z, |u z - G.Pn 1 u z| ≤ L) →
      |u x - u y| ≤ C * (G.dist x y : ℝ) ^ (dw - df) * (R ^ (df - dw) * M + R ^ df * L)

/-- The estimate `‖L P^n‖_{∞→∞} ≤ C/n` of Proposition 5.5. It is proved for
sub-Gaussian graphs with (LB) in `temporalReg_of_subGaussian`. -/
def TemporalReg : Prop :=
  ∃ C : ℝ, ∀ (f : V → ℝ) (M : ℝ), (∀ x, |f x| ≤ M) → ∀ n : ℕ, 1 ≤ n → ∀ x,
    |G.Pn n f x - G.Pn (n + 1) f x| ≤ C / n * M

omit [DecidableEq V] in
/-- Theorem C, first part (Theorem 5.3): the local Poisson estimate and
temporal regularity give `(wBE(d_w - d_f))`. -/
theorem wBEWith_of_poisson {df dw C₀ C₁ : ℝ} (hdw : 0 < dw) (hκ : 0 < dw - df)
    (hC₀ : G.LocalPoissonEstWith dw df C₀) (hC₁ : G.TemporalRegWith C₁) :
    G.WeakBEWith dw (dw - df) (max 2 (max C₀ 0 * (1 + max C₁ 0))) := by
  set κ := dw - df with hκdef
  intro f M hM n hn x y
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

omit [DecidableEq V] in
/-- The first part of Theorem C from the two estimates, without displayed constants. -/
theorem wBE_of_poisson {df dw : ℝ} (hdw : 0 < dw) (hκ : 0 < dw - df)
    (hP : G.LocalPoissonEst dw df) (hT : G.TemporalReg) : G.WeakBE dw (dw - df) := by
  obtain ⟨C₀, hC₀⟩ := hP
  obtain ⟨C₁, hC₁⟩ := hT
  exact ⟨_, G.wBEWith_of_poisson hdw hκ hC₀ hC₁⟩

/-- Theorem C (Theorem 5.3): under (LB), (SG(d_f,d_w)) with `d_f < d_w`,
the local Poisson estimate and temporal regularity, the heat kernel functionals satisfy
`(WM_{p,β_p(d_w-d_f)})` for `1 ≤ p ≤ 2`. The two estimates are proved from the graph
hypotheses in `WeakMono.Poisson` and `WeakMono.Temporal`; see `thmC_weakMonotone_of_subGaussian`. -/
theorem thmC_weakMonotone (hconn : G.Connected) {ε : ℝ≥0} (hLB : G.DiagLB ε) {df dw : ℝ}
    (hSG : G.SubGaussian df dw) (hdfw : df < dw) (hP : G.LocalPoissonEst dw df)
    (hT : G.TemporalReg) {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    WeakMonotone G.m G.heatK p (beta p (dw - df) dw) := by
  have hdf := hSG.1
  have hdw := hSG.2.1
  exact G.heat_weakMonotone_beta hconn hLB hSG hdw (by linarith) (by linarith)
    (G.wBE_of_poisson (by linarith) (by linarith) hP hT) hp1 hp2

end BallHeat
end WeightedGraph
end WeakMono
