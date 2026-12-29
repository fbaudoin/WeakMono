import WeakMono.Basic.SobolevInequality

/-!
# Gagliardo–Nirenberg inequalities for averaging kernels

The supercritical and critical cases of Theorem 2.6.
-/

open scoped ENNReal NNReal
open MeasureTheory

noncomputable section

namespace WeakMono

section AbstractGN

variable {V : Type} {m : V → ℝ≥0}

variable [DecidableEq V]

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
  push Not at h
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

omit [DecidableEq V] in
/-- Corollary 2.7 (iv), supercritical case `pα > δ`, finitely supported `f`:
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
  have h1θ : (1 - θ) / b = 1 / γ := by
    rw [hθ, hγ, hε, hs]
    field_simp
    ring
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
        push Not at hle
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

omit [DecidableEq V] in
/-- Theorem 2.6 in the supercritical case `pα > δ` with finite `a ≥ b`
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

omit [DecidableEq V] in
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

/-- `eq:abstract-critical-GN`-type inequality in the critical case `p = 1`, `α = δ`, for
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

/-- `eq:abstract-critical-GN` (critical case `pα = δ`), for finitely supported `f` and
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
      le_tsum (f := fun j => ENNReal.ofReal (X j)) (j + 1)
    have hTY1 : ENNReal.ofReal (Y (j + 1)) ≤ TY :=
      le_tsum (f := fun j => ENNReal.ofReal (Y j)) (j + 1)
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
          tsum_le_tsum hstep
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
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hle)
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hra).ne')
  -- layer cake identity for `T(ρ) = ∑_j ℓ_j^ρ μ_j`
  have hTx : ∀ ρ : ℝ, ∑' j, ENNReal.ofReal (ℓ j ^ ρ * μ j) =
      ∑ x ∈ Fs, ∑' j, (if ℓ j ≤ g x then ENNReal.ofReal (ℓ j ^ ρ) * (m x : ℝ≥0∞) else 0) := by
    intro ρ
    rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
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
      push Not at this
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
          refine le_trans (le_of_eq ?_) (le_tsum (f := fun j => if ℓ j ≤ g x then
            ENNReal.ofReal (ℓ j ^ a) * (m x : ℝ≥0∞) else 0) j₀)
          simp only [ite_eq_left hj₀spec]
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
    have hsplit := (CompleteLattice.summable (f := fun i => F (i + j₀))).sum_add_tsum_nat_add'
    have hzero : ∑ i ∈ Finset.range j₀, F i = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hmin := Nat.find_min hex (Finset.mem_range.mp hi)
      simp only [hF, ite_eq_right hmin]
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
          ENNReal.ofReal (2 ^ (-e)) ^ i := tsum_le_tsum hterm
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

/-- `eq:abstract-critical-GN` for all `0 < b < a < ∞` (finitely supported `f`): for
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
    ring
  refine ⟨K ^ lam, ENNReal.rpow_ne_top_of_nonneg hlam0.le hKt, fun f hf => ?_⟩
  have hi := ellpNorm_interp (m := m) ha he hq0 hlam0 hlam1 hrel f
  have hx1 : (1 - e / q) * lam = 1 - e / a := by
    rw [hlam]
    field_simp
  have hx2 : e / q * lam + (1 - lam) = e / a := by
    rw [hlam]
    field_simp
    ring
  calc ellpNorm m a f ≤ ellpNorm m q f ^ lam * ellpNorm m e f ^ (1 - lam) := hi
    _ ≤ (K * Nfun m k p 1 f ^ (1 - e / q) * ellpNorm m e f ^ (e / q)) ^ lam *
          ellpNorm m e f ^ (1 - lam) := by
        gcongr
        exact hK f hf
    _ = K ^ lam * Nfun m k p 1 f ^ (1 - e / a) * ellpNorm m e f ^ (e / a) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hlam0.le, ENNReal.mul_rpow_of_nonneg _ _ hlam0.le,
          ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, hx1, mul_assoc,
          ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by linarith), hx2]

/-- `eq:abstract-critical-GN` on `ℓ^p` (the truncation argument of the paper):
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

omit [DecidableEq V] in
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

omit [DecidableEq V] in
/-- Theorem 2.6, supercritical case `pα > δ` with finite `a > b`, on `ℓ^p`:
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
    push Not at h0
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

omit [DecidableEq V] in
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
          exact le_tsum (f := fun x => ENNReal.ofReal |f x| * (m x : ℝ≥0∞)) x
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
      ≤ ∑' x, M ^ (p - 1) * (ENNReal.ofReal |f x| * (m x : ℝ≥0∞)) := tsum_le_tsum hle
    _ = M ^ (p - 1) * S := by rw [ENNReal.tsum_mul_left, hSdef]
    _ < ⊤ := (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) hMt) hf.ne).lt_top

omit [DecidableEq V] in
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
  simp only [Function.mem_support, Set.mem_ofPred_eq] at hx ⊢
  have hlt : c < |f x| := by
    by_contra h
    push Not at h
    apply hx
    rw [max_eq_right (by linarith), min_eq_left hL]
  rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) _)]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul (Real.rpow_le_rpow hc.le hlt.le hp.le) (hm x)
    hm₀.le (Real.rpow_nonneg (abs_nonneg _) _))

omit [DecidableEq V] in
/-- Corollary 2.7 (iv), supercritical `L^∞` case on `ℓ^p`:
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

end AbstractGN
end WeakMono
