import WeakMono.Basic

/-! Discrete decay from a Nash differential inequality. -/

namespace WeakMono

private theorem invPower_increment {θ u v : ℝ} (hθ : 0<θ) (hv : 0<v) (hvu : v<u) :
    θ*u^(-θ-1)*(u-v)≤v^(-θ)-u^(-θ) := by
  let f (z : ℝ) := z^(-θ)
  let f' (z : ℝ) := (-θ)*z^(-θ-1)
  have hc : ContinuousOn f (Set.Icc v u) := by
    apply ContinuousOn.rpow_const continuousOn_id
    intro z hz
    exact Or.inl (ne_of_gt (hv.trans_le hz.1))
  have hd (z : ℝ) (hz : z∈Set.Ioo v u) : HasDerivAt f (f' z) z :=
    Real.hasDerivAt_rpow_const (p := -θ) (Or.inl (ne_of_gt (hv.trans hz.1)))
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope f f' hvu hc hd
  have he' : f' z*(u-v)=f u-f v := (eq_div_iff (sub_ne_zero.mpr hvu.ne')).mp he
  have H := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (hv.trans hz.1) hz.2.le
      (show -θ-1≤0 by linarith)) hθ.le) (sub_nonneg.mpr hvu.le)
  dsimp only [f,f'] at he'
  linarith

/-- If a positive sequence dissipates at rate b u^(1+θ), it decays
as (b θ n)^(-1/θ). -/
theorem nash_sequence_decay (u : ℕ → ℝ) {b θ : ℝ} (hb : 0<b) (hθ : 0<θ)
    (hu : ∀ n, 0<u n) (hstep : ∀ n, b*(u n)^(1+θ)≤u n-u (n+1)) :
    ∀ n : ℕ, 0<n → u n≤(b*θ)^(-1/θ)*(n:ℝ)^(-1/θ) := by
  have h (n : ℕ) : b*θ ≤ (u (n+1))^(-θ)-(u n)^(-θ) := by
    have H := hstep n
    have hpos : 0<b*(u n)^(1+θ) := mul_pos hb (Real.rpow_pos_of_pos (hu n) _)
    have hlt : u (n+1)<u n := by linarith
    have h₀ := invPower_increment hθ (hu (n+1)) hlt
    have h₁ := mul_le_mul_of_nonneg_left H (mul_nonneg hθ.le (Real.rpow_nonneg (hu n).le (-θ-1)))
    have he : θ*(u n)^(-θ-1)*(b*(u n)^(1+θ))=b*θ := by
      calc
        _ = b*θ*((u n)^(-θ-1)*(u n)^(1+θ)) := by ring
        _ = _ := by rw [← Real.rpow_add (hu n),show -θ-1+(1+θ)=0 by ring,Real.rpow_zero,mul_one]
    rw [he] at h₁
    exact h₁.trans h₀
  have hsum (n : ℕ) : b*θ*n≤(u n)^(-θ) := by
    induction n with
    | zero => simp only [Nat.cast_zero,mul_zero]; exact Real.rpow_nonneg (hu 0).le _
    | succ n ih => push_cast; linarith only [ih,h n]
  intro n hn
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have hp := Real.rpow_le_rpow_of_nonpos (show 0<b*θ*n by positivity) (hsum n)
    (div_nonpos_of_nonpos_of_nonneg (by norm_num : (-1:ℝ)≤0) hθ.le)
  rw [← Real.rpow_mul (hu n).le,show -θ*(-1/θ)=1 by field_simp,Real.rpow_one,
    Real.mul_rpow (by positivity : 0≤b*θ) hn'.le] at hp
  exact hp

end WeakMono
