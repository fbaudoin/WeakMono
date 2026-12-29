import WeakMono.Basic.KernelPerimeterAndNash
import WeakMono.Basic.ExponentialIntegrability

/-!
# Inequalities uniform in the reference scale

Under weak monotonicity the inequalities of Section 2.2 hold uniformly in the reference scale.
The proof places the rescaled kernels on disjoint copies of the space.
-/

open scoped ENNReal NNReal
open MeasureTheory

noncomputable section

namespace WeakMono

section AbstractGN

variable {V : Type} {m : V → ℝ≥0}

variable [DecidableEq V]

/-! ### Weak monotonicity versions: stacking the families `(k_{ns})_{n ≥ 1}` over `s`

Under `(WM_{p,α})` the families `(k_{ns})_{n ≥ 1}` satisfy `P(p,α)` with the same constant. To get
constants uniform in `s`, all of them are placed on disjoint copies of `V` (`ℕ × V`, slice `t`
carrying `s = t + 1`) and every theorem is applied once to the stacked kernel. -/

/-- The stacked kernel: `K_n((t,x),(t',y)) = k_{n(t+1)}(x,y)` if `t' = t`, and `0` otherwise. -/
noncomputable def wmStack (k : ℕ → V → V → ℝ≥0∞) : ℕ → ℕ × V → ℕ × V → ℝ≥0∞ :=
  fun n a b => if b.1 = a.1 then k (n * (a.1 + 1)) a.2 b.2 else 0

/-- The measure on the stack. -/
def wmMass (μ : V → ℝ≥0) : ℕ × V → ℝ≥0 := fun a => μ a.2

/-- `f` placed on slice `t`. -/
def wmEmbed (t : ℕ) (f : V → ℝ) : ℕ × V → ℝ := fun a => if a.1 = t then f a.2 else 0

omit [DecidableEq V] in
theorem wmStack_isAveraging {k : ℕ → V → V → ℝ≥0∞} (hk : IsAveraging m k) :
    IsAveraging (wmMass m) (wmStack k) := by
  intro n a
  rw [tsum_prod']
  have e : ∀ t, ∑' y, wmStack k n a (t, y) * (wmMass m (t, y) : ℝ≥0∞) =
      if t = a.1 then ∑' y, k (n * (a.1 + 1)) a.2 y * (m y : ℝ≥0∞) else 0 := by
    intro t
    by_cases h : t = a.1
    · subst h
      simp [wmStack, wmMass]
    · simp [wmStack, wmMass, h]
  rw [tsum_congr e, tsum_ite_eq]
  exact hk _ _

omit [DecidableEq V] in
theorem wmStack_ultra {k : ℕ → V → V → ℝ≥0∞} {CU δ : ℝ} (hδ : 0 ≤ δ)
    (hU : ∀ n : ℕ, 1 ≤ n → ∀ x y, k n x y ≤ ENNReal.ofReal (CU * (n : ℝ) ^ (-δ))) :
    ∀ n : ℕ, 1 ≤ n → ∀ a b, wmStack k n a b ≤ ENNReal.ofReal (CU * (n : ℝ) ^ (-δ)) := by
  intro n hn a b
  unfold wmStack
  split_ifs
  · have h1 : 1 ≤ n * (a.1 + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    refine (hU _ h1 _ _).trans ?_
    by_cases hCU : CU ≤ 0
    · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hCU (by positivity))]
      exact zero_le
    · push Not at hCU
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul_of_nonneg_left _ hCU.le
      apply Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hn) _ (by linarith)
      exact_mod_cast Nat.le_mul_of_pos_right n (by omega)
  · exact zero_le

omit [DecidableEq V] in
theorem Nfun_zero_fun (k : ℕ → V → V → ℝ≥0∞) {p : ℝ} (hp : 0 < p) (n : ℕ) :
    Nfun m k p n (fun _ => 0) = 0 := by
  simp [Nfun, ENNReal.zero_rpow_of_pos hp, hp]

omit [DecidableEq V] in
theorem Nfun_wmStack_rpow (k : ℕ → V → V → ℝ≥0∞) {p : ℝ} (hp : 0 < p) (n : ℕ)
    (F : ℕ × V → ℝ) :
    Nfun (wmMass m) (wmStack k) p n F ^ p =
      ∑' t, Nfun m k p (n * (t + 1)) (fun y => F (t, y)) ^ p := by
  rw [Nfun, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one, tsum_prod']
  refine tsum_congr fun t => ?_
  rw [Nfun, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]
  refine tsum_congr fun x => ?_
  rw [tsum_prod']
  have e : ∀ t', ∑' y, ENNReal.ofReal |F (t, x) - F (t', y)| ^ p *
      (wmStack k n (t, x) (t', y) * (wmMass m (t, x) : ℝ≥0∞) * (wmMass m (t', y) : ℝ≥0∞)) =
      if t' = t then ∑' y, ENNReal.ofReal |F (t, x) - F (t, y)| ^ p *
        (k (n * (t + 1)) x y * (m x : ℝ≥0∞) * (m y : ℝ≥0∞)) else 0 := by
    intro t'
    by_cases h : t' = t
    · subst h
      simp [wmStack, wmMass]
    · simp [wmStack, wmMass, h]
  rw [tsum_congr e, tsum_ite_eq]

omit [DecidableEq V] in
theorem ellpNorm_wmMass_rpow {p : ℝ} (hp : 0 < p) (F : ℕ × V → ℝ) :
    ellpNorm (wmMass m) p F ^ p = ∑' t, ellpNorm m p (fun y => F (t, y)) ^ p := by
  rw [ellpNorm, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one, tsum_prod']
  refine tsum_congr fun t => ?_
  rw [ellpNorm, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]
  rfl

omit [DecidableEq V] in
theorem Nfun_wmEmbed (k : ℕ → V → V → ℝ≥0∞) {p : ℝ} (hp : 0 < p) (n t : ℕ) (f : V → ℝ) :
    Nfun (wmMass m) (wmStack k) p n (wmEmbed t f) = Nfun m k p (n * (t + 1)) f := by
  apply ENNReal.rpow_left_injective hp.ne'
  simp only
  rw [Nfun_wmStack_rpow k hp]
  have e : ∀ t', Nfun m k p (n * (t' + 1)) (fun y => wmEmbed t f (t', y)) ^ p =
      if t' = t then Nfun m k p (n * (t + 1)) f ^ p else 0 := by
    intro t'
    by_cases h : t' = t
    · subst h
      simp [wmEmbed]
    · simp only [wmEmbed, h, ite_false]
      rw [Nfun_zero_fun k hp, ENNReal.zero_rpow_of_pos hp]
  rw [tsum_congr e, tsum_ite_eq]

omit [DecidableEq V] in
theorem ellpNorm_wmEmbed {p : ℝ} (hp : 0 < p) (t : ℕ) (f : V → ℝ) :
    ellpNorm (wmMass m) p (wmEmbed t f) = ellpNorm m p f := by
  apply ENNReal.rpow_left_injective hp.ne'
  simp only
  rw [ellpNorm_wmMass_rpow hp]
  have e : ∀ t', ellpNorm m p (fun y => wmEmbed t f (t', y)) ^ p =
      if t' = t then ellpNorm m p f ^ p else 0 := by
    intro t'
    by_cases h : t' = t
    · subst h
      simp [wmEmbed]
    · simp only [wmEmbed, h, ite_false]
      rw [ellpNorm, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]
      simp [ENNReal.zero_rpow_of_pos hp]
  rw [tsum_congr e, tsum_ite_eq]

omit [DecidableEq V] in
theorem memEllp_wmEmbed {p : ℝ} (hp : 0 < p) (t : ℕ) {f : V → ℝ} (hf : MemEllp m p f) :
    MemEllp (wmMass m) p (wmEmbed t f) := by
  unfold MemEllp
  rw [ellpNorm_wmEmbed hp]
  exact hf

omit [DecidableEq V] in
/-- `(WM_{p,α})` for `k` gives `P(p,α)` for the stacked kernel, with the same constant. -/
theorem propP_wmStack {k : ℕ → V → V → ℝ≥0∞} {p α : ℝ} (hp : 1 ≤ p) (hα : 0 ≤ α)
    (hW : WeakMonotone m k p α) : PropP (wmMass m) (wmStack k) p α := by
  obtain ⟨C, hC⟩ := hW
  have hp0 : 0 < p := by linarith
  have hq : 0 ≤ 1 / p := (one_div_pos.mpr hp0).le
  refine ⟨C, fun F hF r hr => ?_⟩
  have hsl : ∀ t, MemEllp m p (fun y => F (t, y)) := by
    intro t
    have hlt : ellpNorm (wmMass m) p F ^ p < ⊤ :=
      ENNReal.rpow_lt_top_of_nonneg hp0.le hF.ne
    rw [ellpNorm_wmMass_rpow hp0] at hlt
    have h1 : ellpNorm m p (fun y => F (t, y)) ^ p < ⊤ :=
      lt_of_le_of_lt (le_tsum (f := fun t => ellpNorm m p (fun y => F (t, y)) ^ p) t) hlt
    exact (ENNReal.rpow_lt_top_iff_of_pos hp0).mp h1
  have hslice : ∀ t, Nfun m k p (r * (t + 1)) (fun y => F (t, y)) ≤
      C * (r : ℝ≥0∞) ^ α * Nfun m k p (1 * (t + 1)) (fun y => F (t, y)) := by
    intro t
    have hs1 : 1 ≤ t + 1 := by omega
    have h := hC _ (hsl t) (r * (t + 1)) (t + 1) hs1 (Nat.le_mul_of_pos_left _ (by omega))
    rw [one_mul]
    have hs0 : ((t + 1 : ℕ) : ℝ≥0∞) ^ α ≠ 0 := by
      rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_rpow_of_pos (by positivity)]
      exact (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (by positivity) _)).ne'
    have hst : ((t + 1 : ℕ) : ℝ≥0∞) ^ α ≠ ⊤ := by
      rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_rpow_of_pos (by positivity)]
      exact ENNReal.ofReal_ne_top
    rw [Nat.cast_mul, ENNReal.mul_rpow_of_nonneg _ _ hα] at h
    have h' : ((t + 1 : ℕ) : ℝ≥0∞) ^ α * Nfun m k p (r * (t + 1)) (fun y => F (t, y)) ≤
        ((t + 1 : ℕ) : ℝ≥0∞) ^ α *
          (C * (r : ℝ≥0∞) ^ α * Nfun m k p (t + 1) (fun y => F (t, y))) := by
      refine h.trans (le_of_eq ?_)
      ring
    exact (ENNReal.mul_le_mul_iff_right hs0 hst).mp h'
  have hroot : ∀ X : ℝ≥0∞, (X ^ p) ^ (1 / p) = X := fun X => by
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
  calc Nfun (wmMass m) (wmStack k) p r F
      = (∑' t, Nfun m k p (r * (t + 1)) (fun y => F (t, y)) ^ p) ^ (1 / p) := by
        rw [← Nfun_wmStack_rpow k hp0, hroot]
    _ ≤ (∑' t, (C * (r : ℝ≥0∞) ^ α * Nfun m k p (1 * (t + 1)) (fun y => F (t, y))) ^ p) ^
          (1 / p) :=
        ENNReal.rpow_le_rpow (tsum_le_tsum fun t =>
          ENNReal.rpow_le_rpow (hslice t) hp0.le) hq
    _ = C * (r : ℝ≥0∞) ^ α *
          (∑' t, Nfun m k p (1 * (t + 1)) (fun y => F (t, y)) ^ p) ^ (1 / p) := by
        simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
        rw [ENNReal.tsum_mul_left, ENNReal.mul_rpow_of_nonneg _ _ hq,
          ← ENNReal.mul_rpow_of_nonneg _ _ hp0.le, hroot]
    _ = C * (r : ℝ≥0∞) ^ α * Nfun (wmMass m) (wmStack k) p 1 F := by
        rw [← Nfun_wmStack_rpow k hp0, hroot]

omit [DecidableEq V] in
theorem wmMass_lower {m₀ : ℝ} (hm : ∀ x, m₀ ≤ (m x : ℝ)) : ∀ a, m₀ ≤ (wmMass m a : ℝ) :=
  fun a => hm a.2

omit [DecidableEq V] in
theorem Nfun_wmEmbed_one (k : ℕ → V → V → ℝ≥0∞) {p : ℝ} (hp : 0 < p) {s : ℕ} (hs : 1 ≤ s)
    (f : V → ℝ) : Nfun (wmMass m) (wmStack k) p 1 (wmEmbed (s - 1) f) = Nfun m k p s f := by
  rw [Nfun_wmEmbed k hp, one_mul, Nat.sub_add_cancel hs]

omit [DecidableEq V] in
theorem wmEmbed_self (t : ℕ) (f : V → ℝ) (x : V) : wmEmbed t f (t, x) = f x := by
  simp [wmEmbed]

omit [DecidableEq V] in
theorem supNorm_wmEmbed (t : ℕ) (f : V → ℝ) : supNorm (wmEmbed t f) = supNorm f := by
  unfold supNorm
  apply le_antisymm
  · refine iSup_le fun a => ?_
    unfold wmEmbed
    split_ifs
    · exact le_iSup (fun x => ENNReal.ofReal |f x|) a.2
    · simp
  · refine iSup_le fun x => ?_
    refine le_trans (le_of_eq ?_) (le_iSup (fun a => ENNReal.ofReal |wmEmbed t f a|) (t, x))
    simp [wmEmbed]

/-- The inclusion of `V` as slice `t`. -/
def wmEmb (t : ℕ) : V ↪ ℕ × V := ⟨fun x => (t, x), fun x y h => by simpa using h⟩

omit [DecidableEq V] in
theorem wmEmbed_support {t : ℕ} {f : V → ℝ} {F : Finset V} (hF : ∀ x, f x ≠ 0 → x ∈ F) :
    ∀ a, wmEmbed t f a ≠ 0 → a ∈ F.map (wmEmb t) := by
  intro a ha
  unfold wmEmbed at ha
  split_ifs at ha with h
  · rw [Finset.mem_map]
    exact ⟨a.2, hF _ ha, Prod.ext (by exact h.symm) rfl⟩
  · exact absurd rfl ha

omit [DecidableEq V] in
theorem sum_map_wmEmb (t : ℕ) (F : Finset V) (g : ℕ × V → ℝ) :
    ∑ a ∈ F.map (wmEmb t), g a = ∑ x ∈ F, g (t, x) := by
  rw [Finset.sum_map]
  rfl

/-- Theorem 2.6, critical case, under `(WM_{p,α})`: for every `s ≥ 1`,
`‖f‖_a ≤ C 𝒩_{p,s}(f)^{1-e/a} ‖f‖_e^{e/a}`, with `C` independent of `s`. -/
theorem gn_critical_WM {k : ℕ → V → V → ℝ≥0∞} (hk : IsAveraging m k)
    {p α δ CU m₀ a e : ℝ} (hp : 1 ≤ p) (hα : 0 < α) (hcrit : p * α = δ) (he : 0 < e)
    (hea : e < a) (hCU : 0 < CU)
    (hU : ∀ n : ℕ, 1 ≤ n → ∀ x y, k n x y ≤ ENNReal.ofReal (CU * (n : ℝ) ^ (-δ)))
    (hm₀ : 0 < m₀) (hm : ∀ x, m₀ ≤ (m x : ℝ)) (hW : WeakMonotone m k p α) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : V → ℝ, MemEllp m p f → ∀ s : ℕ, 1 ≤ s →
      ellpNorm m a f ≤ C * Nfun m k p s f ^ (1 - e / a) * ellpNorm m e f ^ (e / a) := by
  have hp0 : 0 < p := by linarith
  have hδ : 0 ≤ δ := by rw [← hcrit]; exact (mul_pos hp0 hα).le
  obtain ⟨C, hC, h⟩ := gn_critical (wmStack_isAveraging hk) hp hα hcrit he hea hCU
    (wmStack_ultra hδ hU) hm₀ (wmMass_lower hm) (propP_wmStack hp hα.le hW)
  refine ⟨C, hC, fun f hf s hs => ?_⟩
  have h1 := h _ (memEllp_wmEmbed hp0 (s - 1) hf)
  rwa [ellpNorm_wmEmbed (p := a) (by linarith), ellpNorm_wmEmbed he,
    Nfun_wmEmbed_one k hp0 hs] at h1

omit [DecidableEq V] in
/-- Theorem 2.6, supercritical case, under `(WM_{p,α})`, uniformly in `s ≥ 1`. -/
theorem gn_of_P_super_WM {k : ℕ → V → V → ℝ≥0∞} (hk : IsAveraging m k)
    {p α δ CU m₀ b a : ℝ} (hp : 1 ≤ p) (hα : 0 < α) (hδ : 0 < δ) (hsup : δ < p * α) (hb : 0 < b)
    (hab : b < a) (hCU : 0 < CU)
    (hU : ∀ n : ℕ, 1 ≤ n → ∀ x y, k n x y ≤ ENNReal.ofReal (CU * (n : ℝ) ^ (-δ)))
    (hm₀ : 0 < m₀) (hm : ∀ x, m₀ ≤ (m x : ℝ)) (hW : WeakMonotone m k p α) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : V → ℝ, MemEllp m p f → ∀ s : ℕ, 1 ≤ s →
      ellpNorm m a f ≤ C * Nfun m k p s f ^ (p * δ / (p * δ + b * (p * α - δ)) * (1 - b / a)) *
        ellpNorm m b f ^ (1 - p * δ / (p * δ + b * (p * α - δ)) * (1 - b / a)) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨C, hC, h⟩ := gn_of_P_super (wmStack_isAveraging hk) hp hα hδ hsup hb hab hCU
    (wmStack_ultra hδ.le hU) hm₀ (wmMass_lower hm) (propP_wmStack hp hα.le hW)
  refine ⟨C, hC, fun f hf s hs => ?_⟩
  have h1 := h _ (memEllp_wmEmbed hp0 (s - 1) hf)
  rwa [ellpNorm_wmEmbed (p := a) (by linarith), ellpNorm_wmEmbed hb,
    Nfun_wmEmbed_one k hp0 hs] at h1

/-- Corollary 2.7 (ii), Nash inequality, under `(WM_{p,α})`,
uniformly in `s ≥ 1`. -/
theorem nash_of_P_WM {k : ℕ → V → V → ℝ≥0∞} (hk : IsAveraging m k)
    {p α δ CU m₀ : ℝ} (hp : 1 < p) (hα : 0 < α) (hδ : 0 < δ) (hCU : 0 < CU)
    (hU : ∀ n : ℕ, 1 ≤ n → ∀ x y, k n x y ≤ ENNReal.ofReal (CU * (n : ℝ) ^ (-δ)))
    (hm₀ : 0 < m₀) (hm : ∀ x, m₀ ≤ (m x : ℝ)) (hW : WeakMonotone m k p α) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : V → ℝ, MemEllp m p f → ∀ s : ℕ, 1 ≤ s →
      ellpNorm m p f ≤ C * Nfun m k p s f ^ ((p - 1) * δ / (p * (α + δ) - δ)) *
        ellpNorm m 1 f ^ (1 - (p - 1) * δ / (p * (α + δ) - δ)) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨C, hC, h⟩ := nash_of_P (wmStack_isAveraging hk) hp hα hδ hCU
    (wmStack_ultra hδ.le hU) hm₀ (wmMass_lower hm) (propP_wmStack hp.le hα.le hW)
  refine ⟨C, hC, fun f hf s hs => ?_⟩
  have h1 := h _ (memEllp_wmEmbed hp0 (s - 1) hf)
  rwa [ellpNorm_wmEmbed hp0, ellpNorm_wmEmbed one_pos, Nfun_wmEmbed_one k hp0 hs] at h1

/-- Theorem 2.6, `b = ∞`, `pα < δ`, under `(WM_{p,α})`, uniformly in `s ≥ 1`. -/
theorem gn_of_P_sup_WM {k : ℕ → V → V → ℝ≥0∞} (hk : IsAveraging m k) {p α δ CU m₀ a : ℝ}
    (hp : 1 ≤ p) (hα : 0 < α) (hpαδ : p * α < δ) (hCU : 0 < CU)
    (hU : ∀ n : ℕ, 1 ≤ n → ∀ x y, k n x y ≤ ENNReal.ofReal (CU * (n : ℝ) ^ (-δ)))
    (hm₀ : 0 < m₀) (hm : ∀ x, m₀ ≤ (m x : ℝ)) (hW : WeakMonotone m k p α)
    (ha : p * δ / (δ - p * α) ≤ a) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : V → ℝ, MemEllp m p f → ∀ s : ℕ, 1 ≤ s →
      ellpNorm m a f ≤ C * supNorm f ^ (1 - p * δ / (δ - p * α) / a) *
        Nfun m k p s f ^ (p * δ / (δ - p * α) / a) := by
  have hp0 : 0 < p := by linarith
  have hδ : 0 < δ := lt_trans (mul_pos hp0 hα) hpαδ
  have ha0 : 0 < a := lt_of_lt_of_le (div_pos (mul_pos hp0 hδ) (by linarith)) ha
  obtain ⟨C, hC, h⟩ := gn_of_P_sup (wmStack_isAveraging hk) hp hα hpαδ hCU
    (wmStack_ultra hδ.le hU) hm₀ (wmMass_lower hm) (propP_wmStack hp hα.le hW) ha
  refine ⟨C, hC, fun f hf s hs => ?_⟩
  have h1 := h _ (memEllp_wmEmbed hp0 (s - 1) hf)
  rwa [ellpNorm_wmEmbed ha0, supNorm_wmEmbed, Nfun_wmEmbed_one k hp0 hs] at h1

omit [DecidableEq V] in
/-- Corollary 2.7(iv), supercritical case, under `(WM_{p,α})`, uniformly in `s ≥ 1`. -/
theorem linfty_of_P_super_WM {k : ℕ → V → V → ℝ≥0∞} (hk : IsAveraging m k)
    {p α δ CU m₀ b : ℝ} (hp : 1 ≤ p) (hα : 0 < α) (hδ : 0 < δ) (hsup : δ < p * α) (hb : 0 < b)
    (hCU : 0 < CU)
    (hU : ∀ n : ℕ, 1 ≤ n → ∀ x y, k n x y ≤ ENNReal.ofReal (CU * (n : ℝ) ^ (-δ)))
    (hm₀ : 0 < m₀) (hm : ∀ x, m₀ ≤ (m x : ℝ)) (hW : WeakMonotone m k p α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : V → ℝ, MemEllp m p f → MemEllp m b f → ∀ s : ℕ, 1 ≤ s →
      Nfun m k p s f ≠ ⊤ → ∀ x,
      |f x| ≤ C * (Nfun m k p s f).toReal ^ (p * δ / (p * δ + b * (p * α - δ))) *
        (ellpNorm m b f).toReal ^ (1 - p * δ / (p * δ + b * (p * α - δ))) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨C, hC0, h⟩ := linfty_of_P_super (wmStack_isAveraging hk) hp hα hδ hsup hb hCU
    (wmStack_ultra hδ.le hU) hm₀ (wmMass_lower hm) (propP_wmStack hp hα.le hW)
  refine ⟨C, hC0, fun f hf hfb s hs hN x => ?_⟩
  have h1 := h _ (memEllp_wmEmbed hp0 (s - 1) hf) (memEllp_wmEmbed hb (s - 1) hfb)
    (by rw [Nfun_wmEmbed_one k hp0 hs]; exact hN) (s - 1, x)
  rwa [wmEmbed_self, ellpNorm_wmEmbed hb, Nfun_wmEmbed_one k hp0 hs] at h1

/-- Corollary 2.7(iv), critical case `p = 1`, `α = δ`, under `(WM_{1,α})`,
uniformly in `s ≥ 1`. -/
theorem linfty_of_P_critical_WM [Countable V] {k : ℕ → V → V → ℝ≥0∞} (hk : IsAveraging m k)
    {α CU m₀ : ℝ} (hα : 0 < α) (hCU : 0 < CU)
    (hU : ∀ n : ℕ, 1 ≤ n → ∀ x y, k n x y ≤ ENNReal.ofReal (CU * (n : ℝ) ^ (-α)))
    (hm₀ : 0 < m₀) (hm : ∀ x, m₀ ≤ (m x : ℝ)) (hW : WeakMonotone m k 1 α) :
    ∃ C : ℝ≥0, ∀ f : V → ℝ, MemEllp m 1 f → ∀ s : ℕ, 1 ≤ s → ∀ x,
      ENNReal.ofReal |f x| ≤ C * Nfun m k 1 s f := by
  obtain ⟨C, h⟩ := linfty_of_P_critical (wmStack_isAveraging hk) hα hCU
    (wmStack_ultra hα.le hU) hm₀ (wmMass_lower hm) (propP_wmStack le_rfl hα.le hW)
  refine ⟨C, fun f hf s hs x => ?_⟩
  have h1 := h _ (memEllp_wmEmbed one_pos (s - 1) hf) (s - 1, x)
  rwa [wmEmbed_self, Nfun_wmEmbed_one k one_pos hs] at h1

/-- Theorem 2.6, `b = ∞`, critical case `p = 1`, under `(WM_{1,α})`. -/
theorem linfty_of_P_critical_interp_WM [Countable V] {k : ℕ → V → V → ℝ≥0∞}
    (hk : IsAveraging m k) {α CU m₀ θ : ℝ} (hα : 0 < α) (hCU : 0 < CU)
    (hU : ∀ n : ℕ, 1 ≤ n → ∀ x y, k n x y ≤ ENNReal.ofReal (CU * (n : ℝ) ^ (-α)))
    (hm₀ : 0 < m₀) (hm : ∀ x, m₀ ≤ (m x : ℝ)) (hW : WeakMonotone m k 1 α) (hθ0 : 0 < θ)
    (hθ1 : θ ≤ 1) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : V → ℝ, MemEllp m 1 f → ∀ s : ℕ, 1 ≤ s →
      supNorm f ≤ C * supNorm f ^ (1 - θ) * Nfun m k 1 s f ^ θ := by
  obtain ⟨C, hC, h⟩ := linfty_of_P_critical_interp (wmStack_isAveraging hk) hα hCU
    (wmStack_ultra hα.le hU) hm₀ (wmMass_lower hm) (propP_wmStack le_rfl hα.le hW) hθ0 hθ1
  refine ⟨C, hC, fun f hf s hs => ?_⟩
  have h1 := h _ (memEllp_wmEmbed one_pos (s - 1) hf)
  rwa [supNorm_wmEmbed, Nfun_wmEmbed_one k one_pos hs] at h1

/-- Corollary 2.7(iv), under `(WM_{p,α})`, uniformly in `s ≥ 1`. -/
theorem linfty_supported_of_P_WM {k : ℕ → V → V → ℝ≥0∞} (hk : IsAveraging m k)
    {p α δ CU m₀ : ℝ} (hp : 1 ≤ p) (hα : 0 < α) (hδ : 0 < δ) (hsup : δ < p * α) (hCU : 0 < CU)
    (hU : ∀ n : ℕ, 1 ≤ n → ∀ x y, k n x y ≤ ENNReal.ofReal (CU * (n : ℝ) ^ (-δ)))
    (hm₀ : 0 < m₀) (hm : ∀ x, m₀ ≤ (m x : ℝ)) (hW : WeakMonotone m k p α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : V → ℝ) (F : Finset V), (∀ y, f y ≠ 0 → y ∈ F) →
      ∀ s : ℕ, 1 ≤ s → Nfun m k p s f ≠ ⊤ → ∀ x,
      |f x| ≤ C * (Nfun m k p s f).toReal * (∑ y ∈ F, (m y : ℝ)) ^ (α / δ - 1 / p) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨C, hC0, h⟩ := linfty_supported_of_P (wmStack_isAveraging hk) hp hα hδ hsup hCU
    (wmStack_ultra hδ.le hU) hm₀ (wmMass_lower hm) (propP_wmStack hp hα.le hW)
  refine ⟨C, hC0, fun f F hF s hs hN x => ?_⟩
  have h1 := h (wmEmbed (s - 1) f) (F.map (wmEmb (s - 1))) (wmEmbed_support hF)
    (by rw [Nfun_wmEmbed_one k hp0 hs]; exact hN) (s - 1, x)
  rw [wmEmbed_self, Nfun_wmEmbed_one k hp0 hs, sum_map_wmEmb] at h1
  exact h1

omit [DecidableEq V] in
/-- Corollary 2.8, logarithmic estimate, under `(WM_{p,α})`. -/
theorem critical_logarithmic_WM {k : ℕ → V → V → ℝ≥0∞} (hk : IsAveraging m k)
    {p α δ CU m₀ : ℝ} (hp : 1 < p) (hα : 0 < α) (hcrit : p * α = δ) (hCU : 0 < CU)
    (hU : ∀ n : ℕ, 1 ≤ n → ∀ x y, k n x y ≤ ENNReal.ofReal (CU * (n : ℝ) ^ (-δ)))
    (hm₀ : 0 < m₀) (hm : ∀ x, m₀ ≤ (m x : ℝ)) (hW : WeakMonotone m k p α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : V → ℝ) (F : Finset V), (∀ x, f x ≠ 0 → x ∈ F) →
      ∀ s : ℕ, 1 ≤ s → Nfun m k p s f ≠ ⊤ → ∀ x, f x ≠ 0 → |f x| ≤ C * (Nfun m k p s f).toReal *
        Real.log (Real.exp 1 * (∑ y ∈ F, (m y : ℝ)) / m₀) ^ ((p - 1) / p) := by
  have hp0 : 0 < p := by linarith
  have hδ : 0 ≤ δ := by rw [← hcrit]; exact (mul_pos hp0 hα).le
  obtain ⟨C, hC0, h⟩ := critical_logarithmic (wmStack_isAveraging hk) hp hα hcrit hCU
    (wmStack_ultra hδ hU) hm₀ (wmMass_lower hm) (propP_wmStack hp.le hα.le hW)
  refine ⟨C, hC0, fun f F hF s hs hN x hx => ?_⟩
  have h1 := h (wmEmbed (s - 1) f) (F.map (wmEmb (s - 1))) (wmEmbed_support hF)
    (by rw [Nfun_wmEmbed_one k hp0 hs]; exact hN) (s - 1, x) (by rw [wmEmbed_self]; exact hx)
  rw [wmEmbed_self, Nfun_wmEmbed_one k hp0 hs, sum_map_wmEmb] at h1
  exact h1

omit [DecidableEq V] in
/-- Corollary 2.8, exponential integrability, under `(WM_{p,α})`:
the constants `c, C` do not depend on `s ≥ 1`. -/
theorem trudinger_WM {k : ℕ → V → V → ℝ≥0∞} (hk : IsAveraging m k)
    {p α δ CU m₀ : ℝ} (hp : 1 < p) (hα : 0 < α) (hcrit : p * α = δ) (hCU : 0 < CU)
    (hU : ∀ n : ℕ, 1 ≤ n → ∀ x y, k n x y ≤ ENNReal.ofReal (CU * (n : ℝ) ^ (-δ)))
    (hm₀ : 0 < m₀) (hm : ∀ x, m₀ ≤ (m x : ℝ)) (hW : WeakMonotone m k p α) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ (f : V → ℝ) (F : Finset V), (∀ x, f x ≠ 0 → x ∈ F) →
      ∀ s : ℕ, 1 ≤ s → Nfun m k p s f ≠ ⊤ → 0 < (Nfun m k p s f).toReal →
      ∑ x ∈ F, Real.exp (c * (|f x| / (Nfun m k p s f).toReal) ^ (p / (p - 1))) * (m x : ℝ) ≤
        C * ∑ x ∈ F, (m x : ℝ) := by
  have hp0 : 0 < p := by linarith
  have hδ : 0 ≤ δ := by rw [← hcrit]; exact (mul_pos hp0 hα).le
  obtain ⟨c, C, hc, hC0, h⟩ := trudinger (wmStack_isAveraging hk) hp hα hcrit hCU
    (wmStack_ultra hδ hU) hm₀ (wmMass_lower hm) (propP_wmStack hp.le hα.le hW)
  refine ⟨c, C, hc, hC0, fun f F hF s hs hN hpos => ?_⟩
  have h1 := h (wmEmbed (s - 1) f) (F.map (wmEmb (s - 1))) (wmEmbed_support hF)
    (by rw [Nfun_wmEmbed_one k hp0 hs]; exact hN) (by rw [Nfun_wmEmbed_one k hp0 hs]; exact hpos)
  rw [Nfun_wmEmbed_one k hp0 hs, sum_map_wmEmb, sum_map_wmEmb] at h1
  simp only [wmEmbed_self] at h1
  exact h1

end AbstractGN

end WeakMono
