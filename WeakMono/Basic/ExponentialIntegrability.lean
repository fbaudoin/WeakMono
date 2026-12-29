import WeakMono.Basic.GagliardoNirenberg

/-!
# Exponential integrability at the critical exponent

Corollary 2.8 for finitely supported functions.
-/

open scoped ENNReal NNReal
open MeasureTheory

noncomputable section

namespace WeakMono

section AbstractGN

variable {V : Type} {m : V → ℝ≥0}

variable [DecidableEq V]

/-! ### Arithmetic slices and the Trudinger-type estimates (Corollary 2.8) -/

/-- The `k`-th arithmetic slice at step `h`: the part of `t` between `kh` and `(k+1)h`. -/
noncomputable def aslice (h : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  max ((k : ℝ) * h) (min t (((k : ℝ) + 1) * h)) - (k : ℝ) * h

theorem aslice_nonneg (h : ℝ) (k : ℕ) (t : ℝ) : 0 ≤ aslice h k t := by
  unfold aslice
  linarith [le_max_left ((k : ℝ) * h) (min t (((k : ℝ) + 1) * h))]

theorem aslice_le {h : ℝ} (hh : 0 ≤ h) (k : ℕ) (t : ℝ) : aslice h k t ≤ h := by
  unfold aslice
  have : max ((k : ℝ) * h) (min t (((k : ℝ) + 1) * h)) ≤ ((k : ℝ) + 1) * h :=
    max_le (by nlinarith) (min_le_right _ _)
  linarith

theorem aslice_eq_top {h : ℝ} (hh : 0 ≤ h) (k : ℕ) {t : ℝ} (ht : ((k : ℝ) + 1) * h ≤ t) :
    aslice h k t = h := by
  unfold aslice
  rw [min_eq_right ht, max_eq_right (by nlinarith)]
  ring

theorem lt_of_aslice_ne_zero {h : ℝ} (k : ℕ) {t : ℝ} (ht : aslice h k t ≠ 0) :
    (k : ℝ) * h < t := by
  by_contra hle
  push Not at hle
  apply ht
  unfold aslice
  have : min t (((k : ℝ) + 1) * h) ≤ (k : ℝ) * h := (min_le_left _ _).trans hle
  rw [max_eq_left this]
  ring

theorem aslice_mono (h : ℝ) (k : ℕ) {a b : ℝ} (hab : a ≤ b) : aslice h k a ≤ aslice h k b := by
  unfold aslice
  have : min a (((k : ℝ) + 1) * h) ≤ min b (((k : ℝ) + 1) * h) := min_le_min_right _ hab
  linarith [max_le_max_left ((k : ℝ) * h) this]

theorem sum_aslice {h : ℝ} (hh : 0 ≤ h) (t : ℝ) (K : ℕ) :
    ∑ k ∈ Finset.range K, aslice h k t = max 0 (min t ((K : ℝ) * h)) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih]
    unfold aslice
    push_cast
    have hK : 0 ≤ (K : ℝ) * h := by positivity
    rcases le_total t ((K : ℝ) * h) with h1 | h1
    · have h1' : t ≤ ((K : ℝ) + 1) * h := by nlinarith
      rw [min_eq_left h1, min_eq_left h1', max_eq_left h1]
      ring
    · rw [min_eq_right h1, max_eq_right hK]
      rcases le_total t (((K : ℝ) + 1) * h) with h2 | h2
      · rw [min_eq_left h2, max_eq_right h1, max_eq_right (by linarith)]
        ring
      · rw [min_eq_right h2, max_eq_right (by nlinarith), max_eq_right (by nlinarith)]
        ring

theorem sum_aslice_le {h : ℝ} (hh : 0 ≤ h) {p : ℝ} (hp : 1 ≤ p) (K : ℕ) (a b : ℝ) :
    ∑ k ∈ Finset.range K, ENNReal.ofReal |aslice h k a - aslice h k b| ^ p ≤
      ENNReal.ofReal |a - b| ^ p := by
  have hp0 : 0 < p := by linarith
  wlog hab : a ≤ b generalizing a b
  · have := this b a (le_of_not_ge hab)
    rwa [show (fun k => ENNReal.ofReal |aslice h k b - aslice h k a| ^ p) =
      fun k => ENNReal.ofReal |aslice h k a - aslice h k b| ^ p by
        funext k; rw [abs_sub_comm], abs_sub_comm] at this
  have hd : ∀ k, |aslice h k a - aslice h k b| = aslice h k b - aslice h k a := fun k => by
    rw [abs_sub_comm, abs_of_nonneg (by linarith [aslice_mono h k hab])]
  have hclampL : ∀ c lo : ℝ, max lo (min b c) - max lo (min a c) ≤ b - a := by
    intro c lo
    have h1 : min b c - min a c ≤ b - a := by
      simp only [min_def]; split_ifs <;> linarith
    have h2 : max lo (min b c) - max lo (min a c) ≤ min b c - min a c := by
      simp only [max_def]; split_ifs <;> linarith [min_le_min_right c hab]
    linarith
  have hdle : ∀ k, aslice h k b - aslice h k a ≤ b - a := fun k => by
    unfold aslice
    linarith [hclampL (((k : ℝ) + 1) * h) ((k : ℝ) * h)]
  have hsum : ∑ k ∈ Finset.range K, (aslice h k b - aslice h k a) ≤ b - a := by
    rw [Finset.sum_sub_distrib, sum_aslice hh, sum_aslice hh]
    linarith [hclampL ((K : ℝ) * h) 0]
  have hpt : ∀ k, ENNReal.ofReal |aslice h k a - aslice h k b| ^ p ≤
      ENNReal.ofReal ((b - a) ^ (p - 1)) * ENNReal.ofReal (aslice h k b - aslice h k a) := by
    intro k
    have hΔ0 : 0 ≤ aslice h k b - aslice h k a := by linarith [aslice_mono h k hab]
    rw [hd, ENNReal.ofReal_rpow_of_nonneg hΔ0 hp0.le,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (by linarith) _)]
    apply ENNReal.ofReal_le_ofReal
    calc (aslice h k b - aslice h k a) ^ p
        = (aslice h k b - aslice h k a) ^ (p - 1) * (aslice h k b - aslice h k a) := by
          rw [← Real.rpow_add_one' hΔ0 (by linarith), sub_add_cancel]
      _ ≤ (b - a) ^ (p - 1) * (aslice h k b - aslice h k a) :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hΔ0 (hdle k) (by linarith)) hΔ0
  calc ∑ k ∈ Finset.range K, ENNReal.ofReal |aslice h k a - aslice h k b| ^ p
      ≤ ∑ k ∈ Finset.range K, ENNReal.ofReal ((b - a) ^ (p - 1)) *
          ENNReal.ofReal (aslice h k b - aslice h k a) := Finset.sum_le_sum fun k _ => hpt k
    _ = ENNReal.ofReal ((b - a) ^ (p - 1)) *
          ENNReal.ofReal (∑ k ∈ Finset.range K, (aslice h k b - aslice h k a)) := by
        rw [← Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun k _ => by
          linarith [aslice_mono h k hab])]
    _ ≤ ENNReal.ofReal ((b - a) ^ (p - 1)) * ENNReal.ofReal (b - a) := by
        gcongr
    _ = ENNReal.ofReal |a - b| ^ p := by
        rw [abs_sub_comm, abs_of_nonneg (by linarith),
          ← ENNReal.ofReal_mul (Real.rpow_nonneg (by linarith) _),
          ENNReal.ofReal_rpow_of_nonneg (by linarith) hp0.le, ← Real.rpow_add_one' (by linarith)
            (by linarith), sub_add_cancel]

omit [DecidableEq V] in
theorem sum_Nfun_aslice_le (k : ℕ → V → V → ℝ≥0∞) {h : ℝ} (hh : 0 ≤ h) {p : ℝ} (hp : 1 ≤ p)
    (K n : ℕ) (f : V → ℝ) :
    ∑ j ∈ Finset.range K, Nfun m k p n (fun x => aslice h j (f x)) ^ p ≤ Nfun m k p n f ^ p := by
  have hp0 : 0 < p := by linarith
  have hpow : ∀ g : V → ℝ, Nfun m k p n g ^ p = ∑' x, ∑' y, ENNReal.ofReal |g x - g y| ^ p *
      (k n x y * (m x : ℝ≥0∞) * (m y : ℝ≥0∞)) := fun g => by
    rw [Nfun, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
  simp_rw [hpow]
  rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  refine tsum_le_tsum fun x => ?_
  rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  refine tsum_le_tsum fun y => ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (sum_aslice_le hh hp K (f x) (f y)) (zero_le)

theorem prod_le_avg_pow (K : ℕ) (hK : 1 ≤ K) (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i) :
    ∏ i ∈ Finset.range K, z i ≤ ((∑ i ∈ Finset.range K, z i) / K) ^ K := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hw : ∑ i ∈ Finset.range K, (1 / (K : ℝ)) = 1 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
  have h := Real.geom_mean_le_arith_mean_weighted (Finset.range K) (fun _ => 1 / (K : ℝ)) z
    (fun _ _ => by positivity) hw (fun i _ => hz i)
  have e1 : ∏ i ∈ Finset.range K, z i = (∏ i ∈ Finset.range K, z i ^ (1 / (K : ℝ))) ^ K := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hz i), one_div_mul_cancel hK0.ne', Real.rpow_one]
  have e2 : ∑ i ∈ Finset.range K, 1 / (K : ℝ) * z i = (∑ i ∈ Finset.range K, z i) / K := by
    rw [← Finset.mul_sum]
    ring
  rw [e1]
  rw [e2] at h
  exact pow_le_pow_left₀ (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hz i) _) h K

omit [DecidableEq V] in
/-- Distribution estimate behind Corollary 2.8 (critical case `pα = δ`): for
`g ≥ 0` supported in a finite `F`, every `t > 0` and every integer `K ≥ 1`,
`m(g ≥ t) ≤ m(F) (C 𝒩_{p,1}(g)^p K^{p-1} / t^p)^K`. Proof: the level estimate on the `K`
arithmetic slices of `g` at step `t/K`, multiplied together, and AM–GM with
`∑_j 𝒩(g_j)^p ≤ 𝒩(g)^p`. -/
theorem trudinger_distribution {k : ℕ → V → V → ℝ≥0∞} (hk : IsAveraging m k)
    {p α δ CU m₀ : ℝ} (hp : 1 ≤ p) (hα : 0 < α) (hcrit : p * α = δ) (hCU : 0 < CU)
    (hU : ∀ n : ℕ, 1 ≤ n → ∀ x y, k n x y ≤ ENNReal.ofReal (CU * (n : ℝ) ^ (-δ)))
    (hm₀ : 0 < m₀) (hm : ∀ x, m₀ ≤ (m x : ℝ)) (hP : PropP m k p α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : V → ℝ) (F : Finset V), (∀ x, 0 ≤ g x) → (∀ x, g x ≠ 0 → x ∈ F) →
      Nfun m k p 1 g ≠ ⊤ → ∀ t : ℝ, 0 < t → ∀ K : ℕ, 1 ≤ K →
        ∑ x ∈ F.filter (fun x => t ≤ g x), (m x : ℝ) ≤
          (∑ x ∈ F, (m x : ℝ)) *
            (C * (Nfun m k p 1 g).toReal ^ p * (K : ℝ) ^ (p - 1) / t ^ p) ^ K := by
  have hp0 : 0 < p := by linarith
  have hδ : 0 < δ := by rw [← hcrit]; positivity
  obtain ⟨C₀, hC₀0, hlev⟩ := level_estimate hk hp hα hδ hCU hU hm₀ hm hP
  have hs1 : p * α / δ = 1 := by rw [hcrit, div_self hδ.ne']
  refine ⟨C₀, hC₀0, fun g F hg0 hgF hN t ht K hK => ?_⟩
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  set h := t / K with hh
  have hh0 : 0 < h := div_pos ht hK0
  set A : ℕ → ℝ := fun j => ∑ x ∈ F.filter (fun x => (j : ℝ) * h ≤ g x), (m x : ℝ) with hA
  have hA0 : ∀ j, 0 ≤ A j := fun j => Finset.sum_nonneg fun x _ => by positivity
  set S : ℕ → V → ℝ := fun j x => aslice h j (g x) with hS
  have hNS : ∀ j, Nfun m k p 1 (S j) ≤ Nfun m k p 1 g := by
    intro j
    have h1 := sum_Nfun_aslice_le (m := m) k hh0.le hp (j + 1) 1 g
    have h2 : Nfun m k p 1 (S j) ^ p ≤ Nfun m k p 1 g ^ p :=
      le_trans (Finset.single_le_sum (f := fun i => Nfun m k p 1 (fun x => aslice h i (g x)) ^ p)
        (fun _ _ => zero_le) (Finset.mem_range.mpr (Nat.lt_succ_self j))) h1
    exact (ENNReal.rpow_le_rpow_iff hp0).mp h2
  have hNSt : ∀ j, Nfun m k p 1 (S j) ≠ ⊤ := fun j => ne_top_of_le_ne_top hN (hNS j)
  set Nj : ℕ → ℝ := fun j => (Nfun m k p 1 (S j)).toReal with hNj
  have hNj0 : ∀ j, 0 ≤ Nj j := fun j => ENNReal.toReal_nonneg
  -- one step
  have hstep : ∀ j, h ^ p * A (j + 1) ≤ C₀ * A j * Nj j ^ p := by
    intro j
    set Fj := F.filter (fun x => (j : ℝ) * h < g x) with hFj
    have hl := hlev (S j) Fj h hh0 (fun x => aslice_nonneg _ _ _) (fun x => aslice_le hh0.le j _)
      (fun x hx => by
        have h1 := lt_of_aslice_ne_zero j hx
        refine Finset.mem_filter.mpr ⟨hgF x ?_, h1⟩
        have : 0 ≤ (j : ℝ) * h := by positivity
        exact (lt_of_le_of_lt this h1).ne')
    rw [hs1, Real.rpow_one] at hl
    have hsub1 : A (j + 1) ≤ ∑ x ∈ Fj.filter (fun x => h ≤ S j x), (m x : ℝ) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ => by positivity
      intro x hx
      obtain ⟨hxF, hxl⟩ := Finset.mem_filter.mp hx
      push_cast at hxl
      have hlt : (j : ℝ) * h < g x := by nlinarith
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hxF, hlt⟩, ?_⟩
      rw [hS]
      exact (aslice_eq_top hh0.le j hxl).ge
    have hsub2 : ∑ x ∈ Fj, (m x : ℝ) ≤ A j := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ => by positivity
      intro x hx
      obtain ⟨hxF, hxl⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hxF, hxl.le⟩
    have hNp : Nfun m k p 1 (S j) ^ p = ENNReal.ofReal (Nj j ^ p) := by
      rw [hNj, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp0.le,
        ENNReal.ofReal_toReal (hNSt j)]
    rw [hNp, ← ENNReal.ofReal_mul (by positivity)] at hl
    have hl' := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hl
    calc h ^ p * A (j + 1) ≤ h ^ p * ∑ x ∈ Fj.filter (fun x => h ≤ S j x), (m x : ℝ) :=
          mul_le_mul_of_nonneg_left hsub1 (by positivity)
      _ ≤ C₀ * (∑ x ∈ Fj, (m x : ℝ)) * Nj j ^ p := hl'
      _ ≤ C₀ * A j * Nj j ^ p := by gcongr
  -- iterate
  have hiter : ∀ J, A J ≤ A 0 * ∏ i ∈ Finset.range J, (C₀ * Nj i ^ p / h ^ p) := by
    intro J
    induction J with
    | zero => simp
    | succ J ih =>
      rw [Finset.prod_range_succ]
      have h1 := hstep J
      have hhp : 0 < h ^ p := by positivity
      have h2 : A (J + 1) ≤ A J * (C₀ * Nj J ^ p / h ^ p) := by
        rw [mul_div_assoc', le_div_iff₀ hhp]
        nlinarith
      calc A (J + 1) ≤ A J * (C₀ * Nj J ^ p / h ^ p) := h2
        _ ≤ (A 0 * ∏ i ∈ Finset.range J, (C₀ * Nj i ^ p / h ^ p)) * (C₀ * Nj J ^ p / h ^ p) :=
            mul_le_mul_of_nonneg_right ih (by positivity)
        _ = _ := by ring
  -- AM–GM and the truncation property
  have hsumN : ∑ i ∈ Finset.range K, Nj i ^ p ≤ (Nfun m k p 1 g).toReal ^ p := by
    have h1 := sum_Nfun_aslice_le (m := m) k hh0.le hp K 1 g
    have e : ∀ i, Nfun m k p 1 (fun x => aslice h i (g x)) ^ p = ENNReal.ofReal (Nj i ^ p) := by
      intro i
      rw [hNj, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp0.le,
        ENNReal.ofReal_toReal (hNSt i)]
    simp_rw [e] at h1
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity),
      ← ENNReal.ofReal_toReal hN, ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp0.le] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
  have hprod : ∏ i ∈ Finset.range K, (C₀ * Nj i ^ p / h ^ p) ≤
      (C₀ * (Nfun m k p 1 g).toReal ^ p * (K : ℝ) ^ (p - 1) / t ^ p) ^ K := by
    have hg := prod_le_avg_pow K hK (fun i => C₀ * Nj i ^ p / h ^ p) (fun i => by positivity)
    refine hg.trans (pow_le_pow_left₀ (by positivity) ?_ K)
    have hKh : (K : ℝ) * h ^ p = t ^ p / (K : ℝ) ^ (p - 1) := by
      rw [hh, Real.div_rpow ht.le hK0.le, Real.rpow_sub hK0, Real.rpow_one]
      field_simp
    calc (∑ i ∈ Finset.range K, C₀ * Nj i ^ p / h ^ p) / K
        = C₀ * (∑ i ∈ Finset.range K, Nj i ^ p) / ((K : ℝ) * h ^ p) := by
          rw [← Finset.sum_div, ← Finset.mul_sum, div_div, mul_comm (h ^ p)]
      _ ≤ C₀ * (Nfun m k p 1 g).toReal ^ p / ((K : ℝ) * h ^ p) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsumN hC₀0) (by positivity)
      _ = C₀ * (Nfun m k p 1 g).toReal ^ p * (K : ℝ) ^ (p - 1) / t ^ p := by
          rw [hKh]
          have : (0 : ℝ) < (K : ℝ) ^ (p - 1) := by positivity
          have : (0 : ℝ) < t ^ p := by positivity
          field_simp
  have hA0F : A 0 ≤ ∑ x ∈ F, (m x : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun x _ _ => by positivity
  have hKt : (K : ℝ) * h = t := by rw [hh]; field_simp
  calc ∑ x ∈ F.filter (fun x => t ≤ g x), (m x : ℝ) = A K := by rw [hA]; simp only [hKt]
    _ ≤ A 0 * ∏ i ∈ Finset.range K, (C₀ * Nj i ^ p / h ^ p) := hiter K
    _ ≤ (∑ x ∈ F, (m x : ℝ)) *
          (C₀ * (Nfun m k p 1 g).toReal ^ p * (K : ℝ) ^ (p - 1) / t ^ p) ^ K :=
        mul_le_mul hA0F hprod (Finset.prod_nonneg fun i _ => by positivity)
          (Finset.sum_nonneg fun x _ => by positivity)

omit [DecidableEq V] in
/-- `eq:abstract-critical-logarithmic` (critical case `pα = δ`, `p > 1`): if
`supp f ⊆ F` (finite), then `‖f‖_∞ ≤ C 𝒩_{p,1}(f) [log(e m(F)/m_*)]^{1-1/p}`. From
`trudinger_distribution` with `K = ⌈2 log(e m(F)/m_*)⌉`. -/
theorem critical_logarithmic {k : ℕ → V → V → ℝ≥0∞} (hk : IsAveraging m k)
    {p α δ CU m₀ : ℝ} (hp : 1 < p) (hα : 0 < α) (hcrit : p * α = δ) (hCU : 0 < CU)
    (hU : ∀ n : ℕ, 1 ≤ n → ∀ x y, k n x y ≤ ENNReal.ofReal (CU * (n : ℝ) ^ (-δ)))
    (hm₀ : 0 < m₀) (hm : ∀ x, m₀ ≤ (m x : ℝ)) (hP : PropP m k p α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : V → ℝ) (F : Finset V), (∀ x, f x ≠ 0 → x ∈ F) →
      Nfun m k p 1 f ≠ ⊤ → ∀ x, f x ≠ 0 → |f x| ≤ C * (Nfun m k p 1 f).toReal *
        Real.log (Real.exp 1 * (∑ y ∈ F, (m y : ℝ)) / m₀) ^ ((p - 1) / p) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨C₀, hC₀0, hD⟩ := trudinger_distribution hk hp.le hα hcrit hCU hU hm₀ hm hP
  refine ⟨(Real.exp 1 * C₀) ^ (1 / p) * 3, by positivity, fun f F hF hN x hx => ?_⟩
  set g : V → ℝ := fun y => |f y| with hgdef
  have hg0 : ∀ y, 0 ≤ g y := fun y => abs_nonneg _
  have hgF : ∀ y, g y ≠ 0 → y ∈ F := fun y hy => hF y (by simpa [hgdef] using hy)
  have hNg : Nfun m k p 1 g ≤ Nfun m k p 1 f := by
    have h := Nfun_comp_le (m := m) k (p := p) hp0 lipschitzWith_one_norm 1 f
    have e' : (fun x : ℝ => ‖x‖) ∘ f = g := by
      funext y
      simp [hgdef, Real.norm_eq_abs]
    rw [e', ENNReal.coe_one, one_mul] at h
    exact h
  have hNgt : Nfun m k p 1 g ≠ ⊤ := ne_top_of_le_ne_top hN hNg
  set N := (Nfun m k p 1 g).toReal with hNdef
  have hNN : N ≤ (Nfun m k p 1 f).toReal := ENNReal.toReal_mono hN hNg
  have hN0 : 0 ≤ N := ENNReal.toReal_nonneg
  set mF := ∑ y ∈ F, (m y : ℝ) with hmF
  have hxF : x ∈ F := hF x hx
  set t := |f x| with ht
  have ht0 : 0 < t := abs_pos.mpr hx
  have hmx : m₀ ≤ (m x : ℝ) := hm x
  have hmxF : (m x : ℝ) ≤ mF := Finset.single_le_sum (f := fun y => (m y : ℝ))
    (fun _ _ => by positivity) hxF
  have hmF0 : 0 < mF := lt_of_lt_of_le hm₀ (hmx.trans hmxF)
  have he1 : 1 < Real.exp 1 := by
    have := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
    linarith
  have hy0 : 0 < Real.exp 1 * mF / m₀ := by positivity
  set L := Real.log (Real.exp 1 * mF / m₀) with hL
  have hL1 : 1 ≤ L := by
    rw [hL, Real.le_log_iff_exp_le hy0, le_div_iff₀ hm₀]
    nlinarith [Real.exp_pos 1]
  set K := ⌈2 * L⌉₊ with hK
  have hKge : 2 * L ≤ K := Nat.le_ceil _
  have hKlt : (K : ℝ) < 2 * L + 1 := Nat.ceil_lt_add_one (by linarith)
  have hK1 : 1 ≤ K := by
    have : (1 : ℝ) ≤ K := by linarith
    exact_mod_cast this
  have hK0 : (0 : ℝ) < K := by linarith
  have hDist := hD g F hg0 hgF hNgt t ht0 K hK1
  have hlow : m₀ ≤ ∑ y ∈ F.filter (fun y => t ≤ g y), (m y : ℝ) :=
    hmx.trans (Finset.single_le_sum (f := fun y => (m y : ℝ)) (fun _ _ => by positivity)
      (Finset.mem_filter.mpr ⟨hxF, le_refl _⟩))
  have hkey : t ^ p ≤ Real.exp 1 * C₀ * N ^ p * (K : ℝ) ^ (p - 1) := by
    by_contra hcon
    push Not at hcon
    set base := C₀ * N ^ p * (K : ℝ) ^ (p - 1) / t ^ p with hbase
    have htp : 0 < t ^ p := by positivity
    have hb0 : 0 ≤ base := by positivity
    have hb1 : base ≤ Real.exp (-1) := by
      rw [hbase, div_le_iff₀ htp, Real.exp_neg]
      have he := Real.exp_pos 1
      rw [inv_mul_eq_div, le_div_iff₀ he]
      linarith
    have h2L : Real.exp (2 * L) = (Real.exp 1 * mF / m₀) ^ 2 := by
      rw [show (2 : ℝ) * L = ((2 : ℕ) : ℝ) * L by norm_num, Real.exp_nat_mul, hL,
        Real.exp_log hy0]
    have hbK : base ^ K ≤ ((Real.exp 1 * mF / m₀) ^ 2)⁻¹ := by
      calc base ^ K ≤ Real.exp (-1) ^ K := pow_le_pow_left₀ hb0 hb1 K
        _ = Real.exp (-(K : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
        _ ≤ Real.exp (-(2 * L)) := Real.exp_le_exp.mpr (by linarith)
        _ = ((Real.exp 1 * mF / m₀) ^ 2)⁻¹ := by rw [Real.exp_neg, h2L]
    have h3 : m₀ ≤ mF * ((Real.exp 1 * mF / m₀) ^ 2)⁻¹ :=
      hlow.trans (hDist.trans (mul_le_mul_of_nonneg_left hbK hmF0.le))
    have h4 : mF * ((Real.exp 1 * mF / m₀) ^ 2)⁻¹ < m₀ := by
      have e' : mF * ((Real.exp 1 * mF / m₀) ^ 2)⁻¹ = m₀ ^ 2 / (Real.exp 1 ^ 2 * mF) := by
        field_simp
      rw [e', div_lt_iff₀ (by positivity)]
      have hmm : m₀ ≤ mF := hmx.trans hmxF
      have he2 : 1 < Real.exp 1 ^ 2 := by nlinarith
      calc m₀ ^ 2 = m₀ * m₀ := by ring
        _ ≤ m₀ * mF := mul_le_mul_of_nonneg_left hmm hm₀.le
        _ < m₀ * (Real.exp 1 ^ 2 * mF) := by
            apply mul_lt_mul_of_pos_left _ hm₀
            nlinarith
    linarith
  have hroot : t ≤ (Real.exp 1 * C₀) ^ (1 / p) * N * (K : ℝ) ^ ((p - 1) / p) := by
    calc t = (t ^ p) ^ (1 / p) := by
          rw [← Real.rpow_mul ht0.le, mul_one_div_cancel hp0.ne', Real.rpow_one]
      _ ≤ (Real.exp 1 * C₀ * N ^ p * (K : ℝ) ^ (p - 1)) ^ (1 / p) :=
          Real.rpow_le_rpow (by positivity) hkey (by positivity)
      _ = (Real.exp 1 * C₀) ^ (1 / p) * N * (K : ℝ) ^ ((p - 1) / p) := by
          rw [Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hN0,
            ← Real.rpow_mul hK0.le, mul_one_div_cancel hp0.ne', Real.rpow_one]
          congr 2
          ring
  have hKL : (K : ℝ) ^ ((p - 1) / p) ≤ 3 * L ^ ((p - 1) / p) := by
    have hx0 : 0 ≤ (p - 1) / p := div_nonneg (by linarith) hp0.le
    have hx1 : (p - 1) / p ≤ 1 := by rw [div_le_one hp0]; linarith
    calc (K : ℝ) ^ ((p - 1) / p) ≤ (3 * L) ^ ((p - 1) / p) :=
          Real.rpow_le_rpow hK0.le (by linarith) hx0
      _ = 3 ^ ((p - 1) / p) * L ^ ((p - 1) / p) := Real.mul_rpow (by norm_num) (by linarith)
      _ ≤ 3 * L ^ ((p - 1) / p) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          calc (3 : ℝ) ^ ((p - 1) / p) ≤ 3 ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) hx1
            _ = 3 := Real.rpow_one 3
  calc t ≤ (Real.exp 1 * C₀) ^ (1 / p) * N * (K : ℝ) ^ ((p - 1) / p) := hroot
    _ ≤ (Real.exp 1 * C₀) ^ (1 / p) * (Nfun m k p 1 f).toReal * (3 * L ^ ((p - 1) / p)) := by
        gcongr
    _ = (Real.exp 1 * C₀) ^ (1 / p) * 3 * (Nfun m k p 1 f).toReal * L ^ ((p - 1) / p) := by ring

theorem geom_sum_le_inv {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∑ i ∈ Finset.range n, r ^ i ≤ (1 - r)⁻¹ := by
  rw [geom_sum_eq hr1.ne n]
  have h1 : 0 < 1 - r := by linarith
  have hrn : 0 ≤ r ^ n := pow_nonneg hr0 n
  rw [show (r ^ n - 1) / (r - 1) = (1 - r ^ n) / (1 - r) by
    rw [div_eq_div_iff (by linarith) (by linarith)]; ring, inv_eq_one_div]
  exact div_le_div_of_nonneg_right (by linarith) h1.le

omit [DecidableEq V] in
/-- `eq:abstract-Trudinger` (critical case `pα = δ`, `p > 1`): there are `c, C > 0` with
`∑_{x ∈ F} exp[c (|f(x)|/𝒩_{p,1}(f))^{p/(p-1)}] m(x) ≤ C m(F)` whenever `supp f ⊆ F`
(finite) and `0 < 𝒩_{p,1}(f) < ∞`. From `trudinger_distribution` at the levels
`t_n = 𝒩 (n/c)^{1-1/p}` with `K = n`. -/
theorem trudinger {k : ℕ → V → V → ℝ≥0∞} (hk : IsAveraging m k)
    {p α δ CU m₀ : ℝ} (hp : 1 < p) (hα : 0 < α) (hcrit : p * α = δ) (hCU : 0 < CU)
    (hU : ∀ n : ℕ, 1 ≤ n → ∀ x y, k n x y ≤ ENNReal.ofReal (CU * (n : ℝ) ^ (-δ)))
    (hm₀ : 0 < m₀) (hm : ∀ x, m₀ ≤ (m x : ℝ)) (hP : PropP m k p α) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ (f : V → ℝ) (F : Finset V), (∀ x, f x ≠ 0 → x ∈ F) →
      Nfun m k p 1 f ≠ ⊤ → 0 < (Nfun m k p 1 f).toReal →
      ∑ x ∈ F, Real.exp (c * (|f x| / (Nfun m k p 1 f).toReal) ^ (p / (p - 1))) * (m x : ℝ) ≤
        C * ∑ x ∈ F, (m x : ℝ) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  obtain ⟨C₀, hC₀0, hD⟩ := trudinger_distribution hk hp.le hα hcrit hCU hU hm₀ hm hP
  set q := p / (p - 1) with hq
  have hq0 : 0 < q := div_pos hp0 hp1
  have hpq : p / q = p - 1 := by rw [hq]; field_simp
  set c := (Real.exp (-2) / (C₀ + 1)) ^ (1 / (p - 1)) with hc
  have hc0 : 0 < c := by positivity
  have hcp : C₀ * c ^ (p - 1) ≤ Real.exp (-2) := by
    have e : c ^ (p - 1) = Real.exp (-2) / (C₀ + 1) := by
      rw [hc, ← Real.rpow_mul (by positivity), one_div_mul_cancel hp1.ne', Real.rpow_one]
    rw [e, mul_div_assoc']
    rw [div_le_iff₀ (by linarith)]
    nlinarith [Real.exp_pos (-2)]
  have he1 : 1 < Real.exp 1 := by
    have := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
    linarith
  set r := Real.exp (-1) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := by rw [hr]; exact Real.exp_lt_one_iff.mpr (by norm_num)
  refine ⟨c, Real.exp 1 * (1 + (1 - r)⁻¹), hc0, by positivity, fun f F hF hN hNpos => ?_⟩
  set Nf := (Nfun m k p 1 f).toReal with hNf
  set g : V → ℝ := fun y => |f y| with hgdef
  have hg0 : ∀ y, 0 ≤ g y := fun y => abs_nonneg _
  have hgF : ∀ y, g y ≠ 0 → y ∈ F := fun y hy => hF y (by simpa [hgdef] using hy)
  have hNg : Nfun m k p 1 g ≤ Nfun m k p 1 f := by
    have h := Nfun_comp_le (m := m) k (p := p) hp0 lipschitzWith_one_norm 1 f
    have e' : (fun x : ℝ => ‖x‖) ∘ f = g := by
      funext y
      simp [hgdef, Real.norm_eq_abs]
    rw [e', ENNReal.coe_one, one_mul] at h
    exact h
  have hNgt : Nfun m k p 1 g ≠ ⊤ := ne_top_of_le_ne_top hN hNg
  have hNN : (Nfun m k p 1 g).toReal ≤ Nf := ENNReal.toReal_mono hN hNg
  set mF := ∑ y ∈ F, (m y : ℝ) with hmF
  have hmF0 : 0 ≤ mF := Finset.sum_nonneg fun y _ => by positivity
  set v : V → ℝ := fun x => c * (g x / Nf) ^ q with hv
  have hv0 : ∀ x, 0 ≤ v x := fun x => by positivity
  set nx : V → ℕ := fun x => ⌊v x⌋₊ with hnx
  -- level sets
  have hlevel : ∀ n : ℕ, 1 ≤ n →
      ∑ x ∈ F.filter (fun x => n ≤ nx x), (m x : ℝ) ≤ mF * r ^ (2 * n) := by
    intro n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    set t := Nf * ((n : ℝ) / c) ^ (1 / q) with ht
    have ht0 : 0 < t := by positivity
    have hsub : ∑ x ∈ F.filter (fun x => n ≤ nx x), (m x : ℝ) ≤
        ∑ x ∈ F.filter (fun x => t ≤ g x), (m x : ℝ) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ => by positivity
      intro x hx
      obtain ⟨hxF, hxn⟩ := Finset.mem_filter.mp hx
      refine Finset.mem_filter.mpr ⟨hxF, ?_⟩
      have h1 : (n : ℝ) ≤ v x := le_trans (by exact_mod_cast hxn) (Nat.floor_le (hv0 x))
      have h2 : (n : ℝ) / c ≤ (g x / Nf) ^ q := by
        rw [div_le_iff₀ hc0]
        simp only [hv] at h1
        linarith
      have h3 : ((n : ℝ) / c) ^ (1 / q) ≤ g x / Nf := by
        calc ((n : ℝ) / c) ^ (1 / q) ≤ ((g x / Nf) ^ q) ^ (1 / q) :=
              Real.rpow_le_rpow (by positivity) h2 (by positivity)
          _ = g x / Nf := by
              rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hq0.ne', Real.rpow_one]
      rw [ht]
      rw [le_div_iff₀ hNpos] at h3
      linarith
    have hdist := hD g F hg0 hgF hNgt t ht0 n hn
    have hbase : C₀ * (Nfun m k p 1 g).toReal ^ p * (n : ℝ) ^ (p - 1) / t ^ p ≤ r ^ 2 := by
      have htp : t ^ p = Nf ^ p * ((n : ℝ) / c) ^ (p - 1) := by
        rw [ht, Real.mul_rpow hNpos.le (by positivity), ← Real.rpow_mul (by positivity)]
        congr 2
        rw [hq]
        field_simp
      rw [htp, div_le_iff₀ (by positivity)]
      have hr2 : r ^ 2 = Real.exp (-2) := by
        rw [hr, ← Real.exp_nat_mul]
        norm_num
      rw [hr2]
      have e2 : ((n : ℝ) / c) ^ (p - 1) = (n : ℝ) ^ (p - 1) / c ^ (p - 1) :=
        Real.div_rpow (by positivity) hc0.le _
      rw [e2]
      have hcp' : 0 < c ^ (p - 1) := by positivity
      have hNp : (Nfun m k p 1 g).toReal ^ p ≤ Nf ^ p :=
        Real.rpow_le_rpow ENNReal.toReal_nonneg hNN hp0.le
      have hnp : 0 < (n : ℝ) ^ (p - 1) := by positivity
      calc C₀ * (Nfun m k p 1 g).toReal ^ p * (n : ℝ) ^ (p - 1)
          ≤ C₀ * Nf ^ p * (n : ℝ) ^ (p - 1) := by gcongr
        _ = (C₀ * c ^ (p - 1)) * (Nf ^ p * ((n : ℝ) ^ (p - 1) / c ^ (p - 1))) := by
            field_simp
        _ ≤ Real.exp (-2) * (Nf ^ p * ((n : ℝ) ^ (p - 1) / c ^ (p - 1))) := by
            gcongr
    calc ∑ x ∈ F.filter (fun x => n ≤ nx x), (m x : ℝ)
        ≤ ∑ x ∈ F.filter (fun x => t ≤ g x), (m x : ℝ) := hsub
      _ ≤ mF * (C₀ * (Nfun m k p 1 g).toReal ^ p * (n : ℝ) ^ (p - 1) / t ^ p) ^ n := hdist
      _ ≤ mF * (r ^ 2) ^ n := by
          apply mul_le_mul_of_nonneg_left _ hmF0
          exact pow_le_pow_left₀ (by positivity) hbase n
      _ = mF * r ^ (2 * n) := by rw [pow_mul]
  -- pointwise exponential bound
  set M := F.sup nx with hM
  have hpt : ∀ x ∈ F, Real.exp (c * (|f x| / Nf) ^ q) ≤
      Real.exp 1 * ∑ n ∈ Finset.range (M + 1), (if n ≤ nx x then Real.exp 1 ^ n else 0) := by
    intro x hx
    have hnxM : nx x ≤ M := Finset.le_sup (f := nx) hx
    have h1 : c * (|f x| / Nf) ^ q < (nx x : ℝ) + 1 := Nat.lt_floor_add_one _
    calc Real.exp (c * (|f x| / Nf) ^ q) ≤ Real.exp ((nx x : ℝ) + 1) :=
          Real.exp_le_exp.mpr h1.le
      _ = Real.exp 1 * Real.exp 1 ^ nx x := by
          rw [Real.exp_add, ← Real.exp_nat_mul, mul_comm, mul_one]
      _ ≤ Real.exp 1 * ∑ n ∈ Finset.range (M + 1), (if n ≤ nx x then Real.exp 1 ^ n else 0) := by
          apply mul_le_mul_of_nonneg_left _ (Real.exp_pos 1).le
          refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun n =>
            if n ≤ nx x then Real.exp 1 ^ n else 0) (fun n _ => by positivity)
            (Finset.mem_range.mpr (Nat.lt_succ_of_le hnxM)))
          simp
  -- sum
  have hterm : ∀ n ∈ Finset.range (M + 1),
      Real.exp 1 ^ n * ∑ x ∈ F.filter (fun x => n ≤ nx x), (m x : ℝ) ≤
        mF * ((if n = 0 then 1 else 0) + r ^ n) := by
    intro n _
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [pow_zero, one_mul, ite_true]
      have : ∑ x ∈ F.filter (fun x => 0 ≤ nx x), (m x : ℝ) ≤ mF :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun x _ _ => by positivity
      nlinarith [pow_nonneg hr0 0]
    · rw [ite_eq_right hn.ne']
      have hl := hlevel n hn
      have hern : Real.exp 1 ^ n * r ^ (2 * n) = r ^ n := by
        rw [hr, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        push_cast
        ring
      calc Real.exp 1 ^ n * ∑ x ∈ F.filter (fun x => n ≤ nx x), (m x : ℝ)
          ≤ Real.exp 1 ^ n * (mF * r ^ (2 * n)) :=
            mul_le_mul_of_nonneg_left hl (by positivity)
        _ = mF * r ^ n := by rw [← hern]; ring
        _ ≤ mF * (0 + r ^ n) := by rw [zero_add]
  calc ∑ x ∈ F, Real.exp (c * (|f x| / Nf) ^ q) * (m x : ℝ)
      ≤ ∑ x ∈ F, Real.exp 1 *
          ∑ n ∈ Finset.range (M + 1), (if n ≤ nx x then Real.exp 1 ^ n else 0) * (m x : ℝ) :=
        Finset.sum_le_sum fun x hx => by
          rw [← Finset.sum_mul, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (hpt x hx) (by positivity)
    _ = Real.exp 1 * ∑ n ∈ Finset.range (M + 1),
          Real.exp 1 ^ n * ∑ x ∈ F.filter (fun x => n ≤ nx x), (m x : ℝ) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ => ?_
        split_ifs <;> simp
    _ ≤ Real.exp 1 * ∑ n ∈ Finset.range (M + 1), mF * ((if n = 0 then 1 else 0) + r ^ n) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (Real.exp_pos 1).le
    _ ≤ Real.exp 1 * (1 + (1 - r)⁻¹) * mF := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_eq' (Finset.range (M + 1)) 0,
          ite_eq_left (Finset.mem_range.mpr (Nat.succ_pos M))]
        have hg := geom_sum_le_inv hr0 hr1 (M + 1)
        have he0 : 0 ≤ Real.exp 1 * mF := by positivity
        calc Real.exp 1 * (mF * (1 + ∑ i ∈ Finset.range (M + 1), r ^ i))
            = Real.exp 1 * mF * (1 + ∑ i ∈ Finset.range (M + 1), r ^ i) := by ring
          _ ≤ Real.exp 1 * mF * (1 + (1 - r)⁻¹) := by gcongr
          _ = Real.exp 1 * (1 + (1 - r)⁻¹) * mF := by ring

/-- `eq:abstract-supported-GN` (supercritical `pα > δ`): if `supp f ⊆ F` (finite), then
`‖f‖_∞ ≤ C 𝒩_{p,1}(f) m(F)^{α/δ - 1/p}`. -/
theorem linfty_supported_of_P {k : ℕ → V → V → ℝ≥0∞} (hk : IsAveraging m k)
    {p α δ CU m₀ : ℝ} (hp : 1 ≤ p) (hα : 0 < α) (hδ : 0 < δ) (hsup : δ < p * α) (hCU : 0 < CU)
    (hU : ∀ n : ℕ, 1 ≤ n → ∀ x y, k n x y ≤ ENNReal.ofReal (CU * (n : ℝ) ^ (-δ)))
    (hm₀ : 0 < m₀) (hm : ∀ x, m₀ ≤ (m x : ℝ)) (hP : PropP m k p α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : V → ℝ) (F : Finset V), (∀ y, f y ≠ 0 → y ∈ F) →
      Nfun m k p 1 f ≠ ⊤ → ∀ x,
      |f x| ≤ C * (Nfun m k p 1 f).toReal * (∑ y ∈ F, (m y : ℝ)) ^ (α / δ - 1 / p) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨C, hC0, hC⟩ := linfty_of_P_super_fin hk hp hα hδ hsup one_pos hCU hU hm₀ hm hP
  set θ : ℝ := p * δ / (p * δ + 1 * (p * α - δ)) with hθ
  have hpαδ : 0 < p * α - δ := by linarith
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ < 1 := by
    rw [hθ, div_lt_one (by positivity)]
    linarith
  have hexp : (1 - θ) / θ = α / δ - 1 / p := by
    rw [hθ]
    field_simp
    ring
  refine ⟨C ^ (1 / θ), by positivity, fun f F hF hN x => ?_⟩
  set Nr := (Nfun m k p 1 f).toReal with hNr
  have hNr0 : 0 ≤ Nr := ENNReal.toReal_nonneg
  set mF := ∑ y ∈ F, (m y : ℝ) with hmF
  have hmF0 : 0 ≤ mF := Finset.sum_nonneg fun y _ => by positivity
  -- a maximizing point
  rcases F.eq_empty_or_nonempty with hFe | hFne
  · have : f x = 0 := by
      by_contra h
      have := hF x h
      rw [hFe] at this
      exact absurd this (Finset.notMem_empty x)
    rw [this, abs_zero]
    positivity
  obtain ⟨x₀, hx₀F, hx₀⟩ := F.exists_max_image (fun y => |f y|) hFne
  set M := |f x₀| with hM
  have hfx : |f x| ≤ M := by
    by_cases hx : x ∈ F
    · exact hx₀ x hx
    · have : f x = 0 := by
        by_contra h
        exact hx (hF x h)
      rw [this, abs_zero]
      exact abs_nonneg _
  refine hfx.trans ?_
  rcases (abs_nonneg (f x₀)).eq_or_lt with hM0 | hMpos
  · rw [hM, ← hM0]
    positivity
  have h1 := hC f F hF hN x₀
  simp only [Real.rpow_one] at h1
  -- `∑ |f| m ≤ M m(F)`
  have hS : ∑ y ∈ F, |f y| * (m y : ℝ) ≤ M * mF := by
    rw [hmF, Finset.mul_sum]
    exact Finset.sum_le_sum fun y hy => mul_le_mul_of_nonneg_right (hx₀ y hy) (by positivity)
  have hS0 : 0 ≤ ∑ y ∈ F, |f y| * (m y : ℝ) := Finset.sum_nonneg fun y _ => by positivity
  rw [div_one] at h1
  have h2 : M ≤ C * Nr ^ θ * (M * mF) ^ (1 - θ) :=
    h1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hS0 hS (by linarith))
      (by positivity))
  rw [Real.mul_rpow hMpos.le hmF0] at h2
  have hsplit : M = M ^ θ * M ^ (1 - θ) := by
    rw [← Real.rpow_add hMpos, add_sub_cancel, Real.rpow_one]
  have h3 : M ^ θ ≤ C * Nr ^ θ * mF ^ (1 - θ) := by
    have hpos : 0 < M ^ (1 - θ) := Real.rpow_pos_of_pos hMpos _
    have : M ^ θ * M ^ (1 - θ) ≤ (C * Nr ^ θ * mF ^ (1 - θ)) * M ^ (1 - θ) := by
      rw [← hsplit]
      linarith [h2]
    exact le_of_mul_le_mul_right this hpos
  calc M = (M ^ θ) ^ (1 / θ) := by
        rw [← Real.rpow_mul hMpos.le, mul_one_div_cancel hθ0.ne', Real.rpow_one]
    _ ≤ (C * Nr ^ θ * mF ^ (1 - θ)) ^ (1 / θ) :=
        Real.rpow_le_rpow (by positivity) h3 (by positivity)
    _ = C ^ (1 / θ) * Nr * mF ^ (α / δ - 1 / p) := by
        rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hC0 (by positivity),
          ← Real.rpow_mul hNr0, ← Real.rpow_mul hmF0, mul_one_div_cancel hθ0.ne', Real.rpow_one,
          show (1 - θ) * (1 / θ) = (1 - θ) / θ by ring, hexp]

omit [DecidableEq V] in
/-- `eq:abstract-Nash` in the supercritical case `pα > δ`, `p > 1`, finitely supported `f`:
`‖f‖_p ≤ C 𝒩_{p,1}(f)^{η} ‖f‖_1^{1-η}`, `η = (p-1)δ/(p(α+δ) - δ)`. -/
theorem nash_of_P_super_fin {k : ℕ → V → V → ℝ≥0∞} (hk : IsAveraging m k)
    {p α δ CU m₀ : ℝ} (hp : 1 < p) (hα : 0 < α) (hδ : 0 < δ) (hsup : δ < p * α) (hCU : 0 < CU)
    (hU : ∀ n : ℕ, 1 ≤ n → ∀ x y, k n x y ≤ ENNReal.ofReal (CU * (n : ℝ) ^ (-δ)))
    (hm₀ : 0 < m₀) (hm : ∀ x, m₀ ≤ (m x : ℝ)) (hP : PropP m k p α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : V → ℝ) (F : Finset V), (∀ y, f y ≠ 0 → y ∈ F) →
      Nfun m k p 1 f ≠ ⊤ →
      (∑ y ∈ F, |f y| ^ p * (m y : ℝ)) ^ (1 / p) ≤
        C * (Nfun m k p 1 f).toReal ^ ((p - 1) * δ / (p * (α + δ) - δ)) *
          (∑ y ∈ F, |f y| * (m y : ℝ)) ^ (1 - (p - 1) * δ / (p * (α + δ) - δ)) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨C, hC0, hC⟩ := linfty_of_P_super_fin hk hp.le hα hδ hsup one_pos hCU hU hm₀ hm hP
  set θ : ℝ := p * δ / (p * δ + 1 * (p * α - δ)) with hθ
  have hpαδ : 0 < p * α - δ := by linarith
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ < 1 := by
    rw [hθ, div_lt_one (by positivity)]
    linarith
  have hη : (p - 1) * δ / (p * (α + δ) - δ) = θ * ((p - 1) / p) := by
    rw [hθ]
    have : p * (α + δ) - δ ≠ 0 := by nlinarith
    field_simp
    ring
  have hη1 : 1 - (p - 1) * δ / (p * (α + δ) - δ) = (1 - θ) * ((p - 1) / p) + 1 / p := by
    rw [hη]
    field_simp
    ring
  refine ⟨C ^ ((p - 1) / p), by positivity, fun f F hF hN => ?_⟩
  set Nr := (Nfun m k p 1 f).toReal with hNr
  have hNr0 : 0 ≤ Nr := ENNReal.toReal_nonneg
  set S1 := ∑ y ∈ F, |f y| * (m y : ℝ) with hS1
  have hS10 : 0 ≤ S1 := Finset.sum_nonneg fun y _ => by positivity
  set M := C * Nr ^ θ * S1 ^ (1 - θ) with hM
  have hM0 : 0 ≤ M := by positivity
  have hbd : ∀ y, |f y| ≤ M := fun y => by
    have := hC f F hF hN y
    simp only [Real.rpow_one, div_one] at this
    exact this
  have hSp : ∑ y ∈ F, |f y| ^ p * (m y : ℝ) ≤ M ^ (p - 1) * S1 := by
    rw [hS1, Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    have e : |f y| ^ p = |f y| ^ (p - 1) * |f y| := by
      rw [← Real.rpow_add_one' (abs_nonneg _) (by linarith), sub_add_cancel]
    rw [e, mul_assoc]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _) (hbd y) (by linarith))
      (by positivity)
  calc (∑ y ∈ F, |f y| ^ p * (m y : ℝ)) ^ (1 / p)
      ≤ (M ^ (p - 1) * S1) ^ (1 / p) :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun y _ => by positivity) hSp (by positivity)
    _ = C ^ ((p - 1) / p) * Nr ^ (θ * ((p - 1) / p)) *
          S1 ^ ((1 - θ) * ((p - 1) / p) + 1 / p) := by
        rw [Real.mul_rpow (by positivity) hS10, ← Real.rpow_mul hM0, hM,
          Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hC0 (by positivity),
          ← Real.rpow_mul hNr0, ← Real.rpow_mul hS10, Real.rpow_add' hS10 (by
            have : 0 < (1 - θ) * ((p - 1) / p) + 1 / p := by
              have : 0 < 1 - θ := by linarith
              have : 0 < (p - 1) / p := div_pos (by linarith) hp0
              positivity
            linarith)]
        rw [show (p - 1) * (1 / p) = (p - 1) / p by ring]
        ring
    _ = _ := by rw [hη1, hη]

end AbstractGN
end WeakMono
