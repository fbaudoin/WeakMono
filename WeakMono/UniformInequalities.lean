import WeakMono.SupportedGN

/-!
# Constants chosen before the space

Theorem 2.6 and Corollaries 2.7 and 2.8 state which parameters their constants depend on. This
module proves these inequalities with the constant chosen before the space `(V, m)` and the
kernels.

The argument places a sequence of spaces on the disjoint union `Σ i, V i`, with kernels that
vanish between different components. Normalization, ultracontractivity, the lower bound on the
masses, `P(p, α)` and `(WM_{p,α})` pass to the union with the same constants. If no uniform
constant existed, a sequence of counterexamples would contradict the theorem on the union.
-/

open scoped Classical BigOperators NNReal ENNReal
open Filter

noncomputable section

namespace WeakMono

section DisjointUnion

variable {ι : Type} {V : ι → Type} (μ : ∀ i, V i → ℝ≥0)
  (k : ∀ i, ℕ → V i → V i → ℝ≥0∞)

/-- The measure on a disjoint union. -/
def sigmaMass : (Σ i, V i) → ℝ≥0 := fun a => μ a.1 a.2

/-- The kernels on a disjoint union. They vanish between different components. -/
def sigmaKernel : ℕ → (Σ i, V i) → (Σ i, V i) → ℝ≥0∞ :=
  fun n a b => if h : b.1 = a.1 then k a.1 n a.2 (h ▸ b.2) else 0

/-- Extension by zero from one component. -/
def sigmaExtend (i : ι) (f : V i → ℝ) : (Σ i, V i) → ℝ :=
  fun a => if h : a.1 = i then f (h ▸ a.2) else 0

@[simp] theorem sigmaKernel_same (n : ℕ) (i : ι) (x y : V i) :
    sigmaKernel k n ⟨i, x⟩ ⟨i, y⟩ = k i n x y := by
  simp [sigmaKernel]

theorem sigmaKernel_of_ne (n : ℕ) {i j : ι} (h : j ≠ i) (x : V i) (y : V j) :
    sigmaKernel k n ⟨i, x⟩ ⟨j, y⟩ = 0 := by
  simp [sigmaKernel, h]

@[simp] theorem sigmaMass_mk (i : ι) (x : V i) : sigmaMass μ ⟨i, x⟩ = μ i x := rfl

@[simp] theorem sigmaExtend_same (i : ι) (f : V i → ℝ) (x : V i) :
    sigmaExtend i f ⟨i, x⟩ = f x := by
  simp [sigmaExtend]

theorem sigmaExtend_of_ne {i j : ι} (h : j ≠ i) (f : V i → ℝ) (y : V j) :
    sigmaExtend i f ⟨j, y⟩ = 0 := by
  simp [sigmaExtend, h]

theorem sigmaKernel_isAveraging (hk : ∀ i, IsAveraging (μ i) (k i)) :
    IsAveraging (sigmaMass μ) (sigmaKernel k) := by
  rintro n ⟨i, x⟩
  rw [tsum_sigma', tsum_eq_single i]
  · simpa using hk i n x
  · intro j hj
    simp [sigmaKernel_of_ne k n hj]

theorem sigmaKernel_le {n : ℕ} {B : ℝ≥0∞} (h : ∀ i x y, k i n x y ≤ B) (a b : Σ i, V i) :
    sigmaKernel k n a b ≤ B := by
  obtain ⟨i, x⟩ := a
  obtain ⟨j, y⟩ := b
  by_cases hij : j = i
  · subst hij
    simpa using h j x y
  · simp [sigmaKernel_of_ne k n hij]

theorem Nfun_sigma_rpow {p : ℝ} (hp : 0 < p) (n : ℕ) (F : (Σ i, V i) → ℝ) :
    Nfun (sigmaMass μ) (sigmaKernel k) p n F ^ p =
      ∑' i, Nfun (μ i) (k i) p n (fun x => F ⟨i, x⟩) ^ p := by
  rw [Nfun_rpow_eq' _ _ hp, tsum_sigma']
  refine tsum_congr fun i => ?_
  rw [Nfun_rpow_eq' _ _ hp]
  refine tsum_congr fun x => ?_
  rw [tsum_sigma', tsum_eq_single i]
  · simp
  · intro j hj
    simp [sigmaKernel_of_ne k n hj]

theorem ellpNorm_sigma_rpow {p : ℝ} (hp : 0 < p) (F : (Σ i, V i) → ℝ) :
    ellpNorm (sigmaMass μ) p F ^ p = ∑' i, ellpNorm (μ i) p (fun x => F ⟨i, x⟩) ^ p := by
  rw [ellpNorm, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one,
    tsum_sigma']
  refine tsum_congr fun i => ?_
  rw [ellpNorm, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]
  rfl

theorem Nfun_sigmaExtend {p : ℝ} (hp : 0 < p) (n : ℕ) (i : ι) (f : V i → ℝ) :
    Nfun (sigmaMass μ) (sigmaKernel k) p n (sigmaExtend i f) = Nfun (μ i) (k i) p n f := by
  apply ENNReal.rpow_left_injective hp.ne'
  simp only
  rw [Nfun_sigma_rpow μ k hp, tsum_eq_single i]
  · simp
  · intro j hj
    simp only [sigmaExtend_of_ne hj]
    rw [Nfun_zero_fun (k j) hp, ENNReal.zero_rpow_of_pos hp]

theorem ellpNorm_sigmaExtend {p : ℝ} (hp : 0 < p) (i : ι) (f : V i → ℝ) :
    ellpNorm (sigmaMass μ) p (sigmaExtend i f) = ellpNorm (μ i) p f := by
  apply ENNReal.rpow_left_injective hp.ne'
  simp only
  rw [ellpNorm_sigma_rpow μ hp, tsum_eq_single i]
  · simp
  · intro j hj
    simp [sigmaExtend_of_ne hj, ellpNorm, hp, ENNReal.zero_rpow_of_pos hp]

theorem supNorm_sigmaExtend (i : ι) (f : V i → ℝ) : supNorm (sigmaExtend i f) = supNorm f := by
  unfold supNorm
  apply le_antisymm
  · refine iSup_le fun ⟨j, y⟩ => ?_
    by_cases hj : j = i
    · subst hj
      simpa using le_iSup (fun x => ENNReal.ofReal |f x|) y
    · simp [sigmaExtend_of_ne hj]
  · refine iSup_le fun x => ?_
    simpa using le_iSup (fun a => ENNReal.ofReal |sigmaExtend i f a|) ⟨i, x⟩

theorem normAtExponent_sigmaExtend {r : ℝ≥0∞} (hr : 0 < r) (i : ι) (f : V i → ℝ) :
    normAtExponent (sigmaMass μ) r (sigmaExtend i f) = normAtExponent (μ i) r f := by
  by_cases h : r = ⊤
  · rw [h, normAtExponent_top, normAtExponent_top, supNorm_sigmaExtend]
  · simp only [normAtExponent, h, ite_false]
    exact ellpNorm_sigmaExtend μ (ENNReal.toReal_pos hr.ne' h) i f

theorem memEllp_sigmaExtend {p : ℝ} (hp : 0 < p) (i : ι) {f : V i → ℝ}
    (hf : MemEllp (μ i) p f) : MemEllp (sigmaMass μ) p (sigmaExtend i f) := by
  unfold MemEllp
  rw [ellpNorm_sigmaExtend μ hp]
  exact hf

theorem infTimeEnergy_sigmaExtend {p : ℝ} (hp : 0 < p) (i : ι) (f : V i → ℝ) :
    infTimeEnergy (sigmaMass μ) (sigmaKernel k) p (sigmaExtend i f) =
      infTimeEnergy (μ i) (k i) p f := by
  unfold infTimeEnergy
  exact iInf_congr fun s => Nfun_sigmaExtend μ k hp s i f

theorem memEllp_component {p : ℝ} (hp : 0 < p) {F : (Σ i, V i) → ℝ}
    (hF : MemEllp (sigmaMass μ) p F) (i : ι) : MemEllp (μ i) p (fun x => F ⟨i, x⟩) := by
  have h : ellpNorm (sigmaMass μ) p F ^ p < ⊤ := ENNReal.rpow_lt_top_of_nonneg hp.le hF.ne
  rw [ellpNorm_sigma_rpow μ hp] at h
  exact (ENNReal.rpow_lt_top_iff_of_pos hp).mp
    ((le_tsum (f := fun i => ellpNorm (μ i) p (fun x => F ⟨i, x⟩) ^ p) i).trans_lt h)

/-- A comparison of two times on every component gives the same comparison on the union. -/
theorem Nfun_sigma_le {p : ℝ} (hp : 0 < p) {A B : ℝ≥0∞} {r s : ℕ} (F : (Σ i, V i) → ℝ)
    (h : ∀ i, A * Nfun (μ i) (k i) p r (fun x => F ⟨i, x⟩) ≤
      B * Nfun (μ i) (k i) p s (fun x => F ⟨i, x⟩)) :
    A * Nfun (sigmaMass μ) (sigmaKernel k) p r F ≤
      B * Nfun (sigmaMass μ) (sigmaKernel k) p s F := by
  apply (ENNReal.rpow_le_rpow_iff hp).mp
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ENNReal.mul_rpow_of_nonneg _ _ hp.le,
    Nfun_sigma_rpow μ k hp, Nfun_sigma_rpow μ k hp, ← ENNReal.tsum_mul_left,
    ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun i => ?_
  rw [← ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← ENNReal.mul_rpow_of_nonneg _ _ hp.le]
  exact ENNReal.rpow_le_rpow (h i) hp.le

theorem propPWith_sigma {p α : ℝ} (hp : 0 < p) {C : ℝ≥0}
    (h : ∀ i, PropPWith (μ i) (k i) p α C) :
    PropPWith (sigmaMass μ) (sigmaKernel k) p α C := by
  intro F hF r hr
  have H := Nfun_sigma_le μ k hp (A := 1) (B := C * (r : ℝ≥0∞) ^ α) (r := r) (s := 1) F
    (fun i => by simpa using h i _ (memEllp_component μ hp hF i) r hr)
  simpa using H

theorem weakMonotoneWith_sigma {p α : ℝ} (hp : 0 < p) {C : ℝ≥0}
    (h : ∀ i, WeakMonotoneWith (μ i) (k i) p α C) :
    WeakMonotoneWith (sigmaMass μ) (sigmaKernel k) p α C := by
  intro F hF r s hs hsr
  exact Nfun_sigma_le μ k hp F (fun i => h i _ (memEllp_component μ hp hF i) r s hs hsr)

end DisjointUnion

/-- The standing assumptions of Section 2.2 with their constants displayed: the kernels are
averaging, `k_n ≤ C_U n^{-δ}` for `n ≥ 1`, and every mass is at least `m₀`. -/
structure KernelBounds {V : Type} (μ : V → ℝ≥0) (k : ℕ → V → V → ℝ≥0∞) (δ CU m₀ : ℝ) :
    Prop where
  averaging : IsAveraging μ k
  ultra : ∀ n : ℕ, 1 ≤ n → ∀ x y, k n x y ≤ ENNReal.ofReal (CU * (n : ℝ) ^ (-δ))
  mass : ∀ x, m₀ ≤ (μ x : ℝ)

theorem KernelBounds.sigma {ι : Type} {V : ι → Type} {μ : ∀ i, V i → ℝ≥0}
    {k : ∀ i, ℕ → V i → V i → ℝ≥0∞} {δ CU m₀ : ℝ}
    (h : ∀ i, KernelBounds (μ i) (k i) δ CU m₀) :
    KernelBounds (sigmaMass μ) (sigmaKernel k) δ CU m₀ where
  averaging := sigmaKernel_isAveraging μ k fun i => (h i).averaging
  ultra n hn := sigmaKernel_le k fun i => (h i).ultra n hn
  mass a := (h a.1).mass a.2

/-- Theorem 2.6 with the constant chosen before the space. It depends only on
`p, α, δ, a, b, θ`, on the lower mass bound `m₀`, and on the constants `C_U` and `C_P`. -/
theorem abstract_gagliardoNirenberg_uniform_space {p α δ CU m₀ θ : ℝ} {CP : ℝ≥0} {a b : ℝ≥0∞}
    (hp : 1 ≤ p) (hα : 0 < α) (hδ : 0 < δ) (hCU : 0 < CU) (hm₀ : 0 < m₀)
    (ha : 0 < a) (hb : 0 < b) (hθ : 0 < θ) (hθ₁ : θ ≤ 1)
    (hrel : 1 / a.toReal = θ * (1 / p - α / δ) + (1 - θ) / b.toReal)
    (hc : p * α = δ → 1 < p → a ≠ ⊤) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (V : Type) [Countable V] (μ : V → ℝ≥0) (k : ℕ → V → V → ℝ≥0∞),
      KernelBounds μ k δ CU m₀ → PropPWith μ k p α CP → ∀ f : V → ℝ, MemEllp μ p f →
        normAtExponent μ a f ≤ C * normAtExponent μ b f ^ (1 - θ) * Nfun μ k p 1 f ^ θ := by
  have hp0 : 0 < p := by linarith
  by_contra! H
  choose V hV μ k hk hP f hf hlt using fun n : ℕ => H n (ENNReal.natCast_ne_top n)
  have := hV
  have hK := KernelBounds.sigma hk
  obtain ⟨C, hC, h⟩ := abstract_gagliardoNirenberg (sigmaMass μ) hK.averaging hp hα hδ hCU
    hK.ultra hm₀ hK.mass ⟨CP, propPWith_sigma μ k hp0 hP⟩ ha hb hθ hθ₁ hrel hc
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hC
  have h' := h _ (memEllp_sigmaExtend μ hp0 n (hf n))
  rw [normAtExponent_sigmaExtend μ ha, normAtExponent_sigmaExtend μ hb,
    Nfun_sigmaExtend μ k hp0] at h'
  refine (hlt n).not_ge (h'.trans ?_)
  gcongr

/-- Theorem 2.6 under weak monotonicity, with the infimum over all reference times and the
constant chosen before the space. -/
theorem abstract_gagliardoNirenberg_infTimeEnergy_uniform_space {p α δ CU m₀ θ : ℝ} {CW : ℝ≥0}
    {a b : ℝ≥0∞} (hp : 1 ≤ p) (hα : 0 < α) (hδ : 0 < δ) (hCU : 0 < CU) (hm₀ : 0 < m₀)
    (ha : 0 < a) (hb : 0 < b) (hθ : 0 < θ) (hθ₁ : θ ≤ 1)
    (hrel : 1 / a.toReal = θ * (1 / p - α / δ) + (1 - θ) / b.toReal)
    (hc : p * α = δ → 1 < p → a ≠ ⊤) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (V : Type) [Countable V] (μ : V → ℝ≥0) (k : ℕ → V → V → ℝ≥0∞),
      KernelBounds μ k δ CU m₀ → WeakMonotoneWith μ k p α CW → ∀ f : V → ℝ, MemEllp μ p f →
        normAtExponent μ a f ≤
          C * normAtExponent μ b f ^ (1 - θ) * infTimeEnergy μ k p f ^ θ := by
  have hp0 : 0 < p := by linarith
  by_contra! H
  choose V hV μ k hk hP f hf hlt using fun n : ℕ => H n (ENNReal.natCast_ne_top n)
  have := hV
  have hK := KernelBounds.sigma hk
  obtain ⟨C, hC, h⟩ := abstract_gagliardoNirenberg_infTimeEnergy (sigmaMass μ) hK.averaging
    hp hα hδ hCU hK.ultra hm₀ hK.mass ⟨CW, weakMonotoneWith_sigma μ k hp0 hP⟩ ha hb hθ hθ₁ hrel hc
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hC
  have h' := h _ (memEllp_sigmaExtend μ hp0 n (hf n))
  rw [normAtExponent_sigmaExtend μ ha, normAtExponent_sigmaExtend μ hb,
    infTimeEnergy_sigmaExtend μ k hp0] at h'
  refine (hlt n).not_ge (h'.trans ?_)
  gcongr

/-! ### Corollary 2.8 -/

/-- The exponential and logarithmic inequalities of Corollary 2.8 with their constants
displayed. `CriticalEstimates` asserts that suitable constants exist. -/
def CriticalEstimatesWith {V : Type} (μ : V → ℝ≥0) (p : ℝ) (E : (V → ℝ) → ℝ≥0∞) (c C A : ℝ) :
    Prop :=
  ∀ (Ω : Set V), 0 < atomMass μ Ω → atomMass μ Ω < ⊤ →
    ∀ f : V → ℝ, (∀ x, f x ≠ 0 → x ∈ Ω) → E f ≠ ⊤ →
      ((∃ x, f x ≠ 0) → 0 < (E f).toReal ∧
        (∑' x, if x ∈ Ω then Real.exp (c * (|f x| / (E f).toReal) ^ (p / (p - 1))) * (μ x : ℝ)
          else 0) ≤ C * (atomMass μ Ω).toReal) ∧
      supNorm f ≤ ENNReal.ofReal
        (A * (E f).toReal *
          Real.log (Real.exp 1 * (atomMass μ Ω).toReal / infAtomMass μ) ^ ((p - 1) / p))

theorem criticalEstimates_iff_exists_with {V : Type} (μ : V → ℝ≥0) (p : ℝ)
    (E : (V → ℝ) → ℝ≥0∞) : CriticalEstimates μ p E ↔
      ∃ c C A : ℝ, 0 < c ∧ 0 < C ∧ 0 ≤ A ∧ CriticalEstimatesWith μ p E c C A := Iff.rfl

private theorem infAtomMass_le_atomMass {V : Type} (μ : V → ℝ≥0) {Ω : Set V}
    (h : 0 < atomMass μ Ω) (hfin : atomMass μ Ω < ⊤) :
    infAtomMass μ ≤ (atomMass μ Ω).toReal := by
  have hne : Ω.Nonempty := by
    by_contra hn
    rw [Set.not_nonempty_iff_eq_empty] at hn
    simp [atomMass, hn] at h
  obtain ⟨x, hx⟩ := hne
  have hle : (μ x : ℝ≥0∞) ≤ atomMass μ Ω := by
    have := le_tsum (f := Ω.indicator fun y => (μ y : ℝ≥0∞)) x
    simpa [atomMass, hx] using this
  have := ENNReal.toReal_mono hfin.ne hle
  exact (infAtomMass_le μ x).trans (by simpa using this)

/-- The estimates of Corollary 2.8 persist when `c` decreases and `C`, `A` increase. -/
theorem CriticalEstimatesWith.mono {V : Type} [Countable V] {μ : V → ℝ≥0} (hμ : 0 < infAtomMass μ) {p : ℝ}
    {E : (V → ℝ) → ℝ≥0∞} {c C A c' C' A' : ℝ} (h : CriticalEstimatesWith μ p E c C A)
    (hc : c' ≤ c) (hC : C ≤ C') (hA : A ≤ A') : CriticalEstimatesWith μ p E c' C' A' := by
  intro Ω hΩ hΩ' f hf hE
  obtain ⟨h1, h2⟩ := h Ω hΩ hΩ' f hf hE
  have hfin : Ω.Finite := finite_of_atomMass_lt_top μ hμ (infAtomMass_le μ) hΩ'
  have hsum (c : ℝ) : Summable fun x => if x ∈ Ω then
      Real.exp (c * (|f x| / (E f).toReal) ^ (p / (p - 1))) * (μ x : ℝ) else 0 := by
    refine summable_of_ne_finset_zero (s := hfin.toFinset) fun x hx => ?_
    rw [ite_eq_right (by simpa using hx)]
  refine ⟨fun hn => ⟨(h1 hn).1, ?_⟩, h2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  · refine ((hsum c').tsum_le_tsum (fun x => ?_) (hsum c)).trans ((h1 hn).2.trans ?_)
    · split_ifs
      · gcongr
      · exact le_rfl
    · gcongr
  · have hr : 1 ≤ (atomMass μ Ω).toReal / infAtomMass μ :=
      (one_le_div hμ).mpr (infAtomMass_le_atomMass μ hΩ hΩ')
    have hlog : 0 ≤ Real.log (Real.exp 1 * (atomMass μ Ω).toReal / infAtomMass μ) := by
      apply Real.log_nonneg
      rw [mul_div_assoc]
      exact one_le_mul_of_one_le_of_one_le (Real.one_le_exp zero_le_one) hr
    gcongr

private theorem infAtomMass_sigma {ι : Type} [Nonempty ι] {V : ι → Type} (μ : ∀ i, V i → ℝ≥0)
    {m₀ : ℝ} (hm₀ : 0 < m₀) (h : ∀ i, infAtomMass (μ i) = m₀) :
    infAtomMass (sigmaMass μ) = m₀ := by
  have hne (i : ι) : Nonempty (V i) := by
    by_contra hn
    rw [not_nonempty_iff] at hn
    have := h i
    rw [infAtomMass, Set.range_eq_empty, Real.sInf_empty] at this
    exact hm₀.ne this
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨x⟩ := hne i
  apply le_antisymm
  · rw [← h i]
    have := hne i
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨y, rfl⟩
    exact infAtomMass_le (sigmaMass μ) ⟨i, y⟩
  · refine le_csInf ⟨_, ⟨i, x⟩, rfl⟩ ?_
    rintro _ ⟨⟨j, y⟩, rfl⟩
    rw [← h j]
    exact infAtomMass_le (μ j) y

private theorem atomMass_sigma_image {ι : Type} {V : ι → Type} (μ : ∀ i, V i → ℝ≥0) (i : ι)
    (Ω : Set (V i)) : atomMass (sigmaMass μ) (Sigma.mk i '' Ω) = atomMass (μ i) Ω := by
  unfold atomMass
  rw [← sigma_mk_injective.tsum_eq (f := (Sigma.mk i '' Ω).indicator
    fun a => (sigmaMass μ a : ℝ≥0∞))]
  · refine tsum_congr fun x => ?_
    by_cases hx : x ∈ Ω
    · simp [hx, sigma_mk_injective.mem_set_image]
    · simp [hx, sigma_mk_injective.mem_set_image]
  · intro a ha
    obtain ⟨x, _, rfl⟩ := Set.mem_of_indicator_ne_zero ha
    exact ⟨x, rfl⟩

/-- Restriction of Corollary 2.8 from a disjoint union to one component. -/
private theorem criticalEstimatesWith_component {ι : Type} {V : ι → Type}
    (μ : ∀ i, V i → ℝ≥0) {p : ℝ} (E : ((Σ i, V i) → ℝ) → ℝ≥0∞) (E' : ∀ i, (V i → ℝ) → ℝ≥0∞)
    (hE : ∀ i f, E (sigmaExtend i f) = E' i f) {c C A : ℝ} (i : ι)
    (hinf : infAtomMass (sigmaMass μ) = infAtomMass (μ i))
    (h : CriticalEstimatesWith (sigmaMass μ) p E c C A) :
    CriticalEstimatesWith (μ i) p (E' i) c C A := by
  intro Ω hΩ hΩ' f hf hEf
  have H := h (Sigma.mk i '' Ω) (by rwa [atomMass_sigma_image]) (by rwa [atomMass_sigma_image])
    (sigmaExtend i f) ?_ (by rwa [hE])
  · rw [hE, atomMass_sigma_image, supNorm_sigmaExtend, hinf] at H
    refine ⟨fun ⟨x, hx⟩ => ?_, H.2⟩
    obtain ⟨h1, h2⟩ := H.1 ⟨⟨i, x⟩, by simpa using hx⟩
    refine ⟨h1, le_trans (le_of_eq ?_) h2⟩
    rw [← (sigma_mk_injective (i := i)).tsum_eq (f := fun a : Σ i, V i =>
      if a ∈ Sigma.mk i '' Ω then Real.exp (c * (|sigmaExtend i f a| / (E' i f).toReal) ^
        (p / (p - 1))) * (sigmaMass μ a : ℝ) else 0)]
    · refine tsum_congr fun x => ?_
      simp only [sigma_mk_injective.mem_set_image, sigmaExtend_same, sigmaMass_mk]
    · intro a ha
      by_contra hn
      refine ha (ite_eq_right fun h => hn ?_)
      obtain ⟨x, _, rfl⟩ := h
      exact ⟨x, rfl⟩
  · rintro ⟨j, y⟩ hy
    by_cases hj : j = i
    · subst hj
      exact ⟨y, hf y (by simpa using hy), rfl⟩
    · exact absurd (sigmaExtend_of_ne hj f y) hy

private theorem critical_uniform_of_space {p δ CU m₀ : ℝ} (hm₀ : 0 < m₀)
    (E : ∀ {V : Type}, (V → ℝ≥0) → (ℕ → V → V → ℝ≥0∞) → (V → ℝ) → ℝ≥0∞)
    (hE : ∀ {V : ℕ → Type} (μ : ∀ i, V i → ℝ≥0) (k : ∀ i, ℕ → V i → V i → ℝ≥0∞) (i : ℕ)
      (f : V i → ℝ), E (sigmaMass μ) (sigmaKernel k) (sigmaExtend i f) = E (μ i) (k i) f)
    (Q : ∀ {V : Type}, (V → ℝ≥0) → (ℕ → V → V → ℝ≥0∞) → Prop)
    (hQ : ∀ {V : ℕ → Type} (μ : ∀ i, V i → ℝ≥0) (k : ∀ i, ℕ → V i → V i → ℝ≥0∞),
      (∀ i, Q (μ i) (k i)) → Q (sigmaMass μ) (sigmaKernel k))
    (H : ∀ (V : Type) [Countable V] (μ : V → ℝ≥0) (k : ℕ → V → V → ℝ≥0∞),
      infAtomMass μ = m₀ → KernelBounds μ k δ CU m₀ → Q μ k → CriticalEstimates μ p (E μ k)) :
    ∃ c C A : ℝ, 0 < c ∧ 0 < C ∧ 0 ≤ A ∧
      ∀ (V : Type) [Countable V] (μ : V → ℝ≥0) (k : ℕ → V → V → ℝ≥0∞),
        infAtomMass μ = m₀ → KernelBounds μ k δ CU m₀ → Q μ k →
          CriticalEstimatesWith μ p (E μ k) c C A := by
  by_contra! hcon
  choose V hV μ k hinf hk hq hnot using fun n : ℕ =>
    hcon (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) ((n : ℝ) + 1) (by positivity) (by positivity)
      (by positivity)
  have := hV
  have hinf' := infAtomMass_sigma μ hm₀ hinf
  obtain ⟨c, C, A, hc, -, -, h⟩ := H (Σ n, V n) (sigmaMass μ) (sigmaKernel k) hinf'
    (KernelBounds.sigma hk) (hQ μ k hq)
  have h' : CriticalEstimatesWith (sigmaMass μ) p (E (sigmaMass μ) (sigmaKernel k)) c C A := h
  obtain ⟨n, hn⟩ := exists_nat_gt (max (1 / c) (max C A))
  have h1 : 1 / c < n := (le_max_left _ _).trans_lt hn
  have h2 : C < n := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hn
  have h3 : A < n := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hn
  refine hnot n (CriticalEstimatesWith.mono (by rw [hinf n]; exact hm₀)
    (criticalEstimatesWith_component μ (E (sigmaMass μ) (sigmaKernel k))
      (fun i => E (μ i) (k i)) (hE μ k) n (hinf'.trans (hinf n).symm) h') ?_ (by linarith) (by linarith))
  rw [div_le_iff₀ (by positivity)]
  rw [div_lt_iff₀ hc] at h1
  nlinarith

/-- Corollary 2.8 with constants chosen before the space. They depend only on `p, α, δ`, on
the infimum `m₀` of the masses, and on the constants `C_U` and `C_P`. -/
theorem critical_exponential_uniform_space {p α δ CU m₀ : ℝ} {CP : ℝ≥0} (hp : 1 < p)
    (hα : 0 < α) (hcrit : p * α = δ) (hCU : 0 < CU) (hm₀ : 0 < m₀) :
    ∃ c C A : ℝ, 0 < c ∧ 0 < C ∧ 0 ≤ A ∧
      ∀ (V : Type) [Countable V] (μ : V → ℝ≥0) (k : ℕ → V → V → ℝ≥0∞),
        infAtomMass μ = m₀ → KernelBounds μ k δ CU m₀ → PropPWith μ k p α CP →
          CriticalEstimatesWith μ p (Nfun μ k p 1) c C A := by
  have hp0 : 0 < p := by linarith
  exact critical_uniform_of_space (p := p) hm₀ (fun μ k => Nfun μ k p 1)
    (fun μ k i f => Nfun_sigmaExtend μ k hp0 1 i f) (fun μ k => PropPWith μ k p α CP)
    (fun μ k h => propPWith_sigma μ k hp0 h)
    (fun V _ μ k hinf hk hP => critical_exponential_on_sets μ hk.averaging hp hα hcrit hCU
      hk.ultra (by rw [hinf]; exact hm₀) ⟨CP, hP⟩)

/-- Corollary 2.8 under weak monotonicity, at the infimum over all reference times and with
constants chosen before the space. -/
theorem critical_exponential_infTimeEnergy_uniform_space {p α δ CU m₀ : ℝ} {CW : ℝ≥0}
    (hp : 1 < p) (hα : 0 < α) (hcrit : p * α = δ) (hCU : 0 < CU) (hm₀ : 0 < m₀) :
    ∃ c C A : ℝ, 0 < c ∧ 0 < C ∧ 0 ≤ A ∧
      ∀ (V : Type) [Countable V] (μ : V → ℝ≥0) (k : ℕ → V → V → ℝ≥0∞),
        infAtomMass μ = m₀ → KernelBounds μ k δ CU m₀ → WeakMonotoneWith μ k p α CW →
          CriticalEstimatesWith μ p (infTimeEnergy μ k p) c C A := by
  have hp0 : 0 < p := by linarith
  exact critical_uniform_of_space (p := p) hm₀ (fun μ k => infTimeEnergy μ k p)
    (fun μ k i f => infTimeEnergy_sigmaExtend μ k hp0 i f)
    (fun μ k => WeakMonotoneWith μ k p α CW) (fun μ k h => weakMonotoneWith_sigma μ k hp0 h)
    (fun V _ μ k hinf hk hP => critical_exponential_on_sets_infTimeEnergy μ hk.averaging hp hα
      hcrit hCU hk.ultra (by rw [hinf]; exact hm₀) ⟨CW, hP⟩)

/-! ### The supported inequality of Corollary 2.7 -/

private theorem supported_uniform_of_space {δ CU m₀ τ : ℝ}
    (E : ∀ {V : Type}, (V → ℝ≥0) → (ℕ → V → V → ℝ≥0∞) → (V → ℝ) → ℝ≥0∞)
    (hE : ∀ {V : ℕ → Type} (μ : ∀ i, V i → ℝ≥0) (k : ∀ i, ℕ → V i → V i → ℝ≥0∞) (i : ℕ)
      (f : V i → ℝ), E (sigmaMass μ) (sigmaKernel k) (sigmaExtend i f) = E (μ i) (k i) f)
    (Q : ∀ {V : Type}, (V → ℝ≥0) → (ℕ → V → V → ℝ≥0∞) → Prop)
    (hQ : ∀ {V : ℕ → Type} (μ : ∀ i, V i → ℝ≥0) (k : ∀ i, ℕ → V i → V i → ℝ≥0∞),
      (∀ i, Q (μ i) (k i)) → Q (sigmaMass μ) (sigmaKernel k))
    (H : ∀ (V : Type) [Countable V] (μ : V → ℝ≥0) (k : ℕ → V → V → ℝ≥0∞),
      KernelBounds μ k δ CU m₀ → Q μ k → ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (f : V → ℝ) (A : Set V),
        (∀ x, f x ≠ 0 → x ∈ A) → atomMass μ A < ⊤ →
          supNorm f ≤ C * atomMass μ A ^ τ * E μ k f) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (V : Type) [Countable V] (μ : V → ℝ≥0) (k : ℕ → V → V → ℝ≥0∞),
      KernelBounds μ k δ CU m₀ → Q μ k → ∀ (f : V → ℝ) (A : Set V),
        (∀ x, f x ≠ 0 → x ∈ A) → atomMass μ A < ⊤ →
          supNorm f ≤ C * atomMass μ A ^ τ * E μ k f := by
  by_contra! hcon
  choose V hV μ k hk hq f A hf hA hlt using fun n : ℕ => hcon n (ENNReal.natCast_ne_top n)
  have := hV
  obtain ⟨C, hC, h⟩ := H (Σ n, V n) (sigmaMass μ) (sigmaKernel k) (KernelBounds.sigma hk) (hQ μ k hq)
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hC
  have h' := h (sigmaExtend n (f n)) (Sigma.mk n '' A n) ?_ (by rw [atomMass_sigma_image]; exact hA n)
  · rw [supNorm_sigmaExtend, atomMass_sigma_image, hE] at h'
    refine (hlt n).not_ge (h'.trans ?_)
    gcongr
  · rintro ⟨j, y⟩ hy
    by_cases hj : j = n
    · subst hj
      exact ⟨y, hf j y (by simpa using hy), rfl⟩
    · exact absurd (sigmaExtend_of_ne hj (f n) y) hy

/-- The supported inequality of Corollary 2.7 with the constant chosen before the space. -/
theorem abstract_supported_uniform_space {p α δ CU m₀ : ℝ} {CP : ℝ≥0} (hp : 1 ≤ p) (hα : 0 < α)
    (hδ : 0 < δ) (hregime : δ < p * α ∨ (p = 1 ∧ p * α = δ)) (hCU : 0 < CU) (hm₀ : 0 < m₀) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (V : Type) [Countable V] (μ : V → ℝ≥0) (k : ℕ → V → V → ℝ≥0∞),
      KernelBounds μ k δ CU m₀ → PropPWith μ k p α CP → ∀ (f : V → ℝ) (A : Set V),
        (∀ x, f x ≠ 0 → x ∈ A) → atomMass μ A < ⊤ →
          supNorm f ≤ C * atomMass μ A ^ (α / δ - 1 / p) * Nfun μ k p 1 f := by
  have hp0 : 0 < p := by linarith
  exact supported_uniform_of_space (fun μ k => Nfun μ k p 1)
    (fun μ k i f => Nfun_sigmaExtend μ k hp0 1 i f) (fun μ k => PropPWith μ k p α CP)
    (fun μ k h => propPWith_sigma μ k hp0 h)
    (fun V _ μ k hk hP => abstract_supported μ hk.averaging hp hα hδ hregime hCU hk.ultra hm₀
      hk.mass ⟨CP, hP⟩)

/-- The supported inequality under weak monotonicity, at the infimum over all reference times
and with the constant chosen before the space. -/
theorem abstract_supported_infTimeEnergy_uniform_space {p α δ CU m₀ : ℝ} {CW : ℝ≥0} (hp : 1 ≤ p)
    (hα : 0 < α) (hδ : 0 < δ) (hregime : δ < p * α ∨ (p = 1 ∧ p * α = δ)) (hCU : 0 < CU)
    (hm₀ : 0 < m₀) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (V : Type) [Countable V] (μ : V → ℝ≥0) (k : ℕ → V → V → ℝ≥0∞),
      KernelBounds μ k δ CU m₀ → WeakMonotoneWith μ k p α CW → ∀ (f : V → ℝ) (A : Set V),
        (∀ x, f x ≠ 0 → x ∈ A) → atomMass μ A < ⊤ →
          supNorm f ≤ C * atomMass μ A ^ (α / δ - 1 / p) * infTimeEnergy μ k p f := by
  have hp0 : 0 < p := by linarith
  exact supported_uniform_of_space (fun μ k => infTimeEnergy μ k p)
    (fun μ k i f => infTimeEnergy_sigmaExtend μ k hp0 i f)
    (fun μ k => WeakMonotoneWith μ k p α CW) (fun μ k h => weakMonotoneWith_sigma μ k hp0 h)
    (fun V _ μ k hk hP => abstract_supported_infTimeEnergy μ hk.averaging hp hα hδ hregime hCU
      hk.ultra hm₀ hk.mass ⟨CW, hP⟩)

end WeakMono
