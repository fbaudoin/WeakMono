import WeakMono.AbstractGN

/-! Supported Gagliardo–Nirenberg and critical exponential inequalities
for every set of finite mass. -/

open scoped Classical BigOperators NNReal ENNReal

noncomputable section

namespace WeakMono

variable {V : Type} (μ : V → ℝ≥0)

private theorem supported_bound_at [Countable V] {τ m₀ C : ℝ} (hτ : 0≤τ) (hm₀ : 0<m₀)
    (hm : ∀ x, m₀≤(μ x:ℝ)) (hC : 0≤C) (E : (V → ℝ) → ℝ≥0∞)
    (H : ∀ (f : V → ℝ) (F : Finset V), (∀ x, f x≠0 → x∈F) →
      E f≠⊤ → ∀ x, |f x|≤C*(E f).toReal*(∑ y ∈ F,(μ y:ℝ))^τ)
    (f : V → ℝ) (A : Set V) (hF : ∀ x, f x≠0 → x∈A) (hA : atomMass μ A<⊤) :
    supNorm f≤ENNReal.ofReal (max C 1)*atomMass μ A^τ*E f := by
  let D := max C 1
  have hD : 0<D := (by norm_num : (0:ℝ)<1).trans_le (le_max_right _ _)
  by_cases he : A.Nonempty
  · have hfin := finite_of_atomMass_lt_top μ hm₀ hm hA
    let F := hfin.toFinset
    have hFS : (F:Set V)=A := hfin.coe_toFinset
    have hs (x : V) (hx : f x≠0) : x∈F := by
      change x∈(F:Set V)
      rw [hFS]
      exact hF x hx
    by_cases hE : E f=⊤
    · obtain ⟨x,hx⟩ := he
      have hμ : 0<(μ x:ℝ≥0∞) := by
        exact_mod_cast (show 0<(μ x:ℝ) from hm₀.trans_le (hm x))
      have hmass : 0<atomMass μ A :=
        hμ.trans_le ((by simp [Set.indicator_of_mem hx] : (μ x:ℝ≥0∞)=A.indicator (fun y => (μ y:ℝ≥0∞)) x).le.trans
          (le_tsum (A.indicator fun y => (μ y:ℝ≥0∞)) x))
      rw [hE,ENNReal.mul_top (mul_ne_zero (ENNReal.ofReal_pos.mpr hD).ne'
        (ENNReal.rpow_pos_of_nonneg hmass hτ).ne')]
      exact le_top
    · apply iSup_le
      intro x
      have HH := (H f F hs hE x).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left C 1) (by positivity))
          (by positivity))
      have H' := ENNReal.ofReal_le_ofReal HH
      rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul hD.le,ENNReal.ofReal_toReal hE,
        ← ENNReal.ofReal_rpow_of_nonneg (by positivity) hτ,← atomMass_finite μ F,hFS] at H'
      simpa only [mul_assoc,mul_left_comm,mul_comm] using H'
  · have hz : ∀ x, f x=0 := fun x => not_not.mp fun hx => he ⟨x,hF x hx⟩
    simp [supNorm,hz]

private theorem supported_uniform_bound_of_finite [Countable V] {τ m₀ : ℝ} (hτ : 0≤τ) (hm₀ : 0<m₀)
    (hm : ∀ x, m₀≤(μ x:ℝ)) (E : ℕ → (V → ℝ) → ℝ≥0∞)
    (h : ∃ C : ℝ, 0≤C ∧ ∀ (f : V → ℝ) (F : Finset V), (∀ x, f x≠0 → x∈F) →
      ∀ s : ℕ, 1≤s → E s f≠⊤ → ∀ x, |f x|≤C*(E s f).toReal*(∑ y ∈ F,(μ y:ℝ))^τ) :
    ∃ C : ℝ≥0∞, C≠⊤ ∧ ∀ (f : V → ℝ) (A : Set V), (∀ x, f x≠0 → x∈A) → atomMass μ A<⊤ →
      supNorm f≤C*atomMass μ A^τ*(⨅ s : {n : ℕ // 1≤n}, E s.val f) := by
  obtain ⟨C,hC,H⟩ := h
  refine ⟨ENNReal.ofReal (max C 1), ENNReal.ofReal_ne_top,fun f A hF hA => ?_⟩
  haveI : Nonempty {n : ℕ // 1≤n} := ⟨⟨1,le_rfl⟩⟩
  have hCoeff : ENNReal.ofReal (max C 1)*atomMass μ A^τ≠⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg hτ hA.ne)
  rw [ENNReal.mul_iInf (fun h _ => (hCoeff h).elim)]
  exact le_iInf fun s => supported_bound_at μ hτ hm₀ hm hC (E s.val)
    (fun f F hF => H f F hF s.val s.property) f A hF hA

/-- The supported bound in Corollary 2.7(iv) with the actual infimum
over the reference times. -/
theorem abstract_supported_infTimeEnergy [Countable V] {k : ℕ → V → V → ℝ≥0∞}
    (hk : IsAveraging μ k) {p α δ CU m₀ : ℝ} (hp : 1≤p) (hα : 0<α) (hδ : 0<δ)
    (hregime : δ<p*α ∨ (p=1 ∧ p*α=δ)) (hCU : 0<CU)
    (hU : ∀ n : ℕ, 1≤n → ∀ x y, k n x y≤ENNReal.ofReal (CU*(n:ℝ)^(-δ)))
    (hm₀ : 0<m₀) (hm : ∀ x, m₀≤(μ x:ℝ)) (hW : WeakMonotone μ k p α) :
    ∃ C : ℝ≥0∞, C≠⊤ ∧ ∀ (f : V → ℝ) (A : Set V), (∀ x, f x≠0 → x∈A) → atomMass μ A<⊤ →
      supNorm f≤C*atomMass μ A^(α/δ-1/p)*infTimeEnergy μ k p f := by
  rcases hregime with hsup | ⟨rfl,hcrit⟩
  · have hp0 : 0<p := by linarith
    have hτ : 0≤α/δ-1/p := by rw [sub_nonneg,div_le_div_iff₀ hp0 hδ]; nlinarith
    apply supported_uniform_bound_of_finite μ hτ hm₀ hm
    exact linfty_supported_of_P_WM hk hp hα hδ hsup hCU hU hm₀ hm hW
  · rw [one_mul] at hcrit
    subst δ
    have hτ : α/α-1/(1:ℝ)=0 := by simp [hα.ne']
    rw [hτ]
    apply supported_uniform_bound_of_finite μ (by norm_num : (0:ℝ)≤0) hm₀ hm
    obtain ⟨C,H⟩ := linfty_of_P_critical_WM hk hα hCU hU hm₀ hm hW
    refine ⟨C,C.2,fun f F hF s hs hN x => ?_⟩
    have HH := H f (memEllp_of_finsupp one_pos F hF) s hs x
    have H' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hN) HH
    simpa [abs_nonneg (f x),ENNReal.toReal_mul] using H'

/-- The one-step supported bound of Corollary 2.7(iv). -/
theorem abstract_supported [Countable V] {k : ℕ → V → V → ℝ≥0∞}
    (hk : IsAveraging μ k) {p α δ CU m₀ : ℝ} (hp : 1≤p) (hα : 0<α) (hδ : 0<δ)
    (hregime : δ<p*α ∨ (p=1 ∧ p*α=δ)) (hCU : 0<CU)
    (hU : ∀ n : ℕ, 1≤n → ∀ x y, k n x y≤ENNReal.ofReal (CU*(n:ℝ)^(-δ)))
    (hm₀ : 0<m₀) (hm : ∀ x, m₀≤(μ x:ℝ)) (hP : PropP μ k p α) :
    ∃ C : ℝ≥0∞, C≠⊤ ∧ ∀ (f : V → ℝ) (A : Set V), (∀ x, f x≠0 → x∈A) → atomMass μ A<⊤ →
      supNorm f≤C*atomMass μ A^(α/δ-1/p)*Nfun μ k p 1 f := by
  rcases hregime with hsup | ⟨rfl,hcrit⟩
  · have hp0 : 0<p := by linarith
    have hτ : 0≤α/δ-1/p := by rw [sub_nonneg,div_le_div_iff₀ hp0 hδ]; nlinarith
    obtain ⟨C,hC,H⟩ := linfty_supported_of_P hk hp hα hδ hsup hCU hU hm₀ hm hP
    exact ⟨ENNReal.ofReal (max C 1),ENNReal.ofReal_ne_top,
      supported_bound_at μ hτ hm₀ hm hC _ H⟩
  · rw [one_mul] at hcrit
    subst δ
    obtain ⟨C,H⟩ := linfty_of_P_critical hk hα hCU hU hm₀ hm hP
    refine ⟨C,ENNReal.coe_ne_top,fun f A hF hA => ?_⟩
    have hfin := finite_of_atomMass_lt_top μ hm₀ hm hA
    have hs (x : V) (hx : f x≠0) : x∈hfin.toFinset := hfin.mem_toFinset.mpr (hF x hx)
    have hh : supNorm f≤(C:ℝ≥0∞)*Nfun μ k 1 1 f :=
      iSup_le (H f (memEllp_of_finsupp one_pos hfin.toFinset hs))
    simpa [hα.ne'] using hh

/-- The infimum of the vertex masses in the logarithmic denominator. -/
def infAtomMass : ℝ := sInf (Set.range fun x => (μ x:ℝ))

theorem infAtomMass_le (x : V) : infAtomMass μ≤μ x :=
  csInf_le ⟨0,fun _ ⟨y,hy⟩ => hy ▸ NNReal.coe_nonneg (μ y)⟩ ⟨x,rfl⟩

/-- The critical exponential and logarithmic inequalities on finite-mass supports. -/
def CriticalEstimates (p : ℝ) (E : (V → ℝ) → ℝ≥0∞) : Prop :=
  ∃ c C A : ℝ, 0<c ∧ 0<C ∧ 0≤A ∧
    ∀ (Ω : Set V), 0<atomMass μ Ω → atomMass μ Ω<⊤ →
      ∀ f : V → ℝ, (∀ x, f x≠0 → x∈Ω) → E f≠⊤ →
        ((∃ x, f x≠0) → 0<(E f).toReal ∧
          (∑' x, if x∈Ω then Real.exp (c*(|f x|/(E f).toReal)^(p/(p-1)))*(μ x:ℝ) else 0)
            ≤C*(atomMass μ Ω).toReal) ∧
        supNorm f≤ENNReal.ofReal
          (A*(E f).toReal*Real.log (Real.exp 1*(atomMass μ Ω).toReal/infAtomMass μ)^((p-1)/p))

private theorem criticalEstimates_of_finset [Countable V] {p : ℝ} (hμ : 0 < infAtomMass μ)
    (E : (V → ℝ) → ℝ≥0∞)
    (H : ∃ c C A : ℝ, 0<c ∧ 0<C ∧ 0≤A ∧
      ∀ (f : V → ℝ) (F : Finset V), (∀ x, f x≠0 → x∈F) → E f≠⊤ →
        ((∃ x, f x≠0) → 0<(E f).toReal ∧
          ∑ x ∈ F,Real.exp (c*(|f x|/(E f).toReal)^(p/(p-1)))*(μ x:ℝ) ≤ C*∑ x ∈ F,(μ x:ℝ)) ∧
        ∀ x, f x≠0 →
          |f x|≤A*(E f).toReal*Real.log (Real.exp 1*(∑ y ∈ F,(μ y:ℝ))/infAtomMass μ)^((p-1)/p)) :
    CriticalEstimates μ p E := by
  obtain ⟨c,C,A,hc,hC,hA,H⟩ := H
  refine ⟨c,C,A,hc,hC,hA,fun Ω _ hΩ f hs hE => ?_⟩
  have hfin := finite_of_atomMass_lt_top μ hμ (infAtomMass_le μ) hΩ
  let F := hfin.toFinset
  have he : (F:Set V)=Ω := hfin.coe_toFinset
  have hf (x : V) (hx : f x≠0) : x∈F := by
    change x∈(F:Set V)
    rw [he]
    exact hs x hx
  have hMass : (atomMass μ Ω).toReal=∑ x ∈ F,(μ x:ℝ) := by
    rw [← he,atomMass_finite,ENNReal.toReal_ofReal (by positivity)]
  have H' := H f F hf hE
  rw [hMass]
  constructor
  · intro hn
    obtain ⟨hpos,Hexp⟩ := H'.1 hn
    refine ⟨hpos,?_⟩
    rw [← he,tsum_eq_sum (s := F) (fun x hx => by simp [hx])]
    simpa using Hexp
  · apply iSup_le
    intro x
    by_cases hz : f x=0
    · simp [hz]
    · exact ENNReal.ofReal_le_ofReal (H'.2 x hz)

/-- Corollary 2.8 at one reference step with the exact atomic mass infimum. -/
theorem critical_exponential_on_sets [Countable V] {k : ℕ → V → V → ℝ≥0∞}
    (hk : IsAveraging μ k) {p α δ CU : ℝ} (hp : 1<p) (hα : 0<α) (hcrit : p*α=δ)
    (hCU : 0<CU) (hU : ∀ n : ℕ, 1≤n → ∀ x y, k n x y≤ENNReal.ofReal (CU*(n:ℝ)^(-δ)))
    (hμ : 0 < infAtomMass μ) (hP : PropP μ k p α) :
    CriticalEstimates μ p (Nfun μ k p 1) := by
  obtain ⟨c,C,hc,hC,H⟩ := trudinger_nonzero μ hk hp hα hcrit hCU hU hμ (infAtomMass_le μ) hP
  obtain ⟨A,hA,hL⟩ := critical_logarithmic hk hp hα hcrit hCU hU hμ (infAtomMass_le μ) hP
  apply criticalEstimates_of_finset μ hμ
  exact ⟨c,C,A,hc,hC,hA,fun f F hF hf => ⟨fun hn => H f F hF hn hf,hL f F hF hf⟩⟩

/-- Corollary 2.8 under weak monotonicity at the infimum of reference energies. -/
theorem critical_exponential_on_sets_infTimeEnergy [Countable V] {k : ℕ → V → V → ℝ≥0∞}
    (hk : IsAveraging μ k) {p α δ CU : ℝ} (hp : 1<p) (hα : 0<α) (hcrit : p*α=δ)
    (hCU : 0<CU) (hU : ∀ n : ℕ, 1≤n → ∀ x y, k n x y≤ENNReal.ofReal (CU*(n:ℝ)^(-δ)))
    (hμ : 0 < infAtomMass μ) (hW : WeakMonotone μ k p α) :
    CriticalEstimates μ p (infTimeEnergy μ k p) := by
  obtain ⟨c,C,A,hc,hC,hA,H⟩ := trudinger_and_log_infTimeEnergy μ hk hp hα hcrit hCU hU hμ
    (infAtomMass_le μ) hW
  apply criticalEstimates_of_finset μ hμ
  exact ⟨c,C,A,hc,hC,hA,fun f F hF hf => ⟨(H f F hF hf).1,fun x _ => (H f F hF hf).2 x⟩⟩

end WeakMono
