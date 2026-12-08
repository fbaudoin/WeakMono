import WeakMono.KernelPerimeter

/-! Critical exponential estimates with positive denominators and with
the infimum over all positive reference times. -/

open scoped Classical BigOperators NNReal ENNReal Topology
open Filter

noncomputable section

namespace WeakMono

variable {V : Type} (μ : V → ℝ≥0)

def infTimeEnergy (k : ℕ → V → V → ℝ≥0∞) (p : ℝ) (f : V → ℝ) : ℝ≥0∞ :=
  ⨅ s : {n : ℕ // 1≤n}, Nfun μ k p s f

/-- At the critical exponent, the one-step denominator is positive for
every nonzero supported function of finite energy. -/
theorem trudinger_nonzero {k : ℕ → V → V → ℝ≥0∞} (hk : IsAveraging μ k)
    {p α δ CU m₀ : ℝ} (hp : 1<p) (hα : 0<α) (hcrit : p*α=δ) (hCU : 0<CU)
    (hU : ∀ n : ℕ, 1≤n → ∀ x y, k n x y≤ENNReal.ofReal (CU*(n:ℝ)^(-δ)))
    (hm₀ : 0<m₀) (hm : ∀ x, m₀≤(μ x:ℝ)) (hP : PropP μ k p α) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ (f : V → ℝ) (F : Finset V), (∀ x, f x≠0 → x∈F) →
      (∃ x, f x≠0) → Nfun μ k p 1 f≠⊤ →
      (0<(Nfun μ k p 1 f).toReal ∧
        ∑ x ∈ F,Real.exp (c*(|f x|/(Nfun μ k p 1 f).toReal)^(p/(p-1)))*(μ x:ℝ) ≤
          C*∑ x ∈ F,(μ x:ℝ)) := by
  obtain ⟨c,C,hc,hC,h⟩ := trudinger hk hp hα hcrit hCU hU hm₀ hm hP
  obtain ⟨A,hA,hLog⟩ := critical_logarithmic hk hp hα hcrit hCU hU hm₀ hm hP
  refine ⟨c,C+1,hc,by linarith,?_⟩
  intro f F hF ⟨x,hx⟩ hfin
  have H := hLog f F hF hfin x hx
  have hpos : 0<(Nfun μ k p 1 f).toReal := by
    by_contra hn
    have he : (Nfun μ k p 1 f).toReal=0 := le_antisymm (not_lt.mp hn) ENNReal.toReal_nonneg
    rw [he,mul_zero,zero_mul] at H
    exact (abs_pos.mpr hx).not_ge H
  exact ⟨hpos,(h f F hF hfin hpos).trans
    (mul_le_mul_of_nonneg_right (by linarith) (Finset.sum_nonneg fun _ _ => by positivity))⟩

private theorem finiteSum_exp_continuousAt {e : ℝ} (he : 0<e) (f : V → ℝ) (F : Finset V) (c p : ℝ) :
    ContinuousAt (fun t : ℝ => ∑ x ∈ F,Real.exp (c*(|f x|/t)^p)*(μ x:ℝ)) e := by
  classical
  have h (x : V) :
      ContinuousAt (fun t : ℝ => Real.exp (c*(|f x|/t)^p)*(μ x:ℝ)) e := by
    have hd : ContinuousAt (fun t : ℝ => |f x|/t) e :=
      continuousAt_const.div continuousAt_id he.ne'
    by_cases hx : f x=0
    · have H : (fun t : ℝ => Real.exp (c*(|f x|/t)^p)*(μ x:ℝ)) =
        (fun _ : ℝ => Real.exp (c*0^p)*(μ x:ℝ)) := by funext t; simp [hx]
      rw [H]
      exact continuousAt_const
    have h0 : |f x|/e≠0 := (div_pos (abs_pos.mpr hx) he).ne'
    have H : ContinuousAt (fun t : ℝ => c*(|f x|/t)^p) e :=
      continuousAt_const.mul (hd.rpow_const (Or.inl h0))
    exact (Real.continuous_exp.continuousAt.comp H).mul continuousAt_const
  induction F using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (continuousAt_const (y := (0:ℝ)) (x := e))
  | insert x F hx hF =>
    simp_rw [Finset.sum_insert hx]
    exact (h x).add hF

/-- The weak-monotonicity form of the critical estimates with the actual
infimum over the positive reference times. -/
theorem trudinger_and_log_infTimeEnergy {k : ℕ → V → V → ℝ≥0∞} (hk : IsAveraging μ k)
    {p α δ CU m₀ : ℝ} (hp : 1<p) (hα : 0<α) (hcrit : p*α=δ) (hCU : 0<CU)
    (hU : ∀ n : ℕ, 1≤n → ∀ x y, k n x y≤ENNReal.ofReal (CU*(n:ℝ)^(-δ)))
    (hm₀ : 0<m₀) (hm : ∀ x, m₀≤(μ x:ℝ)) (hW : WeakMonotone μ k p α) :
    ∃ c C Ap : ℝ, 0<c ∧ 0<C ∧ 0≤Ap ∧
      ∀ (f : V → ℝ) (F : Finset V), (∀ x, f x≠0 → x∈F) →
      infTimeEnergy μ k p f≠⊤ →
      ((∃ x, f x≠0) →
        0<(infTimeEnergy μ k p f).toReal ∧
          ∑ x ∈ F,Real.exp (c*(|f x|/(infTimeEnergy μ k p f).toReal)^(p/(p-1)))*(μ x:ℝ)≤
            C*∑ x ∈ F,(μ x:ℝ)) ∧
      (∀ x, |f x|≤Ap*(infTimeEnergy μ k p f).toReal*
        Real.log (Real.exp 1*(∑ y ∈ F,(μ y:ℝ))/m₀)^((p-1)/p)) := by
  obtain ⟨c,C,hc,hC,hExp⟩ := trudinger_WM hk hp hα hcrit hCU hU hm₀ hm hW
  obtain ⟨Ap,hAp,hLog⟩ := critical_logarithmic_WM hk hp hα hcrit hCU hU hm₀ hm hW
  refine ⟨c,C+1,Ap,hc,by linarith,hAp,?_⟩
  intro f F hF hFin
  let E := infTimeEnergy μ k p f
  let e := E.toReal
  let L := Real.log (Real.exp 1*(∑ y ∈ F,(μ y:ℝ))/m₀)^((p-1)/p)
  have he : 0≤e := ENNReal.toReal_nonneg
  have heq : ENNReal.ofReal e=E := ENNReal.ofReal_toReal hFin
  have hL : 0≤L := by
    dsimp only [L]
    rcases F.eq_empty_or_nonempty with h | ⟨x,hx⟩
    · simp [h, Real.rpow_nonneg]
    · have ht := (hm x).trans (Finset.single_le_sum (fun y _ => show (0:ℝ)≤μ y by positivity) hx)
      have hex : 1≤Real.exp (1:ℝ) := Real.one_le_exp_iff.mpr (by norm_num)
      exact Real.rpow_nonneg
        (Real.log_nonneg ((le_div_iff₀ hm₀).mpr (by simpa only [one_mul] using ht.trans (le_mul_of_one_le_left (by positivity) hex)))) _

  have hex (t : ℝ) (ht : e<t) : ∃ s : ℕ, 1≤s ∧ Nfun μ k p s f≠⊤ ∧
      e≤(Nfun μ k p s f).toReal ∧ (Nfun μ k p s f).toReal≤t := by
    have h : E<ENNReal.ofReal t := by rw [← heq]; exact (ENNReal.ofReal_lt_ofReal_iff (he.trans_lt ht)).mpr ht
    obtain ⟨s,hs⟩ := iInf_lt_iff.mp h
    have hsFin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hs.le
    refine ⟨s,s.property,hsFin,ENNReal.toReal_mono hsFin (iInf_le _ s),?_⟩
    exact ENNReal.toReal_le_of_le_ofReal (he.trans ht.le) hs.le
  have hlog (x : V) : |f x|≤Ap*e*L := by
    by_cases hx : f x=0
    · rw [hx,abs_zero]
      exact mul_nonneg (mul_nonneg hAp he) hL
    have H (t : ℝ) (ht : e<t) : |f x|≤Ap*t*L := by
      obtain ⟨s,hs,hsFin,_,hst⟩ := hex t ht
      exact (hLog f F hF s hs hsFin x hx).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hst hAp) hL)
    have hcont : ContinuousAt (fun t : ℝ => Ap*t*L) e := by fun_prop
    have hmem : ∀ᶠ t in 𝓝[Set.Ioi e] e, t ∈ Set.Ioi e := self_mem_nhdsWithin
    exact ge_of_tendsto hcont.continuousWithinAt (hmem.mono H)
  refine ⟨?_,hlog⟩
  intro ⟨x,hx⟩
  have hep : 0<e := by
    by_contra hn
    have h0 : e=0 := le_antisymm (not_lt.mp hn) he
    have h := hlog x
    rw [h0,mul_zero,zero_mul] at h
    exact (abs_pos.mpr hx).not_ge h
  refine ⟨hep,?_⟩
  let q := p/(p-1)
  have hq : 0<q := div_pos (by linarith) (by linarith)
  let J (t : ℝ) := ∑ x ∈ F,Real.exp (c*(|f x|/t)^q)*(μ x:ℝ)
  have H (t : ℝ) (ht : e<t) : J t≤(C+1)*∑ x ∈ F,(μ x:ℝ) := by
    obtain ⟨s,hs,hsFin,hse,hst⟩ := hex t ht
    have hpos : 0<(Nfun μ k p s f).toReal := hep.trans_le hse
    calc
      _ ≤ J (Nfun μ k p s f).toReal := by
        refine Finset.sum_le_sum fun y _ => ?_
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply Real.exp_le_exp.mpr
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (div_nonneg (abs_nonneg _) (he.trans ht.le))
          (div_le_div_of_nonneg_left (abs_nonneg _) hpos hst) hq.le) hc.le
      _ ≤ C*∑ x ∈ F,(μ x:ℝ) := hExp f F hF s hs hsFin hpos
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Finset.sum_nonneg fun _ _ => by positivity)
  have hcont : ContinuousAt J e := finiteSum_exp_continuousAt μ hep f F c q
  have hmem : ∀ᶠ t in 𝓝[Set.Ioi e] e, t ∈ Set.Ioi e := self_mem_nhdsWithin
  exact le_of_tendsto hcont.continuousWithinAt (hmem.mono H)

end WeakMono
