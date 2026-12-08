import WeakMono.CriticalEndpoint

/-! The Gagliardo–Nirenberg theorem at all finite and infinite exponents. -/

open scoped Classical BigOperators NNReal ENNReal

noncomputable section

namespace WeakMono

variable {V : Type} (μ : V → ℝ≥0)

/-- The weighted (L^r) norm, including the supremum at (r=\infty). -/
def normAtExponent (r : ℝ≥0∞) (f : V → ℝ) : ℝ≥0∞ :=
  if r=⊤ then supNorm f else ellpNorm μ r.toReal f

theorem normAtExponent_top (f : V → ℝ) : normAtExponent μ ⊤ f=supNorm f := by
  simp [normAtExponent]

theorem normAtExponent_ofReal {r : ℝ} (hr : 0≤r) (f : V → ℝ) :
    normAtExponent μ (ENNReal.ofReal r) f=ellpNorm μ r f := by
  simp [normAtExponent,hr]

private theorem ellpNorm_pos_of_exists_ne_zero {r : ℝ} (hr : 0<r)
    (hμ : ∀ x, 0<μ x) {f : V → ℝ} (hf : ∃ x, f x≠0) : 0<ellpNorm μ r f := by
  obtain ⟨x,hx⟩ := hf
  unfold ellpNorm
  apply ENNReal.rpow_pos_of_nonneg _ (by positivity)
  have hz : (0:ℝ≥0∞)<(μ x:ℝ≥0∞) := by exact_mod_cast hμ x
  exact (pos_iff_ne_zero.mpr (mul_ne_zero
    (ENNReal.rpow_pos_of_nonneg (ENNReal.ofReal_pos.mpr (abs_pos.mpr hx)) hr.le).ne' hz.ne')).trans_le
    (le_tsum (fun y => ENNReal.ofReal |f y|^r*(μ y:ℝ≥0∞)) x)

private theorem normAtExponent_pos_of_exists_ne_zero {r : ℝ≥0∞} (hr : 0<r)
    (hμ : ∀ x, 0<μ x) {f : V → ℝ} (hf : ∃ x, f x≠0) :
    0<normAtExponent μ r f := by
  by_cases h : r=⊤
  · obtain ⟨x,hx⟩ := hf
    rw [h,normAtExponent_top]
    exact (ENNReal.ofReal_pos.mpr (abs_pos.mpr hx)).trans_le
      (le_iSup (fun y => ENNReal.ofReal |f y|) x)
  · rw [normAtExponent,ite_eq_right h]
    exact ellpNorm_pos_of_exists_ne_zero μ (ENNReal.toReal_pos hr.ne' h) hμ hf

private theorem normAtExponent_zero {r : ℝ≥0∞} (hr : 0<r) :
    normAtExponent μ r (fun _ => 0)=0 := by
  by_cases h : r=⊤
  · rw [h,normAtExponent_top,supNorm]
    simp
  · have hr' := ENNReal.toReal_pos hr.ne' h
    simp [normAtExponent,h,ellpNorm,hr',ENNReal.zero_rpow_of_pos hr']

private theorem linfty_super_ENNReal {k : ℕ → V → V → ℝ≥0∞}
    (hk : IsAveraging μ k) {p α δ CU m₀ b : ℝ} (hp : 1≤p) (hα : 0<α) (hδ : 0<δ)
    (hs : δ<p*α) (hb : 0<b) (hCU : 0<CU)
    (hU : ∀ n : ℕ, 1≤n → ∀ x y, k n x y≤ENNReal.ofReal (CU*(n:ℝ)^(-δ)))
    (hm₀ : 0<m₀) (hm : ∀ x, m₀≤(μ x:ℝ)) (hP : PropP μ k p α) :
    let θ := p*δ/(p*δ+b*(p*α-δ))
    ∃ C : ℝ≥0∞, C≠⊤ ∧ ∀ f : V → ℝ, MemEllp μ p f →
      supNorm f≤C*ellpNorm μ b f^(1-θ)*Nfun μ k p 1 f^θ := by
  intro θ
  have hp' : 0<p := by linarith
  have hD : 0<p*δ+b*(p*α-δ) := add_pos (mul_pos hp' hδ) (mul_pos hb (by linarith))
  have hθ : 0<θ := div_pos (mul_pos hp' hδ) hD
  have hθ' : θ<1 := (div_lt_one hD).mpr (lt_add_of_pos_right _ (mul_pos hb (by linarith)))
  have hbθ : 0<1-θ := by linarith
  obtain ⟨C,hC,H⟩ := linfty_of_P_super hk hp hα hδ hs hb hCU hU hm₀ hm hP
  obtain ⟨_,_,HH⟩ := linfty_of_P_super hk hp hα hδ hs hp' hCU hU hm₀ hm hP
  refine ⟨ENNReal.ofReal (max C 1),ENNReal.ofReal_ne_top,fun f hf => ?_⟩
  have hc : ENNReal.ofReal (max C 1)≠0 := (ENNReal.ofReal_pos.mpr ((by norm_num : (0:ℝ)<1).trans_le
    (le_max_right _ _))).ne'
  by_cases hf0 : ∀ x, f x=0
  · simp [supNorm,hf0]
  have hfn : ∃ x, f x≠0 := not_forall.mp hf0
  have hm' (x : V) : 0<μ x := by exact_mod_cast hm₀.trans_le (hm x)
  have hB : ellpNorm μ b f≠0 := (ellpNorm_pos_of_exists_ne_zero μ hb hm' hfn).ne'
  have hN : Nfun μ k p 1 f≠0 := by
    intro hz
    obtain ⟨x,hx⟩ := hfn
    have H := HH f hf hf (by simp [hz]) x
    have he : 0<p*δ/(p*δ+p*(p*α-δ)) :=
      div_pos (mul_pos hp' hδ) (add_pos (mul_pos hp' hδ) (mul_pos hp' (by linarith)))
    rw [hz,ENNReal.toReal_zero,Real.zero_rpow he.ne',mul_zero,zero_mul] at H
    exact (abs_pos.mpr hx).not_ge H
  by_cases hBt : ellpNorm μ b f=⊤
  · rw [hBt, ENNReal.top_rpow_of_pos hbθ, ENNReal.mul_top hc,
      ENNReal.top_mul ((ENNReal.rpow_eq_zero_iff_of_pos hθ).not.mpr hN)]
    exact le_top
  by_cases hNt : Nfun μ k p 1 f=⊤
  · rw [hNt, ENNReal.top_rpow_of_pos hθ, ENNReal.mul_top
      (mul_ne_zero hc ((ENNReal.rpow_eq_zero_iff_of_pos hbθ).not.mpr hB))]
    exact le_top
  apply iSup_le
  intro x
  have Hr := H f hf (lt_top_iff_ne_top.mpr hBt) hNt x
  have Hr' := Hr.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left C (1:ℝ)) (by positivity)) (by positivity))
  apply (ENNReal.ofReal_le_ofReal Hr').trans_eq
  change ENNReal.ofReal
    (max C 1*(Nfun μ k p 1 f).toReal^θ*(ellpNorm μ b f).toReal^(1-θ))=_
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (hC.trans (le_max_left _ _)),
    ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hθ.le,
    ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hbθ.le,
    ENNReal.ofReal_toReal hNt,ENNReal.ofReal_toReal hBt]
  ac_rfl

private theorem exponent_relation {p α δ b θ t : ℝ} (hp : 0<p) (hδ : 0<δ) (hb : 0<b)
    (h : t=θ*(1/p-α/δ)+(1-θ)/b) :
    (1-b*t)*(p*δ)=θ*(p*δ+b*(p*α-δ)) := by
  have he : p*δ*(1/p-α/δ)=δ-p*α := by
    field_simp <;> ring
  have H := congrArg (b*·) h
  change b*t=b*(θ*(1/p-α/δ)+(1-θ)/b) at H
  rw [mul_add,mul_comm b ((1-θ)/b),div_mul_cancel₀ _ hb.ne'] at H
  calc
    _ = (θ-b*θ*(1/p-α/δ))*(p*δ) := by rw [H]; ring
    _ = θ*(p*δ)-b*θ*(p*δ*(1/p-α/δ)) := by ring
    _ = _ := by rw [he]; ring

/-- Theorem 2.6. Both exponents can take the value infinity, with
(1/\infty=0). At `θ=1` the zeroth power of the input norm is one. -/
theorem abstract_gagliardoNirenberg [Countable V] {k : ℕ → V → V → ℝ≥0∞}
    (hk : IsAveraging μ k) {p α δ CU m₀ θ : ℝ} {a b : ℝ≥0∞}
    (hp : 1≤p) (hα : 0<α) (hδ : 0<δ) (hCU : 0<CU)
    (hU : ∀ n : ℕ, 1≤n → ∀ x y, k n x y≤ENNReal.ofReal (CU*(n:ℝ)^(-δ)))
    (hm₀ : 0<m₀) (hm : ∀ x, m₀≤(μ x:ℝ)) (hP : PropP μ k p α)
    (ha : 0<a) (hb : 0<b) (hθ : 0<θ) (hθ₁ : θ≤1)
    (hrel : 1/a.toReal=θ*(1/p-α/δ)+(1-θ)/b.toReal)
    (hc : p*α=δ → 1<p → a≠⊤) :
    ∃ C : ℝ≥0∞, C≠⊤ ∧ ∀ f : V → ℝ, MemEllp μ p f →
      normAtExponent μ a f≤C*normAtExponent μ b f^(1-θ)*Nfun μ k p 1 f^θ := by
  have hp' : 0<p := by linarith
  have hi : p*δ*(1/p-α/δ)=δ-p*α := by field_simp <;> ring
  by_cases hat : a=⊤
  · subst a
    simp only [ENNReal.toReal_top,div_zero] at hrel
    simp only [normAtExponent_top]
    by_cases hbt : b=⊤
    · subst b
      rw [ENNReal.toReal_top,div_zero,add_zero] at hrel
      have hh := (mul_eq_zero.mp hrel.symm).resolve_left hθ.ne'
      rw [hh,mul_zero] at hi
      have hcrit : p*α=δ := by linarith
      have he : p=1 := by
        by_contra hn
        exact hc hcrit (lt_of_le_of_ne hp (Ne.symm hn)) rfl
      subst p
      simp only [one_mul] at hcrit
      subst δ
      exact linfty_of_P_critical_interp hk hα hCU hU hm₀ hm hP hθ hθ₁
    · let B := b.toReal
      have hB : 0<B := ENNReal.toReal_pos hb.ne' hbt
      have hrel' : 0=θ*(1/p-α/δ)+(1-θ)/B := hrel
      have hs : δ≤p*α := by
        by_contra! h
        have h1 : 0<1/p-α/δ := by
          by_contra! he
          linarith [mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hp'.le hδ.le) he]
        linarith [mul_pos hθ h1, div_nonneg (sub_nonneg.mpr hθ₁) hB.le]
      simp only [normAtExponent, hbt, ite_false]
      rcases hs.eq_or_lt with he | hsup
      · have ht : 1/p-α/δ=0 := by
          have hz : p*δ*(1/p-α/δ)=0 := by linarith
          exact (mul_eq_zero.mp hz).resolve_left (mul_pos hp' hδ).ne'
        rw [ht,mul_zero,zero_add] at hrel'
        have hθ' := (div_eq_zero_iff.mp hrel'.symm).resolve_right hB.ne'
        have hθeq : θ=1 := by linarith
        have hpEq : p=1 := by
          by_contra hn
          exact hc he.symm (lt_of_le_of_ne hp (Ne.symm hn)) rfl
        subst p
        subst θ
        simp only [one_mul] at he
        subst δ
        obtain ⟨C,hC⟩ := linfty_of_P_critical hk hα hCU hU hm₀ hm hP
        refine ⟨C,ENNReal.coe_ne_top,fun f hf => ?_⟩
        have H : supNorm f≤(C:ℝ≥0∞)*Nfun μ k 1 1 f := iSup_le (hC f hf)
        simpa only [sub_self,ENNReal.rpow_zero,mul_one,ENNReal.rpow_one] using H
      · have hd : 0<p*δ+B*(p*α-δ) :=
          add_pos (mul_pos hp' hδ) (mul_pos hB (by linarith))
        have H := exponent_relation hp' hδ hB hrel'
        have hθeq : θ=p*δ/(p*δ+B*(p*α-δ)) := by
          apply (eq_div_iff hd.ne').mpr
          simpa using H.symm
        rw [hθeq]
        exact linfty_super_ENNReal μ hk hp hα hδ hsup hB hCU hU hm₀ hm hP
  · let A := a.toReal
    have hA : 0<A := ENNReal.toReal_pos ha.ne' hat
    simp only [normAtExponent,hat,ite_false]
    rcases hθ₁.eq_or_lt with hθeq | hθlt
    · subst θ
      simp only [one_mul,sub_self,zero_div,add_zero] at hrel
      have hpos : 0<1/p-α/δ := hrel ▸ (one_div_pos.mpr hA)
      have hs : p*α<δ := by linarith [mul_pos (mul_pos hp' hδ) hpos]
      have hq : p*δ/(δ-p*α)=A := by
        have H : (p*δ)*(1/A)=δ-p*α := by rw [show 1/A=1/p-α/δ from hrel]; exact hi
        apply (div_eq_iff (by linarith : δ-p*α≠0)).mpr
        rw [← H]
        field_simp
      obtain ⟨C,hC⟩ := sobolev_of_P hk hp hα hs hCU hU hm₀ hm hP
      refine ⟨C,ENNReal.coe_ne_top,fun f hf => ?_⟩
      have H := hC f hf
      rw [hq] at H
      simpa only [sub_self,ENNReal.rpow_zero,mul_one,ENNReal.rpow_one] using H
    by_cases hbt : b=⊤
    · subst b
      simp only [ENNReal.toReal_top,div_zero,add_zero,ite_true] at hrel ⊢
      have hpos : 0<1/p-α/δ := by
        by_contra! h
        linarith [mul_nonpos_of_nonneg_of_nonpos hθ.le h,one_div_pos.mpr hA]
      have hs : p*α<δ := by linarith [mul_pos (mul_pos hp' hδ) hpos]
      let q := p*δ/(δ-p*α)
      have hq : 0<q := div_pos (mul_pos hp' hδ) (by linarith)
      have hθeq : θ=q/A := by
        have H := congrArg (p*δ*·) hrel
        change p*δ*(1/A)=p*δ*(θ*(1/p-α/δ)) at H
        rw [show p*δ*(θ*(1/p-α/δ))=θ*(p*δ*(1/p-α/δ)) by ring, hi] at H
        apply (eq_div_iff hA.ne').mpr
        dsimp only [q]
        apply (eq_div_iff (by linarith : δ-p*α≠0)).mpr
        calc
          θ*A*(δ-p*α)= (θ*(δ-p*α))*A := by ring
          _ = p*δ := by rw [← H]; field_simp
      have hqa : q≤A := (div_le_one hA).mp (hθeq ▸ hθlt.le)
      rw [hθeq]
      exact gn_of_P_sup hk hp hα hs hCU hU hm₀ hm hP hqa
    · let B := b.toReal
      have hB : 0<B := ENNReal.toReal_pos hb.ne' hbt
      simp only [hbt,ite_false]
      rcases lt_trichotomy (p*α) δ with hs | he | hs
      · obtain ⟨C,hC⟩ := gn_of_P hk hp hα hs hCU hU hm₀ hm hP hA hB hθ hθlt hrel
        exact ⟨C,ENNReal.coe_ne_top,hC⟩
      · have HH := exponent_relation hp' hδ hB hrel
        rw [he,sub_self,mul_zero,add_zero] at HH
        have H : 1-B/A=θ := by
          apply mul_right_cancel₀ (mul_pos hp' hδ).ne'
          simpa only [div_eq_mul_inv,one_mul] using HH
        have hBA : B<A := by
          have h : B/A<1 := by linarith
          exact (div_lt_one hA).mp h
        obtain ⟨C,hC,H'⟩ := gn_critical hk hp hα he hB hBA hCU hU hm₀ hm hP
        refine ⟨C,hC,fun f hf => (H' f hf).trans_eq ?_⟩
        rw [H,show 1-θ=B/A by linarith]
        ac_rfl
      · have hden : 0<p*δ+B*(p*α-δ) := add_pos (mul_pos hp' hδ) (mul_pos hB (by linarith))
        have hrel' : 1/A=θ*(1/p-α/δ)+(1-θ)/B := hrel
        have HH := exponent_relation hp' hδ hB hrel'
        have H : θ=p*δ/(p*δ+B*(p*α-δ))*(1-B/A) := by
          rw [div_mul_eq_mul_div]
          apply (eq_div_iff hden.ne').mpr
          rw [← HH]
          ring
        have hBA : B<A := by
          have h := mul_pos hθ hden
          rw [← HH] at h
          have h' := pos_of_mul_pos_left h (mul_pos hp' hδ).le
          exact (div_lt_one hA).mp (by rw [div_eq_mul_inv]; simpa only [one_div] using sub_pos.mp h')
        rw [H]
        obtain ⟨C,hC,H'⟩ := gn_of_P_super hk hp hα hδ hs hB hBA hCU hU hm₀ hm hP
        exact ⟨C,hC,fun f hf => (H' f hf).trans_eq (by ac_rfl)⟩

private theorem normAtExponent_wmEmbed {r : ℝ≥0∞} (hr : 0<r) (t : ℕ) (f : V → ℝ) :
    normAtExponent (wmMass μ) r (wmEmbed t f)=normAtExponent μ r f := by
  by_cases h : r=⊤
  · rw [h, normAtExponent_top, normAtExponent_top, supNorm_wmEmbed]
  · simp only [normAtExponent,h,ite_false]
    exact ellpNorm_wmEmbed (ENNReal.toReal_pos hr.ne' h) t f

/-- The constant in Theorem 2.6 under weak monotonicity can be chosen
uniformly over the reference times. -/
theorem abstract_gagliardoNirenberg_uniform [Countable V] {k : ℕ → V → V → ℝ≥0∞}
    (hk : IsAveraging μ k) {p α δ CU m₀ θ : ℝ} {a b : ℝ≥0∞}
    (hp : 1≤p) (hα : 0<α) (hδ : 0<δ) (hCU : 0<CU)
    (hU : ∀ n : ℕ, 1≤n → ∀ x y, k n x y≤ENNReal.ofReal (CU*(n:ℝ)^(-δ)))
    (hm₀ : 0<m₀) (hm : ∀ x, m₀≤(μ x:ℝ)) (hW : WeakMonotone μ k p α)
    (ha : 0<a) (hb : 0<b) (hθ : 0<θ) (hθ₁ : θ≤1)
    (hrel : 1/a.toReal=θ*(1/p-α/δ)+(1-θ)/b.toReal)
    (hc : p*α=δ → 1<p → a≠⊤) :
    ∃ C : ℝ≥0∞, C≠⊤ ∧ ∀ f : V → ℝ, MemEllp μ p f → ∀ s : ℕ, 1≤s →
      normAtExponent μ a f≤C*normAtExponent μ b f^(1-θ)*Nfun μ k p s f^θ := by
  obtain ⟨C,hC,H⟩ := abstract_gagliardoNirenberg (wmMass μ) (wmStack_isAveraging hk)
    hp hα hδ hCU (wmStack_ultra hδ.le hU) hm₀ (wmMass_lower hm) (propP_wmStack hp hα.le hW)
    ha hb hθ hθ₁ hrel hc
  refine ⟨C,hC,fun f hf s hs => ?_⟩
  have hp' : 0<p := by linarith
  have H' := H _ (memEllp_wmEmbed hp' (s-1) hf)
  rwa [normAtExponent_wmEmbed μ ha,normAtExponent_wmEmbed μ hb,Nfun_wmEmbed_one k hp' hs] at H'

private theorem le_infTimeEnergy_rpow {k : ℕ → V → V → ℝ≥0∞} {p θ : ℝ}
    (hθ : 0<θ) (f : V → ℝ) {A B : ℝ≥0∞}
    (h : ∀ s : ℕ, 1≤s → A≤B*Nfun μ k p s f^θ)
    (hfin : B≠⊤ ∨ infTimeEnergy μ k p f≠0) :
    A≤B*infTimeEnergy μ k p f^θ := by
  haveI : Nonempty {n : ℕ // 1≤n} := ⟨⟨1,le_rfl⟩⟩
  rw [infTimeEnergy,ENNReal.iInf_rpow_of_pos hθ,ENNReal.mul_iInf]
  · exact le_iInf fun s => h s.val s.property
  · intro hB hE
    have hF : infTimeEnergy μ k p f=0 := by
      apply (ENNReal.rpow_eq_zero_iff_of_pos hθ).mp
      rw [infTimeEnergy,ENNReal.iInf_rpow_of_pos hθ]
      exact hE
    exact (hfin.elim (fun h => h hB) (fun h => h hF)).elim

/-- In the weak-monotonicity regime the infimum of all reference energies
is positive for every nonzero (\ell^p) function. -/
theorem infTimeEnergy_pos [Countable V] {k : ℕ → V → V → ℝ≥0∞} (hk : IsAveraging μ k)
    {p α δ CU m₀ : ℝ} (hp : 1≤p) (hα : 0<α) (hδ : 0<δ) (hCU : 0<CU)
    (hU : ∀ n : ℕ, 1≤n → ∀ x y, k n x y≤ENNReal.ofReal (CU*(n:ℝ)^(-δ)))
    (hm₀ : 0<m₀) (hm : ∀ x, m₀≤(μ x:ℝ)) (hW : WeakMonotone μ k p α)
    {f : V → ℝ} (hf : MemEllp μ p f) (hn : ∃ x, f x≠0) :
    0 < infTimeEnergy μ k p f := by
  have hp' : 0<p := by linarith
  let θ := δ/(2*(δ+p*α))
  have hd : 0<δ+p*α := add_pos hδ (mul_pos hp' hα)
  have hθ : 0<θ := div_pos hδ (by positivity)
  have hθ₁ : θ≤1 := (div_le_one (by positivity : 0<2*(δ+p*α))).mpr (by nlinarith)
  let r := 1/p-θ*α/δ
  have hr : 0<r := by
    have he : r=1/p-α/(2*(δ+p*α)) := by dsimp only [r,θ]; field_simp
    rw [he, sub_pos,div_lt_div_iff₀ (by positivity) hp']
    nlinarith [mul_pos hp' hα]
  let a := ENNReal.ofReal r⁻¹
  let b := ENNReal.ofReal p
  have ha : 0<a := ENNReal.ofReal_pos.mpr (inv_pos.mpr hr)
  have hb : 0<b := ENNReal.ofReal_pos.mpr hp'
  have hrel : 1/a.toReal=θ*(1/p-α/δ)+(1-θ)/b.toReal := by
    dsimp only [a,b]
    rw [ENNReal.toReal_ofReal (inv_nonneg.mpr hr.le),ENNReal.toReal_ofReal hp'.le,
      one_div,inv_inv]
    dsimp only [r]
    ring
  obtain ⟨C,hC,H⟩ := abstract_gagliardoNirenberg_uniform μ hk hp hα hδ hCU hU hm₀ hm hW
    ha hb hθ hθ₁ hrel (fun _ _ => ENNReal.ofReal_ne_top)
  have hB : C*normAtExponent μ b f^(1-θ)≠⊤ := by
    rw [normAtExponent_ofReal μ hp'.le]
    exact ENNReal.mul_ne_top hC (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hθ₁) hf.ne)
  have H' := le_infTimeEnergy_rpow μ hθ f (H f hf) (Or.inl hB)
  by_contra! hz
  have hz' := le_antisymm hz (zero_le : (0:ℝ≥0∞)≤_)
  rw [hz',ENNReal.zero_rpow_of_pos hθ,mul_zero] at H'
  have hm' (x : V) : 0<μ x := by exact_mod_cast hm₀.trans_le (hm x)
  exact (normAtExponent_pos_of_exists_ne_zero μ ha hm' hn).not_ge H'

/-- The weak-monotonicity form of Theorem 2.6 with the infimum over
all positive reference times. -/
theorem abstract_gagliardoNirenberg_infTimeEnergy [Countable V] {k : ℕ → V → V → ℝ≥0∞}
    (hk : IsAveraging μ k) {p α δ CU m₀ θ : ℝ} {a b : ℝ≥0∞}
    (hp : 1≤p) (hα : 0<α) (hδ : 0<δ) (hCU : 0<CU)
    (hU : ∀ n : ℕ, 1≤n → ∀ x y, k n x y≤ENNReal.ofReal (CU*(n:ℝ)^(-δ)))
    (hm₀ : 0<m₀) (hm : ∀ x, m₀≤(μ x:ℝ)) (hW : WeakMonotone μ k p α)
    (ha : 0<a) (hb : 0<b) (hθ : 0<θ) (hθ₁ : θ≤1)
    (hrel : 1/a.toReal=θ*(1/p-α/δ)+(1-θ)/b.toReal)
    (hc : p*α=δ → 1<p → a≠⊤) :
    ∃ C : ℝ≥0∞, C≠⊤ ∧ ∀ f : V → ℝ, MemEllp μ p f →
      normAtExponent μ a f≤C*normAtExponent μ b f^(1-θ)*infTimeEnergy μ k p f^θ := by
  obtain ⟨C,hC,H⟩ := abstract_gagliardoNirenberg_uniform μ hk hp hα hδ hCU hU hm₀ hm hW
    ha hb hθ hθ₁ hrel hc
  refine ⟨C,hC,fun f hf => ?_⟩
  by_cases hf0 : ∀ x, f x=0
  · rw [funext hf0,normAtExponent_zero μ ha]
    exact zero_le
  · exact le_infTimeEnergy_rpow μ hθ f (H f hf) (Or.inr
      (infTimeEnergy_pos μ hk hp hα hδ hCU hU hm₀ hm hW hf (not_forall.mp hf0)).ne')

end WeakMono
