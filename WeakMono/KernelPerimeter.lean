import WeakMono.Basic

/-! Kernel perimeter on arbitrary sets of finite measure, including the
endpoint Sobolev equivalence. -/

open scoped Classical BigOperators NNReal ENNReal
open MeasureTheory

noncomputable section

namespace WeakMono

variable {V : Type} [Countable V] (μ : V → ℝ≥0)

def atomMass (A : Set V) : ℝ≥0∞ := ∑' x, A.indicator (fun x => (μ x:ℝ≥0∞)) x

def kernelSetPerimeter (k : ℕ → V → V → ℝ≥0∞) (α : ℝ) (A : Set V) : ℝ≥0∞ :=
  besov μ k 1 α (A.indicator (fun _ => (1:ℝ)))

omit [Countable V] in
theorem kernelSetPerimeter_finite (k : ℕ → V → V → ℝ≥0∞) (α : ℝ) (F : Finset V) :
    kernelSetPerimeter μ k α (F:Set V)=kernelPerimeter μ k α F := by
  unfold kernelSetPerimeter kernelPerimeter
  congr 1
  funext x
  simp [Set.indicator_apply]

omit [Countable V] in
theorem atomMass_finite (F : Finset V) : atomMass μ (F:Set V)=ENNReal.ofReal (∑ x ∈ F,(μ x:ℝ)) := by
  rw [atomMass,tsum_eq_sum (s := F),ENNReal.ofReal_sum_of_nonneg (by intros; positivity)]
  · exact Finset.sum_congr rfl fun x hx => by simp [hx]
  · intro x hx
    simp [hx]

omit [Countable V] in
theorem ellpNorm_indicator_eq_atomMass {p : ℝ} (hp : 0<p) (A : Set V) :
    ellpNorm μ p (A.indicator (fun _ => (1:ℝ)))=(atomMass μ A)^(1/p) := by
  unfold ellpNorm atomMass
  congr 1
  refine tsum_congr fun x => ?_
  by_cases h : x∈A <;> simp [h,ENNReal.zero_rpow_of_pos hp]

omit [Countable V] in
theorem memEllp_one_indicator_of_mass_lt_top (A : Set V) (hA : atomMass μ A<⊤) :
    MemEllp μ 1 (A.indicator (fun _ => (1:ℝ))) := by
  rw [MemEllp,ellpNorm_indicator_eq_atomMass μ one_pos,div_one,ENNReal.rpow_one]
  exact hA

omit [Countable V] in
theorem supNorm_indicator_eq_one {A : Set V} (hA : A.Nonempty) :
    supNorm (A.indicator (fun _ => (1:ℝ)))=1 := by
  obtain ⟨x,hx⟩ := hA
  apply le_antisymm
  · apply iSup_le
    intro y
    by_cases h : y∈A <;> simp [h]
  · exact (show ENNReal.ofReal |A.indicator (fun _ => (1:ℝ)) x|=1 by simp [hx]).ge.trans
      (le_iSup (fun y => ENNReal.ofReal |A.indicator (fun _ => (1:ℝ)) y|) x)

omit [Countable V] in
theorem atomMass_superlevel_lt_top {f : V → ℝ} (hf : MemEllp μ 1 f) {t : ℝ} (ht : 0<t) :
    atomMass μ {x | t<f x}<⊤ := by
  have h : ENNReal.ofReal t*atomMass μ {x | t<f x}≤ellpNorm μ 1 f := by
    unfold atomMass ellpNorm
    rw [div_one,ENNReal.rpow_one,← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun x => ?_
    by_cases hx : t<f x
    · simp only [Set.indicator_apply,Set.mem_ofPred_eq,hx,ite_true]
      rw [ENNReal.rpow_one]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hx.le.trans (le_abs_self _))) _
    · simp [hx]
  by_contra hn
  have e : atomMass μ {x | t<f x}=⊤ := top_unique (not_lt.mp hn)
  rw [e,ENNReal.mul_top (ENNReal.ofReal_pos.mpr ht).ne'] at h
  exact hf.not_ge h

omit [Countable V] in
private theorem absPart_Nfun_le (k : ℕ → V → V → ℝ≥0∞) (f : V → ℝ) :
    Nfun μ k 1 1 (fun x => |f x|)≤Nfun μ k 1 1 f := by
  have h := Nfun_comp_le (m := μ) k one_pos lipschitzWith_one_norm 1 f
  have he : (fun x : ℝ => ‖x‖) ∘ f=fun x => |f x| := by funext x; exact Real.norm_eq_abs _
  rw [← he]
  simpa only [ENNReal.coe_one,one_mul] using h

omit [Countable V] in
private theorem cappedAbs_Nfun_le (k : ℕ → V → V → ℝ≥0∞) (f : V → ℝ) (L : ℝ) :
    Nfun μ k 1 1 (fun x => min |f x| L)≤Nfun μ k 1 1 f := by
  have h (a b : ℝ) : |min a L-min b L|≤|a-b| := by
    rcases le_total a b with hab | hba
    · rw [abs_of_nonpos (sub_nonpos.mpr (min_le_min_right _ hab)),abs_of_nonpos (sub_nonpos.mpr hab)]
      rcases le_total L a with h | h
      · rw [min_eq_right h,min_eq_right (h.trans hab)]
        linarith
      · rw [min_eq_left h]
        linarith [min_le_left b L]
    · rw [abs_of_nonneg (sub_nonneg.mpr (min_le_min_right _ hba)),abs_of_nonneg (sub_nonneg.mpr hba)]
      rcases le_total L b with h | h
      · rw [min_eq_right h,min_eq_right (h.trans hba)]
        linarith
      · rw [min_eq_left h]
        linarith [min_le_left a L]
  unfold Nfun
  simp only [div_one,ENNReal.rpow_one]
  exact tsum_le_tsum fun x => tsum_le_tsum fun y => mul_le_mul_left
    (ENNReal.ofReal_le_ofReal ((h _ _).trans (abs_abs_sub_abs_le_abs_sub _ _))) _

omit [Countable V] in
private theorem finite_level_control {g : V → ℝ} {f : V → ℝ} (hf : MemEllp μ 1 f)
    (hg : ∀ x, 0≤g x) (hgf : ∀ x, g x≤|f x|) :
    MemEllp μ 1 g := by
  unfold MemEllp ellpNorm at hf ⊢
  simp only [div_one,ENNReal.rpow_one]
  exact (tsum_le_tsum fun x => mul_le_mul_left (ENNReal.ofReal_le_ofReal
    ((abs_of_nonneg (hg x)).trans_le (hgf x))) _).trans_lt (by simpa using hf)

/-- Layer cake converts a finite-measure isoperimetric estimate into the
L¹ Sobolev inequality at finite q. -/
theorem sobolev_of_set_perimeter {k : ℕ → V → V → ℝ≥0∞} {q : ℝ} (hq : 1<q)
    {C : ℝ≥0∞} (hC : C≠⊤)
    (hiso : ∀ A : Set V, atomMass μ A<⊤ →
      (atomMass μ A)^(1/q)≤C*Nfun μ k 1 1 (A.indicator (fun _ => (1:ℝ)))) :
    ∀ f : V → ℝ, MemEllp μ 1 f → ellpNorm μ q f≤C*Nfun μ k 1 1 f := by
  intro f hf
  have hq' : 0<q := by linarith
  have hBound (L : ℝ) (hL : 0≤L) :
      ellpNorm μ q (fun x => min |f x| L)≤C*Nfun μ k 1 1 f := by
    let g (x : V) := min |f x| L
    have hg (x : V) : 0≤g x := le_min (abs_nonneg _) hL
    have hgf (x : V) : g x≤|f x| := min_le_left _ _
    have hg1 := finite_level_control μ hf hg hgf
    have hfin : (∑' x, ENNReal.ofReal (g x)^q*(μ x:ℝ≥0∞))≠⊤ := by
      have h : ∑' x, ENNReal.ofReal (g x)^q*(μ x:ℝ≥0∞)≤
          ENNReal.ofReal L^(q-1)*ellpNorm μ 1 g := by
        unfold ellpNorm
        simp only [div_one,ENNReal.rpow_one]
        rw [← ENNReal.tsum_mul_left]
        refine tsum_le_tsum fun x => ?_
        nth_rewrite 1 [show q=(q-1)+1 by ring]
        rw [ENNReal.rpow_add_of_nonneg _ _ (by linarith) zero_le_one,
          ENNReal.rpow_one,abs_of_nonneg (hg x),mul_assoc]
        have hLg : g x≤L := min_le_right _ _
        exact mul_le_mul_left (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hLg) (by linarith : 0≤q-1)) _
      exact ne_top_of_le_ne_top (ENNReal.mul_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top) hg1.ne) h
    have h := ellpNorm_le_lintegral_level (m := μ) hq g hg hfin
    have hlevel (t : ℝ) (ht : t∈Set.Ioi (0:ℝ)) :
        (∑' x, (Set.Iio (g x)).indicator (fun _ => (μ x:ℝ≥0∞)) t)^(1/q) ≤
          C*Nfun μ k 1 1 (Set.indicator {x | t<g x} (fun _ => (1:ℝ))) := by
      have he : (∑' x, (Set.Iio (g x)).indicator (fun _ => (μ x:ℝ≥0∞)) t) =
          atomMass μ {x | t<g x} := by
        unfold atomMass
        exact tsum_congr fun x => by simp [Set.indicator_apply]
      rw [he]
      exact hiso _ (atomMass_superlevel_lt_top μ hg1 ht)
    have h' := (setLIntegral_mono' (μ := volume) measurableSet_Ioi hlevel)
    rw [lintegral_const_mul' _ _ hC, ← Nfun_one_coarea (m := μ) k 1 hg] at h'
    have h₀ : ellpNorm μ q g≤C*Nfun μ k 1 1 g := by
      simpa only [ellpNorm,abs_of_nonneg (hg _)] using h.trans h'
    exact h₀.trans (mul_le_mul_right (cappedAbs_Nfun_le μ k f L) _)
  let A := C*Nfun μ k 1 1 f
  have H : (∑' x,ENNReal.ofReal |f x|^q*(μ x:ℝ≥0∞))≤A^q := by
    rw [tsum_eq_iSup_sum]
    apply iSup_le
    intro F
    let L := ∑ x ∈ F,|f x|
    have hL : 0≤L := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h := ENNReal.rpow_le_rpow (hBound L hL) hq'.le
    rw [WeightedGraph.ellpNorm_rpow μ hq'] at h
    have he (x : V) (hx : x∈F) : |min |f x| L|=|f x| :=
      (congrArg abs (min_eq_left (Finset.single_le_sum (fun y _ => abs_nonneg (f y)) hx))).trans (abs_of_nonneg (abs_nonneg _))
    exact (le_of_eq (Finset.sum_congr rfl fun x hx => by rw [he x hx])).trans ((sum_le_tsum F).trans h)
  have he := ENNReal.rpow_le_rpow H (one_div_pos.mpr hq').le
  rwa [← ENNReal.rpow_mul,mul_one_div_cancel hq'.ne',ENNReal.rpow_one] at he

/-- Sobolev and perimeter estimates are equivalent under P(1,α), without
a uniform lower bound on the atom masses. -/
theorem sobolev_one_iff_set_perimeter {k : ℕ → V → V → ℝ≥0∞} {α q : ℝ}
    (hq : 1<q) (hP : PropP μ k 1 α) :
    (∃ C : ℝ≥0, ∀ f : V → ℝ, MemEllp μ 1 f → ellpNorm μ q f≤C*besov μ k 1 α f) ↔
      ∃ C : ℝ≥0, ∀ A : Set V, atomMass μ A<⊤ →
        (atomMass μ A)^(1/q)≤C*kernelSetPerimeter μ k α A := by
  constructor
  · rintro ⟨C,hC⟩
    exact ⟨C,fun A hA => (ellpNorm_indicator_eq_atomMass μ (by linarith) A).symm.le.trans
      (hC _ (memEllp_one_indicator_of_mass_lt_top μ A hA))⟩
  · rintro ⟨C,hC⟩
    obtain ⟨P,hP⟩ := hP
    have H (A : Set V) (hA : atomMass μ A<⊤) :
        (atomMass μ A)^(1/q)≤(C*P : ℝ≥0)*Nfun μ k 1 1 (A.indicator (fun _ => (1:ℝ))) := by
      refine (hC A hA).trans ?_
      unfold kernelSetPerimeter
      rw [ENNReal.coe_mul,mul_assoc]
      exact mul_le_mul_right (besov_le_of_propP hP _ (memEllp_one_indicator_of_mass_lt_top μ A hA)) _
    exact ⟨C*P,fun f hf => (sobolev_of_set_perimeter μ hq ENNReal.coe_ne_top H f hf).trans
      (mul_le_mul_right (Nfun_one_le_besov k f) _)⟩

/-- At the endpoint the uniform perimeter lower bound is equivalent
to the sup-norm Sobolev estimate. -/
theorem supNorm_one_iff_set_perimeter {k : ℕ → V → V → ℝ≥0∞} {α : ℝ}
    (hP : PropP μ k 1 α) :
    (∃ C : ℝ≥0, ∀ f : V → ℝ, MemEllp μ 1 f → supNorm f≤C*besov μ k 1 α f) ↔
      ∃ C : ℝ≥0, ∀ A : Set V, A.Nonempty → atomMass μ A<⊤ → 1≤C*kernelSetPerimeter μ k α A := by
  constructor
  · rintro ⟨C,hC⟩
    refine ⟨C,fun A hA hm => ?_⟩
    rw [← supNorm_indicator_eq_one hA]
    exact hC _ (memEllp_one_indicator_of_mass_lt_top μ A hm)
  · rintro ⟨C,hC⟩
    obtain ⟨P,hP⟩ := hP
    let K : ℝ≥0 := C*P
    refine ⟨K,fun f hf => iSup_le fun x => ?_⟩
    let g : V → ℝ := fun y => |f y|
    have hg (y : V) : 0≤g y := abs_nonneg _
    have hg1 := finite_level_control μ hf hg (fun _ => le_rfl)
    have hlevel (t : ℝ) (ht : t∈Set.Ioi (0:ℝ)) :
        (Set.Iio (g x)).indicator (fun _ => (1:ℝ≥0∞)) t ≤
          K*Nfun μ k 1 1 (Set.indicator {y | t<g y} (fun _ => (1:ℝ))) := by
      by_cases h : t<g x
      · rw [Set.indicator_of_mem h]; dsimp only [K]
        have hμ := atomMass_superlevel_lt_top μ hg1 (show 0<t from ht)
        have h₁ := hC {y | t<g y} ⟨x,h⟩ hμ
        refine h₁.trans ?_
        rw [kernelSetPerimeter,ENNReal.coe_mul,mul_assoc]
        exact mul_le_mul_right (besov_le_of_propP hP _ (memEllp_one_indicator_of_mass_lt_top μ _ hμ)) _
      · rw [Set.indicator_of_notMem h]
        exact zero_le
    have H := setLIntegral_mono' (μ := volume) measurableSet_Ioi hlevel
    rw [lintegral_Ioi_indicator_Iio (hg x),lintegral_const_mul' _ _ ENNReal.coe_ne_top,← Nfun_one_coarea (m := μ) k 1 hg] at H
    exact H.trans (mul_le_mul_right ((absPart_Nfun_le μ k f).trans (Nfun_one_le_besov k f)) _)

omit [Countable V] in
/-- A set of finite mass is finite if every atom has a uniform positive lower bound. -/
theorem finite_of_atomMass_lt_top {m₀ : ℝ} (hm₀ : 0<m₀) (hm : ∀ x, m₀≤(μ x:ℝ))
    {A : Set V} (hA : atomMass μ A<⊤) : A.Finite := by
  refine (ENNReal.finite_const_le_of_tsum_ne_top hA.ne (ENNReal.ofReal_pos.mpr hm₀).ne').subset ?_
  intro x hx
  rw [Set.mem_ofPred_eq, Set.indicator_of_mem hx, ← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal (hm x)

omit [Countable V] in
/-- The two-sided comparison between kernel perimeter and one-step energy. -/
theorem kernelSetPerimeter_comparison {k : ℕ → V → V → ℝ≥0∞} {α : ℝ} (hP : PropP μ k 1 α) :
    ∃ C : ℝ≥0, ∀ A : Set V, atomMass μ A<⊤ →
      Nfun μ k 1 1 (A.indicator (fun _ => (1:ℝ)))≤kernelSetPerimeter μ k α A ∧
        kernelSetPerimeter μ k α A≤C*Nfun μ k 1 1 (A.indicator (fun _ => (1:ℝ))) := by
  obtain ⟨C,hC⟩ := hP
  exact ⟨C,fun A hA => ⟨Nfun_one_le_besov k _,besov_le_of_propP hC _
    (memEllp_one_indicator_of_mass_lt_top μ A hA)⟩⟩

omit [Countable V] in
/-- The sum across the cut includes both orientations even for asymmetric kernels. -/
theorem Nfun_one_indicator_eq_cut (k : ℕ → V → V → ℝ≥0∞) (n : ℕ) (A : Set V) :
    Nfun μ k 1 n (A.indicator (fun _ => (1:ℝ))) =
      ∑' x, ∑' y, if x∈A ∧ y∉A then
        (k n x y+k n y x)*(μ x:ℝ≥0∞)*(μ y:ℝ≥0∞) else 0 := by
  classical
  let w (x y : V) := k n x y*(μ x:ℝ≥0∞)*(μ y:ℝ≥0∞)
  let a (x y : V) := if x∈A ∧ y∉A then w x y else 0
  let b (x y : V) := if x∈A ∧ y∉A then w y x else 0
  have hab (x y : V) : ENNReal.ofReal |A.indicator (fun _ => (1:ℝ)) x -
      A.indicator (fun _ => (1:ℝ)) y| * w x y = a x y + b y x := by
    by_cases hx : x∈A <;> by_cases hy : y∈A <;> simp [hx,hy,a,b]
  unfold Nfun
  simp only [one_div_one, ENNReal.rpow_one]
  change (∑' x, ∑' y, ENNReal.ofReal |A.indicator (fun _ => (1:ℝ)) x -
    A.indicator (fun _ => (1:ℝ)) y| * w x y) = _
  simp_rw [hab, tsum_add]
  rw [tsum_comm (f := fun x y => b y x), ← tsum_add]
  refine tsum_congr fun x => ?_
  rw [← tsum_add]
  refine tsum_congr fun y => ?_
  by_cases h : x∈A ∧ y∉A
  · simp [a,b,h,w]
    ring
  · simp [a,b,h]

/-- Corollary 2.10 with every positive finite-mass set and the critical
Sobolev inequality at infinity. -/
theorem kernel_isoperimetry_all_sets {k : ℕ → V → V → ℝ≥0∞}
    (hk : IsAveraging μ k) {α δ CU m₀ : ℝ} (hα : 0<α) (hαδ : α≤δ) (hCU : 0<CU)
    (hU : ∀ n : ℕ, 1≤n → ∀ x y, k n x y≤ENNReal.ofReal (CU*(n:ℝ)^(-δ)))
    (hm₀ : 0<m₀) (hm : ∀ x, m₀≤(μ x:ℝ)) (hP : PropP μ k 1 α) :
    (α<δ → ∃ C : ℝ≥0, ∀ f : V → ℝ, MemEllp μ 1 f →
      ellpNorm μ (δ/(δ-α)) f≤C*besov μ k 1 α f) ∧
    (α=δ → ∃ C : ℝ≥0, ∀ f : V → ℝ, MemEllp μ 1 f →
      supNorm f≤C*besov μ k 1 α f) ∧
    ∃ C : ℝ≥0, ∀ A : Set V, A.Nonempty → atomMass μ A<⊤ →
      atomMass μ A^(1-α/δ)≤C*kernelSetPerimeter μ k α A := by
  obtain ⟨hS,C,hC⟩ := kernel_isoperimetry hk hα hαδ hCU hU hm₀ hm hP
  refine ⟨hS,?_,C,?_⟩
  · intro he
    subst δ
    obtain ⟨K,hK⟩ := linfty_of_P_critical hk hα hCU hU hm₀ hm hP
    refine ⟨K,fun f hf => iSup_le fun x => ?_⟩
    exact (hK f hf x).trans (mul_le_mul_right (Nfun_one_le_besov k f) _)
  · intro A hne hA
    have hF := finite_of_atomMass_lt_top μ hm₀ hm hA
    let F := hF.toFinset
    have he : (F:Set V)=A := hF.coe_toFinset
    have hf : F.Nonempty := Finset.coe_nonempty.mp (he ▸ hne)
    rw [← he, atomMass_finite, kernelSetPerimeter_finite, ENNReal.ofReal_rpow_of_nonneg
      (Finset.sum_nonneg fun _ _ => by positivity) (sub_nonneg.mpr ((div_le_one (hα.trans_le hαδ)).mpr hαδ))]
    exact hC F hf

/-- The kernel-perimeter coarea inequalities from the proof of Corollary 2.10. -/
theorem kernelSetPerimeter_coarea {k : ℕ → V → V → ℝ≥0∞} {α : ℝ} (hP : PropP μ k 1 α) :
    ∃ C : ℝ≥0, ∀ f : V → ℝ, 0≤f → MemEllp μ 1 f →
      besov μ k 1 α f ≤ (∫⁻ t in Set.Ioi (0:ℝ), kernelSetPerimeter μ k α {x | t<f x}) ∧
        (∫⁻ t in Set.Ioi (0:ℝ), kernelSetPerimeter μ k α {x | t<f x}) ≤
          C*Nfun μ k 1 1 f := by
  obtain ⟨C,hC⟩ := kernelSetPerimeter_comparison μ hP
  refine ⟨C,fun f hf hf₁ => ⟨?_,?_⟩⟩
  · unfold besov
    apply iSup_le
    intro n
    apply iSup_le
    intro hn
    have hn' : 0<(n:ℝ≥0∞) := by exact_mod_cast (show 0<n from hn)
    rw [Nfun_one_coarea k n hf,← lintegral_const_mul' _ _
      (ENNReal.inv_ne_top.mpr (ENNReal.rpow_pos (p := α) hn' (ENNReal.natCast_ne_top n)).ne')]
    apply setLIntegral_mono' measurableSet_Ioi
    intro t _
    unfold kernelSetPerimeter besov
    exact le_iSup_of_le n (le_iSup_of_le hn le_rfl)
  · have H := setLIntegral_mono' (μ := volume) measurableSet_Ioi
      (fun t (ht : t∈Set.Ioi (0:ℝ)) => (hC {x | t<f x} (atomMass_superlevel_lt_top μ hf₁ ht)).2)
    rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top,← Nfun_one_coarea k 1 hf] at H
    exact H

end WeakMono
