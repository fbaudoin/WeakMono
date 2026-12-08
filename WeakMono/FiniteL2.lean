import WeakMono.Coupling

/-! Quadratic norms for finitely supported voltages and reversible walks. -/

open scoped Classical BigOperators NNReal ENNReal

noncomputable section

namespace WeakMono

variable {V : Type}

/-- The squared counting-measure norm, used on finite support. -/
def sqNorm (f : V → ℝ) : ℝ := ∑' x,(f x)^2

def l2Norm (f : V → ℝ) : ℝ := √(sqNorm f)

/-- A finite enumeration of the support of a real function. -/
def SupportedOn (f : V → ℝ) (F : Finset V) : Prop := ∀ x, f x≠0 → x∈F

theorem SupportedOn.zero_of_not_mem {f : V → ℝ} {F : Finset V} (h : SupportedOn f F) {x : V} (hx : x∉F) :
    f x=0 := by by_contra hn; exact hx (h x hn)

theorem SupportedOn.mono {f : V → ℝ} {F T : Finset V} (h : SupportedOn f F) (hFT : F⊆T) :
    SupportedOn f T := fun x hx => hFT (h x hx)

theorem SupportedOn.finite {f : V → ℝ} {F : Finset V} (h : SupportedOn f F) :
    (Function.support f).Finite := F.finite_toSet.subset (fun x hx => h x hx)

theorem sqNorm_nonneg (f : V → ℝ) : 0≤sqNorm f := tsum_nonneg fun x => sq_nonneg _

theorem l2Norm_nonneg (f : V → ℝ) : 0≤l2Norm f := Real.sqrt_nonneg _

theorem l2Norm_sq (f : V → ℝ) : l2Norm f^2=sqNorm f :=
  Real.sq_sqrt (sqNorm_nonneg f)

theorem sqNorm_eq_sum {f : V → ℝ} {F : Finset V} (hF : SupportedOn f F) :
    sqNorm f=∑ x ∈ F,f x^2 :=
  tsum_eq_sum (s := F) (fun x hx => by rw [hF.zero_of_not_mem hx]; norm_num)

theorem ofReal_sqNorm {f : V → ℝ} {F : Finset V} (hF : SupportedOn f F) :
    ENNReal.ofReal (sqNorm f)=∑' x,ENNReal.ofReal ((f x)^2) := by
  rw [sqNorm_eq_sum hF,ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  symm
  exact tsum_eq_sum (s := F) (fun x hx => by rw [hF.zero_of_not_mem hx]; norm_num)

theorem sqNorm_comp_equiv (f : V → ℝ) (e : V ≃ V) : sqNorm (f ∘ e)=sqNorm f :=
  e.tsum_eq (fun x => f x^2)

theorem sqNorm_mono {f g : V → ℝ} {F : Finset V} (hF : SupportedOn f F) (hG : SupportedOn g F)
    (h : ∀ x, |f x|≤|g x|) : sqNorm f≤sqNorm g := by
  rw [sqNorm_eq_sum hF,sqNorm_eq_sum hG]
  refine Finset.sum_le_sum fun x _ => ?_
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h x) 2

theorem l2Norm_add_le [DecidableEq V] {f g : V → ℝ} {F T : Finset V}
    (hF : SupportedOn f F) (hT : SupportedOn g T) : l2Norm (f+g)≤l2Norm f+l2Norm g := by
  let U := F∪T
  have hf : SupportedOn f U := hF.mono Finset.subset_union_left
  have hg : SupportedOn g U := hT.mono Finset.subset_union_right
  have ha : SupportedOn (f+g) U := by
    intro x hx
    by_contra hn
    exact hx (by simp [hf.zero_of_not_mem hn,hg.zero_of_not_mem hn])
  have hCS : (∑ x ∈ U,f x*g x)^2 ≤ (∑ x ∈ U,f x^2)*(∑ x ∈ U,g x^2) := by
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    · exact fun _ _ => sq_nonneg _
    · exact fun _ _ => sq_nonneg _
    · intro x _
      rw [mul_pow]
  have hc : ∑ x ∈ U,f x*g x≤l2Norm f*l2Norm g := by
    apply le_of_sq_le_sq _ (mul_nonneg (l2Norm_nonneg _) (l2Norm_nonneg _))
    rwa [mul_pow,l2Norm_sq,l2Norm_sq,sqNorm_eq_sum hf,sqNorm_eq_sum hg]
  apply le_of_sq_le_sq _ (add_nonneg (l2Norm_nonneg _) (l2Norm_nonneg _))
  rw [l2Norm_sq,sqNorm_eq_sum ha,add_sq,l2Norm_sq,l2Norm_sq,sqNorm_eq_sum hf,sqNorm_eq_sum hg]
  simp only [Pi.add_apply,add_sq,Finset.sum_add_distrib,← Finset.mul_sum,mul_assoc]
  linarith

theorem l2Norm_cut_le [DecidableEq V] {f : V → ℝ} {F : Finset V} (hf : SupportedOn f F)
    (P : V → Prop) :
    l2Norm (fun x => if P x then f x else 0)≤l2Norm f := by
  apply Real.sqrt_le_sqrt
  refine sqNorm_mono (F := F) (fun x hx => hf x ?_) hf ?_
  · intro hn
    exact hx (by simp [hn])
  · intro x
    split_ifs <;> simp

theorem l2Norm_sub_le [DecidableEq V] {f g : V → ℝ} {F T : Finset V}
    (hf : SupportedOn f F) (hg : SupportedOn g T) : l2Norm (f-g) ≤ l2Norm f+l2Norm g := by
  have hgn : SupportedOn (-g) T := by intro x hx; exact hg x (by simpa using hx)
  have h := l2Norm_add_le hf hgn
  have he : l2Norm (-g)=l2Norm g := by simp [l2Norm,sqNorm]
  rwa [he,← sub_eq_add_neg] at h

namespace WeightedGraph

variable [DecidableEq V] (G : WeightedGraph V)

theorem Pn_supported (f : V → ℝ) (F : Finset V) (hf : SupportedOn f F) (n : ℕ) :
    SupportedOn (G.Pn n f) (F.biUnion (G.reachUpTo n)) := by
  intro x hx
  obtain ⟨y,hy,hxy⟩ := G.Pn_ne_zero_mem f F hf n x hx
  exact Finset.mem_biUnion.mpr ⟨y,hy,hxy⟩

theorem restrict_ip_eq_sqNorm (hm : ∀ x, G.m x=1) {f : V → ℝ} {D : Finset V}
    (hf : SupportedOn f D) : (G.restrict D).ip (f ∘ Subtype.val) (f ∘ Subtype.val)=sqNorm f := by
  unfold ip
  simp only [Function.comp_apply,restrict_m,hm,NNReal.coe_one,mul_one,← pow_two]
  exact (Finset.sum_coe_sort D (fun x => f x^2)).trans (sqNorm_eq_sum hf).symm

theorem sqNorm_Pn_le (hm : ∀ x, G.m x=1) {f : V → ℝ} {F : Finset V}
    (hf : SupportedOn f F) (n : ℕ) : sqNorm (G.Pn n f)≤sqNorm f := by
  let D := F.biUnion (G.reachUpTo (n+1))
  have hD (x : V) (hx : x∈F) (y : V) (hy : y∈G.reachUpTo (n+1) x) : y∈D :=
    Finset.mem_biUnion.mpr ⟨x,hx,hy⟩
  have hFD : F⊆D := fun x hx => hD x hx x (G.self_mem_reachUpTo _ x)
  have hP : SupportedOn (G.Pn n f) D := (G.Pn_supported f F hf n).mono fun x hx => by
    obtain ⟨y,hy,h⟩ := Finset.mem_biUnion.mp hx
    exact hD y hy x (G.mem_reachUpTo_mono (by omega) h)
  let H := G.restrict D
  have he : H.Pf n (f ∘ Subtype.val) = (G.Pn n f) ∘ Subtype.val :=
    funext (G.restrict_Pf_eq D F n hD f hf le_rfl)
  have h := H.ip_Pf_contraction n (f ∘ Subtype.val)
  rw [he,G.restrict_ip_eq_sqNorm hm hP,G.restrict_ip_eq_sqNorm hm (hf.mono hFD)] at h
  exact h

theorem energy_dissipation_counting (hm : ∀ x, G.m x=1) (hLB : G.DiagLB (1/2))
    {f : V → ℝ} {F : Finset V} (hf : SupportedOn f F) :
    G.NH 2 1 f ^ (2:ℝ) ≤ ENNReal.ofReal (2*(sqNorm f-sqNorm (G.Pn 1 f))) := by
  let D := F.biUnion (G.reachUpTo 2)
  have hD (x : V) (hx : x∈F) (y : V) (hy : y∈G.reachUpTo (1+1) x) : y∈D :=
    Finset.mem_biUnion.mpr ⟨x,hx,hy⟩
  have hFD : F⊆D := fun x hx => hD x hx x (G.self_mem_reachUpTo _ x)
  have hP : SupportedOn (G.Pn 1 f) D := (G.Pn_supported f F hf 1).mono fun x hx => by
    obtain ⟨y,hy,h⟩ := Finset.mem_biUnion.mp hx
    exact hD y hy x (G.mem_reachUpTo_mono (by omega) h)
  let H := G.restrict D
  let u : ↥D → ℝ := f ∘ Subtype.val
  have he : H.Pf 1 u = (G.Pn 1 f) ∘ Subtype.val :=
    funext (G.restrict_Pf_eq D F 1 hD f hf le_rfl)
  have h := H.ip_P1_P1_le (ε := 1/2) (fun x => (hLB.2 x).trans (G.restrict_trans_self_ge D x)) u
  norm_num at h
  have h₀ : H.ip u u=sqNorm f := G.restrict_ip_eq_sqNorm hm (hf.mono hFD)
  have h₁ : H.ip (H.Pf 1 u) (H.Pf 1 u)=sqNorm (G.Pn 1 f) := by
    rw [he,G.restrict_ip_eq_sqNorm hm hP]
  have hNH : H.NH 2 1 u=G.NH 2 1 f := G.restrict_NH_eq D f F hf 1 hD 2 (by norm_num) 1 le_rfl
  rw [← hNH,H.NH_two_sq,H.sum_t_m_sub_sq,← h₀,← h₁]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end WeightedGraph

end WeakMono
