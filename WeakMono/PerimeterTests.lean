import WeakMono.Basic

/-! The finite-set tests for critical exponents on general locally finite graphs. -/

open scoped Classical BigOperators NNReal ENNReal
open MeasureTheory

noncomputable section

namespace WeakMono

variable {V : Type} [Countable V] [DecidableEq V] (μ : V → ℝ≥0)

/-- The layer-cake argument on a finite support needs no uniform lower
bound on the atom masses. -/
theorem Nfun_one_le_of_finite_tests (k : ℕ → V → V → ℝ≥0∞) (j l : ℕ) {K : ℝ≥0∞}
    (hK : K≠⊤)
    (htest : ∀ F : Finset V, Nfun μ k 1 j (fun x => if x∈F then 1 else 0)≤
      K*Nfun μ k 1 l (fun x => if x∈F then 1 else 0)) {f : V → ℝ} {S : Finset V}
    (hf : ∀ x, f x≠0 → x∈S) :
    Nfun μ k 1 j f≤2*K*Nfun μ k 1 l f := by
  have hpos (g : V → ℝ) (hg : ∀ x, 0≤g x) (hgf : ∀ x, g x≤|f x|) :
      Nfun μ k 1 j g≤K*Nfun μ k 1 l g := by
    have H (t : ℝ) (ht : t∈Set.Ioi (0:ℝ)) :
        Nfun μ k 1 j (Set.indicator {x | t<g x} (fun _ => (1:ℝ)))≤
          K*Nfun μ k 1 l (Set.indicator {x | t<g x} (fun _ => (1:ℝ))) := by
      let F := S.filter fun x => t<g x
      have he : Set.indicator {x | t<g x} (fun _ => (1:ℝ)) = fun x => if x∈F then 1 else 0 := by
        funext x
        have h : x∈F ↔ t<g x := by
          simp only [F,Finset.mem_filter]
          refine and_iff_right_of_imp ?_
          intro h
          apply hf x
          intro e
          have hh := hgf x
          rw [e,abs_zero] at hh
          have ht' : 0<t := ht
          linarith
        simp [Set.indicator_apply,h]
      rw [he]
      exact htest F
    rw [Nfun_one_coarea k j hg]
    refine (setLIntegral_mono' measurableSet_Ioi H).trans_eq ?_
    rw [lintegral_const_mul' _ _ hK,Nfun_one_coarea k l hg]
  have hp := hpos (fun x => max (f x) 0) (fun x => le_max_right _ _)
    (fun x => max_le (le_abs_self _) (abs_nonneg _))
  have hn := hpos (fun x => max (-f x) 0) (fun x => le_max_right _ _)
    (fun x => max_le (neg_le_abs _) (abs_nonneg _))
  have h₁ := Nfun_comp_le (m := μ) k one_pos lipschitz_pos_part l f
  have h₂ := Nfun_comp_le (m := μ) k one_pos lipschitz_neg_part l f
  rw [ENNReal.coe_one,one_mul] at h₁ h₂
  calc
    _ ≤ Nfun μ k 1 j (fun x => max (f x) 0)+Nfun μ k 1 j (fun x => max (-f x) 0) :=
      Nfun_one_le_pos_neg k j f
    _ ≤ K*Nfun μ k 1 l (fun x => max (f x) 0)+K*Nfun μ k 1 l (fun x => max (-f x) 0) :=
      add_le_add hp hn
    _ ≤ K*Nfun μ k 1 l f+K*Nfun μ k 1 l f :=
      add_le_add (mul_le_mul_right h₁ K) (mul_le_mul_right h₂ K)
    _ = _ := by ring

namespace WeightedGraph

variable (G : WeightedGraph V)

omit [Countable V] in
/-- Finite-support inequalities with one-step energy on the right extend
to ℓ¹, even if the kernel on the left has unbounded column sums. -/
theorem Nfun_one_le_NH_of_finite (k : ℕ → V → V → ℝ≥0∞) (j : ℕ) {K : ℝ≥0∞}
    (hK : K≠⊤)
    (hfin : ∀ (g : V → ℝ) (F : Finset V), (∀ x, g x≠0 → x∈F) →
      Nfun G.m k 1 j g≤K*G.NH 1 1 g)
    (f : V → ℝ) (hf : MemEllp G.m 1 f) : Nfun G.m k 1 j f≤K*G.NH 1 1 f := by
  let W (g : V → ℝ) (e : V × V) :=
    ENNReal.ofReal |g e.1-g e.2| *(k j e.1 e.2*(G.m e.1:ℝ≥0∞)*G.m e.2)
  have he (g : V → ℝ) : Nfun G.m k 1 j g=∑' e : V × V,W g e := by
    unfold Nfun
    simp only [div_one,ENNReal.rpow_one]
    rw [tsum_prod']
  rw [he,tsum_eq_iSup_sum]
  apply iSup_le
  intro T
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  let a := 2*K+1
  have ha : a≠⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by norm_num) hK,by norm_num⟩
  let δ := (ε:ℝ≥0∞)/a
  have hδ : 0<δ := ENNReal.div_pos (by exact_mod_cast hε.ne') ha
  obtain ⟨S,hS⟩ := exists_trunc_approx one_pos hf hδ
  let U := S∪(T.image Prod.fst ∪ T.image Prod.snd)
  let g (x : V) := if x∈U then f x else 0
  have hg (x : V) (hx : g x≠0) : x∈U := by
    by_contra hn
    exact hx (ite_eq_right hn)
  have hUV : S⊆U := Finset.subset_union_left
  have heq : ∑ e ∈ T,W f e=∑ e ∈ T,W g e := by
    refine Finset.sum_congr rfl fun e he => ?_
    have h₁ : e.1∈U := Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ he))
    have h₂ : e.2∈U := Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ he))
    simp [W,g,h₁,h₂]
  have hadd := G.NH_add_fun_le (p := 1) le_rfl 1 f (g-f)
  have hfg : f+(g-f)=g := by abel
  rw [hfg] at hadd
  have hsmall := (G.NH_le_two_ellpNorm (p := 1) le_rfl 1 (g-f)).trans
    (mul_le_mul_right (hS U hUV) 2)
  have hE := hadd.trans (add_le_add le_rfl hsmall)
  have hδ' : (2*K)*δ≤ε := by
    calc
      _ ≤ a*δ := mul_le_mul_left (le_add_of_nonneg_right zero_le) _
      _ ≤ _ := ENNReal.mul_div_le
  rw [heq]
  calc
    _ ≤ Nfun G.m k 1 j g := (sum_le_tsum T).trans_eq (he g).symm
    _ ≤ K*G.NH 1 1 g := hfin g U hg
    _ ≤ K*(G.NH 1 1 f+2*δ) := mul_le_mul_right hE _
    _ = K*G.NH 1 1 f+(2*K)*δ := by ring
    _ ≤ _ := add_le_add le_rfl hδ'

/-- The heat perimeter criterion with no uniform bound on the vertex mass. -/
theorem propP_one_iff_finite_perimeter {α : ℝ} :
    PropP G.m G.heatK 1 α ↔ ∃ C : ℝ≥0, ∀ n : ℕ, 1≤n → ∀ A : Finset V,
      ∑' x,∑' y,(if x∈A ∧ y∉A then (G.transN n x y:ℝ≥0∞)*G.m x else 0)≤
        C*(n:ℝ≥0∞)^α*G.Per (A:Set V) := by
  have key (n : ℕ) (A : Finset V) (C : ℝ≥0) :
      (G.NH 1 n (fun x => if x∈A then 1 else 0)≤C*(n:ℝ≥0∞)^α*G.NH 1 1 (fun x => if x∈A then 1 else 0)) ↔
      (∑' x,∑' y,(if x∈A ∧ y∉A then (G.transN n x y:ℝ≥0∞)*G.m x else 0)≤
        C*(n:ℝ≥0∞)^α*G.Per (A:Set V)) := by
    rw [G.NH_one one_pos,G.gradNorm_one_indicator,G.NH_one_indicator_eq]
    rw [show (C:ℝ≥0∞)*(n:ℝ≥0∞)^α*(2*G.Per (A:Set V))=
      2*((C:ℝ≥0∞)*(n:ℝ≥0∞)^α*G.Per (A:Set V)) by ring]
    exact ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)
  constructor
  · rintro ⟨C,hC⟩
    refine ⟨C,fun n hn A => (key n A C).mp (hC _ ?_ n hn)⟩
    exact memEllp_of_finsupp one_pos A (fun x hx => by by_contra hn; exact hx (by simp [hn]))
  · rintro ⟨C,hC⟩
    refine ⟨2*C,fun f hf n hn => ?_⟩
    let K := (C:ℝ≥0∞)*(n:ℝ≥0∞)^α
    have hK : K≠⊤ := by
      refine ENNReal.mul_ne_top ENNReal.coe_ne_top ?_
      rw [← ENNReal.ofReal_natCast,ENNReal.ofReal_rpow_of_pos (by exact_mod_cast hn)]
      exact ENNReal.ofReal_ne_top
    have hfin (g : V → ℝ) (F : Finset V) (hF : ∀ x, g x≠0 → x∈F) :
        Nfun G.m G.heatK 1 n g≤(2*K)*G.NH 1 1 g :=
      Nfun_one_le_of_finite_tests G.m G.heatK n 1 hK (fun A => (key n A C).mpr (hC n hn A)) hF
    have h := G.Nfun_one_le_NH_of_finite G.heatK n (ENNReal.mul_ne_top (by norm_num) hK) hfin f hf
    exact h.trans_eq (by push_cast; dsimp [K,NH]; ring)

/-- The ball perimeter criterion with no uniform bound on the vertex mass. -/
theorem ballAdmissible_one_iff_finite_perimeter {α : ℝ} :
    G.BallAdmissible 1 α ↔ ∃ C : ℝ≥0, ∀ r : ℝ, 1≤r → ∀ A : Finset V,
      G.Bfun 1 r (fun x => if x∈A then 1 else 0)≤C*ENNReal.ofReal (r^α)*G.Per (A:Set V) := by
  constructor
  · rintro ⟨C,hC⟩
    refine ⟨2*C,fun r hr A => ?_⟩
    have hA : MemEllp G.m 1 (fun x => if x∈A then 1 else 0) :=
      memEllp_of_finsupp one_pos A (fun x hx => by by_contra hn; exact hx (by simp [hn]))
    have h := hC _ hA r hr
    rw [G.gradNorm_one_indicator] at h
    exact h.trans_eq (by push_cast; ring)
  · rintro ⟨C,hC⟩
    refine ⟨2*C,fun f hf r hr => ?_⟩
    let K := (C:ℝ≥0∞)*ENNReal.ofReal (r^α)
    have hK : K≠⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
    have htest (A : Finset V) : Nfun G.m (G.ballK r) 1 0 (fun x => if x∈A then 1 else 0)≤
        K*Nfun G.m (G.ballK r) 1 1 (fun x => if x∈A then 1 else 0) := by
      rw [← G.Bfun_eq_Nfun_ballK one_pos,← G.gradNorm_eq_Nfun_ballK one_pos,G.gradNorm_one_indicator]
      exact (hC r hr A).trans (mul_le_mul_right (le_mul_of_one_le_left zero_le (by norm_num)) K)
    have hfin (g : V → ℝ) (F : Finset V) (hF : ∀ x, g x≠0 → x∈F) :
        Nfun G.m (G.ballK r) 1 0 g≤(2*K)*G.NH 1 1 g := by
      rw [G.NH_one one_pos,G.gradNorm_eq_Nfun_ballK one_pos]
      exact Nfun_one_le_of_finite_tests G.m (G.ballK r) 0 1 hK htest hF
    have h := G.Nfun_one_le_NH_of_finite (G.ballK r) 0 (ENNReal.mul_ne_top (by norm_num) hK) hfin f hf
    rw [← G.Bfun_eq_Nfun_ballK one_pos,G.NH_one one_pos] at h
    exact h.trans_eq (by push_cast; dsimp [K]; ring)

/-- Proposition 7.8, last assertion, with the hypotheses of the paper: under (LB) and
`(SG_{d_f,d_w})`, if finite sets `A_j` satisfy `m(A_j) → ∞` and `sup_j Per(A_j) < ∞`, then
`α_1^H = d_f/d_w` and `α_1^B = d_f`, and both exponents are attained. -/
theorem critical_one_of_bounded_perimeter {V : Type} [DecidableEq V] (G : WeightedGraph V)
    (hconn : G.Connected) {ε : ℝ≥0} (hLB : G.DiagLB ε) {df dw : ℝ} (hSG : G.SubGaussian df dw)
    (A : ℕ → Finset V)
    (hA : Filter.Tendsto (fun j => ∑ x ∈ A j, (G.m x : ℝ)) Filter.atTop Filter.atTop)
    (hPer : ⨆ j, G.Per (A j : Set V) < ⊤) :
    PropP G.m G.heatK 1 (df / dw) ∧ G.critH 1 = df / dw ∧
      G.BallAdmissible 1 df ∧ G.critB 1 = df := by
  refine G.critical_one_of_bounded_gradient hconn hLB hSG A
    (fun K => (hA.eventually_ge_atTop K).exists)
    ⟨(2 * ⨆ j, G.Per (A j : Set V)).toReal, fun j => ?_⟩
  rw [G.gradNorm_one_indicator,
    ENNReal.ofReal_toReal (ENNReal.mul_ne_top (by norm_num) hPer.ne)]
  exact mul_le_mul_right (le_iSup (fun j => G.Per (A j : Set V)) j) 2

end WeightedGraph

end WeakMono
