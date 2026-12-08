import WeakMono.UnitLazy
import WeakMono.ResistanceExit

/-!
# Energy of unit-edge networks

Finite vertex exhaustions compute the edge energy. A geodesic, whose edges
are all distinct, gives the general point-resistance upper bound by distance.
-/

open scoped NNReal ENNReal BigOperators Classical

namespace WeakMono.UnitLazy

variable {V : Type} [DecidableEq V] (U : UnitLazy V)

/-- The directed energy on a finite vertex set. -/
noncomputable def finiteEnergy (p : ℝ) (S : Finset V) (f : V → ℝ) : ℝ :=
  ∑ x ∈ S, ∑ y ∈ S, if U.simple.Adj x y then |f x-f y|^p else 0

/-- The full directed energy is the supremum along any cofinal vertex
exhaustion. -/
theorem gradNorm_exhaustion {p : ℝ} (hp : 0 < p) (S : ℕ → Finset V)
    (hS : ∀ F : Finset V, ∃ n, F ⊆ S n) (f : V → ℝ) :
    U.graph.gradNorm p f ^ p = ⨆ n, ENNReal.ofReal (U.finiteEnergy p (S n) f) := by
  rw [WeightedGraph.gradNorm, ← ENNReal.rpow_mul,one_div_mul_cancel hp.ne',ENNReal.rpow_one]
  let F (e : V × V) := if U.simple.Adj e.1 e.2 then ENNReal.ofReal |f e.1-f e.2| ^ p else 0
  have he (x y : V) : (U.graph.c x y : ℝ≥0∞)*ENNReal.ofReal |f x-f y|^p = F (x,y) := by
    by_cases h : U.simple.Adj x y
    · simp [F,h,U.c_of_adj h]
    · by_cases hxy : x=y
      · subst y
        simp [F,ENNReal.zero_rpow_of_pos hp]
      · simp [F,h,U.c_of_not_adj h hxy]
  simp_rw [he]
  rw [← tsum_prod', tsum_eq_iSup_sum' (fun n => S n ×ˢ S n)]
  · congr 1
    funext n
    rw [Finset.sum_product,finiteEnergy,ENNReal.ofReal_sum_of_nonneg
      (fun x _ => Finset.sum_nonneg fun y _ => by split_ifs <;> positivity)]
    apply Finset.sum_congr rfl
    intro x _
    rw [ENNReal.ofReal_sum_of_nonneg (fun y _ => by split_ifs <;> positivity)]
    apply Finset.sum_congr rfl
    intro y _
    dsimp only [F]
    split_ifs
    · rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
    · simp
  · intro s
    obtain ⟨n,hn⟩ := hS ((s.image Prod.fst) ∪ (s.image Prod.snd))
    refine ⟨n,fun e he => Finset.mem_product.mpr ⟨?_,?_⟩⟩
    · exact hn (Finset.mem_union_left _ (Finset.mem_image_of_mem _ he))
    · exact hn (Finset.mem_union_right _ (Finset.mem_image_of_mem _ he))

/-- Point resistance on a unit-edge graph is at most the graph distance. -/
theorem pointVoltageBound_one (hconn : U.simple.Connected) : U.graph.PointVoltageBound 1 := by
  refine ⟨1,by norm_num,fun f x y => ?_⟩
  let G := U.graph
  have hg := U.graph_connected hconn
  obtain ⟨w,hw⟩ := hg.exists_walk_length_eq_dist x y
  let n := G.dist x y
  have hw' : w.length = n := hw
  let E : Fin n ↪ V × V := ⟨fun i => (w.getVert i,w.getVert (i+1)),by
    intro i j h
    have h₁ := G.geodesic_dist_getVert hg w hw (a := 0) (b := i) (by omega) (by omega)
    have h₂ := G.geodesic_dist_getVert hg w hw (a := 0) (b := j) (by omega) (by omega)
    simp only [SimpleGraph.Walk.getVert_zero,Nat.sub_zero] at h₁ h₂
    have he : w.getVert i = w.getVert j := congrArg Prod.fst h
    apply Fin.ext
    exact h₁.symm.trans ((congrArg (G.dist x) he).trans h₂)⟩
  let F (i : Fin n) : ℝ := f (w.getVert (i+1))-f (w.getVert i)
  have he : ∑ i : Fin n,F i = f y-f x := by
    dsimp only [F]
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => f (w.getVert (i+1))-f (w.getVert i))]
    rw [Finset.sum_range_sub (fun k => f (w.getVert k)),← hw',
      SimpleGraph.Walk.getVert_length,SimpleGraph.Walk.getVert_zero]
  have hsq : (f x-f y)^2 ≤ (n : ℝ)*(∑ i : Fin n, (F i)^2) := by
    have h := WeightedGraph.cs_aux Finset.univ F (fun _ => 1) (fun i => (F i)^2)
      (fun _ => by norm_num) (fun _ => by positivity) (fun _ => by simp)
    simpa only [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,
      show (f y-f x)^2=(f x-f y)^2 by ring] using h
  have hE : ENNReal.ofReal (∑ i : Fin n, (F i)^2) ≤ G.NH 2 1 f ^ (2 : ℝ) := by
    rw [G.NH_one (by norm_num),WeightedGraph.gradNorm,← ENNReal.rpow_mul]
    norm_num only [one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0),ENNReal.rpow_one]
    let J (e : V × V) := (G.c e.1 e.2 : ℝ≥0∞)*ENNReal.ofReal |f e.1-f e.2|^(2 : ℝ)
    rw [← tsum_prod' (f := J), ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
    have hJ (i : Fin n) : ENNReal.ofReal (F i^2) = J (E i) := by
      have ha := w.adj_getVert_succ (by have hi := i.isLt; omega : (i : ℕ) < w.length)
      have hc : G.c (w.getVert i) (w.getVert (i+1)) = 1 := U.c_of_adj ((U.adj_iff _ _).mp ha)
      change ENNReal.ofReal ((f (w.getVert (i+1))-f (w.getVert i))^2) =
        (G.c (w.getVert i) (w.getVert (i+1)) : ℝ≥0∞)*
          ENNReal.ofReal |f (w.getVert i)-f (w.getVert (i+1))|^(2 : ℝ)
      rw [hc,ENNReal.coe_one,one_mul,ENNReal.rpow_two,← ENNReal.ofReal_pow (abs_nonneg _),sq_abs]
      congr 1
      ring
    change (∑ i : Fin n, ENNReal.ofReal (F i^2)) ≤ ∑' e : V × V,J e
    simp only [hJ]
    rw [← Finset.sum_map]
    exact sum_le_tsum _
  calc
    _ ≤ ENNReal.ofReal ((n : ℝ)*∑ i : Fin n, (F i)^2) := ENNReal.ofReal_le_ofReal hsq
    _ ≤ _ := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg n)]
      simp only [Real.rpow_one,one_mul]
      exact mul_le_mul_right hE _

end WeakMono.UnitLazy

namespace WeakMono.WeightedGraph

variable {V : Type} [DecidableEq V] (G : WeightedGraph V)

/-- The energy of a singleton cutoff is at most twice its mass. -/
theorem singleton_energy_le (x : V) :
    G.NH 2 1 (fun y => if y = x then 1 else 0) ^ (2 : ℝ) ≤ 2*(G.m x : ℝ≥0∞) := by
  let f : V → ℝ := fun y => if y=x then 1 else 0
  have he : G.gradNorm 2 f ^ (2 : ℝ) = G.gradNorm 1 f := by
    unfold gradNorm
    rw [← ENNReal.rpow_mul]
    norm_num only [one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0),ENNReal.rpow_one,div_one]
    refine tsum_congr fun y => tsum_congr fun z => ?_
    dsimp only [f]
    split_ifs <;> norm_num
  have hp : G.Per ({x} : Set V) ≤ G.m x := by
    have h := G.Per_eq_tsum ({x} : Finset V)
    simp only [Finset.coe_singleton,Finset.mem_singleton] at h
    rw [h,tsum_eq_single x, G.m_eq_tsum]
    · refine tsum_le_tsum fun y => ?_
      split_ifs <;> simp
    · intro y hy
      simp [hy]
  calc
    _ = G.gradNorm 1 f := (congrArg (fun n : ℝ≥0∞ => n^(2 : ℝ)) (G.NH_one (by norm_num) (f := f))).trans he
    _ = 2*G.Per ({x} : Set V) := by simpa [f] using G.gradNorm_one_indicator ({x} : Finset V)
    _ ≤ _ := mul_le_mul_right hp _

end WeakMono.WeightedGraph
