import WeakMono.Basic.WeightedGraph

/-!
# Reduction to finite graphs

The restriction of a graph to a finite set of vertices. The heat kernel functionals of a finitely
supported function up to a given time agree with those of a finite restricted graph.
-/

open scoped ENNReal NNReal
open MeasureTheory

noncomputable section

namespace WeakMono

namespace WeightedGraph

variable {V : Type} (G : WeightedGraph V)

section Kernels

variable [DecidableEq V]

/-! ### The restricted graph -/

theorem mem_reach_one_of_c_ne_zero {z y : V} (h : G.c z y ≠ 0) : y ∈ G.reach 1 z := by
  have hy : y ∈ G.nbr z := by
    by_contra hn
    exact h (G.c_eq_zero z y hn)
  rw [reach]
  exact Finset.mem_biUnion.mpr ⟨y, hy, by simp [reach]⟩

theorem heatK_mul_m_mul_m (j : ℕ) (x y : V) :
    G.heatK j x y * (G.m x : ℝ≥0∞) * (G.m y : ℝ≥0∞) = (G.transN j x y : ℝ≥0∞) * G.m x := by
  have e : G.heatKernel j x y * G.m y = G.transN j x y := G.heatKernel_mul_m j x y
  simp only [heatK]
  rw [mul_right_comm, ← ENNReal.coe_mul, e]

/-- Conductances of the restriction to `D`; the exit mass is moved to the diagonal. -/
def restrictC (D : Finset V) (a b : {x // x ∈ D}) : ℝ≥0 :=
  if (a : V) = b then G.c a a + ∑ z ∈ (G.nbr a).filter (fun z => z ∉ D), G.c a z else G.c a b

theorem sum_restrictC (D : Finset V) (a : {x // x ∈ D}) :
    ∑ b : {x // x ∈ D}, G.restrictC D a b = G.m a := by
  calc ∑ b : {x // x ∈ D}, G.restrictC D a b
      = ∑ z ∈ D, (if (a : V) = z then
          G.c a a + ∑ w ∈ (G.nbr a).filter (fun w => w ∉ D), G.c a w else G.c a z) :=
        Finset.sum_coe_sort D (fun z => if (a : V) = z then
          G.c a a + ∑ w ∈ (G.nbr a).filter (fun w => w ∉ D), G.c a w else G.c a z)
    _ = ∑ z ∈ D, (G.c a z + if (a : V) = z then
          ∑ w ∈ (G.nbr a).filter (fun w => w ∉ D), G.c a w else 0) := by
        refine Finset.sum_congr rfl fun z _ => ?_
        split_ifs with h
        · rw [h]
        · simp
    _ = ∑ z ∈ D, G.c a z + ∑ w ∈ (G.nbr a).filter (fun w => w ∉ D), G.c a w := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left a.2]
    _ = ∑ z ∈ (G.nbr a).filter (fun w => w ∈ D), G.c a z +
          ∑ w ∈ (G.nbr a).filter (fun w => w ∉ D), G.c a w := by
        congr 1
        symm
        refine Finset.sum_subset (fun z hz => (Finset.mem_filter.mp hz).2) (fun z hzD hz => ?_)
        apply G.c_eq_zero
        intro hn
        exact hz (Finset.mem_filter.mpr ⟨hn, hzD⟩)
    _ = G.m a := Finset.sum_filter_add_sum_filter_not _ _ _

/-- The weighted graph on `D` used in the finite reduction. -/
def restrict (D : Finset V) : WeightedGraph {x // x ∈ D} where
  c := G.restrictC D
  symm a b := by
    unfold restrictC
    by_cases h : (a : V) = b
    · have hab : a = b := Subtype.ext h
      subst hab
      rfl
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h), G.symm]
  nbr _ := Finset.univ
  c_eq_zero _ _ h := absurd (Finset.mem_univ _) h
  mass_pos a := by
    rw [G.sum_restrictC D a]
    exact G.m_pos a

theorem restrict_m (D : Finset V) (a : {x // x ∈ D}) : (G.restrict D).m a = G.m a :=
  G.sum_restrictC D a

/-- All neighbours of `x` lie in `D`. -/
def Good (D : Finset V) (x : V) : Prop := ∀ y, G.c x y ≠ 0 → y ∈ D

theorem restrict_trans_of_good (D : Finset V) {a : {x // x ∈ D}} (hg : G.Good D a)
    (b : {x // x ∈ D}) : (G.restrict D).trans a b = G.trans a b := by
  simp only [trans, restrict_m]
  congr 1
  show G.restrictC D a b = G.c a b
  unfold restrictC
  split_ifs with h
  · have hE : ∑ z ∈ (G.nbr a).filter (fun z => z ∉ D), G.c a z = 0 :=
      Finset.sum_eq_zero fun z hz => by
        by_contra hc
        exact (Finset.mem_filter.mp hz).2 (hg z hc)
    rw [hE, add_zero, h]
  · rfl

/-- The restricted kernel agrees with `π_j` along paths through good vertices. -/
theorem restrict_transN_of_good (D : Finset V) :
    ∀ (j : ℕ) (a : {x // x ∈ D}), (∀ i < j, ∀ z ∈ G.reach i a, G.Good D z) →
      ∀ b : {x // x ∈ D}, (G.restrict D).transN j a b = G.transN j a b
  | 0, a, _, b => by
    simp only [transN]
    by_cases h : a = b
    · subst h
      simp
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (Subtype.ext h'))]
  | j + 1, a, hg, b => by
    have hga : G.Good D a := hg 0 (Nat.succ_pos j) a (by simp [reach])
    have step : ∀ z : {x // x ∈ D}, (G.restrict D).trans a z * (G.restrict D).transN j z b =
        G.trans a z * G.transN j z b := by
      intro z
      rw [G.restrict_trans_of_good D hga z]
      by_cases hz : G.trans a z = 0
      · rw [hz, zero_mul, zero_mul]
      · have hz1 : (z : V) ∈ G.reach 1 a :=
          G.mem_reach_one_of_c_ne_zero (fun hc => hz (by simp [trans, hc]))
        rw [restrict_transN_of_good D j z (fun i hi w hw =>
          hg (1 + i) (by omega) w (G.mem_reach_add 1 i a z w hz1 hw)) b]
    calc (G.restrict D).transN (j + 1) a b
        = ∑ z : {x // x ∈ D}, (G.restrict D).trans a z * (G.restrict D).transN j z b := rfl
      _ = ∑ z : {x // x ∈ D}, G.trans a z * G.transN j z b :=
          Finset.sum_congr rfl fun z _ => step z
      _ = ∑ z ∈ D, G.trans a z * G.transN j z b :=
          Finset.sum_coe_sort D (fun z => G.trans a z * G.transN j z b)
      _ = ∑ z ∈ D ∪ G.nbr a, G.trans a z * G.transN j z b :=
          Finset.sum_subset Finset.subset_union_left (fun z _ hz => by
            have hc : G.c a z = 0 := by
              by_contra hc
              exact hz (hga z hc)
            simp [trans, hc])
      _ = ∑ z ∈ G.nbr a, G.trans a z * G.transN j z b :=
          (Finset.sum_subset Finset.subset_union_right (fun z _ hz => by
            simp [trans, G.c_eq_zero a z hz])).symm
      _ = G.transN (j + 1) a b := rfl

/-! ### Finite reduction (from the proof of Lemma 4.3)

For finitely supported `f` and a time horizon `N`, every `𝒩_{p,j}(f)`, `j ≤ N`,
is computed on a finite weighted graph obtained by collapsing the exit
transitions from `D_f = {d(·, supp f) ≤ N + 1}` into holding.
This turns every `ℓ²`-spectral argument into finite-dimensional linear algebra
(`Matrix.IsHermitian.spectral_theorem`). The restriction does not decrease
holding probabilities, so `(LB)` and `π(x,x) ≥ 1/2` pass to it. -/
theorem exists_finite_restriction (f : V → ℝ) (hf : (Function.support f).Finite)
    (N : ℕ) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (G' : WeightedGraph W) (ι : W → V),
      Function.Injective ι ∧
      (Function.support f ⊆ Set.range ι) ∧
      (∀ w, G'.m w = G.m (ι w)) ∧
      (∀ w w', w ≠ w' → G'.c w w' = G.c (ι w) (ι w')) ∧
      (∀ w, G.trans (ι w) (ι w) ≤ G'.trans w w) ∧
      ∀ p : ℝ, 0 < p → ∀ j ≤ N, G'.NH p j (f ∘ ι) = G.NH p j f := by
  set F : Finset V := hf.toFinset with hF
  have hFmem : ∀ x, f x ≠ 0 → x ∈ F := fun x hx => by
    rw [hF, Set.Finite.mem_toFinset]
    exact hx
  set D : Finset V := F.biUnion (G.reachUpTo (N + 1)) with hD
  have hFD : ∀ x ∈ F, x ∈ D := fun x hx => Finset.mem_biUnion.mpr ⟨x, hx, G.self_mem_reachUpTo _ x⟩
  refine ⟨{x // x ∈ D}, inferInstance, inferInstance, G.restrict D, Subtype.val,
    Subtype.val_injective, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact ⟨⟨x, hFD x (hFmem x hx)⟩, rfl⟩
  · intro w
    exact G.restrict_m D w
  · intro w w' hww
    show G.restrictC D w w' = _
    unfold restrictC
    rw [ite_eq_right (fun h => hww (Subtype.ext h))]
  · intro w
    simp only [trans, restrict_m]
    gcongr
    show G.c w w ≤ G.restrictC D w w
    unfold restrictC
    rw [ite_eq_left rfl]
    exact le_self_add
  · intro p hp j hj
    have hgood : ∀ a : {x // x ∈ D}, (a : V) ∈ F → ∀ i < j, ∀ z ∈ G.reach i a, G.Good D z := by
      intro a ha i hi z hz y hy
      have h1 := G.mem_reach_add i 1 a z y hz (G.mem_reach_one_of_c_ne_zero hy)
      exact Finset.mem_biUnion.mpr ⟨a, ha, G.mem_reachUpTo (by omega) h1⟩
    have hagree : ∀ a b : {x // x ∈ D}, (a : V) ∈ F →
        (G.restrict D).transN j a b = G.transN j a b :=
      fun a b ha => G.restrict_transN_of_good D j a (hgood a ha) b
    have hterm : ∀ a b : {x // x ∈ D}, ENNReal.ofReal |f a - f b| ^ p *
        (((G.restrict D).transN j a b : ℝ≥0∞) * (G.m a : ℝ≥0∞)) =
        ENNReal.ofReal |f a - f b| ^ p * ((G.transN j a b : ℝ≥0∞) * (G.m a : ℝ≥0∞)) := by
      intro a b
      by_cases hab : f a = f b
      · simp [hab, ENNReal.zero_rpow_of_pos hp]
      by_cases ha : (a : V) ∈ F
      · rw [hagree a b ha]
      · have hfa : f a = 0 := by
          by_contra h
          exact ha (hFmem a h)
        have hb : (b : V) ∈ F := hFmem b (fun h => hab (by rw [hfa, h]))
        have e1 := (G.restrict D).m_mul_transN j a b
        have e2 := G.m_mul_transN j a b
        rw [restrict_m, restrict_m] at e1
        rw [mul_comm ((G.restrict D).transN j a b : ℝ≥0∞), e1, mul_comm (G.transN j a b : ℝ≥0∞),
          e2, hagree b a hb]
    have hzero : ∀ x y, (x ∉ D ∨ y ∉ D) →
        ENNReal.ofReal |f x - f y| ^ p * ((G.transN j x y : ℝ≥0∞) * G.m x) = 0 := by
      intro x y hxy
      by_cases hab : f x = f y
      · simp [hab, ENNReal.zero_rpow_of_pos hp]
      by_cases ht : G.transN j x y = 0
      · simp [ht]
      exfalso
      by_cases hx : f x = 0
      · have hyF : y ∈ F := hFmem y (fun h => hab (by rw [hx, h]))
        have hxD : x ∈ D :=
          Finset.mem_biUnion.mpr ⟨y, hyF, G.mem_reachUpTo (by omega) (G.mem_reach_symm ht)⟩
        rcases hxy with h | h
        · exact h hxD
        · exact h (hFD y hyF)
      · have hxF : x ∈ F := hFmem x hx
        have hyD : y ∈ D :=
          Finset.mem_biUnion.mpr ⟨x, hxF, G.mem_reachUpTo (by omega) (G.transN_ne_zero_mem ht)⟩
        rcases hxy with h | h
        · exact h (hFD x hxF)
        · exact h hyD
    unfold NH Nfun
    congr 1
    simp_rw [WeightedGraph.heatK_mul_m_mul_m, restrict_m, Function.comp_apply]
    rw [tsum_eq_sum (s := D)
      (fun x hx => (tsum_congr fun y => hzero x y (Or.inl hx)).trans tsum_zero)]
    simp_rw [tsum_fintype]
    rw [← Finset.sum_coe_sort D]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [tsum_eq_sum (s := D) (fun y hy => hzero a y (Or.inr hy)), ← Finset.sum_coe_sort D]
    exact Finset.sum_congr rfl fun b _ => hterm a b

theorem mem_reachUpTo_trans {a b : ℕ} {x z w : V} (hz : z ∈ G.reachUpTo a x)
    (hw : w ∈ G.reachUpTo b z) : w ∈ G.reachUpTo (a + b) x := by
  obtain ⟨i, hi, hz'⟩ := Finset.mem_biUnion.mp hz
  obtain ⟨j, hj, hw'⟩ := Finset.mem_biUnion.mp hw
  rw [Finset.mem_range] at hi hj
  exact G.mem_reachUpTo (by omega) (G.mem_reach_add i j x z w hz' hw')

theorem mem_reachUpTo_mono {a b : ℕ} (hab : a ≤ b) {x w : V} (hw : w ∈ G.reachUpTo a x) :
    w ∈ G.reachUpTo b x := by
  obtain ⟨i, hi, hw'⟩ := Finset.mem_biUnion.mp hw
  rw [Finset.mem_range] at hi
  exact G.mem_reachUpTo (by omega) hw'

theorem restrict_trans_self_ge (D : Finset V) (w : {x // x ∈ D}) :
    G.trans w w ≤ (G.restrict D).trans w w := by
  simp only [trans, restrict_m]
  gcongr
  show G.c w w ≤ G.restrictC D w w
  unfold restrictC
  rw [ite_eq_left rfl]
  exact le_self_add

/-- The finite reduction for an arbitrary `D` containing the `(N+1)`-neighbourhood of the
support. -/
theorem restrict_NH_eq (D : Finset V) (f : V → ℝ) (F : Finset V)
    (hFmem : ∀ x, f x ≠ 0 → x ∈ F) (N : ℕ) (hD : ∀ x ∈ F, ∀ y ∈ G.reachUpTo (N + 1) x, y ∈ D)
    (p : ℝ) (hp : 0 < p) (j : ℕ) (hj : j ≤ N) :
    (G.restrict D).NH p j (f ∘ Subtype.val) = G.NH p j f := by
  have hFD : ∀ x ∈ F, x ∈ D := fun x hx => hD x hx _ (G.self_mem_reachUpTo _ x)
  have hgood : ∀ a : {x // x ∈ D}, (a : V) ∈ F → ∀ i < j, ∀ z ∈ G.reach i a, G.Good D z := by
    intro a ha i hi z hz y hy
    have h1 := G.mem_reach_add i 1 a z y hz (G.mem_reach_one_of_c_ne_zero hy)
    exact hD a ha _ (G.mem_reachUpTo (by omega) h1)
  have hagree : ∀ a b : {x // x ∈ D}, (a : V) ∈ F →
      (G.restrict D).transN j a b = G.transN j a b :=
    fun a b ha => G.restrict_transN_of_good D j a (hgood a ha) b
  have hterm : ∀ a b : {x // x ∈ D}, ENNReal.ofReal |f a - f b| ^ p *
      (((G.restrict D).transN j a b : ℝ≥0∞) * (G.m a : ℝ≥0∞)) =
      ENNReal.ofReal |f a - f b| ^ p * ((G.transN j a b : ℝ≥0∞) * (G.m a : ℝ≥0∞)) := by
    intro a b
    by_cases hab : f a = f b
    · simp [hab, ENNReal.zero_rpow_of_pos hp]
    by_cases ha : (a : V) ∈ F
    · rw [hagree a b ha]
    · have hfa : f a = 0 := by
        by_contra h
        exact ha (hFmem a h)
      have hb : (b : V) ∈ F := hFmem b (fun h => hab (by rw [hfa, h]))
      have e1 := (G.restrict D).m_mul_transN j a b
      have e2 := G.m_mul_transN j a b
      rw [restrict_m, restrict_m] at e1
      rw [mul_comm ((G.restrict D).transN j a b : ℝ≥0∞), e1, mul_comm (G.transN j a b : ℝ≥0∞),
        e2, hagree b a hb]
  have hzero : ∀ x y, (x ∉ D ∨ y ∉ D) →
      ENNReal.ofReal |f x - f y| ^ p * ((G.transN j x y : ℝ≥0∞) * G.m x) = 0 := by
    intro x y hxy
    by_cases hab : f x = f y
    · simp [hab, ENNReal.zero_rpow_of_pos hp]
    by_cases ht : G.transN j x y = 0
    · simp [ht]
    exfalso
    by_cases hx : f x = 0
    · have hyF : y ∈ F := hFmem y (fun h => hab (by rw [hx, h]))
      have hxD : x ∈ D :=
        hD y hyF _ (G.mem_reachUpTo (by omega) (G.mem_reach_symm ht))
      rcases hxy with h | h
      · exact h hxD
      · exact h (hFD y hyF)
    · have hxF : x ∈ F := hFmem x hx
      have hyD : y ∈ D :=
        hD x hxF _ (G.mem_reachUpTo (by omega) (G.transN_ne_zero_mem ht))
      rcases hxy with h | h
      · exact h (hFD x hxF)
      · exact h hyD
  unfold NH Nfun
  congr 1
  simp_rw [WeightedGraph.heatK_mul_m_mul_m, restrict_m, Function.comp_apply]
  rw [tsum_eq_sum (s := D)
    (fun x hx => (tsum_congr fun y => hzero x y (Or.inl hx)).trans tsum_zero)]
  simp_rw [tsum_fintype]
  rw [← Finset.sum_coe_sort D]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [tsum_eq_sum (s := D) (fun y hy => hzero a y (Or.inr hy)), ← Finset.sum_coe_sort D]
  exact Finset.sum_congr rfl fun b _ => hterm a b

/-! ### Finite-sum formulas for the heat kernel functional -/

theorem NH_term_eq {p : ℝ} (hp : 0 < p) (j : ℕ) (f : V → ℝ) (a b : V) :
    ENNReal.ofReal (|f a - f b| ^ p * ((G.m a : ℝ) * G.transN j a b)) =
      ENNReal.ofReal |f a - f b| ^ p * (G.heatK j a b * (G.m a : ℝ≥0∞) * (G.m b : ℝ≥0∞)) := by
  rw [G.heatK_mul_m_mul_m, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
  congr 1
  rw [show ((G.m a : ℝ) * G.transN j a b) = ((G.transN j a b * G.m a : ℝ≥0) : ℝ) by
    push_cast; ring, ENNReal.ofReal_coe_nnreal, ENNReal.coe_mul]

theorem sum_le_NH_rpow {p : ℝ} (hp : 0 < p) (j : ℕ) (f : V → ℝ) (T : Finset V) :
    ENNReal.ofReal (∑ a ∈ T, ∑ b ∈ T, |f a - f b| ^ p * ((G.m a : ℝ) * G.transN j a b)) ≤
      G.NH p j f ^ p := by
  rw [G.NH_rpow_eq hp, ENNReal.ofReal_sum_of_nonneg
    (fun a _ => Finset.sum_nonneg fun b _ => by positivity)]
  calc ∑ a ∈ T, ENNReal.ofReal (∑ b ∈ T, |f a - f b| ^ p * ((G.m a : ℝ) * G.transN j a b))
      = ∑ a ∈ T, ∑ b ∈ T, ENNReal.ofReal |f a - f b| ^ p *
          (G.heatK j a b * (G.m a : ℝ≥0∞) * (G.m b : ℝ≥0∞)) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [ENNReal.ofReal_sum_of_nonneg (fun b _ => by positivity)]
        exact Finset.sum_congr rfl fun b _ => G.NH_term_eq hp j f a b
    _ ≤ ∑ a ∈ T, ∑' b, ENNReal.ofReal |f a - f b| ^ p *
          (G.heatK j a b * (G.m a : ℝ≥0∞) * (G.m b : ℝ≥0∞)) :=
        Finset.sum_le_sum fun a _ => sum_le_tsum _
    _ ≤ _ := sum_le_tsum _

theorem NH_rpow_eq_sum {p : ℝ} (hp : 0 < p) (j : ℕ) (f : V → ℝ) (T : Finset V)
    (hT : ∀ a b, f a ≠ f b → G.transN j a b ≠ 0 → a ∈ T ∧ b ∈ T) :
    G.NH p j f ^ p =
      ENNReal.ofReal (∑ a ∈ T, ∑ b ∈ T, |f a - f b| ^ p * ((G.m a : ℝ) * G.transN j a b)) := by
  have hz : ∀ a b, ¬ (a ∈ T ∧ b ∈ T) → ENNReal.ofReal |f a - f b| ^ p *
      (G.heatK j a b * (G.m a : ℝ≥0∞) * (G.m b : ℝ≥0∞)) = 0 := by
    intro a b h
    by_cases hf : f a = f b
    · simp [hf, ENNReal.zero_rpow_of_pos hp]
    · have ht : G.transN j a b = 0 := by
        by_contra h'
        exact h (hT a b hf h')
      rw [G.heatK_mul_m_mul_m]
      simp [ht]
  rw [G.NH_rpow_eq hp, ENNReal.ofReal_sum_of_nonneg
    (fun a _ => Finset.sum_nonneg fun b _ => by positivity)]
  rw [tsum_eq_sum (s := T) (fun a ha => tsum_eq_zero_iff.mpr fun b => hz a b fun h => ha h.1)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [tsum_eq_sum (s := T) (fun b hb => hz a b fun h => hb h.2),
    ENNReal.ofReal_sum_of_nonneg (fun b _ => by positivity)]
  exact Finset.sum_congr rfl fun b _ => (G.NH_term_eq hp j f a b).symm

end Kernels
end WeightedGraph
end WeakMono
