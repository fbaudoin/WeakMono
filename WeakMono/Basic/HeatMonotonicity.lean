import WeakMono.Basic.FiniteQuadraticForm
import WeakMono.ReversibleMoment

/-!
# Weak monotonicity under the diagonal lower bound

Section 4.1 of the paper: Proposition 4.1, Lemma 4.3 and Theorem A.
-/

open scoped ENNReal NNReal
open MeasureTheory

noncomputable section

namespace WeakMono

namespace WeightedGraph

variable {V : Type} (G : WeightedGraph V)

section Kernels

variable [DecidableEq V]

theorem restrict_transN_eq_of_mem (D F : Finset V) (N : ℕ)
    (hD : ∀ x ∈ F, ∀ y ∈ G.reachUpTo (N + 1) x, y ∈ D) {j : ℕ} (hj : j ≤ N)
    (a b : {x // x ∈ D}) (hb : (b : V) ∈ F) :
    (G.restrict D).transN j a b = G.transN j a b := by
  have hgood : ∀ i < j, ∀ z ∈ G.reach i b, G.Good D z := by
    intro i hi z hz y hy
    have h1 := G.mem_reach_add i 1 b z y hz (G.mem_reach_one_of_c_ne_zero hy)
    exact hD b hb _ (G.mem_reachUpTo (by omega) h1)
  have hba := G.restrict_transN_of_good D j b hgood a
  have e1 := (G.restrict D).m_mul_transN_real j a b
  have e2 := G.m_mul_transN_real j a b
  rw [restrict_m, restrict_m, hba] at e1
  have hma : (0 : ℝ) < G.m a := by exact_mod_cast G.m_pos a
  have h3 : (G.m a : ℝ) * (G.restrict D).transN j a b = G.m a * G.transN j a b := by
    rw [e1, e2]
  exact_mod_cast mul_left_cancel₀ hma.ne' h3

theorem restrict_Pf_eq (D F : Finset V) (N : ℕ)
    (hD : ∀ x ∈ F, ∀ y ∈ G.reachUpTo (N + 1) x, y ∈ D) (f : V → ℝ)
    (hFmem : ∀ x, f x ≠ 0 → x ∈ F) {j : ℕ} (hj : j ≤ N) (a : {x // x ∈ D}) :
    (G.restrict D).Pf j (f ∘ Subtype.val) a = G.Pn j f a := by
  have hFD : ∀ x ∈ F, x ∈ D := fun x hx => hD x hx _ (G.self_mem_reachUpTo _ x)
  have h1 : (G.restrict D).Pf j (f ∘ Subtype.val) a = ∑ y ∈ D, (G.transN j a y : ℝ) * f y := by
    unfold Pf
    rw [← Finset.sum_coe_sort D (fun y => (G.transN j a y : ℝ) * f y)]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : f b = 0
    · simp [hb]
    · rw [G.restrict_transN_eq_of_mem D F N hD hj a b (hFmem b hb)]
      rfl
  rw [h1, G.Pn_eq_sum]
  have hA := Finset.sum_subset (Finset.subset_union_left : D ⊆ D ∪ G.reach j a)
    (f := fun y => (G.transN j a y : ℝ) * f y) (fun y _ hy => by
      have : f y = 0 := by
        by_contra h
        exact hy (hFD y (hFmem y h))
      simp [this])
  have hB := Finset.sum_subset (Finset.subset_union_right : G.reach j a ⊆ D ∪ G.reach j a)
    (f := fun y => (G.transN j a y : ℝ) * f y) (fun y _ hy => by
      rw [G.transN_eq_zero_of_not_mem_reach j a y hy]
      simp)
  exact hA.trans hB.symm

theorem Pn_ne_zero_mem (f : V → ℝ) (F : Finset V) (hFmem : ∀ x, f x ≠ 0 → x ∈ F) (j : ℕ)
    (x : V) (h : G.Pn j f x ≠ 0) : ∃ y ∈ F, x ∈ G.reachUpTo j y := by
  rw [G.Pn_eq_sum] at h
  obtain ⟨y, _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have ht : G.transN j x y ≠ 0 := fun h0 => hne (by simp [h0])
  have hf : f y ≠ 0 := fun h0 => hne (by simp [h0])
  exact ⟨y, hFmem y hf, G.mem_reachUpTo le_rfl (G.mem_reach_symm ht)⟩

/-- Energy decay under (LB): `n ‖∇₂ P^n f‖₂² ≤ ε⁻¹ ‖f‖₂²` for finitely supported `f`
(proof of Theorem 7.5, lower bounds). -/
theorem energy_decay {ε : ℝ≥0} (hLB : G.DiagLB ε) (f : V → ℝ) (F : Finset V)
    (hFmem : ∀ x, f x ≠ 0 → x ∈ F) (n : ℕ) :
    (n : ℝ≥0∞) * G.gradNorm 2 (G.Pn n f) ^ (2 : ℝ) ≤
      ENNReal.ofReal ((∑ x ∈ F, f x ^ 2 * (G.m x : ℝ)) / ε) := by
  obtain ⟨hε, hεx⟩ := hLB
  set D : Finset V := F.biUnion (G.reachUpTo (n + 2)) with hDdef
  have hD1 : ∀ x ∈ F, ∀ y ∈ G.reachUpTo (n + 1) x, y ∈ D := fun x hx y hy =>
    Finset.mem_biUnion.mpr ⟨x, hx, G.mem_reachUpTo_mono (by omega) hy⟩
  have hFD : F ⊆ D := fun x hx => hD1 x hx _ (G.self_mem_reachUpTo _ x)
  set U : Finset V := F.biUnion (G.reachUpTo n) with hU
  have hUmem : ∀ x, G.Pn n f x ≠ 0 → x ∈ U := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := G.Pn_ne_zero_mem f F hFmem n x hx
    exact Finset.mem_biUnion.mpr ⟨y, hy, hxy⟩
  have hD2 : ∀ z ∈ U, ∀ w ∈ G.reachUpTo (1 + 1) z, w ∈ D := by
    intro z hz w hw
    obtain ⟨x, hx, hzx⟩ := Finset.mem_biUnion.mp hz
    exact Finset.mem_biUnion.mpr ⟨x, hx, G.mem_reachUpTo_mono (by omega)
      (G.mem_reachUpTo_trans hzx hw)⟩
  have hgrad : G.gradNorm 2 (G.Pn n f) = (G.restrict D).NH 2 1 (G.Pn n f ∘ Subtype.val) := by
    rw [← G.NH_one (by norm_num : (0 : ℝ) < 2)]
    exact (G.restrict_NH_eq D (G.Pn n f) U hUmem 1 hD2 2 (by norm_num) 1 le_rfl).symm
  have hPf : G.Pn n f ∘ Subtype.val = (G.restrict D).Pf n (f ∘ Subtype.val) := by
    funext a
    exact (G.restrict_Pf_eq D F n hD1 f hFmem le_rfl a).symm
  have hLB' : ∀ w, ε ≤ (G.restrict D).trans w w := fun w =>
    (hεx w).trans (G.restrict_trans_self_ge D w)
  have hip : (G.restrict D).ip (f ∘ Subtype.val) (f ∘ Subtype.val) =
      ∑ x ∈ F, f x ^ 2 * (G.m x : ℝ) := by
    unfold ip
    simp only [Function.comp_apply, restrict_m]
    calc ∑ a : {x // x ∈ D}, f a * f a * (G.m a : ℝ) = ∑ x ∈ D, f x * f x * (G.m x : ℝ) :=
          Finset.sum_coe_sort D (fun x => f x * f x * (G.m x : ℝ))
      _ = ∑ x ∈ F, f x * f x * (G.m x : ℝ) :=
          (Finset.sum_subset hFD (fun x _ hx => by
            have : f x = 0 := by
              by_contra h
              exact hx (hFmem x h)
            simp [this])).symm
      _ = _ := Finset.sum_congr rfl fun x _ => by ring
  have h := (G.restrict D).energy_decay_fin_NH hε hLB' (f ∘ Subtype.val) n
  rw [← hPf, ← hgrad, hip] at h
  exact h

/-- `𝒩_{2,ns}² ≤ n 𝒩_{2,s}²` for finitely supported `f`. -/
theorem NH_two_mul_fin (f : V → ℝ) (hf : (Function.support f).Finite) (n s : ℕ) :
    G.NH 2 (n * s) f ^ (2 : ℝ) ≤ n * G.NH 2 s f ^ (2 : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [zero_mul, G.NH_zero (by norm_num)]
    simp
  obtain ⟨W, hW, hWd, G', ι, _, _, _, _, _, hNH⟩ := G.exists_finite_restriction f hf (n * s)
  have h1 := hNH 2 (by norm_num) (n * s) le_rfl
  have h2 := hNH 2 (by norm_num) s (Nat.le_mul_of_pos_left s hn)
  have h3 := (G'.powGraph s).NH_two_sq_le n (f ∘ ι)
  rw [G'.powGraph_NH, G'.powGraph_NH, one_mul, h1, h2] at h3
  exact h3

/-- Density: an inequality `𝒩_{p,j} ≤ K 𝒩_{p,k}` for finitely supported functions extends to
`ℓ^p`. -/
theorem NH_le_of_fin {p : ℝ} (hp : 1 ≤ p) {K : ℝ≥0∞} (hK : K ≠ ⊤) (j k : ℕ)
    (h : ∀ g : V → ℝ, (Function.support g).Finite → G.NH p j g ≤ K * G.NH p k g)
    (f : V → ℝ) (hf : MemEllp G.m p f) : G.NH p j f ≤ K * G.NH p k f := by
  have hp0 : 0 < p := by linarith
  have hsplit : ∀ (i : ℕ) (u v : V → ℝ),
      G.NH p i u ≤ G.NH p i v + 2 * ellpNorm G.m p (u - v) := by
    intro i u v
    calc G.NH p i u = G.NH p i (v + (u - v)) := by
          congr 1
          ext x
          simp
      _ ≤ G.NH p i v + G.NH p i (u - v) := G.NH_add_fun_le hp i v (u - v)
      _ ≤ _ := add_le_add le_rfl (G.NH_le_two_ellpNorm hp i (u - v))
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  have hctop : 2 * K + 2 ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by norm_num) hK, by norm_num⟩
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ≥0∞, δ = (ε : ℝ≥0∞) / (2 * K + 2) := ⟨_, rfl⟩
  have hδ : 0 < δ := by
    rw [hδdef]
    exact ENNReal.div_pos (by exact_mod_cast hε.ne') hctop
  obtain ⟨g, hg, hfg, hgf⟩ := exists_fin_approx hp0 hf hδ
  have h1 := hsplit j f g
  have h2 := h g hg
  have h3 := hsplit k g f
  have h2δ : ∀ u v : V → ℝ, ellpNorm G.m p (u - v) ≤ δ → 2 * ellpNorm G.m p (u - v) ≤ 2 * δ :=
    fun u v hh => mul_le_mul_of_nonneg_left hh zero_le
  calc G.NH p j f ≤ G.NH p j g + 2 * δ := h1.trans (add_le_add le_rfl (h2δ f g hfg))
    _ ≤ K * G.NH p k g + 2 * δ := add_le_add h2 le_rfl
    _ ≤ K * (G.NH p k f + 2 * δ) + 2 * δ :=
        add_le_add (mul_le_mul_of_nonneg_left (h3.trans (add_le_add le_rfl (h2δ g f hgf)))
          zero_le) le_rfl
    _ = K * G.NH p k f + (2 * K + 2) * δ := by ring
    _ ≤ K * G.NH p k f + ε := by
        rw [hδdef]
        exact add_le_add le_rfl ENNReal.mul_div_le

/-- Proposition 4.1 at `p = 2`: `𝒩_{2,ns}² ≤ n 𝒩_{2,s}²` on `ℓ²`. -/
theorem NH_two_mul (n s : ℕ) (f : V → ℝ) (hf : MemEllp G.m 2 f) :
    G.NH 2 (n * s) f ^ (2 : ℝ) ≤ n * G.NH 2 s f ^ (2 : ℝ) := by
  have hroot : ∀ x : ℝ≥0∞, (x ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = x := fun x => by
    rw [← ENNReal.rpow_mul]
    norm_num
  have hsq : ((n : ℝ≥0∞) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = n := by
    rw [← ENNReal.rpow_mul]
    norm_num
  have hKtop : (n : ℝ≥0∞) ^ (1 / 2 : ℝ) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.natCast_ne_top n)
  have key := G.NH_le_of_fin (by norm_num : (1 : ℝ) ≤ 2) hKtop (n * s) s (fun g hg => by
    have h := G.NH_two_mul_fin g hg n s
    calc G.NH 2 (n * s) g = (G.NH 2 (n * s) g ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := (hroot _).symm
      _ ≤ ((n : ℝ≥0∞) * G.NH 2 s g ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
          ENNReal.rpow_le_rpow h (by norm_num)
      _ = (n : ℝ≥0∞) ^ (1 / 2 : ℝ) * G.NH 2 s g := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), hroot]) f hf
  calc G.NH 2 (n * s) f ^ (2 : ℝ) ≤ ((n : ℝ≥0∞) ^ (1 / 2 : ℝ) * G.NH 2 s f) ^ (2 : ℝ) :=
        ENNReal.rpow_le_rpow key (by norm_num)
    _ = n * G.NH 2 s f ^ (2 : ℝ) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), hsq]

/-- `G_p(u) = 2(1 - cos u)/u^{1+p}`, the profile in the phase identity. -/
def phaseG (p u : ℝ) : ℝ := 2 * (1 - Real.cos u) / u ^ (1 + p)

theorem phaseG_nonneg {p u : ℝ} (hu : 0 ≤ u) : 0 ≤ phaseG p u := by
  unfold phaseG
  apply div_nonneg
  · linarith [Real.cos_le_one u]
  · exact Real.rpow_nonneg hu _

theorem phaseG_integrableOn {p : ℝ} (hp0 : 0 < p) (hp : p < 2) :
    IntegrableOn (phaseG p) (Set.Ioi 0) := by
  have hcont : ContinuousOn (phaseG p) (Set.Ioi 0) := by
    unfold phaseG
    exact ContinuousOn.div
      (continuous_const.mul (continuous_const.sub Real.continuous_cos)).continuousOn
      (ContinuousOn.rpow_const continuousOn_id fun x _ => Or.inr (by linarith))
      (fun x hx => (Real.rpow_pos_of_pos hx _).ne')
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · have hI : IntegrableOn (fun u : ℝ => u ^ (1 - p)) (Set.Ioc 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))
    refine hI.mono' ((hcont.mono Set.Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc)
      ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun u hu => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (phaseG_nonneg hu.1.le)]
    unfold phaseG
    rw [div_le_iff₀ (Real.rpow_pos_of_pos hu.1 _)]
    calc 2 * (1 - Real.cos u) ≤ u ^ 2 := by linarith [Real.one_sub_sq_div_two_le_cos (x := u)]
      _ = u ^ (1 - p) * u ^ (1 + p) := by
          rw [← Real.rpow_add hu.1, show 1 - p + (1 + p) = (2 : ℝ) by ring, Real.rpow_two]
  · have hI : IntegrableOn (fun u : ℝ => 4 * u ^ (-1 - p)) (Set.Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul 4
    refine hI.mono' ((hcont.mono (Set.Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable
      measurableSet_Ioi) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun u hu => ?_)
    have hu0 : (0 : ℝ) < u := lt_trans zero_lt_one hu
    rw [Real.norm_eq_abs, abs_of_nonneg (phaseG_nonneg hu0.le)]
    unfold phaseG
    rw [div_le_iff₀ (Real.rpow_pos_of_pos hu0 _)]
    calc 2 * (1 - Real.cos u) ≤ 4 := by linarith [Real.neg_one_le_cos u]
      _ = 4 * u ^ (-1 - p) * u ^ (1 + p) := by
          rw [mul_assoc, ← Real.rpow_add hu0, show -1 - p + (1 + p) = (0 : ℝ) by ring,
            Real.rpow_zero, mul_one]

theorem phaseG_integral_pos {p : ℝ} (hp0 : 0 < p) (hp : p < 2) :
    0 < ∫ u in Set.Ioi 0, phaseG p u := by
  have hI := phaseG_integrableOn hp0 hp
  have hpi2 : (0 : ℝ) < Real.pi / 2 := by positivity
  have hsub : Set.Ioc (Real.pi / 2) Real.pi ⊆ Set.Ioi 0 := fun u hu => lt_trans hpi2 hu.1
  have hlow : ∀ u ∈ Set.Ioc (Real.pi / 2) Real.pi, 2 / Real.pi ^ (1 + p) ≤ phaseG p u := by
    intro u hu
    have hu0 : 0 < u := lt_trans hpi2 hu.1
    have hcos : Real.cos u ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le hu.1.le (by linarith [hu.2, Real.pi_pos])
    unfold phaseG
    calc 2 / Real.pi ^ (1 + p) ≤ 2 / u ^ (1 + p) :=
          div_le_div_of_nonneg_left (by norm_num) (Real.rpow_pos_of_pos hu0 _)
            (Real.rpow_le_rpow hu0.le hu.2 (by linarith))
      _ ≤ 2 * (1 - Real.cos u) / u ^ (1 + p) :=
          div_le_div_of_nonneg_right (by linarith) (Real.rpow_nonneg hu0.le _)
  have hlen : 0 < Real.pi - Real.pi / 2 := by linarith [Real.pi_pos]
  calc 0 < (Real.pi - Real.pi / 2) * (2 / Real.pi ^ (1 + p)) :=
        mul_pos hlen (div_pos two_pos (Real.rpow_pos_of_pos Real.pi_pos _))
    _ = ∫ u in Set.Ioc (Real.pi / 2) Real.pi, 2 / Real.pi ^ (1 + p) := by
        rw [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith [Real.pi_pos]),
          smul_eq_mul]
    _ ≤ ∫ u in Set.Ioc (Real.pi / 2) Real.pi, phaseG p u :=
        setIntegral_mono_on continuous_const.integrableOn_Ioc (hI.mono_set hsub)
          measurableSet_Ioc hlow
    _ ≤ ∫ u in Set.Ioi 0, phaseG p u :=
        setIntegral_mono_set hI
          ((ae_restrict_iff' measurableSet_Ioi).mpr
            (Filter.Eventually.of_forall fun u hu => phaseG_nonneg (le_of_lt hu)))
          hsub.eventuallyLE

/-- Real form of the phase identity `eq:phase-quadratic-identity`: for `0 < p < 2`,
`∫_0^∞ [(cos ta - cos tb)² + (sin ta - sin tb)²] t^{-1-p} dt = c_p |a-b|^p`.
Using `cos(tf)`, `sin(tf)` avoids complex-valued functionals. -/
theorem phase_identity {p : ℝ} (hp0 : 0 < p) (hp : p < 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ a b : ℝ,
      ∫ t in Set.Ioi (0 : ℝ),
        ((Real.cos (t * a) - Real.cos (t * b)) ^ 2 +
          (Real.sin (t * a) - Real.sin (t * b)) ^ 2) / t ^ (1 + p)
        = c * |a - b| ^ p := by
  refine ⟨∫ u in Set.Ioi 0, phaseG p u, phaseG_integral_pos hp0 hp, fun a b => ?_⟩
  have htrig : ∀ t : ℝ, (Real.cos (t * a) - Real.cos (t * b)) ^ 2 +
      (Real.sin (t * a) - Real.sin (t * b)) ^ 2 = 2 * (1 - Real.cos (|a - b| * t)) := by
    intro t
    have hc : Real.cos (|a - b| * t) = Real.cos (t * a - t * b) := by
      rcases abs_choice (a - b) with h | h <;> rw [h]
      · rw [show (a - b) * t = t * a - t * b by ring]
      · rw [show -(a - b) * t = -(t * a - t * b) by ring, Real.cos_neg]
    rw [hc, Real.cos_sub]
    linear_combination Real.sin_sq_add_cos_sq (t * a) + Real.sin_sq_add_cos_sq (t * b)
  by_cases hab : a = b
  · subst hab
    simp [Real.zero_rpow hp0.ne']
  have hd0 : 0 < |a - b| := abs_pos.mpr (sub_ne_zero.mpr hab)
  have hdp : |a - b| ^ (1 + p) ≠ 0 := (Real.rpow_pos_of_pos hd0 _).ne'
  calc ∫ t in Set.Ioi (0 : ℝ), ((Real.cos (t * a) - Real.cos (t * b)) ^ 2 +
        (Real.sin (t * a) - Real.sin (t * b)) ^ 2) / t ^ (1 + p)
      = ∫ t in Set.Ioi (0 : ℝ), |a - b| ^ (1 + p) * phaseG p (|a - b| * t) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
        have ht0 : (0 : ℝ) < t := ht
        rw [htrig]
        unfold phaseG
        rw [Real.mul_rpow hd0.le ht0.le, ← mul_div_assoc, mul_div_mul_left _ _ hdp]
    _ = |a - b| ^ (1 + p) * ∫ t in Set.Ioi (0 : ℝ), phaseG p (|a - b| * t) :=
        integral_const_mul _ _
    _ = |a - b| ^ (1 + p) * (|a - b|⁻¹ * ∫ u in Set.Ioi 0, phaseG p u) := by
        rw [integral_comp_mul_left_Ioi (phaseG p) 0 hd0, mul_zero, smul_eq_mul]
    _ = (∫ u in Set.Ioi 0, phaseG p u) * |a - b| ^ p := by
        rw [Real.rpow_add hd0, Real.rpow_one]
        field_simp

/-- The phase identity in `[0, ∞]`-valued form. -/
theorem phase_lintegral {p : ℝ} (hp0 : 0 < p) (hp : p < 2) : ∃ c : ℝ, 0 < c ∧ ∀ a b : ℝ,
    ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (((Real.cos (t * a) - Real.cos (t * b)) ^ 2 +
      (Real.sin (t * a) - Real.sin (t * b)) ^ 2) / t ^ (1 + p)) =
        ENNReal.ofReal c * ENNReal.ofReal |a - b| ^ p := by
  obtain ⟨c, hc, hphase⟩ := phase_identity hp0 hp
  refine ⟨c, hc, fun a b => ?_⟩
  by_cases hab : a = b
  · subst hab
    simp [ENNReal.zero_rpow_of_pos hp0]
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] fun t : ℝ =>
      ((Real.cos (t * a) - Real.cos (t * b)) ^ 2 + (Real.sin (t * a) - Real.sin (t * b)) ^ 2) /
        t ^ (1 + p) :=
    (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun t ht =>
      div_nonneg (by positivity) (Real.rpow_nonneg (le_of_lt ht) _))
  have hint : IntegrableOn (fun t : ℝ =>
      ((Real.cos (t * a) - Real.cos (t * b)) ^ 2 + (Real.sin (t * a) - Real.sin (t * b)) ^ 2) /
        t ^ (1 + p)) (Set.Ioi 0) := by
    by_contra hni
    have h0 := integral_undef hni
    rw [hphase a b] at h0
    have : 0 < c * |a - b| ^ p :=
      mul_pos hc (Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hab)) _)
    linarith
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, hphase a b, ENNReal.ofReal_mul hc.le,
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]

/-- `𝒩_{p,n}^p ≤ n 𝒩_{p,1}^p` on a finite graph, `0 < p < 2`. -/
theorem NH_rpow_lt_two_finite {W : Type} [Fintype W] [DecidableEq W] (H : WeightedGraph W)
    {p : ℝ} (hp0 : 0 < p) (hp : p < 2) (n : ℕ) (g : W → ℝ) :
    H.NH p n g ^ p ≤ n * H.NH p 1 g ^ p := by
  obtain ⟨c, hc, hphase⟩ := phase_lintegral hp0 hp
  have hmeas : ∀ x y, Measurable fun t : ℝ => ENNReal.ofReal
      (((Real.cos (t * g x) - Real.cos (t * g y)) ^ 2 +
        (Real.sin (t * g x) - Real.sin (t * g y)) ^ 2) / t ^ (1 + p)) :=
    fun x y => Measurable.ennreal_ofReal (by fun_prop)
  have hrep : ∀ j : ℕ, ENNReal.ofReal c * H.NH p j g ^ p =
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal ((t ^ (1 + p))⁻¹) *
        (H.NH 2 j (fun x => Real.cos (t * g x)) ^ (2 : ℝ) +
          H.NH 2 j (fun x => Real.sin (t * g x)) ^ (2 : ℝ)) := by
    intro j
    rw [H.NH_rpow_eq hp0]
    simp_rw [H.NH_rpow_eq (by norm_num : (0 : ℝ) < 2), tsum_fintype]
    have hinner : ∀ t : ℝ, ENNReal.ofReal ((t ^ (1 + p))⁻¹) *
        (∑ x, ∑ y, ENNReal.ofReal |Real.cos (t * g x) - Real.cos (t * g y)| ^ (2 : ℝ) *
            (H.heatK j x y * (H.m x : ℝ≥0∞) * (H.m y : ℝ≥0∞)) +
          ∑ x, ∑ y, ENNReal.ofReal |Real.sin (t * g x) - Real.sin (t * g y)| ^ (2 : ℝ) *
            (H.heatK j x y * (H.m x : ℝ≥0∞) * (H.m y : ℝ≥0∞))) =
        ∑ x, ∑ y, ENNReal.ofReal (((Real.cos (t * g x) - Real.cos (t * g y)) ^ 2 +
          (Real.sin (t * g x) - Real.sin (t * g y)) ^ 2) / t ^ (1 + p)) *
            (H.heatK j x y * (H.m x : ℝ≥0∞) * (H.m y : ℝ≥0∞)) := by
      intro t
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num), Real.rpow_two, Real.rpow_two,
        sq_abs, sq_abs, div_eq_mul_inv, ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_add (by positivity) (by positivity)]
      ring
    calc ENNReal.ofReal c * ∑ x, ∑ y, ENNReal.ofReal |g x - g y| ^ p *
          (H.heatK j x y * (H.m x : ℝ≥0∞) * (H.m y : ℝ≥0∞))
        = ∑ x, ∑ y, (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal
            (((Real.cos (t * g x) - Real.cos (t * g y)) ^ 2 +
              (Real.sin (t * g x) - Real.sin (t * g y)) ^ 2) / t ^ (1 + p))) *
            (H.heatK j x y * (H.m x : ℝ≥0∞) * (H.m y : ℝ≥0∞)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [hphase (g x) (g y)]
          ring
      _ = ∫⁻ t in Set.Ioi (0 : ℝ), ∑ x, ∑ y, ENNReal.ofReal
            (((Real.cos (t * g x) - Real.cos (t * g y)) ^ 2 +
              (Real.sin (t * g x) - Real.sin (t * g y)) ^ 2) / t ^ (1 + p)) *
            (H.heatK j x y * (H.m x : ℝ≥0∞) * (H.m y : ℝ≥0∞)) := by
          rw [lintegral_finsetSum' _ (fun x _ =>
            (Finset.measurable_sum _ fun y _ => (hmeas x y).mul_const _).aemeasurable)]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [lintegral_finsetSum' _ (fun y _ => ((hmeas x y).mul_const _).aemeasurable)]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [lintegral_mul_const _ (hmeas x y)]
      _ = _ := lintegral_congr fun t => (hinner t).symm
  have h0 : ENNReal.ofReal c ≠ 0 := by simpa using hc
  rw [← ENNReal.mul_le_mul_iff_right h0 ENNReal.ofReal_ne_top, hrep n, mul_left_comm, hrep 1,
    ← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top n)]
  apply lintegral_mono
  intro t
  have hcn := H.NH_two_sq_le n (fun x => Real.cos (t * g x))
  have hsn := H.NH_two_sq_le n (fun x => Real.sin (t * g x))
  calc ENNReal.ofReal ((t ^ (1 + p))⁻¹) * (H.NH 2 n (fun x => Real.cos (t * g x)) ^ (2 : ℝ) +
        H.NH 2 n (fun x => Real.sin (t * g x)) ^ (2 : ℝ))
      ≤ ENNReal.ofReal ((t ^ (1 + p))⁻¹) *
          (n * H.NH 2 1 (fun x => Real.cos (t * g x)) ^ (2 : ℝ) +
            n * H.NH 2 1 (fun x => Real.sin (t * g x)) ^ (2 : ℝ)) := by gcongr
    _ = n * (ENNReal.ofReal ((t ^ (1 + p))⁻¹) *
          (H.NH 2 1 (fun x => Real.cos (t * g x)) ^ (2 : ℝ) +
            H.NH 2 1 (fun x => Real.sin (t * g x)) ^ (2 : ℝ))) := by ring

/-- Lazy version of `NH_rpow_lt_two_finite`: `s 𝒩_{p,r}^p ≤ r 𝒩_{p,s}^p` for `s ≤ r`. -/
theorem NH_rpow_lt_two_finite_lazy {W : Type} [Fintype W] [DecidableEq W] (H : WeightedGraph W)
    (hlazy : ∀ x, (1 / 2 : ℝ≥0) ≤ H.trans x x) {p : ℝ} (hp0 : 0 < p) (hp : p < 2) {s r : ℕ}
    (hsr : s ≤ r) (g : W → ℝ) :
    (s : ℝ≥0∞) * H.NH p r g ^ p ≤ r * H.NH p s g ^ p := by
  obtain ⟨c, hc, hphase⟩ := phase_lintegral hp0 hp
  have hmeas : ∀ x y, Measurable fun t : ℝ => ENNReal.ofReal
      (((Real.cos (t * g x) - Real.cos (t * g y)) ^ 2 +
        (Real.sin (t * g x) - Real.sin (t * g y)) ^ 2) / t ^ (1 + p)) :=
    fun x y => Measurable.ennreal_ofReal (by fun_prop)
  have hrep : ∀ j : ℕ, ENNReal.ofReal c * H.NH p j g ^ p =
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal ((t ^ (1 + p))⁻¹) *
        (H.NH 2 j (fun x => Real.cos (t * g x)) ^ (2 : ℝ) +
          H.NH 2 j (fun x => Real.sin (t * g x)) ^ (2 : ℝ)) := by
    intro j
    rw [H.NH_rpow_eq hp0]
    simp_rw [H.NH_rpow_eq (by norm_num : (0 : ℝ) < 2), tsum_fintype]
    have hinner : ∀ t : ℝ, ENNReal.ofReal ((t ^ (1 + p))⁻¹) *
        (∑ x, ∑ y, ENNReal.ofReal |Real.cos (t * g x) - Real.cos (t * g y)| ^ (2 : ℝ) *
            (H.heatK j x y * (H.m x : ℝ≥0∞) * (H.m y : ℝ≥0∞)) +
          ∑ x, ∑ y, ENNReal.ofReal |Real.sin (t * g x) - Real.sin (t * g y)| ^ (2 : ℝ) *
            (H.heatK j x y * (H.m x : ℝ≥0∞) * (H.m y : ℝ≥0∞))) =
        ∑ x, ∑ y, ENNReal.ofReal (((Real.cos (t * g x) - Real.cos (t * g y)) ^ 2 +
          (Real.sin (t * g x) - Real.sin (t * g y)) ^ 2) / t ^ (1 + p)) *
            (H.heatK j x y * (H.m x : ℝ≥0∞) * (H.m y : ℝ≥0∞)) := by
      intro t
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num), Real.rpow_two, Real.rpow_two,
        sq_abs, sq_abs, div_eq_mul_inv, ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_add (by positivity) (by positivity)]
      ring
    calc ENNReal.ofReal c * ∑ x, ∑ y, ENNReal.ofReal |g x - g y| ^ p *
          (H.heatK j x y * (H.m x : ℝ≥0∞) * (H.m y : ℝ≥0∞))
        = ∑ x, ∑ y, (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal
            (((Real.cos (t * g x) - Real.cos (t * g y)) ^ 2 +
              (Real.sin (t * g x) - Real.sin (t * g y)) ^ 2) / t ^ (1 + p))) *
            (H.heatK j x y * (H.m x : ℝ≥0∞) * (H.m y : ℝ≥0∞)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [hphase (g x) (g y)]
          ring
      _ = ∫⁻ t in Set.Ioi (0 : ℝ), ∑ x, ∑ y, ENNReal.ofReal
            (((Real.cos (t * g x) - Real.cos (t * g y)) ^ 2 +
              (Real.sin (t * g x) - Real.sin (t * g y)) ^ 2) / t ^ (1 + p)) *
            (H.heatK j x y * (H.m x : ℝ≥0∞) * (H.m y : ℝ≥0∞)) := by
          rw [lintegral_finsetSum' _ (fun x _ =>
            (Finset.measurable_sum _ fun y _ => (hmeas x y).mul_const _).aemeasurable)]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [lintegral_finsetSum' _ (fun y _ => ((hmeas x y).mul_const _).aemeasurable)]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [lintegral_mul_const _ (hmeas x y)]
      _ = _ := lintegral_congr fun t => (hinner t).symm
  have h0 : ENNReal.ofReal c ≠ 0 := by simpa using hc
  have hA : ∀ (a j : ℕ), ENNReal.ofReal c * ((a : ℝ≥0∞) * H.NH p j g ^ p) =
      ∫⁻ t in Set.Ioi (0 : ℝ), (a : ℝ≥0∞) * (ENNReal.ofReal ((t ^ (1 + p))⁻¹) *
        (H.NH 2 j (fun x => Real.cos (t * g x)) ^ (2 : ℝ) +
          H.NH 2 j (fun x => Real.sin (t * g x)) ^ (2 : ℝ))) := by
    intro a j
    rw [mul_left_comm (ENNReal.ofReal c), hrep j,
      lintegral_const_mul' _ _ (ENNReal.natCast_ne_top a)]
  rw [← ENNReal.mul_le_mul_iff_right h0 ENNReal.ofReal_ne_top, hA s r, hA r s]
  apply lintegral_mono
  intro t
  have hcn := H.NH_two_sq_lazy hlazy (fun x => Real.cos (t * g x)) hsr
  have hsn := H.NH_two_sq_lazy hlazy (fun x => Real.sin (t * g x)) hsr
  calc (s : ℝ≥0∞) * (ENNReal.ofReal ((t ^ (1 + p))⁻¹) *
        (H.NH 2 r (fun x => Real.cos (t * g x)) ^ (2 : ℝ) +
          H.NH 2 r (fun x => Real.sin (t * g x)) ^ (2 : ℝ)))
      = ENNReal.ofReal ((t ^ (1 + p))⁻¹) *
          ((s : ℝ≥0∞) * H.NH 2 r (fun x => Real.cos (t * g x)) ^ (2 : ℝ) +
            (s : ℝ≥0∞) * H.NH 2 r (fun x => Real.sin (t * g x)) ^ (2 : ℝ)) := by ring
    _ ≤ ENNReal.ofReal ((t ^ (1 + p))⁻¹) *
          ((r : ℝ≥0∞) * H.NH 2 s (fun x => Real.cos (t * g x)) ^ (2 : ℝ) +
            (r : ℝ≥0∞) * H.NH 2 s (fun x => Real.sin (t * g x)) ^ (2 : ℝ)) := by
        gcongr _ * (?_ + ?_)
    _ = (r : ℝ≥0∞) * (ENNReal.ofReal ((t ^ (1 + p))⁻¹) *
          (H.NH 2 s (fun x => Real.cos (t * g x)) ^ (2 : ℝ) +
            H.NH 2 s (fun x => Real.sin (t * g x)) ^ (2 : ℝ))) := by ring

/-- Proposition 4.1 for `1 ≤ p < 2` (phase identity route). -/
theorem NH_mul_rpow_lt_two {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p < 2) (n s : ℕ)
    (f : V → ℝ) (hf : MemEllp G.m p f) :
    G.NH p (n * s) f ^ p ≤ n * G.NH p s f ^ p := by
  have hp0 : 0 < p := by linarith
  have hq : 0 ≤ 1 / p := (one_div_pos.mpr hp0).le
  have hroot : ∀ x : ℝ≥0∞, (x ^ p) ^ (1 / p) = x := fun x => by
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
  have hfin : ∀ g : V → ℝ, (Function.support g).Finite →
      G.NH p (n * s) g ^ p ≤ n * G.NH p s g ^ p := by
    intro g hg
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [zero_mul, G.NH_zero hp0]
      simp [ENNReal.zero_rpow_of_pos hp0]
    obtain ⟨W, hW, hWd, G', ι, _, _, _, _, _, hNH⟩ := G.exists_finite_restriction g hg (n * s)
    have h1 := hNH p hp0 (n * s) le_rfl
    have h2 := hNH p hp0 s (Nat.le_mul_of_pos_left s hn)
    have h3 := NH_rpow_lt_two_finite (G'.powGraph s) hp0 hp2 n (g ∘ ι)
    rw [G'.powGraph_NH, G'.powGraph_NH, one_mul, h1, h2] at h3
    exact h3
  have hKtop : (n : ℝ≥0∞) ^ (1 / p) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hq (ENNReal.natCast_ne_top n)
  have key := G.NH_le_of_fin hp1 hKtop (n * s) s (fun g hg => by
    calc G.NH p (n * s) g = (G.NH p (n * s) g ^ p) ^ (1 / p) := (hroot _).symm
      _ ≤ ((n : ℝ≥0∞) * G.NH p s g ^ p) ^ (1 / p) := ENNReal.rpow_le_rpow (hfin g hg) hq
      _ = (n : ℝ≥0∞) ^ (1 / p) * G.NH p s g := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hq, hroot]) f hf
  calc G.NH p (n * s) f ^ p ≤ ((n : ℝ≥0∞) ^ (1 / p) * G.NH p s f) ^ p :=
        ENNReal.rpow_le_rpow key hp0.le
    _ = n * G.NH p s f ^ p := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
          ENNReal.rpow_one]

/-- Proposition 4.1, `eq:heat-small-p-multiples`: `𝒩_{p,ns}^p ≤ n 𝒩_{p,s}^p` for `1 ≤ p ≤ 2`. -/
theorem NH_mul_rpow_le {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (n s : ℕ)
    (f : V → ℝ) (hf : MemEllp G.m p f) :
    G.NH p (n * s) f ^ p ≤ n * G.NH p s f ^ p := by
  rcases eq_or_lt_of_le hp2 with rfl | hlt
  · exact G.NH_two_mul n s f hf
  · exact G.NH_mul_rpow_lt_two hp1 hlt n s f hf

/-- Finitely supported case of `NH_lazy_monotone`. -/
theorem NH_lazy_fin (hlazy : ∀ x, (1 / 2 : ℝ≥0) ≤ G.trans x x) {p : ℝ} (hp1 : 1 ≤ p)
    (hp2 : p ≤ 2) {s r : ℕ} (hsr : s ≤ r) (g : V → ℝ) (hg : (Function.support g).Finite) :
    (s : ℝ≥0∞) * G.NH p r g ^ p ≤ r * G.NH p s g ^ p := by
  have hp0 : 0 < p := by linarith
  obtain ⟨W, hW, hWd, G', ι, _, _, _, _, htr, hNH⟩ := G.exists_finite_restriction g hg r
  have hlazy' : ∀ w, (1 / 2 : ℝ≥0) ≤ G'.trans w w := fun w => (hlazy (ι w)).trans (htr w)
  have h1 := hNH p hp0 r le_rfl
  have h2 := hNH p hp0 s hsr
  rw [← h1, ← h2]
  rcases eq_or_lt_of_le hp2 with rfl | hlt
  · exact G'.NH_two_sq_lazy hlazy' (g ∘ ι) hsr
  · exact NH_rpow_lt_two_finite_lazy G' hlazy' hp0 hlt hsr (g ∘ ι)

/-- Lazy walks (not stated in the paper): if `π(x,x) ≥ 1/2`, then for `1 ≤ p ≤ 2` and
`1 ≤ s ≤ r`, `s^{1/p} 𝒩_{p,r}(f) ≤ r^{1/p} 𝒩_{p,s}(f)`, i.e. `r^{-1/p}𝒩_{p,r}` is nonincreasing. -/
theorem NH_lazy_monotone (hlazy : ∀ x, (1 / 2 : ℝ≥0) ≤ G.trans x x) {p : ℝ} (hp1 : 1 ≤ p)
    (hp2 : p ≤ 2) {s r : ℕ} (hs : 1 ≤ s) (hsr : s ≤ r) (f : V → ℝ) (hf : MemEllp G.m p f) :
    (s : ℝ≥0∞) ^ (1 / p) * G.NH p r f ≤ (r : ℝ≥0∞) ^ (1 / p) * G.NH p s f := by
  have hp0 : 0 < p := by linarith
  have hq : 0 ≤ 1 / p := (one_div_pos.mpr hp0).le
  have hroot : ∀ x : ℝ≥0∞, (x ^ p) ^ (1 / p) = x := fun x => by
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
  have hs0 : (s : ℝ≥0∞) ^ (1 / p) ≠ 0 :=
    (ENNReal.rpow_pos (Nat.cast_pos.mpr (by omega)) (ENNReal.natCast_ne_top s)).ne'
  have hst : (s : ℝ≥0∞) ^ (1 / p) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hq (ENNReal.natCast_ne_top s)
  have hfinroot : ∀ g : V → ℝ, (Function.support g).Finite →
      (s : ℝ≥0∞) ^ (1 / p) * G.NH p r g ≤ (r : ℝ≥0∞) ^ (1 / p) * G.NH p s g := by
    intro g hg
    have h := G.NH_lazy_fin hlazy hp1 hp2 hsr g hg
    have h' := ENNReal.rpow_le_rpow h hq
    rwa [ENNReal.mul_rpow_of_nonneg _ _ hq, ENNReal.mul_rpow_of_nonneg _ _ hq, hroot, hroot] at h'
  set K := ((s : ℝ≥0∞) ^ (1 / p))⁻¹ * (r : ℝ≥0∞) ^ (1 / p) with hK
  have hKt : K ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hs0)
    (ENNReal.rpow_ne_top_of_nonneg hq (ENNReal.natCast_ne_top r))
  have hconv : ∀ a b : ℝ≥0∞,
      (s : ℝ≥0∞) ^ (1 / p) * a ≤ (r : ℝ≥0∞) ^ (1 / p) * b ↔ a ≤ K * b := by
    intro a b
    constructor
    · intro h
      calc a = ((s : ℝ≥0∞) ^ (1 / p))⁻¹ * ((s : ℝ≥0∞) ^ (1 / p) * a) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel hs0 hst, one_mul]
        _ ≤ ((s : ℝ≥0∞) ^ (1 / p))⁻¹ * ((r : ℝ≥0∞) ^ (1 / p) * b) := by gcongr
        _ = K * b := by rw [hK, mul_assoc]
    · intro h
      calc (s : ℝ≥0∞) ^ (1 / p) * a ≤ (s : ℝ≥0∞) ^ (1 / p) * (K * b) := by gcongr
        _ = (r : ℝ≥0∞) ^ (1 / p) * b := by
            rw [hK, ← mul_assoc, ← mul_assoc, ENNReal.mul_inv_cancel hs0 hst, one_mul]
  rw [hconv]
  exact G.NH_le_of_fin hp1 hKt r s (fun g hg => (hconv _ _).mp (hfinroot g hg)) f hf

/-- Lazy walks (not stated in the paper): if `π(x,x) ≥ 1/2` then `(WM_{p,α})` holds with
constant `1` for `1 ≤ p ≤ 2` and every `α ≥ 1/p`. -/
theorem heat_weakMonotone_lazy (hlazy : ∀ x, (1 / 2 : ℝ≥0) ≤ G.trans x x) {p α : ℝ}
    (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (hα : 1 / p ≤ α) :
    WeakMonotone G.m G.heatK p α := by
  refine ⟨1, fun f hf r s hs hsr => ?_⟩
  have h := G.NH_lazy_monotone hlazy hp1 hp2 hs hsr f hf
  have hs0 : (s : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show s ≠ 0 by omega)
  have hr0 : (r : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
  have hsr' : (s : ℝ≥0∞) ^ (α - 1 / p) ≤ (r : ℝ≥0∞) ^ (α - 1 / p) :=
    ENNReal.rpow_le_rpow (by exact_mod_cast hsr) (by linarith)
  have esplit : ∀ x : ℝ≥0∞, x ≠ 0 → x ≠ ⊤ → x ^ α = x ^ (α - 1 / p) * x ^ (1 / p) :=
    fun x h0 ht => by rw [← ENNReal.rpow_add _ _ h0 ht, sub_add_cancel]
  rw [ENNReal.coe_one, one_mul]
  show (s : ℝ≥0∞) ^ α * G.NH p r f ≤ (r : ℝ≥0∞) ^ α * G.NH p s f
  rw [esplit _ hs0 (ENNReal.natCast_ne_top s), esplit _ hr0 (ENNReal.natCast_ne_top r),
    mul_assoc, mul_assoc]
  gcongr ?_ * ?_

/-- Proposition 4.1, `eq:small-p-identity`: `‖f‖_{p,α} = ‖∇_p f‖_p` for `1 ≤ p ≤ 2`, `α ≥ 1/p`. -/
theorem besov_eq_gradNorm {p α : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (hα : 1 / p ≤ α)
    (f : V → ℝ) (hf : MemEllp G.m p f) :
    besov G.m G.heatK p α f = G.gradNorm p f := by
  have hp0 : 0 < p := by linarith
  have hq : 0 ≤ 1 / p := (one_div_pos.mpr hp0).le
  have hα0 : 0 ≤ α := hq.trans hα
  rw [← G.NH_one hp0 f]
  unfold besov
  apply le_antisymm
  · refine iSup₂_le fun n hn => ?_
    have h := G.NH_mul_rpow_le hp1 hp2 n 1 f hf
    rw [mul_one] at h
    have h' : G.NH p n f ≤ (n : ℝ≥0∞) ^ (1 / p) * G.NH p 1 f := by
      calc G.NH p n f = (G.NH p n f ^ p) ^ (1 / p) := by
            rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
        _ ≤ ((n : ℝ≥0∞) * G.NH p 1 f ^ p) ^ (1 / p) := ENNReal.rpow_le_rpow h hq
        _ = _ := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hq, ← ENNReal.rpow_mul (G.NH p 1 f),
              mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
    have hn1 : (1 : ℝ≥0∞) ≤ n := by exact_mod_cast hn
    have hpow : (n : ℝ≥0∞) ^ (1 / p) ≤ (n : ℝ≥0∞) ^ α :=
      ENNReal.rpow_le_rpow_of_exponent_le hn1 hα
    have hpos : (n : ℝ≥0∞) ^ α ≠ 0 :=
      (ENNReal.rpow_pos (lt_of_lt_of_le zero_lt_one hn1) (ENNReal.natCast_ne_top n)).ne'
    have hfin : (n : ℝ≥0∞) ^ α ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hα0 (ENNReal.natCast_ne_top n)
    calc ((n : ℝ≥0∞) ^ α)⁻¹ * Nfun G.m G.heatK p n f
        ≤ ((n : ℝ≥0∞) ^ α)⁻¹ * ((n : ℝ≥0∞) ^ α * G.NH p 1 f) :=
          mul_le_mul_of_nonneg_left (h'.trans (mul_le_mul_of_nonneg_right hpow zero_le)) zero_le
      _ = G.NH p 1 f := by rw [← mul_assoc, ENNReal.inv_mul_cancel hpos hfin, one_mul]
  · calc G.NH p 1 f = (((1 : ℕ) : ℝ≥0∞) ^ α)⁻¹ * Nfun G.m G.heatK p 1 f := by simp [NH]
      _ ≤ _ := le_iSup₂ (f := fun (n : ℕ) (_ : 1 ≤ n) =>
            ((n : ℝ≥0∞) ^ α)⁻¹ * Nfun G.m G.heatK p n f) 1 le_rfl

/-- Lemma 4.3 for finitely supported `f`. -/
theorem NH_mul_le_sqrt_fin {p : ℝ} (hp : 2 < p) (f : V → ℝ)
    (hf : (Function.support f).Finite) (n s : ℕ) :
    G.NH p (n * s) f ≤
      ENNReal.ofReal (16 * Real.sqrt p) * ENNReal.ofReal (Real.sqrt n) * G.NH p s f := by
  have hp0 : 0 < p := by linarith
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [zero_mul, G.NH_zero hp0]
    exact zero_le
  obtain ⟨W, hW, hWd, G', ι, _, _, _, _, _, hNH⟩ := G.exists_finite_restriction f hf (n * s)
  have h1 := hNH p hp0 (n * s) le_rfl
  have h2 := hNH p hp0 s (Nat.le_mul_of_pos_left s hn)
  have h3 := npssBound_real hp W (G'.powGraph s) (f ∘ ι) n
  rw [G'.powGraph_NH, G'.powGraph_NH, one_mul, h1, h2] at h3
  calc G.NH p (n * s) f ≤ ENNReal.ofReal (16 * Real.sqrt (p * n)) * G.NH p s f := h3
    _ = _ := by
        rw [Real.sqrt_mul hp0.le, ← mul_assoc, ENNReal.ofReal_mul (by positivity)]

/-- The multiples estimate for `p > 2` with its graph-independent constant. -/
private theorem NH_mul_le_sqrt_bound {p : ℝ} (hp : 2 < p)
    (f : V → ℝ) (hf : MemEllp G.m p f) (n s : ℕ) :
    G.NH p (n * s) f ≤
      ENNReal.ofReal (16 * Real.sqrt p) * ENNReal.ofReal (Real.sqrt n) * G.NH p s f := by
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  set K : ℝ≥0∞ := ENNReal.ofReal (16 * Real.sqrt p) * ENNReal.ofReal (Real.sqrt n) with hK
  have hKtop : K ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hsplit : ∀ (j : ℕ) (u v : V → ℝ),
      G.NH p j u ≤ G.NH p j v + 2 * ellpNorm G.m p (u - v) := by
    intro j u v
    calc G.NH p j u = G.NH p j (v + (u - v)) := by
          congr 1
          ext x
          simp
      _ ≤ G.NH p j v + G.NH p j (u - v) := G.NH_add_fun_le hp1 j v (u - v)
      _ ≤ _ := add_le_add le_rfl (G.NH_le_two_ellpNorm hp1 j (u - v))
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  have hctop : 2 * K + 2 ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by norm_num) hKtop, by norm_num⟩
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ≥0∞, δ = (ε : ℝ≥0∞) / (2 * K + 2) := ⟨_, rfl⟩
  have hδ : 0 < δ := by
    rw [hδdef]
    exact ENNReal.div_pos (by exact_mod_cast hε.ne') hctop
  obtain ⟨g, hg, hfg, hgf⟩ := exists_fin_approx hp0 hf hδ
  have h1 := hsplit (n * s) f g
  have h2 := G.NH_mul_le_sqrt_fin hp g hg n s
  have h3 := hsplit s g f
  have h2δ : ∀ u v : V → ℝ, ellpNorm G.m p (u - v) ≤ δ → 2 * ellpNorm G.m p (u - v) ≤ 2 * δ :=
    fun u v h => mul_le_mul_of_nonneg_left h zero_le
  calc G.NH p (n * s) f ≤ G.NH p (n * s) g + 2 * δ := h1.trans (add_le_add le_rfl (h2δ f g hfg))
    _ ≤ K * G.NH p s g + 2 * δ := add_le_add h2 le_rfl
    _ ≤ K * (G.NH p s f + 2 * δ) + 2 * δ :=
        add_le_add (mul_le_mul_of_nonneg_left (h3.trans (add_le_add le_rfl (h2δ g f hgf)))
          zero_le) le_rfl
    _ = K * G.NH p s f + (2 * K + 2) * δ := by ring
    _ ≤ K * G.NH p s f + ε := by
        rw [hδdef]
        exact add_le_add le_rfl ENNReal.mul_div_le

/-- Lemma 4.3: `𝒩_{p,ns} ≤ A_p √n 𝒩_{p,s}` for `p > 2`. -/
theorem NH_mul_le_sqrt {p : ℝ} (hp : 2 < p) :
    ∃ A : ℝ≥0, ∀ f : V → ℝ, MemEllp G.m p f → ∀ n s : ℕ, 1 ≤ s →
      G.NH p (n * s) f ≤ A * ENNReal.ofReal (Real.sqrt n) * G.NH p s f :=
  ⟨(16 * Real.sqrt p).toNNReal, fun f hf n s _ => G.NH_mul_le_sqrt_bound hp f hf n s⟩

/-- The multiples estimate and `(LB)` give a two-scale estimate with an explicit constant. -/
private theorem weakMonotone_bound_of_multiples {p α : ℝ} (hp : 1 ≤ p) (hα : 0 ≤ α) {ε K : ℝ≥0}
    (hLB : G.DiagLB ε)
    (hK : ∀ f : V → ℝ, MemEllp G.m p f → ∀ n s : ℕ, 1 ≤ s →
      G.NH p (n * s) f ≤ K * (n : ℝ≥0∞) ^ α * G.NH p s f)
    (f : V → ℝ) (hf : MemEllp G.m p f) (r s : ℕ) (hs : 1 ≤ s) (hsr : s ≤ r) :
    (s : ℝ≥0∞) ^ α * G.NH p r f ≤
      (((ε ^ (1 / p : ℝ))⁻¹ * (2 * K * 2 ^ α) : ℝ≥0) : ℝ≥0∞) *
        (r : ℝ≥0∞) ^ α * G.NH p s f := by
  have hp0 : 0 < p := by linarith
  set c0 : ℝ≥0 := ε ^ (1 / p) with hc0
  have hc0pos : c0 ≠ 0 := by
    rw [hc0]
    exact (NNReal.rpow_pos hLB.1).ne'
  have hc0e : (c0 : ℝ≥0∞) = (ε : ℝ≥0∞) ^ (1 / p) := by
    rw [hc0, ENNReal.coe_rpow_of_nonneg _ (one_div_pos.mpr hp0).le]
  have hc0inv : ((c0⁻¹ : ℝ≥0) : ℝ≥0∞) * c0 = 1 := by
    rw [ENNReal.coe_inv hc0pos]
    exact ENNReal.inv_mul_cancel (by exact_mod_cast hc0pos) ENNReal.coe_ne_top
  have hs0 : 0 < s := hs
  have hdm := Nat.div_add_mod' (r + s - 1) s
  have hml := Nat.mod_lt (r + s - 1) hs0
  generalize (r + s - 1) % s = md at hdm hml
  set n := (r + s - 1) / s with hn
  set q := n * s with hq
  have h1 : r ≤ q := by omega
  have h2 : q ≤ 2 * r := by omega
  have hr1 : 1 ≤ r := le_trans hs hsr
  have step1 : (c0 : ℝ≥0∞) * G.NH p r f ≤ 2 * G.NH p q f := by
    rw [hc0e]
    exact G.NH_le_of_le hp hLB hr1 h1 f
  have step2 : G.NH p q f ≤ K * (n : ℝ≥0∞) ^ α * G.NH p s f := hK f hf n s hs
  have step3 : (s : ℝ≥0∞) ^ α * (n : ℝ≥0∞) ^ α ≤ 2 ^ α * (r : ℝ≥0∞) ^ α := by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hα, ← ENNReal.mul_rpow_of_nonneg _ _ hα]
    apply ENNReal.rpow_le_rpow _ hα
    have : s * n ≤ 2 * r := by rw [mul_comm]; exact h2
    exact_mod_cast this
  calc (s : ℝ≥0∞) ^ α * G.NH p r f
      = (((c0⁻¹ : ℝ≥0) : ℝ≥0∞) * c0) * ((s : ℝ≥0∞) ^ α * G.NH p r f) := by
        rw [hc0inv, one_mul]
    _ = ((c0⁻¹ : ℝ≥0) : ℝ≥0∞) * ((s : ℝ≥0∞) ^ α * ((c0 : ℝ≥0∞) * G.NH p r f)) := by ring
    _ ≤ ((c0⁻¹ : ℝ≥0) : ℝ≥0∞) * ((s : ℝ≥0∞) ^ α * (2 * G.NH p q f)) := by gcongr
    _ ≤ ((c0⁻¹ : ℝ≥0) : ℝ≥0∞) * ((s : ℝ≥0∞) ^ α *
          (2 * (K * (n : ℝ≥0∞) ^ α * G.NH p s f))) := by gcongr
    _ = ((c0⁻¹ : ℝ≥0) : ℝ≥0∞) * (2 * K) * ((s : ℝ≥0∞) ^ α * (n : ℝ≥0∞) ^ α) *
          G.NH p s f := by ring
    _ ≤ ((c0⁻¹ : ℝ≥0) : ℝ≥0∞) * (2 * K) * (2 ^ α * (r : ℝ≥0∞) ^ α) * G.NH p s f := by
        gcongr
    _ = ((c0⁻¹ * (2 * K * 2 ^ α) : ℝ≥0) : ℝ≥0∞) * (r : ℝ≥0∞) ^ α * G.NH p s f := by
        rw [ENNReal.coe_mul, ENNReal.coe_mul, ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ hα]
        push_cast
        ring

/-- Two-scale weak monotonicity from a multiples estimate and `(LB)`. -/
theorem weakMonotone_of_multiples {p α : ℝ} (hp : 1 ≤ p) (hα : 0 ≤ α) {ε : ℝ≥0}
    (hLB : G.DiagLB ε)
    (hmult : ∃ K : ℝ≥0, ∀ f : V → ℝ, MemEllp G.m p f → ∀ n s : ℕ, 1 ≤ s →
      G.NH p (n * s) f ≤ K * (n : ℝ≥0∞) ^ α * G.NH p s f) :
    WeakMonotone G.m G.heatK p α := by
  obtain ⟨K, hK⟩ := hmult
  exact ⟨_, G.weakMonotone_bound_of_multiples hp hα hLB hK⟩

private theorem NH_multiples_small_bound {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2)
    (f : V → ℝ) (hf : MemEllp G.m p f) (n s : ℕ) :
    G.NH p (n * s) f ≤ (n : ℝ≥0∞) ^ (1 / p) * G.NH p s f := by
  have hp0 : 0 < p := by linarith
  have hq : 0 ≤ 1 / p := (one_div_pos.mpr hp0).le
  have h := G.NH_mul_rpow_le hp1 hp2 n s f hf
  calc G.NH p (n * s) f = (G.NH p (n * s) f ^ p) ^ (1 / p) := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
    _ ≤ ((n : ℝ≥0∞) * G.NH p s f ^ p) ^ (1 / p) := ENNReal.rpow_le_rpow h hq
    _ = (n : ℝ≥0∞) ^ (1 / p) * G.NH p s f := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hq, ← ENNReal.rpow_mul (G.NH p s f),
          mul_one_div_cancel hp0.ne', ENNReal.rpow_one]

/-- Multiples estimate for `1 ≤ p ≤ 2`, from Proposition 4.1. -/
theorem NH_multiples_small {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    ∃ K : ℝ≥0, ∀ f : V → ℝ, MemEllp G.m p f → ∀ n s : ℕ, 1 ≤ s →
      G.NH p (n * s) f ≤ K * (n : ℝ≥0∞) ^ (1 / p) * G.NH p s f :=
  ⟨1, fun f hf n s _ => by simpa using G.NH_multiples_small_bound hp1 hp2 f hf n s⟩

private theorem NH_multiples_large_bound {p : ℝ} (hp : 2 < p)
    (f : V → ℝ) (hf : MemEllp G.m p f) (n s : ℕ) :
    G.NH p (n * s) f ≤ ENNReal.ofReal (16 * Real.sqrt p) * (n : ℝ≥0∞) ^ (1 / 2 : ℝ) *
      G.NH p s f := by
  have h := G.NH_mul_le_sqrt_bound hp f hf n s
  rwa [Real.sqrt_eq_rpow (n : ℝ), ← ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg n) (by norm_num),
    ENNReal.ofReal_natCast] at h

/-- Multiples estimate for `p > 2`, from Lemma 4.3. -/
theorem NH_multiples_large {p : ℝ} (hp : 2 < p) :
    ∃ K : ℝ≥0, ∀ f : V → ℝ, MemEllp G.m p f → ∀ n s : ℕ, 1 ≤ s →
      G.NH p (n * s) f ≤ K * (n : ℝ≥0∞) ^ (1 / 2 : ℝ) * G.NH p s f :=
  ⟨(16 * Real.sqrt p).toNNReal, fun f hf n s _ => G.NH_multiples_large_bound hp f hf n s⟩

private theorem thmA_multiples_uniform {p : ℝ} (hp : 1 ≤ p) :
    ∃ K : ℝ≥0, ∀ (W : Type) [DecidableEq W] (H : WeightedGraph W)
      (f : W → ℝ), MemEllp H.m p f → ∀ n s : ℕ, 1 ≤ s →
        H.NH p (n * s) f ≤ K * (n : ℝ≥0∞) ^ (1 / min p 2) * H.NH p s f := by
  rcases le_or_gt p 2 with hp2 | hp2
  · refine ⟨1, fun W _ H f hf n s _ => ?_⟩
    simpa [min_eq_left hp2] using H.NH_multiples_small_bound hp hp2 f hf n s
  · refine ⟨(16 * Real.sqrt p).toNNReal, fun W _ H f hf n s _ => ?_⟩
    rw [min_eq_right hp2.le]
    exact H.NH_multiples_large_bound hp2 f hf n s

/-- Theorem A under `(LB)`, with one constant for all graphs at fixed `p` and `ε`. -/
theorem thmA_weakMonotone_uniform {p : ℝ} (hp : 1 ≤ p) (ε : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ (W : Type) [DecidableEq W] (H : WeightedGraph W), H.DiagLB ε →
      ∀ (f : W → ℝ), MemEllp H.m p f → ∀ r s : ℕ, 1 ≤ s → s ≤ r →
        (s : ℝ≥0∞) ^ (1 / min p 2) * H.NH p r f ≤ C * (r : ℝ≥0∞) ^ (1 / min p 2) * H.NH p s f := by
  have hp0 : 0 < p := by linarith
  have hα : 0 ≤ 1 / min p 2 := (one_div_pos.mpr (lt_min hp0 (by norm_num))).le
  obtain ⟨K, hK⟩ := thmA_multiples_uniform hp
  exact ⟨_, fun W _ H hLB => H.weakMonotone_bound_of_multiples hp hα hLB (hK W H)⟩

/-- Theorem A / Theorem 4.4, weak monotonicity under `(LB)` on a fixed graph. -/
theorem thmA_weakMonotone {p : ℝ} (hp : 1 ≤ p) {ε : ℝ≥0} (hLB : G.DiagLB ε) :
    WeakMonotone G.m G.heatK p (1 / min p 2) := by
  obtain ⟨C, hC⟩ := thmA_weakMonotone_uniform hp ε
  exact ⟨C, hC V G hLB⟩

/-- Theorem A without `(LB)`, with one constant for all graphs and all
`α ≥ 1 / min p 2` at fixed `p`. -/
theorem thmA_propP_uniform {p : ℝ} (hp : 1 ≤ p) :
    ∃ C : ℝ≥0, ∀ (W : Type) [DecidableEq W] (H : WeightedGraph W)
      (α : ℝ), 1 / min p 2 ≤ α → ∀ (f : W → ℝ), MemEllp H.m p f → ∀ r : ℕ, 1 ≤ r →
        H.NH p r f ≤ C * (r : ℝ≥0∞) ^ α * H.NH p 1 f := by
  obtain ⟨K, hK⟩ := thmA_multiples_uniform hp
  refine ⟨K, fun W _ H α hα f hf r hr => ?_⟩
  have hbase := hK W H f hf r 1 le_rfl
  rw [mul_one] at hbase
  refine hbase.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ zero_le) zero_le)
  exact ENNReal.rpow_le_rpow_of_exponent_le (by exact_mod_cast hr) hα

/-- Theorem A / Theorem 4.4, property `P(p, α)` without `(LB)` on a fixed graph. -/
theorem thmA_propP {p α : ℝ} (hp : 1 ≤ p) (hα : 1 / min p 2 ≤ α) :
    PropP G.m G.heatK p α := by
  obtain ⟨C, hC⟩ := thmA_propP_uniform hp
  exact ⟨C, hC V G α hα⟩

end Kernels
end WeightedGraph
end WeakMono
