import WeakMono.Basic.HeatMonotonicity
import WeakMono.RieszThorin

/-!
# The bridge operator

Section 4.2 of the paper: the bridge operators `T_{n,s}` and the first part of Theorem B.
-/

open scoped ENNReal NNReal
open MeasureTheory

noncomputable section

namespace WeakMono

namespace WeightedGraph

variable {V : Type} (G : WeightedGraph V)

section Kernels

variable [DecidableEq V]

/-! ### Section 4.2: the bridge operator -/

/-- `ν_j({(a,b)}) = p_j(a,b) m(a) m(b)`, `eq:nu-j`. -/
def nu (j : ℕ) (a b : V) : ℝ := (G.heatKernel j a b : ℝ) * G.m a * G.m b

/-- `T_{n,s} H(u,v) = ∑_{k<n} ∑_{a,b} p_{ks}(u,a) p_{(n-1-k)s}(v,b) H(a,b) m(a) m(b)`,
`eq:bridge-T`. -/
def bridgeT (n s : ℕ) (H : V → V → ℝ) (u v : V) : ℝ :=
  ∑ k ∈ Finset.range n, ∑' a, ∑' b,
    (G.heatKernel (k * s) u a : ℝ) * G.heatKernel ((n - 1 - k) * s) v b *
      H a b * G.m a * G.m b

theorem nu_eq (j : ℕ) (a b : V) : G.nu j a b = (G.transN j a b : ℝ) * G.m a := by
  have e : (G.heatKernel j a b : ℝ) * G.m b = G.transN j a b := by
    exact_mod_cast G.heatKernel_mul_m j a b
  simp only [nu]
  calc (G.heatKernel j a b : ℝ) * G.m a * G.m b = ((G.heatKernel j a b : ℝ) * G.m b) * G.m a := by
        ring
    _ = _ := by rw [e]

/-- `T_{n,s}` as a finite sum. -/
theorem bridgeT_eq_sum (n s : ℕ) (H : V → V → ℝ) (u v : V) :
    G.bridgeT n s H u v = ∑ k ∈ Finset.range n, ∑ a ∈ G.reach (k * s) u,
      ∑ b ∈ G.reach ((n - 1 - k) * s) v,
        (G.transN (k * s) u a : ℝ) * G.transN ((n - 1 - k) * s) v b * H a b := by
  unfold bridgeT
  refine Finset.sum_congr rfl fun k _ => ?_
  have e : ∀ i x y, (G.heatKernel i x y : ℝ) * G.m y = G.transN i x y := fun i x y => by
    exact_mod_cast G.heatKernel_mul_m i x y
  have e2 : ∀ a b, (G.heatKernel (k * s) u a : ℝ) * G.heatKernel ((n - 1 - k) * s) v b * H a b *
      G.m a * G.m b = (G.transN (k * s) u a : ℝ) * G.transN ((n - 1 - k) * s) v b * H a b := by
    intro a b
    rw [← e (k * s) u a, ← e ((n - 1 - k) * s) v b]
    ring
  simp_rw [e2]
  rw [tsum_eq_sum (s := G.reach (k * s) u) ?_]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [tsum_eq_sum (s := G.reach ((n - 1 - k) * s) v) ?_]
    intro b hb
    rw [G.transN_eq_zero_of_not_mem_reach _ _ _ hb]
    simp
  · intro a ha
    simp [G.transN_eq_zero_of_not_mem_reach _ _ _ ha]

theorem bridgeT_eq_sum_of_subset (n s : ℕ) (H : V → V → ℝ) (u v : V) (Ω : Finset V)
    (hu : ∀ k < n, G.reach (k * s) u ⊆ Ω) (hv : ∀ k < n, G.reach ((n - 1 - k) * s) v ⊆ Ω) :
    G.bridgeT n s H u v = ∑ k ∈ Finset.range n, ∑ a ∈ Ω, ∑ b ∈ Ω,
      (G.transN (k * s) u a : ℝ) * G.transN ((n - 1 - k) * s) v b * H a b := by
  rw [bridgeT_eq_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_range.mp hk
  rw [Finset.sum_subset (hu k hk') ?_]
  · refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_subset (hv k hk') ?_
    intro b _ hb
    rw [G.transN_eq_zero_of_not_mem_reach _ _ _ hb]
    simp
  · intro a _ ha
    apply Finset.sum_eq_zero
    intro b _
    rw [G.transN_eq_zero_of_not_mem_reach _ _ _ ha]
    simp

/-- Lemma 4.9, for finitely supported `f`
(both sides are then finite sums; the `ℓ^p` case follows by density). -/
theorem bridge_identity (n s : ℕ) (f : V → ℝ) (hf : (Function.support f).Finite)
    (H : V → V → ℝ) :
    ∑' a, ∑' b, (f a - f b) * H a b * G.nu (n * s) a b =
      ∑' u, ∑' v, (f u - f v) * G.bridgeT n s H u v * G.nu s u v := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hL : ∀ a b, (f a - f b) * H a b * G.nu (0 * s) a b = 0 := by
      intro a b
      rw [zero_mul, nu_eq]
      by_cases hab : a = b
      · subst hab
        ring
      · simp [transN, hab]
    have hR : ∀ u v, (f u - f v) * G.bridgeT 0 s H u v * G.nu s u v = 0 := by
      intro u v
      simp [bridgeT]
    simp only [hL, hR, tsum_zero]
  have hsN : s ≤ n * s := Nat.le_mul_of_pos_left s hn
  have hN2 : n * s ≤ 2 * (n * s) := Nat.le_mul_of_pos_left _ (by norm_num)
  have hs2N : s ≤ 2 * (n * s) := hsN.trans hN2
  set F : Finset V := hf.toFinset with hF
  have hFmem : ∀ x, f x ≠ 0 → x ∈ F := fun x hx => by
    rw [hF, Set.Finite.mem_toFinset]
    exact hx
  have hFz : ∀ x, x ∉ F → f x = 0 := fun x hx => by
    by_contra h
    exact hx (hFmem x h)
  set Ω : Finset V := F.biUnion (G.reachUpTo (2 * (n * s))) with hΩ
  have hΩ1 : ∀ x0 ∈ F, ∀ j ≤ 2 * (n * s), ∀ y ∈ G.reach j x0, y ∈ Ω :=
    fun x0 hx0 j hj y hy => Finset.mem_biUnion.mpr ⟨x0, hx0, G.mem_reachUpTo hj hy⟩
  have hFΩ : ∀ x ∈ F, x ∈ Ω := fun x hx => hΩ1 x hx 0 (Nat.zero_le _) x (by simp [reach])
  have hΩ2 : ∀ x0 ∈ F, ∀ i j, i + j ≤ 2 * (n * s) → ∀ y ∈ G.reach i x0, ∀ z ∈ G.reach j y,
      z ∈ Ω :=
    fun x0 hx0 i j hij y hy z hz => hΩ1 x0 hx0 (i + j) hij z (G.mem_reach_add i j x0 y z hy hz)
  -- terms vanish off `Ω × Ω`
  have hzero : ∀ j ≤ 2 * (n * s), ∀ a b, (a ∉ Ω ∨ b ∉ Ω) →
      (f a - f b) * (G.transN j a b : ℝ) = 0 := by
    intro j hj a b hab
    by_cases ht : G.transN j a b = 0
    · simp [ht]
    by_cases hfa : f a = 0
    · by_cases hfb : f b = 0
      · simp [hfa, hfb]
      · exfalso
        have hbF := hFmem b hfb
        have haΩ := hΩ1 b hbF j hj a (G.mem_reach_symm ht)
        rcases hab with h | h
        · exact h haΩ
        · exact h (hFΩ b hbF)
    · exfalso
      have haF := hFmem a hfa
      have hbΩ := hΩ1 a haF j hj b (G.transN_ne_zero_mem ht)
      rcases hab with h | h
      · exact h (hFΩ a haF)
      · exact h hbΩ
  -- left-hand side as a finite sum
  have hL : ∑' a, ∑' b, (f a - f b) * H a b * G.nu (n * s) a b =
      ∑ a ∈ Ω, ∑ b ∈ Ω, (f a - f b) * H a b * ((G.transN (n * s) a b : ℝ) * G.m a) := by
    have hz : ∀ a b, (a ∉ Ω ∨ b ∉ Ω) →
        (f a - f b) * H a b * ((G.transN (n * s) a b : ℝ) * G.m a) = 0 := by
      intro a b hab
      have h0 := hzero (n * s) hN2 a b hab
      calc _ = ((f a - f b) * (G.transN (n * s) a b : ℝ)) * (H a b * G.m a) := by ring
        _ = 0 := by rw [h0, zero_mul]
    simp_rw [nu_eq]
    rw [tsum_eq_sum (s := Ω)
      (fun a ha => (tsum_congr fun b => hz a b (Or.inl ha)).trans tsum_zero)]
    exact Finset.sum_congr rfl fun a _ => tsum_eq_sum (s := Ω) (fun b hb => hz a b (Or.inr hb))
  -- `T_{n,s}` on relevant pairs
  obtain ⟨TΩ, hTΩ⟩ : ∃ T : V → V → ℝ, ∀ u v, T u v = ∑ k ∈ Finset.range n, ∑ a ∈ Ω, ∑ b ∈ Ω,
      (G.transN (k * s) u a : ℝ) * G.transN ((n - 1 - k) * s) v b * H a b := ⟨_, fun _ _ => rfl⟩
  have hT : ∀ u v, (f u - f v) * G.bridgeT n s H u v * G.nu s u v =
      (f u - f v) * TΩ u v * ((G.transN s u v : ℝ) * G.m u) := by
    intro u v
    rw [nu_eq]
    by_cases h : (f u - f v) * (G.transN s u v : ℝ) = 0
    · calc (f u - f v) * G.bridgeT n s H u v * ((G.transN s u v : ℝ) * G.m u)
          = ((f u - f v) * (G.transN s u v : ℝ)) * (G.bridgeT n s H u v * G.m u) := by ring
        _ = ((f u - f v) * (G.transN s u v : ℝ)) * (TΩ u v * G.m u) := by rw [h, zero_mul, zero_mul]
        _ = _ := by ring
    have ht : G.transN s u v ≠ 0 := fun h0 => h (by simp [h0])
    have key : ∃ x0 ∈ F, ∃ iu ≤ s, ∃ iv ≤ s, u ∈ G.reach iu x0 ∧ v ∈ G.reach iv x0 := by
      by_cases hfu : f u = 0
      · have hfv : f v ≠ 0 := fun h0 => h (by simp [hfu, h0])
        exact ⟨v, hFmem v hfv, s, le_rfl, 0, Nat.zero_le _, G.mem_reach_symm ht, by simp [reach]⟩
      · exact ⟨u, hFmem u hfu, 0, Nat.zero_le _, s, le_rfl, by simp [reach],
          G.transN_ne_zero_mem ht⟩
    obtain ⟨x0, hx0, iu, hiu, iv, hiv, hu, hv⟩ := key
    rw [G.bridgeT_eq_sum_of_subset n s H u v Ω ?_ ?_, hTΩ]
    · intro k hk z hz
      refine hΩ2 x0 hx0 iu (k * s) ?_ u hu z hz
      calc iu + k * s ≤ s + k * s := Nat.add_le_add_right hiu _
        _ = (k + 1) * s := by ring
        _ ≤ n * s := Nat.mul_le_mul_right s (by omega)
        _ ≤ 2 * (n * s) := hN2
    · intro k hk z hz
      refine hΩ2 x0 hx0 iv ((n - 1 - k) * s) ?_ v hv z hz
      calc iv + (n - 1 - k) * s ≤ s + (n - 1 - k) * s := Nat.add_le_add_right hiv _
        _ = (n - 1 - k + 1) * s := by ring
        _ ≤ n * s := Nat.mul_le_mul_right s (by omega)
        _ ≤ 2 * (n * s) := hN2
  have hR : ∑' u, ∑' v, (f u - f v) * G.bridgeT n s H u v * G.nu s u v =
      ∑ u ∈ Ω, ∑ v ∈ Ω, (f u - f v) * TΩ u v * ((G.transN s u v : ℝ) * G.m u) := by
    have hz : ∀ u v, (u ∉ Ω ∨ v ∉ Ω) →
        (f u - f v) * TΩ u v * ((G.transN s u v : ℝ) * G.m u) = 0 := by
      intro u v huv
      have h0 := hzero s hs2N u v huv
      calc _ = ((f u - f v) * (G.transN s u v : ℝ)) * (TΩ u v * G.m u) := by ring
        _ = 0 := by rw [h0, zero_mul]
    simp_rw [hT]
    rw [tsum_eq_sum (s := Ω)
      (fun u hu => (tsum_congr fun v => hz u v (Or.inl hu)).trans tsum_zero)]
    exact Finset.sum_congr rfl fun u _ => tsum_eq_sum (s := Ω) (fun v hv => hz u v (Or.inr hv))
  -- telescoping
  obtain ⟨A, hA⟩ : ∃ A : ℕ → V → V → ℝ, ∀ k a b, A k a b =
      ∑ z ∈ F, f z * G.transN (k * s) a z * G.transN ((n - k) * s) z b := ⟨_, fun _ _ _ => rfl⟩
  have hFsub : F ⊆ Ω := fun z hz => hFΩ z hz
  have hInner : ∀ k < n, ∀ a b, ∑ u ∈ Ω, ∑ v ∈ Ω, (f u - f v) *
      ((G.transN (k * s) u a : ℝ) * G.transN ((n - 1 - k) * s) v b) *
        ((G.transN s u v : ℝ) * G.m u) = G.m a * (A k a b - A (k + 1) a b) := by
    intro k hk a b
    have e1 : s + (n - 1 - k) * s = (n - k) * s := by
      rw [show n - k = (n - 1 - k) + 1 by omega]
      ring
    have e2 : k * s + s = (k + 1) * s := by ring
    have e3 : (n - 1 - k) * s = (n - (k + 1)) * s := by
      rw [show n - 1 - k = n - (k + 1) by omega]
    have P1 : ∑ u ∈ Ω, ∑ v ∈ Ω, f u * ((G.transN (k * s) u a : ℝ) *
        G.transN ((n - 1 - k) * s) v b) * ((G.transN s u v : ℝ) * G.m u) = G.m a * A k a b := by
      have step : ∀ u ∈ Ω, ∑ v ∈ Ω, f u * ((G.transN (k * s) u a : ℝ) *
          G.transN ((n - 1 - k) * s) v b) * ((G.transN s u v : ℝ) * G.m u) =
          G.m a * (f u * G.transN (k * s) a u * G.transN ((n - k) * s) u b) := by
        intro u _
        by_cases hfu : f u = 0
        · simp [hfu]
        have hu := hFmem u hfu
        have hck := G.sum_eq_transN_add s ((n - 1 - k) * s) u b Ω (fun v hv => by
          by_cases ht : G.transN s u v = 0
          · simp [ht]
          · exact absurd (hΩ1 u hu s hs2N v (G.transN_ne_zero_mem ht)) hv)
        rw [e1] at hck
        calc ∑ v ∈ Ω, f u * ((G.transN (k * s) u a : ℝ) * G.transN ((n - 1 - k) * s) v b) *
              ((G.transN s u v : ℝ) * G.m u)
            = f u * G.transN (k * s) u a * G.m u *
                ∑ v ∈ Ω, (G.transN s u v : ℝ) * G.transN ((n - 1 - k) * s) v b := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun v _ => by ring
          _ = f u * ((G.m u : ℝ) * G.transN (k * s) u a) * G.transN ((n - k) * s) u b := by
              rw [hck]
              ring
          _ = _ := by
              rw [G.m_mul_transN_real]
              ring
      rw [Finset.sum_congr rfl step, ← Finset.mul_sum, hA]
      congr 1
      symm
      exact Finset.sum_subset hFsub (fun z _ hz => by rw [hFz z hz]; ring)
    have P2 : ∑ u ∈ Ω, ∑ v ∈ Ω, f v * ((G.transN (k * s) u a : ℝ) *
        G.transN ((n - 1 - k) * s) v b) * ((G.transN s u v : ℝ) * G.m u) =
        G.m a * A (k + 1) a b := by
      rw [Finset.sum_comm]
      have step : ∀ v ∈ Ω, ∑ u ∈ Ω, f v * ((G.transN (k * s) u a : ℝ) *
          G.transN ((n - 1 - k) * s) v b) * ((G.transN s u v : ℝ) * G.m u) =
          G.m a * (f v * G.transN ((k + 1) * s) a v * G.transN ((n - (k + 1)) * s) v b) := by
        intro v _
        by_cases hfv : f v = 0
        · simp [hfv]
        have hv := hFmem v hfv
        have hck := G.sum_eq_transN_add (k * s) s a v Ω (fun u hu => by
          by_cases ht : G.transN s u v = 0
          · simp [ht]
          · exact absurd (hΩ1 v hv s hs2N u (G.mem_reach_symm ht)) hu)
        rw [e2] at hck
        calc ∑ u ∈ Ω, f v * ((G.transN (k * s) u a : ℝ) * G.transN ((n - 1 - k) * s) v b) *
              ((G.transN s u v : ℝ) * G.m u)
            = f v * G.transN ((n - 1 - k) * s) v b *
                ∑ u ∈ Ω, ((G.m u : ℝ) * G.transN (k * s) u a) * G.transN s u v := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun u _ => by ring
          _ = f v * G.transN ((n - 1 - k) * s) v b *
                (G.m a * ∑ u ∈ Ω, (G.transN (k * s) a u : ℝ) * G.transN s u v) := by
              congr 1
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun u _ => by rw [G.m_mul_transN_real]; ring
          _ = _ := by
              rw [hck, e3]
              ring
      rw [Finset.sum_congr rfl step, ← Finset.mul_sum, hA]
      congr 1
      symm
      exact Finset.sum_subset hFsub (fun z _ hz => by rw [hFz z hz]; ring)
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    rw [P1, P2, mul_sub]
  have hA0 : ∀ a b, A 0 a b = f a * G.transN (n * s) a b := by
    intro a b
    rw [hA]
    simp only [zero_mul, Nat.sub_zero]
    by_cases haF : a ∈ F
    · rw [Finset.sum_eq_single a]
      · simp [transN]
      · intro z _ hz
        simp [transN, Ne.symm hz]
      · intro h
        exact absurd haF h
    · rw [hFz a haF, zero_mul]
      apply Finset.sum_eq_zero
      intro z hz
      have hne : a ≠ z := fun h => haF (h ▸ hz)
      simp [transN, hne]
  have hAn : ∀ a b, A n a b = f b * G.transN (n * s) a b := by
    intro a b
    rw [hA]
    simp only [Nat.sub_self, zero_mul]
    by_cases hbF : b ∈ F
    · rw [Finset.sum_eq_single b]
      · simp [transN]
      · intro z _ hz
        simp [transN, hz]
      · intro h
        exact absurd hbF h
    · rw [hFz b hbF, zero_mul]
      apply Finset.sum_eq_zero
      intro z hz
      have hne : z ≠ b := fun h => hbF (h ▸ hz)
      simp [transN, hne]
  rw [hL, hR]
  have e5 : ∀ u v, (f u - f v) * TΩ u v * ((G.transN s u v : ℝ) * G.m u) =
      ∑ k ∈ Finset.range n, ∑ a ∈ Ω, ∑ b ∈ Ω, (f u - f v) *
        ((G.transN (k * s) u a : ℝ) * G.transN ((n - 1 - k) * s) v b * H a b) *
          ((G.transN s u v : ℝ) * G.m u) := by
    intro u v
    simp only [hTΩ, Finset.mul_sum, Finset.sum_mul]
  simp_rw [e5]
  rw [sum5_comm]
  symm
  calc _ = ∑ k ∈ Finset.range n, ∑ a ∈ Ω, ∑ b ∈ Ω, H a b * (G.m a * (A k a b - A (k + 1) a b)) := by
        refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun a _ =>
          Finset.sum_congr rfl fun b _ => ?_
        rw [← hInner k (Finset.mem_range.mp hk) a b, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ => by ring
    _ = ∑ a ∈ Ω, ∑ b ∈ Ω, H a b * G.m a * ∑ k ∈ Finset.range n, (A k a b - A (k + 1) a b) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
    _ = _ := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_range_sub', hA0, hAn]
        ring

omit [DecidableEq V] in
/-- `(wBE(κ)) ⇒ eq:edge-smoothing`: take `d(x,y) = 1`. -/
theorem WeakBEWith.edgeSmoothing {dw κ C : ℝ} (hdw : 0 < dw) (hC : G.WeakBEWith dw κ C) :
    G.EdgeSmoothingWith (κ / dw) (max C 0) := by
  intro f M hM n hn x y hxy
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x)
  have hd : G.dist x y = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hxy
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have e : ((1 : ℝ) / (n : ℝ) ^ (1 / dw)) ^ κ = (n : ℝ) ^ (-(κ / dw)) := by
    rw [Real.div_rpow zero_le_one (by positivity), Real.one_rpow, ← Real.rpow_mul hn0.le,
      Real.rpow_neg hn0.le]
    simp only [one_div]
    congr 2
    ring
  have hmin : min 1 (((G.dist x y : ℝ) / (n : ℝ) ^ (1 / dw)) ^ κ) ≤ (n : ℝ) ^ (-(κ / dw)) := by
    rw [hd, Nat.cast_one]
    exact (min_le_right _ _).trans_eq e
  have hmin0 : 0 ≤ min 1 (((G.dist x y : ℝ) / (n : ℝ) ^ (1 / dw)) ^ κ) :=
    le_min zero_le_one (by positivity)
  calc |G.Pn n f x - G.Pn n f y|
      ≤ C * min 1 (((G.dist x y : ℝ) / (n : ℝ) ^ (1 / dw)) ^ κ) * M := hC f M hM n hn x y
    _ ≤ max C 0 * min 1 (((G.dist x y : ℝ) / (n : ℝ) ^ (1 / dw)) ^ κ) * M :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left C 0) hmin0) hM0
    _ ≤ max C 0 * (n : ℝ) ^ (-(κ / dw)) * M :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmin (le_max_right C 0)) hM0

omit [DecidableEq V] in
/-- The preceding implication without displayed constants. -/
theorem WeakBE.edgeSmoothing {dw κ : ℝ} (hdw : 0 < dw) (h : G.WeakBE dw κ) :
    G.EdgeSmoothing (κ / dw) := by
  obtain ⟨C, hC⟩ := h
  exact ⟨max C 0, WeakBEWith.edgeSmoothing G hdw hC⟩

/-- `F_{k,v}(a) = ∑_b π_{n-1-k}(v,b) H(a,b)` (proof of Lemma 4.11). -/
def bridgeF (n : ℕ) (H : V → V → ℝ) (v : V) (k : ℕ) (a : V) : ℝ :=
  ∑ b ∈ G.reach (n - 1 - k) v, (G.transN (n - 1 - k) v b : ℝ) * H a b

/-- `T_{n,1}` as a finite sum. -/
theorem bridgeT_one_eq (n : ℕ) (H : V → V → ℝ) (u v : V) :
    G.bridgeT n 1 H u v = ∑ k ∈ Finset.range n, ∑ a ∈ G.reach k u,
      ∑ b ∈ G.reach (n - 1 - k) v, (G.transN k u a : ℝ) * G.transN (n - 1 - k) v b * H a b := by
  unfold bridgeT
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [mul_one]
  have e : ∀ i x y, (G.heatKernel i x y : ℝ) * G.m y = G.transN i x y := fun i x y => by
    exact_mod_cast G.heatKernel_mul_m i x y
  have e2 : ∀ a b, (G.heatKernel k u a : ℝ) * G.heatKernel (n - 1 - k) v b * H a b *
      G.m a * G.m b = (G.transN k u a : ℝ) * G.transN (n - 1 - k) v b * H a b := by
    intro a b
    rw [← e k u a, ← e (n - 1 - k) v b]
    ring
  simp_rw [e2]
  rw [tsum_eq_sum (s := G.reach k u) ?_]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [tsum_eq_sum (s := G.reach (n - 1 - k) v) ?_]
    intro b hb
    rw [G.transN_eq_zero_of_not_mem_reach _ _ _ hb]
    simp
  · intro a ha
    simp [G.transN_eq_zero_of_not_mem_reach _ _ _ ha]

/-- `T_{n,1}H(u,v) = ∑_{k<n} P^k F_{k,v}(u)`. -/
theorem bridgeT_one_eq_Pn (n : ℕ) (H : V → V → ℝ) (u v : V) :
    G.bridgeT n 1 H u v = ∑ k ∈ Finset.range n, G.Pn k (G.bridgeF n H v k) u := by
  rw [bridgeT_one_eq]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Pn_eq_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [bridgeF]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

/-- `T_{n,1}H(v,v) = 0` for antisymmetric `H`. -/
theorem bridgeT_one_self (n : ℕ) (H : V → V → ℝ) (hH : ∀ a b, H b a = -H a b) (v : V) :
    G.bridgeT n 1 H v v = 0 := by
  rw [bridgeT_one_eq]
  set S : ℕ → ℝ := fun k => ∑ a ∈ G.reach k v, ∑ b ∈ G.reach (n - 1 - k) v,
    (G.transN k v a : ℝ) * G.transN (n - 1 - k) v b * H a b with hS
  have hneg : ∀ k ∈ Finset.range n, S (n - 1 - k) = -S k := by
    intro k hk
    have hk' : n - 1 - (n - 1 - k) = k := by
      have := Finset.mem_range.mp hk
      omega
    simp only [hS, hk']
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hH]
    ring
  have key : ∑ k ∈ Finset.range n, S k = -∑ k ∈ Finset.range n, S k :=
    calc ∑ k ∈ Finset.range n, S k = ∑ k ∈ Finset.range n, S (n - 1 - k) :=
          (Finset.sum_range_reflect S n).symm
      _ = ∑ k ∈ Finset.range n, -S k := Finset.sum_congr rfl hneg
      _ = -∑ k ∈ Finset.range n, S k := Finset.sum_neg_distrib _
  show ∑ k ∈ Finset.range n, S k = 0
  linarith

/-- `L^∞` bridge bound at `s = 1` (proof of Theorem 4.13):
for antisymmetric `H` with `|H| ≤ M`, `|T_{n,1}H(u,v)| ≤ C n^{1-θ} M`
whenever `c_{uv} ≠ 0`. -/
theorem bridgeT_one_le_uniform {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (C : ℝ) :
    ∃ K : ℝ, ∀ (V : Type) [DecidableEq V] (G : WeightedGraph V), G.EdgeSmoothingWith θ C →
      ∀ n : ℕ, 1 ≤ n → ∀ (H : V → V → ℝ) (M : ℝ),
        (∀ a b, H b a = -H a b) → (∀ a b, |H a b| ≤ M) →
        ∀ u v, G.c u v ≠ 0 → |G.bridgeT n 1 H u v| ≤ K * (n : ℝ) ^ (1 - θ) * M := by
  have ha : 0 < 1 - θ := by linarith
  set C' := max C 0 with hC'
  have hC'0 : 0 ≤ C' := le_max_right _ _
  have hK0 : 0 ≤ 2 + C' / (1 - θ) := add_nonneg (by norm_num) (div_nonneg hC'0 ha.le)
  refine ⟨2 + C' / (1 - θ), ?_⟩
  intro V _ G hC n hn H M hH hM u v huv
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM u u)
  by_cases huv' : u = v
  · subst huv'
    rw [G.bridgeT_one_self n H hH, abs_zero]
    exact mul_nonneg (mul_nonneg hK0 (by positivity)) hM0
  have hadj : G.toSimpleGraph.Adj u v := ⟨huv', huv⟩
  have hFb : ∀ k a, |G.bridgeF n H v k a| ≤ M := by
    intro k a
    calc |G.bridgeF n H v k a|
        ≤ ∑ b ∈ G.reach (n - 1 - k) v, |(G.transN (n - 1 - k) v b : ℝ) * H a b| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ b ∈ G.reach (n - 1 - k) v, (G.transN (n - 1 - k) v b : ℝ) * M := by
          refine Finset.sum_le_sum fun b _ => ?_
          rw [abs_mul, abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left (hM a b) (by positivity)
      _ = M := by rw [← Finset.sum_mul, G.sum_reach_transN, one_mul]
  have hT : G.bridgeT n 1 H u v = ∑ k ∈ Finset.range n,
      (G.Pn k (G.bridgeF n H v k) u - G.Pn k (G.bridgeF n H v k) v) := by
    have h0 := G.bridgeT_one_self n H hH v
    rw [G.bridgeT_one_eq_Pn n H v v] at h0
    rw [Finset.sum_sub_distrib, h0, sub_zero, G.bridgeT_one_eq_Pn n H u v]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h0 : |G.Pn 0 (G.bridgeF (m + 1) H v 0) u - G.Pn 0 (G.bridgeF (m + 1) H v 0) v| ≤
      2 * M := by
    simp only [Pn]
    calc _ ≤ |G.bridgeF (m + 1) H v 0 u| + |G.bridgeF (m + 1) H v 0 v| :=
          abs_sub_le_abs_add_abs' _ _
      _ ≤ M + M := add_le_add (hFb 0 u) (hFb 0 v)
      _ = 2 * M := by ring
  have hk : ∀ k ∈ Finset.range m, |G.Pn (k + 1) (G.bridgeF (m + 1) H v (k + 1)) u -
      G.Pn (k + 1) (G.bridgeF (m + 1) H v (k + 1)) v| ≤ C' * ((k : ℝ) + 1) ^ (-θ) * M := by
    intro k _
    have h := hC (G.bridgeF (m + 1) H v (k + 1)) M (hFb (k + 1)) (k + 1) (by omega) u v hadj
    push_cast at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) hM0)
  rw [hT]
  exact abs_sum_le_of_bounds hθ0.le hθ1 hC'0 hM0 m
    (fun k => G.Pn k (G.bridgeF (m + 1) H v k) u - G.Pn k (G.bridgeF (m + 1) H v k) v) h0 hk

/-! ### Scale `s` versions of the bridge lemmas (for Theorem B, second part) -/

/-- `F_{k,v}(a) = ∑_b π_{(n-1-k)s}(v,b) H(a,b)`. -/
def bridgeFs (n s : ℕ) (H : V → V → ℝ) (v : V) (k : ℕ) (a : V) : ℝ :=
  ∑ b ∈ G.reach ((n - 1 - k) * s) v, (G.transN ((n - 1 - k) * s) v b : ℝ) * H a b

theorem bridgeT_eq_Pn_s (n s : ℕ) (H : V → V → ℝ) (u v : V) :
    G.bridgeT n s H u v = ∑ k ∈ Finset.range n, G.Pn (k * s) (G.bridgeFs n s H v k) u := by
  rw [bridgeT_eq_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Pn_eq_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [bridgeFs]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

theorem bridgeT_self_s (n s : ℕ) (H : V → V → ℝ) (hH : ∀ a b, H b a = -H a b) (v : V) :
    G.bridgeT n s H v v = 0 := by
  rw [bridgeT_eq_sum]
  set S : ℕ → ℝ := fun k => ∑ a ∈ G.reach (k * s) v, ∑ b ∈ G.reach ((n - 1 - k) * s) v,
    (G.transN (k * s) v a : ℝ) * G.transN ((n - 1 - k) * s) v b * H a b with hS
  have hneg : ∀ k ∈ Finset.range n, S (n - 1 - k) = -S k := by
    intro k hk
    have hk' : n - 1 - (n - 1 - k) = k := by
      have := Finset.mem_range.mp hk
      omega
    simp only [hS, hk']
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hH]
    ring
  have key : ∑ k ∈ Finset.range n, S k = -∑ k ∈ Finset.range n, S k :=
    calc ∑ k ∈ Finset.range n, S k = ∑ k ∈ Finset.range n, S (n - 1 - k) :=
          (Finset.sum_range_reflect S n).symm
      _ = ∑ k ∈ Finset.range n, -S k := Finset.sum_congr rfl hneg
      _ = -∑ k ∈ Finset.range n, S k := Finset.sum_neg_distrib _
  show ∑ k ∈ Finset.range n, S k = 0
  linarith

/-- Lemma 4.11: under (wBE(κ)), for antisymmetric `|H| ≤ M`,
`|T_{n,s}H(u,v)| ≤ C n^{1-κ/d_w} w_s(u,v) M`, `w_s(u,v) = 1 + (d(u,v)/s^{1/d_w})^κ`. -/
theorem bridgeT_wBE_le_uniform {dw κ : ℝ} (hdw : 2 ≤ dw) (hκ0 : 0 < κ) (hκ : κ < dw) (C : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (V : Type) [DecidableEq V] (G : WeightedGraph V), G.WeakBEWith dw κ C →
      ∀ n s : ℕ, 1 ≤ n → 1 ≤ s → ∀ (H : V → V → ℝ) (M : ℝ),
        (∀ a b, H b a = -H a b) → (∀ a b, |H a b| ≤ M) → ∀ u v,
          |G.bridgeT n s H u v| ≤ K * (n : ℝ) ^ (1 - κ / dw) *
            ((1 + ((G.dist u v : ℝ) / (s : ℝ) ^ (1 / dw)) ^ κ) * M) := by
  have hdw0 : 0 < dw := by linarith
  set θ := κ / dw with hθ
  have hθ0 : 0 < θ := div_pos hκ0 hdw0
  have hθ1 : θ < 1 := (div_lt_one hdw0).mpr hκ
  have ha : 0 < 1 - θ := by linarith
  set C' := max C 0 with hC'
  have hC'0 : 0 ≤ C' := le_max_right _ _
  have hK0 : 0 ≤ 2 + C' / (1 - θ) := add_nonneg (by norm_num) (div_nonneg hC'0 ha.le)
  refine ⟨2 + C' / (1 - θ), hK0, ?_⟩
  intro V _ G hC n s hn hs H M hH hM u v
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM u u)
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  set y := (G.dist u v : ℝ) / (s : ℝ) ^ (1 / dw) with hy
  have hy0 : 0 ≤ y := by positivity
  set w := 1 + y ^ κ with hw
  have hw1 : 1 ≤ w := by have : 0 ≤ y ^ κ := by positivity
                         linarith
  have hwM0 : 0 ≤ w * M := by positivity
  have hFb : ∀ k a, |G.bridgeFs n s H v k a| ≤ M := by
    intro k a
    calc |G.bridgeFs n s H v k a|
        ≤ ∑ b ∈ G.reach ((n - 1 - k) * s) v, |(G.transN ((n - 1 - k) * s) v b : ℝ) * H a b| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ b ∈ G.reach ((n - 1 - k) * s) v, (G.transN ((n - 1 - k) * s) v b : ℝ) * M := by
          refine Finset.sum_le_sum fun b _ => ?_
          rw [abs_mul, abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left (hM a b) (by positivity)
      _ = M := by rw [← Finset.sum_mul, G.sum_reach_transN, one_mul]
  have hT : G.bridgeT n s H u v = ∑ k ∈ Finset.range n,
      (G.Pn (k * s) (G.bridgeFs n s H v k) u - G.Pn (k * s) (G.bridgeFs n s H v k) v) := by
    have h0 := G.bridgeT_self_s n s H hH v
    rw [G.bridgeT_eq_Pn_s n s H v v] at h0
    rw [Finset.sum_sub_distrib, h0, sub_zero, G.bridgeT_eq_Pn_s n s H u v]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h0 : |G.Pn (0 * s) (G.bridgeFs (m + 1) s H v 0) u -
      G.Pn (0 * s) (G.bridgeFs (m + 1) s H v 0) v| ≤ 2 * (w * M) := by
    simp only [zero_mul, Pn]
    calc _ ≤ |G.bridgeFs (m + 1) s H v 0 u| + |G.bridgeFs (m + 1) s H v 0 v| :=
          abs_sub_le_abs_add_abs' _ _
      _ ≤ M + M := add_le_add (hFb 0 u) (hFb 0 v)
      _ ≤ 2 * (w * M) := by nlinarith
  have hk : ∀ k ∈ Finset.range m, |G.Pn ((k + 1) * s) (G.bridgeFs (m + 1) s H v (k + 1)) u -
      G.Pn ((k + 1) * s) (G.bridgeFs (m + 1) s H v (k + 1)) v| ≤
        C' * ((k : ℝ) + 1) ^ (-θ) * (w * M) := by
    intro k _
    have hks : 1 ≤ (k + 1) * s := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have h := hC (G.bridgeFs (m + 1) s H v (k + 1)) M (hFb (k + 1)) ((k + 1) * s) hks u v
    refine h.trans ?_
    have hk0 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hmin : min 1 (((G.dist u v : ℝ) / (((k + 1) * s : ℕ) : ℝ) ^ (1 / dw)) ^ κ) ≤
        ((k : ℝ) + 1) ^ (-θ) * w := by
      refine (min_le_right _ _).trans ?_
      have e : ((G.dist u v : ℝ) / (((k + 1) * s : ℕ) : ℝ) ^ (1 / dw)) ^ κ =
          ((k : ℝ) + 1) ^ (-θ) * y ^ κ := by
        push_cast
        rw [Real.mul_rpow hk0.le hs0.le, div_mul_eq_div_div_swap,
          Real.div_rpow (by positivity) (by positivity), ← Real.rpow_mul hk0.le, ← hy,
          Real.rpow_neg hk0.le, hθ, show 1 / dw * κ = κ / dw by ring]
        ring
      rw [e]
      have : 0 ≤ ((k : ℝ) + 1) ^ (-θ) := by positivity
      nlinarith
    calc C * min 1 (((G.dist u v : ℝ) / (((k + 1) * s : ℕ) : ℝ) ^ (1 / dw)) ^ κ) * M
        ≤ C' * min 1 (((G.dist u v : ℝ) / (((k + 1) * s : ℕ) : ℝ) ^ (1 / dw)) ^ κ) * M :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
            (le_min zero_le_one (by positivity))) hM0
      _ ≤ C' * (((k : ℝ) + 1) ^ (-θ) * w) * M := by gcongr
      _ = C' * ((k : ℝ) + 1) ^ (-θ) * (w * M) := by ring
  rw [hT]
  have := abs_sum_le_of_bounds hθ0.le hθ1 hC'0 hwM0 m
    (fun k => G.Pn (k * s) (G.bridgeFs (m + 1) s H v k) u -
      G.Pn (k * s) (G.bridgeFs (m + 1) s H v k) v) h0 hk
  exact this

/-- The bridge bound of Lemma 4.11 on a fixed graph. -/
theorem bridgeT_wBE_le {dw κ : ℝ} (hdw : 2 ≤ dw) (hκ0 : 0 < κ) (hκ : κ < dw)
    (hwBE : G.WeakBE dw κ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n s : ℕ, 1 ≤ n → 1 ≤ s → ∀ (H : V → V → ℝ) (M : ℝ),
      (∀ a b, H b a = -H a b) → (∀ a b, |H a b| ≤ M) → ∀ u v,
        |G.bridgeT n s H u v| ≤
          C * (n : ℝ) ^ (1 - κ / dw) *
            ((1 + ((G.dist u v : ℝ) / (s : ℝ) ^ (1 / dw)) ^ κ) * M) := by
  obtain ⟨C, hC⟩ := hwBE
  obtain ⟨K, hK, H⟩ := bridgeT_wBE_le_uniform hdw hκ0 hκ C
  exact ⟨K, hK, H V G hC⟩

/-! ### Theorem B: bounds for `T_{n,1}` on finitely supported antisymmetric data -/

/-- `⋃_{a ∈ S} {x : d(a,x) ≤ N}` (as reachability within `N` steps). -/
def nbhd (N : ℕ) (S : Finset V) : Finset V := S.biUnion (G.reachUpTo N)

theorem mem_nbhd_of_reach {N j : ℕ} {S : Finset V} {a x : V} (ha : a ∈ S) (hj : j ≤ N)
    (hx : x ∈ G.reach j a) : x ∈ G.nbhd N S :=
  Finset.mem_biUnion.mpr ⟨a, ha, G.mem_reachUpTo hj hx⟩

theorem self_mem_nbhd (N : ℕ) {S : Finset V} {a : V} (ha : a ∈ S) : a ∈ G.nbhd N S :=
  Finset.mem_biUnion.mpr ⟨a, ha, G.self_mem_reachUpTo N a⟩

theorem exists_of_mem_nbhd {N : ℕ} {S : Finset V} {x : V} (hx : x ∈ G.nbhd N S) :
    ∃ a ∈ S, ∃ j ≤ N, x ∈ G.reach j a := by
  obtain ⟨a, ha, hx⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨j, hj, hx⟩ := Finset.mem_biUnion.mp hx
  exact ⟨a, ha, j, by have := Finset.mem_range.mp hj; omega, hx⟩

/-- `T_{n,1} J` vanishes off `nbhd n S × nbhd n S` when `J` is supported in `S × S`. -/
theorem bridgeT_one_eq_zero (n : ℕ) (S : Finset V) (J : V → V → ℝ)
    (hJ : ∀ a b, J a b ≠ 0 → a ∈ S ∧ b ∈ S) (u v : V)
    (huv : ¬ (u ∈ G.nbhd n S ∧ v ∈ G.nbhd n S)) : G.bridgeT n 1 J u v = 0 := by
  rw [bridgeT_one_eq]
  refine Finset.sum_eq_zero fun k hk => Finset.sum_eq_zero fun a _ =>
    Finset.sum_eq_zero fun b _ => ?_
  by_cases hab : J a b = 0
  · simp [hab]
  obtain ⟨haS, hbS⟩ := hJ a b hab
  by_cases h1 : G.transN k u a = 0
  · simp [h1]
  by_cases h2 : G.transN (n - 1 - k) v b = 0
  · simp [h2]
  exfalso
  have hk' := Finset.mem_range.mp hk
  exact huv ⟨G.mem_nbhd_of_reach haS (by omega : k ≤ n) (G.mem_reach_symm h1),
    G.mem_nbhd_of_reach hbS (by omega : n - 1 - k ≤ n) (G.mem_reach_symm h2)⟩

/-- `T_{n,s} J` vanishes off `nbhd (ns) S × nbhd (ns) S` when `J` is supported in `S × S`. -/
theorem bridgeT_eq_zero_s (n s : ℕ) (S : Finset V) (J : V → V → ℝ)
    (hJ : ∀ a b, J a b ≠ 0 → a ∈ S ∧ b ∈ S) (u v : V)
    (huv : ¬ (u ∈ G.nbhd (n * s) S ∧ v ∈ G.nbhd (n * s) S)) : G.bridgeT n s J u v = 0 := by
  rw [bridgeT_eq_sum]
  refine Finset.sum_eq_zero fun k hk => Finset.sum_eq_zero fun a _ =>
    Finset.sum_eq_zero fun b _ => ?_
  by_cases hab : J a b = 0
  · simp [hab]
  obtain ⟨haS, hbS⟩ := hJ a b hab
  by_cases h1 : G.transN (k * s) u a = 0
  · simp [h1]
  by_cases h2 : G.transN ((n - 1 - k) * s) v b = 0
  · simp [h2]
  exfalso
  have hk' := Finset.mem_range.mp hk
  exact huv ⟨G.mem_nbhd_of_reach haS (Nat.mul_le_mul_right s hk'.le) (G.mem_reach_symm h1),
    G.mem_nbhd_of_reach hbS (Nat.mul_le_mul_right s (by omega)) (G.mem_reach_symm h2)⟩

/-- Lemma 4.10 at `s = 1`, for antisymmetric `J` supported in `S × S`:
`‖T_{n,1} J‖²_{L²(ν_1)} ≤ n ‖J‖²_{L²(ν_n)}` (via the finite restriction to `nbhd (2n) S`). -/
theorem bridge_L2 (n : ℕ) (S : Finset V) (J : V → V → ℝ) (hJa : ∀ a b, J b a = -J a b)
    (hJ : ∀ a b, J a b ≠ 0 → a ∈ S ∧ b ∈ S) :
    ∑ u ∈ G.nbhd n S, ∑ v ∈ G.nbhd n S,
        (G.m u : ℝ) * G.transN 1 u v * G.bridgeT n 1 J u v ^ 2 ≤
      n * ∑ a ∈ S, ∑ b ∈ S, (G.m a : ℝ) * G.transN n a b * J a b ^ 2 := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : ∀ u v, G.bridgeT 0 1 J u v = 0 := fun u v => by simp [bridgeT]
    simp [h0]
  set R := G.nbhd n S with hR
  set D := G.nbhd (2 * n) S with hD
  have hRD : R ⊆ D := fun x hx => by
    obtain ⟨a, ha, j, hj, hx⟩ := G.exists_of_mem_nbhd hx
    exact G.mem_nbhd_of_reach ha (by omega) hx
  have hSR : S ⊆ R := fun a ha => G.self_mem_nbhd n ha
  have hgood : ∀ u : {x // x ∈ D}, (u : V) ∈ R → ∀ k ≤ n, ∀ b : {x // x ∈ D},
      (G.restrict D).transN k u b = G.transN k u b := by
    intro u hu k hk b
    refine G.restrict_transN_of_good D k u (fun i hi z hz y hy => ?_) b
    obtain ⟨a, ha, j, hj, hua⟩ := G.exists_of_mem_nbhd hu
    have h1 := G.mem_reach_add j i a u z hua hz
    have h2 := G.mem_reach_add (j + i) 1 a z y h1 (G.mem_reach_one_of_c_ne_zero hy)
    exact G.mem_nbhd_of_reach ha (by omega) h2
  have hsub : ∀ x : V, x ∈ R → ∀ k < n, G.reach (k * 1) x ⊆ D := by
    intro x hx k hk z hz
    obtain ⟨a, ha, j, hj, hxa⟩ := G.exists_of_mem_nbhd hx
    rw [mul_one] at hz
    exact G.mem_nbhd_of_reach ha (by omega) (G.mem_reach_add j k a x z hxa hz)
  have hTB : ∀ u v : {x // x ∈ D}, (u : V) ∈ R → (v : V) ∈ R →
      (G.restrict D).TB n (fun a b => J a b) u v = G.bridgeT n 1 J u v := by
    intro u v hu hv
    rw [G.bridgeT_eq_sum_of_subset n 1 J u v D (hsub u hu)
      (fun k hk => hsub v hv (n - 1 - k) (by omega))]
    unfold TB
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.mp hk
    simp only [mul_one]
    rw [← Finset.sum_coe_sort D]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_coe_sort D]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hgood u hu k hk'.le a, hgood v hv (n - 1 - k) (by omega) b]
  have key := (G.restrict D).bridge_L2_fin n (fun a b => J a b) (fun a b => hJa a b)
  have e : ∀ g : V → ℝ, ∑ u ∈ R, g u = ∑ u : {x // x ∈ D}, if (u : V) ∈ R then g u else 0 := by
    intro g
    rw [Finset.sum_coe_sort D (fun u => if u ∈ R then g u else 0), Finset.sum_ite_mem,
      Finset.inter_eq_right.mpr hRD]
  have hL : ∑ u ∈ R, ∑ v ∈ R, (G.m u : ℝ) * G.transN 1 u v * G.bridgeT n 1 J u v ^ 2 ≤
      ∑ u : {x // x ∈ D}, ∑ v : {x // x ∈ D}, ((G.restrict D).m u : ℝ) *
        (G.restrict D).transN 1 u v * (G.restrict D).TB n (fun a b => J a b) u v ^ 2 := by
    rw [e]
    refine Finset.sum_le_sum fun u _ => ?_
    split_ifs with hu
    · rw [e]
      refine Finset.sum_le_sum fun v _ => ?_
      split_ifs with hv
      · rw [hTB u v hu hv, G.restrict_m, hgood u hu 1 hn v]
      · positivity
    · exact Finset.sum_nonneg fun v _ => by positivity
  have e2 : ∀ g : V → V → ℝ, ∑ a : {x // x ∈ D}, ∑ b : {x // x ∈ D}, g a b =
      ∑ a ∈ D, ∑ b ∈ D, g a b := by
    intro g
    rw [← Finset.sum_coe_sort D (fun a => ∑ b ∈ D, g a b)]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_coe_sort D (g a)
  have hSD : S ⊆ D := hSR.trans hRD
  have hRr : ∑ a : {x // x ∈ D}, ∑ b : {x // x ∈ D}, ((G.restrict D).m a : ℝ) *
      (G.restrict D).transN n a b * J a b ^ 2 =
      ∑ a ∈ S, ∑ b ∈ S, (G.m a : ℝ) * G.transN n a b * J a b ^ 2 := by
    have hterm : ∀ a b : {x // x ∈ D}, ((G.restrict D).m a : ℝ) * (G.restrict D).transN n a b *
        J a b ^ 2 = (G.m a : ℝ) * G.transN n a b * J a b ^ 2 := by
      intro a b
      by_cases hab : J a b = 0
      · simp [hab]
      · rw [G.restrict_m, hgood a (hSR (hJ a b hab).1) n le_rfl b]
    rw [Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hterm a b,
      e2 (fun a b => (G.m a : ℝ) * G.transN n a b * J a b ^ 2)]
    have hz : ∀ a b, ¬ (a ∈ S ∧ b ∈ S) → (G.m a : ℝ) * G.transN n a b * J a b ^ 2 = 0 := by
      intro a b hab
      have : J a b = 0 := by
        by_contra h
        exact hab (hJ a b h)
      simp [this]
    symm
    calc ∑ a ∈ S, ∑ b ∈ S, (G.m a : ℝ) * G.transN n a b * J a b ^ 2
        = ∑ a ∈ S, ∑ b ∈ D, (G.m a : ℝ) * G.transN n a b * J a b ^ 2 :=
          Finset.sum_congr rfl fun a ha => Finset.sum_subset hSD fun b _ hb =>
            hz a b fun h => hb h.2
      _ = ∑ a ∈ D, ∑ b ∈ D, (G.m a : ℝ) * G.transN n a b * J a b ^ 2 :=
          Finset.sum_subset hSD fun a _ ha => Finset.sum_eq_zero fun b _ =>
            hz a b fun h => ha h.1
  exact (hL.trans key).trans_eq (congrArg (fun t => (n : ℝ) * t) hRr)

/-- Lemma 4.10 at scale `s`, for antisymmetric `J` supported in `S × S`:
`‖T_{n,s} J‖²_{L²(ν_s)} ≤ n ‖J‖²_{L²(ν_{ns})}` (finite restriction + `s`-step graph). -/
theorem bridge_L2_s (n s : ℕ) (S : Finset V) (J : V → V → ℝ) (hJa : ∀ a b, J b a = -J a b)
    (hJ : ∀ a b, J a b ≠ 0 → a ∈ S ∧ b ∈ S) :
    ∑ u ∈ G.nbhd (n * s) S, ∑ v ∈ G.nbhd (n * s) S,
        (G.m u : ℝ) * G.transN s u v * G.bridgeT n s J u v ^ 2 ≤
      n * ∑ a ∈ S, ∑ b ∈ S, (G.m a : ℝ) * G.transN (n * s) a b * J a b ^ 2 := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : ∀ u v, G.bridgeT 0 s J u v = 0 := fun u v => by simp [bridgeT]
    simp [h0]
  set R := G.nbhd (n * s) S with hR
  set D := G.nbhd (2 * (n * s)) S with hD
  have hRD : R ⊆ D := fun x hx => by
    obtain ⟨a, ha, j, hj, hx⟩ := G.exists_of_mem_nbhd hx
    exact G.mem_nbhd_of_reach ha (by omega) hx
  have hSR : S ⊆ R := fun a ha => G.self_mem_nbhd (n * s) ha
  have hgood : ∀ u : {x // x ∈ D}, (u : V) ∈ R → ∀ k ≤ n * s, ∀ b : {x // x ∈ D},
      (G.restrict D).transN k u b = G.transN k u b := by
    intro u hu k hk b
    refine G.restrict_transN_of_good D k u (fun i hi z hz y hy => ?_) b
    obtain ⟨a, ha, j, hj, hua⟩ := G.exists_of_mem_nbhd hu
    have h1 := G.mem_reach_add j i a u z hua hz
    have h2 := G.mem_reach_add (j + i) 1 a z y h1 (G.mem_reach_one_of_c_ne_zero hy)
    exact G.mem_nbhd_of_reach ha (by omega) h2
  have hsub : ∀ x : V, x ∈ R → ∀ k < n, G.reach (k * s) x ⊆ D := by
    intro x hx k hk z hz
    obtain ⟨a, ha, j, hj, hxa⟩ := G.exists_of_mem_nbhd hx
    have hks : k * s ≤ n * s := Nat.mul_le_mul_right s hk.le
    exact G.mem_nbhd_of_reach ha (by omega) (G.mem_reach_add j (k * s) a x z hxa hz)
  have hTB : ∀ u v : {x // x ∈ D}, (u : V) ∈ R → (v : V) ∈ R →
      ((G.restrict D).powGraph s).TB n (fun a b => J a b) u v = G.bridgeT n s J u v := by
    intro u v hu hv
    rw [G.bridgeT_eq_sum_of_subset n s J u v D (hsub u hu)
      (fun k hk => hsub v hv (n - 1 - k) (by omega))]
    unfold TB
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.mp hk
    simp only [powGraph_transN]
    rw [← Finset.sum_coe_sort D]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_coe_sort D]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hgood u hu (k * s) (Nat.mul_le_mul_right s hk'.le) a,
      hgood v hv ((n - 1 - k) * s) (Nat.mul_le_mul_right s (by omega)) b]
  have key := ((G.restrict D).powGraph s).bridge_L2_fin n (fun a b => J a b) (fun a b => hJa a b)
  have e : ∀ g : V → ℝ, ∑ u ∈ R, g u = ∑ u : {x // x ∈ D}, if (u : V) ∈ R then g u else 0 := by
    intro g
    rw [Finset.sum_coe_sort D (fun u => if u ∈ R then g u else 0), Finset.sum_ite_mem,
      Finset.inter_eq_right.mpr hRD]
  have hL : ∑ u ∈ R, ∑ v ∈ R, (G.m u : ℝ) * G.transN s u v * G.bridgeT n s J u v ^ 2 ≤
      ∑ u : {x // x ∈ D}, ∑ v : {x // x ∈ D}, (((G.restrict D).powGraph s).m u : ℝ) *
        ((G.restrict D).powGraph s).transN 1 u v *
          ((G.restrict D).powGraph s).TB n (fun a b => J a b) u v ^ 2 := by
    rw [e]
    refine Finset.sum_le_sum fun u _ => ?_
    split_ifs with hu
    · rw [e]
      refine Finset.sum_le_sum fun v _ => ?_
      split_ifs with hv
      · rw [hTB u v hu hv, powGraph_m, powGraph_transN, one_mul, G.restrict_m,
          hgood u hu s (Nat.le_mul_of_pos_left s hn) v]
      · positivity
    · exact Finset.sum_nonneg fun v _ => by positivity
  have e2 : ∀ g : V → V → ℝ, ∑ a : {x // x ∈ D}, ∑ b : {x // x ∈ D}, g a b =
      ∑ a ∈ D, ∑ b ∈ D, g a b := by
    intro g
    rw [← Finset.sum_coe_sort D (fun a => ∑ b ∈ D, g a b)]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_coe_sort D (g a)
  have hSD : S ⊆ D := hSR.trans hRD
  have hRr : ∑ a : {x // x ∈ D}, ∑ b : {x // x ∈ D}, (((G.restrict D).powGraph s).m a : ℝ) *
      ((G.restrict D).powGraph s).transN n a b * J a b ^ 2 =
      ∑ a ∈ S, ∑ b ∈ S, (G.m a : ℝ) * G.transN (n * s) a b * J a b ^ 2 := by
    have hterm : ∀ a b : {x // x ∈ D}, (((G.restrict D).powGraph s).m a : ℝ) *
        ((G.restrict D).powGraph s).transN n a b *
        J a b ^ 2 = (G.m a : ℝ) * G.transN (n * s) a b * J a b ^ 2 := by
      intro a b
      by_cases hab : J a b = 0
      · simp [hab]
      · rw [powGraph_m, powGraph_transN, G.restrict_m, hgood a (hSR (hJ a b hab).1) (n * s) le_rfl b]
    rw [Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hterm a b,
      e2 (fun a b => (G.m a : ℝ) * G.transN (n * s) a b * J a b ^ 2)]
    have hz : ∀ a b, ¬ (a ∈ S ∧ b ∈ S) → (G.m a : ℝ) * G.transN (n * s) a b * J a b ^ 2 = 0 := by
      intro a b hab
      have : J a b = 0 := by
        by_contra h
        exact hab (hJ a b h)
      simp [this]
    symm
    calc ∑ a ∈ S, ∑ b ∈ S, (G.m a : ℝ) * G.transN (n * s) a b * J a b ^ 2
        = ∑ a ∈ S, ∑ b ∈ D, (G.m a : ℝ) * G.transN (n * s) a b * J a b ^ 2 :=
          Finset.sum_congr rfl fun a ha => Finset.sum_subset hSD fun b _ hb =>
            hz a b fun h => hb h.2
      _ = ∑ a ∈ D, ∑ b ∈ D, (G.m a : ℝ) * G.transN (n * s) a b * J a b ^ 2 :=
          Finset.sum_subset hSD fun a _ ha => Finset.sum_eq_zero fun b _ =>
            hz a b fun h => ha h.1
  exact (hL.trans key).trans_eq (congrArg (fun t => (n : ℝ) * t) hRr)

/-- Lemma 4.9 for an arbitrary `f : V → ℝ` (in particular `f ∈ ℓ^p`) and
finitely supported `H`: both sides are then finite sums (`T_{n,s}H` vanishes off
`nbhd (ns) S`), and the identity reduces to the finitely supported case. -/
theorem bridge_identity_of_supp (n s : ℕ) (f : V → ℝ) (S : Finset V) (H : V → V → ℝ)
    (hH : ∀ a b, H a b ≠ 0 → a ∈ S ∧ b ∈ S) :
    ∑' a, ∑' b, (f a - f b) * H a b * G.nu (n * s) a b =
      ∑' u, ∑' v, (f u - f v) * G.bridgeT n s H u v * G.nu s u v := by
  classical
  set R := G.nbhd (n * s) S with hR
  obtain ⟨g, hg⟩ : ∃ g : V → ℝ, ∀ x, g x = if x ∈ R then f x else 0 := ⟨_, fun _ => rfl⟩
  have hgR : ∀ x ∈ R, g x = f x := fun x hx => by rw [hg, ite_eq_left hx]
  have hsupp : (Function.support g).Finite := by
    refine (R.finite_toSet).subset fun x hx => ?_
    by_contra h
    have h' : x ∉ R := fun h'' => h (Finset.mem_coe.mpr h'')
    exact hx (by rw [hg, ite_eq_right h'])
  have hL : ∑' a, ∑' b, (f a - f b) * H a b * G.nu (n * s) a b =
      ∑' a, ∑' b, (g a - g b) * H a b * G.nu (n * s) a b :=
    tsum_congr fun a => tsum_congr fun b => by
      by_cases hab : H a b = 0
      · simp [hab]
      · obtain ⟨ha, hb⟩ := hH a b hab
        rw [hgR a (G.self_mem_nbhd (n * s) ha), hgR b (G.self_mem_nbhd (n * s) hb)]
  have hRr : ∑' u, ∑' v, (f u - f v) * G.bridgeT n s H u v * G.nu s u v =
      ∑' u, ∑' v, (g u - g v) * G.bridgeT n s H u v * G.nu s u v :=
    tsum_congr fun u => tsum_congr fun v => by
      by_cases huv : G.bridgeT n s H u v = 0
      · simp [huv]
      · have hm : u ∈ R ∧ v ∈ R := by
          by_contra h
          exact huv (G.bridgeT_eq_zero_s n s S H hH u v h)
        rw [hgR u hm.1, hgR v hm.2]
  rw [hL, hRr]
  exact G.bridge_identity n s g hsupp H

/-- Lemma 4.10 at scale `s` with the full sums over `V × V`
(`J` antisymmetric and finitely supported):
`∑_{u,v} m(u) π_s(u,v) T_{n,s}J(u,v)² ≤ n ∑_{a,b} m(a) π_{ns}(a,b) J(a,b)²`. -/
theorem bridge_L2_s_tsum (n s : ℕ) (S : Finset V) (J : V → V → ℝ)
    (hJa : ∀ a b, J b a = -J a b) (hJ : ∀ a b, J a b ≠ 0 → a ∈ S ∧ b ∈ S) :
    ∑' u, ∑' v, (G.m u : ℝ) * G.transN s u v * G.bridgeT n s J u v ^ 2 ≤
      n * ∑' a, ∑' b, (G.m a : ℝ) * G.transN (n * s) a b * J a b ^ 2 := by
  have hT := G.bridgeT_eq_zero_s n s S J hJ
  have hJ0 : ∀ a b, ¬ (a ∈ S ∧ b ∈ S) → J a b = 0 := fun a b h => by
    by_contra h'
    exact h (hJ a b h')
  have hL : ∑' u, ∑' v, (G.m u : ℝ) * G.transN s u v * G.bridgeT n s J u v ^ 2 =
      ∑ u ∈ G.nbhd (n * s) S, ∑ v ∈ G.nbhd (n * s) S,
        (G.m u : ℝ) * G.transN s u v * G.bridgeT n s J u v ^ 2 := by
    rw [tsum_eq_sum (s := G.nbhd (n * s) S) ?_]
    · refine Finset.sum_congr rfl fun u _ => ?_
      rw [tsum_eq_sum (s := G.nbhd (n * s) S) ?_]
      intro v hv
      rw [hT u v (fun h => hv h.2)]
      ring
    · intro u hu
      have h0 : ∀ v, (G.m u : ℝ) * G.transN s u v * G.bridgeT n s J u v ^ 2 = 0 := fun v => by
        rw [hT u v (fun h => hu h.1)]
        ring
      simp [h0]
  have hR : ∑' a, ∑' b, (G.m a : ℝ) * G.transN (n * s) a b * J a b ^ 2 =
      ∑ a ∈ S, ∑ b ∈ S, (G.m a : ℝ) * G.transN (n * s) a b * J a b ^ 2 := by
    rw [tsum_eq_sum (s := S) ?_]
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [tsum_eq_sum (s := S) ?_]
      intro b hb
      rw [hJ0 a b (fun h => hb h.2)]
      ring
    · intro a ha
      have h0 : ∀ b, (G.m a : ℝ) * G.transN (n * s) a b * J a b ^ 2 = 0 := fun b => by
        rw [hJ0 a b (fun h => ha h.1)]
        ring
      simp [h0]
  rw [hL, hR]
  exact G.bridge_L2_s n s S J hJa hJ

theorem bridgeT_add (n s : ℕ) (H₁ H₂ : V → V → ℝ) (u v : V) :
    G.bridgeT n s (fun a b => H₁ a b + H₂ a b) u v =
      G.bridgeT n s H₁ u v + G.bridgeT n s H₂ u v := by
  simp only [bridgeT_eq_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b _ => by ring

theorem bridgeT_smul (n s : ℕ) (c : ℝ) (H : V → V → ℝ) (u v : V) :
    G.bridgeT n s (fun a b => c * H a b) u v = c * G.bridgeT n s H u v := by
  simp only [bridgeT_eq_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b _ => by ring

/-- Lemma 4.12 at `s = 1` (unweighted form used for Theorem B):
`L^q(ν_n) → L^q(ν_1)` bound for `T_{n,1}` on antisymmetric data, `2 ≤ q < ∞`, by interpolating
`bridge_L2` and `bridgeT_one_le_uniform`. -/
theorem bridge_Lq_uniform {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (C₁ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (V : Type) [DecidableEq V] (G : WeightedGraph V), G.EdgeSmoothingWith θ C₁ → ∀ n : ℕ, 1 ≤ n → ∀ (S : Finset V) (J : V → V → ℝ),
      (∀ a b, J b a = -J a b) → (∀ a b, J a b ≠ 0 → a ∈ S ∧ b ∈ S) → ∀ q : ℝ, 2 ≤ q →
      (∑ u ∈ G.nbhd n S, ∑ v ∈ G.nbhd n S,
          |G.bridgeT n 1 J u v| ^ q * ((G.m u : ℝ) * G.transN 1 u v)) ^ (1 / q) ≤
        2 * Real.sqrt n ^ (2 / q) * (C * (n : ℝ) ^ (1 - θ)) ^ (1 - 2 / q) *
          (∑ a ∈ S, ∑ b ∈ S, |J a b| ^ q * ((G.m a : ℝ) * G.transN n a b)) ^ (1 / q) := by
  classical
  obtain ⟨C₀, hC₀'⟩ := bridgeT_one_le_uniform hθ0 hθ1 C₁
  refine ⟨max C₀ 0, le_max_right _ _, ?_⟩
  intro V _ G hES n hn S J hJa hJ q hq
  have hC₀ := hC₀' V G hES
  set R := G.nbhd n S with hR
  set ext : ({p : V × V // p ∈ S ×ˢ S} → ℝ) → V → V → ℝ := fun h a b =>
    if hab : (a, b) ∈ S ×ˢ S then h ⟨(a, b), hab⟩ else 0 with hext_def
  set A : ({p : V × V // p ∈ S ×ˢ S} → ℝ) → V → V → ℝ := fun h a b =>
    (ext h a b - ext h b a) / 2 with hA_def
  have hA_anti : ∀ h a b, A h b a = -A h a b := fun h a b => by
    simp only [hA_def]
    ring
  have hA_supp : ∀ h a b, A h a b ≠ 0 → a ∈ S ∧ b ∈ S := by
    intro h a b hne
    by_contra hn
    have h1 : (a, b) ∉ S ×ˢ S := fun hm => hn (Finset.mem_product.mp hm)
    have h2 : (b, a) ∉ S ×ˢ S := fun hm => hn (Finset.mem_product.mp hm).symm
    apply hne
    simp only [hA_def, hext_def, dite_eq_right h1, dite_eq_right h2]
    ring
  have hA_add : ∀ h₁ h₂, A (h₁ + h₂) = fun a b => A h₁ a b + A h₂ a b := by
    intro h₁ h₂
    funext a b
    simp only [hA_def, hext_def]
    split_ifs <;> (try simp only [Pi.add_apply]) <;> ring
  have hA_smul : ∀ (c : ℝ) h, A (c • h) = fun a b => c * A h a b := by
    intro c h
    funext a b
    simp only [hA_def, hext_def]
    split_ifs <;> (try simp only [Pi.smul_apply, smul_eq_mul]) <;> ring
  let T : ({p : V × V // p ∈ S ×ˢ S} → ℝ) →ₗ[ℝ] ({p : V × V // p ∈ R ×ˢ R} → ℝ) :=
    { toFun := fun h y => G.bridgeT n 1 (A h) y.1.1 y.1.2
      map_add' := fun h₁ h₂ => by
        funext y
        simp only [Pi.add_apply, hA_add, G.bridgeT_add]
      map_smul' := fun c h => by
        funext y
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, hA_smul, G.bridgeT_smul] }
  have hT : ∀ h y, T h y = G.bridgeT n 1 (A h) y.1.1 y.1.2 := fun _ _ => rfl
  have sumX : ∀ F : V → V → ℝ, ∑ x : {p : V × V // p ∈ S ×ˢ S}, F x.1.1 x.1.2 =
      ∑ a ∈ S, ∑ b ∈ S, F a b := by
    intro F
    rw [Finset.sum_coe_sort (S ×ˢ S) (fun p => F p.1 p.2), Finset.sum_product]
  have sumY : ∀ F : V → V → ℝ, ∑ y : {p : V × V // p ∈ R ×ˢ R}, F y.1.1 y.1.2 =
      ∑ u ∈ R, ∑ v ∈ R, F u v := by
    intro F
    rw [Finset.sum_coe_sort (R ×ˢ R) (fun p => F p.1 p.2), Finset.sum_product]
  set μ : {p : V × V // p ∈ S ×ˢ S} → ℝ := fun x => (G.m x.1.1 : ℝ) * G.transN n x.1.1 x.1.2
    with hμ_def
  set ν : {p : V × V // p ∈ R ×ˢ R} → ℝ := fun y => (G.m y.1.1 : ℝ) * G.transN 1 y.1.1 y.1.2
    with hν_def
  have hμ : ∀ x, 0 ≤ μ x := fun x => by simp only [hμ_def]; positivity
  have hν : ∀ y, 0 ≤ ν y := fun y => by simp only [hν_def]; positivity
  have hextX : ∀ (h : {p : V × V // p ∈ S ×ˢ S} → ℝ) (x : {p : V × V // p ∈ S ×ˢ S}),
      ext h x.1.1 x.1.2 = h x := by
    intro h x
    simp only [hext_def]
    rw [dite_eq_left (by simp only [Prod.mk.eta]; exact x.2)]
  have hsymm : ∀ a b, (G.m a : ℝ) * G.transN n a b = (G.m b : ℝ) * G.transN n b a :=
    fun a b => G.m_mul_transN_real n a b
  have hL2 : ∀ h, ∑ y, T h y ^ 2 * ν y ≤ Real.sqrt n ^ 2 * ∑ x, h x ^ 2 * μ x := by
    intro h
    have hb := G.bridge_L2 n S (A h) (hA_anti h) (hA_supp h)
    have e1 : ∑ y, T h y ^ 2 * ν y = ∑ u ∈ R, ∑ v ∈ R,
        (G.m u : ℝ) * G.transN 1 u v * G.bridgeT n 1 (A h) u v ^ 2 := by
      rw [← sumY]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [hT]
      simp only [hν_def]
      ring
    have e2 : ∑ x, h x ^ 2 * μ x = ∑ a ∈ S, ∑ b ∈ S,
        (G.m a : ℝ) * G.transN n a b * ext h a b ^ 2 := by
      rw [← sumX]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hextX]
      simp only [hμ_def]
      ring
    have e3 : ∑ a ∈ S, ∑ b ∈ S, (G.m a : ℝ) * G.transN n a b * A h a b ^ 2 ≤
        ∑ a ∈ S, ∑ b ∈ S, (G.m a : ℝ) * G.transN n a b * ext h a b ^ 2 := by
      have hY : ∑ a ∈ S, ∑ b ∈ S, (G.m a : ℝ) * G.transN n a b * ext h b a ^ 2 =
          ∑ a ∈ S, ∑ b ∈ S, (G.m a : ℝ) * G.transN n a b * ext h a b ^ 2 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hsymm]
      have hpt : ∑ a ∈ S, ∑ b ∈ S, (G.m a : ℝ) * G.transN n a b * A h a b ^ 2 ≤
          ∑ a ∈ S, ∑ b ∈ S, ((G.m a : ℝ) * G.transN n a b * ext h a b ^ 2 / 2 +
            (G.m a : ℝ) * G.transN n a b * ext h b a ^ 2 / 2) := by
        refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
        have h0 : 0 ≤ (G.m a : ℝ) * G.transN n a b := by positivity
        simp only [hA_def]
        nlinarith [mul_nonneg h0 (sq_nonneg (ext h a b + ext h b a))]
      simp only [Finset.sum_add_distrib, ← Finset.sum_div] at hpt
      rw [hY] at hpt
      linarith
    rw [e1, e2, Real.sq_sqrt (Nat.cast_nonneg n)]
    exact hb.trans (mul_le_mul_of_nonneg_left e3 (Nat.cast_nonneg n))
  have hLinf : ∀ h M, 0 ≤ M → (∀ x, |h x| ≤ M) → ∀ y, 0 < ν y →
      |T h y| ≤ (max C₀ 0 * (n : ℝ) ^ (1 - θ)) * M := by
    intro h M hM hhM y hy
    rw [hT]
    have hext : ∀ a b, |ext h a b| ≤ M := by
      intro a b
      simp only [hext_def]
      split_ifs
      · exact hhM _
      · simpa using hM
    have hAb : ∀ a b, |A h a b| ≤ M := by
      intro a b
      simp only [hA_def]
      rw [abs_div, abs_two]
      have := abs_sub (ext h a b) (ext h b a)
      have := hext a b
      have := hext b a
      linarith
    have hc : G.c y.1.1 y.1.2 ≠ 0 := by
      intro hc0
      have h0 : G.transN 1 y.1.1 y.1.2 = 0 := by
        rw [transN_one]
        simp [trans, hc0]
      simp only [hν_def, h0] at hy
      simp at hy
    calc |G.bridgeT n 1 (A h) y.1.1 y.1.2| ≤ C₀ * (n : ℝ) ^ (1 - θ) * M :=
          hC₀ n hn (A h) M (hA_anti h) hAb y.1.1 y.1.2 hc
      _ ≤ max C₀ 0 * (n : ℝ) ^ (1 - θ) * M :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) hM
  have hmain := rieszThorin_finite _ _ μ ν hμ hν T (Real.sqrt n) (max C₀ 0 * (n : ℝ) ^ (1 - θ))
    (Real.sqrt_nonneg _) (mul_nonneg (le_max_right _ _) (by positivity)) hL2 hLinf q hq
    (fun x => J x.1.1 x.1.2)
  have hAJ : A (fun x => J x.1.1 x.1.2) = J := by
    funext a b
    simp only [hA_def, hext_def]
    by_cases h1 : (a, b) ∈ S ×ˢ S
    · have h2 : (b, a) ∈ S ×ˢ S :=
        Finset.mem_product.mpr ⟨(Finset.mem_product.mp h1).2, (Finset.mem_product.mp h1).1⟩
      rw [dite_eq_left h1, dite_eq_left h2, hJa]
      ring
    · have h2 : (b, a) ∉ S ×ˢ S := fun hm =>
        h1 (Finset.mem_product.mpr ⟨(Finset.mem_product.mp hm).2, (Finset.mem_product.mp hm).1⟩)
      have hz : J a b = 0 := by
        by_contra hne
        exact h1 (Finset.mem_product.mpr (hJ a b hne))
      rw [dite_eq_right h1, dite_eq_right h2, hz]
      ring
  have eL : ∑ y, |T (fun x => J x.1.1 x.1.2) y| ^ q * ν y = ∑ u ∈ R, ∑ v ∈ R,
      |G.bridgeT n 1 J u v| ^ q * ((G.m u : ℝ) * G.transN 1 u v) := by
    rw [← sumY]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hT, hAJ]
  have eR : ∑ x : {p : V × V // p ∈ S ×ˢ S}, |J x.1.1 x.1.2| ^ q * μ x =
      ∑ a ∈ S, ∑ b ∈ S, |J a b| ^ q * ((G.m a : ℝ) * G.transN n a b) := by
    rw [← sumX]
  rw [eL, eR] at hmain
  exact hmain

/-! ### Theorem B: the duality argument -/

/-- The test function of the duality argument: `Df |Df|^{p-2}` on `S × S`. -/
def dualJ (f : V → ℝ) (p : ℝ) (S : Finset V) (a b : V) : ℝ :=
  if a ∈ S ∧ b ∈ S then (f a - f b) * |f a - f b| ^ (p - 2) else 0

theorem dualJ_anti (f : V → ℝ) (p : ℝ) (S : Finset V) (a b : V) :
    dualJ f p S b a = -dualJ f p S a b := by
  unfold dualJ
  by_cases h : a ∈ S ∧ b ∈ S
  · rw [ite_eq_left h, ite_eq_left h.symm, abs_sub_comm]
    ring
  · rw [ite_eq_right h, ite_eq_right (fun h' => h h'.symm)]
    ring

theorem dualJ_supp (f : V → ℝ) (p : ℝ) (S : Finset V) (a b : V) (h : dualJ f p S a b ≠ 0) :
    a ∈ S ∧ b ∈ S := by
  by_contra hc
  unfold dualJ at h
  rw [ite_eq_right hc] at h
  exact h rfl

theorem mul_dualJ {p : ℝ} (hp : 0 < p) (x : ℝ) : x * (x * |x| ^ (p - 2)) = |x| ^ p := by
  by_cases h0 : x = 0
  · rw [h0, abs_zero, Real.zero_rpow hp.ne']
    ring
  · have hpos : 0 < |x| := abs_pos.mpr h0
    rw [← mul_assoc, ← sq, ← sq_abs, ← Real.rpow_two, ← Real.rpow_add hpos]
    congr 1
    ring

theorem abs_dualJ_rpow {p : ℝ} (hp : 1 < p) (x : ℝ) :
    |x * |x| ^ (p - 2)| ^ (p / (p - 1)) = |x| ^ p := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < p / (p - 1) := div_pos hp0 (by linarith)
  by_cases h0 : x = 0
  · rw [h0, abs_zero, zero_mul, abs_zero, Real.zero_rpow hq0.ne', Real.zero_rpow hp0.ne']
  · have hpos : 0 < |x| := abs_pos.mpr h0
    have e : |x| ^ (p - 1) = |x| * |x| ^ (p - 2) := by
      rw [show p - 1 = 1 + (p - 2) by ring, Real.rpow_add hpos, Real.rpow_one]
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _), ← e,
      ← Real.rpow_mul (abs_nonneg x)]
    congr 1
    have : p - 1 ≠ 0 := by linarith
    field_simp

theorem abs_dualJ_le_one (x : ℝ) : |x * |x| ^ ((1 : ℝ) - 2)| ≤ 1 := by
  by_cases h0 : x = 0
  · simp [h0]
  · rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one, abs_mul, abs_inv, abs_abs,
      mul_inv_cancel₀ (abs_pos.mpr h0).ne']

/-- Duality identity: `∑_{S×S} |Df|^p ν_n = ∑ Df · T_{n,1}(Df|Df|^{p-2} 1_{S×S}) ν_1`
(Lemma 4.9 with the test function `dualJ`). -/
theorem dual_identity (n : ℕ) (f : V → ℝ) (hf : (Function.support f).Finite) {p : ℝ}
    (hp : 0 < p) (S : Finset V) :
    ∑ a ∈ S, ∑ b ∈ S, |f a - f b| ^ p * ((G.m a : ℝ) * G.transN n a b) =
      ∑ u ∈ G.nbhd n S, ∑ v ∈ G.nbhd n S,
        (f u - f v) * G.bridgeT n 1 (dualJ f p S) u v * ((G.m u : ℝ) * G.transN 1 u v) := by
  have hid := G.bridge_identity n 1 f hf (dualJ f p S)
  simp only [mul_one] at hid
  have hL : ∑' a, ∑' b, (f a - f b) * dualJ f p S a b * G.nu n a b =
      ∑ a ∈ S, ∑ b ∈ S, |f a - f b| ^ p * ((G.m a : ℝ) * G.transN n a b) := by
    rw [tsum_eq_sum (s := S) (fun a ha => by
      have h0 : ∀ b, (f a - f b) * dualJ f p S a b * G.nu n a b = 0 := fun b => by
        have : dualJ f p S a b = 0 := by
          by_contra h
          exact ha (dualJ_supp f p S a b h).1
        rw [this, mul_zero, zero_mul]
      simp only [h0, tsum_zero])]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [tsum_eq_sum (s := S) (fun b hb => by
      have : dualJ f p S a b = 0 := by
        by_contra h
        exact hb (dualJ_supp f p S a b h).2
      rw [this, mul_zero, zero_mul])]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [nu_eq]
    unfold dualJ
    rw [ite_eq_left ⟨ha, hb⟩, mul_dualJ hp]
    ring
  have hz : ∀ u v, ¬ (u ∈ G.nbhd n S ∧ v ∈ G.nbhd n S) →
      G.bridgeT n 1 (dualJ f p S) u v = 0 :=
    G.bridgeT_one_eq_zero n S (dualJ f p S) (dualJ_supp f p S)
  have hR : ∑' u, ∑' v, (f u - f v) * G.bridgeT n 1 (dualJ f p S) u v * G.nu 1 u v =
      ∑ u ∈ G.nbhd n S, ∑ v ∈ G.nbhd n S,
        (f u - f v) * G.bridgeT n 1 (dualJ f p S) u v * ((G.m u : ℝ) * G.transN 1 u v) := by
    rw [tsum_eq_sum (s := G.nbhd n S) (fun u hu => by
      have h0 : ∀ v, (f u - f v) * G.bridgeT n 1 (dualJ f p S) u v * G.nu 1 u v = 0 :=
        fun v => by rw [hz u v (fun h => hu h.1), mul_zero, zero_mul]
      simp only [h0, tsum_zero])]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [tsum_eq_sum (s := G.nbhd n S) (fun v hv => by
      rw [hz u v (fun h => hv h.2), mul_zero, zero_mul])]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [nu_eq]
    ring
  rw [← hL, hid, hR]

/-- Core real estimate of Theorem B: for finitely supported `f` and any finite `S`,
`(∑_{S×S} |Df|^p ν_n)^{1/p} ≤ K n^{β} (∑_{R×R} |Df|^p ν_1)^{1/p}`, `R = nbhd n S`,
with `β = 1/p + (1 - 2/p) θ`. -/
theorem thmB_key {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (C₁ : ℝ)
    {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (V : Type) [DecidableEq V] (G : WeightedGraph V),
      G.EdgeSmoothingWith θ C₁ → ∀ n : ℕ, 1 ≤ n → ∀ f : V → ℝ, (Function.support f).Finite →
      ∀ S : Finset V,
      (∑ a ∈ S, ∑ b ∈ S, |f a - f b| ^ p * ((G.m a : ℝ) * G.transN n a b)) ^ (1 / p) ≤
        K * (n : ℝ) ^ (1 / p + (1 - 2 / p) * θ) *
          (∑ u ∈ G.nbhd n S, ∑ v ∈ G.nbhd n S,
            |f u - f v| ^ p * ((G.m u : ℝ) * G.transN 1 u v)) ^ (1 / p) := by
  classical
  have hp0 : 0 < p := by linarith
  rcases hp1.lt_or_eq with hp1 | hp1
  · obtain ⟨C, hC0, hC'⟩ := bridge_Lq_uniform hθ0 hθ1 C₁
    set q := p / (p - 1) with hq
    have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp1
    have hpq1 : 1 / p + 1 / q = 1 := by
      have := hpq.inv_add_inv_eq_one
      simpa [one_div] using this
    have hq0 : 0 < q := by rw [hq]; exact div_pos hp0 (by linarith)
    have hq2 : 2 ≤ q := by
      rw [hq, le_div_iff₀ (by linarith)]
      linarith
    refine ⟨2 * C ^ (1 - 2 / q), by positivity, ?_⟩
    intro V _ G hES n hn f hf S
    have hC := hC' V G hES
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    set R := G.nbhd n S with hR
    set Sig := ∑ a ∈ S, ∑ b ∈ S, |f a - f b| ^ p * ((G.m a : ℝ) * G.transN n a b) with hSig
    set N1 := ∑ u ∈ R, ∑ v ∈ R, |f u - f v| ^ p * ((G.m u : ℝ) * G.transN 1 u v) with hN1
    set TJ := ∑ u ∈ R, ∑ v ∈ R,
      |G.bridgeT n 1 (dualJ f p S) u v| ^ q * ((G.m u : ℝ) * G.transN 1 u v) with hTJ
    have hSig0 : 0 ≤ Sig :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
    have hN10 : 0 ≤ N1 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
    have hdual : Sig = ∑ u ∈ R, ∑ v ∈ R,
        (f u - f v) * G.bridgeT n 1 (dualJ f p S) u v * ((G.m u : ℝ) * G.transN 1 u v) :=
      G.dual_identity n f hf hp0 S
    have hhold : ∑ u ∈ R, ∑ v ∈ R,
        (f u - f v) * G.bridgeT n 1 (dualJ f p S) u v * ((G.m u : ℝ) * G.transN 1 u v) ≤
        N1 ^ (1 / p) * TJ ^ (1 / q) := by
      have h := Real.inner_le_Lp_mul_Lq (R ×ˢ R)
        (fun x => (f x.1 - f x.2) * ((G.m x.1 : ℝ) * G.transN 1 x.1 x.2) ^ (1 / p))
        (fun x => G.bridgeT n 1 (dualJ f p S) x.1 x.2 *
          ((G.m x.1 : ℝ) * G.transN 1 x.1 x.2) ^ (1 / q)) hpq
      simp only [Finset.sum_product] at h
      have e1 : ∀ u v, (f u - f v) * ((G.m u : ℝ) * G.transN 1 u v) ^ (1 / p) *
          (G.bridgeT n 1 (dualJ f p S) u v * ((G.m u : ℝ) * G.transN 1 u v) ^ (1 / q)) =
          (f u - f v) * G.bridgeT n 1 (dualJ f p S) u v * ((G.m u : ℝ) * G.transN 1 u v) := by
        intro u v
        have hw : 0 ≤ (G.m u : ℝ) * G.transN 1 u v := by positivity
        have : ((G.m u : ℝ) * G.transN 1 u v) ^ (1 / p) *
            ((G.m u : ℝ) * G.transN 1 u v) ^ (1 / q) = (G.m u : ℝ) * G.transN 1 u v := by
          rw [← Real.rpow_add' hw (by rw [hpq1]; norm_num), hpq1, Real.rpow_one]
        linear_combination ((f u - f v) * G.bridgeT n 1 (dualJ f p S) u v) * this
      have e2 : ∀ u v, |(f u - f v) * ((G.m u : ℝ) * G.transN 1 u v) ^ (1 / p)| ^ p =
          |f u - f v| ^ p * ((G.m u : ℝ) * G.transN 1 u v) := by
        intro u v
        have hw : 0 ≤ (G.m u : ℝ) * G.transN 1 u v := by positivity
        rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hw _),
          Real.mul_rpow (abs_nonneg _) (Real.rpow_nonneg hw _), ← Real.rpow_mul hw,
          one_div_mul_cancel hp0.ne', Real.rpow_one]
      have e3 : ∀ u v, |G.bridgeT n 1 (dualJ f p S) u v *
          ((G.m u : ℝ) * G.transN 1 u v) ^ (1 / q)| ^ q =
          |G.bridgeT n 1 (dualJ f p S) u v| ^ q * ((G.m u : ℝ) * G.transN 1 u v) := by
        intro u v
        have hw : 0 ≤ (G.m u : ℝ) * G.transN 1 u v := by positivity
        rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hw _),
          Real.mul_rpow (abs_nonneg _) (Real.rpow_nonneg hw _), ← Real.rpow_mul hw,
          one_div_mul_cancel hq0.ne', Real.rpow_one]
      simp only [e1, e2, e3] at h
      exact h
    have hJq : ∑ a ∈ S, ∑ b ∈ S, |dualJ f p S a b| ^ q * ((G.m a : ℝ) * G.transN n a b) =
        Sig := by
      refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
      unfold dualJ
      rw [ite_eq_left ⟨ha, hb⟩, hq, abs_dualJ_rpow hp1]
    have hLq := hC n hn S (dualJ f p S) (dualJ_anti f p S) (dualJ_supp f p S) q hq2
    rw [hJq] at hLq
    have hconst : 2 * Real.sqrt n ^ (2 / q) * (C * (n : ℝ) ^ (1 - θ)) ^ (1 - 2 / q) =
        2 * C ^ (1 - 2 / q) * (n : ℝ) ^ (1 / p + (1 - 2 / p) * θ) := by
      have h1q : 1 / q = 1 - 1 / p := by linarith
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn0.le,
        Real.mul_rpow hC0 (Real.rpow_nonneg hn0.le _), ← Real.rpow_mul hn0.le]
      have hexp : 1 / p + (1 - 2 / p) * θ = 1 / 2 * (2 / q) + (1 - θ) * (1 - 2 / q) := by
        rw [show 2 / q = 2 * (1 / q) by ring, h1q]
        ring
      rw [hexp, Real.rpow_add hn0]
      ring
    have hmain : Sig ≤ (2 * C ^ (1 - 2 / q) * (n : ℝ) ^ (1 / p + (1 - 2 / p) * θ) *
        N1 ^ (1 / p)) * Sig ^ (1 / q) := by
      calc Sig ≤ N1 ^ (1 / p) * TJ ^ (1 / q) := hdual ▸ hhold
        _ ≤ N1 ^ (1 / p) * (2 * Real.sqrt n ^ (2 / q) * (C * (n : ℝ) ^ (1 - θ)) ^ (1 - 2 / q) *
            Sig ^ (1 / q)) := mul_le_mul_of_nonneg_left hLq (by positivity)
        _ = _ := by rw [hconst]; ring
    rcases hSig0.eq_or_lt with h0 | hpos
    · rw [← h0, Real.zero_rpow (by positivity)]
      positivity
    · have hsplit : Sig = Sig ^ (1 / p) * Sig ^ (1 / q) := by
        rw [← Real.rpow_add hpos, hpq1, Real.rpow_one]
      have hq' : 0 < Sig ^ (1 / q) := Real.rpow_pos_of_pos hpos _
      have h2 : Sig ^ (1 / p) * Sig ^ (1 / q) ≤ (2 * C ^ (1 - 2 / q) *
          (n : ℝ) ^ (1 / p + (1 - 2 / p) * θ) * N1 ^ (1 / p)) * Sig ^ (1 / q) :=
        hsplit ▸ hmain
      exact le_of_mul_le_mul_right h2 hq'
  · subst hp1
    obtain ⟨C₀, hC₀'⟩ := bridgeT_one_le_uniform hθ0 hθ1 C₁
    refine ⟨max C₀ 0, le_max_right _ _, ?_⟩
    intro V _ G hES n hn f hf S
    have hC₀ := hC₀' V G hES
    have hd := G.dual_identity n f hf one_pos S
    have hJb : ∀ a b, |dualJ f 1 S a b| ≤ 1 := by
      intro a b
      unfold dualJ
      split_ifs
      · exact abs_dualJ_le_one _
      · simp
    have hb : ∀ u v, (f u - f v) * G.bridgeT n 1 (dualJ f 1 S) u v *
        ((G.m u : ℝ) * G.transN 1 u v) ≤
        max C₀ 0 * (n : ℝ) ^ (1 - θ) * (|f u - f v| * ((G.m u : ℝ) * G.transN 1 u v)) := by
      intro u v
      have hw : 0 ≤ (G.m u : ℝ) * G.transN 1 u v := by positivity
      rcases hw.eq_or_lt with h0 | hwpos
      · rw [← h0]
        simp
      · have hc : G.c u v ≠ 0 := by
          intro hc0
          have ht : G.transN 1 u v = 0 := by
            rw [transN_one]
            simp [trans, hc0]
          rw [ht] at hwpos
          simp at hwpos
        have hT := hC₀ n hn (dualJ f 1 S) 1 (dualJ_anti f 1 S) hJb u v hc
        have hT' : |G.bridgeT n 1 (dualJ f 1 S) u v| ≤ max C₀ 0 * (n : ℝ) ^ (1 - θ) :=
          calc _ ≤ C₀ * (n : ℝ) ^ (1 - θ) * 1 := hT
            _ ≤ max C₀ 0 * (n : ℝ) ^ (1 - θ) := by
                rw [mul_one]
                exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        calc (f u - f v) * G.bridgeT n 1 (dualJ f 1 S) u v * ((G.m u : ℝ) * G.transN 1 u v)
            ≤ |f u - f v| * |G.bridgeT n 1 (dualJ f 1 S) u v| *
                ((G.m u : ℝ) * G.transN 1 u v) := by
              rw [← abs_mul]
              exact mul_le_mul_of_nonneg_right (le_abs_self _) hw
          _ ≤ |f u - f v| * (max C₀ 0 * (n : ℝ) ^ (1 - θ)) * ((G.m u : ℝ) * G.transN 1 u v) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT' (abs_nonneg _)) hw
          _ = _ := by ring
    rw [hd]
    simp only [div_one, Real.rpow_one]
    rw [show (1 : ℝ) + (1 - 2) * θ = 1 - θ by ring, Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun v _ => hb u v

/-- Theorem B for finitely supported functions. -/
theorem thmB_fin {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (C₁ : ℝ)
    {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (V : Type) [DecidableEq V] (G : WeightedGraph V),
      G.EdgeSmoothingWith θ C₁ → ∀ n : ℕ, 1 ≤ n → ∀ f : V → ℝ, (Function.support f).Finite →
      G.NH p n f ≤ ENNReal.ofReal (K * (n : ℝ) ^ (1 / p + (1 - 2 / p) * θ)) * G.NH p 1 f := by
  classical
  obtain ⟨K, hK0, hK'⟩ := thmB_key hθ0 hθ1 C₁ hp1 hp2
  refine ⟨K, hK0, ?_⟩
  intro V _ G hES n hn f hf
  have hK := hK' V G hES
  have hp0 : 0 < p := by linarith
  have hq : 0 ≤ 1 / p := (one_div_pos.mpr hp0).le
  have hroot : ∀ x : ℝ≥0∞, (x ^ p) ^ (1 / p) = x := fun x => by
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
  set F := hf.toFinset with hF
  set S := G.nbhd n F with hS
  have hSupp : ∀ a b, f a ≠ f b → G.transN n a b ≠ 0 → a ∈ S ∧ b ∈ S := by
    intro a b hab ht
    by_cases ha : f a = 0
    · have hb : f b ≠ 0 := fun hb => hab (by rw [ha, hb])
      have hbF : b ∈ F := hf.mem_toFinset.mpr hb
      exact ⟨G.mem_nbhd_of_reach hbF le_rfl (G.mem_reach_symm ht), G.self_mem_nbhd n hbF⟩
    · have haF : a ∈ F := hf.mem_toFinset.mpr ha
      exact ⟨G.self_mem_nbhd n haF, G.mem_nbhd_of_reach haF le_rfl (G.transN_ne_zero_mem ht)⟩
  set Sig := ∑ a ∈ S, ∑ b ∈ S, |f a - f b| ^ p * ((G.m a : ℝ) * G.transN n a b) with hSig
  set N1 := ∑ u ∈ G.nbhd n S, ∑ v ∈ G.nbhd n S,
    |f u - f v| ^ p * ((G.m u : ℝ) * G.transN 1 u v) with hN1
  have hSig0 : 0 ≤ Sig :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  have hN10 : 0 ≤ N1 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  have h1 : G.NH p n f ^ p = ENNReal.ofReal Sig := G.NH_rpow_eq_sum hp0 n f S hSupp
  have h2 : ENNReal.ofReal N1 ≤ G.NH p 1 f ^ p := G.sum_le_NH_rpow hp0 1 f (G.nbhd n S)
  have h3 := hK n hn f hf S
  have hKn : 0 ≤ K * (n : ℝ) ^ (1 / p + (1 - 2 / p) * θ) := by positivity
  calc G.NH p n f = (G.NH p n f ^ p) ^ (1 / p) := (hroot _).symm
    _ = ENNReal.ofReal (Sig ^ (1 / p)) := by
        rw [h1, ENNReal.ofReal_rpow_of_nonneg hSig0 hq]
    _ ≤ ENNReal.ofReal (K * (n : ℝ) ^ (1 / p + (1 - 2 / p) * θ) * N1 ^ (1 / p)) :=
        ENNReal.ofReal_le_ofReal h3
    _ = ENNReal.ofReal (K * (n : ℝ) ^ (1 / p + (1 - 2 / p) * θ)) *
          ENNReal.ofReal N1 ^ (1 / p) := by
        rw [ENNReal.ofReal_mul hKn, ENNReal.ofReal_rpow_of_nonneg hN10 hq]
    _ ≤ ENNReal.ofReal (K * (n : ℝ) ^ (1 / p + (1 - 2 / p) * θ)) *
          (G.NH p 1 f ^ p) ^ (1 / p) := by
        gcongr
    _ = _ := by rw [hroot]

/-- Theorem B, first part (Theorem 4.13): edge smoothing gives
`P(p, β_p(κ))` for `1 ≤ p ≤ 2`, with a constant that depends only on `p`, `κ`, `d_w` and the
constant in the smoothing estimate. For `p > 1` the proof interpolates with
`rieszThorin_finite`. -/
theorem thmB_propP_uniform {dw κ : ℝ} (hdw : 2 ≤ dw) (hκ0 : 0 < κ) (hκ : κ < dw) (C₁ : ℝ)
    {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    ∃ C : ℝ≥0, ∀ (V : Type) [DecidableEq V] (G : WeightedGraph V),
      G.EdgeSmoothingWith (κ / dw) C₁ → PropPWith G.m G.heatK p (beta p κ dw) C := by
  have hdw0 : 0 < dw := by linarith
  have hθ0 : 0 < κ / dw := div_pos hκ0 hdw0
  have hθ1 : κ / dw < 1 := (div_lt_one hdw0).mpr hκ
  obtain ⟨K, hK0, hK'⟩ := thmB_fin hθ0 hθ1 C₁ hp1 hp2
  refine ⟨K.toNNReal, ?_⟩
  intro V _ G hES f hf r hr
  have hK := hK' V G hES
  have h := G.NH_le_of_fin hp1 ENNReal.ofReal_ne_top r 1 (fun g hg => hK r hr g hg) f hf
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  calc G.NH p r f ≤ ENNReal.ofReal (K * (r : ℝ) ^ (1 / p + (1 - 2 / p) * (κ / dw))) *
        G.NH p 1 f := h
    _ = (K.toNNReal : ℝ≥0∞) * (r : ℝ≥0∞) ^ beta p κ dw * Nfun G.m G.heatK p 1 f := by
        rw [ENNReal.ofReal_mul hK0, ← ENNReal.ofReal_rpow_of_pos hr0, ENNReal.ofReal_natCast]
        rfl

/-- Theorem B, first part, on a fixed graph. -/
theorem thmB_propP {dw κ : ℝ} (hdw : 2 ≤ dw) (hκ0 : 0 < κ) (hκ : κ < dw)
    (hES : G.EdgeSmoothing (κ / dw)) {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    PropP G.m G.heatK p (beta p κ dw) := by
  obtain ⟨C₁, h⟩ := hES
  obtain ⟨C, H⟩ := thmB_propP_uniform hdw hκ0 hκ C₁ hp1 hp2
  exact ⟨C, H V G h⟩

end Kernels

end WeightedGraph
end WeakMono
