import WeakMono.Basic.FiniteReduction

/-!
# Ball averaged functionals

Section 6.1 of the paper: the functionals `ℬ_{p,r}` and Theorem D.
-/

open scoped ENNReal NNReal
open MeasureTheory

noncomputable section

namespace WeakMono

namespace WeightedGraph

variable {V : Type} (G : WeightedGraph V)

/-! ## Section 6.1: ball averaged functionals -/

/-- Definition 6.1: `ℬ_{p,r}(f)`. -/
def Bfun (p r : ℝ) (f : V → ℝ) : ℝ≥0∞ :=
  (∑' x, (G.m x : ℝ≥0∞) / G.Vol x r *
      ∑' y, (G.ball x r).indicator
        (fun y => ENNReal.ofReal |f x - f y| ^ p * (G.m y : ℝ≥0∞)) y) ^ (1 / p)

/-! ### Theorem D auxiliaries: graph metric, geodesic chains, ball averages -/

section BallAux

variable [DecidableEq V]

omit [DecidableEq V] in
theorem dist_triangle (hconn : G.Connected) (x y z : V) :
    G.dist x z ≤ G.dist x y + G.dist y z :=
  SimpleGraph.Connected.dist_triangle hconn

omit [DecidableEq V] in
theorem dist_comm' (x y : V) : G.dist x y = G.dist y x := SimpleGraph.dist_comm

omit [DecidableEq V] in
theorem dist_self' (x : V) : G.dist x x = 0 := SimpleGraph.dist_self

theorem mem_reach_of_walk {x y : V} (p : G.toSimpleGraph.Walk x y) : y ∈ G.reach p.length x := by
  induction p with
  | nil => simp [reach]
  | cons h p ih =>
    rw [SimpleGraph.Walk.length_cons, Nat.add_comm]
    exact G.mem_reach_add 1 _ _ _ _ (G.mem_reach_one_of_c_ne_zero h.2) ih

theorem mem_reachUpTo_of_dist (hconn : G.Connected) {x y : V} {N : ℕ} (h : G.dist x y ≤ N) :
    y ∈ G.reachUpTo N x := by
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist x y
  exact G.mem_reachUpTo (by rw [hp]; exact h) (G.mem_reach_of_walk p)

omit [DecidableEq V] in
theorem dist_getVert_le (hconn : G.Connected) {x y : V} (p : G.toSimpleGraph.Walk x y)
    (a b : ℕ) (hab : a ≤ b) : G.dist (p.getVert a) (p.getVert b) ≤ b - a := by
  induction b, hab using Nat.le_induction with
  | base => simp [dist]
  | succ b hab ih =>
    by_cases hb : b < p.length
    · have h1 : G.dist (p.getVert b) (p.getVert (b + 1)) ≤ 1 :=
        (SimpleGraph.dist_eq_one_iff_adj.mpr (p.adj_getVert_succ hb)).le
      have h2 := G.dist_triangle hconn (p.getVert a) (p.getVert b) (p.getVert (b + 1))
      omega
    · have e : p.getVert (b + 1) = p.getVert b := by
        rw [p.getVert_of_length_le (by omega : p.length ≤ b + 1),
          p.getVert_of_length_le (by omega : p.length ≤ b)]
      rw [e]
      omega

omit [DecidableEq V] in
theorem geodesic_dist_getVert (hconn : G.Connected) {x y : V} (p : G.toSimpleGraph.Walk x y)
    (hp : p.length = G.dist x y) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ p.length) :
    G.dist (p.getVert a) (p.getVert b) = b - a := by
  apply le_antisymm (G.dist_getVert_le hconn p a b hab)
  have h1 : G.dist x (p.getVert a) ≤ a := by
    simpa [p.getVert_zero] using G.dist_getVert_le hconn p 0 a (Nat.zero_le a)
  have h2 : G.dist (p.getVert b) y ≤ p.length - b := by
    have := G.dist_getVert_le hconn p b p.length hb
    rwa [p.getVert_length] at this
  have h3 := G.dist_triangle hconn x (p.getVert a) y
  have h4 := G.dist_triangle hconn (p.getVert a) (p.getVert b) y
  omega

omit [DecidableEq V] in
/-- A geodesic chain from `x` to `y` with steps `≤ t`, consecutive points `t` apart. -/
theorem exists_chain (hconn : G.Connected) (x y : V) (t : ℕ) (ht : 1 ≤ t) :
    ∃ (k : ℕ) (w : ℕ → V), w 0 = x ∧ w k = y ∧ k * t ≤ G.dist x y + t ∧
      (∀ i < k, G.dist (w i) (w (i + 1)) ≤ t) ∧
      (∀ i ≤ k, G.dist x (w i) ≤ G.dist x y ∧ G.dist (w i) y ≤ G.dist x y) ∧
      (∀ i j, i ≤ j → j ≤ k → (j - i - 1) * t ≤ G.dist (w i) (w j)) := by
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist x y
  have hpL : p.length = G.dist x y := hp
  have hd1 := Nat.div_add_mod' (p.length + t - 1) t
  have hd2 := Nat.mod_lt (p.length + t - 1) (by omega : t > 0)
  set k := (p.length + t - 1) / t with hk
  have hkt : k * t ≤ p.length + t - 1 := by omega
  have hkL : p.length ≤ k * t := by omega
  have hdist : ∀ a b, a ≤ b → b ≤ p.length → G.dist (p.getVert a) (p.getVert b) = b - a :=
    fun a b hab hb => G.geodesic_dist_getVert hconn p hpL hab hb
  refine ⟨k, fun i => p.getVert (min (i * t) p.length), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [p.getVert_zero]
  · show p.getVert (min (k * t) p.length) = y
    rw [min_eq_right hkL, p.getVert_length]
  · rw [← hpL]
    omega
  · intro i _
    show G.dist (p.getVert (min (i * t) p.length)) (p.getVert (min ((i + 1) * t) p.length)) ≤ t
    have e : (i + 1) * t = i * t + t := Nat.succ_mul i t
    rw [hdist _ _ (by rw [e]; omega) (min_le_right _ _), e]
    omega
  · intro i _
    show G.dist x (p.getVert (min (i * t) p.length)) ≤ G.dist x y ∧
      G.dist (p.getVert (min (i * t) p.length)) y ≤ G.dist x y
    have h1 := hdist 0 (min (i * t) p.length) (Nat.zero_le _) (min_le_right _ _)
    have h2 := hdist (min (i * t) p.length) p.length (min_le_right _ _) le_rfl
    rw [p.getVert_zero] at h1
    rw [p.getVert_length] at h2
    omega
  · intro i j hij hjk
    show (j - i - 1) * t ≤ G.dist (p.getVert (min (i * t) p.length))
      (p.getVert (min (j * t) p.length))
    have hit : i * t ≤ j * t := Nat.mul_le_mul_right t hij
    have hjt : j * t ≤ k * t := Nat.mul_le_mul_right t hjk
    rw [hdist _ _ (by omega) (min_le_right _ _)]
    have e : (j - i - 1) * t = j * t - (i * t + t) := by
      rw [Nat.sub_sub, Nat.sub_mul, Nat.add_mul, one_mul]
    rw [e]
    omega

/-- The ball `B(x, ρ)` as a finset (`G` connected). -/
def ballF (ρ : ℕ) (x : V) : Finset V := (G.reachUpTo ρ x).filter (fun z => G.dist x z ≤ ρ)

theorem mem_ballF (hconn : G.Connected) {ρ : ℕ} {x z : V} : z ∈ G.ballF ρ x ↔ G.dist x z ≤ ρ := by
  unfold ballF
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨G.mem_reachUpTo_of_dist hconn h, h⟩⟩

/-- `V(x, ρ)` as a real finite sum. -/
def VB (ρ : ℕ) (x : V) : ℝ := ∑ z ∈ G.ballF ρ x, (G.m z : ℝ)

/-- Ball average `f_{B(x,ρ)}`. -/
def avgB (ρ : ℕ) (x : V) (f : V → ℝ) : ℝ := (∑ z ∈ G.ballF ρ x, f z * G.m z) / G.VB ρ x

theorem VB_pos (hconn : G.Connected) (ρ : ℕ) (x : V) : 0 < G.VB ρ x := by
  unfold VB
  have hx : x ∈ G.ballF ρ x := (G.mem_ballF hconn).mpr (by rw [dist_self']; exact Nat.zero_le _)
  exact lt_of_lt_of_le (by exact_mod_cast G.m_pos x)
    (Finset.single_le_sum (f := fun z => (G.m z : ℝ)) (fun z _ => by positivity) hx)

theorem jensen_avgB_point (hconn : G.Connected) (ρ : ℕ) (x : V) (f : V → ℝ) (a : ℝ) {p : ℝ}
    (hp : 1 ≤ p) :
    |a - G.avgB ρ x f| ^ p ≤ (∑ z ∈ G.ballF ρ x, |a - f z| ^ p * G.m z) / G.VB ρ x := by
  have hV := G.VB_pos hconn ρ x
  have e : a - G.avgB ρ x f =
      (∑ z ∈ G.ballF ρ x, (G.m z : ℝ) * (a - f z)) / ∑ z ∈ G.ballF ρ x, (G.m z : ℝ) := by
    unfold avgB
    have hW : (∑ z ∈ G.ballF ρ x, (G.m z : ℝ)) ≠ 0 := hV.ne'
    unfold VB
    rw [eq_div_iff hW, sub_mul, div_mul_cancel₀ _ hW, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun z _ => by ring
  rw [e]
  have := jensen_avg (G.ballF ρ x) (fun z => (G.m z : ℝ)) (fun z => a - f z)
    (fun z _ => by positivity) hV hp
  refine this.trans (le_of_eq ?_)
  unfold VB
  congr 1
  exact Finset.sum_congr rfl fun z _ => by ring

theorem jensen_avgB_pair (hconn : G.Connected) (ρ : ℕ) (x y : V) (f : V → ℝ) {p : ℝ}
    (hp : 1 ≤ p) :
    |G.avgB ρ x f - G.avgB ρ y f| ^ p ≤
      (∑ u ∈ G.ballF ρ x, ∑ v ∈ G.ballF ρ y, |f u - f v| ^ p * ((G.m u : ℝ) * G.m v)) /
        (G.VB ρ x * G.VB ρ y) := by
  have hVx := G.VB_pos hconn ρ x
  have hVy := G.VB_pos hconn ρ y
  have hW : ∑ q ∈ G.ballF ρ x ×ˢ G.ballF ρ y, (G.m q.1 : ℝ) * G.m q.2 = G.VB ρ x * G.VB ρ y := by
    rw [Finset.sum_product, VB, VB, Finset.sum_mul]
    exact Finset.sum_congr rfl fun u _ => by rw [Finset.mul_sum]
  have e : G.avgB ρ x f - G.avgB ρ y f =
      (∑ q ∈ G.ballF ρ x ×ˢ G.ballF ρ y, (G.m q.1 : ℝ) * G.m q.2 * (f q.1 - f q.2)) /
        ∑ q ∈ G.ballF ρ x ×ˢ G.ballF ρ y, (G.m q.1 : ℝ) * G.m q.2 := by
    rw [hW, Finset.sum_product]
    unfold avgB
    rw [div_sub_div _ _ hVx.ne' hVy.ne']
    congr 1
    simp only [mul_sub, Finset.sum_sub_distrib]
    unfold VB
    rw [Finset.sum_mul, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ => by ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun u _ => by ring
  rw [e]
  have := jensen_avg (G.ballF ρ x ×ˢ G.ballF ρ y) (fun q => (G.m q.1 : ℝ) * G.m q.2)
    (fun q => f q.1 - f q.2) (fun q _ => by positivity) (by rw [hW]; positivity) hp
  refine this.trans (le_of_eq ?_)
  rw [hW, Finset.sum_product]
  congr 1
  exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring

omit [DecidableEq V] in
theorem card_near_chain_le (hconn : G.Connected) (k t ρ : ℕ) (w : ℕ → V) (ht : 1 ≤ t)
    (hρt : ρ ≤ t) (hsep : ∀ i j, i ≤ j → j ≤ k → (j - i - 1) * t ≤ G.dist (w i) (w j)) (u : V) :
    ((Finset.range k).filter (fun i => G.dist (w i) u ≤ ρ)).card ≤ 4 := by
  set T := (Finset.range k).filter (fun i => G.dist (w i) u ≤ ρ) with hT
  rcases T.eq_empty_or_nonempty with h | hne
  · rw [h]
    simp
  set i0 := T.min' hne
  have hi0 : i0 ∈ T := T.min'_mem hne
  have hsub : T ⊆ Finset.Icc i0 (i0 + 3) := by
    intro i hi
    have hle : i0 ≤ i := T.min'_le i hi
    have hi' := Finset.mem_filter.mp hi
    have hi0' := Finset.mem_filter.mp hi0
    have hik : i ≤ k := (Finset.mem_range.mp hi'.1).le
    have h1 := hsep i0 i hle hik
    have h2 := G.dist_triangle hconn (w i0) u (w i)
    rw [G.dist_comm' u (w i)] at h2
    have h3 : (i - i0 - 1) * t ≤ 2 * t := by omega
    have h4 : i - i0 - 1 ≤ 2 := Nat.le_of_mul_le_mul_right h3 (by omega)
    exact Finset.mem_Icc.mpr ⟨hle, by omega⟩
  calc T.card ≤ (Finset.Icc i0 (i0 + 3)).card := Finset.card_le_card hsub
    _ = 4 := by simp only [Nat.card_Icc]; omega

theorem pow_three_le {A B C p : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hp : 1 ≤ p) :
    (A + B + C) ^ p ≤ 3 ^ (p - 1) * (A ^ p + B ^ p + C ^ p) := by
  have h := Real.rpow_sum_le_const_mul_sum_rpow (Finset.univ : Finset (Fin 3)) ![A, B, C] hp
  simp only [Fin.sum_univ_three, Finset.card_univ, Fintype.card_fin, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    abs_of_nonneg hA, abs_of_nonneg hB, abs_of_nonneg hC] at h
  exact_mod_cast h

/-- The pointwise chaining inequality behind Theorem D. -/
theorem chain_pointwise (hconn : G.Connected) {p : ℝ} (hp : 1 ≤ p) (ρ t : ℕ) (ht : 1 ≤ t)
    (hρt : ρ ≤ t) {s r : ℝ} (hs : (2 * ρ + t : ℝ) ≤ s) {vlow : ℝ} (hv0 : 0 < vlow)
    (hv : ∀ z, vlow ≤ G.VB ρ z) (f : V → ℝ) (x y : V) (hxy : (G.dist x y : ℝ) ≤ r) :
    |f x - f y| ^ p ≤ 3 ^ (p - 1) * (r / t + 1) ^ (p - 1) *
      ((∑ z ∈ G.ballF ρ x, |f x - f z| ^ p * G.m z) / vlow +
        4 / vlow ^ 2 * (∑ u ∈ G.ballF (G.dist x y + ρ) x, ∑ v ∈ G.ballF (G.dist x y + ρ) x,
          if (G.dist u v : ℝ) ≤ s ∧ (G.dist u x : ℝ) ≤ r + ρ ∧ (G.dist u y : ℝ) ≤ r + ρ then
            |f u - f v| ^ p * ((G.m u : ℝ) * G.m v) else 0) +
        (∑ z ∈ G.ballF ρ y, |f z - f y| ^ p * G.m z) / vlow) := by
  have hp0 : 0 ≤ p := by linarith
  have hp1 : 0 ≤ p - 1 := by linarith
  have hr0 : 0 ≤ r := le_trans (Nat.cast_nonneg _) hxy
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
  obtain ⟨k, w, hw0, hwk, hkt, hstep, hdx, hsep⟩ := G.exists_chain hconn x y t ht
  set L := G.dist x y with hL
  set U := G.ballF (L + ρ) x with hU
  set a : ℕ → ℝ := fun i => G.avgB ρ (w i) f with ha
  set Φ : V → V → ℝ := fun u v => |f u - f v| ^ p * ((G.m u : ℝ) * G.m v) with hΦ
  have hΦ0 : ∀ u v, 0 ≤ Φ u v := fun u v => by simp only [hΦ]; positivity
  set Mid := ∑ u ∈ U, ∑ v ∈ U, if (G.dist u v : ℝ) ≤ s ∧ (G.dist u x : ℝ) ≤ r + ρ ∧
      (G.dist u y : ℝ) ≤ r + ρ then Φ u v else 0 with hMid
  -- telescoping
  have habs : |f x - f y| ≤ |f x - a 0| + ∑ i ∈ Finset.range k, |a i - a (i + 1)| +
      |a k - f y| := by
    have htel : f x - f y = (f x - a 0) + ∑ i ∈ Finset.range k, (a i - a (i + 1)) +
        (a k - f y) := by
      rw [Finset.sum_range_sub']
      ring
    rw [htel]
    calc |f x - a 0 + ∑ i ∈ Finset.range k, (a i - a (i + 1)) + (a k - f y)|
        ≤ |f x - a 0 + ∑ i ∈ Finset.range k, (a i - a (i + 1))| + |a k - f y| := abs_add_le _ _
      _ ≤ |f x - a 0| + |∑ i ∈ Finset.range k, (a i - a (i + 1))| + |a k - f y| := by
          gcongr
          exact abs_add_le _ _
      _ ≤ _ := by
          gcongr
          exact Finset.abs_sum_le_sum_abs _ _
  -- endpoint terms
  have hA : |f x - a 0| ^ p ≤ (∑ z ∈ G.ballF ρ x, |f x - f z| ^ p * G.m z) / vlow := by
    have e : a 0 = G.avgB ρ x f := by simp only [ha, hw0]
    rw [e]
    refine (G.jensen_avgB_point hconn ρ x f (f x) hp).trans ?_
    exact div_le_div_of_nonneg_left
      (Finset.sum_nonneg fun z _ => by positivity) hv0 (hv x)
  have hC : |a k - f y| ^ p ≤ (∑ z ∈ G.ballF ρ y, |f z - f y| ^ p * G.m z) / vlow := by
    have e : a k = G.avgB ρ y f := by simp only [ha, hwk]
    rw [e, abs_sub_comm]
    refine (G.jensen_avgB_point hconn ρ y f (f y) hp).trans ?_
    have e2 : ∑ z ∈ G.ballF ρ y, |f y - f z| ^ p * (G.m z : ℝ) =
        ∑ z ∈ G.ballF ρ y, |f z - f y| ^ p * G.m z :=
      Finset.sum_congr rfl fun z _ => by rw [abs_sub_comm]
    rw [e2]
    exact div_le_div_of_nonneg_left
      (Finset.sum_nonneg fun z _ => by positivity) hv0 (hv y)
  -- middle terms
  have hBi : ∀ i ∈ Finset.range k, |a i - a (i + 1)| ^ p ≤
      (∑ u ∈ G.ballF ρ (w i), ∑ v ∈ G.ballF ρ (w (i + 1)), Φ u v) / vlow ^ 2 := by
    intro i _
    refine (G.jensen_avgB_pair hconn ρ (w i) (w (i + 1)) f hp).trans ?_
    have hvv : vlow ^ 2 ≤ G.VB ρ (w i) * G.VB ρ (w (i + 1)) := by
      rw [sq]
      exact mul_le_mul (hv _) (hv _) hv0.le (G.VB_pos hconn ρ _).le
    exact div_le_div_of_nonneg_left
      (Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => hΦ0 u v) (by positivity) hvv
  have hBsub : ∀ i ≤ k, G.ballF ρ (w i) ⊆ U := by
    intro i hi z hz
    rw [G.mem_ballF hconn] at hz
    rw [hU, G.mem_ballF hconn]
    have := G.dist_triangle hconn x (w i) z
    have := (hdx i hi).1
    omega
  have hcount : ∑ i ∈ Finset.range k, ∑ u ∈ G.ballF ρ (w i), ∑ v ∈ G.ballF ρ (w (i + 1)),
      Φ u v ≤ 4 * Mid := by
    have e1 : ∀ i ∈ Finset.range k, ∑ u ∈ G.ballF ρ (w i), ∑ v ∈ G.ballF ρ (w (i + 1)), Φ u v =
        ∑ u ∈ U, ∑ v ∈ U,
          if u ∈ G.ballF ρ (w i) ∧ v ∈ G.ballF ρ (w (i + 1)) then Φ u v else 0 := by
      intro i hi
      have hik := (Finset.mem_range.mp hi).le
      rw [← Finset.sum_subset (hBsub i hik) (fun u _ hu => by
        apply Finset.sum_eq_zero
        intro v _
        rw [ite_eq_right (fun h => hu h.1)])]
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [← Finset.sum_subset (hBsub (i + 1) (Finset.mem_range.mp hi)) (fun v _ hv => by
        rw [ite_eq_right (fun h => hv h.2)])]
      exact Finset.sum_congr rfl fun v hv => by rw [ite_eq_left ⟨hu, hv⟩]
    rw [Finset.sum_congr rfl e1, Finset.sum_comm, hMid, Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    -- count the indices
    have hcard := G.card_near_chain_le hconn k t ρ w ht hρt hsep u
    by_cases hc : ∃ i ∈ Finset.range k, u ∈ G.ballF ρ (w i) ∧ v ∈ G.ballF ρ (w (i + 1))
    · obtain ⟨i, hi, hu, hv⟩ := hc
      have hik := (Finset.mem_range.mp hi)
      have hu' := (G.mem_ballF hconn).mp hu
      have hv' := (G.mem_ballF hconn).mp hv
      have hcond : (G.dist u v : ℝ) ≤ s ∧ (G.dist u x : ℝ) ≤ r + ρ ∧
          (G.dist u y : ℝ) ≤ r + ρ := by
        have d1 := G.dist_triangle hconn u (w i) v
        have d2 := G.dist_triangle hconn (w i) (w (i + 1)) v
        have d3 := hstep i hik
        have d4 := G.dist_triangle hconn u (w i) x
        have d5 := G.dist_triangle hconn u (w i) y
        have d6 := hdx i hik.le
        rw [G.dist_comm' u (w i)] at d1 d4 d5
        rw [G.dist_comm' (w i) x] at d4
        have e1 : G.dist u v ≤ 2 * ρ + t := by omega
        have e2 : G.dist u x ≤ L + ρ := by omega
        have e3 : G.dist u y ≤ L + ρ := by omega
        refine ⟨?_, ?_, ?_⟩
        · calc (G.dist u v : ℝ) ≤ (2 * ρ + t : ℕ) := by exact_mod_cast e1
            _ = 2 * ρ + t := by push_cast; ring
            _ ≤ s := hs
        · calc (G.dist u x : ℝ) ≤ (L + ρ : ℕ) := by exact_mod_cast e2
            _ = L + ρ := by push_cast; ring
            _ ≤ r + ρ := by linarith
        · calc (G.dist u y : ℝ) ≤ (L + ρ : ℕ) := by exact_mod_cast e3
            _ = L + ρ := by push_cast; ring
            _ ≤ r + ρ := by linarith
      rw [ite_eq_left hcond]
      have hle : ∑ i ∈ Finset.range k,
          (if u ∈ G.ballF ρ (w i) ∧ v ∈ G.ballF ρ (w (i + 1)) then Φ u v else 0) ≤
          ∑ i ∈ (Finset.range k).filter (fun i => G.dist (w i) u ≤ ρ), Φ u v := by
        rw [Finset.sum_filter]
        refine Finset.sum_le_sum fun i _ => ?_
        split_ifs with h1 h2
        · exact le_rfl
        · exact absurd ((G.mem_ballF hconn).mp h1.1) h2
        · exact hΦ0 u v
        · exact le_rfl
      refine hle.trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (hΦ0 u v)
    · push Not at hc
      have h0 : ∑ i ∈ Finset.range k,
          (if u ∈ G.ballF ρ (w i) ∧ v ∈ G.ballF ρ (w (i + 1)) then Φ u v else 0) = 0 :=
        Finset.sum_eq_zero fun i hi => ite_eq_right (fun h => hc i hi h.1 h.2)
      rw [h0]
      split_ifs
      · exact mul_nonneg (by norm_num) (hΦ0 u v)
      · simp
  have hB : (∑ i ∈ Finset.range k, |a i - a (i + 1)|) ^ p ≤
      (k : ℝ) ^ (p - 1) * (4 / vlow ^ 2 * Mid) := by
    have h1 := Real.rpow_sum_le_const_mul_sum_rpow (Finset.range k)
      (fun i => a i - a (i + 1)) hp
    rw [Finset.card_range] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    calc ∑ i ∈ Finset.range k, |a i - a (i + 1)| ^ p
        ≤ ∑ i ∈ Finset.range k,
            (∑ u ∈ G.ballF ρ (w i), ∑ v ∈ G.ballF ρ (w (i + 1)), Φ u v) / vlow ^ 2 :=
          Finset.sum_le_sum hBi
      _ = (∑ i ∈ Finset.range k,
            ∑ u ∈ G.ballF ρ (w i), ∑ v ∈ G.ballF ρ (w (i + 1)), Φ u v) / vlow ^ 2 :=
          (Finset.sum_div _ _ _).symm
      _ ≤ (4 * Mid) / vlow ^ 2 := div_le_div_of_nonneg_right hcount (by positivity)
      _ = 4 / vlow ^ 2 * Mid := by ring
  -- assemble
  set K := r / t + 1 with hK
  have hK1 : 1 ≤ K := by
    rw [hK]
    have : 0 ≤ r / t := div_nonneg hr0 ht0.le
    linarith
  have hkK : (k : ℝ) ≤ K := by
    have h1 : (k : ℝ) * t ≤ L + t := by exact_mod_cast hkt
    rw [hK, div_add_one ht0.ne', le_div_iff₀ ht0]
    linarith
  have hKp : 1 ≤ K ^ (p - 1) := Real.one_le_rpow hK1 hp1
  have hkKp : (k : ℝ) ^ (p - 1) ≤ K ^ (p - 1) :=
    Real.rpow_le_rpow (Nat.cast_nonneg k) hkK hp1
  have hMid0 : 0 ≤ Mid :=
    Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => by
      split_ifs
      · exact hΦ0 u v
      · exact le_rfl
  set EA := (∑ z ∈ G.ballF ρ x, |f x - f z| ^ p * G.m z) / vlow
  set EC := (∑ z ∈ G.ballF ρ y, |f z - f y| ^ p * G.m z) / vlow
  have hEA : 0 ≤ EA := div_nonneg (Finset.sum_nonneg fun z _ => by positivity) hv0.le
  have hEC : 0 ≤ EC := div_nonneg (Finset.sum_nonneg fun z _ => by positivity) hv0.le
  have hM4 : 0 ≤ 4 / vlow ^ 2 * Mid := by positivity
  calc |f x - f y| ^ p
      ≤ (|f x - a 0| + ∑ i ∈ Finset.range k, |a i - a (i + 1)| + |a k - f y|) ^ p :=
        Real.rpow_le_rpow (abs_nonneg _) habs hp0
    _ ≤ 3 ^ (p - 1) * (|f x - a 0| ^ p + (∑ i ∈ Finset.range k, |a i - a (i + 1)|) ^ p +
          |a k - f y| ^ p) :=
        pow_three_le (abs_nonneg _) (Finset.sum_nonneg fun i _ => abs_nonneg _)
          (abs_nonneg _) hp
    _ ≤ 3 ^ (p - 1) * (EA + (k : ℝ) ^ (p - 1) * (4 / vlow ^ 2 * Mid) + EC) := by
        gcongr
    _ ≤ 3 ^ (p - 1) * (K ^ (p - 1) * EA + K ^ (p - 1) * (4 / vlow ^ 2 * Mid) +
          K ^ (p - 1) * EC) := by
        gcongr
        · nlinarith
        · nlinarith
    _ = 3 ^ (p - 1) * K ^ (p - 1) * (EA + 4 / vlow ^ 2 * Mid + EC) := by ring

/-- `∑_z 1[d(x,z) ≤ ρ] |f(x) - f(z)|^p m(z)`. -/
def Eball (p ρ : ℝ) (f : V → ℝ) (x : V) : ℝ≥0∞ :=
  ∑' z, if (G.dist x z : ℝ) ≤ ρ then ENNReal.ofReal |f x - f z| ^ p * (G.m z : ℝ≥0∞) else 0

/-- `∑_{u,v} 1[d(u,v) ≤ s, d(u,x) ≤ R, d(u,y) ≤ R] |f(u) - f(v)|^p m(u) m(v)`. -/
def Mball (p s R : ℝ) (f : V → ℝ) (x y : V) : ℝ≥0∞ :=
  ∑' u, ∑' v, if (G.dist u v : ℝ) ≤ s ∧ (G.dist u x : ℝ) ≤ R ∧ (G.dist u y : ℝ) ≤ R then
    ENNReal.ofReal |f u - f v| ^ p * ((G.m u : ℝ≥0∞) * G.m v) else 0

theorem ofReal_split {Λ a b c vl β : ℝ} (hΛ : 0 ≤ Λ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hvl : 0 < vl) (hβ : 0 ≤ β) :
    ENNReal.ofReal (Λ * (a / vl + β * b + c / vl)) = ENNReal.ofReal Λ *
      (ENNReal.ofReal (1 / vl) * ENNReal.ofReal a + ENNReal.ofReal β * ENNReal.ofReal b +
        ENNReal.ofReal (1 / vl) * ENNReal.ofReal c) := by
  have h1 : 0 ≤ 1 / vl := by positivity
  rw [ENNReal.ofReal_mul hΛ, show a / vl = 1 / vl * a by ring, show c / vl = 1 / vl * c by ring,
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity)
      (by positivity), ENNReal.ofReal_mul h1, ENNReal.ofReal_mul hβ, ENNReal.ofReal_mul h1]

theorem ofReal_ballF_le (hconn : G.Connected) {p : ℝ} (hp : 0 < p) (ρ : ℕ) (f : V → ℝ)
    (x : V) (g : V → ℝ) (hg : ∀ z, |g z| = |f x - f z|) :
    ENNReal.ofReal (∑ z ∈ G.ballF ρ x, |g z| ^ p * G.m z) ≤ G.Eball p ρ f x := by
  rw [ENNReal.ofReal_sum_of_nonneg (fun z _ => by positivity)]
  refine le_trans (le_of_eq ?_) (sum_le_tsum (G.ballF ρ x))
  refine Finset.sum_congr rfl fun z hz => ?_
  have hz' : (G.dist x z : ℝ) ≤ ρ := by exact_mod_cast (G.mem_ballF hconn).mp hz
  rw [ite_eq_left hz', ENNReal.ofReal_mul (by positivity), hg z,
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le, ENNReal.ofReal_coe_nnreal]

omit [DecidableEq V] in
theorem ofReal_mid_le {p : ℝ} (hp : 0 < p) (U : Finset V) (s R : ℝ) (f : V → ℝ) (x y : V) :
    ENNReal.ofReal (∑ u ∈ U, ∑ v ∈ U,
      if (G.dist u v : ℝ) ≤ s ∧ (G.dist u x : ℝ) ≤ R ∧ (G.dist u y : ℝ) ≤ R then
        |f u - f v| ^ p * ((G.m u : ℝ) * G.m v) else 0) ≤ G.Mball p s R f x y := by
  rw [ENNReal.ofReal_sum_of_nonneg (fun u _ => Finset.sum_nonneg fun v _ => by
    split_ifs
    · positivity
    · exact le_rfl)]
  refine le_trans (Finset.sum_le_sum fun u _ => ?_) (sum_le_tsum U)
  rw [ENNReal.ofReal_sum_of_nonneg (fun v _ => by
    split_ifs
    · positivity
    · exact le_rfl)]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun v _ => ?_)) (sum_le_tsum U)
  split_ifs
  · rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le,
      show ((G.m u : ℝ) * G.m v) = ((G.m u * G.m v : ℝ≥0) : ℝ) by push_cast; ring,
      ENNReal.ofReal_coe_nnreal, ENNReal.coe_mul]
  · simp

/-- ENNReal form of the chaining inequality. -/
theorem chain_pointwise_ennreal (hconn : G.Connected) {p : ℝ} (hp : 1 ≤ p) (ρ t : ℕ)
    (ht : 1 ≤ t) (hρt : ρ ≤ t) {s r : ℝ} (hs : (2 * ρ + t : ℝ) ≤ s) {vlow : ℝ} (hv0 : 0 < vlow)
    (hv : ∀ z, vlow ≤ G.VB ρ z) (f : V → ℝ) (x y : V) (hxy : (G.dist x y : ℝ) ≤ r) :
    ENNReal.ofReal |f x - f y| ^ p ≤ ENNReal.ofReal (3 ^ (p - 1) * (r / t + 1) ^ (p - 1)) *
      (ENNReal.ofReal (1 / vlow) * G.Eball p ρ f x +
        ENNReal.ofReal (4 / vlow ^ 2) * G.Mball p s (r + ρ) f x y +
        ENNReal.ofReal (1 / vlow) * G.Eball p ρ f y) := by
  have hp0 : 0 < p := by linarith
  have hr0 : 0 ≤ r := le_trans (Nat.cast_nonneg _) hxy
  have h := G.chain_pointwise hconn hp ρ t ht hρt hs hv0 hv f x y hxy
  have hΛ : 0 ≤ 3 ^ (p - 1) * (r / t + 1) ^ (p - 1) := by positivity
  rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
  refine (ENNReal.ofReal_le_ofReal h).trans ?_
  rw [ofReal_split hΛ (Finset.sum_nonneg fun z _ => by positivity)
    (Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => by
      split_ifs
      · positivity
      · exact le_rfl)
    (Finset.sum_nonneg fun z _ => by positivity) hv0 (by positivity)]
  gcongr
  · exact G.ofReal_ballF_le hconn hp0 ρ f x (fun z => f x - f z) (fun z => rfl)
  · exact G.ofReal_mid_le hp0 _ s (r + ρ) f x y
  · exact G.ofReal_ballF_le hconn hp0 ρ f y (fun z => f z - f y) (fun z => abs_sub_comm _ _)

/-- `X_t(f) = ∑_{d(x,y) ≤ t} |f(x) - f(y)|^p m(x) m(y)`. -/
def Xfun (p t : ℝ) (f : V → ℝ) : ℝ≥0∞ :=
  ∑' x, ∑' y, if (G.dist x y : ℝ) ≤ t then
    ENNReal.ofReal |f x - f y| ^ p * ((G.m x : ℝ≥0∞) * G.m y) else 0

omit [DecidableEq V] in
theorem Xfun_mono {p t t' : ℝ} (h : t ≤ t') (f : V → ℝ) : G.Xfun p t f ≤ G.Xfun p t' f := by
  refine tsum_le_tsum fun x => tsum_le_tsum fun y => ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (h1.trans h) h2
  · positivity
  · exact le_rfl

omit [DecidableEq V] in
theorem Vol_eq_tsum (x : V) (r : ℝ) :
    G.Vol x r = ∑' y, if (G.dist x y : ℝ) ≤ r then (G.m y : ℝ≥0∞) else 0 := by
  simp only [Vol, ball, Set.indicator_apply, Set.mem_ofPred_eq]

theorem X_le (hconn : G.Connected) {p : ℝ} (hp : 1 ≤ p) (ρ t : ℕ) (ht : 1 ≤ t) (hρt : ρ ≤ t)
    {s r : ℝ} (hs : (2 * ρ + t : ℝ) ≤ s) {vlow : ℝ} (hv0 : 0 < vlow)
    (hv : ∀ z, vlow ≤ G.VB ρ z) {Vr VR : ℝ≥0∞} (hVr : ∀ x, G.Vol x r ≤ Vr)
    (hVR : ∀ u, G.Vol u (r + ρ) ≤ VR) (f : V → ℝ) :
    G.Xfun p r f ≤ ENNReal.ofReal (3 ^ (p - 1) * (r / t + 1) ^ (p - 1)) *
      ((2 * ENNReal.ofReal (1 / vlow) * Vr + ENNReal.ofReal (4 / vlow ^ 2) * (VR * VR)) *
        G.Xfun p s f) := by
  have hρs : (ρ : ℝ) ≤ s := by
    have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    have : (0 : ℝ) ≤ ρ := Nat.cast_nonneg ρ
    linarith
  set Λ := ENNReal.ofReal (3 ^ (p - 1) * (r / t + 1) ^ (p - 1)) with hΛ
  set α := ENNReal.ofReal (1 / vlow) with hα
  set β := ENNReal.ofReal (4 / vlow ^ 2) with hβ
  set SA := ∑' x, ∑' y, if (G.dist x y : ℝ) ≤ r then
    G.Eball p ρ f x * ((G.m x : ℝ≥0∞) * G.m y) else 0 with hSA
  set SB := ∑' x, ∑' y, G.Mball p s (r + ρ) f x y * ((G.m x : ℝ≥0∞) * G.m y) with hSB
  set SC := ∑' x, ∑' y, if (G.dist x y : ℝ) ≤ r then
    G.Eball p ρ f y * ((G.m x : ℝ≥0∞) * G.m y) else 0 with hSC
  have step1 : G.Xfun p r f ≤ Λ * (α * SA + β * SB + α * SC) := by
    calc G.Xfun p r f ≤ ∑' x, ∑' y, Λ * (α * (if (G.dist x y : ℝ) ≤ r then
          G.Eball p ρ f x * ((G.m x : ℝ≥0∞) * G.m y) else 0) +
          β * (G.Mball p s (r + ρ) f x y * ((G.m x : ℝ≥0∞) * G.m y)) +
          α * (if (G.dist x y : ℝ) ≤ r then
          G.Eball p ρ f y * ((G.m x : ℝ≥0∞) * G.m y) else 0)) := by
          refine tsum_le_tsum fun x => tsum_le_tsum fun y => ?_
          split_ifs with h
          · calc ENNReal.ofReal |f x - f y| ^ p * ((G.m x : ℝ≥0∞) * G.m y)
                ≤ (Λ * (α * G.Eball p ρ f x + β * G.Mball p s (r + ρ) f x y +
                    α * G.Eball p ρ f y)) * ((G.m x : ℝ≥0∞) * G.m y) :=
                  by gcongr; exact G.chain_pointwise_ennreal hconn hp ρ t ht hρt hs hv0 hv f x y h
              _ = _ := by ring
          · positivity
      _ = Λ * (α * SA + β * SB + α * SC) := by
          simp only [ENNReal.tsum_mul_left, tsum_add]
          rfl
  have hEsum : ∑' x, (G.m x : ℝ≥0∞) * G.Eball p ρ f x ≤ G.Xfun p s f := by
    calc ∑' x, (G.m x : ℝ≥0∞) * G.Eball p ρ f x
        = ∑' x, ∑' z, if (G.dist x z : ℝ) ≤ ρ then
            ENNReal.ofReal |f x - f z| ^ p * ((G.m x : ℝ≥0∞) * G.m z) else 0 := by
          refine tsum_congr fun x => ?_
          rw [Eball, ← ENNReal.tsum_mul_left]
          refine tsum_congr fun z => ?_
          split_ifs
          · ring
          · simp
      _ ≤ G.Xfun p s f := G.Xfun_mono hρs f
  have hA : SA ≤ Vr * G.Xfun p s f := by
    calc SA = ∑' x, G.Eball p ρ f x * (G.m x : ℝ≥0∞) * G.Vol x r := by
          rw [hSA]
          refine tsum_congr fun x => ?_
          rw [G.Vol_eq_tsum, ← ENNReal.tsum_mul_left]
          refine tsum_congr fun y => ?_
          split_ifs
          · ring
          · simp
      _ ≤ ∑' x, G.Eball p ρ f x * (G.m x : ℝ≥0∞) * Vr :=
          tsum_le_tsum fun x => by gcongr; exact hVr x
      _ = Vr * ∑' x, (G.m x : ℝ≥0∞) * G.Eball p ρ f x := by
          rw [← ENNReal.tsum_mul_left]
          exact tsum_congr fun x => by ring
      _ ≤ Vr * G.Xfun p s f := by gcongr
  have hCA : SC = SA := by
    rw [hSC, hSA, tsum_comm]
    refine tsum_congr fun y => tsum_congr fun x => ?_
    rw [G.dist_comm' x y, mul_comm (G.m x : ℝ≥0∞)]
  have hB : SB ≤ VR * VR * G.Xfun p s f := by
    calc SB = ∑' x, ∑' y, ∑' u, ∑' v, (if (G.dist u v : ℝ) ≤ s ∧ (G.dist u x : ℝ) ≤ r + ρ ∧
          (G.dist u y : ℝ) ≤ r + ρ then
          ENNReal.ofReal |f u - f v| ^ p * ((G.m u : ℝ≥0∞) * G.m v) else 0) *
          ((G.m x : ℝ≥0∞) * G.m y) := by
          rw [hSB]
          refine tsum_congr fun x => tsum_congr fun y => ?_
          rw [Mball, ← ENNReal.tsum_mul_right]
          exact tsum_congr fun u => by rw [← ENNReal.tsum_mul_right]
      _ = ∑' u, ∑' v, ∑' x, ∑' y, (if (G.dist u v : ℝ) ≤ s ∧ (G.dist u x : ℝ) ≤ r + ρ ∧
          (G.dist u y : ℝ) ≤ r + ρ then
          ENNReal.ofReal |f u - f v| ^ p * ((G.m u : ℝ≥0∞) * G.m v) else 0) *
          ((G.m x : ℝ≥0∞) * G.m y) := by
          calc _ = ∑' x, ∑' u, ∑' y, ∑' v, (if (G.dist u v : ℝ) ≤ s ∧
                (G.dist u x : ℝ) ≤ r + ρ ∧ (G.dist u y : ℝ) ≤ r + ρ then
                ENNReal.ofReal |f u - f v| ^ p * ((G.m u : ℝ≥0∞) * G.m v) else 0) *
                ((G.m x : ℝ≥0∞) * G.m y) := tsum_congr fun x => tsum_comm
            _ = ∑' x, ∑' u, ∑' v, ∑' y, (if (G.dist u v : ℝ) ≤ s ∧
                (G.dist u x : ℝ) ≤ r + ρ ∧ (G.dist u y : ℝ) ≤ r + ρ then
                ENNReal.ofReal |f u - f v| ^ p * ((G.m u : ℝ≥0∞) * G.m v) else 0) *
                ((G.m x : ℝ≥0∞) * G.m y) :=
                tsum_congr fun x => tsum_congr fun u => tsum_comm
            _ = ∑' u, ∑' x, ∑' v, ∑' y, (if (G.dist u v : ℝ) ≤ s ∧
                (G.dist u x : ℝ) ≤ r + ρ ∧ (G.dist u y : ℝ) ≤ r + ρ then
                ENNReal.ofReal |f u - f v| ^ p * ((G.m u : ℝ≥0∞) * G.m v) else 0) *
                ((G.m x : ℝ≥0∞) * G.m y) := tsum_comm
            _ = _ := tsum_congr fun u => tsum_comm
      _ = ∑' u, ∑' v, (if (G.dist u v : ℝ) ≤ s then
          ENNReal.ofReal |f u - f v| ^ p * ((G.m u : ℝ≥0∞) * G.m v) else 0) *
          (G.Vol u (r + ρ) * G.Vol u (r + ρ)) := by
          refine tsum_congr fun u => tsum_congr fun v => ?_
          rw [G.Vol_eq_tsum, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
          refine tsum_congr fun x => ?_
          rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
          refine tsum_congr fun y => ?_
          by_cases h1 : (G.dist u v : ℝ) ≤ s <;> by_cases h2 : (G.dist u x : ℝ) ≤ r + ρ <;>
            by_cases h3 : (G.dist u y : ℝ) ≤ r + ρ <;> simp [h1, h2, h3]
      _ ≤ ∑' u, ∑' v, (if (G.dist u v : ℝ) ≤ s then
          ENNReal.ofReal |f u - f v| ^ p * ((G.m u : ℝ≥0∞) * G.m v) else 0) * (VR * VR) :=
          tsum_le_tsum fun u => tsum_le_tsum fun v => by gcongr <;> exact hVR u
      _ = VR * VR * G.Xfun p s f := by
          rw [Xfun, ← ENNReal.tsum_mul_left]
          refine tsum_congr fun u => ?_
          rw [← ENNReal.tsum_mul_left]
          exact tsum_congr fun v => by ring
  calc G.Xfun p r f ≤ Λ * (α * SA + β * SB + α * SC) := step1
    _ ≤ Λ * (α * (Vr * G.Xfun p s f) + β * (VR * VR * G.Xfun p s f) +
        α * (Vr * G.Xfun p s f)) := by
        rw [hCA]
        gcongr
    _ = Λ * ((2 * α * Vr + β * (VR * VR)) * G.Xfun p s f) := by ring

theorem Vol_eq_ofReal_VB (hconn : G.Connected) (ρ : ℕ) (z : V) :
    G.Vol z ρ = ENNReal.ofReal (G.VB ρ z) := by
  rw [G.Vol_eq_tsum, tsum_eq_sum (s := G.ballF ρ z) (fun y hy => by
    rw [ite_eq_right]
    intro h
    exact hy ((G.mem_ballF hconn).mpr (by exact_mod_cast h))),
    VB, ENNReal.ofReal_sum_of_nonneg (fun y _ => by positivity)]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [ite_eq_left (by exact_mod_cast (G.mem_ballF hconn).mp hy), ENNReal.ofReal_coe_nnreal]

theorem m_le_VB (hconn : G.Connected) (ρ : ℕ) (z : V) : (G.m z : ℝ) ≤ G.VB ρ z := by
  unfold VB
  have hz : z ∈ G.ballF ρ z := (G.mem_ballF hconn).mpr (by rw [dist_self']; exact Nat.zero_le _)
  exact Finset.single_le_sum (f := fun y => (G.m y : ℝ)) (fun y _ => by positivity) hz

omit [DecidableEq V] in
theorem Bfun_rpow (p r : ℝ) (hp : 0 < p) (f : V → ℝ) :
    G.Bfun p r f ^ p = ∑' x, (G.m x : ℝ≥0∞) / G.Vol x r *
      ∑' y, if (G.dist x y : ℝ) ≤ r then ENNReal.ofReal |f x - f y| ^ p * (G.m y : ℝ≥0∞)
        else 0 := by
  rw [Bfun, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]
  simp only [ball, Set.indicator_apply, Set.mem_ofPred_eq]

omit [DecidableEq V] in
theorem Bfun_rpow_le {p r : ℝ} (hp : 0 < p) {L : ℝ≥0∞} (hL : ∀ x, L ≤ G.Vol x r) (f : V → ℝ) :
    G.Bfun p r f ^ p ≤ L⁻¹ * G.Xfun p r f := by
  rw [G.Bfun_rpow p r hp, Xfun, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun x => ?_
  calc (G.m x : ℝ≥0∞) / G.Vol x r * ∑' y, (if (G.dist x y : ℝ) ≤ r then
        ENNReal.ofReal |f x - f y| ^ p * (G.m y : ℝ≥0∞) else 0)
      ≤ (G.m x : ℝ≥0∞) / L * ∑' y, (if (G.dist x y : ℝ) ≤ r then
        ENNReal.ofReal |f x - f y| ^ p * (G.m y : ℝ≥0∞) else 0) := by
        gcongr
        exact hL x
    _ = _ := by
        rw [div_eq_mul_inv, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun y => ?_
        split_ifs
        · ring
        · simp

omit [DecidableEq V] in
theorem Xfun_le_Bfun {p r : ℝ} (hp : 0 < p) {U : ℝ≥0∞} (hU : ∀ x, G.Vol x r ≤ U) (hUt : U ≠ ⊤)
    (hV0 : ∀ x, G.Vol x r ≠ 0) (f : V → ℝ) : G.Xfun p r f ≤ U * G.Bfun p r f ^ p := by
  rw [G.Bfun_rpow p r hp, Xfun, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun x => ?_
  have hVt : G.Vol x r ≠ ⊤ := ne_top_of_le_ne_top hUt (hU x)
  have hm : (G.m x : ℝ≥0∞) ≤ U * ((G.m x : ℝ≥0∞) / G.Vol x r) := by
    calc (G.m x : ℝ≥0∞) = (G.m x : ℝ≥0∞) / G.Vol x r * G.Vol x r :=
          (ENNReal.div_mul_cancel (hV0 x) hVt).symm
      _ ≤ (G.m x : ℝ≥0∞) / G.Vol x r * U := by gcongr; exact hU x
      _ = _ := mul_comm _ _
  calc ∑' y, (if (G.dist x y : ℝ) ≤ r then
        ENNReal.ofReal |f x - f y| ^ p * ((G.m x : ℝ≥0∞) * G.m y) else 0)
      = (G.m x : ℝ≥0∞) * ∑' y, (if (G.dist x y : ℝ) ≤ r then
        ENNReal.ofReal |f x - f y| ^ p * (G.m y : ℝ≥0∞) else 0) := by
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun y => ?_
        split_ifs
        · ring
        · simp
    _ ≤ U * ((G.m x : ℝ≥0∞) / G.Vol x r) * ∑' y, (if (G.dist x y : ℝ) ≤ r then
        ENNReal.ofReal |f x - f y| ^ p * (G.m y : ℝ≥0∞) else 0) := by gcongr
    _ = _ := by ring

/-- Core of Theorem D: `X_r ≤ K (r/s)^{p-1+2d_f} X_s` for given chain parameters. -/
theorem Xr_le_Xs (hconn : G.Connected) {p df : ℝ} (hp : 1 ≤ p) (hdf : 0 < df)
    {CV : ℝ≥0} {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hVol : ∀ x (R : ℝ), 1 ≤ R → G.Vol x R ≤ ENNReal.ofReal (CV * R ^ df))
    {s r : ℝ} (hs1 : 1 ≤ s) (hsr : s ≤ r) (ρ t : ℕ) (ht : 1 ≤ t) (hρt : ρ ≤ t)
    (hs : (2 * ρ + t : ℝ) ≤ s) (hts : s / 6 ≤ t) (hv : ∀ z, c₁ * s ^ df ≤ G.VB ρ z)
    (f : V → ℝ) :
    G.Xfun p r f ≤ ENNReal.ofReal (3 ^ (p - 1) * 7 ^ (p - 1) *
      (2 * CV / c₁ + 4 * CV ^ 2 * ((2 : ℝ) ^ df) ^ 2 / c₁ ^ 2) *
        (r / s) ^ (p - 1 + 2 * df)) * G.Xfun p s f := by
  have hs0 : 0 < s := by linarith
  have hr0 : 0 < r := by linarith
  have hp1 : 0 ≤ p - 1 := by linarith
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
  have hρ0 : (0 : ℝ) ≤ ρ := Nat.cast_nonneg ρ
  have hρs : (ρ : ℝ) ≤ s := by linarith
  set S := s ^ df with hSdef
  have hS : 0 < S := Real.rpow_pos_of_pos hs0 df
  set vlow := c₁ * S with hvl
  have hv0 : 0 < vlow := mul_pos hc₁ hS
  have hX := G.X_le hconn hp ρ t ht hρt hs hv0 hv (Vr := ENNReal.ofReal (CV * r ^ df))
    (VR := ENNReal.ofReal (CV * (r + ρ) ^ df)) (fun x => hVol x r (by linarith))
    (fun u => hVol u (r + ρ) (by linarith)) f
  refine hX.trans ?_
  set q := r / s with hq
  have hq1 : 1 ≤ q := by rw [hq, le_div_iff₀ hs0]; linarith
  have hrq : r = q * s := by rw [hq, div_mul_cancel₀ _ hs0.ne']
  set Λ := 3 ^ (p - 1) * (r / t + 1) ^ (p - 1) with hΛ
  have hΛ0 : 0 ≤ Λ := by positivity
  have hrdf : r ^ df = q ^ df * S := by
    rw [hrq, Real.mul_rpow (by linarith) hs0.le]
  have hqdf : 1 ≤ q ^ df := Real.one_le_rpow hq1 hdf.le
  -- collect the constant
  have hA : 0 ≤ (CV : ℝ) * (r + ρ) ^ df := by positivity
  have hconst : ENNReal.ofReal (Λ * (2 * (1 / vlow) * (CV * r ^ df) +
      4 / vlow ^ 2 * ((CV * (r + ρ) ^ df) * (CV * (r + ρ) ^ df)))) * G.Xfun p s f =
      ENNReal.ofReal Λ * ((2 * ENNReal.ofReal (1 / vlow) *
      ENNReal.ofReal (CV * r ^ df) + ENNReal.ofReal (4 / vlow ^ 2) *
        (ENNReal.ofReal (CV * (r + ρ) ^ df) * ENNReal.ofReal (CV * (r + ρ) ^ df))) *
          G.Xfun p s f) := by
    rw [ENNReal.ofReal_mul hΛ0, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (p := 2 * (1 / vlow)) (by positivity),
      ENNReal.ofReal_mul (p := 2) (by norm_num), ENNReal.ofReal_ofNat,
      ENNReal.ofReal_mul (p := 4 / vlow ^ 2) (by positivity),
      ENNReal.ofReal_mul (p := (CV : ℝ) * (r + ρ) ^ df) hA]
    ring
  rw [← hconst]
  gcongr ?_ * _
  apply ENNReal.ofReal_le_ofReal
  -- the real inequality
  have hΛle : Λ ≤ 3 ^ (p - 1) * 7 ^ (p - 1) * q ^ (p - 1) := by
    have h1 : r / t ≤ 6 * q := by
      rw [div_le_iff₀ ht0, hq]
      have : r / s * t ≥ r / s * (s / 6) := by
        exact mul_le_mul_of_nonneg_left hts (div_nonneg hr0.le hs0.le)
      have e : r / s * (s / 6) = r / 6 := by field_simp
      nlinarith
    have h2 : r / t + 1 ≤ 7 * q := by linarith
    rw [hΛ, mul_assoc, ← Real.mul_rpow (x := 7) (y := q) (by norm_num) (by linarith)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) h2 hp1) (by positivity)
  have hT1 : 2 * (1 / vlow) * (CV * r ^ df) = 2 * CV / c₁ * q ^ df := by
    rw [hrdf, hvl]
    field_simp
  have hrρ : (r + ρ) ^ df ≤ (2 : ℝ) ^ df * (q ^ df * S) := by
    rw [← hrdf, ← Real.mul_rpow (by norm_num) hr0.le]
    exact Real.rpow_le_rpow (by linarith) (by linarith) hdf.le
  have hT2 : 4 / vlow ^ 2 * ((CV * (r + ρ) ^ df) * (CV * (r + ρ) ^ df)) ≤
      4 * CV ^ 2 * ((2 : ℝ) ^ df) ^ 2 / c₁ ^ 2 * (q ^ df) ^ 2 := by
    have hA : 0 ≤ (r + ρ) ^ df := Real.rpow_nonneg (by linarith) _
    calc 4 / vlow ^ 2 * ((CV * (r + ρ) ^ df) * (CV * (r + ρ) ^ df))
        ≤ 4 / vlow ^ 2 * ((CV * ((2 : ℝ) ^ df * (q ^ df * S))) *
            (CV * ((2 : ℝ) ^ df * (q ^ df * S)))) := by gcongr
      _ = 4 * CV ^ 2 * ((2 : ℝ) ^ df) ^ 2 / c₁ ^ 2 * (q ^ df) ^ 2 := by
          rw [hvl]
          field_simp
  have hexp : q ^ (p - 1 + 2 * df) = q ^ (p - 1) * (q ^ df) ^ 2 := by
    rw [Real.rpow_add (by linarith), show 2 * df = df * ((2 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_mul (by linarith), Real.rpow_natCast]
  have hq2 : q ^ df ≤ (q ^ df) ^ 2 := by nlinarith
  calc Λ * (2 * (1 / vlow) * (CV * r ^ df) +
        4 / vlow ^ 2 * ((CV * (r + ρ) ^ df) * (CV * (r + ρ) ^ df)))
      ≤ (3 ^ (p - 1) * 7 ^ (p - 1) * q ^ (p - 1)) * (2 * CV / c₁ * q ^ df +
          4 * CV ^ 2 * ((2 : ℝ) ^ df) ^ 2 / c₁ ^ 2 * (q ^ df) ^ 2) := by
        rw [hT1]
        gcongr
    _ ≤ (3 ^ (p - 1) * 7 ^ (p - 1) * q ^ (p - 1)) * (2 * CV / c₁ * (q ^ df) ^ 2 +
          4 * CV ^ 2 * ((2 : ℝ) ^ df) ^ 2 / c₁ ^ 2 * (q ^ df) ^ 2) := by gcongr
    _ = _ := by rw [hexp]; ring

end BallAux

/-- The pair-sum scaling estimate of Theorem D, uniformly in the graph. -/
theorem Xfun_scale_uniform {df : ℝ} (hdf : 0 < df) {m₀ cV CV : ℝ≥0}
    (hm₀ : 0 < m₀) (hcV : 0 < cV) {p : ℝ} (hp : 1 ≤ p) :
    ∃ Kx : ℝ, 0 ≤ Kx ∧ ∀ (W : Type) [DecidableEq W] (H : WeightedGraph W), H.Connected →
      (∀ x, m₀ ≤ H.m x) →
      (∀ x (r : ℝ), 1 ≤ r → (cV : ℝ≥0∞) * ENNReal.ofReal (r ^ df) ≤ H.Vol x r ∧
        H.Vol x r ≤ (CV : ℝ≥0∞) * ENNReal.ofReal (r ^ df)) →
      ∀ (f : W → ℝ) (r s : ℝ), 1 ≤ s → s ≤ r → H.Xfun p r f ≤
        ENNReal.ofReal (Kx * (r / s) ^ (p - 1 + 2 * df)) * H.Xfun p s f := by
  classical
  have hp0 : 0 < p := by linarith
  have hm₀' : (0 : ℝ) < m₀ := by exact_mod_cast hm₀
  have hcV' : (0 : ℝ) < cV := by exact_mod_cast hcV
  set c₁ : ℝ := min ((m₀ : ℝ) / 3 ^ df) ((cV : ℝ) / 6 ^ df) with hc₁
  have hc₁0 : 0 < c₁ := lt_min (by positivity) (by positivity)
  set Kx : ℝ := 3 ^ (p - 1) * 7 ^ (p - 1) *
    (2 * CV / c₁ + 4 * CV ^ 2 * ((2 : ℝ) ^ df) ^ 2 / c₁ ^ 2) with hKx
  have hKx0 : 0 ≤ Kx := by positivity
  refine ⟨Kx, hKx0, fun W _ G hconn hmle hVG f r s hs1 hsr => ?_⟩
  have hVolU : ∀ x (R : ℝ), 1 ≤ R → G.Vol x R ≤ ENNReal.ofReal (CV * R ^ df) := by
    intro x R hR
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_coe_nnreal]
    exact (hVG x R hR).2
  have hVolL : ∀ x (R : ℝ), 1 ≤ R → ENNReal.ofReal (cV * R ^ df) ≤ G.Vol x R := by
    intro x R hR
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_coe_nnreal]
    exact (hVG x R hR).1
  by_cases hs3 : s < 3
  · refine G.Xr_le_Xs hconn hp hdf hc₁0 hVolU hs1 hsr 0 1 le_rfl (Nat.zero_le 1)
      (by push_cast; linarith) (by push_cast; linarith) (fun z => ?_) f
    calc c₁ * s ^ df ≤ ((m₀ : ℝ) / 3 ^ df) * 3 ^ df :=
          mul_le_mul (min_le_left _ _) (Real.rpow_le_rpow (by linarith) hs3.le hdf.le)
            (by positivity) (by positivity)
      _ = m₀ := div_mul_cancel₀ _ (by positivity)
      _ ≤ G.m z := by exact_mod_cast hmle z
      _ ≤ G.VB 0 z := G.m_le_VB hconn 0 z
  · push Not at hs3
    set n := ⌊s / 3⌋₊ with hn
    have hn1 : 1 ≤ n := Nat.le_floor (by norm_num; linarith)
    have hn_le : (n : ℝ) ≤ s / 3 := Nat.floor_le (by positivity)
    have hn_gt : s / 3 < n + 1 := Nat.lt_floor_add_one _
    have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hns : s / 6 ≤ n := by
      rcases le_or_gt 6 s with h6 | h6
      · linarith
      · linarith
    refine G.Xr_le_Xs hconn hp hdf hc₁0 hVolU hs1 hsr n n hn1 le_rfl (by linarith) hns
      (fun z => ?_) f
    have h1 : ENNReal.ofReal (cV * (n : ℝ) ^ df) ≤ ENNReal.ofReal (G.VB n z) := by
      rw [← G.Vol_eq_ofReal_VB hconn]
      exact hVolL z n hn1'
    have h2 : (cV : ℝ) * (n : ℝ) ^ df ≤ G.VB n z :=
      (ENNReal.ofReal_le_ofReal_iff (G.VB_pos hconn n z).le).mp h1
    calc c₁ * s ^ df ≤ ((cV : ℝ) / 6 ^ df) * s ^ df :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = cV * (s / 6) ^ df := by
          rw [Real.div_rpow (by linarith) (by norm_num)]
          field_simp
      _ ≤ cV * (n : ℝ) ^ df := by gcongr
      _ ≤ G.VB n z := h2

/-- Core of Theorem D on a fixed graph. -/
theorem Xfun_scale (hconn : G.Connected) {df : ℝ} (hdf : 0 < df)
    (hm : ∃ m₀ : ℝ≥0, 0 < m₀ ∧ ∀ x, m₀ ≤ G.m x) (hV : G.VolGrowth df)
    {p : ℝ} (hp : 1 ≤ p) :
    ∃ Kx : ℝ, 0 ≤ Kx ∧ ∀ (f : V → ℝ) (r s : ℝ), 1 ≤ s → s ≤ r → G.Xfun p r f ≤
      ENNReal.ofReal (Kx * (r / s) ^ (p - 1 + 2 * df)) * G.Xfun p s f := by
  classical
  obtain ⟨m₀, hm₀, hmle⟩ := hm
  obtain ⟨cV, CV, hcV, hVG⟩ := hV
  obtain ⟨Kx, hKx, h⟩ := Xfun_scale_uniform (CV := CV) hdf hm₀ hcV hp
  exact ⟨Kx, hKx, h V G hconn hmle hVG⟩

/-- Theorem D with its constant chosen before the graph. -/
theorem ball_weakMonotone_uniform {df : ℝ} (hdf : 0 < df) {m₀ cV CV : ℝ≥0}
    (hm₀ : 0 < m₀) (hcV : 0 < cV) {p : ℝ} (hp : 1 ≤ p) :
    ∃ C : ℝ≥0, ∀ (W : Type) [DecidableEq W] (H : WeightedGraph W), H.Connected →
      (∀ x, m₀ ≤ H.m x) →
      (∀ x (r : ℝ), 1 ≤ r → (cV : ℝ≥0∞) * ENNReal.ofReal (r ^ df) ≤ H.Vol x r ∧
        H.Vol x r ≤ (CV : ℝ≥0∞) * ENNReal.ofReal (r ^ df)) →
      ∀ f : W → ℝ, MemEllp H.m p f → ∀ r s : ℝ, 1 ≤ s → s ≤ r →
        ENNReal.ofReal (s ^ sigma p df) * H.Bfun p r f ≤
          C * ENNReal.ofReal (r ^ sigma p df) * H.Bfun p s f := by
  classical
  obtain ⟨Kx, hKx0, hcore⟩ := Xfun_scale_uniform (CV := CV) hdf hm₀ hcV hp
  have hp0 : 0 < p := by linarith
  have hcV' : (0 : ℝ) < cV := by exact_mod_cast hcV
  set K : ℝ := Kx * CV / cV with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨K.toNNReal ^ (1 / p), fun W _ G hconn hmle hVG f _ r s hs1 hsr => ?_⟩
  have hVolU : ∀ x (R : ℝ), 1 ≤ R → G.Vol x R ≤ ENNReal.ofReal (CV * R ^ df) := by
    intro x R hR
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_coe_nnreal]
    exact (hVG x R hR).2
  have hVolL : ∀ x (R : ℝ), 1 ≤ R → ENNReal.ofReal (cV * R ^ df) ≤ G.Vol x R := by
    intro x R hR
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_coe_nnreal]
    exact (hVG x R hR).1
  have hs0 : 0 < s := by linarith
  have hr1 : 1 ≤ r := hs1.trans hsr
  have hr0 : 0 < r := by linarith
  set P := sigma p df * p with hP
  have hPe : P = p + df - 1 := by
    rw [hP, sigma]
    field_simp
    ring
  rw [← ENNReal.rpow_le_rpow_iff hp0, ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
    ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
  have hCp : ((K.toNNReal ^ (1 / p) : ℝ≥0) : ℝ≥0∞) ^ p = ENNReal.ofReal K := by
    rw [ENNReal.coe_rpow_of_nonneg _ (by positivity), ← ENNReal.rpow_mul,
      one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
    rfl
  have hsσ : ENNReal.ofReal (s ^ sigma p df) ^ p = ENNReal.ofReal (s ^ P) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le, ← Real.rpow_mul hs0.le]
  have hrσ : ENNReal.ofReal (r ^ sigma p df) ^ p = ENNReal.ofReal (r ^ P) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le, ← Real.rpow_mul hr0.le]
  rw [hCp, hsσ, hrσ]
  have hB1 := G.Bfun_rpow_le hp0 (L := ENNReal.ofReal (cV * r ^ df)) (fun x => hVolL x r hr1) f
  have hX := hcore W G hconn hmle hVG f r s hs1 hsr
  have hV0 : ∀ x, G.Vol x s ≠ 0 := fun x =>
    (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by positivity)) (hVolL x s hs1)).ne'
  have hB2 := G.Xfun_le_Bfun hp0 (fun x => hVolU x s hs1) ENNReal.ofReal_ne_top hV0 f
  have hscal : ENNReal.ofReal (s ^ P) * ((ENNReal.ofReal (cV * r ^ df))⁻¹ *
      (ENNReal.ofReal (Kx * (r / s) ^ (p - 1 + 2 * df)) * ENNReal.ofReal (CV * s ^ df))) =
      ENNReal.ofReal K * ENNReal.ofReal (r ^ P) := by
    have h1 : 0 < (cV : ℝ) * r ^ df := by positivity
    rw [← ENNReal.ofReal_inv_of_pos h1,
      ← ENNReal.ofReal_mul (p := Kx * (r / s) ^ (p - 1 + 2 * df)) (by positivity),
      ← ENNReal.ofReal_mul (p := ((cV : ℝ) * r ^ df)⁻¹) (by positivity),
      ← ENNReal.ofReal_mul (p := s ^ P) (by positivity), ← ENNReal.ofReal_mul hK0]
    congr 1
    have hsP : s ^ P ≠ 0 := (Real.rpow_pos_of_pos hs0 _).ne'
    have hsd : s ^ df ≠ 0 := (Real.rpow_pos_of_pos hs0 _).ne'
    have hrd : r ^ df ≠ 0 := (Real.rpow_pos_of_pos hr0 _).ne'
    have hcv : (cV : ℝ) ≠ 0 := hcV'.ne'
    rw [Real.div_rpow hr0.le hs0.le, show p - 1 + 2 * df = P + df by rw [hPe]; ring,
      Real.rpow_add hr0, Real.rpow_add hs0, hK]
    field_simp
  calc ENNReal.ofReal (s ^ P) * G.Bfun p r f ^ p
      ≤ ENNReal.ofReal (s ^ P) * ((ENNReal.ofReal (cV * r ^ df))⁻¹ *
          (ENNReal.ofReal (Kx * (r / s) ^ (p - 1 + 2 * df)) *
            (ENNReal.ofReal (CV * s ^ df) * G.Bfun p s f ^ p))) := by
        gcongr
        refine hB1.trans ?_
        gcongr
        exact hX.trans (by gcongr)
    _ = ENNReal.ofReal (s ^ P) * ((ENNReal.ofReal (cV * r ^ df))⁻¹ *
          (ENNReal.ofReal (Kx * (r / s) ^ (p - 1 + 2 * df)) * ENNReal.ofReal (CV * s ^ df))) *
            G.Bfun p s f ^ p := by ring
    _ = _ := by rw [hscal]

/-- Theorem D on a fixed graph. -/
theorem ball_weakMonotone (hconn : G.Connected) {df : ℝ} (hdf : 0 < df)
    (hm : ∃ m₀ : ℝ≥0, 0 < m₀ ∧ ∀ x, m₀ ≤ G.m x) (hV : G.VolGrowth df)
    {p : ℝ} (hp : 1 ≤ p) :
    ∃ C : ℝ≥0, ∀ f : V → ℝ, MemEllp G.m p f → ∀ r s : ℝ, 1 ≤ s → s ≤ r →
      ENNReal.ofReal (s ^ sigma p df) * G.Bfun p r f ≤
        C * ENNReal.ofReal (r ^ sigma p df) * G.Bfun p s f := by
  classical
  obtain ⟨m₀, hm₀, hmle⟩ := hm
  obtain ⟨cV, CV, hcV, hVG⟩ := hV
  obtain ⟨C, h⟩ := ball_weakMonotone_uniform (CV := CV) hdf hm₀ hcV hp
  exact ⟨C, h V G hconn hmle hVG⟩

end WeightedGraph
end WeakMono
