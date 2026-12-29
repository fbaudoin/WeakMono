import WeakMono.Basic.CriticalExponents

/-!
# Tensor products

Proposition 8.6 for two factors, and the heat kernel half of Proposition 7.9.
-/

open scoped ENNReal NNReal
open MeasureTheory

noncomputable section

namespace WeakMono

/-! ## Tensor products (Proposition 8.6)

`G ⊗ H` on `V × W` with conductances `c((x,x'),(y,y')) = c(x,y) c'(x',y')`, so that
`m = m ⊗ m'`, `π = π ⊗ π'` and `π_n = π_n ⊗ π'_n`; under (LB) its graph distance is the maximum
of the coordinate distances. The `N`-fold power `G^{⊗N}` is obtained by iteration. -/

namespace WeightedGraph

section Tensor

variable {V W : Type} [DecidableEq V] [DecidableEq W] (G : WeightedGraph V) (H : WeightedGraph W)

omit [DecidableEq V] [DecidableEq W] in
theorem sum_product_mul (x : V × W) (f : V → V → ℝ≥0) (g : W → W → ℝ≥0) :
    ∑ y ∈ G.nbr x.1 ×ˢ H.nbr x.2, f x.1 y.1 * g x.2 y.2 =
      (∑ a ∈ G.nbr x.1, f x.1 a) * (∑ b ∈ H.nbr x.2, g x.2 b) := by
  rw [Finset.sum_mul_sum, Finset.sum_product]

/-- The tensor product `G ⊗ H`. -/
def tensor : WeightedGraph (V × W) where
  c x y := G.c x.1 y.1 * H.c x.2 y.2
  symm x y := by rw [G.symm, H.symm]
  nbr x := G.nbr x.1 ×ˢ H.nbr x.2
  c_eq_zero x y hy := by
    rw [Finset.mem_product, not_and_or] at hy
    rcases hy with h | h
    · rw [G.c_eq_zero _ _ h, zero_mul]
    · rw [H.c_eq_zero _ _ h, mul_zero]
  mass_pos x := by
    rw [G.sum_product_mul H x G.c H.c]
    exact mul_pos (G.mass_pos x.1) (H.mass_pos x.2)

omit [DecidableEq V] [DecidableEq W] in
theorem tensor_c (x y : V × W) : (G.tensor H).c x y = G.c x.1 y.1 * H.c x.2 y.2 := rfl

omit [DecidableEq V] [DecidableEq W] in
theorem tensor_m (x : V × W) : (G.tensor H).m x = G.m x.1 * H.m x.2 := by
  show ∑ y ∈ G.nbr x.1 ×ˢ H.nbr x.2, G.c x.1 y.1 * H.c x.2 y.2 = _
  rw [G.sum_product_mul H x G.c H.c]
  rfl

omit [DecidableEq V] [DecidableEq W] in
theorem tensor_trans (x y : V × W) :
    (G.tensor H).trans x y = G.trans x.1 y.1 * H.trans x.2 y.2 := by
  unfold trans
  rw [tensor_m]
  exact mul_div_mul_comm _ _ _ _

theorem tensor_transN (n : ℕ) : ∀ x y : V × W,
    (G.tensor H).transN n x y = G.transN n x.1 y.1 * H.transN n x.2 y.2 := by
  induction n with
  | zero =>
    intro x y
    simp only [transN]
    by_cases h1 : x.1 = y.1 <;> by_cases h2 : x.2 = y.2 <;> simp [h1, h2, Prod.ext_iff]
  | succ n ih =>
    intro x y
    simp only [transN]
    rw [Finset.sum_mul_sum]
    show ∑ z ∈ G.nbr x.1 ×ˢ H.nbr x.2, (G.tensor H).trans x z * (G.tensor H).transN n z y = _
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [tensor_trans, ih]
    ring

theorem tensor_heatKernel (n : ℕ) (x y : V × W) :
    (G.tensor H).heatKernel n x y = G.heatKernel n x.1 y.1 * H.heatKernel n x.2 y.2 := by
  unfold heatKernel
  rw [tensor_transN, tensor_m]
  exact mul_div_mul_comm _ _ _ _

omit [DecidableEq V] [DecidableEq W] in
theorem tensor_DiagLB {ε ε' : ℝ≥0} (hG : G.DiagLB ε) (hH : H.DiagLB ε') :
    (G.tensor H).DiagLB (ε * ε') :=
  ⟨mul_pos hG.1 hH.1, fun x => by
    rw [tensor_trans]
    exact mul_le_mul' (hG.2 x.1) (hH.2 x.2)⟩

end Tensor

section TensorDist

variable {V : Type} [DecidableEq V] (G : WeightedGraph V)

omit [DecidableEq V] in
theorem c_self_ne_zero {ε : ℝ≥0} (hLB : G.DiagLB ε) (x : V) : G.c x x ≠ 0 := by
  intro h
  have h1 := hLB.2 x
  rw [trans, h, zero_div] at h1
  exact absurd h1 (not_le.mpr hLB.1)

theorem exists_step (hconn : G.Connected) {ε : ℝ≥0} (hLB : G.DiagLB ε) {a b : V} {k : ℕ}
    (h : G.dist a b ≤ k + 1) : ∃ a₁, G.c a a₁ ≠ 0 ∧ G.dist a₁ b ≤ k := by
  by_cases hab : a = b
  · subst hab
    exact ⟨a, G.c_self_ne_zero hLB a, by rw [G.dist_self']; exact Nat.zero_le _⟩
  obtain ⟨p, hp⟩ := SimpleGraph.Connected.exists_walk_length_eq_dist hconn a b
  cases p with
  | nil => exact absurd rfl hab
  | cons hadj q =>
    refine ⟨_, hadj.2, ?_⟩
    have h1 : G.dist _ b ≤ q.length := SimpleGraph.dist_le q
    rw [SimpleGraph.Walk.length_cons] at hp
    have h2 : q.length + 1 = G.dist a b := hp
    omega

end TensorDist

section TensorDist2

variable {V W : Type} [DecidableEq V] [DecidableEq W] (G : WeightedGraph V) (H : WeightedGraph W)

theorem tensor_walk (hG : G.Connected) (hH : H.Connected) {ε ε' : ℝ≥0} (hLG : G.DiagLB ε)
    (hLH : H.DiagLB ε') (k : ℕ) : ∀ (a b : V) (a' b' : W), G.dist a b ≤ k → H.dist a' b' ≤ k →
      ∃ w : (G.tensor H).toSimpleGraph.Walk (a, a') (b, b'), w.length ≤ k := by
  induction k with
  | zero =>
    intro a b a' b' h1 h2
    have e1 : a = b := (SimpleGraph.Connected.preconnected hG a b).dist_eq_zero_iff.mp
      (by have : G.dist a b = 0 := by omega
          exact this)
    have e2 : a' = b' := (SimpleGraph.Connected.preconnected hH a' b').dist_eq_zero_iff.mp
      (by have : H.dist a' b' = 0 := by omega
          exact this)
    subst e1
    subst e2
    exact ⟨SimpleGraph.Walk.nil, le_refl _⟩
  | succ k ih =>
    intro a b a' b' h1 h2
    obtain ⟨a₁, ha₁, hd1⟩ := G.exists_step hG hLG h1
    obtain ⟨a₁', ha₁', hd2⟩ := H.exists_step hH hLH h2
    obtain ⟨w, hw⟩ := ih a₁ b a₁' b' hd1 hd2
    by_cases he : (a, a') = (a₁, a₁')
    · simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨w, by omega⟩
    · have hadj : (G.tensor H).toSimpleGraph.Adj (a, a') (a₁, a₁') := ⟨he, mul_ne_zero ha₁ ha₁'⟩
      exact ⟨SimpleGraph.Walk.cons hadj w, by rw [SimpleGraph.Walk.length_cons]; omega⟩

theorem tensor_connected (hG : G.Connected) (hH : H.Connected) {ε ε' : ℝ≥0}
    (hLG : G.DiagLB ε) (hLH : H.DiagLB ε') : (G.tensor H).Connected := by
  have : Nonempty V := SimpleGraph.Connected.nonempty hG
  have : Nonempty W := SimpleGraph.Connected.nonempty hH
  show (G.tensor H).toSimpleGraph.Connected
  refine SimpleGraph.Connected.mk (fun x y => ?_)
  obtain ⟨w, -⟩ := G.tensor_walk H hG hH hLG hLH (max (G.dist x.1 y.1) (H.dist x.2 y.2))
    x.1 y.1 x.2 y.2 (le_max_left _ _) (le_max_right _ _)
  exact w.reachable

theorem tensor_dist_le (hG : G.Connected) (hH : H.Connected) {ε ε' : ℝ≥0}
    (hLG : G.DiagLB ε) (hLH : H.DiagLB ε') (x y : V × W) :
    (G.tensor H).dist x y ≤ max (G.dist x.1 y.1) (H.dist x.2 y.2) := by
  obtain ⟨w, hw⟩ := G.tensor_walk H hG hH hLG hLH (max (G.dist x.1 y.1) (H.dist x.2 y.2))
    x.1 y.1 x.2 y.2 (le_max_left _ _) (le_max_right _ _)
  exact (SimpleGraph.dist_le w).trans hw

theorem walk_tensor_proj (hG : G.Connected) (hH : H.Connected) {u v : V × W}
    (w : (G.tensor H).toSimpleGraph.Walk u v) :
    G.dist u.1 v.1 ≤ w.length ∧ H.dist u.2 v.2 ≤ w.length := by
  induction w with
  | nil => simp [dist_self']
  | @cons u v' v hadj w ih =>
    have hc : G.c u.1 v'.1 * H.c u.2 v'.2 ≠ 0 := hadj.2
    have h1 := G.dist_le_one_of_c_ne_zero (left_ne_zero_of_mul hc)
    have h2 := H.dist_le_one_of_c_ne_zero (right_ne_zero_of_mul hc)
    have t1 := G.dist_triangle hG u.1 v'.1 v.1
    have t2 := H.dist_triangle hH u.2 v'.2 v.2
    rw [SimpleGraph.Walk.length_cons]
    constructor <;> omega

/-- Under (LB), the distance of `G ⊗ H` is the maximum of the coordinate distances
(`eq:product-distance-balls`). -/
theorem tensor_dist (hG : G.Connected) (hH : H.Connected) {ε ε' : ℝ≥0}
    (hLG : G.DiagLB ε) (hLH : H.DiagLB ε') (x y : V × W) :
    (G.tensor H).dist x y = max (G.dist x.1 y.1) (H.dist x.2 y.2) := by
  refine le_antisymm (G.tensor_dist_le H hG hH hLG hLH x y) ?_
  obtain ⟨w, hw⟩ := SimpleGraph.Connected.exists_walk_length_eq_dist
    (G.tensor_connected H hG hH hLG hLH) x y
  have h := G.walk_tensor_proj H hG hH w
  have hw' : w.length = (G.tensor H).dist x y := hw
  exact max_le (hw' ▸ h.1) (hw' ▸ h.2)

end TensorDist2

section TensorSG

theorem sg_upper_combine {a₁ b₁ a₂ b₂ N1 N2 X1 X2 XN P1 P2 : ℝ} (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁)
    (ha₂ : 0 ≤ a₂) (hb₂ : 0 ≤ b₂) (hN1 : 0 ≤ N1) (hN2 : 0 ≤ N2) (hX1 : 0 ≤ X1) (hX2 : 0 ≤ X2)
    (hXN : XN = X1 ∨ XN = X2) (hP1 : 0 ≤ P1) (hP2 : 0 ≤ P2)
    (u1 : P1 ≤ a₁ * N1 * Real.exp (-a₂ * X1)) (u2 : P2 ≤ b₁ * N2 * Real.exp (-b₂ * X2)) :
    P1 * P2 ≤ a₁ * b₁ * (N1 * N2) * Real.exp (-min a₂ b₂ * XN) := by
  have hE : Real.exp (-a₂ * X1) * Real.exp (-b₂ * X2) ≤ Real.exp (-min a₂ b₂ * XN) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have m1 := mul_le_mul_of_nonneg_right (min_le_left a₂ b₂) hX1
    have m2 := mul_le_mul_of_nonneg_right (min_le_right a₂ b₂) hX2
    have m3 : 0 ≤ min a₂ b₂ * X1 := mul_nonneg (le_min ha₂ hb₂) hX1
    have m4 : 0 ≤ min a₂ b₂ * X2 := mul_nonneg (le_min ha₂ hb₂) hX2
    rcases hXN with h | h <;> rw [h] <;> nlinarith
  calc P1 * P2 ≤ (a₁ * N1 * Real.exp (-a₂ * X1)) * (b₁ * N2 * Real.exp (-b₂ * X2)) :=
        mul_le_mul u1 u2 hP2 (by positivity)
    _ = a₁ * b₁ * (N1 * N2) * (Real.exp (-a₂ * X1) * Real.exp (-b₂ * X2)) := by ring
    _ ≤ a₁ * b₁ * (N1 * N2) * Real.exp (-min a₂ b₂ * XN) :=
        mul_le_mul_of_nonneg_left hE (by positivity)

theorem sg_lower_combine {e e' a₃ b₃ a₄ b₄ N1 N2 X1 X2 XN S1 S2 T1 T2 : ℝ} (he : 0 ≤ e)
    (he' : 0 ≤ e') (ha₃ : 0 ≤ a₃) (hb₃ : 0 ≤ b₃) (ha₄ : 0 ≤ a₄) (hb₄ : 0 ≤ b₄) (hN1 : 0 ≤ N1)
    (hN2 : 0 ≤ N2) (hX1 : X1 ≤ XN) (hX2 : X2 ≤ XN)
    (l1 : a₃ * N1 * Real.exp (-a₄ * X1) ≤ S1) (l2 : b₃ * N2 * Real.exp (-b₄ * X2) ≤ S2)
    (s1 : e * S1 ≤ T1) (s2 : e' * S2 ≤ T2) :
    e * e' * (a₃ * b₃) * (N1 * N2) * Real.exp (-(a₄ + b₄) * XN) ≤ T1 * T2 := by
  have hE : Real.exp (-(a₄ + b₄) * XN) ≤ Real.exp (-a₄ * X1) * Real.exp (-b₄ * X2) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hX1 ha₄, mul_le_mul_of_nonneg_left hX2 hb₄]
  have hS1 : 0 ≤ S1 := le_trans (by positivity) l1
  have hS2 : 0 ≤ S2 := le_trans (by positivity) l2
  calc e * e' * (a₃ * b₃) * (N1 * N2) * Real.exp (-(a₄ + b₄) * XN)
      ≤ e * e' * (a₃ * b₃) * (N1 * N2) * (Real.exp (-a₄ * X1) * Real.exp (-b₄ * X2)) :=
        mul_le_mul_of_nonneg_left hE (by positivity)
    _ = (e * (a₃ * N1 * Real.exp (-a₄ * X1))) * (e' * (b₃ * N2 * Real.exp (-b₄ * X2))) := by
        ring
    _ ≤ (e * S1) * (e' * S2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left l1 he) (mul_le_mul_of_nonneg_left l2 he')
          (by positivity) (by positivity)
    _ ≤ T1 * T2 := mul_le_mul s1 s2 (by positivity) (le_trans (by positivity) s1)

variable {V W : Type} [DecidableEq V] [DecidableEq W] (G : WeightedGraph V) (H : WeightedGraph W)

theorem heatKernel_succ_ge_avg {ε : ℝ≥0} (hLB : G.DiagLB ε) (n : ℕ) (x y : V) :
    (ε : ℝ) / (1 + ε) * ((G.heatKernel n x y : ℝ) + G.heatKernel (n + 1) x y) ≤
      G.heatKernel (n + 1) x y := by
  have h := G.heatKernel_succ_ge hLB n x y
  have h' : (ε : ℝ) * G.heatKernel n x y ≤ G.heatKernel (n + 1) x y := by exact_mod_cast h
  have hε : (0 : ℝ) ≤ ε := ε.2
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

/-- Proposition 8.6, sub-Gaussian part: (SG_{d_f,d_w}) and (SG_{d_f',d_w}) for
connected factors with (LB) give (SG_{d_f+d_f',d_w}) for `G ⊗ H`. -/
theorem tensor_SG (hG : G.Connected) (hH : H.Connected) {ε ε' : ℝ≥0} (hLG : G.DiagLB ε)
    (hLH : H.DiagLB ε') {df₁ df₂ dw : ℝ} (h1 : G.SubGaussian df₁ dw)
    (h2 : H.SubGaussian df₂ dw) : (G.tensor H).SubGaussian (df₁ + df₂) dw := by
  obtain ⟨hdf1, hdw, a₁, a₂, a₃, a₄, ha₁, ha₂, ha₃, ha₄, up1, low1⟩ := h1
  obtain ⟨hdf2, -, b₁, b₂, b₃, b₄, hb₁, hb₂, hb₃, hb₄, up2, low2⟩ := h2
  have hγ0 : 0 ≤ dw / (dw - 1) := div_nonneg (by linarith) (by linarith)
  have hk : ∀ (n : ℕ) (x y : V × W), ((G.tensor H).heatKernel n x y : ℝ) =
      (G.heatKernel n x.1 y.1 : ℝ) * H.heatKernel n x.2 y.2 := fun n x y => by
    rw [tensor_heatKernel]
    push_cast
    ring
  have hpow : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ^ (-((df₁ + df₂) / dw)) =
      (n : ℝ) ^ (-(df₁ / dw)) * (n : ℝ) ^ (-(df₂ / dw)) := fun n hn => by
    rw [← Real.rpow_add (Nat.cast_pos.mpr (by omega))]
    congr 1
    ring
  have hX : ∀ (n : ℕ) (d e : ℕ), d ≤ e → ((d : ℝ) / (n : ℝ) ^ (1 / dw)) ^ (dw / (dw - 1)) ≤
      ((e : ℝ) / (n : ℝ) ^ (1 / dw)) ^ (dw / (dw - 1)) := fun n d e hde =>
    Real.rpow_le_rpow (by positivity)
      (div_le_div_of_nonneg_right (by exact_mod_cast hde) (by positivity)) hγ0
  refine ⟨by linarith, hdw, a₁ * b₁, min a₂ b₂, (ε : ℝ) / (1 + ε) * ((ε' : ℝ) / (1 + ε')) *
    (a₃ * b₃), a₄ + b₄, by positivity, lt_min ha₂ hb₂, ?_, by linarith, ?_, ?_⟩
  · have hε : (0 : ℝ) < ε := by exact_mod_cast hLG.1
    have hε' : (0 : ℝ) < ε' := by exact_mod_cast hLH.1
    exact mul_pos (mul_pos (div_pos hε (by linarith)) (div_pos hε' (by linarith)))
      (mul_pos ha₃ hb₃)
  · intro n hn x y
    rw [hk n x y, G.tensor_dist H hG hH hLG hLH x y, hpow n hn]
    refine sg_upper_combine ha₁.le hb₁.le ha₂.le hb₂.le (by positivity) (by positivity)
      (by positivity) (by positivity) ?_ (by positivity) (by positivity)
      (up1 n hn x.1 y.1) (up2 n hn x.2 y.2)
    rcases max_choice (G.dist x.1 y.1) (H.dist x.2 y.2) with h | h
    · left; rw [h]
    · right; rw [h]
  · intro n hn x y hdn
    rw [G.tensor_dist H hG hH hLG hLH x y] at hdn
    rw [G.tensor_dist H hG hH hLG hLH x y, hpow n hn]
    have hd1 : G.dist x.1 y.1 ≤ n := le_trans (le_max_left _ _) hdn
    have hd2 : H.dist x.2 y.2 ≤ n := le_trans (le_max_right _ _) hdn
    have h3 := sg_lower_combine (by positivity) (by positivity) ha₃.le hb₃.le ha₄.le hb₄.le
      (by positivity) (by positivity)
      (hX n _ _ (le_max_left (G.dist x.1 y.1) (H.dist x.2 y.2)))
      (hX n _ _ (le_max_right (G.dist x.1 y.1) (H.dist x.2 y.2)))
      (low1 n hn x.1 y.1 hd1) (low2 n hn x.2 y.2 hd2)
      (G.heatKernel_succ_ge_avg hLG n x.1 y.1)
      (H.heatKernel_succ_ge_avg hLH n x.2 y.2)
    refine h3.trans ?_
    rw [hk n x y, hk (n + 1) x y]
    have : (0 : ℝ) ≤ (G.heatKernel n x.1 y.1 : ℝ) * H.heatKernel n x.2 y.2 := by positivity
    linarith

end TensorSG

section TensorBE

theorem sum_eq_of_support {α : Type*} [DecidableEq α] (s t : Finset α) (f : α → ℝ)
    (hs : ∀ x ∉ s, f x = 0) (ht : ∀ x ∉ t, f x = 0) : ∑ x ∈ s, f x = ∑ x ∈ t, f x :=
  (Finset.sum_subset Finset.subset_union_left (fun x _ hx => hs x hx)).trans
    (Finset.sum_subset Finset.subset_union_right (fun x _ hx => ht x hx)).symm

variable {V W : Type} [DecidableEq V] [DecidableEq W] (G : WeightedGraph V) (H : WeightedGraph W)

theorem tensor_Pn_sum (k : ℕ) (F : V × W → ℝ) (a : V) (b : W) :
    (G.tensor H).Pn k F (a, b) = ∑ a' ∈ G.reach k a, ∑ b' ∈ H.reach k b,
      (G.transN k a a' : ℝ) * H.transN k b b' * F (a', b') := by
  rw [Pn_eq_sum, sum_eq_of_support _ (G.reach k a ×ˢ H.reach k b)]
  · rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => ?_
    rw [tensor_transN]
    push_cast
    ring
  · intro y hy
    rw [(G.tensor H).transN_eq_zero_of_not_mem_reach k _ y hy]
    simp
  · intro y hy
    rw [Finset.mem_product, not_and_or] at hy
    rw [tensor_transN]
    rcases hy with h | h
    · rw [G.transN_eq_zero_of_not_mem_reach k a y.1 h]
      simp
    · rw [H.transN_eq_zero_of_not_mem_reach k b y.2 h]
      simp

theorem tensor_Pn_fst (k : ℕ) (F : V × W → ℝ) (a : V) (b : W) :
    (G.tensor H).Pn k F (a, b) =
      ∑ b' ∈ H.reach k b, (H.transN k b b' : ℝ) * G.Pn k (fun a' => F (a', b')) a := by
  rw [tensor_Pn_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b' _ => ?_
  rw [G.Pn_eq_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a' _ => by ring

theorem tensor_Pn_snd (k : ℕ) (F : V × W → ℝ) (a : V) (b : W) :
    (G.tensor H).Pn k F (a, b) =
      ∑ a' ∈ G.reach k a, (G.transN k a a' : ℝ) * H.Pn k (fun b' => F (a', b')) b := by
  rw [tensor_Pn_sum]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [H.Pn_eq_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b' _ => by ring

theorem abs_sum_transN_sub_le {U : Type} [DecidableEq U] (K : WeightedGraph U) (k : ℕ) (u : U)
    (A B : U → ℝ) (L : ℝ) (h : ∀ z, |A z - B z| ≤ L) :
    |∑ z ∈ K.reach k u, (K.transN k u z : ℝ) * A z -
      ∑ z ∈ K.reach k u, (K.transN k u z : ℝ) * B z| ≤ L := by
  rw [← Finset.sum_sub_distrib]
  calc |∑ z ∈ K.reach k u, ((K.transN k u z : ℝ) * A z - (K.transN k u z : ℝ) * B z)|
      ≤ ∑ z ∈ K.reach k u, |(K.transN k u z : ℝ) * A z - (K.transN k u z : ℝ) * B z| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ z ∈ K.reach k u, (K.transN k u z : ℝ) * L := Finset.sum_le_sum fun z _ => by
        rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (h z) (by positivity)
    _ = L := by rw [← Finset.sum_mul, K.sum_reach_transN, one_mul]

/-- Proposition 8.6, regularity part: (wBE(κ)) for both connected factors with (LB)
gives (wBE(κ)) for `G ⊗ H` (change one coordinate at a time). -/
theorem tensor_wBE (hG : G.Connected) (hH : H.Connected) {ε ε' : ℝ≥0} (hLG : G.DiagLB ε)
    (hLH : H.DiagLB ε') {dw κ : ℝ} (hκ : 0 ≤ κ) (h1 : G.WeakBE dw κ) (h2 : H.WeakBE dw κ) :
    (G.tensor H).WeakBE dw κ := by
  obtain ⟨C1, hC1⟩ := h1
  obtain ⟨C2, hC2⟩ := h2
  refine ⟨max C1 0 + max C2 0, fun F M hM n hn x y => ?_⟩
  obtain ⟨x1, x2⟩ := x
  obtain ⟨y1, y2⟩ := y
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM (x1, x2))
  have hmono : ∀ d e : ℕ, d ≤ e → min 1 (((d : ℝ) / (n : ℝ) ^ (1 / dw)) ^ κ) ≤
      min 1 (((e : ℝ) / (n : ℝ) ^ (1 / dw)) ^ κ) := fun d e h =>
    min_le_min le_rfl (Real.rpow_le_rpow (by positivity)
      (div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)) hκ)
  have hA : |(G.tensor H).Pn n F (x1, x2) - (G.tensor H).Pn n F (y1, x2)| ≤
      C1 * min 1 (((G.dist x1 y1 : ℝ) / (n : ℝ) ^ (1 / dw)) ^ κ) * M := by
    rw [tensor_Pn_fst, tensor_Pn_fst]
    exact H.abs_sum_transN_sub_le n x2 _ _ _ fun b' =>
      hC1 (fun a' => F (a', b')) M (fun a' => hM _) n hn x1 y1
  have hB : |(G.tensor H).Pn n F (y1, x2) - (G.tensor H).Pn n F (y1, y2)| ≤
      C2 * min 1 (((H.dist x2 y2 : ℝ) / (n : ℝ) ^ (1 / dw)) ^ κ) * M := by
    rw [tensor_Pn_snd, tensor_Pn_snd]
    exact G.abs_sum_transN_sub_le n y1 _ _ _ fun a' =>
      hC2 (fun b' => F (a', b')) M (fun b' => hM _) n hn x2 y2
  rw [G.tensor_dist H hG hH hLG hLH]
  simp only
  set mN := min 1 ((((max (G.dist x1 y1) (H.dist x2 y2) : ℕ) : ℝ) / (n : ℝ) ^ (1 / dw)) ^ κ)
    with hmN
  have hm1 := hmono _ _ (le_max_left (G.dist x1 y1) (H.dist x2 y2))
  have hm2 := hmono _ _ (le_max_right (G.dist x1 y1) (H.dist x2 y2))
  have hm10 : 0 ≤ min 1 (((G.dist x1 y1 : ℝ) / (n : ℝ) ^ (1 / dw)) ^ κ) :=
    le_min zero_le_one (by positivity)
  have hm20 : 0 ≤ min 1 (((H.dist x2 y2 : ℝ) / (n : ℝ) ^ (1 / dw)) ^ κ) :=
    le_min zero_le_one (by positivity)
  have hb1 : C1 * min 1 (((G.dist x1 y1 : ℝ) / (n : ℝ) ^ (1 / dw)) ^ κ) * M ≤
      max C1 0 * mN * M := by
    apply mul_le_mul_of_nonneg_right _ hM0
    calc C1 * min 1 (((G.dist x1 y1 : ℝ) / (n : ℝ) ^ (1 / dw)) ^ κ)
        ≤ max C1 0 * min 1 (((G.dist x1 y1 : ℝ) / (n : ℝ) ^ (1 / dw)) ^ κ) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hm10
      _ ≤ max C1 0 * mN := mul_le_mul_of_nonneg_left hm1 (le_max_right _ _)
  have hb2 : C2 * min 1 (((H.dist x2 y2 : ℝ) / (n : ℝ) ^ (1 / dw)) ^ κ) * M ≤
      max C2 0 * mN * M := by
    apply mul_le_mul_of_nonneg_right _ hM0
    calc C2 * min 1 (((H.dist x2 y2 : ℝ) / (n : ℝ) ^ (1 / dw)) ^ κ)
        ≤ max C2 0 * min 1 (((H.dist x2 y2 : ℝ) / (n : ℝ) ^ (1 / dw)) ^ κ) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hm20
      _ ≤ max C2 0 * mN := mul_le_mul_of_nonneg_left hm2 (le_max_right _ _)
  calc |(G.tensor H).Pn n F (x1, x2) - (G.tensor H).Pn n F (y1, y2)|
      ≤ |(G.tensor H).Pn n F (x1, x2) - (G.tensor H).Pn n F (y1, x2)| +
        |(G.tensor H).Pn n F (y1, x2) - (G.tensor H).Pn n F (y1, y2)| := abs_sub_le _ _ _
    _ ≤ max C1 0 * mN * M + max C2 0 * mN * M := add_le_add (hA.trans hb1) (hB.trans hb2)
    _ = (max C1 0 + max C2 0) * mN * M := by ring

/-- Proposition 8.6 for two factors: if `G`, `H` are connected with (LB),
(SG_{d_f,d_w}), (SG_{d_f',d_w}) and (wBE(κ)), then `G ⊗ H` is connected with (LB),
(V_{d_f+d_f'}), (SG_{d_f+d_f',d_w}) and (wBE(κ)). Iterating gives `G^{⊗N}` with `N d_f`. -/
theorem tensor_product (hG : G.Connected) (hH : H.Connected) {ε ε' : ℝ≥0} (hLG : G.DiagLB ε)
    (hLH : H.DiagLB ε') {df₁ df₂ dw κ : ℝ} (hSG1 : G.SubGaussian df₁ dw)
    (hSG2 : H.SubGaussian df₂ dw) (hκ : 0 ≤ κ) (hw1 : G.WeakBE dw κ) (hw2 : H.WeakBE dw κ) :
    (G.tensor H).Connected ∧ (G.tensor H).DiagLB (ε * ε') ∧
      (G.tensor H).VolGrowth (df₁ + df₂) ∧ (G.tensor H).SubGaussian (df₁ + df₂) dw ∧
      (G.tensor H).WeakBE dw κ := by
  have hSG := G.tensor_SG H hG hH hLG hLH hSG1 hSG2
  have hLB := G.tensor_DiagLB H hLG hLH
  exact ⟨G.tensor_connected H hG hH hLG hLH, hLB, (G.tensor H).volGrowth_of_SG hLB hSG, hSG,
    G.tensor_wBE H hG hH hLG hLH hκ hw1 hw2⟩

end TensorBE

section TensorIneq

/-- Sobolev inequality from (wBE(κ)) (Theorem B + Corollary 2.7 (i)):
under (LB), (SG_{D,d_w}) and (wBE(κ)), `0 < κ < d_w`, for `1 ≤ p ≤ 2` with
`d_w + (p-2)κ < D`, `‖f‖_q ≤ C ‖∇_p f‖_p` with `q = pD/(D - d_w - (p-2)κ)`. -/
theorem sobolev_heat_wBE {V : Type} [DecidableEq V] (G : WeightedGraph V) (hconn : G.Connected)
    {ε : ℝ≥0} (hLB : G.DiagLB ε) {D dw κ : ℝ} (hSG : G.SubGaussian D dw) (hκ0 : 0 < κ)
    (hκ : κ < dw) (hwBE : G.WeakBE dw κ) {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2)
    (hdim : dw + (p - 2) * κ < D) :
    ∃ C : ℝ≥0, ∀ f : V → ℝ, MemEllp G.m p f →
      ellpNorm G.m (p * D / (D - dw - (p - 2) * κ)) f ≤ C * G.gradNorm p f := by
  have hdw : 2 ≤ dw := hSG.2.1
  have hdw0 : 0 < dw := by linarith
  have hp0 : 0 < p := by linarith
  have hW := G.heat_weakMonotone_beta hconn hLB hSG hdw hκ0 hκ hwBE hp1 hp2
  have hpβ : p * beta p κ dw = (dw + (p - 2) * κ) / dw := by
    unfold beta
    field_simp
  have hβ0 : 0 < beta p κ dw := by
    have : 0 < p * beta p κ dw := by
      rw [hpβ]
      apply div_pos _ hdw0
      nlinarith
    exact pos_of_mul_pos_right this hp0.le
  have hpα : p * beta p κ dw < D / dw := by
    rw [hpβ]
    exact div_lt_div_of_pos_right hdim hdw0
  obtain ⟨C, hC⟩ := G.sobolev_heat_p hLB hSG hp1 hβ0 hpα hW.propP
  have hden : 0 < D - dw - (p - 2) * κ := by linarith
  have e : p * (D / dw) / (D / dw - p * beta p κ dw) = p * D / (D - dw - (p - 2) * κ) := by
    rw [hpβ, div_sub_div_same, show D - (dw + (p - 2) * κ) = D - dw - (p - 2) * κ by ring]
    field_simp
  rw [e] at hC
  exact ⟨C, hC⟩

variable {V W : Type} [DecidableEq V] [DecidableEq W] (G : WeightedGraph V) (H : WeightedGraph W)

/-- Corollary 8.7, `eq:strongly-recurrent-product-Sobolev`, for two
factors: `‖F‖_q ≤ C ‖∇_p^{(2)} F‖_p` on `G ⊗ H` with `q = pD/(D - d_w - (p-2)κ)`,
`D = d_f + d_f'`. (For `G ⊗ G` with `κ = d_w - d_f` this is `q_{p,2}`.) -/
theorem sobolev_tensor (hG : G.Connected) (hH : H.Connected) {ε ε' : ℝ≥0}
    (hLG : G.DiagLB ε) (hLH : H.DiagLB ε') {df₁ df₂ dw κ : ℝ} (hSG1 : G.SubGaussian df₁ dw)
    (hSG2 : H.SubGaussian df₂ dw) (hκ0 : 0 < κ) (hκ : κ < dw) (hw1 : G.WeakBE dw κ)
    (hw2 : H.WeakBE dw κ) {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2)
    (hdim : dw + (p - 2) * κ < df₁ + df₂) :
    ∃ C : ℝ≥0, ∀ F : V × W → ℝ, MemEllp (G.tensor H).m p F →
      ellpNorm (G.tensor H).m (p * (df₁ + df₂) / (df₁ + df₂ - dw - (p - 2) * κ)) F ≤
        C * (G.tensor H).gradNorm p F := by
  obtain ⟨hc, hLB, -, hSG, hw⟩ := G.tensor_product H hG hH hLG hLH hSG1 hSG2 hκ0.le hw1 hw2
  exact sobolev_heat_wBE (G.tensor H) hc hLB hSG hκ0 hκ hw hp1 hp2 hdim

/-- `eq:product-set-isoperimetry` for `G ⊗ G`: if `G` is connected with (LB),
(SG_{d_f,d_w}), `d_f < d_w` and (wBE(d_w - d_f)), then `m₂(A)^{1/2} ≤ C ‖∇₁ 1_A‖₁` on
`G ⊗ G` (and `‖∇₁ 1_A‖₁ = 2 Per(A)`). -/
theorem isoperimetric_tensor_self (hG : G.Connected) {ε : ℝ≥0} (hLG : G.DiagLB ε)
    {df dw : ℝ} (hSG : G.SubGaussian df dw) (hdfw : df < dw) (hw : G.WeakBE dw (dw - df)) :
    ∃ C : ℝ≥0, ∀ A : Finset (V × V),
      ENNReal.ofReal ((∑ x ∈ A, ((G.tensor G).m x : ℝ)) ^ ((1 : ℝ) / 2)) ≤
        C * (G.tensor G).gradNorm 1 (fun x => if x ∈ A then 1 else 0) := by
  have hdf : 0 < df := hSG.1
  have hdw0 : 0 < dw := by linarith [hSG.2.1]
  obtain ⟨-, hLB, -, hSG2, hw2⟩ := G.tensor_product G hG hG hLG hLG hSG hSG
    (by linarith : (0 : ℝ) ≤ dw - df) hw hw
  have h := (G.tensor G).isoperimetric_heat hLB hSG2 (by linarith : (0 : ℝ) < dw - df)
    (by linarith : dw - df < dw) (WeakBE.edgeSmoothing (G.tensor G) hdw0 hw2)
    (by linarith : dw - (dw - df) < df + df)
  have e : (df + df - dw + (dw - df)) / (df + df) = (1 : ℝ) / 2 := by
    field_simp
    ring
  rw [e] at h
  exact h

end TensorIneq

section TensorCrit

theorem tsum_prod' {V W : Type} (f : V × W → ℝ≥0∞) : ∑' x, f x = ∑' a, ∑' b, f (a, b) :=
  tsum_prod (f := fun a b => f (a, b))

variable {V W : Type} [DecidableEq V] [DecidableEq W] (G : WeightedGraph V) (H : WeightedGraph W)

theorem NH_rpow_eq' {U : Type} [DecidableEq U] (K : WeightedGraph U) {p : ℝ} (hp : 0 < p)
    (n : ℕ) (f : U → ℝ) : K.NH p n f ^ p =
      ∑' x, ∑' y, ENNReal.ofReal |f x - f y| ^ p * ((K.transN n x y : ℝ≥0∞) * K.m x) := by
  rw [K.NH_rpow_eq hp]
  simp_rw [heatK_mul_m_mul_m]

theorem gradNorm_rpow_eq {U : Type} (K : WeightedGraph U) {p : ℝ} (hp : 0 < p) (f : U → ℝ) :
    K.gradNorm p f ^ p = ∑' x, ∑' y, (K.c x y : ℝ≥0∞) * ENNReal.ofReal |f x - f y| ^ p := by
  rw [gradNorm, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]

theorem tsum_m_mul_transN {U : Type} [DecidableEq U] (K : WeightedGraph U) (n : ℕ) (y : U) :
    ∑' x, (K.m x : ℝ≥0∞) * K.transN n x y = K.m y := by
  simp_rw [K.m_mul_transN n _ y]
  rw [ENNReal.tsum_mul_left, K.tsum_transN, mul_one]

/-- Coordinate telescoping and Minkowski (proof of Proposition 7.9):
`𝒩^{G⊗H}_{p,n}(F) ≤ (∑_b m'(b) 𝒩^G_{p,n}(F(·,b))^p)^{1/p} + (∑_a m(a) 𝒩^H_{p,n}(F(a,·))^p)^{1/p}`. -/
theorem tensor_NH_le {p : ℝ} (hp : 1 ≤ p) (n : ℕ) (F : V × W → ℝ) :
    (G.tensor H).NH p n F ≤
      (∑' b, (H.m b : ℝ≥0∞) * G.NH p n (fun a => F (a, b)) ^ p) ^ (1 / p) +
        (∑' a, (G.m a : ℝ≥0∞) * H.NH p n (fun b => F (a, b)) ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  have hq : 0 ≤ 1 / p := (one_div_pos.mpr hp0).le
  have hpow : ∀ c w : ℝ≥0∞, (c * w ^ (1 / p)) ^ p = c ^ p * w := fun c w => by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
      ENNReal.rpow_one]
  obtain ⟨w, hw⟩ : ∃ w : V × W → V × W → ℝ≥0∞, ∀ x y,
      w x y = ((G.tensor H).transN n x y : ℝ≥0∞) * (G.tensor H).m x := ⟨_, fun _ _ => rfl⟩
  have hwE : ∀ x y, w x y = (G.transN n x.1 y.1 : ℝ≥0∞) * H.transN n x.2 y.2 *
      ((G.m x.1 : ℝ≥0∞) * H.m x.2) := fun x y => by
    rw [hw, tensor_transN, tensor_m, ENNReal.coe_mul, ENNReal.coe_mul]
  have hNH : (G.tensor H).NH p n F =
      (∑' x, ∑' y, ENNReal.ofReal |F x - F y| ^ p * w x y) ^ (1 / p) := by
    simp_rw [hw]
    rw [← (G.tensor H).NH_rpow_eq' hp0, ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne',
      ENNReal.rpow_one]
  have hle : ∀ x y, ENNReal.ofReal |F x - F y| ^ p * w x y ≤
      (ENNReal.ofReal |F x - F (y.1, x.2)| * w x y ^ (1 / p) +
        ENNReal.ofReal |F (y.1, x.2) - F y| * w x y ^ (1 / p)) ^ p := by
    intro x y
    rw [← add_mul, hpow]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply ENNReal.rpow_le_rpow _ hp0.le
    rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    calc |F x - F y| = |(F x - F (y.1, x.2)) + (F (y.1, x.2) - F y)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
  have hA : ∑' x, ∑' y, ENNReal.ofReal |F x - F (y.1, x.2)| ^ p * w x y =
      ∑' b, (H.m b : ℝ≥0∞) * G.NH p n (fun a => F (a, b)) ^ p := by
    simp_rw [hwE, G.NH_rpow_eq' hp0]
    simp_rw [tsum_prod']
    rw [tsum_comm]
    refine tsum_congr fun b => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun a => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun a' => ?_
    have e : ∀ b', ENNReal.ofReal |F (a, b) - F (a', b)| ^ p *
        ((G.transN n a a' : ℝ≥0∞) * H.transN n b b' * ((G.m a : ℝ≥0∞) * H.m b)) =
        ((H.m b : ℝ≥0∞) * (ENNReal.ofReal |F (a, b) - F (a', b)| ^ p *
          ((G.transN n a a' : ℝ≥0∞) * G.m a))) * H.transN n b b' := fun b' => by ring
    rw [tsum_congr e, ENNReal.tsum_mul_left, H.tsum_transN, mul_one]
  have hB : ∑' x, ∑' y, ENNReal.ofReal |F (y.1, x.2) - F y| ^ p * w x y =
      ∑' a, (G.m a : ℝ≥0∞) * H.NH p n (fun b => F (a, b)) ^ p := by
    simp_rw [hwE, H.NH_rpow_eq' hp0]
    simp_rw [tsum_prod']
    calc ∑' a, ∑' b, ∑' a', ∑' b', ENNReal.ofReal |F (a', b) - F (a', b')| ^ p *
          ((G.transN n a a' : ℝ≥0∞) * H.transN n b b' * ((G.m a : ℝ≥0∞) * H.m b))
        = ∑' a, ∑' a', ∑' b, ∑' b', ENNReal.ofReal |F (a', b) - F (a', b')| ^ p *
          ((G.transN n a a' : ℝ≥0∞) * H.transN n b b' * ((G.m a : ℝ≥0∞) * H.m b)) :=
          tsum_congr fun a => tsum_comm
      _ = ∑' a', ∑' a, ∑' b, ∑' b', ENNReal.ofReal |F (a', b) - F (a', b')| ^ p *
          ((G.transN n a a' : ℝ≥0∞) * H.transN n b b' * ((G.m a : ℝ≥0∞) * H.m b)) :=
          tsum_comm
      _ = ∑' a', ∑' b, ∑' a, ∑' b', ENNReal.ofReal |F (a', b) - F (a', b')| ^ p *
          ((G.transN n a a' : ℝ≥0∞) * H.transN n b b' * ((G.m a : ℝ≥0∞) * H.m b)) :=
          tsum_congr fun a' => tsum_comm
      _ = ∑' a', ∑' b, ∑' b', ∑' a, ENNReal.ofReal |F (a', b) - F (a', b')| ^ p *
          ((G.transN n a a' : ℝ≥0∞) * H.transN n b b' * ((G.m a : ℝ≥0∞) * H.m b)) :=
          tsum_congr fun a' => tsum_congr fun b => tsum_comm
      _ = _ := by
          refine tsum_congr fun a' => ?_
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun b => ?_
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun b' => ?_
          have e : ∀ a, ENNReal.ofReal |F (a', b) - F (a', b')| ^ p *
              ((G.transN n a a' : ℝ≥0∞) * H.transN n b b' * ((G.m a : ℝ≥0∞) * H.m b)) =
              (ENNReal.ofReal |F (a', b) - F (a', b')| ^ p *
                ((H.transN n b b' : ℝ≥0∞) * H.m b)) * ((G.m a : ℝ≥0∞) * G.transN n a a') :=
            fun a => by ring
          rw [tsum_congr e, ENNReal.tsum_mul_left, G.tsum_m_mul_transN]
          ring
  rw [hNH]
  calc (∑' x, ∑' y, ENNReal.ofReal |F x - F y| ^ p * w x y) ^ (1 / p)
      ≤ (∑' x, ∑' y, (ENNReal.ofReal |F x - F (y.1, x.2)| * w x y ^ (1 / p) +
          ENNReal.ofReal |F (y.1, x.2) - F y| * w x y ^ (1 / p)) ^ p) ^ (1 / p) :=
        ENNReal.rpow_le_rpow (tsum_le_tsum fun x => tsum_le_tsum fun y => hle x y) hq
    _ ≤ (∑' x, ∑' y, (ENNReal.ofReal |F x - F (y.1, x.2)| * w x y ^ (1 / p)) ^ p) ^ (1 / p) +
        (∑' x, ∑' y, (ENNReal.ofReal |F (y.1, x.2) - F y| * w x y ^ (1 / p)) ^ p) ^ (1 / p) := by
        rw [tsum_tsum_eq_prod (fun x y => (ENNReal.ofReal |F x - F (y.1, x.2)| * w x y ^ (1 / p) +
            ENNReal.ofReal |F (y.1, x.2) - F y| * w x y ^ (1 / p)) ^ p),
          tsum_tsum_eq_prod (fun x y => (ENNReal.ofReal |F x - F (y.1, x.2)| * w x y ^ (1 / p)) ^ p),
          tsum_tsum_eq_prod (fun x y => (ENNReal.ofReal |F (y.1, x.2) - F y| * w x y ^ (1 / p)) ^ p)]
        exact tsum_Lp_add_le hp _ _
    _ = _ := by
        simp_rw [hpow]
        rw [hA, hB]

theorem tsum_weighted_rpow_le {U : Type} {p : ℝ} (hp : 0 < p) (μ N gr : U → ℝ≥0∞) (c : ℝ≥0∞)
    (h : ∀ u, N u ≤ c * gr u) :
    (∑' u, μ u * N u ^ p) ^ (1 / p) ≤ c * (∑' u, μ u * gr u ^ p) ^ (1 / p) := by
  have hq : 0 ≤ 1 / p := (one_div_pos.mpr hp).le
  have h1 : ∑' u, μ u * N u ^ p ≤ c ^ p * ∑' u, μ u * gr u ^ p := by
    rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun u => ?_
    calc μ u * N u ^ p ≤ μ u * (c * gr u) ^ p :=
          mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow (h u) hp.le) (by positivity)
      _ = c ^ p * (μ u * gr u ^ p) := by rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le]; ring
  calc (∑' u, μ u * N u ^ p) ^ (1 / p) ≤ (c ^ p * ∑' u, μ u * gr u ^ p) ^ (1 / p) :=
        ENNReal.rpow_le_rpow h1 hq
    _ = c * (∑' u, μ u * gr u ^ p) ^ (1 / p) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hq, ← ENNReal.rpow_mul, mul_one_div_cancel hp.ne',
          ENNReal.rpow_one]

omit [DecidableEq V] [DecidableEq W] in
theorem tensor_gradNorm_fst {ε' : ℝ≥0} (hLH : H.DiagLB ε') {p : ℝ} (hp : 0 < p)
    (F : V × W → ℝ) :
    (ε' : ℝ≥0∞) * ∑' b, (H.m b : ℝ≥0∞) * G.gradNorm p (fun a => F (a, b)) ^ p ≤
      (G.tensor H).gradNorm p F ^ p := by
  have hcb : ∀ b, (ε' : ℝ≥0∞) * H.m b ≤ H.c b b := fun b => by
    rw [← H.m_mul_trans b b, ENNReal.coe_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hLH.2 b) (by positivity)
  rw [(G.tensor H).gradNorm_rpow_eq hp]
  simp_rw [G.gradNorm_rpow_eq hp, tsum_prod', tensor_c]
  calc _ = ∑' a, ∑' b, ∑' a', (ε' : ℝ≥0∞) * ((H.m b : ℝ≥0∞) * ((G.c a a' : ℝ≥0∞) *
          ENNReal.ofReal |F (a, b) - F (a', b)| ^ p)) := by
        simp_rw [← ENNReal.tsum_mul_left]
        exact tsum_comm
    _ ≤ ∑' a, ∑' b, ∑' a', ((G.c a a' * H.c b b : ℝ≥0) : ℝ≥0∞) *
          ENNReal.ofReal |F (a, b) - F (a', b)| ^ p :=
        tsum_le_tsum fun a => tsum_le_tsum fun b => tsum_le_tsum fun a' => by
          rw [ENNReal.coe_mul]
          calc (ε' : ℝ≥0∞) * ((H.m b : ℝ≥0∞) * ((G.c a a' : ℝ≥0∞) *
                ENNReal.ofReal |F (a, b) - F (a', b)| ^ p))
              = (G.c a a' : ℝ≥0∞) * ((ε' : ℝ≥0∞) * H.m b) *
                  ENNReal.ofReal |F (a, b) - F (a', b)| ^ p := by ring
            _ ≤ (G.c a a' : ℝ≥0∞) * H.c b b * ENNReal.ofReal |F (a, b) - F (a', b)| ^ p := by
                gcongr
                exact hcb b
    _ ≤ _ := tsum_le_tsum fun a => tsum_le_tsum fun b => tsum_le_tsum fun a' =>
        le_tsum (f := fun b' => ((G.c a a' * H.c b b' : ℝ≥0) : ℝ≥0∞) *
          ENNReal.ofReal |F (a, b) - F (a', b')| ^ p) b

omit [DecidableEq V] [DecidableEq W] in
theorem tensor_gradNorm_snd {ε : ℝ≥0} (hLG : G.DiagLB ε) {p : ℝ} (hp : 0 < p)
    (F : V × W → ℝ) :
    (ε : ℝ≥0∞) * ∑' a, (G.m a : ℝ≥0∞) * H.gradNorm p (fun b => F (a, b)) ^ p ≤
      (G.tensor H).gradNorm p F ^ p := by
  have hca : ∀ a, (ε : ℝ≥0∞) * G.m a ≤ G.c a a := fun a => by
    rw [← G.m_mul_trans a a, ENNReal.coe_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hLG.2 a) (by positivity)
  rw [(G.tensor H).gradNorm_rpow_eq hp]
  simp_rw [H.gradNorm_rpow_eq hp, tsum_prod', tensor_c]
  calc _ = ∑' a, ∑' b, ∑' b', (ε : ℝ≥0∞) * ((G.m a : ℝ≥0∞) * ((H.c b b' : ℝ≥0∞) *
          ENNReal.ofReal |F (a, b) - F (a, b')| ^ p)) := by
        simp_rw [← ENNReal.tsum_mul_left]
    _ ≤ ∑' a, ∑' b, ∑' b', ((G.c a a * H.c b b' : ℝ≥0) : ℝ≥0∞) *
          ENNReal.ofReal |F (a, b) - F (a, b')| ^ p :=
        tsum_le_tsum fun a => tsum_le_tsum fun b => tsum_le_tsum fun b' => by
          rw [ENNReal.coe_mul]
          calc (ε : ℝ≥0∞) * ((G.m a : ℝ≥0∞) * ((H.c b b' : ℝ≥0∞) *
                ENNReal.ofReal |F (a, b) - F (a, b')| ^ p))
              = ((ε : ℝ≥0∞) * G.m a) * H.c b b' *
                  ENNReal.ofReal |F (a, b) - F (a, b')| ^ p := by ring
            _ ≤ (G.c a a : ℝ≥0∞) * H.c b b' * ENNReal.ofReal |F (a, b) - F (a, b')| ^ p := by
                gcongr
                exact hca a
    _ ≤ _ := tsum_le_tsum fun a => tsum_le_tsum fun b =>
        le_tsum (f := fun a' => ∑' b', ((G.c a a' * H.c b b' : ℝ≥0) : ℝ≥0∞) *
          ENNReal.ofReal |F (a, b) - F (a', b')| ^ p) a

/-- Proposition 7.9, first half (heat kernel functionals): under (LB) on both
factors, an exponent admissible for `G` and for `H` is admissible for `G ⊗ H`. -/
theorem propP_tensor {ε ε' : ℝ≥0} (hLG : G.DiagLB ε) (hLH : H.DiagLB ε') {p α : ℝ}
    (hp : 1 ≤ p) (hPG : PropP G.m G.heatK p α) (hPH : PropP H.m H.heatK p α) :
    PropP (G.tensor H).m (G.tensor H).heatK p α := by
  have hp0 : 0 < p := by linarith
  have hq : 0 < 1 / p := one_div_pos.mpr hp0
  obtain ⟨C1, hC1⟩ := hPG
  obtain ⟨C2, hC2⟩ := hPH
  have hε0 : (ε : ℝ≥0∞) ≠ 0 := by exact_mod_cast hLG.1.ne'
  have hε'0 : (ε' : ℝ≥0∞) ≠ 0 := by exact_mod_cast hLH.1.ne'
  set K' : ℝ≥0∞ := (max C1 C2 : ℝ≥0∞) *
    (((ε' : ℝ≥0∞)⁻¹) ^ (1 / p) + ((ε : ℝ≥0∞)⁻¹) ^ (1 / p)) with hK'
  have hK'top : K' ≠ ⊤ := by
    apply ENNReal.mul_ne_top ENNReal.coe_ne_top
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.rpow_ne_top_of_nonneg hq.le
      (ENNReal.inv_ne_top.mpr hε'0), ENNReal.rpow_ne_top_of_nonneg hq.le
      (ENNReal.inv_ne_top.mpr hε0)⟩
  refine ⟨K'.toNNReal, fun F hF r hr => ?_⟩
  rw [ENNReal.coe_toNNReal hK'top]
  show (G.tensor H).NH p r F ≤ K' * (r : ℝ≥0∞) ^ α * (G.tensor H).NH p 1 F
  rw [(G.tensor H).NH_one hp0]
  have hFsum : ∑' x, ENNReal.ofReal |F x| ^ p * ((G.tensor H).m x : ℝ≥0∞) < ⊤ := by
    have h := hF
    unfold MemEllp ellpNorm at h
    exact (ENNReal.rpow_lt_top_iff_of_pos hq).mp h
  have hsec1 : ∀ b, MemEllp G.m p (fun a => F (a, b)) := by
    intro b
    unfold MemEllp ellpNorm
    have h1 : (H.m b : ℝ≥0∞) * ∑' a, ENNReal.ofReal |F (a, b)| ^ p * (G.m a : ℝ≥0∞) ≤
        ∑' x, ENNReal.ofReal |F x| ^ p * ((G.tensor H).m x : ℝ≥0∞) := by
      rw [tsum_prod', tsum_comm, ← ENNReal.tsum_mul_left]
      refine le_trans (le_of_eq (tsum_congr fun a => ?_))
        (le_tsum (f := fun b' => ∑' a, ENNReal.ofReal |F (a, b')| ^ p *
          ((G.tensor H).m (a, b') : ℝ≥0∞)) b)
      rw [tensor_m, ENNReal.coe_mul]
      ring
    have hmb : (H.m b : ℝ≥0∞) ≠ 0 := by exact_mod_cast (H.m_pos b).ne'
    exact ENNReal.rpow_lt_top_of_nonneg hq.le
      (ENNReal.lt_top_of_mul_ne_top_right (h1.trans_lt hFsum).ne hmb).ne
  have hsec2 : ∀ a, MemEllp H.m p (fun b => F (a, b)) := by
    intro a
    unfold MemEllp ellpNorm
    have h1 : (G.m a : ℝ≥0∞) * ∑' b, ENNReal.ofReal |F (a, b)| ^ p * (H.m b : ℝ≥0∞) ≤
        ∑' x, ENNReal.ofReal |F x| ^ p * ((G.tensor H).m x : ℝ≥0∞) := by
      rw [tsum_prod', ← ENNReal.tsum_mul_left]
      refine le_trans (le_of_eq (tsum_congr fun b => ?_))
        (le_tsum (f := fun a' => ∑' b, ENNReal.ofReal |F (a', b)| ^ p *
          ((G.tensor H).m (a', b) : ℝ≥0∞)) a)
      rw [tensor_m, ENNReal.coe_mul]
      ring
    have hma : (G.m a : ℝ≥0∞) ≠ 0 := by exact_mod_cast (G.m_pos a).ne'
    exact ENNReal.rpow_lt_top_of_nonneg hq.le
      (ENNReal.lt_top_of_mul_ne_top_right (h1.trans_lt hFsum).ne hma).ne
  set c : ℝ≥0∞ := (max C1 C2 : ℝ≥0∞) * (r : ℝ≥0∞) ^ α with hc
  have hA : ∀ b, G.NH p r (fun a => F (a, b)) ≤ c * G.gradNorm p (fun a => F (a, b)) := by
    intro b
    have h := hC1 _ (hsec1 b) r hr
    rw [← G.NH_one hp0]
    calc G.NH p r (fun a => F (a, b)) ≤ C1 * (r : ℝ≥0∞) ^ α * G.NH p 1 (fun a => F (a, b)) := h
      _ ≤ c * G.NH p 1 (fun a => F (a, b)) := by
          rw [hc]
          gcongr
          exact_mod_cast le_max_left C1 C2
  have hB : ∀ a, H.NH p r (fun b => F (a, b)) ≤ c * H.gradNorm p (fun b => F (a, b)) := by
    intro a
    have h := hC2 _ (hsec2 a) r hr
    rw [← H.NH_one hp0]
    calc H.NH p r (fun b => F (a, b)) ≤ C2 * (r : ℝ≥0∞) ^ α * H.NH p 1 (fun b => F (a, b)) := h
      _ ≤ c * H.NH p 1 (fun b => F (a, b)) := by
          rw [hc]
          gcongr
          exact_mod_cast le_max_right C1 C2
  set g := (G.tensor H).gradNorm p F with hg
  have hS1 : ∑' b, (H.m b : ℝ≥0∞) * G.gradNorm p (fun a => F (a, b)) ^ p ≤
      (ε' : ℝ≥0∞)⁻¹ * g ^ p := by
    have h := G.tensor_gradNorm_fst H hLH hp0 F
    calc ∑' b, (H.m b : ℝ≥0∞) * G.gradNorm p (fun a => F (a, b)) ^ p
        = (ε' : ℝ≥0∞)⁻¹ * ((ε' : ℝ≥0∞) *
            ∑' b, (H.m b : ℝ≥0∞) * G.gradNorm p (fun a => F (a, b)) ^ p) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hε'0 ENNReal.coe_ne_top, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)
  have hS2 : ∑' a, (G.m a : ℝ≥0∞) * H.gradNorm p (fun b => F (a, b)) ^ p ≤
      (ε : ℝ≥0∞)⁻¹ * g ^ p := by
    have h := G.tensor_gradNorm_snd H hLG hp0 F
    calc ∑' a, (G.m a : ℝ≥0∞) * H.gradNorm p (fun b => F (a, b)) ^ p
        = (ε : ℝ≥0∞)⁻¹ * ((ε : ℝ≥0∞) *
            ∑' a, (G.m a : ℝ≥0∞) * H.gradNorm p (fun b => F (a, b)) ^ p) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hε0 ENNReal.coe_ne_top, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)
  have hroot : ∀ e : ℝ≥0∞, (e * g ^ p) ^ (1 / p) = e ^ (1 / p) * g := fun e => by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le, ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne',
      ENNReal.rpow_one]
  calc (G.tensor H).NH p r F
      ≤ (∑' b, (H.m b : ℝ≥0∞) * G.NH p r (fun a => F (a, b)) ^ p) ^ (1 / p) +
        (∑' a, (G.m a : ℝ≥0∞) * H.NH p r (fun b => F (a, b)) ^ p) ^ (1 / p) :=
        G.tensor_NH_le H hp r F
    _ ≤ c * (∑' b, (H.m b : ℝ≥0∞) * G.gradNorm p (fun a => F (a, b)) ^ p) ^ (1 / p) +
        c * (∑' a, (G.m a : ℝ≥0∞) * H.gradNorm p (fun b => F (a, b)) ^ p) ^ (1 / p) :=
        add_le_add (tsum_weighted_rpow_le hp0 _ _ _ c hA) (tsum_weighted_rpow_le hp0 _ _ _ c hB)
    _ ≤ c * ((ε' : ℝ≥0∞)⁻¹ * g ^ p) ^ (1 / p) + c * ((ε : ℝ≥0∞)⁻¹ * g ^ p) ^ (1 / p) :=
        add_le_add (mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow hS1 hq.le) (by positivity))
          (mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow hS2 hq.le) (by positivity))
    _ = K' * (r : ℝ≥0∞) ^ α * g := by
        rw [hroot, hroot, hK', hc]
        ring

theorem wsum_Lp_le {ι : Type*} {p : ℝ} (hp : 1 ≤ p) (w : ι → ℝ≥0∞) (a b c : ι → ℝ)
    (h : ∀ i, |a i| ≤ |b i| + |c i|) :
    (∑' i, ENNReal.ofReal |a i| ^ p * w i) ^ (1 / p) ≤
      (∑' i, ENNReal.ofReal |b i| ^ p * w i) ^ (1 / p) +
        (∑' i, ENNReal.ofReal |c i| ^ p * w i) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  have hq : 0 ≤ 1 / p := (one_div_pos.mpr hp0).le
  have hpow : ∀ c w : ℝ≥0∞, (c * w ^ (1 / p)) ^ p = c ^ p * w := fun c w => by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
      ENNReal.rpow_one]
  have hle : ∀ i, ENNReal.ofReal |a i| ^ p * w i ≤
      (ENNReal.ofReal |b i| * w i ^ (1 / p) + ENNReal.ofReal |c i| * w i ^ (1 / p)) ^ p := by
    intro i
    rw [← add_mul, hpow]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply ENNReal.rpow_le_rpow _ hp0.le
    rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (h i)
  calc (∑' i, ENNReal.ofReal |a i| ^ p * w i) ^ (1 / p)
      ≤ (∑' i, (ENNReal.ofReal |b i| * w i ^ (1 / p) +
          ENNReal.ofReal |c i| * w i ^ (1 / p)) ^ p) ^ (1 / p) :=
        ENNReal.rpow_le_rpow (tsum_le_tsum hle) hq
    _ ≤ (∑' i, (ENNReal.ofReal |b i| * w i ^ (1 / p)) ^ p) ^ (1 / p) +
        (∑' i, (ENNReal.ofReal |c i| * w i ^ (1 / p)) ^ p) ^ (1 / p) := tsum_Lp_add_le hp _ _
    _ = _ := by simp_rw [hpow]

theorem ofReal_abs_mul_rpow {p : ℝ} (hp : 0 < p) (s t : ℝ) :
    ENNReal.ofReal |s * t| ^ p = ENNReal.ofReal |s| ^ p * ENNReal.ofReal |t| ^ p := by
  rw [abs_mul, ENNReal.ofReal_mul (abs_nonneg _), ENNReal.mul_rpow_of_nonneg _ _ hp.le]

theorem ellpNorm_rpow {U : Type} (μ : U → ℝ≥0) {p : ℝ} (hp : 0 < p) (f : U → ℝ) :
    ellpNorm μ p f ^ p = ∑' x, ENNReal.ofReal |f x| ^ p * (μ x : ℝ≥0∞) := by
  rw [ellpNorm, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]

/-- The two coordinate pieces of `f ⊗ h`: `(f(x) - f(y)) h(x')` and `f(y)(h(x') - h(y'))`. -/
theorem tensor_piece_u {p : ℝ} (hp : 0 < p) (n : ℕ) (f : V → ℝ) (h : W → ℝ) :
    ∑' x : V × W, ∑' y : V × W, ENNReal.ofReal |(f x.1 - f y.1) * h x.2| ^ p *
      ((G.transN n x.1 y.1 : ℝ≥0∞) * H.transN n x.2 y.2 * ((G.m x.1 : ℝ≥0∞) * H.m x.2)) =
      G.NH p n f ^ p * ellpNorm H.m p h ^ p := by
  rw [G.NH_rpow_eq' hp, ellpNorm_rpow _ hp, ← ENNReal.tsum_mul_right]
  simp_rw [tsum_prod', ofReal_abs_mul_rpow hp]
  refine tsum_congr fun a => ?_
  calc ∑' b, ∑' a', ∑' b', ENNReal.ofReal |f a - f a'| ^ p * ENNReal.ofReal |h b| ^ p *
        ((G.transN n a a' : ℝ≥0∞) * H.transN n b b' * ((G.m a : ℝ≥0∞) * H.m b))
      = ∑' b, ∑' a', ENNReal.ofReal |f a - f a'| ^ p * ((G.transN n a a' : ℝ≥0∞) * G.m a) *
          (ENNReal.ofReal |h b| ^ p * (H.m b : ℝ≥0∞)) := by
        refine tsum_congr fun b => tsum_congr fun a' => ?_
        have e : ∀ b', ENNReal.ofReal |f a - f a'| ^ p * ENNReal.ofReal |h b| ^ p *
            ((G.transN n a a' : ℝ≥0∞) * H.transN n b b' * ((G.m a : ℝ≥0∞) * H.m b)) =
            (ENNReal.ofReal |f a - f a'| ^ p * ((G.transN n a a' : ℝ≥0∞) * G.m a) *
              (ENNReal.ofReal |h b| ^ p * (H.m b : ℝ≥0∞))) * H.transN n b b' :=
          fun b' => by ring
        rw [tsum_congr e, ENNReal.tsum_mul_left, H.tsum_transN, mul_one]
    _ = ∑' a', ∑' b, ENNReal.ofReal |f a - f a'| ^ p * ((G.transN n a a' : ℝ≥0∞) * G.m a) *
          (ENNReal.ofReal |h b| ^ p * (H.m b : ℝ≥0∞)) := tsum_comm
    _ = _ := by
        rw [← ENNReal.tsum_mul_right]
        refine tsum_congr fun a' => ?_
        rw [ENNReal.tsum_mul_left]

theorem tensor_piece_v {p : ℝ} (hp : 0 < p) (n : ℕ) (f : V → ℝ) (h : W → ℝ) :
    ∑' x : V × W, ∑' y : V × W, ENNReal.ofReal |f y.1 * (h x.2 - h y.2)| ^ p *
      ((G.transN n x.1 y.1 : ℝ≥0∞) * H.transN n x.2 y.2 * ((G.m x.1 : ℝ≥0∞) * H.m x.2)) =
      ellpNorm G.m p f ^ p * H.NH p n h ^ p := by
  rw [H.NH_rpow_eq' hp, ellpNorm_rpow _ hp, ← ENNReal.tsum_mul_right]
  simp_rw [tsum_prod', ofReal_abs_mul_rpow hp]
  calc ∑' a, ∑' b, ∑' a', ∑' b', ENNReal.ofReal |f a'| ^ p * ENNReal.ofReal |h b - h b'| ^ p *
        ((G.transN n a a' : ℝ≥0∞) * H.transN n b b' * ((G.m a : ℝ≥0∞) * H.m b))
      = ∑' a, ∑' a', ∑' b, ∑' b', ENNReal.ofReal |f a'| ^ p * ENNReal.ofReal |h b - h b'| ^ p *
        ((G.transN n a a' : ℝ≥0∞) * H.transN n b b' * ((G.m a : ℝ≥0∞) * H.m b)) :=
        tsum_congr fun a => tsum_comm
    _ = ∑' a', ∑' a, ∑' b, ∑' b', ENNReal.ofReal |f a'| ^ p * ENNReal.ofReal |h b - h b'| ^ p *
        ((G.transN n a a' : ℝ≥0∞) * H.transN n b b' * ((G.m a : ℝ≥0∞) * H.m b)) :=
        tsum_comm
    _ = ∑' a', ∑' b, ∑' a, ∑' b', ENNReal.ofReal |f a'| ^ p * ENNReal.ofReal |h b - h b'| ^ p *
        ((G.transN n a a' : ℝ≥0∞) * H.transN n b b' * ((G.m a : ℝ≥0∞) * H.m b)) :=
        tsum_congr fun a' => tsum_comm
    _ = ∑' a', ∑' b, ∑' b', ∑' a, ENNReal.ofReal |f a'| ^ p * ENNReal.ofReal |h b - h b'| ^ p *
        ((G.transN n a a' : ℝ≥0∞) * H.transN n b b' * ((G.m a : ℝ≥0∞) * H.m b)) :=
        tsum_congr fun a' => tsum_congr fun b => tsum_comm
    _ = _ := by
        refine tsum_congr fun a' => ?_
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun b => ?_
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun b' => ?_
        have e : ∀ a, ENNReal.ofReal |f a'| ^ p * ENNReal.ofReal |h b - h b'| ^ p *
            ((G.transN n a a' : ℝ≥0∞) * H.transN n b b' * ((G.m a : ℝ≥0∞) * H.m b)) =
            (ENNReal.ofReal |f a'| ^ p * ENNReal.ofReal |h b - h b'| ^ p *
              ((H.transN n b b' : ℝ≥0∞) * H.m b)) * ((G.m a : ℝ≥0∞) * G.transN n a a') :=
          fun a => by ring
        rw [tsum_congr e, ENNReal.tsum_mul_left, G.tsum_m_mul_transN]
        ring

theorem tensor_NH_eq_w {p : ℝ} (hp : 0 < p) (n : ℕ) (F : V × W → ℝ) :
    (G.tensor H).NH p n F = (∑' x : V × W, ∑' y : V × W, ENNReal.ofReal |F x - F y| ^ p *
      ((G.transN n x.1 y.1 : ℝ≥0∞) * H.transN n x.2 y.2 * ((G.m x.1 : ℝ≥0∞) * H.m x.2))) ^
        (1 / p) := by
  have h1 := (G.tensor H).NH_rpow_eq' hp n F
  have h2 : ∑' x : V × W, ∑' y : V × W, ENNReal.ofReal |F x - F y| ^ p *
      (((G.tensor H).transN n x y : ℝ≥0∞) * (G.tensor H).m x) =
      ∑' x : V × W, ∑' y : V × W, ENNReal.ofReal |F x - F y| ^ p *
      ((G.transN n x.1 y.1 : ℝ≥0∞) * H.transN n x.2 y.2 * ((G.m x.1 : ℝ≥0∞) * H.m x.2)) := by
    refine tsum_congr fun x => tsum_congr fun y => ?_
    rw [tensor_transN, tensor_m, ENNReal.coe_mul, ENNReal.coe_mul]
  rw [h2] at h1
  rw [← h1, ← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]

theorem tsum_tsum_eq_prod' {U : Type} (F : U → U → ℝ≥0∞) :
    ∑' x, ∑' y, F x y = ∑' q : U × U, F q.1 q.2 := tsum_tsum_eq_prod F

/-- `𝒩^{G⊗H}_{p,n}(f ⊗ h) ≤ 𝒩^G_{p,n}(f) ‖h‖_p + ‖f‖_p 𝒩^H_{p,n}(h)` and
`𝒩^G_{p,n}(f) ‖h‖_p ≤ 𝒩^{G⊗H}_{p,n}(f ⊗ h) + ‖f‖_p 𝒩^H_{p,n}(h)`. -/
theorem tensor_NH_prod_bounds {p : ℝ} (hp : 1 ≤ p) (n : ℕ) (f : V → ℝ) (h : W → ℝ) :
    (G.tensor H).NH p n (fun x => f x.1 * h x.2) ≤
        G.NH p n f * ellpNorm H.m p h + ellpNorm G.m p f * H.NH p n h ∧
      G.NH p n f * ellpNorm H.m p h ≤
        (G.tensor H).NH p n (fun x => f x.1 * h x.2) + ellpNorm G.m p f * H.NH p n h := by
  have hp0 : 0 < p := by linarith
  have hq : 0 < 1 / p := one_div_pos.mpr hp0
  set w : (V × W) × (V × W) → ℝ≥0∞ := fun q => (G.transN n q.1.1 q.2.1 : ℝ≥0∞) *
    H.transN n q.1.2 q.2.2 * ((G.m q.1.1 : ℝ≥0∞) * H.m q.1.2) with hw
  have hroot : ∀ A B : ℝ≥0∞, (A ^ p * B ^ p) ^ (1 / p) = A * B := fun A B => by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne',
      ENNReal.rpow_one]
  have hU := G.tensor_piece_u H hp0 n f h
  have hV := G.tensor_piece_v H hp0 n f h
  rw [tsum_tsum_eq_prod' (fun (x y : V × W) => ENNReal.ofReal |(f x.1 - f y.1) * h x.2| ^ p *
    ((G.transN n x.1 y.1 : ℝ≥0∞) * H.transN n x.2 y.2 * ((G.m x.1 : ℝ≥0∞) * H.m x.2)))] at hU
  rw [tsum_tsum_eq_prod' (fun (x y : V × W) => ENNReal.ofReal |f y.1 * (h x.2 - h y.2)| ^ p *
    ((G.transN n x.1 y.1 : ℝ≥0∞) * H.transN n x.2 y.2 * ((G.m x.1 : ℝ≥0∞) * H.m x.2)))] at hV
  have hT := G.tensor_NH_eq_w H hp0 n (fun x => f x.1 * h x.2)
  rw [tsum_tsum_eq_prod' (fun (x y : V × W) => ENNReal.ofReal |(fun x : V × W => f x.1 * h x.2) x -
    (fun x : V × W => f x.1 * h x.2) y| ^ p * ((G.transN n x.1 y.1 : ℝ≥0∞) * H.transN n x.2 y.2 *
      ((G.m x.1 : ℝ≥0∞) * H.m x.2)))] at hT
  constructor
  · rw [hT, ← hroot (G.NH p n f), ← hroot (ellpNorm G.m p f), ← hU, ← hV]
    apply wsum_Lp_le hp
    intro q
    calc |f q.1.1 * h q.1.2 - f q.2.1 * h q.2.2|
        = |(f q.1.1 - f q.2.1) * h q.1.2 + f q.2.1 * (h q.1.2 - h q.2.2)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
  · rw [hT, ← hroot (G.NH p n f), ← hroot (ellpNorm G.m p f), ← hU, ← hV]
    apply wsum_Lp_le hp
    intro q
    calc |(f q.1.1 - f q.2.1) * h q.1.2|
        = |(f q.1.1 * h q.1.2 - f q.2.1 * h q.2.2) + (-(f q.2.1 * (h q.1.2 - h q.2.2)))| := by
          congr 1; ring
      _ ≤ _ := by
          rw [← abs_neg (f q.2.1 * (h q.1.2 - h q.2.2))]
          exact abs_add_le _ _

theorem tent_ratio (hconn : H.Connected) {df : ℝ} (hdf : 0 < df) (hV : H.VolGrowth df) {p : ℝ}
    (hp : 1 ≤ p) (o : W) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ R : ℝ, 2 ≤ R →
      H.gradNorm p (H.tent o R) ≤ ENNReal.ofReal (K / R) * ellpNorm H.m p (H.tent o R) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨cV, CV, hcV, hVol⟩ := hV
  have hcV' : (0 : ℝ) < cV := by exact_mod_cast hcV
  set X : ℝ := (2 : ℝ) ^ (1 + p + df) * CV / cV with hX
  have hX0 : 0 ≤ X := by positivity
  set K : ℝ := X ^ (1 / p) with hK
  refine ⟨K, by positivity, fun R hR => ?_⟩
  have hR0 : 0 < R := by linarith
  have hg := H.gradNorm_tent_le hconn hp0 o hR0
  have hVR := (hVol o R (by linarith)).2
  have hVR2 := (hVol o (R / 2) (by linarith)).1
  have hl : ENNReal.ofReal ((1 / 2) ^ p) * H.Vol o (R / 2) ≤ ellpNorm H.m p (H.tent o R) ^ p := by
    rw [ellpNorm_rpow _ hp0, H.Vol_eq_tsum, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun x => ?_
    split_ifs with hx
    · apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [← ENNReal.ofReal_rpow_of_nonneg (by norm_num) hp0.le]
      apply ENNReal.rpow_le_rpow _ hp0.le
      apply ENNReal.ofReal_le_ofReal
      rw [abs_of_nonneg (H.tent_nonneg o R x)]
      exact H.half_le_tent o hR0 hx
    · simp
  have key : H.gradNorm p (H.tent o R) ^ p ≤
      ENNReal.ofReal ((K / R) ^ p) * ellpNorm H.m p (H.tent o R) ^ p := by
    refine hg.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hl (by positivity)))
    calc ENNReal.ofReal (R ^ (-p)) * (2 * H.Vol o R)
        ≤ ENNReal.ofReal (R ^ (-p)) * (2 * ((CV : ℝ≥0∞) * ENNReal.ofReal (R ^ df))) := by
          gcongr
      _ ≤ ENNReal.ofReal ((K / R) ^ p) * (ENNReal.ofReal ((1 / 2) ^ p) *
          ((cV : ℝ≥0∞) * ENNReal.ofReal ((R / 2) ^ df))) := by
          rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal (p := cV),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          apply le_of_eq
          congr 1
          have eK : (K / R) ^ p = X / R ^ p := by
            rw [Real.div_rpow (by positivity) hR0.le, hK, ← Real.rpow_mul hX0,
              one_div_mul_cancel hp0.ne', Real.rpow_one]
          have e2 : (2 : ℝ) ^ (1 + p + df) = 2 * 2 ^ p * 2 ^ df := by
            rw [Real.rpow_add (by norm_num), Real.rpow_add (by norm_num), Real.rpow_one]
          rw [eK, hX, e2, Real.div_rpow (by norm_num) (by norm_num), Real.one_rpow,
            Real.div_rpow hR0.le (by norm_num), Real.rpow_neg hR0.le]
          have : (0 : ℝ) < R ^ p := by positivity
          have : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
          have : (0 : ℝ) < (2 : ℝ) ^ df := by positivity
          field_simp
      _ ≤ ENNReal.ofReal ((K / R) ^ p) * (ENNReal.ofReal ((1 / 2) ^ p) * H.Vol o (R / 2)) := by
          gcongr
  have h := rpow_root_le hp0 (by positivity) key
  rwa [← Real.rpow_mul (by positivity), mul_one_div_cancel hp0.ne', Real.rpow_one] at h

omit [DecidableEq V] [DecidableEq W] in
theorem ellpNorm_tensor_rpow {p : ℝ} (hp : 0 < p) (f : V → ℝ) (h : W → ℝ) :
    ellpNorm (G.tensor H).m p (fun x => f x.1 * h x.2) ^ p =
      ellpNorm G.m p f ^ p * ellpNorm H.m p h ^ p := by
  rw [ellpNorm_rpow _ hp, ellpNorm_rpow _ hp, ellpNorm_rpow _ hp, tsum_prod',
    ← ENNReal.tsum_mul_right]
  refine tsum_congr fun a => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun b => ?_
  rw [ofReal_abs_mul_rpow hp, tensor_m, ENNReal.coe_mul]
  ring

/-- Proposition 7.9, second half: if `H` is connected with (V_{d_f}), an exponent
admissible for the heat kernel functionals of `G ⊗ H` is admissible for `G` (test on
`f ⊗ h_R` with tent functions `h_R` and let `R → ∞`). -/
theorem propP_of_tensor [Nonempty W] (hHc : H.Connected) {df : ℝ} (hdf : 0 < df)
    (hV : H.VolGrowth df) {p α : ℝ} (hp : 1 ≤ p)
    (hP : PropP (G.tensor H).m (G.tensor H).heatK p α) : PropP G.m G.heatK p α := by
  have hp0 : 0 < p := by linarith
  have hq : 0 < 1 / p := one_div_pos.mpr hp0
  obtain ⟨o⟩ := ‹Nonempty W›
  obtain ⟨K, hK0, hK⟩ := H.tent_ratio hHc hdf hV hp o
  obtain ⟨C, hC⟩ := hP
  refine ⟨C, fun f hf r hr => ?_⟩
  show G.NH p r f ≤ C * (r : ℝ≥0∞) ^ α * G.NH p 1 f
  have hfin : ellpNorm G.m p f ≠ ⊤ := hf.ne
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hrα : (r : ℝ≥0∞) ^ α = ENNReal.ofReal ((r : ℝ) ^ α) := by
    rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_rpow_of_pos hr0]
  set Y := (C : ℝ≥0∞) * (r : ℝ≥0∞) ^ α * G.NH p 1 f with hY
  apply ENNReal.le_of_forall_pos_le_add
  intro δ hδ _
  have hδ' : (0 : ℝ) < δ := by exact_mod_cast hδ
  set A : ℝ := (ellpNorm G.m p f).toReal * ((C : ℝ) * (r : ℝ) ^ α + r) * K with hA
  have hA0 : 0 ≤ A := by positivity
  set R : ℝ := max 2 (A / δ + 1) with hR
  have hR2 : 2 ≤ R := le_max_left _ _
  have hR0 : 0 < R := by linarith
  have hAR : A / R ≤ δ := by
    rw [div_le_iff₀ hR0]
    have h1 : A / δ + 1 ≤ R := le_max_right _ _
    have h2 : A / δ * δ = A := div_mul_cancel₀ A hδ'.ne'
    nlinarith
  set h := H.tent o R with hh
  have hhm : MemEllp H.m p h := H.memEllp_tent hV hp0 o (by linarith)
  have hhtop : ellpNorm H.m p h ≠ ⊤ := hhm.ne
  have hpos : ellpNorm H.m p h ≠ 0 := by
    intro h0
    have h1 : ellpNorm H.m p h ^ p = 0 := by rw [h0, ENNReal.zero_rpow_of_pos hp0]
    rw [ellpNorm_rpow _ hp0, tsum_eq_zero_iff] at h1
    have h2 := h1 o
    have ht : h o = 1 := by
      simp only [hh, tent, dist_self', Nat.cast_zero, zero_div, sub_zero]
      norm_num
    rw [ht] at h2
    simp at h2
    exact (H.m_pos o).ne' h2
  have hFm : MemEllp (G.tensor H).m p (fun x => f x.1 * h x.2) := by
    unfold MemEllp
    have e := G.ellpNorm_tensor_rpow H hp0 f h
    have hlt : ellpNorm (G.tensor H).m p (fun x => f x.1 * h x.2) ^ p < ⊤ := by
      rw [e]
      exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hp0.le hfin)
        (ENNReal.rpow_lt_top_of_nonneg hp0.le hhtop)
    exact (ENNReal.rpow_lt_top_iff_of_pos hp0).mp hlt
  obtain ⟨-, hL⟩ := G.tensor_NH_prod_bounds H hp r f h
  obtain ⟨hU1, -⟩ := G.tensor_NH_prod_bounds H hp 1 f h
  have hPT : (G.tensor H).NH p r (fun x => f x.1 * h x.2) ≤
      C * (r : ℝ≥0∞) ^ α * (G.tensor H).NH p 1 (fun x => f x.1 * h x.2) := hC _ hFm r hr
  have hHr : H.NH p r h ≤ r * H.NH p 1 h := by
    have := H.NH_mul_le hp r 1 h
    simpa using this
  have hgrad : H.NH p 1 h ≤ ENNReal.ofReal (K / R) * ellpNorm H.m p h := by
    rw [H.NH_one hp0]
    exact hK R hR2
  have hsmall : ellpNorm G.m p f * ((C : ℝ≥0∞) * (r : ℝ≥0∞) ^ α + r) *
      ENNReal.ofReal (K / R) ≤ δ := by
    rw [hrα, ← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_coe_nnreal (p := C),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast r,
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_coe_nnreal (p := δ)]
    apply ENNReal.ofReal_le_ofReal
    calc (ellpNorm G.m p f).toReal * ((C : ℝ) * (r : ℝ) ^ α + r) * (K / R) = A / R := by
          rw [hA]; ring
      _ ≤ δ := hAR
  have key : ellpNorm H.m p h * G.NH p r f ≤ ellpNorm H.m p h * (Y + δ) := by
    calc ellpNorm H.m p h * G.NH p r f = G.NH p r f * ellpNorm H.m p h := mul_comm _ _
      _ ≤ (G.tensor H).NH p r (fun x => f x.1 * h x.2) + ellpNorm G.m p f * H.NH p r h := hL
      _ ≤ C * (r : ℝ≥0∞) ^ α * (G.NH p 1 f * ellpNorm H.m p h +
            ellpNorm G.m p f * H.NH p 1 h) + ellpNorm G.m p f * (r * H.NH p 1 h) := by
          gcongr
          exact hPT.trans (mul_le_mul_of_nonneg_left hU1 (by positivity))
      _ = Y * ellpNorm H.m p h + ellpNorm G.m p f * ((C : ℝ≥0∞) * (r : ℝ≥0∞) ^ α + r) *
            H.NH p 1 h := by rw [hY]; ring
      _ ≤ Y * ellpNorm H.m p h + ellpNorm G.m p f * ((C : ℝ≥0∞) * (r : ℝ≥0∞) ^ α + r) *
            (ENNReal.ofReal (K / R) * ellpNorm H.m p h) := by gcongr
      _ = ellpNorm H.m p h * (Y + ellpNorm G.m p f * ((C : ℝ≥0∞) * (r : ℝ≥0∞) ^ α + r) *
            ENNReal.ofReal (K / R)) := by ring
      _ ≤ ellpNorm H.m p h * (Y + δ) := by gcongr
  exact (ENNReal.mul_le_mul_iff_right hpos hhtop).mp key

/-- Proposition 7.9 (heat kernel functionals, two factors): if `G`, `H` are
connected with (LB) and `H` has (V_{d_f}), then `P(p,α)` holds on `G` and on `H` iff it holds on
`G ⊗ H` together with `H`; in particular `G ⊗ G` and `G` have the same admissible exponents. -/
theorem propP_tensor_self_iff [Nonempty V] (hGc : G.Connected) {ε : ℝ≥0} (hLG : G.DiagLB ε)
    {df : ℝ} (hdf : 0 < df) (hV : G.VolGrowth df) {p α : ℝ} (hp : 1 ≤ p) :
    PropP (G.tensor G).m (G.tensor G).heatK p α ↔ PropP G.m G.heatK p α :=
  ⟨fun h => G.propP_of_tensor G hGc hdf hV hp h, fun h => G.propP_tensor G hLG hLG hp h h⟩

/-- Critical exponents (and their attainment) are preserved by `G ↦ G ⊗ G`. -/
theorem critH_tensor_self [Nonempty V] (hGc : G.Connected) {ε : ℝ≥0} (hLG : G.DiagLB ε)
    {df : ℝ} (hdf : 0 < df) (hV : G.VolGrowth df) {p : ℝ} (hp : 1 ≤ p) :
    (G.tensor G).critH p = G.critH p := by
  unfold critH
  congr 1
  ext α
  simp only [Set.mem_ofPred_eq, G.propP_tensor_self_iff hGc hLG hdf hV hp]

/-- Proposition 7.9, ball-averaged functionals, under (LB) and (SG_{d_f,d_w})
(via Proposition 7.2 on both graphs). -/
theorem ballAdmissible_tensor_self_iff [Nonempty V] (hGc : G.Connected) {ε : ℝ≥0}
    (hLG : G.DiagLB ε) {df dw : ℝ} (hSG : G.SubGaussian df dw) {p a : ℝ} (hp : 1 ≤ p)
    (ha : 0 ≤ a) : (G.tensor G).BallAdmissible p a ↔ G.BallAdmissible p a := by
  have hdw0 : 0 < dw := by linarith [hSG.2.1]
  have hTc := G.tensor_connected G hGc hGc hLG hLG
  have hTL := G.tensor_DiagLB G hLG hLG
  have hTS := G.tensor_SG G hGc hGc hLG hLG hSG hSG
  have hα : 0 ≤ a / dw := div_nonneg ha hdw0.le
  have e : dw * (a / dw) = a := mul_div_cancel₀ _ hdw0.ne'
  have h1 := (G.tensor G).critical_comparison hTc hTL hTS hp hα
  have h2 := G.critical_comparison hGc hLG hSG hp hα
  rw [e] at h1 h2
  rw [← h1, ← h2]
  exact G.propP_tensor_self_iff hGc hLG hSG.1 (G.volGrowth_of_SG hLG hSG) hp

theorem critB_tensor_self [Nonempty V] (hGc : G.Connected) {ε : ℝ≥0} (hLG : G.DiagLB ε)
    {df dw : ℝ} (hSG : G.SubGaussian df dw) {p : ℝ} (hp : 1 ≤ p) :
    (G.tensor G).critB p = G.critB p :=
  (G.tensor G).critB_congr fun _ ha => G.ballAdmissible_tensor_self_iff hGc hLG hSG hp ha

/-- `eq:critical-product-GN` (the exceptional case `(N,p,d_f,d_w) = (2,2,1,2)` of
Corollary 8.7): if `G` is connected with (LB) and (SG_{1,2}), then on
`G ⊗ G`, for `2 < q < ∞`, `‖F‖_q ≤ C ‖∇₂ F‖₂^{1-2/q} ‖F‖₂^{2/q}` for `F ∈ ℓ²`.
Only Theorem A at `p = 2` is needed (`α = 1/2 = δ/2` with `δ = 2 d_f/d_w = 1`). -/
theorem critical_product_gn (hG : G.Connected) {ε : ℝ≥0} (hLG : G.DiagLB ε)
    (hSG : G.SubGaussian 1 2) {q : ℝ} (hq : 2 < q) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ F : V × V → ℝ, MemEllp (G.tensor G).m 2 F →
      ellpNorm (G.tensor G).m q F ≤
        C * (G.tensor G).gradNorm 2 F ^ (1 - 2 / q) * ellpNorm (G.tensor G).m 2 F ^ (2 / q) := by
  have hLB := G.tensor_DiagLB G hLG hLG
  have hSG2 := G.tensor_SG G hG hG hLG hLG hSG hSG
  have hP : PropP (G.tensor G).m (G.tensor G).heatK 2 (1 / 2) :=
    ((G.tensor G).thmA_weakMonotone (by norm_num) hLB).propP
      |>.mono (by norm_num [min_self])
  exact (G.tensor G).gn_heat_critical_ellp hLB hSG2 (by norm_num) (by norm_num)
    (by norm_num) hP (by norm_num) hq

/-- `eq:critical-product-logarithmic`: in the exceptional case `(d_f,d_w) = (1,2)`, on
`G ⊗ G`, for `F` supported in a finite `Ω`,
`‖F‖_∞ ≤ C ‖∇₂ F‖₂ [log(e m₂(Ω)/m_*)]^{1/2}`, with `m_* ≤ inf m₂`. -/
theorem critical_product_log (hG : G.Connected) {ε : ℝ≥0} (hLG : G.DiagLB ε)
    (hSG : G.SubGaussian 1 2) :
    ∃ C m₀ : ℝ, 0 ≤ C ∧ 0 < m₀ ∧ (∀ x, m₀ ≤ ((G.tensor G).m x : ℝ)) ∧
      ∀ (F : V × V → ℝ) (Ω : Finset (V × V)), (∀ x, F x ≠ 0 → x ∈ Ω) →
        (G.tensor G).gradNorm 2 F ≠ ⊤ → ∀ x, F x ≠ 0 →
          |F x| ≤ C * ((G.tensor G).gradNorm 2 F).toReal *
            Real.log (Real.exp 1 * (∑ y ∈ Ω, ((G.tensor G).m y : ℝ)) / m₀) ^ ((2 - 1) / (2 : ℝ)) := by
  have hLB := G.tensor_DiagLB G hLG hLG
  have hSG2 := G.tensor_SG G hG hG hLG hLG hSG hSG
  obtain ⟨m₀, hm₀, hmle⟩ := (G.tensor G).mass_lower_of_SG hLB hSG2
  obtain ⟨c₁, hc₁, hU⟩ := (G.tensor G).heatK_ultra hSG2
  have hP : PropP (G.tensor G).m (G.tensor G).heatK 2 (1 / 2) :=
    ((G.tensor G).thmA_weakMonotone (by norm_num) hLB).propP
      |>.mono (by norm_num [min_self])
  obtain ⟨C, hC0, hC⟩ := critical_logarithmic (m := (G.tensor G).m) (k := (G.tensor G).heatK)
    (G.tensor G).heatK_isAveraging (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (2 : ℝ) * (1 / 2) = (1 + 1) / 2) hc₁ hU (by exact_mod_cast hm₀ : (0 : ℝ) < m₀)
    (fun x => by exact_mod_cast hmle x) hP
  refine ⟨C, m₀, hC0, by exact_mod_cast hm₀, fun x => by exact_mod_cast hmle x,
    fun F Ω hF hN x hx => ?_⟩
  have hN' : (G.tensor G).NH 2 1 F ≠ ⊤ := by rw [(G.tensor G).NH_one (by norm_num)]; exact hN
  have h := hC F Ω hF hN' x hx
  rwa [show Nfun (G.tensor G).m (G.tensor G).heatK 2 1 F = (G.tensor G).gradNorm 2 F from
    (G.tensor G).NH_one (by norm_num) F] at h

end TensorCrit

end WeightedGraph
end WeakMono
