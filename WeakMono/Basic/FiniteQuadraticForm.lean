import WeakMono.Basic.PowerGraph

/-!
# The `L²` bridge estimate on finite graphs

Lemma 4.10 on a finite graph, and monotonicity properties of lazy walks.
-/

open scoped ENNReal NNReal
open MeasureTheory

noncomputable section

namespace WeakMono

namespace WeightedGraph

variable {V : Type} (G : WeightedGraph V)

section Kernels

variable [DecidableEq V]

section QuadForm

variable {W : Type} [Fintype W] [DecidableEq W] (H : WeightedGraph W)

/-! ### `L²` bridge bound on finite graphs (Lemma 4.10, `s = 1`)

A Lyons–Zheng type argument written without path measures: `PhiB` and `QB` are the
first and second moments of `∑_{k<n} G(X_k, X_{k+1})` along paths from `a` to `b`,
defined by first-step recursion. Then `Φ_n² ≤ π_n Q_n` (Cauchy–Schwarz), and for
antisymmetric `G`, `∑ m Q_n ≤ n ‖G‖²_{ν_1}` because the cross terms are
`-2 ∑_{k<j} ⟨P^k dG, dG⟩ ≤ 0`. -/

theorem cs_aux {ι : Type*} (s : Finset ι) (α w β : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hβ : ∀ i, 0 ≤ β i) (h : ∀ i, α i ^ 2 ≤ w i * β i) :
    (∑ i ∈ s, α i) ^ 2 ≤ (∑ i ∈ s, w i) * ∑ i ∈ s, β i := by
  have h1 : ∀ i, |α i| ≤ Real.sqrt (w i) * Real.sqrt (β i) := by
    intro i
    rw [← Real.sqrt_mul (hw i), ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (h i)
  have h2 : |∑ i ∈ s, α i| ≤ ∑ i ∈ s, Real.sqrt (w i) * Real.sqrt (β i) :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => h1 i)
  have h3 := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (w i))
    (fun i => Real.sqrt (β i))
  have e1 : ∀ i, Real.sqrt (w i) ^ 2 = w i := fun i => Real.sq_sqrt (hw i)
  have e2 : ∀ i, Real.sqrt (β i) ^ 2 = β i := fun i => Real.sq_sqrt (hβ i)
  simp only [e1, e2] at h3
  calc (∑ i ∈ s, α i) ^ 2 = |∑ i ∈ s, α i| ^ 2 := (sq_abs _).symm
    _ ≤ (∑ i ∈ s, Real.sqrt (w i) * Real.sqrt (β i)) ^ 2 := by gcongr
    _ ≤ _ := h3

theorem transN_add_univ (i j : ℕ) (x y : W) :
    (H.transN (i + j) x y : ℝ) = ∑ z, (H.transN i x z : ℝ) * H.transN j z y := by
  rw [H.transN_add_sum i j x y]
  exact Finset.sum_subset (Finset.subset_univ _) (fun z _ hz => by
    simp [H.transN_eq_zero_of_not_mem_reach i x z hz])

/-- `T_{n,1}` on a finite graph. -/
def TB (n : ℕ) (J : W → W → ℝ) (u v : W) : ℝ :=
  ∑ k ∈ Finset.range n, ∑ a, ∑ b, (H.transN k u a : ℝ) * H.transN (n - 1 - k) v b * J a b

theorem TB_antisymm (n : ℕ) (J : W → W → ℝ) (hJ : ∀ a b, J b a = -J a b) (u v : W) :
    H.TB n J v u = -H.TB n J u v := by
  set S : ℕ → ℝ := fun k => ∑ a, ∑ b, (H.transN k v a : ℝ) * H.transN (n - 1 - k) u b * J a b
    with hS
  have e : H.TB n J v u = ∑ k ∈ Finset.range n, S k := rfl
  rw [e, ← Finset.sum_range_reflect S n]
  unfold TB
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : n - 1 - (n - 1 - k) = k := by
    have := Finset.mem_range.mp hk
    omega
  simp only [hS, hk']
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hJ]
  ring

/-- First moment of `∑_k G(X_k, X_{k+1})` on `n`-step paths from `a` to `b`. -/
def PhiB (Gf : W → W → ℝ) : ℕ → W → W → ℝ
  | 0, _, _ => 0
  | n + 1, a, b => ∑ c, (H.transN 1 a c : ℝ) * (Gf a c * H.transN n c b + PhiB Gf n c b)

/-- Second moment of `∑_k G(X_k, X_{k+1})` on `n`-step paths from `a` to `b`. -/
def QB (Gf : W → W → ℝ) : ℕ → W → W → ℝ
  | 0, _, _ => 0
  | n + 1, a, b => ∑ c, (H.transN 1 a c : ℝ) *
      (Gf a c ^ 2 * H.transN n c b + 2 * Gf a c * H.PhiB Gf n c b + QB Gf n c b)

/-- Divergence `dG(a) = ∑_c π(a,c) G(a,c)`. -/
def dB (Gf : W → W → ℝ) (a : W) : ℝ := ∑ c, (H.transN 1 a c : ℝ) * Gf a c

/-- `‖G‖²_{L²(ν_1)}`. -/
def nB1 (Gf : W → W → ℝ) : ℝ := ∑ a, ∑ c, (H.m a : ℝ) * H.transN 1 a c * Gf a c ^ 2

/-- `∑_{a,b} m(a) Q_n(a,b)`. -/
def EB (Gf : W → W → ℝ) (n : ℕ) : ℝ := ∑ a, ∑ b, (H.m a : ℝ) * H.QB Gf n a b

omit [DecidableEq W] in
theorem sum3_aux (A : W → ℝ) (B R : W → W → ℝ) :
    ∑ u, ∑ v, (∑ c, A c * B c u) * R u v = ∑ c, A c * ∑ u, ∑ v, B c u * R u v := by
  simp only [Finset.sum_mul, Finset.mul_sum]
  calc ∑ u, ∑ v, ∑ c, A c * B c u * R u v = ∑ u, ∑ c, ∑ v, A c * B c u * R u v :=
        Finset.sum_congr rfl fun u _ => Finset.sum_comm
    _ = ∑ c, ∑ u, ∑ v, A c * B c u * R u v := Finset.sum_comm
    _ = ∑ c, ∑ u, ∑ v, A c * (B c u * R u v) := by simp only [mul_assoc]

theorem PhiB_eq (Gf : W → W → ℝ) (n : ℕ) (a b : W) :
    H.PhiB Gf n a b = ∑ k ∈ Finset.range n, ∑ u, ∑ v,
      (H.transN k a u : ℝ) * H.transN 1 u v * H.transN (n - 1 - k) v b * Gf u v := by
  induction n generalizing a b with
  | zero => simp [PhiB]
  | succ n ih =>
    rw [Finset.sum_range_succ']
    have h0 : ∑ u, ∑ v, (H.transN 0 a u : ℝ) * H.transN 1 u v *
        H.transN (n + 1 - 1 - 0) v b * Gf u v =
        ∑ c, (H.transN 1 a c : ℝ) * (Gf a c * H.transN n c b) := by
      rw [Finset.sum_eq_single a (fun u _ hu => by simp [transN, Ne.symm hu]) (by simp)]
      refine Finset.sum_congr rfl fun c _ => ?_
      have e0 : (H.transN 0 a a : ℝ) = 1 := by simp [transN]
      rw [e0, show n + 1 - 1 - 0 = n by omega]
      ring
    have hk : ∀ k ∈ Finset.range n, ∑ u, ∑ v, (H.transN (k + 1) a u : ℝ) * H.transN 1 u v *
        H.transN (n + 1 - 1 - (k + 1)) v b * Gf u v =
        ∑ c, (H.transN 1 a c : ℝ) * ∑ u, ∑ v, (H.transN k c u : ℝ) * H.transN 1 u v *
          H.transN (n - 1 - k) v b * Gf u v := by
      intro k _
      have e : n + 1 - 1 - (k + 1) = n - 1 - k := by omega
      calc ∑ u, ∑ v, (H.transN (k + 1) a u : ℝ) * H.transN 1 u v *
            H.transN (n + 1 - 1 - (k + 1)) v b * Gf u v
          = ∑ u, ∑ v, (∑ c, (H.transN 1 a c : ℝ) * H.transN k c u) *
              ((H.transN 1 u v : ℝ) * H.transN (n - 1 - k) v b * Gf u v) := by
            refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
            rw [e, show k + 1 = 1 + k by ring, H.transN_add_univ 1 k]
            ring
        _ = ∑ c, (H.transN 1 a c : ℝ) * ∑ u, ∑ v, (H.transN k c u : ℝ) *
              ((H.transN 1 u v : ℝ) * H.transN (n - 1 - k) v b * Gf u v) :=
            sum3_aux (fun c => (H.transN 1 a c : ℝ)) (fun c u => (H.transN k c u : ℝ))
              (fun u v => (H.transN 1 u v : ℝ) * H.transN (n - 1 - k) v b * Gf u v)
        _ = _ := by simp only [mul_assoc]
    simp only [PhiB, ih]
    rw [Finset.sum_congr rfl hk, h0]
    conv_rhs => rw [Finset.sum_comm (s := Finset.range n) (t := Finset.univ)]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.mul_sum]
    ring

theorem PhiB_sq_le (Gf : W → W → ℝ) (n : ℕ) (a b : W) :
    H.PhiB Gf n a b ^ 2 ≤ (H.transN n a b : ℝ) * H.QB Gf n a b ∧ 0 ≤ H.QB Gf n a b := by
  induction n generalizing a b with
  | zero => simp [PhiB, QB]
  | succ n ih =>
    have hw : ∀ c, 0 ≤ (H.transN 1 a c : ℝ) * H.transN n c b := fun c => by positivity
    have hβ : ∀ c, 0 ≤ (H.transN 1 a c : ℝ) * (Gf a c ^ 2 * H.transN n c b +
        2 * Gf a c * H.PhiB Gf n c b + H.QB Gf n c b) := by
      intro c
      apply mul_nonneg (by positivity)
      obtain ⟨h1, h2⟩ := ih c b
      by_cases ht : (H.transN n c b : ℝ) = 0
      · have hP : H.PhiB Gf n c b = 0 := by
          rw [ht, zero_mul] at h1
          exact pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm h1 (sq_nonneg _))
        rw [hP, ht]
        simpa using h2
      · have htp : 0 < (H.transN n c b : ℝ) := lt_of_le_of_ne (by positivity) (Ne.symm ht)
        have : 0 ≤ (H.transN n c b : ℝ) * (Gf a c ^ 2 * H.transN n c b +
            2 * Gf a c * H.PhiB Gf n c b + H.QB Gf n c b) := by
          nlinarith [sq_nonneg (Gf a c * H.transN n c b + H.PhiB Gf n c b)]
        exact (mul_nonneg_iff_of_pos_left htp).mp this
    have hsum : ∑ c, (H.transN 1 a c : ℝ) * H.transN n c b = H.transN (n + 1) a b := by
      rw [show n + 1 = 1 + n by ring, H.transN_add_univ]
    refine ⟨?_, ?_⟩
    · have key := cs_aux Finset.univ
        (fun c => (H.transN 1 a c : ℝ) * (Gf a c * H.transN n c b + H.PhiB Gf n c b))
        (fun c => (H.transN 1 a c : ℝ) * H.transN n c b)
        (fun c => (H.transN 1 a c : ℝ) * (Gf a c ^ 2 * H.transN n c b +
          2 * Gf a c * H.PhiB Gf n c b + H.QB Gf n c b)) hw hβ (fun c => by
            obtain ⟨h1, _⟩ := ih c b
            have e : (H.transN 1 a c : ℝ) * H.transN n c b * ((H.transN 1 a c : ℝ) *
                (Gf a c ^ 2 * H.transN n c b + 2 * Gf a c * H.PhiB Gf n c b + H.QB Gf n c b)) -
                ((H.transN 1 a c : ℝ) * (Gf a c * H.transN n c b + H.PhiB Gf n c b)) ^ 2 =
                (H.transN 1 a c : ℝ) ^ 2 * ((H.transN n c b : ℝ) * H.QB Gf n c b -
                  H.PhiB Gf n c b ^ 2) := by ring
            have : 0 ≤ (H.transN 1 a c : ℝ) ^ 2 * ((H.transN n c b : ℝ) * H.QB Gf n c b -
                H.PhiB Gf n c b ^ 2) := mul_nonneg (sq_nonneg _) (by linarith)
            linarith)
      rw [hsum] at key
      simpa only [PhiB, QB] using key
    · simp only [QB]
      exact Finset.sum_nonneg fun c _ => hβ c

theorem Pf_sum_fun {ι : Type*} (j : ℕ) (s : Finset ι) (F : ι → W → ℝ) :
    H.Pf j (∑ k ∈ s, F k) = ∑ k ∈ s, H.Pf j (F k) := by
  funext x
  simp only [Pf, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

omit [DecidableEq W] in
theorem ip_sum_left {ι : Type*} (s : Finset ι) (F : ι → W → ℝ) (v : W → ℝ) :
    H.ip (∑ k ∈ s, F k) v = ∑ k ∈ s, H.ip (F k) v := by
  simp only [ip, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

theorem sum_PhiB_succ (Gf : W → W → ℝ) (n : ℕ) :
    (fun a => ∑ b, H.PhiB Gf (n + 1) a b) =
      H.dB Gf + H.Pf 1 (fun c => ∑ b, H.PhiB Gf n c b) := by
  funext a
  simp only [PhiB, dB, Pf, Pi.add_apply]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, H.sum_transN_univ_real]
  ring

theorem sum_PhiB_fun (Gf : W → W → ℝ) (n : ℕ) :
    (fun a => ∑ b, H.PhiB Gf n a b) = ∑ k ∈ Finset.range n, H.Pf k (H.dB Gf) := by
  induction n with
  | zero =>
    funext a
    simp [PhiB]
  | succ n ih =>
    rw [H.sum_PhiB_succ, ih, Finset.sum_range_succ', H.Pf_zero, H.Pf_sum_fun]
    simp only [H.Pf_comp]
    rw [add_comm]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by rw [Nat.add_comm]

theorem sum_QB_succ (Gf : W → W → ℝ) (n : ℕ) (a : W) :
    ∑ b, H.QB Gf (n + 1) a b = ∑ c, (H.transN 1 a c : ℝ) *
      (Gf a c ^ 2 + 2 * (Gf a c * ∑ b, H.PhiB Gf n c b) + ∑ b, H.QB Gf n c b) := by
  simp only [QB]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, H.sum_transN_univ_real,
    ← Finset.mul_sum]
  ring

theorem EB_succ (Gf : W → W → ℝ) (hG : ∀ a b, Gf b a = -Gf a b) (n : ℕ) :
    H.EB Gf (n + 1) = H.nB1 Gf - 2 * H.ip (fun c => ∑ b, H.PhiB Gf n c b) (H.dB Gf) +
      H.EB Gf n := by
  have hrev : ∀ F : W → W → ℝ, ∑ a, ∑ c, (H.m a : ℝ) * H.transN 1 a c * F a c =
      ∑ c, (H.m c : ℝ) * ∑ a, (H.transN 1 c a : ℝ) * F a c := by
    intro F
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [H.m_mul_transN_real 1 a c]
    ring
  have hB : ∀ φ : W → ℝ, ∑ a, ∑ c, (H.m a : ℝ) * H.transN 1 a c * (2 * (Gf a c * φ c)) =
      -2 * H.ip φ (H.dB Gf) := by
    intro φ
    rw [hrev]
    simp only [ip, dB, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => ?_
    rw [hG c a]
    ring
  have hC : ∀ q : W → ℝ, ∑ a, ∑ c, (H.m a : ℝ) * H.transN 1 a c * q c =
      ∑ c, (H.m c : ℝ) * q c := by
    intro q
    rw [hrev]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.sum_mul, H.sum_transN_univ_real, one_mul]
  have hE : H.EB Gf n = ∑ c, (H.m c : ℝ) * ∑ b, H.QB Gf n c b := by
    simp only [EB, Finset.mul_sum]
  have hmain : H.EB Gf (n + 1) = ∑ a, ∑ c, (H.m a : ℝ) * H.transN 1 a c *
      (Gf a c ^ 2 + 2 * (Gf a c * ∑ b, H.PhiB Gf n c b) + ∑ b, H.QB Gf n c b) := by
    unfold EB
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.mul_sum, H.sum_QB_succ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    ring
  have hsplit : ∑ a, ∑ c, (H.m a : ℝ) * H.transN 1 a c *
      (Gf a c ^ 2 + 2 * (Gf a c * ∑ b, H.PhiB Gf n c b) + ∑ b, H.QB Gf n c b) =
      H.nB1 Gf + ∑ a, ∑ c, (H.m a : ℝ) * H.transN 1 a c *
        (2 * (Gf a c * ∑ b, H.PhiB Gf n c b)) +
      ∑ a, ∑ c, (H.m a : ℝ) * H.transN 1 a c * ∑ b, H.QB Gf n c b := by
    unfold nB1
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    ring
  rw [hmain, hsplit, hB (fun c => ∑ b, H.PhiB Gf n c b), hC (fun c => ∑ b, H.QB Gf n c b), hE]
  ring

theorem EB_le (Gf : W → W → ℝ) (hG : ∀ a b, Gf b a = -Gf a b) (n : ℕ) :
    H.EB Gf n ≤ n * H.nB1 Gf := by
  induction n with
  | zero => simp [EB, QB]
  | succ n ih =>
    rw [H.EB_succ Gf hG n]
    have h1 : H.ip (fun c => ∑ b, H.PhiB Gf n c b) (H.dB Gf) =
        ∑ k ∈ Finset.range n, H.ip (H.Pf k (H.dB Gf)) (H.dB Gf) := by
      rw [H.sum_PhiB_fun, H.ip_sum_left]
    have h2 := H.sum_ip_Pf_nonneg (H.dB Gf) n
    push_cast
    linarith

theorem pair_TB (n : ℕ) (J Gf : W → W → ℝ) :
    ∑ u, ∑ v, (H.m u : ℝ) * H.transN 1 u v * Gf u v * H.TB n J u v =
      ∑ a, ∑ b, (H.m a : ℝ) * J a b * H.PhiB Gf n a b := by
  calc ∑ u, ∑ v, (H.m u : ℝ) * H.transN 1 u v * Gf u v * H.TB n J u v
      = ∑ k ∈ Finset.range n, ∑ a, ∑ b, ∑ u, ∑ v,
          (H.m u : ℝ) * H.transN 1 u v * Gf u v *
            ((H.transN k u a : ℝ) * H.transN (n - 1 - k) v b * J a b) := by
        simp only [TB, Finset.mul_sum]
        exact sum5_comm _ _ _ _
    _ = ∑ k ∈ Finset.range n, ∑ a, ∑ b, ∑ u, ∑ v, (H.m a : ℝ) * J a b *
          ((H.transN k a u : ℝ) * H.transN 1 u v * H.transN (n - 1 - k) v b * Gf u v) := by
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ =>
          Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun u _ =>
            Finset.sum_congr rfl fun v _ => ?_
        have h := H.m_mul_transN_real k u a
        linear_combination ((H.transN 1 u v : ℝ) * Gf u v * H.transN (n - 1 - k) v b * J a b) * h
    _ = ∑ a, ∑ k ∈ Finset.range n, ∑ b, ∑ u, ∑ v, (H.m a : ℝ) * J a b *
          ((H.transN k a u : ℝ) * H.transN 1 u v * H.transN (n - 1 - k) v b * Gf u v) :=
        Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ k ∈ Finset.range n, ∑ u, ∑ v, (H.m a : ℝ) * J a b *
          ((H.transN k a u : ℝ) * H.transN 1 u v * H.transN (n - 1 - k) v b * Gf u v) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = _ := by simp only [PhiB_eq, Finset.mul_sum]

/-- Lemma 4.10 at `s = 1` on a finite graph:
`‖T_{n,1} J‖²_{L²(ν_1)} ≤ n ‖J‖²_{L²(ν_n)}` for antisymmetric `J`. -/
theorem bridge_L2_fin (n : ℕ) (J : W → W → ℝ) (hJ : ∀ a b, J b a = -J a b) :
    ∑ u, ∑ v, (H.m u : ℝ) * H.transN 1 u v * H.TB n J u v ^ 2 ≤
      n * ∑ a, ∑ b, (H.m a : ℝ) * H.transN n a b * J a b ^ 2 := by
  have hG : ∀ a b, H.TB n J b a = -H.TB n J a b := fun a b => H.TB_antisymm n J hJ a b
  have hS0 : 0 ≤ H.nB1 (H.TB n J) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  have hA0 : 0 ≤ ∑ a, ∑ b, (H.m a : ℝ) * H.transN n a b * J a b ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  have hpair : H.nB1 (H.TB n J) =
      ∑ a, ∑ b, (H.m a : ℝ) * J a b * H.PhiB (H.TB n J) n a b := by
    rw [← H.pair_TB n J (H.TB n J)]
    unfold nB1
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
  have hcs : H.nB1 (H.TB n J) ^ 2 ≤
      (∑ a, ∑ b, (H.m a : ℝ) * H.transN n a b * J a b ^ 2) * H.EB (H.TB n J) n := by
    rw [hpair]
    have key := cs_aux (Finset.univ : Finset (W × W))
      (fun p => (H.m p.1 : ℝ) * J p.1 p.2 * H.PhiB (H.TB n J) n p.1 p.2)
      (fun p => (H.m p.1 : ℝ) * H.transN n p.1 p.2 * J p.1 p.2 ^ 2)
      (fun p => (H.m p.1 : ℝ) * H.QB (H.TB n J) n p.1 p.2)
      (fun p => by positivity)
      (fun p => mul_nonneg (by positivity) (H.PhiB_sq_le (H.TB n J) n p.1 p.2).2)
      (fun p => by
        have h := (H.PhiB_sq_le (H.TB n J) n p.1 p.2).1
        have e : ((H.m p.1 : ℝ) * J p.1 p.2 * H.PhiB (H.TB n J) n p.1 p.2) ^ 2 =
            ((H.m p.1 : ℝ) ^ 2 * J p.1 p.2 ^ 2) * H.PhiB (H.TB n J) n p.1 p.2 ^ 2 := by ring
        rw [e]
        calc _ ≤ ((H.m p.1 : ℝ) ^ 2 * J p.1 p.2 ^ 2) *
              ((H.transN n p.1 p.2 : ℝ) * H.QB (H.TB n J) n p.1 p.2) :=
              mul_le_mul_of_nonneg_left h (by positivity)
          _ = _ := by ring)
    simp only [Fintype.sum_prod_type] at key
    exact key
  have hE := H.EB_le (H.TB n J) hG n
  have h3 : H.nB1 (H.TB n J) ^ 2 ≤
      (∑ a, ∑ b, (H.m a : ℝ) * H.transN n a b * J a b ^ 2) * (n * H.nB1 (H.TB n J)) :=
    hcs.trans (mul_le_mul_of_nonneg_left hE hA0)
  show H.nB1 (H.TB n J) ≤ _
  rcases hS0.eq_or_lt with h | h
  · rw [← h]
    exact mul_nonneg (Nat.cast_nonneg n) hA0
  · nlinarith

/-! ### Lazy walks with `π(x,x) ≥ 1/2` -/

/-- `⟨P u, u⟩ ≥ 0` when `π(x,x) ≥ 1/2`. -/
theorem ip_Pf_one_nonneg (hlazy : ∀ x, (1 / 2 : ℝ≥0) ≤ H.trans x x) (u : W → ℝ) :
    0 ≤ H.ip (H.Pf 1 u) u := by
  have h := H.sum_t_m_add_sq 1 u
  have hdiag : ∑ x, (H.transN 1 x x : ℝ) * H.m x * (u x + u x) ^ 2 ≤
      ∑ x, ∑ y, (H.transN 1 x y : ℝ) * H.m x * (u x + u y) ^ 2 :=
    Finset.sum_le_sum fun x _ => Finset.single_le_sum
      (f := fun y => (H.transN 1 x y : ℝ) * H.m x * (u x + u y) ^ 2)
      (fun y _ => by positivity) (Finset.mem_univ x)
  have hlow : 2 * H.ip u u ≤ ∑ x, (H.transN 1 x x : ℝ) * H.m x * (u x + u x) ^ 2 := by
    simp only [ip, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have ht : (1 / 2 : ℝ) ≤ H.transN 1 x x := by
      rw [H.transN_one]
      exact_mod_cast hlazy x
    have hm : 0 ≤ (H.m x : ℝ) := (H.m x).2
    nlinarith [mul_nonneg (sub_nonneg.mpr ht) (mul_nonneg hm (sq_nonneg (u x)))]
  linarith

theorem ip_Pf_nonneg_lazy (hlazy : ∀ x, (1 / 2 : ℝ≥0) ≤ H.trans x x) (j : ℕ) (h : W → ℝ) :
    0 ≤ H.ip (H.Pf j h) h := by
  rcases Nat.even_or_odd' j with ⟨i, rfl | rfl⟩
  · rw [H.ip_Pf_two_mul]
    exact H.ip_self_nonneg _
  · have e : H.ip (H.Pf (2 * i + 1) h) h = H.ip (H.Pf 1 (H.Pf i h)) (H.Pf i h) := by
      rw [show 2 * i + 1 = i + (1 + i) by ring, ← H.Pf_comp, H.ip_Pf_left, H.Pf_comp]
    rw [e]
    exact H.ip_Pf_one_nonneg hlazy _

/-- The increments `⟨P^j g, g⟩ - ⟨P^{j+1} g, g⟩` are nonincreasing for a lazy walk. -/
theorem incr_antitone (hlazy : ∀ x, (1 / 2 : ℝ≥0) ≤ H.trans x x) (g : W → ℝ) (j : ℕ) :
    H.ip (H.Pf (j + 1) g) g - H.ip (H.Pf (j + 1 + 1) g) g ≤
      H.ip (H.Pf j g) g - H.ip (H.Pf (j + 1) g) g := by
  have hnn := H.ip_Pf_nonneg_lazy hlazy j (g - H.Pf 1 g)
  have e1 : H.ip (H.Pf j g) (H.Pf 1 g) = H.ip (H.Pf (j + 1) g) g := by
    rw [← H.ip_Pf_left, H.Pf_comp, add_comm 1 j]
  have e2 : H.ip (H.Pf (j + 1) g) (H.Pf 1 g) = H.ip (H.Pf (j + 1 + 1) g) g := by
    rw [← H.ip_Pf_left, H.Pf_comp, show 1 + (j + 1) = j + 1 + 1 by ring]
  rw [H.Pf_sub, H.Pf_comp j 1, H.ip_sub_left, H.ip_sub_right, H.ip_sub_right, e1, e2] at hnn
  linarith

theorem quad_lazy (hlazy : ∀ x, (1 / 2 : ℝ≥0) ≤ H.trans x x) (g : W → ℝ) {s r : ℕ}
    (hsr : s ≤ r) :
    (s : ℝ) * (H.ip g g - H.ip (H.Pf r g) g) ≤ r * (H.ip g g - H.ip (H.Pf s g) g) := by
  have htel : ∀ n, H.ip g g - H.ip (H.Pf n g) g =
      ∑ k ∈ Finset.range n, (H.ip (H.Pf k g) g - H.ip (H.Pf (k + 1) g) g) := by
    intro n
    rw [Finset.sum_range_sub', H.Pf_zero]
  rw [htel r, htel s]
  exact avg_antitone_aux (fun k => H.ip (H.Pf k g) g - H.ip (H.Pf (k + 1) g) g)
    (fun j => H.incr_antitone hlazy g j) hsr

/-- `s 𝒩_{2,r}² ≤ r 𝒩_{2,s}²` for `s ≤ r` on a finite lazy graph. -/
theorem NH_two_sq_lazy (hlazy : ∀ x, (1 / 2 : ℝ≥0) ≤ H.trans x x) (g : W → ℝ) {s r : ℕ}
    (hsr : s ≤ r) :
    (s : ℝ≥0∞) * H.NH 2 r g ^ (2 : ℝ) ≤ r * H.NH 2 s g ^ (2 : ℝ) := by
  rw [H.NH_two_sq, H.NH_two_sq, H.sum_t_m_sub_sq, H.sum_t_m_sub_sq, ← ENNReal.ofReal_natCast s,
    ← ENNReal.ofReal_natCast r, ← ENNReal.ofReal_mul (Nat.cast_nonneg s),
    ← ENNReal.ofReal_mul (Nat.cast_nonneg r)]
  apply ENNReal.ofReal_le_ofReal
  have := H.quad_lazy hlazy g hsr
  linarith

omit [DecidableEq W] in
theorem ip_comm (u v : W → ℝ) : H.ip u v = H.ip v u := by
  simp only [ip]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- `‖P u - ε u‖² ≤ (1-ε)² ‖u‖²` under `π(x,x) ≥ ε`, written as
`⟨Pu, Pu⟩ ≤ 2ε ⟨Pu, u⟩ + (1 - 2ε) ⟨u, u⟩`. -/
theorem ip_P1_P1_le {ε : ℝ≥0} (hLB : ∀ x, ε ≤ H.trans x x) (u : W → ℝ) :
    H.ip (H.Pf 1 u) (H.Pf 1 u) ≤
      2 * ε * H.ip (H.Pf 1 u) u + (1 - 2 * ε) * H.ip u u := by
  rcases isEmpty_or_nonempty W with hW | ⟨⟨x₀⟩⟩
  · simp [ip, Finset.univ_eq_empty]
  set r : W → W → ℝ := fun x y => (H.transN 1 x y : ℝ) - if x = y then (ε : ℝ) else 0 with hr
  have hr0 : ∀ x y, 0 ≤ r x y := by
    intro x y
    simp only [hr]
    split_ifs with h
    · subst h
      rw [H.transN_one]
      have := hLB x
      rw [sub_nonneg]
      exact_mod_cast this
    · simp
  have hrsum : ∀ x, ∑ y, r x y = 1 - ε := by
    intro x
    simp only [hr, Finset.sum_sub_distrib, H.sum_transN_univ_real 1 x, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  have hrsym : ∀ x y, (H.m x : ℝ) * r x y = H.m y * r y x := by
    intro x y
    simp only [hr, mul_sub]
    rw [H.m_mul_transN_real 1 x y]
    by_cases h : x = y
    · subst h; rfl
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
      simp
  have hPr : ∀ x, H.Pf 1 u x - ε * u x = ∑ y, r x y * u y := by
    intro x
    simp only [Pf, hr, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  have hcs : ∀ x, (∑ y, r x y * u y) ^ 2 ≤ (1 - ε) * ∑ y, r x y * u y ^ 2 := by
    intro x
    rw [← hrsum x]
    exact cs_aux Finset.univ (fun y => r x y * u y) (r x) (fun y => r x y * u y ^ 2)
      (hr0 x) (fun y => mul_nonneg (hr0 x y) (sq_nonneg _)) (fun y => by
        rw [mul_pow, sq (r x y)]
        exact le_of_eq (by ring))
  have hε1 : (0 : ℝ) ≤ 1 - ε := by
    rw [← hrsum x₀]
    exact Finset.sum_nonneg fun y _ => hr0 x₀ y
  have hmain : ∑ x, (H.Pf 1 u x - ε * u x) ^ 2 * (H.m x : ℝ) ≤ (1 - ε) ^ 2 * H.ip u u := by
    calc ∑ x, (H.Pf 1 u x - ε * u x) ^ 2 * (H.m x : ℝ)
        ≤ ∑ x, (1 - ε) * (∑ y, r x y * u y ^ 2) * (H.m x : ℝ) :=
          Finset.sum_le_sum fun x _ => by
            rw [hPr x]
            exact mul_le_mul_of_nonneg_right (hcs x) (by positivity)
      _ = (1 - ε) * ∑ y, u y ^ 2 * ∑ x, (H.m x : ℝ) * r x y := by
          rw [Finset.mul_sum]
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring
      _ = (1 - ε) * ∑ y, u y ^ 2 * ((H.m y : ℝ) * (1 - ε)) := by
          congr 1
          refine Finset.sum_congr rfl fun y _ => ?_
          congr 1
          simp_rw [hrsym _ y]
          rw [← Finset.mul_sum, hrsum y]
      _ = (1 - ε) ^ 2 * H.ip u u := by
          simp only [ip, Finset.mul_sum]
          exact Finset.sum_congr rfl fun y _ => by ring
  have hexp : ∑ x, (H.Pf 1 u x - ε * u x) ^ 2 * (H.m x : ℝ) =
      H.ip (H.Pf 1 u) (H.Pf 1 u) - 2 * ε * H.ip (H.Pf 1 u) u + ε ^ 2 * H.ip u u := by
    simp only [ip, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [hexp] at hmain
  nlinarith

/-- Energy decay under `(LB)` on a finite graph: `N ‖∇₂ P^N g‖₂² ≤ ε⁻¹ ‖g‖₂²`
(the spectral bound `sup (1-λ)λ^{2N} ≤ C/N` of the proof of Theorem 7.5, done
with quadratic forms). -/
theorem energy_decay_fin {ε : ℝ≥0} (hε : 0 < ε) (hLB : ∀ x, ε ≤ H.trans x x) (g : W → ℝ)
    (N : ℕ) :
    (N : ℝ) * (H.ip (H.Pf N g) (H.Pf N g) - H.ip (H.Pf 1 (H.Pf N g)) (H.Pf N g)) ≤
      H.ip g g / (2 * ε) := by
  have hε0 : (0 : ℝ) < ε := by exact_mod_cast hε
  set b : ℕ → ℝ := fun j => H.ip (H.Pf j g) (H.Pf j g) - H.ip (H.Pf 1 (H.Pf j g)) (H.Pf j g)
    with hb
  set c : ℕ → ℝ := fun j => H.ip (H.Pf 1 (H.Pf j g)) (H.Pf j g) -
    H.ip (H.Pf 1 (H.Pf j g)) (H.Pf 1 (H.Pf j g)) with hc
  have hsucc : ∀ j, H.Pf 1 (H.Pf j g) = H.Pf (j + 1) g := fun j => by
    rw [H.Pf_comp, add_comm]
  -- `c_j ≥ -(1-2ε) b_j`
  have hcb : ∀ j, 2 * ε * b j ≤ b j + c j := by
    intro j
    have := H.ip_P1_P1_le hLB (H.Pf j g)
    simp only [hb, hc]
    linarith
  -- `b` is nonincreasing
  have hanti : ∀ j, b (j + 1) ≤ b j := by
    intro j
    set u := H.Pf j g with hu
    have hnn := H.ip_add_Pf_nonneg 1 (u - H.Pf 1 u)
    have e1 : H.ip (H.Pf 1 (H.Pf 1 u)) u = H.ip (H.Pf 1 u) (H.Pf 1 u) := H.ip_Pf_left 1 _ _
    have e2 : H.ip u (H.Pf 1 u) = H.ip (H.Pf 1 u) u := H.ip_comm _ _
    have e3 : H.ip (H.Pf 1 u) (H.Pf 1 (H.Pf 1 u)) = H.ip (H.Pf 1 (H.Pf 1 u)) (H.Pf 1 u) :=
      H.ip_comm _ _
    simp only [H.Pf_sub, H.ip_sub_left, H.ip_sub_right] at hnn
    rw [e1, e2] at hnn
    simp only [hb]
    rw [← hsucc j]
    linarith
  have hb0 : ∀ j, 0 ≤ b j := by
    intro j
    have h := H.sum_t_m_sub_sq 1 (H.Pf j g)
    have hnn : 0 ≤ ∑ x, ∑ y, (H.transN 1 x y : ℝ) * H.m x * (H.Pf j g x - H.Pf j g y) ^ 2 :=
      Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => by positivity
    simp only [hb]
    linarith
  have htel : ∀ M, ∑ j ∈ Finset.range M, (b j + c j) =
      H.ip g g - H.ip (H.Pf M g) (H.Pf M g) := by
    intro M
    have e : ∀ j, b j + c j = H.ip (H.Pf j g) (H.Pf j g) - H.ip (H.Pf (j + 1) g) (H.Pf (j + 1) g) :=
      fun j => by simp only [hb, hc]; rw [hsucc j]; ring
    simp_rw [e]
    rw [Finset.sum_range_sub', H.Pf_zero]
  have hsum : 2 * ε * ∑ j ∈ Finset.range N, b j ≤ H.ip g g := by
    rw [Finset.mul_sum]
    calc ∑ j ∈ Finset.range N, 2 * ε * b j ≤ ∑ j ∈ Finset.range N, (b j + c j) :=
          Finset.sum_le_sum fun j _ => hcb j
      _ = H.ip g g - H.ip (H.Pf N g) (H.Pf N g) := htel N
      _ ≤ H.ip g g := by linarith [H.ip_self_nonneg (H.Pf N g)]
  have hanti2 : ∀ j k, b (j + k) ≤ b j := by
    intro j k
    induction k with
    | zero => simp
    | succ k ih => rw [← add_assoc]; exact (hanti (j + k)).trans ih
  have hanti' : ∀ j ≤ N, b N ≤ b j := by
    intro j hj
    have := hanti2 j (N - j)
    rwa [Nat.add_sub_cancel' hj] at this
  have hNb : (N : ℝ) * b N ≤ ∑ j ∈ Finset.range N, b j := by
    calc (N : ℝ) * b N = ∑ j ∈ Finset.range N, b N := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun j hj => hanti' j (Finset.mem_range.mp hj).le
  show (N : ℝ) * b N ≤ _
  rw [le_div_iff₀ (by positivity)]
  nlinarith

theorem energy_decay_fin_NH {ε : ℝ≥0} (hε : 0 < ε) (hLB : ∀ x, ε ≤ H.trans x x) (g : W → ℝ)
    (N : ℕ) :
    (N : ℝ≥0∞) * H.NH 2 1 (H.Pf N g) ^ (2 : ℝ) ≤ ENNReal.ofReal (H.ip g g / ε) := by
  have hε0 : (0 : ℝ) < ε := by exact_mod_cast hε
  rw [H.NH_two_sq, H.sum_t_m_sub_sq, ← ENNReal.ofReal_natCast N,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
  apply ENNReal.ofReal_le_ofReal
  have h := H.energy_decay_fin hε hLB g N
  have e : H.ip g g / ε = 2 * (H.ip g g / (2 * ε)) := by field_simp
  rw [e]
  nlinarith

end QuadForm

end Kernels
end WeightedGraph
end WeakMono
