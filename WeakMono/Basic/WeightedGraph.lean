import WeakMono.Basic.Averaging

/-!
# Weighted graphs and heat kernels

Section 3 of the paper: weighted graphs, the Markov operator, heat kernels, the standing
assumptions, and the comparison of the heat kernel functionals at different times (Lemma 4.2).
-/

open scoped ENNReal NNReal
open MeasureTheory

noncomputable section

namespace WeakMono

/-! ## Section 3: weighted graphs -/

/-- A locally finite weighted graph with symmetric conductances; loops allowed.
`nbr x` is a finite set containing every `y` with `c x y ≠ 0`. -/
structure WeightedGraph (V : Type) where
  c : V → V → ℝ≥0
  symm : ∀ x y, c x y = c y x
  nbr : V → Finset V
  c_eq_zero : ∀ x y, y ∉ nbr x → c x y = 0
  mass_pos : ∀ x, 0 < ∑ y ∈ nbr x, c x y

namespace WeightedGraph

variable {V : Type} (G : WeightedGraph V)

/-- Vertex measure `E:def_conductance_measure`: `m(x) = ∑_y c_{xy}`. -/
def m (x : V) : ℝ≥0 := ∑ y ∈ G.nbr x, G.c x y

theorem m_pos (x : V) : 0 < G.m x := G.mass_pos x

/-- `m(x) = ∑'_y c_{xy}` (the finite sum is the full sum). -/
theorem m_eq_tsum (x : V) : (G.m x : ℝ≥0∞) = ∑' y, (G.c x y : ℝ≥0∞) := by
  rw [tsum_eq_sum (s := G.nbr x) (fun y hy => by simp [G.c_eq_zero x y hy])]
  simp [m]

/-- Transition probability `eq:transition`: `π(x,y) = c_{xy}/m(x)`. -/
def trans (x y : V) : ℝ≥0 := G.c x y / G.m x

/-- Underlying simple graph: `x ~ y` iff `x ≠ y` and `c_{xy} > 0`. -/
def toSimpleGraph : SimpleGraph V where
  Adj x y := x ≠ y ∧ G.c x y ≠ 0
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun h' => h.2 (by rw [G.symm]; exact h')⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The paper's standing assumption. -/
def Connected : Prop := G.toSimpleGraph.Connected

/-- Graph distance (edges have length one). -/
def dist (x y : V) : ℕ := G.toSimpleGraph.dist x y

/-- Closed ball `B(x,r) = {y : d(x,y) ≤ r}`. -/
def ball (x : V) (r : ℝ) : Set V := {y | (G.dist x y : ℝ) ≤ r}

/-- `V(x,r) = m(B(x,r))`. -/
def Vol (x : V) (r : ℝ) : ℝ≥0∞ :=
  ∑' y, (G.ball x r).indicator (fun y => (G.m y : ℝ≥0∞)) y

/-- `‖∇_p f‖_p = (∑_{x,y} c_{xy} |f(x) - f(y)|^p)^{1/p}`, `eq:gradient-edge-identity`. -/
def gradNorm (p : ℝ) (f : V → ℝ) : ℝ≥0∞ :=
  (∑' x, ∑' y, (G.c x y : ℝ≥0∞) * ENNReal.ofReal |f x - f y| ^ p) ^ (1 / p)

/-- Weighted edge perimeter `eq:graph-perimeter`: `Per(A) = ∑_{x ∈ A, y ∉ A} c_{xy}`. -/
def Per (A : Set V) : ℝ≥0∞ := ∑' (x : A) (y : ↥Aᶜ), (G.c x y : ℝ≥0∞)

/-! ### Assumptions (Definition 3.1, Definition 3.5, Definition 3.6, Definition 4.5) -/

/-- `(p₀)`. -/
def EdgeLB (ε : ℝ≥0) : Prop :=
  0 < ε ∧ ∀ x y, G.toSimpleGraph.Adj x y → ε ≤ G.trans x y

/-- `(LB)`. -/
def DiagLB (ε : ℝ≥0) : Prop := 0 < ε ∧ ∀ x, ε ≤ G.trans x x

/-- `(V_{d_f})`. -/
def VolGrowth (df : ℝ) : Prop :=
  ∃ cV CV : ℝ≥0, 0 < cV ∧ ∀ x (r : ℝ), 1 ≤ r →
    (cV : ℝ≥0∞) * ENNReal.ofReal (r ^ df) ≤ G.Vol x r ∧
    G.Vol x r ≤ (CV : ℝ≥0∞) * ENNReal.ofReal (r ^ df)

section Kernels

variable [DecidableEq V]

/-- `n`-step transition probabilities `π_n(x,y)`. -/
def transN : ℕ → V → V → ℝ≥0
  | 0, x, y => if x = y then 1 else 0
  | n + 1, x, y => ∑ z ∈ G.nbr x, G.trans x z * transN n z y

/-- Heat kernel `eq:heat-kernel`: `p_n(x,y) = π_n(x,y)/m(y)`. -/
def heatKernel (n : ℕ) (x y : V) : ℝ≥0 := G.transN n x y / G.m y

/-- The heat kernel as an `ℝ≥0∞`-valued kernel family for Section 2. -/
def heatK : ℕ → V → V → ℝ≥0∞ := fun n x y => (G.heatKernel n x y : ℝ≥0∞)

/-- `P^n f`. -/
def Pn : ℕ → (V → ℝ) → V → ℝ
  | 0, f => f
  | n + 1, f => fun x => ∑ z ∈ G.nbr x, (G.trans x z : ℝ) * Pn n f z

/-- Heat kernel functional `eq:Npn`: `𝒩^H_{p,n}`. -/
def NH (p : ℝ) (n : ℕ) (f : V → ℝ) : ℝ≥0∞ := Nfun G.m G.heatK p n f

/-- `(SG_{d_f,d_w})`, Definition 3.6 (with `d_f > 0`, `d_w ≥ 2` built in). -/
def SubGaussian (df dw : ℝ) : Prop :=
  0 < df ∧ 2 ≤ dw ∧
  ∃ c₁ c₂ c₃ c₄ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧ 0 < c₄ ∧
    (∀ n : ℕ, 1 ≤ n → ∀ x y,
      (G.heatKernel n x y : ℝ) ≤ c₁ * (n : ℝ) ^ (-(df / dw)) *
        Real.exp (-c₂ * ((G.dist x y : ℝ) / (n : ℝ) ^ (1 / dw)) ^ (dw / (dw - 1)))) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ x y, G.dist x y ≤ n →
      c₃ * (n : ℝ) ^ (-(df / dw)) *
        Real.exp (-c₄ * ((G.dist x y : ℝ) / (n : ℝ) ^ (1 / dw)) ^ (dw / (dw - 1)))
        ≤ (G.heatKernel n x y : ℝ) + G.heatKernel (n + 1) x y)

/-- The two estimates in `(SG_{d_f,d_w})` with their constants displayed. It is used to state
that a constant depends on the graph only through `c₁, c₂, c₃, c₄`. -/
def SubGaussianWith (df dw c₁ c₂ c₃ c₄ : ℝ) : Prop :=
  (∀ n : ℕ, 1 ≤ n → ∀ x y,
    (G.heatKernel n x y : ℝ) ≤ c₁ * (n : ℝ) ^ (-(df / dw)) *
      Real.exp (-c₂ * ((G.dist x y : ℝ) / (n : ℝ) ^ (1 / dw)) ^ (dw / (dw - 1)))) ∧
  (∀ n : ℕ, 1 ≤ n → ∀ x y, G.dist x y ≤ n →
    c₃ * (n : ℝ) ^ (-(df / dw)) *
      Real.exp (-c₄ * ((G.dist x y : ℝ) / (n : ℝ) ^ (1 / dw)) ^ (dw / (dw - 1)))
      ≤ (G.heatKernel n x y : ℝ) + G.heatKernel (n + 1) x y)

theorem subGaussian_iff_exists_with {df dw : ℝ} :
    G.SubGaussian df dw ↔ 0 < df ∧ 2 ≤ dw ∧ ∃ c₁ c₂ c₃ c₄ : ℝ,
      0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧ 0 < c₄ ∧ G.SubGaussianWith df dw c₁ c₂ c₃ c₄ := Iff.rfl

/-- `(wBE(κ))` with its constant displayed. -/
def WeakBEWith (dw κ C : ℝ) : Prop :=
  ∀ (f : V → ℝ) (M : ℝ), (∀ x, |f x| ≤ M) → ∀ n : ℕ, 1 ≤ n → ∀ x y,
    |G.Pn n f x - G.Pn n f y| ≤
      C * min 1 (((G.dist x y : ℝ) / (n : ℝ) ^ (1 / dw)) ^ κ) * M

/-- `(wBE(κ))`, Definition 4.5, with `‖f‖_∞ ≤ M` in place of the sup norm. -/
def WeakBE (dw κ : ℝ) : Prop :=
  ∃ C : ℝ, ∀ (f : V → ℝ) (M : ℝ), (∀ x, |f x| ≤ M) → ∀ n : ℕ, 1 ≤ n → ∀ x y,
    |G.Pn n f x - G.Pn n f y| ≤
      C * min 1 (((G.dist x y : ℝ) / (n : ℝ) ^ (1 / dw)) ^ κ) * M

/-- The estimate `eq:edge-smoothing` with its constant displayed. -/
def EdgeSmoothingWith (θ C : ℝ) : Prop :=
  ∀ (f : V → ℝ) (M : ℝ), (∀ x, |f x| ≤ M) → ∀ n : ℕ, 1 ≤ n →
    ∀ x y, G.toSimpleGraph.Adj x y →
      |G.Pn n f x - G.Pn n f y| ≤ C * (n : ℝ) ^ (-θ) * M

/-- Hypothesis `eq:edge-smoothing` of Theorem 4.13, with `θ = κ/d_w`. -/
def EdgeSmoothing (θ : ℝ) : Prop :=
  ∃ C : ℝ, ∀ (f : V → ℝ) (M : ℝ), (∀ x, |f x| ≤ M) → ∀ n : ℕ, 1 ≤ n →
    ∀ x y, G.toSimpleGraph.Adj x y →
      |G.Pn n f x - G.Pn n f y| ≤ C * (n : ℝ) ^ (-θ) * M

/-! ### Basic heat kernel facts -/

omit [DecidableEq V] in
/-- `m(x) π(x,y) = c_{xy}`. -/
theorem m_mul_trans (x y : V) : G.m x * G.trans x y = G.c x y := by
  have hx : G.m x ≠ 0 := (G.mass_pos x).ne'
  simp only [trans]
  field_simp

omit [DecidableEq V] in
/-- `∑_y π(x,y) = 1`. -/
theorem tsum_trans (x : V) : ∑' y, (G.trans x y : ℝ≥0∞) = 1 := by
  have hx : (G.m x : ℝ≥0∞) ≠ 0 := by exact_mod_cast (G.mass_pos x).ne'
  have h : ∀ y, (G.trans x y : ℝ≥0∞) = G.c x y / G.m x := fun y => by
    rw [trans, ENNReal.coe_div (G.m_pos x).ne']
  simp_rw [h, div_eq_mul_inv, ENNReal.tsum_mul_right, ← m_eq_tsum]
  exact ENNReal.mul_inv_cancel hx ENNReal.coe_ne_top

omit [DecidableEq V] in
/-- `π(x,y) ≤ 1`. -/
theorem trans_le_one (x y : V) : G.trans x y ≤ 1 := by
  have h : (G.trans x y : ℝ≥0∞) ≤ 1 :=
    (le_tsum (f := fun y => (G.trans x y : ℝ≥0∞)) y).trans_eq (G.tsum_trans x)
  exact_mod_cast h

/-- `π_1 = π`. -/
theorem transN_one (x y : V) : G.transN 1 x y = G.trans x y := by
  by_cases h : y ∈ G.nbr x
  · simp [transN, h]
  · simp [transN, h, trans, G.c_eq_zero x y h]

/-- `π_{n+1}(x,y) = ∑_z π(x,z) π_n(z,y)`, as a full sum. -/
theorem transN_succ_tsum (n : ℕ) (x y : V) :
    (G.transN (n + 1) x y : ℝ≥0∞) = ∑' z, (G.trans x z : ℝ≥0∞) * G.transN n z y := by
  rw [tsum_eq_sum (s := G.nbr x) (fun z hz => by simp [trans, G.c_eq_zero x z hz])]
  simp [transN]

/-- Chapman–Kolmogorov for transition probabilities. -/
theorem transN_add (a b : ℕ) (x y : V) :
    (G.transN (a + b) x y : ℝ≥0∞) = ∑' z, (G.transN a x z : ℝ≥0∞) * G.transN b z y := by
  induction a generalizing x with
  | zero =>
    rw [zero_add, tsum_eq_single x (fun z hz => by simp [transN, Ne.symm hz])]
    simp [transN]
  | succ a ih =>
    rw [Nat.add_right_comm, G.transN_succ_tsum (a + b)]
    simp_rw [ih, G.transN_succ_tsum a, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
    rw [tsum_comm]
    simp_rw [mul_assoc]

/-- `∑_y π_n(x,y) = 1`. -/
theorem tsum_transN (n : ℕ) (x : V) : ∑' y, (G.transN n x y : ℝ≥0∞) = 1 := by
  induction n generalizing x with
  | zero =>
    rw [tsum_eq_single x (fun y hy => by simp [transN, Ne.symm hy])]
    simp [transN]
  | succ n ih =>
    simp_rw [G.transN_succ_tsum n]
    rw [tsum_comm]
    simp_rw [ENNReal.tsum_mul_left, ih, mul_one]
    exact G.tsum_trans x

/-- Reversibility: `m(x) π_n(x,y) = m(y) π_n(y,x)`. -/
theorem m_mul_transN (n : ℕ) (x y : V) :
    (G.m x : ℝ≥0∞) * G.transN n x y = G.m y * G.transN n y x := by
  induction n generalizing x y with
  | zero =>
    by_cases h : x = y
    · subst h; rfl
    · simp [transN, h, Ne.symm h]
  | succ n ih =>
    have h1 : ∀ z w, (G.m z : ℝ≥0∞) * G.transN 1 z w = G.m w * G.transN 1 w z := by
      intro z w
      rw [transN_one, transN_one, ← ENNReal.coe_mul, ← ENNReal.coe_mul, m_mul_trans,
        m_mul_trans, G.symm]
    calc (G.m x : ℝ≥0∞) * G.transN (n + 1) x y
        = ∑' z, ((G.m x : ℝ≥0∞) * G.transN n x z) * G.transN 1 z y := by
          rw [G.transN_add n 1 x y, ← ENNReal.tsum_mul_left]
          simp_rw [mul_assoc]
      _ = ∑' z, (G.transN n z x : ℝ≥0∞) * ((G.m z : ℝ≥0∞) * G.transN 1 z y) := by
          congr 1; ext z; rw [ih x z]; ring
      _ = ∑' z, (G.m y : ℝ≥0∞) * (G.transN 1 y z * G.transN n z x) := by
          congr 1; ext z; rw [h1 z y]; ring
      _ = (G.m y : ℝ≥0∞) * G.transN (n + 1) y x := by
          rw [ENNReal.tsum_mul_left, G.transN_succ_tsum n y x]
          simp_rw [transN_one]

/-- A finite set containing the support of `π_k(x, ·)`. -/
def reach : ℕ → V → Finset V
  | 0, x => {x}
  | k + 1, x => (G.nbr x).biUnion fun z => reach k z

theorem transN_eq_zero_of_not_mem_reach :
    ∀ (k : ℕ) (x y : V), y ∉ G.reach k x → G.transN k x y = 0
  | 0, x, y, h => by
    simp only [reach, Finset.mem_singleton] at h
    simp [transN, Ne.symm h]
  | k + 1, x, y, h => by
    simp only [transN]
    apply Finset.sum_eq_zero
    intro z hz
    have hy : y ∉ G.reach k z := fun hy => h (by
      rw [reach]
      exact Finset.mem_biUnion.mpr ⟨z, hz, hy⟩)
    rw [transN_eq_zero_of_not_mem_reach k z y hy, mul_zero]

omit [DecidableEq V] in
theorem sum_trans_nbr (x : V) : ∑ z ∈ G.nbr x, (G.trans x z : ℝ) = 1 := by
  have h : ∑ z ∈ G.nbr x, G.trans x z = 1 := by
    simp only [trans]
    rw [← Finset.sum_div]
    exact div_self (G.m_pos x).ne'
  exact_mod_cast h

omit [DecidableEq V] in
/-- `P^k` is an `ℓ^∞` contraction. -/
theorem abs_Pn_le (k : ℕ) (g : V → ℝ) (M : ℝ) (hg : ∀ z, |g z| ≤ M) (x : V) :
    |G.Pn k g x| ≤ M := by
  induction k generalizing x with
  | zero => exact hg x
  | succ k ih =>
    simp only [Pn]
    calc |∑ z ∈ G.nbr x, (G.trans x z : ℝ) * G.Pn k g z|
        ≤ ∑ z ∈ G.nbr x, |(G.trans x z : ℝ) * G.Pn k g z| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ z ∈ G.nbr x, (G.trans x z : ℝ) * M := Finset.sum_le_sum fun z _ => by
          rw [abs_mul, abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left (ih z) (by positivity)
      _ = M := by rw [← Finset.sum_mul, G.sum_trans_nbr, one_mul]

/-- `P^k g(x) = ∑_y π_k(x,y) g(y)`, as a finite sum. -/
theorem Pn_eq_sum (k : ℕ) (g : V → ℝ) (x : V) :
    G.Pn k g x = ∑ y ∈ G.reach k x, (G.transN k x y : ℝ) * g y := by
  induction k generalizing x with
  | zero => simp [Pn, reach, transN]
  | succ k ih =>
    have hsub : ∀ z ∈ G.nbr x, ∑ y ∈ G.reach k z, (G.transN k z y : ℝ) * g y =
        ∑ y ∈ G.reach (k + 1) x, (G.transN k z y : ℝ) * g y := by
      intro z hz
      apply Finset.sum_subset
      · intro y hy
        rw [reach]
        exact Finset.mem_biUnion.mpr ⟨z, hz, hy⟩
      · intro y _ hy
        rw [G.transN_eq_zero_of_not_mem_reach k z y hy]
        simp
    calc G.Pn (k + 1) g x = ∑ z ∈ G.nbr x, (G.trans x z : ℝ) *
          ∑ y ∈ G.reach (k + 1) x, (G.transN k z y : ℝ) * g y := by
          simp only [Pn]
          refine Finset.sum_congr rfl fun z hz => ?_
          rw [ih, hsub z hz]
      _ = ∑ y ∈ G.reach (k + 1) x, ∑ z ∈ G.nbr x,
            (G.trans x z : ℝ) * ((G.transN k z y : ℝ) * g y) := by
          simp_rw [Finset.mul_sum]
          exact Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun y _ => ?_
          simp only [transN]
          push_cast
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun z _ => by ring

/-- `∑_{y} π_k(x,y) = 1`, as a finite real sum. -/
theorem sum_reach_transN (k : ℕ) (x : V) : ∑ y ∈ G.reach k x, (G.transN k x y : ℝ) = 1 := by
  have h := G.tsum_transN k x
  rw [tsum_eq_sum (s := G.reach k x)
    (fun y hy => by simp [G.transN_eq_zero_of_not_mem_reach k x y hy])] at h
  have h' : ∑ y ∈ G.reach k x, G.transN k x y = 1 := by exact_mod_cast h
  exact_mod_cast h'

theorem transN_ne_zero_mem {j : ℕ} {x y : V} (h : G.transN j x y ≠ 0) : y ∈ G.reach j x := by
  by_contra hy
  exact h (G.transN_eq_zero_of_not_mem_reach j x y hy)

theorem transN_eq_zero_symm {j : ℕ} {x y : V} (h : G.transN j x y = 0) :
    G.transN j y x = 0 := by
  have e := G.m_mul_transN j x y
  rw [h, ENNReal.coe_zero, mul_zero, eq_comm, mul_eq_zero] at e
  rcases e with e | e
  · exact absurd (by exact_mod_cast e) (G.m_pos y).ne'
  · exact_mod_cast e

theorem mem_reach_symm {j : ℕ} {x y : V} (h : G.transN j x y ≠ 0) : x ∈ G.reach j y :=
  G.transN_ne_zero_mem fun h0 => h (G.transN_eq_zero_symm h0)

theorem mem_reach_add : ∀ (i j : ℕ) (x y z : V), y ∈ G.reach i x → z ∈ G.reach j y →
    z ∈ G.reach (i + j) x
  | 0, j, x, y, z, hy, hz => by
    simp only [reach, Finset.mem_singleton] at hy
    subst hy
    simpa using hz
  | i + 1, j, x, y, z, hy, hz => by
    rw [reach] at hy
    obtain ⟨w, hw, hyw⟩ := Finset.mem_biUnion.mp hy
    have h := mem_reach_add i j w y z hyw hz
    rw [show i + 1 + j = (i + j) + 1 by omega, reach]
    exact Finset.mem_biUnion.mpr ⟨w, hw, h⟩

/-- Vertices reachable in at most `N` steps. -/
def reachUpTo (N : ℕ) (x : V) : Finset V := (Finset.range (N + 1)).biUnion fun j => G.reach j x

theorem mem_reachUpTo {N j : ℕ} {x y : V} (hj : j ≤ N) (hy : y ∈ G.reach j x) :
    y ∈ G.reachUpTo N x :=
  Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr (by omega), hy⟩

theorem self_mem_reachUpTo (N : ℕ) (x : V) : x ∈ G.reachUpTo N x :=
  G.mem_reachUpTo (Nat.zero_le N) (by simp [reach])

/-- Chapman–Kolmogorov as a finite real sum. -/
theorem transN_add_sum (i j : ℕ) (x y : V) :
    (G.transN (i + j) x y : ℝ) = ∑ z ∈ G.reach i x, (G.transN i x z : ℝ) * G.transN j z y := by
  have h := G.transN_add i j x y
  rw [tsum_eq_sum (s := G.reach i x)
    (fun z hz => by simp [G.transN_eq_zero_of_not_mem_reach i x z hz])] at h
  have h' : G.transN (i + j) x y = ∑ z ∈ G.reach i x, G.transN i x z * G.transN j z y := by
    exact_mod_cast h
  rw [h']
  push_cast
  rfl

/-- Chapman–Kolmogorov over any finite set outside of which the summand vanishes. -/
theorem sum_eq_transN_add (i j : ℕ) (x y : V) (S : Finset V)
    (h : ∀ z ∉ S, (G.transN i x z : ℝ) * G.transN j z y = 0) :
    ∑ z ∈ S, (G.transN i x z : ℝ) * G.transN j z y = G.transN (i + j) x y := by
  rw [G.transN_add_sum i j x y]
  have e1 : ∑ z ∈ S, (G.transN i x z : ℝ) * G.transN j z y =
      ∑ z ∈ S ∪ G.reach i x, (G.transN i x z : ℝ) * G.transN j z y :=
    Finset.sum_subset Finset.subset_union_left (fun z _ hz => h z hz)
  have e2 : ∑ z ∈ G.reach i x, (G.transN i x z : ℝ) * G.transN j z y =
      ∑ z ∈ S ∪ G.reach i x, (G.transN i x z : ℝ) * G.transN j z y :=
    Finset.sum_subset Finset.subset_union_right
      (fun z _ hz => by rw [G.transN_eq_zero_of_not_mem_reach i x z hz]; simp)
  rw [e1, e2]

/-- Reversibility in `ℝ`. -/
theorem m_mul_transN_real (j : ℕ) (x y : V) :
    (G.m x : ℝ) * G.transN j x y = G.m y * G.transN j y x := by
  have e := G.m_mul_transN j x y
  have e' : G.m x * G.transN j x y = G.m y * G.transN j y x := by exact_mod_cast e
  exact_mod_cast e'

/-- `p_k(x,y) m(y) = π_k(x,y)`. -/
theorem heatKernel_mul_m (k : ℕ) (x y : V) : G.heatKernel k x y * G.m y = G.transN k x y := by
  simp only [heatKernel]
  exact div_mul_cancel₀ _ (G.m_pos y).ne'

theorem heatK_isAveraging : IsAveraging G.m G.heatK := by
  intro n x
  have h : ∀ y, G.heatK n x y * (G.m y : ℝ≥0∞) = G.transN n x y := fun y => by
    simp only [heatK, heatKernel]
    rw [ENNReal.coe_div (G.m_pos y).ne', ENNReal.div_mul_cancel _ ENNReal.coe_ne_top]
    exact_mod_cast (G.mass_pos y).ne'
  simp_rw [h]
  exact G.tsum_transN n x

theorem heatKernel_symm (n : ℕ) (x y : V) :
    G.heatKernel n x y = G.heatKernel n y x := by
  have h := G.m_mul_transN n x y
  norm_cast at h
  have hx : G.m x ≠ 0 := (G.mass_pos x).ne'
  have hy : G.m y ≠ 0 := (G.mass_pos y).ne'
  simp only [heatKernel]
  rw [div_eq_div_iff hy hx, mul_comm (G.transN n x y), mul_comm (G.transN n y x)]
  exact h

/-- Chapman–Kolmogorov `eq:kernel-properties`. -/
theorem heatK_add (n k : ℕ) (x y : V) :
    G.heatK (n + k) x y = ∑' z, G.heatK n x z * G.heatK k z y * (G.m z : ℝ≥0∞) := by
  simp only [heatK, heatKernel]
  have key : ∀ z, ((G.transN n x z / G.m z : ℝ≥0) : ℝ≥0∞) *
      ((G.transN k z y / G.m y : ℝ≥0) : ℝ≥0∞) * (G.m z : ℝ≥0∞) =
      (G.transN n x z : ℝ≥0∞) * G.transN k z y * (G.m y : ℝ≥0∞)⁻¹ := by
    intro z
    have hz : (G.m z : ℝ≥0∞) ≠ 0 := by exact_mod_cast (G.m_pos z).ne'
    rw [ENNReal.coe_div (G.m_pos z).ne', ENNReal.coe_div (G.m_pos y).ne', div_eq_mul_inv,
      div_eq_mul_inv]
    calc (G.transN n x z : ℝ≥0∞) * (G.m z : ℝ≥0∞)⁻¹ * (G.transN k z y * (G.m y : ℝ≥0∞)⁻¹) *
          G.m z
        = G.transN n x z * G.transN k z y * (G.m y : ℝ≥0∞)⁻¹ *
            ((G.m z : ℝ≥0∞)⁻¹ * G.m z) := by ring
      _ = _ := by rw [ENNReal.inv_mul_cancel hz ENNReal.coe_ne_top, mul_one]
  simp_rw [key]
  rw [ENNReal.tsum_mul_right, ← G.transN_add, ENNReal.coe_div (G.m_pos y).ne', div_eq_mul_inv]

/-- `p_1(x,y) m(x) m(y) = c_{xy}`. -/
theorem heatKernel_one_mul_m (x y : V) :
    G.heatKernel 1 x y * G.m x * G.m y = G.c x y := by
  have hx : G.m x ≠ 0 := (G.mass_pos x).ne'
  have hy : G.m y ≠ 0 := (G.mass_pos y).ne'
  simp only [heatKernel, transN_one, trans]
  field_simp

/-- `eq:intro-gradient`: `𝒩^H_{p,1}(f) = ‖∇_p f‖_p`. -/
theorem NH_one {p : ℝ} (hp : 0 < p) (f : V → ℝ) : G.NH p 1 f = G.gradNorm p f := by
  simp only [NH, Nfun, gradNorm]
  congr 1
  refine tsum_congr fun x => tsum_congr fun y => ?_
  have h : G.heatK 1 x y * (G.m x : ℝ≥0∞) * G.m y = G.c x y := by
    simp only [heatK]
    rw [← ENNReal.coe_mul, ← ENNReal.coe_mul, heatKernel_one_mul_m]
  rw [h, mul_comm]

/-- `eq:basic-upper`: `𝒩^H_{p,n}(f) ≤ 2 ‖f‖_p`. -/
theorem NH_le_two_ellpNorm {p : ℝ} (hp : 1 ≤ p) (n : ℕ) (f : V → ℝ) :
    G.NH p n f ≤ 2 * ellpNorm G.m p f := by
  have hp0 : 0 < p := by linarith
  have hnorm : ∀ x, ∑' y, G.heatK n x y * (G.m y : ℝ≥0∞) = 1 := G.heatK_isAveraging n
  have hsym : ∀ x y, G.heatK n x y = G.heatK n y x := fun x y => by
    simp only [heatK]
    rw [heatKernel_symm]
  set A := ∑' x, ENNReal.ofReal |f x| ^ p * (G.m x : ℝ≥0∞) with hA
  have h1 : ∀ x y, ENNReal.ofReal |f x - f y| ^ p ≤
      2 ^ (p - 1) * (ENNReal.ofReal |f x| ^ p + ENNReal.ofReal |f y| ^ p) := by
    intro x y
    refine le_trans ?_ (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp)
    apply ENNReal.rpow_le_rpow _ hp0.le
    rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    simpa using abs_sub_le (f x) 0 (f y)
  have h2 : ∑' x, ∑' y, ENNReal.ofReal |f x| ^ p *
      (G.heatK n x y * (G.m x : ℝ≥0∞) * (G.m y : ℝ≥0∞)) = A := by
    rw [hA]
    congr 1; ext x
    calc ∑' y, ENNReal.ofReal |f x| ^ p * (G.heatK n x y * (G.m x : ℝ≥0∞) * (G.m y : ℝ≥0∞))
        = ENNReal.ofReal |f x| ^ p * G.m x * ∑' y, G.heatK n x y * (G.m y : ℝ≥0∞) := by
          rw [← ENNReal.tsum_mul_left]
          congr 1; ext y; ring
      _ = _ := by rw [hnorm, mul_one]
  have h3 : ∑' x, ∑' y, ENNReal.ofReal |f y| ^ p *
      (G.heatK n x y * (G.m x : ℝ≥0∞) * (G.m y : ℝ≥0∞)) = A := by
    rw [tsum_comm, hA]
    congr 1; ext y
    calc ∑' x, ENNReal.ofReal |f y| ^ p * (G.heatK n x y * (G.m x : ℝ≥0∞) * (G.m y : ℝ≥0∞))
        = ENNReal.ofReal |f y| ^ p * G.m y * ∑' x, G.heatK n y x * (G.m x : ℝ≥0∞) := by
          rw [← ENNReal.tsum_mul_left]
          congr 1; ext x; rw [hsym x y]; ring
      _ = _ := by rw [hnorm, mul_one]
  have h4 : ∑' x, ∑' y, ENNReal.ofReal |f x - f y| ^ p *
      (G.heatK n x y * (G.m x : ℝ≥0∞) * (G.m y : ℝ≥0∞)) ≤ 2 ^ (p - 1) * (A + A) := by
    calc _ ≤ ∑' x, ∑' y, 2 ^ (p - 1) *
          (ENNReal.ofReal |f x| ^ p * (G.heatK n x y * (G.m x : ℝ≥0∞) * (G.m y : ℝ≥0∞)) +
            ENNReal.ofReal |f y| ^ p * (G.heatK n x y * (G.m x : ℝ≥0∞) * (G.m y : ℝ≥0∞))) := by
          refine tsum_le_tsum fun x => tsum_le_tsum fun y => ?_
          calc ENNReal.ofReal |f x - f y| ^ p * (G.heatK n x y * (G.m x : ℝ≥0∞) * (G.m y : ℝ≥0∞))
              ≤ (2 ^ (p - 1) * (ENNReal.ofReal |f x| ^ p + ENNReal.ofReal |f y| ^ p)) *
                  (G.heatK n x y * (G.m x : ℝ≥0∞) * (G.m y : ℝ≥0∞)) :=
                mul_le_mul_of_nonneg_right (h1 x y) zero_le
            _ = _ := by ring
      _ = 2 ^ (p - 1) * (A + A) := by
          simp_rw [ENNReal.tsum_mul_left, tsum_add, h2, h3]
  have h5 : (2 : ℝ≥0∞) ^ (p - 1) * (A + A) = 2 ^ p * A := by
    rw [← two_mul, ← mul_assoc]
    congr 1
    conv_rhs => rw [show p = (p - 1) + 1 by ring]
    rw [ENNReal.rpow_add _ _ two_ne_zero ENNReal.ofNat_ne_top, ENNReal.rpow_one]
  have hq : 0 ≤ 1 / p := (one_div_pos.mpr hp0).le
  simp only [NH, Nfun, ellpNorm]
  calc _ ≤ ((2 : ℝ≥0∞) ^ p * A) ^ (1 / p) := ENNReal.rpow_le_rpow (h4.trans_eq h5) hq
    _ = 2 * A ^ (1 / p) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hq, ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne',
          ENNReal.rpow_one]

/-- Under `(LB)`: `p_{n+1}(x,y) ≥ ε p_n(x,y)`. -/
theorem heatKernel_succ_ge {ε : ℝ≥0} (hLB : G.DiagLB ε) (n : ℕ) (x y : V) :
    ε * G.heatKernel n x y ≤ G.heatKernel (n + 1) x y := by
  have h : (ε : ℝ≥0∞) * G.transN n x y ≤ G.transN (n + 1) x y := by
    rw [G.transN_add n 1 x y]
    calc (ε : ℝ≥0∞) * G.transN n x y = G.transN n x y * ε := mul_comm _ _
      _ ≤ G.transN n x y * G.transN 1 y y := by
          gcongr
          rw [transN_one]
          exact_mod_cast hLB.2 y
      _ ≤ ∑' z, (G.transN n x z : ℝ≥0∞) * G.transN 1 z y :=
          le_tsum (f := fun z => (G.transN n x z : ℝ≥0∞) * G.transN 1 z y) y
  have h' : ε * G.transN n x y ≤ G.transN (n + 1) x y := by exact_mod_cast h
  simp only [heatKernel]
  rw [← mul_div_assoc]
  gcongr

/-! ### Lemma 4.2: comparison at different times -/

/-- `𝒩^H_{p,n}(f)^p` as a double series. -/
theorem NH_rpow_eq {p : ℝ} (hp : 0 < p) (n : ℕ) (f : V → ℝ) :
    G.NH p n f ^ p = ∑' x, ∑' y, ENNReal.ofReal |f x - f y| ^ p *
      (G.heatK n x y * (G.m x : ℝ≥0∞) * (G.m y : ℝ≥0∞)) := by
  simp only [NH, Nfun]
  rw [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]

/-- Lemma 4.2(i): `𝒩_{p,l+n} ≤ 𝒩_{p,l} + 𝒩_{p,n}`. -/
theorem NH_add_le {p : ℝ} (hp : 1 ≤ p) (l n : ℕ) (f : V → ℝ) :
    G.NH p (l + n) f ≤ G.NH p l f + G.NH p n f := by
  have hp0 : 0 < p := by linarith
  have hq : 0 ≤ 1 / p := (one_div_pos.mpr hp0).le
  have hsyml : ∀ x z, G.heatK l x z = G.heatK l z x := fun x z => by
    simp only [heatK]
    rw [heatKernel_symm]
  have hpow : ∀ c w : ℝ≥0∞, (c * w ^ (1 / p)) ^ p = c ^ p * w := fun c w => by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
      ENNReal.rpow_one]
  let W : V → V → V → ℝ≥0∞ := fun x y z =>
    G.heatK l x z * G.heatK n z y * (G.m x : ℝ≥0∞) * (G.m y : ℝ≥0∞) * (G.m z : ℝ≥0∞)
  let a : V → V → V → ℝ≥0∞ := fun x y z => ENNReal.ofReal |f x - f z| * W x y z ^ (1 / p)
  let b : V → V → V → ℝ≥0∞ := fun x y z => ENNReal.ofReal |f z - f y| * W x y z ^ (1 / p)
  have hS : G.NH p (l + n) f ^ p =
      ∑' x, ∑' y, ∑' z, ENNReal.ofReal |f x - f y| ^ p * W x y z := by
    rw [G.NH_rpow_eq hp0]
    congr 1; ext x; congr 1; ext y
    rw [G.heatK_add l n x y, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_right,
      ← ENNReal.tsum_mul_left]
    congr 1; ext z
    simp only [W]
    ring
  have hle : ∀ x y z, ENNReal.ofReal |f x - f y| ^ p * W x y z ≤ (a x y z + b x y z) ^ p := by
    intro x y z
    have e : a x y z + b x y z =
        (ENNReal.ofReal |f x - f z| + ENNReal.ofReal |f z - f y|) * W x y z ^ (1 / p) := by
      simp only [a, b]
      ring
    rw [e, hpow]
    have h : ENNReal.ofReal |f x - f y| ≤ ENNReal.ofReal |f x - f z| + ENNReal.ofReal |f z - f y| := by
      rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (abs_sub_le _ _ _)
    exact mul_le_mul_of_nonneg_right (ENNReal.rpow_le_rpow h hp0.le) zero_le
  have hA : ∑' x, ∑' y, ∑' z, a x y z ^ p = G.NH p l f ^ p := by
    rw [G.NH_rpow_eq hp0]
    congr 1; ext x
    rw [tsum_comm]
    congr 1; ext z
    simp only [a, hpow, W]
    calc ∑' y, ENNReal.ofReal |f x - f z| ^ p * (G.heatK l x z * G.heatK n z y *
          (G.m x : ℝ≥0∞) * (G.m y : ℝ≥0∞) * (G.m z : ℝ≥0∞))
        = ENNReal.ofReal |f x - f z| ^ p * (G.heatK l x z * (G.m x : ℝ≥0∞) * (G.m z : ℝ≥0∞)) *
            ∑' y, G.heatK n z y * (G.m y : ℝ≥0∞) := by
          rw [← ENNReal.tsum_mul_left]
          congr 1; ext y; ring
      _ = _ := by rw [G.heatK_isAveraging n z, mul_one]
  have hB : ∑' x, ∑' y, ∑' z, b x y z ^ p = G.NH p n f ^ p := by
    have e1 : ∑' x, ∑' y, ∑' z, b x y z ^ p = ∑' z, ∑' y, ∑' x, b x y z ^ p := by
      calc _ = ∑' x, ∑' z, ∑' y, b x y z ^ p := by
            congr 1; ext x; exact tsum_comm
        _ = ∑' z, ∑' x, ∑' y, b x y z ^ p := tsum_comm
        _ = _ := by congr 1; ext z; exact tsum_comm
    rw [e1, G.NH_rpow_eq hp0]
    congr 1; ext z; congr 1; ext y
    simp only [b, hpow, W]
    calc ∑' x, ENNReal.ofReal |f z - f y| ^ p * (G.heatK l x z * G.heatK n z y *
          (G.m x : ℝ≥0∞) * (G.m y : ℝ≥0∞) * (G.m z : ℝ≥0∞))
        = ENNReal.ofReal |f z - f y| ^ p * (G.heatK n z y * (G.m z : ℝ≥0∞) * (G.m y : ℝ≥0∞)) *
            ∑' x, G.heatK l z x * (G.m x : ℝ≥0∞) := by
          rw [← ENNReal.tsum_mul_left]
          congr 1; ext x; rw [hsyml x z]; ring
      _ = _ := by rw [G.heatK_isAveraging l z, mul_one]
  calc G.NH p (l + n) f = (G.NH p (l + n) f ^ p) ^ (1 / p) := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
    _ ≤ (∑' x, ∑' y, ∑' z, (a x y z + b x y z) ^ p) ^ (1 / p) := by
        rw [hS]
        apply ENNReal.rpow_le_rpow _ hq
        exact tsum_le_tsum fun x => tsum_le_tsum fun y => tsum_le_tsum fun z => hle x y z
    _ ≤ (∑' x, ∑' y, ∑' z, a x y z ^ p) ^ (1 / p) + (∑' x, ∑' y, ∑' z, b x y z ^ p) ^ (1 / p) := by
        rw [tsum_tsum_tsum_eq (fun x y z => (a x y z + b x y z) ^ p),
          tsum_tsum_tsum_eq (fun x y z => a x y z ^ p), tsum_tsum_tsum_eq (fun x y z => b x y z ^ p)]
        exact tsum_Lp_add_le hp _ _
    _ = G.NH p l f + G.NH p n f := by
        rw [hA, hB, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne',
          ENNReal.rpow_one, ENNReal.rpow_one]

/-- `𝒩_{p,0} = 0`. -/
theorem NH_zero {p : ℝ} (hp : 0 < p) (f : V → ℝ) : G.NH p 0 f = 0 := by
  simp only [NH, Nfun]
  have h : ∀ x y, ENNReal.ofReal |f x - f y| ^ p *
      (G.heatK 0 x y * (G.m x : ℝ≥0∞) * (G.m y : ℝ≥0∞)) = 0 := by
    intro x y
    by_cases hxy : x = y
    · subst hxy
      simp [ENNReal.zero_rpow_of_pos hp]
    · simp [heatK, heatKernel, transN, hxy]
  simp [h, hp]

/-- Triangle inequality for a coupling with prescribed marginals; this is the
common core of Lemma 4.2 (i) and (ii). -/
theorem NH_le_of_coupling {p : ℝ} (hp : 1 ≤ p) (f : V → ℝ) {N L M : ℕ}
    (W : V → V → V → ℝ≥0∞)
    (hz : ∀ x y, ∑' z, W x y z = G.heatK N x y * (G.m x : ℝ≥0∞) * (G.m y : ℝ≥0∞))
    (hy : ∀ x z, ∑' y, W x y z = G.heatK L x z * (G.m x : ℝ≥0∞) * (G.m z : ℝ≥0∞))
    (hx : ∀ y z, ∑' x, W x y z = G.heatK M z y * (G.m z : ℝ≥0∞) * (G.m y : ℝ≥0∞)) :
    G.NH p N f ≤ G.NH p L f + G.NH p M f := by
  have hp0 : 0 < p := by linarith
  have hq : 0 ≤ 1 / p := (one_div_pos.mpr hp0).le
  have hpow : ∀ c w : ℝ≥0∞, (c * w ^ (1 / p)) ^ p = c ^ p * w := fun c w => by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
      ENNReal.rpow_one]
  let a : V → V → V → ℝ≥0∞ := fun x y z => ENNReal.ofReal |f x - f z| * W x y z ^ (1 / p)
  let b : V → V → V → ℝ≥0∞ := fun x y z => ENNReal.ofReal |f z - f y| * W x y z ^ (1 / p)
  have hS : G.NH p N f ^ p = ∑' x, ∑' y, ∑' z, ENNReal.ofReal |f x - f y| ^ p * W x y z := by
    rw [G.NH_rpow_eq hp0]
    congr 1; ext x; congr 1; ext y
    rw [← hz x y, ENNReal.tsum_mul_left]
  have hle : ∀ x y z, ENNReal.ofReal |f x - f y| ^ p * W x y z ≤ (a x y z + b x y z) ^ p := by
    intro x y z
    have e : a x y z + b x y z =
        (ENNReal.ofReal |f x - f z| + ENNReal.ofReal |f z - f y|) * W x y z ^ (1 / p) := by
      simp only [a, b]
      ring
    rw [e, hpow]
    have h : ENNReal.ofReal |f x - f y| ≤
        ENNReal.ofReal |f x - f z| + ENNReal.ofReal |f z - f y| := by
      rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (abs_sub_le _ _ _)
    exact mul_le_mul_of_nonneg_right (ENNReal.rpow_le_rpow h hp0.le) zero_le
  have hA : ∑' x, ∑' y, ∑' z, a x y z ^ p = G.NH p L f ^ p := by
    rw [G.NH_rpow_eq hp0]
    congr 1; ext x
    rw [tsum_comm]
    congr 1; ext z
    simp only [a, hpow]
    rw [ENNReal.tsum_mul_left, hy x z]
  have hB : ∑' x, ∑' y, ∑' z, b x y z ^ p = G.NH p M f ^ p := by
    have e1 : ∑' x, ∑' y, ∑' z, b x y z ^ p = ∑' z, ∑' y, ∑' x, b x y z ^ p := by
      calc _ = ∑' x, ∑' z, ∑' y, b x y z ^ p := by
            congr 1; ext x; exact tsum_comm
        _ = ∑' z, ∑' x, ∑' y, b x y z ^ p := tsum_comm
        _ = _ := by congr 1; ext z; exact tsum_comm
    rw [e1, G.NH_rpow_eq hp0]
    congr 1; ext z; congr 1; ext y
    simp only [b, hpow]
    rw [ENNReal.tsum_mul_left, hx y z]
  calc G.NH p N f = (G.NH p N f ^ p) ^ (1 / p) := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
    _ ≤ (∑' x, ∑' y, ∑' z, (a x y z + b x y z) ^ p) ^ (1 / p) := by
        rw [hS]
        apply ENNReal.rpow_le_rpow _ hq
        exact tsum_le_tsum fun x => tsum_le_tsum fun y => tsum_le_tsum fun z => hle x y z
    _ ≤ (∑' x, ∑' y, ∑' z, a x y z ^ p) ^ (1 / p) +
          (∑' x, ∑' y, ∑' z, b x y z ^ p) ^ (1 / p) := by
        rw [tsum_tsum_tsum_eq (fun x y z => (a x y z + b x y z) ^ p),
          tsum_tsum_tsum_eq (fun x y z => a x y z ^ p),
          tsum_tsum_tsum_eq (fun x y z => b x y z ^ p)]
        exact tsum_Lp_add_le hp _ _
    _ = G.NH p L f + G.NH p M f := by
        rw [hA, hB, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne',
          ENNReal.rpow_one, ENNReal.rpow_one]

/-- Under `(LB)`: `ε^{1/p} 𝒩_{p,r} ≤ 𝒩_{p,r+1}`. -/
theorem NH_succ_ge {p : ℝ} (hp : 0 < p) {ε : ℝ≥0} (hLB : G.DiagLB ε) (r : ℕ) (f : V → ℝ) :
    (ε : ℝ≥0∞) ^ (1 / p) * G.NH p r f ≤ G.NH p (r + 1) f := by
  have hq : 0 ≤ 1 / p := (one_div_pos.mpr hp).le
  have key : (ε : ℝ≥0∞) * G.NH p r f ^ p ≤ G.NH p (r + 1) f ^ p := by
    rw [G.NH_rpow_eq hp, G.NH_rpow_eq hp, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun x => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun y => ?_
    have h : (ε : ℝ≥0∞) * G.heatK r x y ≤ G.heatK (r + 1) x y := by
      simp only [heatK]
      exact_mod_cast G.heatKernel_succ_ge hLB r x y
    calc (ε : ℝ≥0∞) * (ENNReal.ofReal |f x - f y| ^ p *
          (G.heatK r x y * (G.m x : ℝ≥0∞) * (G.m y : ℝ≥0∞)))
        = ENNReal.ofReal |f x - f y| ^ p *
          ((ε : ℝ≥0∞) * G.heatK r x y * (G.m x : ℝ≥0∞) * (G.m y : ℝ≥0∞)) := by ring
      _ ≤ ENNReal.ofReal |f x - f y| ^ p *
          (G.heatK (r + 1) x y * (G.m x : ℝ≥0∞) * (G.m y : ℝ≥0∞)) := by gcongr
  calc (ε : ℝ≥0∞) ^ (1 / p) * G.NH p r f = ((ε : ℝ≥0∞) * G.NH p r f ^ p) ^ (1 / p) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hq, ← ENNReal.rpow_mul, mul_one_div_cancel hp.ne',
          ENNReal.rpow_one]
    _ ≤ (G.NH p (r + 1) f ^ p) ^ (1 / p) := ENNReal.rpow_le_rpow key hq
    _ = G.NH p (r + 1) f := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]

/-- Consequence of Lemma 4.2(i): `𝒩_{p,An} ≤ A 𝒩_{p,n}`. -/
theorem NH_mul_le {p : ℝ} (hp : 1 ≤ p) (A n : ℕ) (f : V → ℝ) :
    G.NH p (A * n) f ≤ A * G.NH p n f := by
  have hp0 : 0 < p := by linarith
  induction A with
  | zero => simp [G.NH_zero hp0]
  | succ A ih =>
    rw [Nat.succ_mul]
    calc G.NH p (A * n + n) f ≤ G.NH p (A * n) f + G.NH p n f := G.NH_add_le hp _ _ f
      _ ≤ A * G.NH p n f + G.NH p n f := by gcongr
      _ = ((A + 1 : ℕ) : ℝ≥0∞) * G.NH p n f := by push_cast; ring

/-- `P(p, 1)` holds on every weighted graph for every `p ≥ 1`, so the set of admissible
heat kernel exponents is never empty. -/
theorem heat_propP_one {p : ℝ} (hp : 1 ≤ p) : PropP G.m G.heatK p 1 := by
  refine ⟨1, fun f _ n _ => ?_⟩
  simpa [NH] using G.NH_mul_le hp n 1 f

/-- Lemma 4.2(ii): `𝒩_{p,2k} ≤ 2 𝒩_{p,s}` for `1 ≤ k ≤ s`. -/
theorem NH_two_mul_le {p : ℝ} (hp : 1 ≤ p) {k s : ℕ} (hk : 1 ≤ k) (hks : k ≤ s)
    (f : V → ℝ) : G.NH p (2 * k) f ≤ 2 * G.NH p s f := by
  obtain ⟨j, rfl⟩ : ∃ j, s = k + j := ⟨s - k, by omega⟩
  have hsym : ∀ i x y, G.heatK i x y = G.heatK i y x := fun i x y => by
    simp only [heatK]
    rw [heatKernel_symm]
  have hnorm' : ∀ i t, ∑' z, G.heatK i z t * (G.m z : ℝ≥0∞) = 1 := fun i t => by
    rw [← G.heatK_isAveraging i t]
    congr 1; ext z; rw [hsym i z t]
  let W : V → V → V → ℝ≥0∞ := fun x y z => ∑' t, G.heatK k x t * G.heatK k y t *
    G.heatK j z t * (G.m t : ℝ≥0∞) * (G.m z : ℝ≥0∞) * (G.m x : ℝ≥0∞) * (G.m y : ℝ≥0∞)
  have h := G.NH_le_of_coupling hp f (N := 2 * k) (L := k + j) (M := k + j) W ?_ ?_ ?_
  · exact h.trans_eq (two_mul _).symm
  · intro x y
    simp only [W]
    rw [tsum_comm]
    have e : ∀ t, ∑' z, G.heatK k x t * G.heatK k y t * G.heatK j z t * (G.m t : ℝ≥0∞) *
        (G.m z : ℝ≥0∞) * (G.m x : ℝ≥0∞) * (G.m y : ℝ≥0∞) =
        G.heatK k x t * G.heatK k y t * (G.m t : ℝ≥0∞) * (G.m x : ℝ≥0∞) * (G.m y : ℝ≥0∞) := by
      intro t
      calc _ = G.heatK k x t * G.heatK k y t * (G.m t : ℝ≥0∞) * (G.m x : ℝ≥0∞) *
            (G.m y : ℝ≥0∞) * ∑' z, G.heatK j z t * (G.m z : ℝ≥0∞) := by
            rw [← ENNReal.tsum_mul_left]
            congr 1; ext z; ring
        _ = _ := by rw [hnorm' j t, mul_one]
    simp_rw [e]
    rw [two_mul, G.heatK_add k k x y, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_right]
    congr 1; ext t
    rw [hsym k t y]
  · intro x z
    simp only [W]
    rw [tsum_comm]
    have e : ∀ t, ∑' y, G.heatK k x t * G.heatK k y t * G.heatK j z t * (G.m t : ℝ≥0∞) *
        (G.m z : ℝ≥0∞) * (G.m x : ℝ≥0∞) * (G.m y : ℝ≥0∞) =
        G.heatK k x t * G.heatK j z t * (G.m t : ℝ≥0∞) * (G.m x : ℝ≥0∞) * (G.m z : ℝ≥0∞) := by
      intro t
      calc _ = G.heatK k x t * G.heatK j z t * (G.m t : ℝ≥0∞) * (G.m x : ℝ≥0∞) *
            (G.m z : ℝ≥0∞) * ∑' y, G.heatK k y t * (G.m y : ℝ≥0∞) := by
            rw [← ENNReal.tsum_mul_left]
            congr 1; ext y; ring
        _ = _ := by rw [hnorm' k t, mul_one]
    simp_rw [e]
    rw [G.heatK_add k j x z, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_right]
    congr 1; ext t
    rw [hsym j t z]
  · intro y z
    simp only [W]
    rw [tsum_comm]
    have e : ∀ t, ∑' x, G.heatK k x t * G.heatK k y t * G.heatK j z t * (G.m t : ℝ≥0∞) *
        (G.m z : ℝ≥0∞) * (G.m x : ℝ≥0∞) * (G.m y : ℝ≥0∞) =
        G.heatK k y t * G.heatK j z t * (G.m t : ℝ≥0∞) * (G.m z : ℝ≥0∞) * (G.m y : ℝ≥0∞) := by
      intro t
      calc _ = G.heatK k y t * G.heatK j z t * (G.m t : ℝ≥0∞) * (G.m z : ℝ≥0∞) *
            (G.m y : ℝ≥0∞) * ∑' x, G.heatK k x t * (G.m x : ℝ≥0∞) := by
            rw [← ENNReal.tsum_mul_left]
            congr 1; ext x; ring
        _ = _ := by rw [hnorm' k t, mul_one]
    simp_rw [e]
    rw [add_comm k j, G.heatK_add j k z y, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_right]
    congr 1; ext t
    rw [hsym k t y]
    ring

/-- Lemma 4.2(iii), written as `ε^{1/p} 𝒩_{p,r} ≤ 2 𝒩_{p,s}` for `1 ≤ r ≤ s`. -/
theorem NH_le_of_le {p : ℝ} (hp : 1 ≤ p) {ε : ℝ≥0} (hLB : G.DiagLB ε)
    {r s : ℕ} (hr : 1 ≤ r) (hrs : r ≤ s) (f : V → ℝ) :
    (ε : ℝ≥0∞) ^ (1 / p) * G.NH p r f ≤ 2 * G.NH p s f := by
  have hp0 : 0 < p := by linarith
  rcases Nat.even_or_odd r with ⟨k, hk⟩ | ⟨k, hk⟩
  · have h2 := G.NH_two_mul_le hp (k := k) (s := s) (by omega) (by omega) f
    rw [show r = 2 * k by omega]
    rcases isEmpty_or_nonempty V with hV | ⟨⟨x0⟩⟩
    · have h0 : G.NH p (2 * k) f = 0 := by
        simp [NH, Nfun, hp0]
      rw [h0, mul_zero]
      exact zero_le
    · have hε : (ε : ℝ≥0∞) ≤ 1 := by
        exact_mod_cast (hLB.2 x0).trans (G.trans_le_one x0 x0)
      have hε' : (ε : ℝ≥0∞) ^ (1 / p) ≤ 1 :=
        ENNReal.rpow_le_one hε (one_div_pos.mpr hp0).le
      calc (ε : ℝ≥0∞) ^ (1 / p) * G.NH p (2 * k) f ≤ 1 * G.NH p (2 * k) f :=
            mul_le_mul_of_nonneg_right hε' zero_le
        _ = G.NH p (2 * k) f := one_mul _
        _ ≤ 2 * G.NH p s f := h2
  · have h1 := G.NH_succ_ge hp0 hLB r f
    have h2 := G.NH_two_mul_le hp (k := k + 1) (s := s) (by omega) (by omega) f
    rw [show 2 * (k + 1) = r + 1 by omega] at h2
    exact h1.trans h2

end Kernels
end WeightedGraph
end WeakMono
