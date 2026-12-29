import WeakMono.Basic

/-!
# The lazy walk with unit edge conductances

A finite neighbor enumeration supplies the mass and the holding
conductances. The hypotheses keep the underlying simple graph unchanged.
-/

open scoped BigOperators NNReal ENNReal Classical

namespace WeakMono

/-- A simple graph with a specified finite nonempty neighbor set at each vertex. -/
structure UnitLazy (V : Type) where
  simple : SimpleGraph V
  neighbors : V → Finset V
  mem_neighbors : ∀ x y, y ∈ neighbors x ↔ simple.Adj x y
  neighbors_nonempty : ∀ x, (neighbors x).Nonempty

namespace UnitLazy

variable {V : Type} [DecidableEq V] (U : UnitLazy V)

/-- The non-loop degree. -/
def degree (x : V) : ℕ := (U.neighbors x).card

omit [DecidableEq V] in
theorem degree_pos (x : V) : 0 < U.degree x := Finset.card_pos.mpr (U.neighbors_nonempty x)

private noncomputable def conductance (x y : V) : ℝ≥0 :=
  if x = y then (U.degree x : ℝ≥0) else if U.simple.Adj x y then 1 else 0

private theorem conductance_self (x : V) : U.conductance x x = U.degree x := by simp [conductance]

private theorem conductance_of_ne {x y : V} (h : x ≠ y) :
    U.conductance x y = if U.simple.Adj x y then 1 else 0 := by simp [conductance,h]

omit [DecidableEq V] in
private theorem loop_excluded (x : V) : x ∉ U.neighbors x :=
  fun h => U.simple.loopless.irrefl x ((U.mem_neighbors x x).mp h)

private theorem sum_conductance (x : V) :
    ∑ y ∈ insert x (U.neighbors x), U.conductance x y = 2*(U.degree x : ℝ≥0) := by
  rw [Finset.sum_insert (U.loop_excluded x),U.conductance_self]
  have he (y : V) (hy : y ∈ U.neighbors x) : U.conductance x y = 1 := by
    have h := (U.mem_neighbors x y).mp hy
    simp [U.conductance_of_ne h.ne,h]
  rw [Finset.sum_congr rfl he, Finset.sum_const, nsmul_eq_mul, mul_one, degree,two_mul]

/-- The weighted graph of the lazy simple random walk. -/
noncomputable def graph : WeightedGraph V where
  c := U.conductance
  symm := by
    intro x y
    by_cases h : x = y
    · subst y
      rfl
    · rw [U.conductance_of_ne h,U.conductance_of_ne (Ne.symm h)]
      have he : U.simple.Adj x y ↔ U.simple.Adj y x := ⟨fun h => h.symm,fun h => h.symm⟩
      simp only [he]
  nbr x := insert x (U.neighbors x)
  c_eq_zero := by
    intro x y hy
    have hne : x ≠ y := fun h => hy (h ▸ Finset.mem_insert_self _ _)
    have hadj : ¬ U.simple.Adj x y := fun h => hy (Finset.mem_insert_of_mem ((U.mem_neighbors x y).mpr h))
    simp [U.conductance_of_ne hne,hadj]
  mass_pos x := by
    rw [U.sum_conductance]
    have hd := U.degree_pos x
    positivity

theorem m_eq (x : V) : U.graph.m x = 2*(U.degree x : ℝ≥0) := U.sum_conductance x

theorem mass_lower (x : V) : (2 : ℝ) ≤ U.graph.m x := by
  have hm : (U.graph.m x : ℝ) = 2*(U.degree x : ℝ) := by exact_mod_cast U.m_eq x
  have hd : (1 : ℝ) ≤ U.degree x := by exact_mod_cast U.degree_pos x
  linarith

theorem mass_upper {M : ℕ} (hM : ∀ x, U.degree x ≤ M) (x : V) : (U.graph.m x : ℝ) ≤ 2*M := by
  have hm : (U.graph.m x : ℝ) = 2*(U.degree x : ℝ) := by exact_mod_cast U.m_eq x
  have hd : (U.degree x : ℝ) ≤ M := by exact_mod_cast hM x
  linarith

theorem adj_iff (x y : V) : U.graph.toSimpleGraph.Adj x y ↔ U.simple.Adj x y := by
  constructor
  · rintro ⟨hne,h⟩
    by_contra hbad
    exact h (by change U.conductance x y = 0; simp [U.conductance_of_ne hne,hbad])
  · intro h
    exact ⟨h.ne,by change U.conductance x y ≠ 0; simp [U.conductance_of_ne h.ne,h]⟩

@[simp] theorem toSimpleGraph_graph : U.graph.toSimpleGraph = U.simple :=
  SimpleGraph.ext (funext fun x => funext fun y => propext (U.adj_iff x y))

theorem c_of_adj {x y : V} (h : U.simple.Adj x y) : U.graph.c x y = 1 := by
  change U.conductance x y = 1
  simp [U.conductance_of_ne h.ne,h]

theorem c_of_not_adj {x y : V} (h : ¬ U.simple.Adj x y) (hne : x ≠ y) : U.graph.c x y = 0 := by
  change U.conductance x y = 0
  simp [U.conductance_of_ne hne,h]

theorem graph_connected (h : U.simple.Connected) : U.graph.Connected := by
  simpa only [WeightedGraph.Connected,U.toSimpleGraph_graph] using h

theorem dist_eq (x y : V) : U.graph.dist x y = U.simple.dist x y := by
  rw [WeightedGraph.dist,U.toSimpleGraph_graph]

/-- Holding probability is exactly one half. -/
theorem trans_self (x : V) : U.graph.trans x x = 1/2 := by
  rw [WeightedGraph.trans,U.m_eq]
  change U.conductance x x / (2*(U.degree x : ℝ≥0)) = 1/2
  rw [U.conductance_self]
  have hd : (U.degree x : ℝ≥0) ≠ 0 := by exact_mod_cast (U.degree_pos x).ne'
  field_simp [hd]

theorem diagLB : U.graph.DiagLB (1/2) := ⟨by norm_num,fun x => (U.trans_self x).ge⟩

theorem edgeLB {M : ℕ} (hM : 0 < M) (h : ∀ x, U.degree x ≤ M) : U.graph.EdgeLB (1/(2*M)) := by
  have hM' : (0 : ℝ≥0) < M := by exact_mod_cast hM
  refine ⟨by positivity,fun x y hy => ?_⟩
  rw [WeightedGraph.trans,U.c_of_adj ((U.adj_iff x y).mp hy)]
  apply one_div_le_one_div_of_le (U.graph.m_pos x)
  rw [U.m_eq]
  gcongr
  exact_mod_cast h x

end UnitLazy

end WeakMono
