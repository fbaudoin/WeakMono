import WeakMono.DigitCells
import WeakMono.UnitLazy
import WeakMono.DiscreteVolume
import WeakMono.CarpetSpatial

/-!
# The graph of the planar Vicsek set

A square is retained when each pair of ternary digits is one of the four
corners or the center. The vertices are the retained unit squares, and two of
them are adjacent when they meet at a corner. Across two different blocks
there is at most one edge.

Another common model takes the centres and the corners of the retained squares
as vertices and joins each centre to its four corners. The map that sends a
square to its centre is a rough isometry: it doubles the graph distance, and
every corner is adjacent to a centre. Proposition 7.10 (`crit_roughIsometry`)
compares the critical exponents of two graphs related in this way, when both
satisfy (LB) and the sub-Gaussian estimates. The library proves the results of
Example 8.3 for the graph of squares and does not define the second graph.
-/

open scoped Classical NNReal ENNReal

noncomputable section

namespace WeakMono.Vicsek

abbrev Cell := DigitCells.Cell

def pattern : Finset Cell := {(0,0),(0,2),(1,1),(2,0),(2,2)}

abbrev Occupied := DigitCells.retained 3 pattern
abbrev cells := DigitCells.cells 3 pattern
abbrev block := DigitCells.block 3
abbrev offset := DigitCells.offset 3
abbrev join := DigitCells.join 3

private theorem pattern_coord (u : Cell) (hu : u ∈ pattern) : u.1 < 3 ∧ u.2 < 3 := by
  simp only [pattern,Finset.mem_insert,Finset.mem_singleton] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl <;> decide

theorem cells_card (n : ℕ) : (cells n).card = 5^n := by
  have h := DigitCells.cells_card (by decide : 0 < 3) pattern_coord n
  have h₅ : pattern.card = 5 := by decide
  simpa only [h₅] using h

theorem occupied_origin (n : ℕ) : Occupied n (0,0) :=
  DigitCells.retained_zero (by decide) (by decide : (0,0) ∈ pattern) n

theorem occupied_mono {n m : ℕ} (hnm : n ≤ m) {u : Cell} (hu : Occupied n u) : Occupied m u :=
  DigitCells.retained_mono (by decide) (by decide : (0,0) ∈ pattern) hnm hu

theorem occupied_one {u : Cell} : Occupied 1 u ↔ u ∈ pattern := by
  exact (DigitCells.mem_cells (base := 3) (P := pattern) (n := 1) (u := u)).symm.trans
    (by rw [DigitCells.cells_one pattern_coord])

def step (x y : Cell) : Prop := (x.1+1=y.1 ∨ y.1+1=x.1) ∧ (x.2+1=y.2 ∨ y.2+1=x.2)

theorem step_symm {x y : Cell} (h : step x y) : step y x := ⟨h.1.symm,h.2.symm⟩

/-- The simple graph of a finite Vicsek cell. -/
def finiteGraph (n : ℕ) : SimpleGraph Cell where
  Adj x y := Occupied n x ∧ Occupied n y ∧ step x y
  symm := ⟨fun _ _ h => ⟨h.2.1,h.1,step_symm h.2.2⟩⟩
  loopless := ⟨fun _ h => by have h' := h.2.2.1; omega⟩

instance (n : ℕ) (x y : Cell) : Decidable ((finiteGraph n).Adj x y) := Classical.propDecidable _

/-- The occupied sites of the infinite Vicsek graph. -/
abbrev Vertex := {x : Cell // ∃ n, Occupied n x}

/-- Corner adjacency for occupied sites in the infinite graph. -/
def infiniteGraph : SimpleGraph Vertex where
  Adj x y := step x y
  symm := ⟨fun _ _ h => step_symm h⟩
  loopless := ⟨fun _ h => by have h' := h.1; omega⟩

private theorem step_bounds {x y : Cell} (h : step x y) :
    x.1 ≤ y.1+1 ∧ y.1 ≤ x.1+1 ∧ x.2 ≤ y.2+1 ∧ y.2 ≤ x.2+1 := by
  have h₁ := h.1
  have h₂ := h.2
  omega

private theorem pattern_parity {u : Cell} (hu : u ∈ pattern) : u.1%2 = u.2%2 := by
  simp only [pattern,Finset.mem_insert,Finset.mem_singleton] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl <;> decide

theorem occupied_parity {n : ℕ} {u : Cell} (hu : Occupied n u) : u.1%2 = u.2%2 := by
  induction n generalizing u with
  | zero =>
    have h₁ : u.1=0 := by simpa using hu.1
    have h₂ : u.2=0 := by simpa using hu.2.1
    simp [h₁,h₂]
  | succ n ih =>
    obtain ⟨hb,ho⟩ := (DigitCells.retained_iff_split (by decide : 0 < 3) pattern n 1 u).mp hu
    have hb' := ih hb
    have ho' := pattern_parity (occupied_one.mp ho)
    have hu := DigitCells.join_block_offset 3 1 u
    simp only [DigitCells.block,DigitCells.offset,pow_one] at hb' ho'
    have h₁ := congrArg Prod.fst hu
    have h₂ := congrArg Prod.snd hu
    simp only [DigitCells.join,DigitCells.block,DigitCells.offset,pow_one] at h₁ h₂
    omega

theorem three_pow_odd (n : ℕ) : (3^n : ℕ)%2=1 := by
  induction n with
  | zero => decide
  | succ n ih => rw [pow_succ,Nat.mul_mod,ih]

private theorem digit_cross {a b k : ℕ} (hk : 0 < k) (h : a+1=b) :
    (a/k=b/k ∧ a%k+1=b%k) ∨ (a/k+1=b/k ∧ a%k=k-1 ∧ b%k=0) := by
  have hab : a/k ≤ b/k := Nat.div_le_div_right (by omega)
  have hba : b/k ≤ a/k+1 := by
    have h' := Nat.div_le_div_right (show b ≤ a+k by omega) (c := k)
    rwa [Nat.add_div_right _ hk] at h'
  have ea := Nat.mod_add_div a k
  have eb := Nat.mod_add_div b k
  have ha := Nat.mod_lt a hk
  have hb := Nat.mod_lt b hk
  rcases eq_or_lt_of_le hab with he | he
  · left
    refine ⟨he,?_⟩
    rw [he] at ea
    omega
  · have hh : a/k+1=b/k := by omega
    right
    refine ⟨hh,?_⟩
    rw [← hh,Nat.mul_add,Nat.mul_one] at eb
    omega

private theorem digit_cross_symm {a b k : ℕ} (hk : 0 < k) (h : a+1=b ∨ b+1=a) :
    (a/k=b/k ∧ (a%k+1=b%k ∨ b%k+1=a%k)) ∨
    (a/k+1=b/k ∧ a%k=k-1 ∧ b%k=0) ∨ (b/k+1=a/k ∧ b%k=k-1 ∧ a%k=0) := by
  rcases h with h | h
  · rcases digit_cross hk h with h | h
    · exact Or.inl ⟨h.1,Or.inl h.2⟩
    · exact Or.inr (Or.inl h)
  · rcases digit_cross hk h with h | h
    · exact Or.inl ⟨h.1.symm,Or.inr h.2⟩
    · exact Or.inr (Or.inr h)

/-- A fine edge either stays inside its block, or crosses a unique corner to
a diagonally adjacent block. -/
theorem step_split {m : ℕ} {x y : Cell} (hx : Occupied m (offset m x)) (hy : Occupied m (offset m y))
    (h : step x y) : (block m x=block m y ∧ step (offset m x) (offset m y)) ∨
      (step (block m x) (block m y) ∧
        ((x.1/3^m+1=y.1/3^m ∧ x.1%3^m=3^m-1 ∧ y.1%3^m=0) ∨
          (y.1/3^m+1=x.1/3^m ∧ y.1%3^m=3^m-1 ∧ x.1%3^m=0)) ∧
        ((x.2/3^m+1=y.2/3^m ∧ x.2%3^m=3^m-1 ∧ y.2%3^m=0) ∨
          (y.2/3^m+1=x.2/3^m ∧ y.2%3^m=3^m-1 ∧ x.2%3^m=0))) := by
  let k := 3^m
  have hk : 0 < k := by dsimp [k]; positivity
  have hodd : k%2=1 := three_pow_odd m
  have hx' := occupied_parity hx
  have hy' := occupied_parity hy
  change (x.1%k)%2=(x.2%k)%2 at hx'
  change (y.1%k)%2=(y.2%k)%2 at hy'
  have h₁ := digit_cross_symm hk h.1
  have h₂ := digit_cross_symm hk h.2
  rcases h₁ with h₁ | (h₁ | h₁) <;> rcases h₂ with h₂ | (h₂ | h₂)
  · exact Or.inl ⟨Prod.ext h₁.1 h₂.1,⟨h₁.2,h₂.2⟩⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact Or.inr ⟨⟨Or.inl h₁.1,Or.inl h₂.1⟩,Or.inl h₁,Or.inl h₂⟩
  · exact Or.inr ⟨⟨Or.inl h₁.1,Or.inr h₂.1⟩,Or.inl h₁,Or.inr h₂⟩
  · exfalso; omega
  · exact Or.inr ⟨⟨Or.inr h₁.1,Or.inl h₂.1⟩,Or.inr h₁,Or.inl h₂⟩
  · exact Or.inr ⟨⟨Or.inr h₁.1,Or.inr h₂.1⟩,Or.inr h₁,Or.inr h₂⟩

/-- The corner inside a block through which a given neighboring block is
connected. -/
def gate (m : ℕ) (a b : Cell) : Cell :=
  (if a.1 < b.1 then 3^m-1 else 0, if a.2 < b.2 then 3^m-1 else 0)

/-- Two sites in different blocks can be joined only at their facing gates. -/
theorem step_offset_gate {m : ℕ} {x y : Cell} (hx : Occupied m (offset m x))
    (hy : Occupied m (offset m y)) (h : step x y) (hne : block m x ≠ block m y) :
    step (block m x) (block m y) ∧ offset m x = gate m (block m x) (block m y) ∧
      offset m y = gate m (block m y) (block m x) := by
  rcases step_split hx hy h with h' | ⟨hs,h₁,h₂⟩
  · exact (hne h'.1).elim
  have coord {u v k : ℕ} (h : (u/k+1=v/k ∧ u%k=k-1 ∧ v%k=0) ∨
      (v/k+1=u/k ∧ v%k=k-1 ∧ u%k=0)) :
      u%k=(if u/k<v/k then k-1 else 0) ∧ v%k=(if v/k<u/k then k-1 else 0) := by
    rcases h with h | h <;> (split_ifs <;> omega)
  obtain ⟨hxu,hyu⟩ := coord h₁
  obtain ⟨hxv,hyv⟩ := coord h₂
  exact ⟨hs,Prod.ext hxu hxv,Prod.ext hyu hyv⟩

def candidates (x : Cell) : Finset Cell :=
  {(x.1+1,x.2+1),(x.1+1,x.2-1),(x.1-1,x.2+1),(x.1-1,x.2-1)}

theorem step_mem_candidates {x y : Cell} (h : step x y) : y ∈ candidates x := by
  simp only [candidates,Finset.mem_insert,Finset.mem_singleton,Prod.ext_iff]
  have h₁ := h.1
  have h₂ := h.2
  omega

private noncomputable def neighbors (x : Vertex) : Finset Vertex := (candidates x).subtype
  (fun y : Cell => ∃ n, Occupied n y) |>.filter (infiniteGraph.Adj x)

private theorem mem_neighbors (x y : Vertex) : y ∈ neighbors x ↔ infiniteGraph.Adj x y := by
  rw [neighbors,Finset.mem_filter,Finset.mem_subtype]
  exact ⟨And.right,fun h => ⟨step_mem_candidates h,h⟩⟩

end WeakMono.Vicsek

namespace WeakMono.Vicsek

/-- The four corners of a finite Vicsek cell. -/
def corner (m : ℕ) (u : Bool × Bool) : Cell :=
  (if u.1 then 3^m-1 else 0, if u.2 then 3^m-1 else 0)

/-- The cell's corner lying on the side of another cell. -/
def direction (a b : Cell) : Bool × Bool := (decide (a.1 < b.1),decide (a.2 < b.2))

theorem gate_eq_corner (m : ℕ) (a b : Cell) : gate m a b = corner m (direction a b) := by
  simp [gate,corner,direction]

private theorem join_corner_succ (m : ℕ) (u : Bool × Bool) :
    join m (corner 1 u) (corner m u) = corner (m+1) u := by
  have hw : 0 < (3 : ℕ)^m := by positivity
  have he : 2*3^m+(3^m-1)=3^(m+1)-1 := by rw [pow_succ]; omega
  obtain ⟨a,b⟩ := u
  cases a <;> cases b <;> exact Prod.ext (by simp [corner,DigitCells.join,he,pow_one])
    (by simp [corner,DigitCells.join,he,pow_one])

theorem occupied_corner (m : ℕ) (u : Bool × Bool) : Occupied m (corner m u) := by
  induction m with
  | zero =>
    have he : corner 0 u=(0,0) := by simp [corner]
    rw [he]
    exact occupied_origin _
  | succ m ih =>
    have h₁ : Occupied 1 (corner 1 u) := by
      apply occupied_one.mpr
      obtain ⟨a,b⟩ := u
      cases a <;> cases b <;> decide
    rw [← join_corner_succ m u]
    rw [add_comm]
    exact DigitCells.retained_join (by decide) h₁ ih

theorem occupied_gate (m : ℕ) (a b : Cell) : Occupied m (gate m a b) := by
  rw [gate_eq_corner]
  exact occupied_corner _ _

private theorem step_join_same (m : ℕ) (b : Cell) {u v : Cell} (h : step u v) :
    step (join m b u) (join m b v) := by
  have h₁ := h.1
  have h₂ := h.2
  simp only [step,DigitCells.join]
  omega

theorem step_join_gate (m : ℕ) {a b : Cell} (h : step a b) :
    step (join m a (gate m a b)) (join m b (gate m b a)) := by
  have hw : 0 < (3 : ℕ)^m := by positivity
  have hcoord {a b : ℕ} (h : a+1=b ∨ b+1=a) :
      a*3^m+(if a < b then 3^m-1 else 0)+1=b*3^m+(if b < a then 3^m-1 else 0) ∨
      b*3^m+(if b < a then 3^m-1 else 0)+1=a*3^m+(if a < b then 3^m-1 else 0) := by
    rcases h with he | he
    · left
      rw [ite_eq_left (show a < b by omega),ite_eq_right (show ¬b<a by omega),← he,Nat.add_mul,one_mul]
      omega
    · right
      rw [ite_eq_left (show b < a by omega),ite_eq_right (show ¬a<b by omega),← he,Nat.add_mul,one_mul]
      omega
  exact ⟨hcoord h.1,hcoord h.2⟩

abbrev translateHom {n m : ℕ} {b : Cell} (hb : Occupied n b) : finiteGraph m →g finiteGraph (n+m) :=
  ⟨join m b,fun h => ⟨DigitCells.retained_join (by decide) hb h.1,
    DigitCells.retained_join (by decide) hb h.2.1,step_join_same m b h.2.2⟩⟩

theorem gate_adj {n : ℕ} (m : ℕ) {a b : Cell} (h : (finiteGraph n).Adj a b) :
    (finiteGraph (n+m)).Adj (join m a (gate m a b)) (join m b (gate m b a)) :=
  ⟨DigitCells.retained_join (by decide) h.1 (occupied_gate m a b),
    DigitCells.retained_join (by decide) h.2.1 (occupied_gate m b a),step_join_gate m h.2.2⟩

private theorem levelOne_connect {a b : Cell} (ha : Occupied 1 a) (hb : Occupied 1 b) :
    a=b ∨ (finiteGraph 1).Adj a b ∨ ((finiteGraph 1).Adj a (1,1) ∧ (finiteGraph 1).Adj (1,1) b) := by
  have ha' := occupied_one.mp ha
  have hb' := occupied_one.mp hb
  have hc : Occupied 1 (1,1) := occupied_one.mpr (by decide)
  simp only [pattern,Finset.mem_insert,Finset.mem_singleton] at ha' hb'
  rcases ha' with rfl | rfl | rfl | rfl | rfl <;>
    rcases hb' with rfl | rfl | rfl | rfl | rfl <;>
    simp [finiteGraph, step, ha, hb, hc]

/-- Any two sites in an occupied cell of side `3^n` can be joined in at most
`3^n-1` edges, staying in that cell. -/
theorem exists_cell_walk {n : ℕ} {x y : Cell} (hx : Occupied n x) (hy : Occupied n y) :
    ∃ w : (finiteGraph n).Walk x y, w.length ≤ 3^n-1 := by
  induction n generalizing x y with
  | zero =>
    have hx' : x=(0,0) := Prod.ext (by simpa using hx.1) (by simpa using hx.2.1)
    have hy' : y=(0,0) := Prod.ext (by simpa using hy.1) (by simpa using hy.2.1)
    subst x y
    exact ⟨.nil,by simp⟩
  | succ n ih =>
    rw [show n+1=1+n by omega] at hx hy ⊢
    obtain ⟨hxb,hxo⟩ := (DigitCells.retained_iff_split (by decide) pattern 1 n x).mp hx
    obtain ⟨hyb,hyo⟩ := (DigitCells.retained_iff_split (by decide) pattern 1 n y).mp hy
    let a := block n x
    let b := block n y
    have hx' : join n a (offset n x)=x := DigitCells.join_block_offset 3 n x
    have hy' : join n b (offset n y)=y := DigitCells.join_block_offset 3 n y
    have hW : 0 < (3 : ℕ)^n := by positivity
    have hπ : ∀ {d : Cell}, Occupied 1 d → ∀ {u v : Cell}, Occupied n u → Occupied n v →
        ∃ p : (finiteGraph (1+n)).Walk (join n d u) (join n d v), p.length ≤ 3^n-1 := by
      intro d hd u v hu hv
      obtain ⟨p,hp⟩ := ih hu hv
      exact ⟨p.map (translateHom hd), (SimpleGraph.Walk.length_map (translateHom hd) p).le.trans hp⟩
    rcases levelOne_connect hxb hyb with h | h | ⟨h₁,h₂⟩
    · have hyo' : Occupied n (offset n y) := hyo
      obtain ⟨p,hp⟩ := hπ hxb hxo hyo'
      have hab : a=b := h
      have hY : join n a (offset n y)=y := by rw [hab,hy']
      exact ⟨p.copy hx' hY,by rw [SimpleGraph.Walk.length_copy,pow_add,pow_one]; omega⟩
    · obtain ⟨p,hp⟩ := hπ hxb hxo (occupied_gate n a b)
      obtain ⟨q,hq⟩ := hπ hyb (occupied_gate n b a) hyo
      let e := (gate_adj n h).toWalk
      refine ⟨((p.append e).append q).copy hx' hy',?_⟩
      simp only [SimpleGraph.Walk.length_copy,SimpleGraph.Walk.length_append, e,
        SimpleGraph.Adj.length_toWalk,pow_add,pow_one]
      omega
    · let c : Cell := (1,1)
      obtain ⟨p,hp⟩ := hπ hxb hxo (occupied_gate n a c)
      obtain ⟨q,hq⟩ := hπ h₁.2.1 (occupied_gate n c a) (occupied_gate n c b)
      obtain ⟨r,hr⟩ := hπ hyb (occupied_gate n b c) hyo
      let e := (gate_adj n h₁).toWalk
      let f := (gate_adj n h₂).toWalk
      refine ⟨((((p.append e).append q).append f).append r).copy hx' hy',?_⟩
      simp only [SimpleGraph.Walk.length_copy,SimpleGraph.Walk.length_append,e,f,
        SimpleGraph.Adj.length_toWalk,pow_add,pow_one]
      omega

theorem lift_walk {n : ℕ} {x y : Cell} (w : (finiteGraph n).Walk x y)
    (hx : ∃ k, Occupied k x) (hy : ∃ k, Occupied k y) :
    ∃ v : infiniteGraph.Walk ⟨x,hx⟩ ⟨y,hy⟩, v.length=w.length := by
  induction w with
  | nil => exact ⟨.nil,rfl⟩
  | @cons a b c hab w ih =>
    obtain ⟨v,hv⟩ := ih ⟨n,hab.2.1⟩ hy
    exact ⟨.cons (show infiniteGraph.Adj (⟨a,hx⟩ : Vertex) ⟨b,⟨n,hab.2.1⟩⟩ from hab.2.2) v,by simp [hv]⟩

instance : Nonempty Vertex := ⟨⟨(0,0),⟨0,occupied_origin 0⟩⟩⟩

theorem infinite_connected : infiniteGraph.Connected := by
  refine ⟨fun x y => ?_⟩
  obtain ⟨n,hx⟩ := x.property
  obtain ⟨m,hy⟩ := y.property
  obtain ⟨w,_⟩ := exists_cell_walk (occupied_mono (le_max_left n m) hx) (occupied_mono (le_max_right n m) hy)
  obtain ⟨v,_⟩ := lift_walk w x.property y.property
  exact ⟨v⟩

private theorem neighbors_nonempty (x : Vertex) : (neighbors x).Nonempty := by
  let o : Vertex := ⟨(0,0),⟨1,occupied_origin _⟩⟩
  let a : Vertex := ⟨(1,1),⟨1,occupied_one.mpr (by decide)⟩⟩
  have hoa : o ≠ a := by
    intro h
    have he : (0 : ℕ) = 1 := congrArg (fun q : Vertex => q.val.1) h
    omega
  have h {u v : Vertex} (p : infiniteGraph.Walk u v) (hne : u ≠ v) : ∃ w, infiniteGraph.Adj u w := by
    cases p with
    | nil => exact (hne rfl).elim
    | cons h _ => exact ⟨_,h⟩
  by_cases hx : x=o
  · subst x
    obtain ⟨w,hw⟩ := h (infinite_connected.preconnected o a).some hoa
    exact ⟨w,(mem_neighbors o w).mpr hw⟩
  · obtain ⟨w,hw⟩ := h (infinite_connected.preconnected x o).some hx
    exact ⟨w,(mem_neighbors x w).mpr hw⟩

/-- Unit edge conductances and holding rates for the Vicsek walk. -/
noncomputable def unitLazy : UnitLazy Vertex := ⟨infiniteGraph,neighbors,mem_neighbors,neighbors_nonempty⟩

noncomputable def graph : WeightedGraph Vertex := unitLazy.graph

theorem graph_connected : graph.Connected := unitLazy.graph_connected infinite_connected

theorem graph_diagLB : graph.DiagLB (1/2) := unitLazy.diagLB

end WeakMono.Vicsek

namespace WeakMono.Vicsek

theorem candidates_card_le (x : Cell) : (candidates x).card ≤ 4 := by
    dsimp only [candidates]
    have h₁ := Finset.card_insert_le (a := (x.1+1,x.2+1))
      (s := ({(x.1+1,x.2-1), (x.1-1,x.2+1),
        (x.1-1,x.2-1)} : Finset Cell))
    have h₂ := Finset.card_insert_le (a := (x.1+1,x.2-1))
      (s := ({(x.1-1,x.2+1), (x.1-1,x.2-1)} : Finset Cell))
    have h₃ := Finset.card_insert_le (a := (x.1-1,x.2+1))
      (s := ({(x.1-1,x.2-1)} : Finset Cell))
    simp only [Finset.card_singleton] at h₃
    omega

theorem degree_le_four (x : Vertex) : unitLazy.degree x ≤ 4 := by
  have h := candidates_card_le x
  change (neighbors x).card ≤ 4
  unfold neighbors
  refine (Finset.card_filter_le _ _).trans ?_
  rw [Finset.card_subtype]
  exact (Finset.card_filter_le _ _).trans h

theorem graph_edgeLB : graph.EdgeLB (1/8) := by
  have h := unitLazy.edgeLB (M := 4) (by decide) degree_le_four
  simpa only [graph] using (show unitLazy.graph.EdgeLB (1/8) from by norm_num at h ⊢; exact h)

private theorem walk_coords {x y : Vertex} (w : infiniteGraph.Walk x y)
    (axis : Cell → ℕ) (haxis : axis = Prod.fst ∨ axis = Prod.snd) :
    axis y ≤ axis x+w.length ∧ axis x ≤ axis y+w.length := by
  induction w with
  | nil => simp
  | @cons a b c hab w ih =>
    have e := step_bounds hab
    simp only [SimpleGraph.Walk.length_cons]
    rcases haxis with rfl | rfl <;> omega

theorem occupied_block_offset (m : ℕ) (x : Vertex) :
    (∃ n, Occupied n (block m x)) ∧ Occupied m (offset m x) := by
  obtain ⟨k,hx⟩ := x.property
  obtain ⟨hb,ho⟩ := (DigitCells.retained_iff_split (by decide) pattern k m x).mp
    (occupied_mono (Nat.le_add_right k m) hx)
  exact ⟨⟨k,hb⟩,ho⟩

private theorem ball_card_upper (x : Vertex) (l m : ℕ) (hl : l ≤ 3^m) :
    (graph.ballF l x).card ≤ 9 * 5^m := by
  let F : Vertex → Cell × Cell := fun y => (block m y,offset m y)
  have hmap : Set.MapsTo F (↑(graph.ballF l x) : Set Vertex)
      (↑(Carpet.blockWindow (block m x) ×ˢ cells m) : Set (Cell × Cell)) := by
    intro y hy
    have hd := (graph.mem_ballF graph_connected).mp hy
    obtain ⟨w,hw⟩ := infinite_connected.exists_walk_length_eq_dist x y
    have hw' : w.length ≤ 3^m := hw.le.trans ((unitLazy.dist_eq x y).symm.le.trans (hd.trans hl))
    obtain ⟨a,b⟩ := walk_coords w Prod.fst (Or.inl rfl)
    obtain ⟨c,d⟩ := walk_coords w Prod.snd (Or.inr rfl)
    refine Finset.mem_product.mpr ⟨?_,DigitCells.mem_cells.mpr (occupied_block_offset m y).2⟩
    unfold Carpet.blockWindow
    apply Finset.mem_product.mpr
    rw [Finset.mem_Icc,Finset.mem_Icc]
    exact ⟨Carpet.coarse_coord_bounds (by positivity : 0 < (3 : ℕ)^m)
      (by omega : (y : Cell).1 ≤ (x : Cell).1+3^m) (by omega : (x : Cell).1 ≤ (y : Cell).1+3^m),
      Carpet.coarse_coord_bounds (by positivity : 0 < (3 : ℕ)^m)
      (by omega : (y : Cell).2 ≤ (x : Cell).2+3^m) (by omega : (x : Cell).2 ≤ (y : Cell).2+3^m)⟩
  have hinj : (↑(graph.ballF l x) : Set Vertex).InjOn F := by
    intro y _ z _ he
    apply Subtype.ext
    simpa only [F,DigitCells.join_block_offset] using
      congrArg₂ (join m) (congrArg Prod.fst he) (congrArg Prod.snd he)
  calc
    _ ≤ (Carpet.blockWindow (block m x) ×ˢ cells m).card := Finset.card_le_card_of_injOn F hmap hinj
    _ ≤ _ := by
      rw [Finset.card_product,cells_card]
      exact Nat.mul_le_mul_right _ (Carpet.blockWindow_card _)

private theorem ball_card_lower (x : Vertex) (l m : ℕ) (hl : 1*3^m ≤ l) :
    5^m ≤ (graph.ballF l x).card := by
  obtain ⟨⟨n,hb⟩,hx⟩ := occupied_block_offset m x
  let F : ↥(cells m) → Vertex := fun u => ⟨join m (block m x) u,
    ⟨n+m,DigitCells.retained_join (by decide) hb (DigitCells.mem_cells.mp u.property)⟩⟩
  have hmap : Set.MapsTo F (↑((cells m).attach) : Set ↥(cells m)) (↑(graph.ballF l x) : Set Vertex) := by
    intro u _
    apply (graph.mem_ballF graph_connected).mpr
    change unitLazy.graph.dist x (F u) ≤ l
    rw [unitLazy.dist_eq]
    obtain ⟨p,hp⟩ := exists_cell_walk hx (DigitCells.mem_cells.mp u.property)
    let q := p.map (translateHom hb)
    have he : join m (block m x) (offset m x) = (x : Cell) := DigitCells.join_block_offset _ _ _
    obtain ⟨v,hv⟩ := lift_walk (q.copy he rfl) x.property (F u).property
    have hv' : v.length ≤ 3^m-1 := by
      refine hv.le.trans ?_
      exact (SimpleGraph.Walk.length_copy _ _ _).le.trans
        ((SimpleGraph.Walk.length_map (translateHom hb) p).le.trans hp)
    change infiniteGraph.dist x (F u) ≤ l
    exact (SimpleGraph.dist_le v).trans (hv'.trans (by omega))
  have hinj : (↑((cells m).attach) : Set ↥(cells m)).InjOn F := by
    intro u _ v _ h
    have hu := DigitCells.mem_cells.mp u.property
    have hv := DigitCells.mem_cells.mp v.property
    have he := congrArg (fun z : Vertex => offset m z) h
    apply Subtype.ext
    simpa only [F,DigitCells.offset_join _ _ hu.1 hu.2.1,DigitCells.offset_join _ _ hv.1 hv.2.1] using he
  simpa only [Finset.card_attach,cells_card] using Finset.card_le_card_of_injOn F hmap hinj

noncomputable def volumeDimension : ℝ := Real.log 5 / Real.log 3

noncomputable def walkDimension : ℝ := volumeDimension+1

theorem volumeDimension_pos : 0 < volumeDimension := by
  exact div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))

theorem three_pow_volumeDimension : (3 : ℝ)^volumeDimension = 5 := by
  rw [volumeDimension,Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3),mul_comm,
    div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 3)).ne',Real.exp_log (by norm_num)]

theorem one_le_volumeDimension : 1 ≤ volumeDimension := by
  apply (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 3)).mp
  rw [Real.rpow_one,three_pow_volumeDimension]
  norm_num

theorem graph_volGrowth : graph.VolGrowth volumeDimension :=
  graph.volGrowth_of_cell_counts graph_connected (by decide : 2 ≤ 3) (by decide : 1 ≤ 1) (by decide : 1 ≤ 9)
    volumeDimension_pos (by simpa using three_pow_volumeDimension) (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (0 : ℝ) < 2*(4 : ℕ)) (fun x => ⟨unitLazy.mass_lower x,unitLazy.mass_upper degree_le_four x⟩)
    ball_card_lower ball_card_upper

end WeakMono.Vicsek

namespace WeakMono.Vicsek

set_option backward.isDefEq.respectTransparency.types false in
/-- Two sites in the same or neighboring blocks can be joined using at most
one gate edge and two cell paths. -/
theorem dist_le_of_block_step (m : ℕ) (x y : Vertex)
    (h : block m x=block m y ∨ step (block m x) (block m y)) : graph.dist x y ≤ 2*3^m := by
  obtain ⟨⟨n,hxb⟩,hxo⟩ := occupied_block_offset m x
  obtain ⟨⟨k,hyb⟩,hyo⟩ := occupied_block_offset m y
  let N := max n k
  let a := block m x
  let b := block m y
  have ha : Occupied N a := occupied_mono (le_max_left _ _) hxb
  have hb : Occupied N b := occupied_mono (le_max_right _ _) hyb
  have hx : join m a (offset m x)=(x : Cell) := DigitCells.join_block_offset _ _ _
  have hy : join m b (offset m y)=(y : Cell) := DigitCells.join_block_offset _ _ _
  have hex : ∃ w : (finiteGraph (N+m)).Walk (x : Cell) (y : Cell), w.length≤2*3^m := by
    rcases h with he | hs
    · obtain ⟨w,hw⟩ := exists_cell_walk hxo hyo
      have hy' : join m a (offset m y)=(y : Cell) := by have e : a=b := he; rw [e,hy]
      refine ⟨(w.map (translateHom ha)).copy hx hy',?_⟩
      rw [SimpleGraph.Walk.length_copy,SimpleGraph.Walk.length_map]
      omega
    · let e := (gate_adj m (show (finiteGraph N).Adj a b from ⟨ha,hb,hs⟩)).toWalk
      obtain ⟨w,hw⟩ := exists_cell_walk hxo (occupied_gate m a b)
      obtain ⟨v,hv⟩ := exists_cell_walk (occupied_gate m b a) hyo
      refine ⟨(((w.map (translateHom ha)).append e).append (v.map (translateHom hb))).copy hx hy,?_⟩
      simp only [SimpleGraph.Walk.length_copy,SimpleGraph.Walk.length_append,
        SimpleGraph.Walk.length_map,e,SimpleGraph.Adj.length_toWalk]
      have hW : 0 < (3 : ℕ)^m := by positivity
      omega
  obtain ⟨w,hw⟩ := hex
  obtain ⟨v,hv⟩ := lift_walk w x.property y.property
  change unitLazy.graph.dist x y ≤ _
  rw [unitLazy.dist_eq]
  exact (SimpleGraph.dist_le v).trans (hv.le.trans hw)

end WeakMono.Vicsek
