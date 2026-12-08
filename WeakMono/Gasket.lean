import WeakMono.DigitCells
import WeakMono.UnitLazy
import WeakMono.DiscreteVolume
import WeakMono.CarpetExhaustion

/-! The infinite graphical Sierpiński gasket in triangular lattice coordinates. -/

open scoped Classical BigOperators NNReal

namespace WeakMono.Gasket

abbrev Cell := DigitCells.Cell

def pattern : Finset Cell := {(0,0),(1,0),(0,1)}
abbrev Anchored := DigitCells.retained 2 pattern
noncomputable abbrev anchors := DigitCells.cells 2 pattern
abbrev join := DigitCells.join 2

def east (a : Cell) (W : ℕ := 1) : Cell := (a.1+W,a.2)
def north (a : Cell) (W : ℕ := 1) : Cell := (a.1,a.2+W)

def cornerSet (a : Cell) (W : ℕ) : Finset Cell := {a,east a W,north a W}

def Tile (a x y : Cell) : Prop :=
  (x=a ∧ y=east a) ∨ (y=a ∧ x=east a) ∨
  (x=a ∧ y=north a) ∨ (y=a ∧ x=north a) ∨
  (x=east a ∧ y=north a) ∨ (y=east a ∧ x=north a)

theorem tile_symm {a x y : Cell} (h : Tile a x y) : Tile a y x := by
  unfold Tile at *
  tauto

theorem tile_ne {a x y : Cell} (h : Tile a x y) : x ≠ y := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    intro he <;> have h₁ := congrArg Prod.fst he <;> have h₂ := congrArg Prod.snd he <;>
    simp [east,north] at h₁ h₂

theorem tile_corner {a x y : Cell} (h : Tile a x y) : x∈cornerSet a 1 ∧ y∈cornerSet a 1 := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [cornerSet]

theorem tile_unique {a b x y : Cell} (h : Tile a x y) (h' : Tile b x y) : a=b := by
  have mincoords (c : Cell) {u v : Cell} (hc : Tile c u v) :
      c=(min u.1 v.1,min u.2 v.2) := by
    rcases hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [east,north]
  exact (mincoords a h).trans (mincoords b h').symm

theorem tile_bounds {a x y : Cell} (h : Tile a x y) :
    x.1≤y.1+1 ∧ y.1≤x.1+1 ∧ x.2≤y.2+1 ∧ y.2≤x.2+1 := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    simp [east,north] <;> omega

theorem anchored_origin (n : ℕ) : Anchored n (0,0) := by
  refine ⟨by positivity,by positivity,?_⟩
  intro k hk
  simp [pattern]

theorem anchored_mono {n m : ℕ} (h : n≤m) {a : Cell} (ha : Anchored n a) : Anchored m a := by
  exact DigitCells.retained_mono (by decide : 0 < 2) (by simp [pattern]) h ha

theorem pattern_bounds (u : Cell) (hu : u ∈ pattern) : u.1 < 2 ∧ u.2 < 2 := by
  simp only [pattern,Finset.mem_insert,Finset.mem_singleton] at hu
  rcases hu with rfl|rfl|rfl <;> decide

theorem anchors_one : anchors 1 = pattern := DigitCells.cells_one pattern_bounds

theorem anchors_card (n : ℕ) : (anchors n).card = 3^n := by
  rw [DigitCells.cells_card (by decide : 0 < 2) pattern_bounds]
  norm_num [pattern]

def InCell (n : ℕ) (x : Cell) : Prop := ∃ a, Anchored n a ∧ x∈cornerSet a 1

theorem inCell_mono {n m : ℕ} (h : n≤m) {x : Cell} : InCell n x → InCell m x := by
  rintro ⟨a,ha,hx⟩
  exact ⟨a,anchored_mono h ha,hx⟩

theorem inCell_anchor {n : ℕ} {a : Cell} (h : Anchored n a) : InCell n a :=
  ⟨a,h,by simp [cornerSet]⟩

theorem anchored_bounds {n : ℕ} {a : Cell} (ha : Anchored n a) : a.1+a.2 < 2^n := by
  induction n generalizing a with
  | zero => have ha₁ := ha.1; have ha₂ := ha.2.1; simp at ha₁ ha₂ ⊢; omega
  | succ n ih =>
    have ha' : Anchored (1+n) a := by simpa only [add_comm 1 n] using ha
    obtain ⟨hp,hr⟩ := (DigitCells.retained_iff_split (by decide) pattern 1 n a).mp ha'
    let b := DigitCells.block 2 n a
    let u := DigitCells.offset 2 n a
    have hp' : b∈pattern := by
      rw [← anchors_one]
      exact DigitCells.mem_cells.mpr hp
    have he : join n b u = a := DigitCells.join_block_offset _ _ _
    have hu := ih hr
    have H : b.1+b.2 ≤ 1 := by
      simp only [pattern,Finset.mem_insert,Finset.mem_singleton] at hp'
      rcases hp' with h|h|h <;> rw [h] <;> decide
    rw [← he,pow_succ]
    change b.1*2^n+u.1+(b.2*2^n+u.2) < 2^n*2
    have hmul := Nat.mul_le_mul_right (2^n) H
    rw [Nat.add_mul,one_mul] at hmul
    change u.1+u.2 < 2^n at hu
    omega

theorem inCell_bounds {n : ℕ} {x : Cell} (h : InCell n x) : x.1+x.2 ≤ 2^n := by
  obtain ⟨a,ha,hx⟩ := h
  have H := anchored_bounds ha
  simp only [cornerSet,Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl|rfl|rfl <;> simp [east,north] <;> omega

theorem join_east (n : ℕ) (b a : Cell) (W : ℕ) :
    join n b (east a W)=east (join n b a) W := by
  apply Prod.ext <;> simp [DigitCells.join,east,add_assoc]

theorem join_north (n : ℕ) (b a : Cell) (W : ℕ) :
    join n b (north a W)=north (join n b a) W := by
  apply Prod.ext <;> simp [DigitCells.join,north,add_assoc]

theorem tile_join {a x y : Cell} (n : ℕ) (b : Cell) (h : Tile a x y) :
    Tile (join n b a) (join n b x) (join n b y) := by
  unfold Tile at *
  simp_rw [← join_east,← join_north]
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> tauto

theorem join_comp (n m : ℕ) (b a u : Cell) :
    join m (join n b a) u = join (n+m) b (join m a u) := by
  apply Prod.ext <;> simp [DigitCells.join,pow_add,add_mul,mul_assoc,add_assoc]

theorem cell_split (n m : ℕ) (x : Cell) : InCell (n+m) x ↔
    ∃ b u : Cell, Anchored n b ∧ InCell m u ∧ join m b u=x := by
  constructor
  · rintro ⟨a,ha,hx⟩
    obtain ⟨hb,hu⟩ := (DigitCells.retained_iff_split (by decide) pattern n m a).mp ha
    let b := DigitCells.block 2 m a
    let v := DigitCells.offset 2 m a
    have H : join m b v=a := DigitCells.join_block_offset _ _ _
    simp only [cornerSet,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl
    · exact ⟨b,v,hb,inCell_anchor hu,H⟩
    · exact ⟨b,east v,hb,⟨v,hu,by simp [cornerSet]⟩,by rw [join_east,H]⟩
    · exact ⟨b,north v,hb,⟨v,hu,by simp [cornerSet]⟩,by rw [join_north,H]⟩
  · rintro ⟨b,_,hb,⟨a,ha,hx⟩,rfl⟩
    refine ⟨join m b a,DigitCells.retained_join (by decide) hb ha,?_⟩
    simp only [cornerSet,Finset.mem_insert,Finset.mem_singleton] at hx ⊢
    rw [← join_east,← join_north]
    rcases hx with rfl|rfl|rfl <;> tauto

theorem zero_one_anchor : Anchored 1 (0,1) := by
  apply DigitCells.mem_cells.mp
  change _ ∈ anchors 1
  rw [anchors_one]
  simp [pattern]

theorem one_zero_anchor : Anchored 1 (1,0) := by
  apply DigitCells.mem_cells.mp
  change _ ∈ anchors 1
  rw [anchors_one]
  simp [pattern]

theorem corner_inCell (n : ℕ) : InCell n (0,0) ∧ InCell n (2^n,0) ∧ InCell n (0,2^n) := by
  induction n with
  | zero =>
    have ho := anchored_origin 0
    exact ⟨inCell_anchor ho,⟨(0,0),ho,by simp [cornerSet,east]⟩,⟨(0,0),ho,by simp [cornerSet,north]⟩⟩
  | succ n ih =>
    refine ⟨inCell_anchor (anchored_origin _),?_⟩
    rw [show n+1=1+n by omega]
    refine ⟨(cell_split 1 n _).mpr ⟨(1,0),(2^n,0),one_zero_anchor,ih.2.1,?_⟩,
      (cell_split 1 n _).mpr ⟨(0,1),(0,2^n),zero_one_anchor,ih.2.2,?_⟩⟩ <;>
      apply Prod.ext <;> simp [DigitCells.join,pow_add] <;> omega

abbrev finiteGraph (n : ℕ) : SimpleGraph Cell where
  Adj x y := ∃ a, Anchored n a ∧ Tile a x y
  symm := ⟨fun _ _ ⟨a,ha,he⟩ => ⟨a,ha,tile_symm he⟩⟩
  loopless := ⟨fun _ ⟨_,_,he⟩ => tile_ne he rfl⟩

theorem finite_endpoints {n : ℕ} {x y : Cell} (h : (finiteGraph n).Adj x y) :
    InCell n x ∧ InCell n y := by
  obtain ⟨a,ha,he⟩ := h
  exact ⟨⟨a,ha,(tile_corner he).1⟩,⟨a,ha,(tile_corner he).2⟩⟩

abbrev translateHom {n m : ℕ} {b : Cell} (hb : Anchored n b) : finiteGraph m →g finiteGraph (n+m) where
  toFun := join m b
  map_rel' := fun ⟨a,ha,he⟩ => ⟨join m b a,DigitCells.retained_join (by decide) hb ha,tile_join m b he⟩

/-- Two first-level corner cells meet at a common corner. -/
theorem firstLevel_overlap (n : ℕ) {b c : Cell} (hb : Anchored 1 b) (hc : Anchored 1 c) :
    ∃ u v : Cell, InCell n u ∧ InCell n v ∧ join n b u=join n c v := by
  have hb' : b∈pattern := anchors_one ▸ DigitCells.mem_cells.mpr hb
  have hc' : c∈pattern := anchors_one ▸ DigitCells.mem_cells.mpr hc
  simp only [pattern,Finset.mem_insert,Finset.mem_singleton] at hb' hc'
  have ⟨h0,h1,h2⟩ := corner_inCell n
  let W := (2 : ℕ)^n
  rcases hb' with rfl|rfl|rfl <;> rcases hc' with rfl|rfl|rfl
  · exact ⟨(0,0),(0,0),h0,h0,rfl⟩
  · exact ⟨(W,0),(0,0),h1,h0,by simp [W,DigitCells.join]⟩
  · exact ⟨(0,W),(0,0),h2,h0,by simp [W,DigitCells.join]⟩
  · exact ⟨(0,0),(W,0),h0,h1,by simp [W,DigitCells.join]⟩
  · exact ⟨(0,0),(0,0),h0,h0,rfl⟩
  · exact ⟨(0,W),(W,0),h2,h1,by simp [W,DigitCells.join]⟩
  · exact ⟨(0,0),(0,W),h0,h2,by simp [W,DigitCells.join]⟩
  · exact ⟨(W,0),(0,W),h1,h2,by simp [W,DigitCells.join]⟩
  · exact ⟨(0,0),(0,0),h0,h0,rfl⟩

set_option backward.isDefEq.respectTransparency.types false in
/-- Every level-n cell has graph diameter at most its side length. -/
theorem exists_cell_walk {n : ℕ} {x y : Cell} (hx : InCell n x) (hy : InCell n y) :
    ∃ w : (finiteGraph n).Walk x y, w.length≤2^n := by
  induction n generalizing x y with
  | zero =>
    obtain ⟨a,ha,hx⟩ := hx
    obtain ⟨b,hb,hy⟩ := hy
    have ha' : a=(0,0) := by simpa [DigitCells.cells_zero] using DigitCells.mem_cells.mpr ha
    have hb' : b=(0,0) := by simpa [DigitCells.cells_zero] using DigitCells.mem_cells.mpr hb
    subst a b
    by_cases h : x=y
    · subst y
      exact ⟨.nil,by simp⟩
    · have he : Tile (0,0) x y := by
        simp only [cornerSet,Finset.mem_insert,Finset.mem_singleton] at hx hy
        rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;> unfold Tile at * <;> tauto
      let e : (finiteGraph 0).Adj x y := ⟨(0,0),ha,he⟩
      exact ⟨e.toWalk,by simp⟩
  | succ n ih =>
    rw [show n+1=1+n by omega] at hx hy ⊢
    obtain ⟨b,u,hb,hu,rfl⟩ := (cell_split 1 n x).mp hx
    obtain ⟨c,v,hc,hv,rfl⟩ := (cell_split 1 n y).mp hy
    obtain ⟨s,t,hs,ht,he⟩ := firstLevel_overlap n hb hc
    obtain ⟨p,hp⟩ := ih hu hs
    obtain ⟨q,hq⟩ := ih ht hv
    let w := ((p.map (translateHom hb)).copy rfl he).append (q.map (translateHom hc))
    refine ⟨w,?_⟩
    dsimp only [w]
    rw [SimpleGraph.Walk.length_append,SimpleGraph.Walk.length_copy,
      SimpleGraph.Walk.length_map,SimpleGraph.Walk.length_map,pow_add,pow_one]
    omega

abbrev Vertex := {x : Cell // ∃ n, InCell n x}

abbrev infiniteGraph : SimpleGraph Vertex where
  Adj x y := ∃ n, (finiteGraph n).Adj (x : Cell) y
  symm := ⟨fun _ _ ⟨n,h⟩ => ⟨n,h.symm⟩⟩
  loopless := ⟨fun _ ⟨n,h⟩ => (finiteGraph n).loopless.irrefl _ h⟩

def origin : Vertex := ⟨(0,0),⟨0,(corner_inCell 0).1⟩⟩

instance : Nonempty Vertex := ⟨origin⟩

theorem lift_walk {n : ℕ} {x y : Cell} (w : (finiteGraph n).Walk x y)
    (hx : ∃ k, InCell k x) (hy : ∃ k, InCell k y) :
    ∃ v : infiniteGraph.Walk ⟨x,hx⟩ ⟨y,hy⟩, v.length=w.length := by
  induction w with
  | nil => exact ⟨.nil,rfl⟩
  | @cons a b c hab w ih =>
    obtain ⟨v,hv⟩ := ih ⟨n,(finite_endpoints hab).2⟩ hy
    exact ⟨.cons (show infiniteGraph.Adj (⟨a,hx⟩ : Vertex) ⟨b,⟨n,(finite_endpoints hab).2⟩⟩ from ⟨n,hab⟩)
      v,by simp [hv]⟩

theorem infinite_connected : infiniteGraph.Connected := by
  refine ⟨fun x y => ?_⟩
  obtain ⟨n,hx⟩ := x.property
  obtain ⟨m,hy⟩ := y.property
  obtain ⟨w,_⟩ := exists_cell_walk (inCell_mono (le_max_left n m) hx) (inCell_mono (le_max_right n m) hy)
  obtain ⟨v,_⟩ := lift_walk w x.property y.property
  exact ⟨v⟩

private def candidates (x : Cell) : Finset Cell := Carpet.blockWindow x

private noncomputable def localNeighbors (x : Vertex) : Finset Cell :=
  (candidates x).filter (fun y => ∃ n, (finiteGraph n).Adj (x : Cell) y)

private theorem local_mem {x : Vertex} {y : Cell} :
    y ∈ localNeighbors x ↔ ∃ n, (finiteGraph n).Adj (x : Cell) y := by
  rw [localNeighbors,Finset.mem_filter]
  refine and_iff_right_of_imp ?_
  rintro ⟨n,a,ha,he⟩
  have hb := tile_bounds he
  simp only [candidates,Carpet.blockWindow,Finset.mem_product,Finset.mem_Icc]
  omega

private def neighborEmbed (x : Vertex) : ↥(localNeighbors x) ↪ Vertex :=
  ⟨fun a => ⟨a,by
    obtain ⟨n,h⟩ := local_mem.mp a.property
    exact ⟨n,(finite_endpoints h).2⟩⟩,fun _ _ h => Subtype.ext (congrArg (fun y : Vertex => y.val) h)⟩

private noncomputable def neighbors (x : Vertex) := (localNeighbors x).attach.map (neighborEmbed x)

private theorem mem_neighbors (x y : Vertex) : y∈neighbors x ↔ infiniteGraph.Adj x y := by
  rw [neighbors,Finset.mem_map]
  constructor
  · rintro ⟨a,_,h⟩
    change ∃ n, (finiteGraph n).Adj (x : Cell) (y : Cell)
    have he : (a : Cell) = (y : Cell) := congrArg (fun x : Vertex => x.val) h
    exact he ▸ local_mem.mp a.property
  · intro h
    let a : ↥(localNeighbors x) := ⟨y,local_mem.mpr h⟩
    exact ⟨a,Finset.mem_attach _ _,Subtype.ext rfl⟩

private theorem neighbors_nonempty (x : Vertex) : (neighbors x).Nonempty := by
  obtain ⟨n,a,ha,hx⟩ := x.property
  have H : ∃ y, (finiteGraph n).Adj (x : Cell) y := by
    simp only [cornerSet,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with h|h|h <;> rw [h]
    · exact ⟨east a,a,ha,Or.inl ⟨rfl,rfl⟩⟩
    · exact ⟨a,a,ha,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩
    · exact ⟨a,a,ha,Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))⟩
  obtain ⟨y,hy⟩ := H
  exact ⟨⟨y,⟨n,(finite_endpoints hy).2⟩⟩,(mem_neighbors _ _).mpr ⟨n,hy⟩⟩

/-- The lazy random walk, with unit conductance on every edge of the gasket. -/
noncomputable def unitLazy : UnitLazy Vertex := ⟨infiniteGraph,neighbors,mem_neighbors,neighbors_nonempty⟩

noncomputable def graph : WeightedGraph Vertex := unitLazy.graph

theorem graph_connected : graph.Connected := unitLazy.graph_connected infinite_connected

theorem graph_diagLB : graph.DiagLB (1/2) := unitLazy.diagLB

theorem degree_le_nine (x : Vertex) : unitLazy.degree x ≤ 9 := by
  change (neighbors x).card ≤ 9
  rw [neighbors,Finset.card_map,Finset.card_attach]
  exact (Finset.card_filter_le _ _).trans (Carpet.blockWindow_card _)

theorem graph_edgeLB : graph.EdgeLB (1/18) := by
  have h := unitLazy.edgeLB (by decide : 0 < 9) degree_le_nine
  simpa only [graph] using (show unitLazy.graph.EdgeLB (1/18) from by norm_num at h ⊢; exact h)

end WeakMono.Gasket
