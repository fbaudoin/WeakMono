import WeakMono.GasketGeometry
import WeakMono.GasketInterpolation

/-! The unit-edge network energy on the gasket. -/

open scoped Classical BigOperators NNReal ENNReal

noncomputable section

namespace WeakMono.Gasket

private abbrev Anchor := {a : Cell // ∃ n, Anchored n a}

private def side (a : Cell) (i : Fin 3) : Cell × Cell :=
  if i=0 then (a,east a) else if i=1 then (a,north a) else (east a,north a)

private theorem side_is_tile (a : Cell) (i : Fin 3) : Tile a (side a i).1 (side a i).2 := by
  fin_cases i <;> simp [side,Tile]

private theorem side_inj (a : Cell) : Function.Injective (side a) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [side,east,north] at h ⊢ <;>
    have he := congrArg Prod.fst h <;> simp at he

private theorem side_forward (a : Cell) (i : Fin 3) :
    (side a i).1.2 < (side a i).2.2 ∨
      ((side a i).1.2=(side a i).2.2 ∧ (side a i).1.1<(side a i).2.1) := by
  fin_cases i <;> simp [side,east,north]

private theorem tile_eq_side_or_swap {a x y : Cell} (h : Tile a x y) :
    (∃ i : Fin 3, side a i=(x,y)) ∨ (∃ i : Fin 3, side a i=(y,x)) := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Or.inl ⟨0,by simp [side]⟩
  · exact Or.inr ⟨0,by simp [side]⟩
  · exact Or.inl ⟨1,by simp [side]⟩
  · exact Or.inr ⟨1,by simp [side]⟩
  · exact Or.inl ⟨2,by norm_num [side]⟩
  · exact Or.inr ⟨2,by norm_num [side]⟩

private def placeSide (e : Anchor × Fin 3) : Vertex × Vertex :=
  let ab := side e.1 e.2
  have h := tile_corner (side_is_tile e.1 e.2)
  (⟨ab.1,by obtain ⟨n,hn⟩ := e.1.property; exact ⟨n,e.1,hn,h.1⟩⟩,
    ⟨ab.2,by obtain ⟨n,hn⟩ := e.1.property; exact ⟨n,e.1,hn,h.2⟩⟩)

private theorem placeSide_val (e : Anchor × Fin 3) :
    ((placeSide e).1.val,(placeSide e).2.val) = side e.1 e.2 := by
  cases h : side e.1 e.2 with | mk a b => simp [placeSide,h]

private theorem placeSide_injective : Function.Injective placeSide := by
  rintro ⟨a,i⟩ ⟨b,j⟩ h
  have he := congrArg (fun p : Vertex × Vertex => (p.1.val,p.2.val)) h
  rw [placeSide_val,placeSide_val] at he
  change side a i=side b j at he
  have ha := side_is_tile a i
  rw [he] at ha
  have h' : a=b := Subtype.ext (tile_unique ha (side_is_tile b j))
  subst b
  rw [side_inj a he]

private def forward (e : Vertex × Vertex) : Prop := e ∈ Set.range placeSide

private theorem forward_not_swap {x y : Vertex} (h : forward (x,y)) : ¬ forward (y,x) := by
  rintro ⟨b,hb⟩
  obtain ⟨a,ha⟩ := h
  have h₁ := side_forward a.1 a.2
  have h₂ := side_forward b.1 b.2
  rw [← placeSide_val,ha] at h₁
  rw [← placeSide_val,hb] at h₂
  dsimp only at h₁ h₂
  omega

private theorem adj_iff_forward (x y : Vertex) :
    infiniteGraph.Adj x y ↔ forward (x,y) ∨ forward (y,x) := by
  constructor
  · rintro ⟨n,a,ha,ht⟩
    rcases tile_eq_side_or_swap ht with ⟨i,hi⟩|⟨i,hi⟩
    · left
      let e : Anchor × Fin 3 := (⟨a,⟨n,ha⟩⟩,i)
      have hs : ((placeSide e).1.val,(placeSide e).2.val)=_ := (placeSide_val e).trans hi
      exact ⟨e,Prod.ext (Subtype.ext (congrArg Prod.fst hs)) (Subtype.ext (congrArg Prod.snd hs))⟩
    · right
      let e : Anchor × Fin 3 := (⟨a,⟨n,ha⟩⟩,i)
      have hs : ((placeSide e).1.val,(placeSide e).2.val)=_ := (placeSide_val e).trans hi
      exact ⟨e,Prod.ext (Subtype.ext (congrArg Prod.fst hs)) (Subtype.ext (congrArg Prod.snd hs))⟩
  · have H (e : Anchor × Fin 3) : infiniteGraph.Adj (placeSide e).1 (placeSide e).2 := by
      obtain ⟨n,hn⟩ := e.1.property
      exact ⟨n,e.1,hn,side_is_tile e.1 e.2⟩
    rintro (⟨e,he⟩|⟨e,he⟩)
    · simpa only [he] using H e
    · simpa only [he] using (H e).symm

private def edgeTerm (f : Cell → ℝ) (e : Vertex × Vertex) : ℝ≥0∞ :=
  if forward e then ENNReal.ofReal ((f e.1-f e.2)^2) else 0

private theorem NH_eq_edgeTerm (f : Cell → ℝ) :
    graph.NH 2 1 (fun x : Vertex => f x) ^ (2 : ℝ) = 2 * ∑' e : Vertex × Vertex, edgeTerm f e := by
  rw [graph.NH_one (by norm_num), WeightedGraph.gradNorm, ← ENNReal.rpow_mul]
  norm_num only [one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0),ENNReal.rpow_one]
  have he (x y : Vertex) :
      (graph.c x y : ℝ≥0∞)*ENNReal.ofReal |f x-f y|^(2 : ℝ) = edgeTerm f (x,y)+edgeTerm f (y,x) := by
    rw [ENNReal.rpow_two,← ENNReal.ofReal_pow (abs_nonneg _),sq_abs]
    by_cases hxy : x=y
    · subst y
      simp [edgeTerm]
    · have hq : (f x-f y)^2=(f y-f x)^2 := by ring
      by_cases h : forward (x,y)
      · have hc : graph.c x y=1 := unitLazy.c_of_adj ((adj_iff_forward x y).mpr (Or.inl h))
        simp [edgeTerm,h,forward_not_swap h,hc]
      · by_cases h' : forward (y,x)
        · have hc : graph.c x y=1 := unitLazy.c_of_adj ((adj_iff_forward x y).mpr (Or.inr h'))
          simp [edgeTerm,h,h',hc,hq]
        · have hc : graph.c x y=0 := unitLazy.c_of_not_adj
            (fun he => ((adj_iff_forward x y).mp he).elim h h') hxy
          simp [edgeTerm,h,h',hc]
  simp_rw [he]
  rw [← tsum_prod' (f := fun e : Vertex × Vertex => edgeTerm f e+edgeTerm f (e.2,e.1)),tsum_add]
  have hswap : (∑' e : Vertex × Vertex, edgeTerm f (e.2,e.1)) = ∑' e, edgeTerm f e :=
    (Equiv.prodComm Vertex Vertex).tsum_eq (edgeTerm f)
  rw [hswap,two_mul]

private def anchorEmbed (n : ℕ) : ↥(anchors n) ↪ Anchor :=
  ⟨fun a => ⟨a,⟨n,DigitCells.mem_cells.mp a.property⟩⟩,fun _ _ h => Subtype.ext (congrArg (fun a : Anchor => a.val) h)⟩

private def stageAnchors (n : ℕ) : Finset Anchor := (anchors n).attach.map (anchorEmbed n)

private theorem mem_stageAnchors (n : ℕ) (a : Anchor) : a∈stageAnchors n ↔ Anchored n a := by
  rw [stageAnchors,Finset.mem_map]
  constructor
  · rintro ⟨b,_,h⟩
    have he : (b : Cell)=(a : Cell) := congrArg (fun a : Anchor => a.val) h
    exact he ▸ DigitCells.mem_cells.mp b.property
  · intro h
    let b : ↥(anchors n) := ⟨a,DigitCells.mem_cells.mpr h⟩
    exact ⟨b,Finset.mem_attach _ _,Subtype.ext rfl⟩

private theorem anchor_cofinal (F : Finset Anchor) : ∃ n, F ⊆ stageAnchors n := by
  let lev (a : Anchor) := Nat.find a.property
  exact ⟨F.sup lev,fun a ha => (mem_stageAnchors _ a).mpr
    (anchored_mono (Finset.le_sup (f := lev) ha) (Nat.find_spec a.property))⟩

/-- The infinite energy is twice the supremum of the triangle energies
over the expanding gasket cells. -/
theorem graph_NH_energy (f : Cell → ℝ) :
    graph.NH 2 1 (fun x : Vertex => f x) ^ (2 : ℝ) = 2 * ⨆ n, ENNReal.ofReal (energy n f) := by
  rw [NH_eq_edgeTerm]
  congr 1
  have hEq : (∑' e : Vertex × Vertex, edgeTerm f e) = ∑' e : Anchor × Fin 3, edgeTerm f (placeSide e) := by
    let E := Equiv.ofInjective placeSide placeSide_injective
    have h : (∑' e : Anchor × Fin 3, edgeTerm f (placeSide e)) =
        ∑' e : Set.range placeSide, edgeTerm f e := E.tsum_eq (fun e : Set.range placeSide => edgeTerm f e)
    rw [h,tsum_subtype]
    exact tsum_congr fun e => by
      by_cases h : e ∈ Set.range placeSide <;> simp [edgeTerm,forward,Set.indicator,h]
  rw [hEq,tsum_prod',tsum_eq_iSup_sum' stageAnchors anchor_cofinal]
  congr 1
  funext n
  unfold energy stageAnchors
  rw [Finset.sum_map,← Finset.sum_attach (s := anchors n),
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => triangle_nonneg _ _ _)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [tsum_fintype,Fin.sum_univ_three]
  unfold triangle
  rw [ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_add (by positivity) (by positivity)]
  have he (i : Fin 3) : edgeTerm f (placeSide (anchorEmbed n a,i)) =
      ENNReal.ofReal ((f (side a i).1 - f (side a i).2)^2) := by
    rw [edgeTerm,ite_eq_left (show forward (placeSide (anchorEmbed n a,i)) from ⟨_,rfl⟩)]
    change ENNReal.ofReal ((f (placeSide (anchorEmbed n a,i)).1.val -
      f (placeSide (anchorEmbed n a,i)).2.val)^2) = _
    have h₁ : (placeSide (anchorEmbed n a,i)).1.val = (side a i).1 :=
      congrArg Prod.fst (placeSide_val (anchorEmbed n a,i))
    have h₂ : (placeSide (anchorEmbed n a,i)).2.val = (side a i).2 :=
      congrArg Prod.snd (placeSide_val (anchorEmbed n a,i))
    rw [h₁,h₂]
  rw [he,he,he]
  norm_num [side]

/-- Every edge lies in a copy of the gasket cell at any prescribed scale. -/
theorem edge_in_macro (m : ℕ) {x y : Vertex} (h : infiniteGraph.Adj x y) :
    ∃ b u v : Cell, (∃ n, Anchored n b) ∧ InCell m u ∧ InCell m v ∧
      join m b u=(x : Cell) ∧ join m b v=(y : Cell) := by
  obtain ⟨n,a,ha,ht⟩ := h
  obtain ⟨hb,hw⟩ := (DigitCells.retained_iff_split (by decide) pattern n m a).mp
    (anchored_mono (Nat.le_add_right n m) ha)
  let b := DigitCells.block 2 m a
  let w := DigitCells.offset 2 m a
  have hj : join m b w=a := DigitCells.join_block_offset _ _ _
  have h0 := inCell_anchor hw
  have h1 : InCell m (east w) := ⟨w,hw,by simp [cornerSet]⟩
  have h2 : InCell m (north w) := ⟨w,hw,by simp [cornerSet]⟩
  have hE : join m b (east w)=east a := (join_east m b w 1).trans (congrArg (fun q => east q) hj)
  have hN : join m b (north w)=north a := (join_north m b w 1).trans (congrArg (fun q => north q) hj)
  rcases ht with ⟨hx,hy⟩|⟨hy,hx⟩|⟨hx,hy⟩|⟨hy,hx⟩|⟨hx,hy⟩|⟨hy,hx⟩
  · exact ⟨b,w,east w,⟨n,hb⟩,h0,h1,hj.trans hx.symm,hE.trans hy.symm⟩
  · exact ⟨b,east w,w,⟨n,hb⟩,h1,h0,hE.trans hx.symm,hj.trans hy.symm⟩
  · exact ⟨b,w,north w,⟨n,hb⟩,h0,h2,hj.trans hx.symm,hN.trans hy.symm⟩
  · exact ⟨b,north w,w,⟨n,hb⟩,h2,h0,hN.trans hx.symm,hj.trans hy.symm⟩
  · exact ⟨b,east w,north w,⟨n,hb⟩,h1,h2,hE.trans hx.symm,hN.trans hy.symm⟩
  · exact ⟨b,north w,east w,⟨n,hb⟩,h2,h1,hN.trans hx.symm,hE.trans hy.symm⟩

end WeakMono.Gasket
