import WeakMono.CarpetGraph

/-! Identification of the digit model with the unit squares in the blown-up
planar carpet of Example 8.5. -/

noncomputable section

namespace WeakMono.Carpet

abbrev Point := ℝ × ℝ

/-- The unit square with the given integer lower-left corner. -/
def unitSquare (a : ℤ × ℤ) : Set Point :=
  Set.Icc (a.1:ℝ) ((a.1:ℝ)+1) ×ˢ Set.Icc (a.2:ℝ) ((a.2:ℝ)+1)

def integerAnchor (a : ℕ × ℕ) : ℤ × ℤ := (a.1,a.2)

/-- The centre of a unit square. -/
def centre (a : ℤ × ℤ) : Point := ((a.1:ℝ)+1/2,(a.2:ℝ)+1/2)

/-- Inverse of the similarity (z\mapsto (z+b)/3). -/
def inverseSimilarity (b : ℕ × ℕ) (z : Point) : Point :=
  (3*z.1-b.1,3*z.2-b.2)

/-- The closed approximants in the unit square. The condition at level one
selects the eight translations in the manuscript. -/
def approximant : ℕ → Set Point
  | 0 => unitSquare (0,0)
  | n+1 => {z | ∃ b : ℕ × ℕ, Occupied 1 b ∧ inverseSimilarity b z∈approximant n}

/-- The recursive form using the eight similarities of Example 8.5. -/
theorem approximant_succ_eq (n : ℕ) :
    approximant (n+1)=⋃ b : {u : ℕ × ℕ // Occupied 1 u},
      (fun z : Point => ((z.1+b.val.1)/3,(z.2+b.val.2)/3)) '' approximant n := by
  ext z
  constructor
  · intro hz
    obtain ⟨b,hb,h⟩ := hz
    refine Set.mem_iUnion.mpr ⟨⟨b,hb⟩,inverseSimilarity b z,h,?_⟩
    exact Prod.ext (by dsimp [inverseSimilarity]; ring) (by dsimp [inverseSimilarity]; ring)
  · intro hz
    obtain ⟨⟨b,hb⟩,w,hw,rfl⟩ := Set.mem_iUnion.mp hz
    refine ⟨b,hb,?_⟩
    have H : inverseSimilarity b ((w.1+b.1)/3,(w.2+b.2)/3)=w :=
      Prod.ext (by dsimp [inverseSimilarity]; ring) (by dsimp [inverseSimilarity]; ring)
    rwa [H]

theorem occupied_one_iff (b : ℕ × ℕ) :
    Occupied 1 b ↔ b.1<3 ∧ b.2<3 ∧ (b.1,b.2)≠(1,1) := by
  constructor
  · intro h
    refine ⟨by simpa using h.1,by simpa using h.2.1,?_⟩
    intro he
    have H := h.2.2 0 (by decide)
    have h' : b=(1,1) := he
    subst b
    norm_num at H
  · rintro ⟨h₁,h₂,h⟩
    refine ⟨by simpa using h₁,by simpa using h₂,?_⟩
    intro k hk
    have hk0 : k=0 := by omega
    subst k
    simp only [pow_zero,Nat.div_one,Nat.mod_eq_of_lt h₁,Nat.mod_eq_of_lt h₂]
    by_contra! h'
    exact h (Prod.ext h'.1 h'.2)

def dilate (t : ℝ) (z : Point) : Point := (t*z.1,t*z.2)

/-- The blow-up used to define the graphical pre-carpet. -/
def preCarpet : Set Point := ⋃ n : ℕ, dilate (3^n) '' approximant n

private theorem mem_unitSquare_join (n : ℕ) (b u : ℕ × ℕ) (z : Point) :
    dilate (3^(n+1)) z ∈ unitSquare (integerAnchor (join n b u)) ↔
      dilate (3^n) (inverseSimilarity b z) ∈ unitSquare (integerAnchor u) := by
  simp only [dilate,unitSquare,integerAnchor,join,inverseSimilarity,Set.mem_prod,Set.mem_Icc,
    Prod.fst,Prod.snd,Int.cast_natCast,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,
    Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_succ]
  constructor <;> rintro ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ <;> refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> nlinarith only [h₁,h₂,h₃,h₄]

theorem mem_approximant_iff (n : ℕ) (z : Point) :
    z∈approximant n ↔ ∃ u : ℕ × ℕ, Occupied n u ∧ dilate (3^n) z∈unitSquare (integerAnchor u) := by
  induction n generalizing z with
  | zero =>
    simp only [approximant,pow_zero,dilate,one_mul]
    constructor
    · intro hz
      exact ⟨(0,0),by simp [Occupied],hz⟩
    · rintro ⟨u,hu,hz⟩
      have h₁ := hu.1
      have h₂ := hu.2.1
      have he : u=(0,0) := Prod.ext (by simp at h₁; omega) (by simp at h₂; omega)
      rwa [he] at hz
  | succ n ih =>
    change (∃ b : ℕ × ℕ, Occupied 1 b ∧ inverseSimilarity b z∈approximant n) ↔ _
    constructor
    · rintro ⟨b,hb,hz⟩
      obtain ⟨u,hu,hu'⟩ := (ih _).mp hz
      have h := occupied_join hb hu
      rw [Nat.add_comm] at h
      exact ⟨join n b u,h,(mem_unitSquare_join n b u z).mpr hu'⟩
    · rintro ⟨u,hu,hz⟩
      have hu' : Occupied (1+n) u := by simpa only [Nat.add_comm 1 n] using hu
      obtain ⟨hb,ha⟩ := (occupied_iff_block_offset 1 n u).mp hu'
      refine ⟨block n u,hb,(ih _).mpr ⟨offset n u,ha,?_⟩⟩
      apply (mem_unitSquare_join n (block n u) (offset n u) z).mp
      rwa [join_block_offset]

/-- Every point of the blown-up carpet belongs to a retained square. -/
theorem mem_preCarpet_iff (z : Point) :
    z∈preCarpet ↔ ∃ (n : ℕ) (u : ℕ × ℕ), Occupied n u ∧ z∈unitSquare (integerAnchor u) := by
  constructor
  · intro hz
    obtain ⟨n,w,hw,rfl⟩ := Set.mem_iUnion.mp hz
    obtain ⟨u,hu,hw⟩ := (mem_approximant_iff n w).mp hw
    exact ⟨n,u,hu,hw⟩
  · rintro ⟨n,u,hu,hz⟩
    have ht : (3:ℝ)^n≠0 := by positivity
    let w := dilate ((3:ℝ)^n)⁻¹ z
    have he : dilate (3^n) w=z := by
      simp only [w,dilate,← mul_assoc,mul_inv_cancel₀ ht,one_mul,Prod.eta]
    exact Set.mem_iUnion.mpr ⟨n,w,(mem_approximant_iff n w).mpr ⟨u,hu,he.symm ▸ hz⟩,he⟩

theorem centre_mem_unitSquare (a : ℤ × ℤ) : centre a∈unitSquare a := by
  simp only [centre,unitSquare,Set.mem_prod,Set.mem_Icc]
  constructor <;> constructor <;> linarith

theorem eq_of_centre_mem_unitSquare {a b : ℤ × ℤ} (h : centre a∈unitSquare b) : a=b := by
  have H (x y : ℤ) (h₁ : (y:ℝ)≤(x:ℝ)+1/2) (h₂ : (x:ℝ)+1/2≤(y:ℝ)+1) : x=y := by
    have hlt : (x:ℝ)<(y+1:ℤ) := by push_cast; linarith
    have hgt : (y:ℝ)<(x+1:ℤ) := by push_cast; linarith
    have hx : x<y+1 := by exact_mod_cast hlt
    have hy : y<x+1 := by exact_mod_cast hgt
    omega
  exact Prod.ext (H _ _ h.1.1 h.1.2) (H _ _ h.2.1 h.2.2)

/-- The manuscript's unit-square criterion, including squares with arbitrary
integer coordinates. Testing the centre is enough. -/
theorem unitSquare_subset_preCarpet (a : ℤ × ℤ) :
    unitSquare a⊆preCarpet ↔ ∃ (n : ℕ) (u : ℕ × ℕ), Occupied n u ∧ integerAnchor u=a := by
  constructor
  · intro h
    obtain ⟨n,u,hu,hz⟩ := (mem_preCarpet_iff _).mp (h (centre_mem_unitSquare a))
    exact ⟨n,u,hu,(eq_of_centre_mem_unitSquare hz).symm⟩
  · rintro ⟨n,u,hu,rfl⟩ z hz
    exact (mem_preCarpet_iff z).mpr ⟨n,u,hu,hz⟩

/-- Side adjacency in the square-centre realization. -/
theorem graph_adj_iff_share_side (x y : Vertex) :
    graph.toSimpleGraph.Adj x y ↔
      y.val=east x.val ∨ y.val=north x.val ∨ x.val=east y.val ∨ x.val=north y.val := by
  rw [graph_adj]
  constructor
  · rintro ⟨n,h|h⟩
    · exact Or.imp_right Or.inl (mem_edges.mp h).2.2
    · exact Or.inr (Or.inr (mem_edges.mp h).2.2)
  · intro h
    obtain ⟨n,hx⟩ := x.property
    obtain ⟨m,hy⟩ := y.property
    have hx' := occupied_mono (le_max_left n m) hx
    have hy' := occupied_mono (le_max_right n m) hy
    refine ⟨max n m,?_⟩
    rcases h with h|h|h|h
    · exact Or.inl (mem_edges.mpr ⟨hx',hy',Or.inl h⟩)
    · exact Or.inl (mem_edges.mpr ⟨hx',hy',Or.inr h⟩)
    · exact Or.inr (mem_edges.mpr ⟨hy',hx',Or.inl h⟩)
    · exact Or.inr (mem_edges.mpr ⟨hy',hx',Or.inr h⟩)

end WeakMono.Carpet
