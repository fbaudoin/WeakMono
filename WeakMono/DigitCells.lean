import WeakMono.Carpet

/-!
# Digit descriptions of recursive cells

A finite digit pattern determines the coarse cells and the translated copies
inside each coarse cell. The split holds for every base and every pattern.
-/

namespace WeakMono.DigitCells

abbrev Cell := ℕ × ℕ

def retained (base : ℕ) (pattern : Finset Cell) (n : ℕ) (v : Cell) : Prop :=
  v.1 < base^n ∧ v.2 < base^n ∧ ∀ k < n, (v.1/base^k%base,v.2/base^k%base) ∈ pattern

def block (base m : ℕ) (v : Cell) : Cell := (v.1/base^m,v.2/base^m)

def offset (base m : ℕ) (v : Cell) : Cell := (v.1%base^m,v.2%base^m)

def join (base m : ℕ) (b u : Cell) : Cell := (b.1*base^m+u.1,b.2*base^m+u.2)

theorem join_block_offset (base m : ℕ) (v : Cell) : join base m (block base m v) (offset base m v) = v := by
  apply Prod.ext
  · simpa [join,block,offset,Nat.mul_comm,Nat.add_comm] using Nat.mod_add_div v.1 (base^m)
  · simpa [join,block,offset,Nat.mul_comm,Nat.add_comm] using Nat.mod_add_div v.2 (base^m)

private theorem div_pow_add (base a m k : ℕ) : a/base^(m+k) = a/base^m/base^k := by
  rw [pow_add,Nat.div_div_eq_div_mul]

private theorem mod_pow_digit (base a : ℕ) {m k : ℕ} (hk : k < m) :
    (a%base^m)/base^k%base = a/base^k%base := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show k+1 ≤ m from hk)
  rw [pow_add,pow_succ,Nat.mul_assoc,Nat.mod_mul_right_div_self,Nat.mod_mul_right_mod]

theorem retained_iff_split {base : ℕ} (hb : 0 < base) (P : Finset Cell) (n m : ℕ) (v : Cell) :
    retained base P (n+m) v ↔ retained base P n (block base m v) ∧ retained base P m (offset base m v) := by
  have hp : 0 < base^m := pow_pos hb _
  have bound (a : ℕ) : a/base^m < base^n ↔ a < base^(n+m) := by rw [Nat.div_lt_iff_lt_mul hp,pow_add]
  constructor
  · rintro ⟨h₁,h₂,hd⟩
    refine ⟨⟨(bound _).2 h₁,(bound _).2 h₂,?_⟩,⟨Nat.mod_lt _ hp,Nat.mod_lt _ hp,?_⟩⟩
    · intro k hk
      simpa only [block,div_pow_add] using hd (m+k) (by omega)
    · intro k hk
      simpa only [offset,mod_pow_digit _ _ hk] using hd k (by omega)
  · rintro ⟨⟨h₁,h₂,hc⟩,_,_,hf⟩
    refine ⟨(bound _).1 h₁,(bound _).1 h₂,?_⟩
    intro k hk
    by_cases hkm : k < m
    · simpa only [offset,mod_pow_digit _ _ hkm] using hf k hkm
    · have h := hc (k-m) (by omega)
      have he : m+(k-m)=k := by omega
      simpa only [block,← div_pow_add,he] using h

theorem block_join {base m : ℕ} (hb : 0 < base) (b u : Cell) (h₁ : u.1 < base^m) (h₂ : u.2 < base^m) :
    block base m (join base m b u) = b := by
  have hp : 0 < base^m := pow_pos hb _
  apply Prod.ext
  · change (b.1*base^m+u.1)/base^m=b.1
    rw [Nat.mul_comm b.1,Nat.mul_add_div hp,Nat.div_eq_of_lt h₁,Nat.add_zero]
  · change (b.2*base^m+u.2)/base^m=b.2
    rw [Nat.mul_comm b.2,Nat.mul_add_div hp,Nat.div_eq_of_lt h₂,Nat.add_zero]

theorem offset_join {base m : ℕ} (b u : Cell) (h₁ : u.1 < base^m) (h₂ : u.2 < base^m) :
    offset base m (join base m b u) = u := by
  apply Prod.ext
  · simp [offset,join,Nat.mul_add_mod_of_lt h₁]
  · simp [offset,join,Nat.mul_add_mod_of_lt h₂]

theorem retained_join {base n m : ℕ} (hb : 0 < base) {P : Finset Cell} {u v : Cell}
    (hu : retained base P n u) (hv : retained base P m v) : retained base P (n+m) (join base m u v) := by
  rw [retained_iff_split hb,block_join hb _ _ hv.1 hv.2.1,offset_join _ _ hv.1 hv.2.1]
  exact ⟨hu,hv⟩

noncomputable def cells (base : ℕ) (P : Finset Cell) (n : ℕ) : Finset Cell := by
  classical
  exact ((Finset.range (base^n)) ×ˢ (Finset.range (base^n))).filter (retained base P n)

@[simp] theorem mem_cells {base n : ℕ} {P : Finset Cell} {u : Cell} :
    u ∈ cells base P n ↔ retained base P n u := by
  classical
  simp only [cells,Finset.mem_filter,Finset.mem_product,Finset.mem_range]
  exact ⟨And.right,fun h => ⟨⟨h.1,h.2.1⟩,h⟩⟩

private noncomputable def splitCells {base : ℕ} (hb : 0 < base) (P : Finset Cell) (n m : ℕ) :
    ↥(cells base P (n+m)) ≃ ↥(cells base P n) × ↥(cells base P m) where
  toFun v :=
    let h := (retained_iff_split hb P n m v).mp (mem_cells.mp v.property)
    (⟨block base m v,mem_cells.mpr h.1⟩,⟨offset base m v,mem_cells.mpr h.2⟩)
  invFun v := ⟨join base m v.1 v.2,mem_cells.mpr
    (retained_join hb (mem_cells.mp v.1.property) (mem_cells.mp v.2.property))⟩
  left_inv v := Subtype.ext (join_block_offset base m v)
  right_inv v := by
    have h := mem_cells.mp v.2.property
    exact Prod.ext (Subtype.ext (block_join hb _ _ h.1 h.2.1)) (Subtype.ext (offset_join _ _ h.1 h.2.1))

theorem cells_zero (base : ℕ) (P : Finset Cell) : cells base P 0 = {(0,0)} := by
  ext u
  simp only [mem_cells,retained,pow_zero,Nat.lt_one_iff,not_lt_zero,IsEmpty.forall_iff,
    implies_true,and_true,Finset.mem_singleton]
  exact ⟨fun h => Prod.ext h.1 h.2,fun h => ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩⟩

theorem cells_one {base : ℕ} {P : Finset Cell} (hP : ∀ u ∈ P, u.1 < base ∧ u.2 < base) :
    cells base P 1 = P := by
  ext u
  rw [mem_cells]
  constructor
  · rintro ⟨h₁,h₂,hd⟩
    simpa only [pow_zero,Nat.div_one,Nat.mod_eq_of_lt (by simpa using h₁),
      Nat.mod_eq_of_lt (by simpa using h₂)] using hd 0 (by decide)
  · intro hu
    obtain ⟨h₁,h₂⟩ := hP u hu
    refine ⟨by simpa,by simpa,?_⟩
    intro k hk
    have he : k = 0 := by omega
    subst k
    simpa only [pow_zero,Nat.div_one,Nat.mod_eq_of_lt h₁,Nat.mod_eq_of_lt h₂] using hu

theorem cells_card {base : ℕ} (hb : 0 < base) {P : Finset Cell}
    (hP : ∀ u ∈ P, u.1 < base ∧ u.2 < base) (n : ℕ) : (cells base P n).card = P.card^n := by
  induction n with
  | zero => simp [cells_zero]
  | succ n ih =>
    have he : (cells base P (n+1)).card = (cells base P n).card*(cells base P 1).card := by
      simpa using Fintype.card_congr (splitCells hb P n 1)
    rw [he,ih,cells_one hP,pow_succ]

theorem retained_zero {base : ℕ} (hb : 0 < base) {P : Finset Cell} (hP : (0,0) ∈ P) (n : ℕ) :
    retained base P n (0,0) := by
  refine ⟨pow_pos hb _,pow_pos hb _,?_⟩
  intro k _
  simpa only [Nat.zero_div,Nat.zero_mod] using hP

theorem retained_mono {base : ℕ} (hb : 0 < base) {P : Finset Cell} (hP : (0,0) ∈ P)
    {n m : ℕ} (hnm : n ≤ m) {u : Cell} (hu : retained base P n u) : retained base P m u := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hnm
  have hj : join base n (0,0) u = u := by simp [join]
  rw [add_comm]
  exact hj ▸ retained_join hb (retained_zero hb hP k) hu

end WeakMono.DigitCells

namespace WeakMono.DigitCells

open scoped BigOperators

theorem sum_cells_split {R : Type*} [AddCommMonoid R] {base : ℕ} (hb : 0 < base)
    (P : Finset Cell) (n m : ℕ) (f : Cell → R) :
    ∑ v ∈ cells base P (n+m), f v = ∑ b ∈ cells base P n, ∑ u ∈ cells base P m, f (join base m b u) := by
  rw [← Finset.sum_coe_sort (cells base P (n+m)) f]
  rw [← (splitCells hb P n m).symm.sum_comp (fun v => f v),Fintype.sum_prod_type]
  rw [← Finset.sum_coe_sort (cells base P n) (fun b => ∑ u ∈ cells base P m, f (join base m b u))]
  apply Finset.sum_congr rfl
  intro v _
  exact Finset.sum_coe_sort (cells base P m) (fun u => f (join base m v u))

end WeakMono.DigitCells
