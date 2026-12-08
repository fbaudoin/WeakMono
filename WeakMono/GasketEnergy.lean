import WeakMono.Gasket
import WeakMono.UnitLazyEnergy

/-! Quadratic energy renormalization on finite gasket cells. -/

open scoped Classical BigOperators NNReal ENNReal

noncomputable section

namespace WeakMono.Gasket

def triangle (a b c : ℝ) : ℝ := (a-b)^2+(a-c)^2+(b-c)^2

theorem triangle_nonneg (a b c : ℝ) : 0 ≤ triangle a b c := by unfold triangle; positivity

def energy (n : ℕ) (f : Cell → ℝ) : ℝ :=
  ∑ a ∈ anchors n, triangle (f a) (f (east a)) (f (north a))

theorem energy_nonneg (n : ℕ) (f : Cell → ℝ) : 0 ≤ energy n f :=
  Finset.sum_nonneg fun _ _ => triangle_nonneg _ _ _

theorem energy_split (n m : ℕ) (f : Cell → ℝ) :
    energy (n+m) f = ∑ a ∈ anchors n,energy m (f ∘ join m a) := by
  unfold energy
  rw [DigitCells.sum_cells_split (by decide : 0 < 2) pattern n m]
  simp only [Function.comp_apply,join_east,join_north]

theorem energy_firstLevel (n : ℕ) (f : Cell → ℝ) :
    energy (n+1) f = energy n (f ∘ join n (0,0)) +
      energy n (f ∘ join n (1,0)) + energy n (f ∘ join n (0,1)) := by
  rw [Nat.add_comm n 1,energy_split,anchors_one]
  simp [pattern,add_assoc,add_comm,add_left_comm]

theorem energy_eq_of_agree {n : ℕ} {f g : Cell → ℝ} (h : ∀ x, InCell n x → f x = g x) :
    energy n f = energy n g := by
  unfold energy
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha' := DigitCells.mem_cells.mp ha
  rw [h a (inCell_anchor ha'), h (east a) ⟨a,ha',by simp [cornerSet]⟩,
    h (north a) ⟨a,ha',by simp [cornerSet]⟩]

theorem energy_zero (f : Cell → ℝ) :
    energy 0 f = triangle (f (0,0)) (f (1,0)) (f (0,1)) := by
  simp [energy,DigitCells.cells_zero,east,north]

def boundary (n : ℕ) (f : Cell → ℝ) : ℝ := triangle (f (0,0)) (f (2^n,0)) (f (0,2^n))

def resistanceScale : ℝ := 5/3

def conductanceScale : ℝ := 3/5

theorem resistanceScale_pos : 0 < resistanceScale := by norm_num [resistanceScale]

theorem conductanceScale_pos : 0 < conductanceScale := by norm_num [conductanceScale]

theorem conductanceScale_eq_inv : conductanceScale = resistanceScale⁻¹ := by
  norm_num [resistanceScale,conductanceScale]

def harmonicEast (a b c : ℝ) : ℝ := (2*a+2*b+c)/5
def harmonicNorth (a b c : ℝ) : ℝ := (2*a+b+2*c)/5
def harmonicMiddle (a b c : ℝ) : ℝ := (a+2*b+2*c)/5

theorem triangle_harmonic (a b c : ℝ) :
    triangle a (harmonicEast a b c) (harmonicNorth a b c) +
      triangle (harmonicEast a b c) b (harmonicMiddle a b c) +
      triangle (harmonicNorth a b c) (harmonicMiddle a b c) c =
      conductanceScale*triangle a b c := by
  unfold triangle harmonicEast harmonicNorth harmonicMiddle conductanceScale
  ring

theorem triangle_min (a b c d e f : ℝ) :
    conductanceScale*triangle a b c ≤ triangle a d e + triangle d b f + triangle e f c := by
  let D := d-harmonicEast a b c
  let E := e-harmonicNorth a b c
  let F := f-harmonicMiddle a b c
  have he : triangle a d e + triangle d b f + triangle e f c - conductanceScale*triangle a b c =
      2*(D^2+E^2+F^2)+(D-E)^2+(D-F)^2+(E-F)^2 := by
    unfold triangle conductanceScale
    dsimp only [D,E,F,harmonicEast,harmonicNorth,harmonicMiddle]
    ring
  exact sub_nonneg.mp (he ▸ (show 0 ≤ 2*(D^2+E^2+F^2)+(D-E)^2+(D-F)^2+(E-F)^2 by positivity))

theorem boundary_firstLevel (n : ℕ) (f : Cell → ℝ) :
    let W := (2 : ℕ)^n
    boundary n (f ∘ join n (0,0))=triangle (f (0,0)) (f (W,0)) (f (0,W)) ∧
    boundary n (f ∘ join n (1,0))=triangle (f (W,0)) (f (2*W,0)) (f (W,W)) ∧
    boundary n (f ∘ join n (0,1))=triangle (f (0,W)) (f (W,W)) (f (0,2*W)) := by
  simp [boundary,DigitCells.join,two_mul]

/-- Every voltage spends at least the renormalized boundary energy. -/
theorem boundary_energy_le (n : ℕ) (f : Cell → ℝ) :
    conductanceScale^n*boundary n f ≤ energy n f := by
  induction n generalizing f with
  | zero => simp [boundary,energy_zero]
  | succ n ih =>
    rw [energy_firstLevel]
    obtain ⟨h0,h1,h2⟩ := boundary_firstLevel n f
    have h := add_le_add (add_le_add (ih (f ∘ join n (0,0))) (ih (f ∘ join n (1,0))))
      (ih (f ∘ join n (0,1)))
    rw [h0,h1,h2,← mul_add,← mul_add] at h
    refine le_trans ?_ h
    rw [pow_succ,mul_assoc,boundary,pow_succ,mul_comm (2^n) 2]
    exact mul_le_mul_of_nonneg_left (triangle_min _ _ _ _ _ _) (pow_nonneg conductanceScale_pos.le n)

/-- At a common vertex of distinct macro-cells both local coordinates are corners. -/
theorem overlap_corners {m : ℕ} {a b u v : Cell} (hne : a≠b)
    (hu : InCell m u) (hv : InCell m v) (he : join m a u=join m b v) :
    u ∈ cornerSet (0,0) (2^m) ∧ v ∈ cornerSet (0,0) (2^m) := by
  have side {x : Cell} (hx : InCell m x) (hn : x ∉ cornerSet (0,0) (2^m)) :
      x.1<2^m ∧ x.2<2^m ∧ x≠(0,0) := by
    have h := inCell_bounds hx
    simp only [cornerSet,Finset.mem_insert,Finset.mem_singleton,east,north,zero_add,not_or] at hn
    refine ⟨?_,?_,hn.1⟩
    · by_contra hl
      exact hn.2.1 (Prod.ext (by omega) (by omega))
    · by_contra hl
      exact hn.2.2 (Prod.ext (by omega) (by omega))
  have offset_corner {c x : Cell} (hx : x ∈ cornerSet (0,0) (2^m)) :
      DigitCells.offset 2 m (join m c x)=(0,0) := by
    simp only [cornerSet,Finset.mem_insert,Finset.mem_singleton,east,north,zero_add] at hx
    rcases hx with rfl|rfl|rfl <;> apply Prod.ext <;> simp [DigitCells.offset,DigitCells.join]
  have H {a b u v : Cell} (hne : a≠b) (hu : InCell m u) (hv : InCell m v)
      (he : join m a u=join m b v) : u∈cornerSet (0,0) (2^m) := by
    by_contra hn
    obtain ⟨h₁,h₂,h₃⟩ := side hu hn
    by_cases h : v∈cornerSet (0,0) (2^m)
    · apply h₃
      calc
        u = DigitCells.offset 2 m (join m a u) := (DigitCells.offset_join a u h₁ h₂).symm
        _ = (0,0) := by rw [he,offset_corner h]
    · obtain ⟨hv₁,hv₂,_⟩ := side hv h
      apply hne
      calc
        a = DigitCells.block 2 m (join m a u) := (DigitCells.block_join (by decide) a u h₁ h₂).symm
        _ = b := by rw [he,DigitCells.block_join (by decide) b v hv₁ hv₂]
  exact ⟨H hne hu hv he,H hne.symm hv hu he.symm⟩

theorem join_injective (m : ℕ) (a : Cell) : Function.Injective (join m a) := by
  intro u v h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  change a.1*2^m+u.1=a.1*2^m+v.1 at h₁
  change a.2*2^m+u.2=a.2*2^m+v.2 at h₂
  exact Prod.ext (by omega) (by omega)

/-- Paste cell functions whose corner values come from one common voltage. -/
theorem exists_pasted {m : ℕ} (B : Cell → Prop) (g : Cell → Cell → ℝ) (val : Cell → ℝ)
    (hval : ∀ a, B a → ∀ u ∈ cornerSet (0,0) (2^m), g a u=val (join m a u)) :
    ∃ f : Cell → ℝ, (∀ a, B a → ∀ u, InCell m u → f (join m a u)=g a u) ∧
      (∀ x, (¬∃ a u, B a ∧ InCell m u ∧ join m a u=x) → f x=0) := by
  let P (x : Cell) (v : ℝ) := ∃ a u, B a ∧ InCell m u ∧ join m a u=x ∧ g a u=v
  let f (x : Cell) := if h : ∃ v, P x v then Classical.choose h else 0
  refine ⟨f,?_,?_⟩
  · intro a ha u hu
    have H : ∃ v, P (join m a u) v := ⟨g a u,a,u,ha,hu,rfl,rfl⟩
    dsimp only [f]
    rw [dite_eq_left H]
    obtain ⟨b,v,hb,hv,he,hg⟩ := Classical.choose_spec H
    rw [← hg]
    rcases eq_or_ne b a with h | h
    · subst b
      rw [join_injective m a he]
    · obtain ⟨hv',hu'⟩ := overlap_corners h hv hu he
      rw [hval b hb v hv',hval a ha u hu',he]
  · intro x hx
    dsimp only [f]
    rw [dite_eq_right]
    rintro ⟨v,a,u,ha,hu,he,_⟩
    exact hx ⟨a,u,ha,hu,he⟩

end WeakMono.Gasket
