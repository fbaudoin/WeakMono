import WeakMono.Temporal
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Finite Dirichlet problems

A solution is a function on a finite set extended by zero to the whole graph.
Its inverse Laplacian and harmonic extension are obtained from the finite
maximum principle.
-/

open scoped BigOperators NNReal ENNReal

namespace WeakMono.WeightedGraph

variable {V : Type} [DecidableEq V] (G : WeightedGraph V)

/-- The graph Laplacian on arbitrary real functions. -/
noncomputable def lap : (V → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun u x := u x - G.Pn 1 u x
  map_add' u v := by
    funext x
    simp only [Pn, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' c u := by
    funext x
    simp only [Pn, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sub, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun z _ => by ring

omit [DecidableEq V] in
theorem lap_apply (u : V → ℝ) (x : V) : G.lap u x = u x - G.Pn 1 u x := rfl

omit [DecidableEq V] in
theorem lap_const (c : ℝ) : G.lap (fun _ => c) = 0 := by
  funext x
  simp [lap_apply, Pn, ← Finset.sum_mul, G.sum_trans_nbr]

omit [DecidableEq V] in
private theorem lap_eq_sum (u : V → ℝ) (x : V) :
    G.lap u x = ∑ z ∈ G.nbr x, (G.trans x z : ℝ) * (u x - u z) := by
  rw [lap_apply]
  simp only [Pn, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, G.sum_trans_nbr, one_mul]

/-- The finite maximum principle for the Laplacian with a nonnegative
constant potential. -/
theorem dirichlet_nonneg_potential (hconn : G.Connected) {D : Finset V} (hD : ∃ z, z ∉ D)
    {ℓ : ℝ} (hℓ : 0 ≤ ℓ) {u : V → ℝ} (hb : ∀ z ∉ D, 0 ≤ u z)
    (hu : ∀ z ∈ D, 0 ≤ G.lap u z + ℓ*u z) : ∀ z, 0 ≤ u z := by
  intro z
  by_contra! hz
  have hzD : z ∈ D := by by_contra he; exact (not_le_of_gt hz) (hb z he)
  obtain ⟨x,hxD,hmin⟩ := Finset.exists_min_image D u ⟨z,hzD⟩
  have hx : u x < 0 := (hmin z hzD).trans_lt hz
  have hall (a : V) : u x ≤ u a := by
    by_cases ha : a ∈ D
    · exact hmin a ha
    · exact hx.le.trans (hb a ha)
  have hstep {a b : V} (ha : u a = u x) (hab : G.toSimpleGraph.Adj a b) : u b = u x := by
    have haD : a ∈ D := by
      by_contra hn
      exact (not_le_of_gt (ha ▸ hx)) (hb a hn)
    have hbN : b ∈ G.nbr a := by
      by_contra hn
      exact hab.2 (G.c_eq_zero a b hn)
    have hsum : ∑ w ∈ G.nbr a, (G.trans a w : ℝ)*(u w-u a) ≤ 0 := by
      have hL : 0 ≤ G.lap u a := by
        have ha' : u a ≤ 0 := ha.symm ▸ hx.le
        linarith [hu a haD, mul_nonpos_of_nonneg_of_nonpos hℓ ha']
      rw [G.lap_eq_sum] at hL
      rw [← neg_nonneg]
      simpa only [← Finset.sum_neg_distrib, ← mul_neg, neg_sub] using hL
    have hind (w : V) : 0 ≤ (G.trans a w : ℝ)*(u w-u a) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr (ha ▸ hall w))
    have hterm := (Finset.single_le_sum (fun w _ => hind w) hbN).trans hsum
    have ht : 0 < (G.trans a b : ℝ) := by
      have hc : 0 < G.c a b := pos_iff_ne_zero.mpr hab.2
      exact_mod_cast div_pos hc (G.m_pos a)
    have hdiff : u b-u a ≤ 0 := by
      by_contra! hs
      exact (not_lt_of_ge hterm) (mul_pos ht hs)
    exact le_antisymm ((sub_nonpos.mp hdiff).trans_eq ha) (hall b)
  have hwalk {a b : V} (p : G.toSimpleGraph.Walk a b) (ha : u a = u x) : u b = u x := by
    induction p with
    | nil => exact ha
    | cons h _ ih => exact ih (hstep ha h)
  obtain ⟨b,hbD⟩ := hD
  obtain ⟨p⟩ := hconn.preconnected x b
  exact (not_le_of_gt hx) ((hwalk p rfl) ▸ hb b hbD)

/-- A function that is superharmonic on a finite proper set and nonnegative on
its complement is nonnegative everywhere. -/
theorem dirichlet_nonneg (hconn : G.Connected) {D : Finset V} (hD : ∃ z, z ∉ D)
    {u : V → ℝ} (hb : ∀ z ∉ D, 0 ≤ u z) (hu : ∀ z ∈ D, 0 ≤ G.lap u z) : ∀ z, 0 ≤ u z :=
  G.dirichlet_nonneg_potential hconn hD (ℓ := 0) le_rfl hb (by simpa only [zero_mul,add_zero] using hu)

/-- Extension by zero from a finite domain. -/
def dirExtend (D : Finset V) : (↥D → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun u x := if h : x ∈ D then u ⟨x,h⟩ else 0
  map_add' u v := by
    funext x
    by_cases hx : x ∈ D <;> simp [hx]
  map_smul' c u := by
    funext x
    by_cases hx : x ∈ D <;> simp [hx]

@[simp] theorem dirExtend_mem {D : Finset V} (u : ↥D → ℝ) (x : ↥D) : dirExtend D u x = u x := by
  simp [dirExtend, x.property]

@[simp] theorem dirExtend_not_mem {D : Finset V} (u : ↥D → ℝ) {x : V} (hx : x ∉ D) :
    dirExtend D u x = 0 := by simp [dirExtend,hx]

theorem dirExtend_support_finite {D : Finset V} (u : ↥D → ℝ) : (Function.support (dirExtend D u)).Finite :=
  D.finite_toSet.subset fun _ hx => by
    by_contra hn
    exact hx (dirExtend_not_mem u hn)

/-- The Dirichlet Laplacian on `D`, with zero values prescribed outside `D`. -/
noncomputable def dirLap (D : Finset V) : (↥D → ℝ) →ₗ[ℝ] (↥D → ℝ) :=
  (LinearMap.funLeft ℝ ℝ (Subtype.val : ↥D → V)).comp (G.lap.comp (dirExtend D))

@[simp] theorem dirLap_apply (D : Finset V) (u : ↥D → ℝ) (x : ↥D) :
    G.dirLap D u x = G.lap (dirExtend D u) x := rfl

private theorem dirLap_injective (hconn : G.Connected) (D : Finset V) (hD : ∃ z, z ∉ D) :
    Function.Injective (G.dirLap D) := by
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro u hu
  have hL (x : V) (hx : x ∈ D) : G.lap (dirExtend D u) x = 0 := congrFun hu ⟨x,hx⟩
  have hp := G.dirichlet_nonneg hconn hD (u := dirExtend D u)
    (fun z hz => by simp [dirExtend_not_mem u hz])
    (fun z hz => (hL z hz) ▸ le_rfl)
  have hn := G.dirichlet_nonneg hconn hD (u := -(dirExtend D) u)
    (fun z hz => by simp [dirExtend_not_mem u hz])
    (fun z hz => by simp [hL z hz])
  funext x
  have h₁ := hp x
  have h₂ := hn x
  simp only [Pi.neg_apply, dirExtend_mem] at h₁ h₂
  exact le_antisymm (neg_nonneg.mp h₂) h₁

/-- Inverse Dirichlet Laplacian on a connected graph with a nonempty exterior. -/
noncomputable def dirSolve (hconn : G.Connected) (D : Finset V) (hD : ∃ z, z ∉ D) :
    (↥D → ℝ) ≃ₗ[ℝ] (↥D → ℝ) := (LinearEquiv.ofInjectiveEndo (G.dirLap D)
      (G.dirLap_injective hconn D hD)).symm

@[simp] theorem dirLap_dirSolve (hconn : G.Connected) (D : Finset V) (hD : ∃ z, z ∉ D)
    (u : ↥D → ℝ) : G.dirLap D (G.dirSolve hconn D hD u) = u :=
  (G.dirSolve hconn D hD).symm_apply_apply u

end WeakMono.WeightedGraph

namespace WeakMono.WeightedGraph

variable {V : Type} [DecidableEq V] (G : WeightedGraph V)

/-- The bilinear pairing of a finite Dirichlet Laplacian with a test voltage. -/
noncomputable def dirPair (D : Finset V) (u v : ↥D → ℝ) : ℝ :=
  ∑ x : ↥D, G.dirLap D u x * v x * (G.m x : ℝ)

private theorem dirPair_restrict (D : Finset V) (u v : ↥D → ℝ) :
    let S := D.biUnion (G.reachUpTo (1+1))
    let H := G.restrict S
    let U := dirExtend D u ∘ (Subtype.val : ↥S → V)
    let W := dirExtend D v ∘ (Subtype.val : ↥S → V)
    G.dirPair D u v = H.ip (H.lapPf U) W := by
  dsimp only
  let S := D.biUnion (G.reachUpTo (1+1))
  let H := G.restrict S
  let U := dirExtend D u ∘ (Subtype.val : ↥S → V)
  let W := dirExtend D v ∘ (Subtype.val : ↥S → V)
  change G.dirPair D u v = H.ip (H.lapPf U) W
  have hS (x : V) (hx : x ∈ D) (y : V) (hy : y ∈ G.reachUpTo (1+1) x) : y ∈ S :=
    Finset.mem_biUnion.mpr ⟨x,hx,hy⟩
  have hDS : D ⊆ S := fun x hx => hS x hx x (G.self_mem_reachUpTo _ _)
  have hp : H.lapPf U = G.lap (dirExtend D u) ∘ (Subtype.val : ↥S → V) := by
    funext a
    simp only [lapPf, Pi.sub_apply, U, Function.comp_apply, G.lap_apply]
    rw [G.restrict_Pf_eq S D 1 hS (dirExtend D u)
      (fun z hz => by by_contra hn; exact hz (dirExtend_not_mem u hn)) le_rfl a]
  rw [hp, ip]
  simp only [Function.comp_apply,W,H,restrict_m]
  let F : V → ℝ := fun z => G.lap (dirExtend D u) z * dirExtend D v z * (G.m z : ℝ)
  change G.dirPair D u v = ∑ z : ↥S, F z
  rw [Finset.sum_coe_sort S F]
  have he := Finset.sum_subset (f := F)
    hDS (fun z _ hz => by simp [F,dirExtend_not_mem v hz])
  rw [← he, ← Finset.sum_coe_sort D F]
  simp [dirPair,F]

theorem dirPair_symm (D : Finset V) (u v : ↥D → ℝ) : G.dirPair D u v = G.dirPair D v u := by
  rw [G.dirPair_restrict D u v, G.dirPair_restrict D v u]
  rw [lapPf_selfadjoint, ip_comm]

theorem dirPair_nonneg (D : Finset V) (u : ↥D → ℝ) : 0 ≤ G.dirPair D u u := by
  rw [G.dirPair_restrict D u u]
  exact lapPf_ip_nonneg _ _

/-- Directed edge energy of a finite voltage equals twice its Dirichlet pairing. -/
theorem NH_two_dirExtend (D : Finset V) (u : ↥D → ℝ) :
    G.NH 2 1 (dirExtend D u) ^ (2 : ℝ) = ENNReal.ofReal (2*G.dirPair D u u) := by
  let S := D.biUnion (G.reachUpTo (1+1))
  let H := G.restrict S
  let U := dirExtend D u ∘ (Subtype.val : ↥S → V)
  have hS (x : V) (hx : x ∈ D) (y : V) (hy : y ∈ G.reachUpTo (1+1) x) : y ∈ S :=
    Finset.mem_biUnion.mpr ⟨x,hx,hy⟩
  have hp : H.NH 2 1 U = G.NH 2 1 (dirExtend D u) :=
    G.restrict_NH_eq S (dirExtend D u) D (fun z hz => by by_contra hn; exact hz (dirExtend_not_mem u hn))
      1 hS 2 (by norm_num) 1 le_rfl
  rw [← hp, H.NH_two_sq, H.sum_t_m_sub_sq, G.dirPair_restrict D u u]
  change ENNReal.ofReal (2*H.ip U U-2*H.ip (H.Pf 1 U) U) =
    ENNReal.ofReal (2*H.ip (H.lapPf U) U)
  rw [lapPf, H.ip_sub_left, mul_sub]

end WeakMono.WeightedGraph

namespace WeakMono.WeightedGraph

variable {V : Type} [DecidableEq V] (G : WeightedGraph V)

/-- The Cauchy inequality for the finite Dirichlet pairing. -/
theorem dirPair_cauchy (D : Finset V) (u v : ↥D → ℝ) :
    G.dirPair D u v ^ 2 ≤ G.dirPair D u u * G.dirPair D v v := by
  rw [G.dirPair_restrict D u v, G.dirPair_restrict D u u, G.dirPair_restrict D v v]
  exact lapPf_cauchy _ _ _

private noncomputable def dirSource (D : Finset V) (y : ↥D) (x : ↥D) : ℝ :=
  if x = y then (G.m y : ℝ)⁻¹ else 0

private theorem dirSource_nonneg (D : Finset V) (y x : ↥D) : 0 ≤ G.dirSource D y x := by
  unfold dirSource
  split <;> positivity

/-- The inverse Dirichlet Laplacian applied to the point mass of density
`1 / m(y)` at `y`. -/
noncomputable def dirGreen (hconn : G.Connected) (D : Finset V) (hD : ∃ z, z ∉ D)
    (y : ↥D) : ↥D → ℝ := G.dirSolve hconn D hD (G.dirSource D y)

section Green

variable (hconn : G.Connected) (D : Finset V) (hD : ∃ z, z ∉ D)

@[simp] private theorem dirLap_dirGreen (y : ↥D) :
    G.dirLap D (G.dirGreen hconn D hD y) = G.dirSource D y := G.dirLap_dirSolve hconn D hD _

/-- Pairing with a Green column evaluates a voltage at its pole. -/
theorem dirPair_dirGreen (y : ↥D) (u : ↥D → ℝ) :
    G.dirPair D (G.dirGreen hconn D hD y) u = u y := by
  unfold dirPair
  rw [G.dirLap_dirGreen]
  rw [Finset.sum_eq_single y]
  · have hm : (G.m y : ℝ) ≠ 0 := by exact_mod_cast (G.m_pos y).ne'
    simp [dirSource, mul_comm, hm]
  · intro z _ hzy
    simp [dirSource,hzy]
  · simp

/-- Symmetry of the finite Green kernel. -/
theorem dirGreen_symm (x y : ↥D) : G.dirGreen hconn D hD x y = G.dirGreen hconn D hD y x := by
  rw [← G.dirPair_dirGreen hconn D hD y (G.dirGreen hconn D hD x), G.dirPair_symm,
    G.dirPair_dirGreen]

theorem dirGreen_nonneg (y x : ↥D) : 0 ≤ G.dirGreen hconn D hD y x := by
  let u := G.dirGreen hconn D hD y
  have h := G.dirichlet_nonneg hconn hD (u := dirExtend D u)
    (fun z hz => by rw [dirExtend_not_mem u hz]) (fun z hz => by
      change 0 ≤ G.dirLap D u ⟨z,hz⟩
      rw [show G.dirLap D u = G.dirSource D y from G.dirLap_dirGreen hconn D hD y]
      exact G.dirSource_nonneg D y ⟨z,hz⟩)
  simpa only [dirExtend_mem] using h x

theorem dirGreen_le_diag (y x : ↥D) : G.dirGreen hconn D hD y x ≤ G.dirGreen hconn D hD y y := by
  let g := G.dirGreen hconn D hD y
  let u := (fun _ : V => g y) - dirExtend D g
  have hout : ∃ z, z ∉ D.erase y := by
    obtain ⟨z,hz⟩ := hD
    exact ⟨z,fun h => hz (Finset.mem_erase.mp h).2⟩
  have hb (z : V) (hz : z ∉ D.erase y) : 0 ≤ u z := by
    by_cases hzD : z ∈ D
    · have hzy : z = y := by
        by_contra hn
        exact hz (Finset.mem_erase.mpr ⟨hn,hzD⟩)
      rw [hzy]
      change 0 ≤ g y - dirExtend D g y
      rw [dirExtend_mem,sub_self]
    · change 0 ≤ g y - dirExtend D g z
      rw [dirExtend_not_mem g hzD, sub_zero]
      exact G.dirGreen_nonneg hconn D hD y y
  have hL (z : V) (hz : z ∈ D.erase y) : 0 ≤ G.lap u z := by
    obtain ⟨hzy,hzD⟩ := Finset.mem_erase.mp hz
    have he : G.lap (dirExtend D g) z = G.dirSource D y ⟨z,hzD⟩ := by
      change G.dirLap D g ⟨z,hzD⟩ = _
      rw [show G.dirLap D g = G.dirSource D y from G.dirLap_dirGreen hconn D hD y]
    dsimp only [u]
    rw [map_sub, G.lap_const, Pi.sub_apply, Pi.zero_apply, he]
    simp [dirSource, show (⟨z,hzD⟩ : ↥D) ≠ y from fun e => hzy (congrArg Subtype.val e)]
  have h := G.dirichlet_nonneg hconn hout hb hL x
  change 0 ≤ g y - dirExtend D g x at h
  rw [dirExtend_mem] at h
  exact sub_nonneg.mp h

private theorem dirGreen_diff_le_at_source (x y : ↥D) (z : V) :
    dirExtend D (G.dirGreen hconn D hD x - G.dirGreen hconn D hD y) z ≤
      G.dirGreen hconn D hD x x - G.dirGreen hconn D hD y x := by
  let d := G.dirGreen hconn D hD x - G.dirGreen hconn D hD y
  let u := (fun _ : V => d x) - dirExtend D d
  have hd : 0 ≤ d x := by
    change 0 ≤ G.dirGreen hconn D hD x x - G.dirGreen hconn D hD y x
    rw [G.dirGreen_symm hconn D hD y x]
    exact sub_nonneg.mpr (G.dirGreen_le_diag hconn D hD x y)
  have hout : ∃ z, z ∉ D.erase x := by
    obtain ⟨w,hw⟩ := hD
    exact ⟨w,fun h => hw (Finset.mem_erase.mp h).2⟩
  have hb (w : V) (hw : w ∉ D.erase x) : 0 ≤ u w := by
    by_cases hwD : w ∈ D
    · have e : w = x := by
        by_contra hn
        exact hw (Finset.mem_erase.mpr ⟨hn,hwD⟩)
      rw [e]
      change 0 ≤ d x - dirExtend D d x
      rw [dirExtend_mem,sub_self]
    · change 0 ≤ d x - dirExtend D d w
      rw [dirExtend_not_mem d hwD,sub_zero]
      exact hd
  have hL (w : V) (hw : w ∈ D.erase x) : 0 ≤ G.lap u w := by
    obtain ⟨hwx,hwD⟩ := Finset.mem_erase.mp hw
    have he : G.lap (dirExtend D d) w = (G.dirSource D x - G.dirSource D y) ⟨w,hwD⟩ := by
      change G.dirLap D d ⟨w,hwD⟩ = _
      simp only [d, map_sub, G.dirLap_dirGreen hconn D hD]
    dsimp only [u]
    rw [map_sub,G.lap_const,Pi.sub_apply,Pi.zero_apply,he,Pi.sub_apply]
    have hx : G.dirSource D x ⟨w,hwD⟩ = 0 := by
      simp [dirSource, show (⟨w,hwD⟩ : ↥D) ≠ x from fun e => hwx (congrArg Subtype.val e)]
    rw [hx,zero_sub,zero_sub,neg_neg]
    exact G.dirSource_nonneg D y ⟨w,hwD⟩
  have h := G.dirichlet_nonneg hconn hout hb hL z
  change 0 ≤ d x - dirExtend D d z at h
  exact sub_nonneg.mp h

/-- The Green dipole is maximal at its positive pole and minimal at its
negative pole, including its zero extension. -/
theorem dirGreen_diff_bounds (x y : ↥D) (z : V) :
    let d := G.dirGreen hconn D hD x - G.dirGreen hconn D hD y
    min 0 (d y) ≤ dirExtend D d z ∧ dirExtend D d z ≤ max 0 (d x) ∧
      d y ≤ 0 ∧ 0 ≤ d x := by
  let d := G.dirGreen hconn D hD x - G.dirGreen hconn D hD y
  change min 0 (d y) ≤ dirExtend D d z ∧ dirExtend D d z ≤ max 0 (d x) ∧ d y ≤ 0 ∧ 0 ≤ d x
  have hp : 0 ≤ d x := by
    change 0 ≤ G.dirGreen hconn D hD x x - G.dirGreen hconn D hD y x
    rw [G.dirGreen_symm hconn D hD y x]
    exact sub_nonneg.mpr (G.dirGreen_le_diag hconn D hD x y)
  have hn : d y ≤ 0 := by
    change G.dirGreen hconn D hD x y - G.dirGreen hconn D hD y y ≤ 0
    rw [G.dirGreen_symm hconn D hD x y]
    exact sub_nonpos.mpr (G.dirGreen_le_diag hconn D hD y x)
  have hh := G.dirGreen_diff_le_at_source hconn D hD y x z
  rw [map_sub,Pi.sub_apply] at hh
  change dirExtend D (G.dirGreen hconn D hD y) z - dirExtend D (G.dirGreen hconn D hD x) z ≤ _ at hh
  refine ⟨?_,(G.dirGreen_diff_le_at_source hconn D hD x y z).trans (le_max_right _ _),hn,hp⟩
  rw [min_eq_right hn]
  dsimp only [d]
  rw [map_sub, Pi.sub_apply, Pi.sub_apply]
  linarith

end Green

end WeakMono.WeightedGraph

namespace WeakMono.WeightedGraph

variable {V : Type} [DecidableEq V] (G : WeightedGraph V)

section Estimates

variable (hconn : G.Connected) (D : Finset V) (hD : ∃ z, z ∉ D)

theorem dirGreen_diag_lower (y : ↥D) (v : ↥D → ℝ) (hv : 1/2 ≤ v y) {E : ℝ}
    (hE : 0 < E) (henergy : G.NH 2 1 (dirExtend D v) ^ (2 : ℝ) ≤ ENNReal.ofReal E) :
    1/(2*E) ≤ G.dirGreen hconn D hD y y := by
  let g := G.dirGreen hconn D hD y
  have h := G.dirPair_cauchy D g v
  have hgv := G.dirPair_dirGreen hconn D hD y v
  have hgg := G.dirPair_dirGreen hconn D hD y g
  change G.dirPair D g v = _ at hgv
  change G.dirPair D g g = _ at hgg
  rw [hgv,hgg] at h
  rw [G.NH_two_dirExtend] at henergy
  have hvE : 2*G.dirPair D v v ≤ E := (ENNReal.ofReal_le_ofReal_iff hE.le).mp henergy
  have hg : 0 ≤ g y := G.dirGreen_nonneg hconn D hD y y
  have hh : (1/2 : ℝ)^2 ≤ g y * (E/2) := by
    calc
      _ ≤ (v y)^2 := by gcongr
      _ ≤ _ := h.trans (mul_le_mul_of_nonneg_left (by linarith) hg)
  apply (div_le_iff₀ (by positivity : 0 < 2*E)).2
  nlinarith

/-- The nonnegative barrier that vanishes at `y` and equals one outside the
Dirichlet domain bounds the oscillation of any bounded harmonic function. -/
theorem harmonic_oscillation_le_dirGreen (x y : ↥D) {u : V → ℝ} {M : ℝ}
    (hM : ∀ z, |u z| ≤ M) (hu : ∀ z ∈ D, G.lap u z = 0)
    (hdiag : 0 < G.dirGreen hconn D hD y y) :
    |u x - u y| ≤ (2*M) * ((G.dirGreen hconn D hD y y-G.dirGreen hconn D hD y x) /
      G.dirGreen hconn D hD y y) := by
  let g := G.dirGreen hconn D hD y
  let p : V → ℝ := (fun _ => 1) - (g y)⁻¹ • dirExtend D g
  have hout : ∃ z, z ∉ D.erase y := by
    obtain ⟨z,hz⟩ := hD
    exact ⟨z,fun h => hz (Finset.mem_erase.mp h).2⟩
  have hy : p y = 0 := by
    change 1-(g y)⁻¹*dirExtend D g y = 0
    simp [hdiag.ne',g]
  have hp (z : V) (hz : z ∉ D) : p z = 1 := by
    change 1-(g y)⁻¹*dirExtend D g z = 1
    simp [dirExtend_not_mem g hz]
  have hLp (z : V) (hz : z ∈ D.erase y) : G.lap p z = 0 := by
    obtain ⟨hzy,hzD⟩ := Finset.mem_erase.mp hz
    have he : G.lap (dirExtend D g) z = 0 := by
      change G.dirLap D g ⟨z,hzD⟩ = _
      change G.dirLap D (G.dirGreen hconn D hD y) ⟨z,hzD⟩ = _
      rw [G.dirLap_dirGreen]
      simp [dirSource, show (⟨z,hzD⟩ : ↥D) ≠ y from fun e => hzy (congrArg Subtype.val e)]
    dsimp only [p]
    rw [map_sub,map_smul,G.lap_const,Pi.sub_apply,Pi.zero_apply,Pi.smul_apply,he]
    simp
  have hbar (a : ℝ) (ha : |a| ≤ 1) : a*(u x-u y) ≤ (2*M)*p x := by
    let b : V → ℝ := (2*M) • p - a • (u - (fun _ => u y))
    have hb (z : V) (hz : z ∉ D.erase y) : 0 ≤ b z := by
      by_cases hzD : z ∈ D
      · have hzy : z = y := by by_contra hn; exact hz (Finset.mem_erase.mpr ⟨hn,hzD⟩)
        subst z
        change 0 ≤ (2*M)*p y-a*(u y-u y)
        simp [hy]
      · change 0 ≤ (2*M)*p z-a*(u z-u y)
        rw [hp z hzD,mul_one]
        have hzbound : |u z-u y| ≤ 2*M := (abs_sub _ _).trans (by linarith [hM z,hM y])
        apply sub_nonneg.mpr
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        simpa only [one_mul] using (mul_le_mul_of_nonneg_right ha (abs_nonneg _)).trans
          (by simpa only [one_mul] using hzbound)
    have hL (z : V) (hz : z ∈ D.erase y) : 0 ≤ G.lap b z := by
      have hzD := (Finset.mem_erase.mp hz).2
      dsimp only [b]
      simp only [map_sub,map_smul,G.lap_const,Pi.sub_apply,Pi.smul_apply,
        hLp z hz,hu z hzD,smul_zero,sub_zero,le_refl]
    have hh := G.dirichlet_nonneg hconn hout hb hL x
    exact sub_nonneg.mp hh
  have h₁ := hbar 1 (by norm_num)
  have h₂ := hbar (-1) (by norm_num)
  have hpx : p x = (g y-g x)/g y := by
    change 1-(g y)⁻¹*dirExtend D g x = _
    have hg : g y ≠ 0 := hdiag.ne'
    rw [dirExtend_mem, sub_div,div_self hg, div_eq_mul_inv, mul_comm (g x)]
  rw [hpx] at h₁ h₂
  simp only [one_mul, neg_one_mul] at h₁ h₂
  exact abs_le.mpr ⟨by linarith, h₁⟩

end Estimates

end WeakMono.WeightedGraph

namespace WeakMono.WeightedGraph

variable {V : Type} [DecidableEq V] (G : WeightedGraph V)

section Poisson

variable (hconn : G.Connected) (D : Finset V) (hD : ∃ z, z ∉ D)

/-- The energy of a Green dipole is twice its voltage drop between the poles. -/
theorem dirGreen_dipole_energy (x y : ↥D) :
    let d := G.dirGreen hconn D hD x - G.dirGreen hconn D hD y
    G.NH 2 1 (dirExtend D d) ^ (2 : ℝ) = ENNReal.ofReal (2*(d x-d y)) := by
  let d := G.dirGreen hconn D hD x - G.dirGreen hconn D hD y
  change G.NH 2 1 (dirExtend D d) ^ (2 : ℝ) = _
  have he : G.dirPair D d d = d x-d y := by
    rw [← G.dirPair_dirGreen hconn D hD x d, ← G.dirPair_dirGreen hconn D hD y d]
    unfold dirPair
    have he (z : ↥D) : G.dirLap D d z =
        G.dirLap D (G.dirGreen hconn D hD x) z-G.dirLap D (G.dirGreen hconn D hD y) z := by
      simp only [d,map_sub,Pi.sub_apply]
    simp only [he,sub_mul,Finset.sum_sub_distrib]
  rw [G.NH_two_dirExtend D,he]

/-- A finite-domain Poisson bound in terms of its Green dipole and diagonal. -/
theorem dirPoisson_of_dirGreen (x y : ↥D) {u : V → ℝ} {M L Q : ℝ}
    (hM : ∀ z, |u z| ≤ M) (hL : ∀ z, |G.lap u z| ≤ L)
    (hQ : ∀ z, |G.dirGreen hconn D hD x z-G.dirGreen hconn D hD y z| ≤ Q)
    (hdiag : 0 < G.dirGreen hconn D hD y y) :
    |u x-u y| ≤ Q * ((2*M)/(G.dirGreen hconn D hD y y) + (∑ z ∈ D, (G.m z : ℝ))*L) := by
  let v := G.dirSolve hconn D hD (fun z => G.lap u z)
  let U := u - dirExtend D v
  have hm : 0 ≤ M := (abs_nonneg _).trans (hM x)
  have hl : 0 ≤ L := (abs_nonneg _).trans (hL x)
  have hV : G.dirLap D v = fun z : ↥D => G.lap u z := G.dirLap_dirSolve hconn D hD _
  have hU (z : V) (hz : z ∈ D) : G.lap U z = 0 := by
    dsimp only [U]
    rw [map_sub,Pi.sub_apply, ← G.dirLap_apply D v ⟨z,hz⟩,hV,sub_self]
  have hUb : ∀ z, |U z| ≤ M := by
    have hpos (a : ℝ) (ha : |a| ≤ 1) : ∀ z, a*U z ≤ M := by
      let w : V → ℝ := (fun _ => M) - a • U
      have hb (z : V) (hz : z ∉ D) : 0 ≤ w z := by
        change 0 ≤ M - a*(u z-dirExtend D v z)
        rw [dirExtend_not_mem v hz,sub_zero]
        refine sub_nonneg.mpr ((le_abs_self _).trans ?_)
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_right ha (abs_nonneg _)).trans (by simpa only [one_mul] using hM z)
      have hw (z : V) (hz : z ∈ D) : 0 ≤ G.lap w z := by
        dsimp only [w]
        simp [G.lap_const,hU z hz]
      intro z
      exact sub_nonneg.mp (G.dirichlet_nonneg hconn hD hb hw z)
    intro z
    have hp := hpos 1 (by norm_num) z
    have hn := hpos (-1) (by norm_num) z
    simp only [one_mul,neg_one_mul] at hp hn
    exact abs_le.mpr ⟨by linarith,hp⟩
  have hH := G.harmonic_oscillation_le_dirGreen hconn D hD x y hUb hU hdiag
  have hGy : G.dirGreen hconn D hD y y-G.dirGreen hconn D hD y x ≤ Q := by
    have h := hQ y
    rw [G.dirGreen_symm hconn D hD x y,abs_sub_comm] at h
    exact (le_abs_self _).trans h
  have hH' : |U x-U y| ≤ 2*M*(Q/(G.dirGreen hconn D hD y y)) :=
    hH.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hGy hdiag.le) (by positivity))
  have hrep (a : ↥D) : v a = ∑ z : ↥D, G.lap u z * G.dirGreen hconn D hD a z * (G.m z : ℝ) := by
    rw [← G.dirPair_dirGreen hconn D hD a v, G.dirPair_symm]
    simp only [dirPair,hV]
  have hP : |v x-v y| ≤ Q * ((∑ z ∈ D, (G.m z : ℝ))*L) := by
    rw [hrep x,hrep y,← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ z : ↥D, |G.lap u z * G.dirGreen hconn D hD x z * (G.m z : ℝ)-
          G.lap u z * G.dirGreen hconn D hD y z * (G.m z : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ z : ↥D, (Q*L)*(G.m z : ℝ) := by
        apply Finset.sum_le_sum
        intro z _
        rw [← sub_mul, ← mul_sub, abs_mul, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ G.m z by positivity)]
        rw [mul_comm Q L]
        exact mul_le_mul_of_nonneg_right (mul_le_mul (hL z) (hQ z) (abs_nonneg _) hl) (by positivity)
      _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_coe_sort D (fun z => (G.m z : ℝ))]
        ring
  have he : u x-u y = (U x-U y) + (v x-v y) := by
    dsimp only [U]
    simp only [Pi.sub_apply,dirExtend_mem]
    ring
  calc
    _ ≤ |U x-U y|+|v x-v y| := by rw [he]; exact abs_add_le _ _
    _ ≤ _ := (add_le_add hH' hP).trans_eq (by ring)

end Poisson

end WeakMono.WeightedGraph
