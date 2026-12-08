import WeakMono.Martingale

/-!
# Reversible-chain moment growth

The displacement of a finite stationary reversible chain decomposes into
forward and reversed martingale sums and two endpoint terms.
-/

open scoped BigOperators NNReal ENNReal

namespace WeakMono.WeightedGraph

variable {W : Type} [Fintype W] [DecidableEq W] (H : WeightedGraph W)

private abbrev Paths (W : Type) (n : ℕ) := Fin (n+1) → W

private noncomputable def pathWeight (n : ℕ) (ω : Paths W n) : ℝ :=
  (H.m (ω 0) : ℝ) * ∏ i : Fin n, (H.trans (ω i.castSucc) (ω i.succ) : ℝ)

omit [Fintype W] [DecidableEq W] in
private theorem pathWeight_nonneg (n : ℕ) (ω : Paths W n) : 0 ≤ H.pathWeight n ω := by
  unfold pathWeight
  positivity

omit [DecidableEq W] in
private theorem path_sum_snoc {n : ℕ} (F : Paths W (n+1) → ℝ) :
    ∑ ω, F ω = ∑ ω : Paths W n, ∑ z : W, F (Fin.snoc ω z) := by
  let e : (W × Paths W n) ≃ Paths W (n+1) := Fin.snocEquiv (fun _ => W)
  rw [← e.sum_comp F, Fintype.sum_prod_type, Finset.sum_comm]
  rfl

omit [Fintype W] [DecidableEq W] in
private theorem pathWeight_snoc (n : ℕ) (ω : Paths W n) (z : W) :
    H.pathWeight (n+1) (Fin.snoc ω z) = H.pathWeight n ω*(H.trans (ω (Fin.last n)) z : ℝ) := by
  rw [pathWeight,pathWeight,Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc,Fin.snoc_apply_zero,Fin.succ_castSucc,Fin.succ_last]
  rw [Fin.snoc_last]
  ring

private noncomputable def backwardWeight (n : ℕ) (ω : Paths W n) : ℝ :=
  (H.m (ω (Fin.last n)) : ℝ) * ∏ i : Fin n, (H.trans (ω i.succ) (ω i.castSucc) : ℝ)

omit [Fintype W] in
private theorem pathWeight_eq_backward (n : ℕ) (ω : Paths W n) :
    H.pathWeight n ω = H.backwardWeight n ω := by
  induction n with
  | zero => simp [pathWeight,backwardWeight]
  | succ n ih =>
    rw [← Fin.snoc_init_self ω, H.pathWeight_snoc, ih, backwardWeight, backwardWeight,
      Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc,Fin.succ_castSucc,Fin.succ_last,Fin.snoc_last]
    have h := H.m_mul_transN_real 1 ((Fin.init ω) (Fin.last n)) (ω (Fin.last (n+1)))
    rw [H.transN_one,H.transN_one] at h
    rw [← mul_assoc, mul_comm _ (∏ i : Fin n, _), mul_assoc, h]
    ring

private def pathReverse (n : ℕ) : Equiv.Perm (Paths W n) where
  toFun ω i := ω i.rev
  invFun ω i := ω i.rev
  left_inv ω := by funext i; simp
  right_inv ω := by funext i; simp

omit [Fintype W] [DecidableEq W] in
private theorem pathReverse_apply (n : ℕ) (ω : Paths W n) (i : Fin (n+1)) :
    pathReverse n ω i = ω i.rev := rfl

omit [Fintype W] in
private theorem pathWeight_reverse (n : ℕ) (ω : Paths W n) :
    H.pathWeight n (pathReverse n ω) = H.pathWeight n ω := by
  rw [H.pathWeight_eq_backward n ω, pathWeight, backwardWeight]
  simp only [pathReverse_apply,Fin.rev_zero,Fin.rev_castSucc,Fin.rev_succ]
  congr 1
  exact Equiv.prod_comp (Fin.revPerm : Fin n ≃ Fin n) (fun i : Fin n => (H.trans (ω i.succ) (ω i.castSucc) : ℝ))

private theorem path_endpoints (n : ℕ) (F : W → W → ℝ) :
    (∑ ω : Paths W n, H.pathWeight n ω * F (ω 0) (ω (Fin.last n))) =
      ∑ x : W, ∑ y : W, (H.m x : ℝ) * H.transN n x y * F x y := by
  induction n generalizing F with
  | zero =>
    let e : W ≃ Paths W 0 := (Equiv.funUnique (Fin 1) W).symm
    have he (x : W) : e x 0 = x := rfl
    rw [← e.sum_comp]
    simp only [pathWeight,Finset.univ_eq_empty,Finset.prod_empty,mul_one,Fin.last_zero,
      transN]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_eq_single x]
    · simp only [he,ite_true,NNReal.coe_one,mul_one]
    · intro y _ hne
      simp [Ne.symm hne]
    · simp
  | succ n ih =>
    rw [path_sum_snoc]
    simp only [H.pathWeight_snoc,Fin.snoc_last,Fin.snoc_apply_zero,mul_assoc,← Finset.mul_sum]
    rw [ih (fun x y => ∑ z, (H.trans y z : ℝ) * F x z)]
    apply Finset.sum_congr rfl
    intro x _
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro z _
    have h := H.sum_eq_transN_add n 1 x z Finset.univ (fun w hw => (hw (Finset.mem_univ _)).elim)
    simp only [H.transN_one] at h
    rw [← h, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring

private theorem path_last (n : ℕ) (F : W → ℝ) :
    (∑ ω : Paths W n, H.pathWeight n ω * F (ω (Fin.last n))) = ∑ x : W, (H.m x : ℝ) * F x := by
  rw [H.path_endpoints n (fun _ y => F y), Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp_rw [H.m_mul_transN_real n _ x, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul,
    H.sum_transN_univ_real,one_mul]

private theorem path_last_edge (n : ℕ) (F : W → W → ℝ) :
    (∑ ω : Paths W (n+1), H.pathWeight (n+1) ω *
      F (ω (Fin.last n).castSucc) (ω (Fin.last (n+1)))) =
      ∑ x : W, ∑ y : W, (H.m x : ℝ) * H.trans x y * F x y := by
  rw [path_sum_snoc]
  simp only [H.pathWeight_snoc,Fin.snoc_castSucc,Fin.snoc_last,mul_assoc,← Finset.mul_sum]
  rw [H.path_last n (fun x => ∑ y, (H.trans x y : ℝ) * F x y)]

private noncomputable def edgeForward (g : W → ℝ) (x y : W) : ℝ := g y-H.Pf 1 g x

private noncomputable def pathForward (g : W → ℝ) (n : ℕ) (ω : Paths W n) : ℝ :=
  ∑ i : Fin n, H.edgeForward g (ω i.castSucc) (ω i.succ)

private theorem pathForward_snoc (g : W → ℝ) (n : ℕ) (ω : Paths W n) (z : W) :
    H.pathForward g (n+1) (Fin.snoc ω z) =
      H.pathForward g n ω + H.edgeForward g (ω (Fin.last n)) z := by
  rw [pathForward,pathForward,Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc,Fin.succ_castSucc,Fin.succ_last,Fin.snoc_last]

private theorem pathForward_reverse (g : W → ℝ) (n : ℕ) (ω : Paths W n) :
    H.pathForward g n (pathReverse n ω) = ∑ i : Fin n, H.edgeForward g (ω i.succ) (ω i.castSucc) := by
  simp only [pathForward,pathReverse_apply,Fin.rev_castSucc,Fin.rev_succ]
  exact Equiv.sum_comp (Fin.revPerm : Fin n ≃ Fin n) fun i : Fin n => H.edgeForward g (ω i.succ) (ω i.castSucc)

private theorem pathForward_sub_reverse (g : W → ℝ) (n : ℕ) (ω : Paths W n) :
    H.pathForward g n ω - H.pathForward g n (pathReverse n ω) =
      (g+H.Pf 1 g) (ω (Fin.last n)) - (g+H.Pf 1 g) (ω 0) := by
  rw [H.pathForward_reverse,pathForward,← Finset.sum_sub_distrib]
  have he (i : Fin n) : H.edgeForward g (ω i.castSucc) (ω i.succ) -
      H.edgeForward g (ω i.succ) (ω i.castSucc) =
      (g+H.Pf 1 g) (ω i.succ) - (g+H.Pf 1 g) (ω i.castSucc) := by
    simp only [edgeForward,Pi.add_apply]
    ring
  simp_rw [he]
  have htel (k : ℕ) (f : Fin (k+1) → ℝ) :
      (∑ i : Fin k, (f i.succ-f i.castSucc)) = f (Fin.last k)-f 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.succ_castSucc,Fin.succ_last]
      have h := ih (fun i => f i.castSucc)
      simp only [Fin.castSucc_zero] at h
      rw [h]
      ring
  exact htel n (fun i => (g+H.Pf 1 g) (ω i))

end WeakMono.WeightedGraph

namespace WeakMono.WeightedGraph

variable {W : Type} [Fintype W] [DecidableEq W] (H : WeightedGraph W)

private noncomputable def pathNorm (p : ℝ) (n : ℕ) (u : Paths W n → ℝ) : ℝ :=
  finiteMomentNorm p (H.pathWeight n) u

omit [DecidableEq W] in
private theorem pathNorm_nonneg (p : ℝ) (n : ℕ) (u : Paths W n → ℝ) : 0 ≤ H.pathNorm p n u :=
  finiteMomentNorm_nonneg _ _ _ (H.pathWeight_nonneg n)

private theorem pathNorm_reverse (p : ℝ) (n : ℕ) (u : Paths W n → ℝ) :
    H.pathNorm p n (u ∘ pathReverse n) = H.pathNorm p n u := by
  unfold pathNorm finiteMomentNorm
  congr 1
  have h := Equiv.sum_comp (pathReverse n) (fun ω => H.pathWeight n ω*|u ω|^p)
  simpa only [Function.comp_apply,H.pathWeight_reverse] using h

private theorem pathNorm_init (p : ℝ) (n : ℕ) (u : Paths W n → ℝ) :
    H.pathNorm p (n+1) (u ∘ Fin.init) = H.pathNorm p n u := by
  unfold pathNorm finiteMomentNorm
  congr 1
  rw [path_sum_snoc]
  simp only [H.pathWeight_snoc,Function.comp_apply,Fin.init_snoc]
  apply Finset.sum_congr rfl
  intro ω _
  rw [← Finset.sum_mul]
  congr 1
  rw [← Finset.mul_sum]
  simp_rw [← H.transN_one,H.sum_transN_univ_real,mul_one]

private noncomputable def jumpNorm (p : ℝ) (n : ℕ) (g : W → ℝ) : ℝ :=
  H.pathNorm p n (fun ω => g (ω (Fin.last n))-g (ω 0))

private theorem path_last_stepNorm (p : ℝ) (n : ℕ) (g : W → ℝ) :
    H.pathNorm p (n+1) (fun ω => g (ω (Fin.last (n+1)))-g (ω (Fin.last n).castSucc)) =
      H.jumpNorm p 1 g := by
  unfold jumpNorm pathNorm finiteMomentNorm
  congr 1
  rw [H.path_last_edge n (fun x y => |g y-g x|^p), H.path_endpoints 1 (fun x y => |g y-g x|^p)]
  simp only [H.transN_one]

private theorem biasNorm_le_jumpNorm {p : ℝ} (hp : 1 ≤ p) (g : W → ℝ) :
    finiteMomentNorm p (fun x => (H.m x : ℝ)) (g-H.Pf 1 g) ≤ H.jumpNorm p 1 g := by
  unfold finiteMomentNorm jumpNorm pathNorm finiteMomentNorm
  rw [H.path_endpoints 1 (fun x y => |g y-g x|^p)]
  apply Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => by positivity) _ (by positivity)
  apply Finset.sum_le_sum
  intro x _
  simp only [mul_assoc, ← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have he : (g-H.Pf 1 g) x = (∑ y : W, (H.transN 1 x y : ℝ)*(g x-g y)) /
      (∑ y : W, (H.transN 1 x y : ℝ)) := by
    rw [H.sum_transN_univ_real,div_one]
    simp only [Pi.sub_apply,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,H.sum_transN_univ_real,
      one_mul,Pf]
  rw [he]
  have h := jensen_avg Finset.univ (fun y : W => (H.transN 1 x y : ℝ)) (fun y => g x-g y)
    (fun _ _ => by positivity) (by rw [H.sum_transN_univ_real]; norm_num) hp
  simpa only [H.sum_transN_univ_real,div_one,abs_sub_comm (g x)] using h

private theorem path_last_biasNorm {p : ℝ} (hp : 1 ≤ p) (g : W → ℝ) (n : ℕ) :
    H.pathNorm p n (fun ω => (g-H.Pf 1 g) (ω (Fin.last n))) ≤ H.jumpNorm p 1 g := by
  have he : H.pathNorm p n (fun ω => (g-H.Pf 1 g) (ω (Fin.last n))) =
      finiteMomentNorm p (fun x => (H.m x : ℝ)) (g-H.Pf 1 g) := by
    unfold pathNorm finiteMomentNorm
    congr 1
    exact H.path_last n (fun z => |(g-H.Pf 1 g) z|^p)
  rw [he]
  exact H.biasNorm_le_jumpNorm hp g

private theorem path_prev_biasNorm {p : ℝ} (hp : 1 ≤ p) (g : W → ℝ) (n : ℕ) :
    H.pathNorm p (n+1) (fun ω => (g-H.Pf 1 g) (ω (Fin.last n).castSucc)) ≤ H.jumpNorm p 1 g := by
  change H.pathNorm p (n+1) ((fun ω : Paths W n => (g-H.Pf 1 g) (ω (Fin.last n))) ∘ Fin.init) ≤ _
  rw [H.pathNorm_init]
  exact H.path_last_biasNorm hp g n

private theorem path_edgeForwardNorm {p : ℝ} (hp : 1 ≤ p) (g : W → ℝ) (n : ℕ) :
    H.pathNorm p (n+1) (fun ω => H.edgeForward g (ω (Fin.last n).castSucc) (ω (Fin.last (n+1)))) ≤
      2 * H.jumpNorm p 1 g := by
  let u := fun ω : Paths W (n+1) => g (ω (Fin.last (n+1)))-g (ω (Fin.last n).castSucc)
  let v := fun ω : Paths W (n+1) => (g-H.Pf 1 g) (ω (Fin.last n).castSucc)
  have he : (fun ω : Paths W (n+1) => H.edgeForward g (ω (Fin.last n).castSucc)
      (ω (Fin.last (n+1)))) = u+v := by
    funext ω
    simp only [u,v,edgeForward,Pi.add_apply,Pi.sub_apply]
    ring
  rw [he]
  have h := finiteMomentNorm_add_le hp (H.pathWeight (n+1)) u v (H.pathWeight_nonneg (n+1))
  change H.pathNorm p (n+1) (u+v) ≤ H.pathNorm p (n+1) u+H.pathNorm p (n+1) v at h
  dsimp only [u,v] at h
  rw [H.path_last_stepNorm] at h
  linarith [H.path_prev_biasNorm hp g n]

private theorem edgeForward_centered (g : W → ℝ) (x : W) :
    ∑ y : W, (H.trans x y : ℝ) * H.edgeForward g x y = 0 := by
  simp only [edgeForward,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,← H.transN_one,
    H.sum_transN_univ_real,one_mul,Pf,sub_self]

private theorem path_forwardNorm_sq {p : ℝ} (hp : 2 < p) (g : W → ℝ) (n : ℕ) :
    (H.pathNorm p n (H.pathForward g n))^2 ≤ (n : ℝ)*(p-1)*(2*H.jumpNorm p 1 g)^2 := by
  have hp₁ : 1 ≤ p := by linarith
  have hp₀ : 0 < 1/p := by positivity
  have hp₂ : 0 ≤ p-1 := by linarith
  induction n with
  | zero =>
    simp [pathForward,pathNorm,finiteMomentNorm,Real.zero_rpow (ne_of_gt (by linarith : 0 < p)), Real.zero_rpow (inv_ne_zero (by linarith : p ≠ 0))]
  | succ n ih =>
    let A : Paths W (n+1) → ℝ := H.pathForward g n ∘ Fin.init
    let B : Paths W (n+1) → ℝ := fun ω =>
      H.edgeForward g (ω (Fin.last n).castSucc) (ω (Fin.last (n+1)))
    have he : H.pathForward g (n+1) = A+B := by
      funext ω
      rw [← Fin.snoc_init_self ω, H.pathForward_snoc]
      simp only [A,B, Pi.add_apply,Function.comp_apply,Fin.init_snoc,Fin.snoc_castSucc,Fin.snoc_last]
    have hmean (φ : ℝ → ℝ) : ∑ ω, H.pathWeight (n+1) ω * φ (A ω)*B ω = 0 := by
      rw [path_sum_snoc]
      simp only [A,B,Function.comp_apply,H.pathWeight_snoc,Fin.snoc_castSucc,Fin.snoc_last,Fin.init_snoc]
      have hc (ω : Paths W n) (y : W) :
          H.pathWeight n ω * H.trans (ω (Fin.last n)) y * φ (H.pathForward g n ω) *
            H.edgeForward g (ω (Fin.last n)) y =
          (H.pathWeight n ω*φ (H.pathForward g n ω)) *
            (H.trans (ω (Fin.last n)) y * H.edgeForward g (ω (Fin.last n)) y) := by ring
      simp only [hc, ← Finset.mul_sum,H.edgeForward_centered,mul_zero,Finset.sum_const_zero]
    have h := finiteMomentNorm_sq_add_le hp (H.pathWeight (n+1)) A B (H.pathWeight_nonneg (n+1)) hmean
    change (H.pathNorm p (n+1) (A+B))^2 ≤ (H.pathNorm p (n+1) A)^2+(p-1)*(H.pathNorm p (n+1) B)^2 at h
    have hb : (H.pathNorm p (n+1) B)^2 ≤ (2*H.jumpNorm p 1 g)^2 := by
      have hh := H.path_edgeForwardNorm hp₁ g n
      exact pow_le_pow_left₀ (H.pathNorm_nonneg _ _ _) hh 2
    rw [← he] at h
    dsimp only [A] at h
    rw [H.pathNorm_init] at h
    refine h.trans ((add_le_add ih (mul_le_mul_of_nonneg_left hb hp₂)).trans_eq ?_)
    push_cast
    ring

end WeakMono.WeightedGraph

namespace WeakMono.WeightedGraph

variable {W : Type} [Fintype W] [DecidableEq W] (H : WeightedGraph W)

omit [DecidableEq W] in
private theorem pathNorm_add_le {p : ℝ} (hp : 1 ≤ p) (n : ℕ) (u v : Paths W n → ℝ) :
    H.pathNorm p n (u+v) ≤ H.pathNorm p n u+H.pathNorm p n v :=
  finiteMomentNorm_add_le hp _ _ _ (H.pathWeight_nonneg n)

omit [DecidableEq W] in
private theorem pathNorm_smul {p : ℝ} (hp : 0 < p) (n : ℕ) (u : Paths W n → ℝ) (c : ℝ) :
    H.pathNorm p n (c • u) = |c| * H.pathNorm p n u :=
  finiteMomentNorm_smul hp _ _ c (H.pathWeight_nonneg n)

omit [DecidableEq W] in
private theorem pathNorm_sub_le {p : ℝ} (hp : 1 ≤ p) (n : ℕ) (u v : Paths W n → ℝ) :
    H.pathNorm p n (u-v) ≤ H.pathNorm p n u+H.pathNorm p n v := by
  have he : u-v = u+(-1 : ℝ) • v := by
    rw [neg_one_smul,sub_eq_add_neg]
  rw [he]
  have h := H.pathNorm_add_le hp n u ((-1 : ℝ) • v)
  simpa only [H.pathNorm_smul (by linarith : 0 < p),abs_neg,abs_one,one_mul] using h

private theorem jumpNorm_le {p : ℝ} (hp : 2 < p) (g : W → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    H.jumpNorm p n g ≤ 3 * Real.sqrt (p*n) * H.jumpNorm p 1 g := by
  have hp₀ : 0 < p := by linarith
  have hp₁ : 1 ≤ p := by linarith
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  let J := H.jumpNorm p 1 g
  let C := Real.sqrt (p*n)
  have hJ : 0 ≤ J := H.pathNorm_nonneg _ _ _
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  have hC₁ : 1 ≤ C := by
    change 1 ≤ Real.sqrt (p*n)
    rw [← Real.sqrt_one]
    apply Real.sqrt_le_sqrt
    nlinarith [mul_nonneg (show 0 ≤ p-1 by linarith) (show 0 ≤ (n : ℝ)-1 by linarith)]
  let U := H.pathForward g n
  let V := U ∘ pathReverse n
  let b := g-H.Pf 1 g
  let A := fun ω : Paths W n => b (ω (Fin.last n))
  let B := fun ω : Paths W n => b (ω 0)
  let F := fun ω : Paths W n => g (ω (Fin.last n))-g (ω 0)
  have hUV : H.pathNorm p n U ≤ 2*C*J := by
    have h := H.path_forwardNorm_sq hp g n
    change (H.pathNorm p n U)^2 ≤ _ at h
    have he : (2*C*J)^2 = (n : ℝ)*p*(2*J)^2 := by
      rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity : 0 ≤ p*(n : ℝ))]
      ring
    have hs : (H.pathNorm p n U)^2 ≤ (2*C*J)^2 := by
      rw [he]
      refine h.trans ?_
      change (n : ℝ)*(p-1)*(2*J)^2 ≤ (n : ℝ)*p*(2*J)^2
      gcongr
      linarith
    nlinarith [H.pathNorm_nonneg p n U, show 0 ≤ 2*C*J by positivity]
  have hV : H.pathNorm p n V ≤ 2*C*J := by
    dsimp only [V]
    rw [H.pathNorm_reverse]
    exact hUV
  have hA : H.pathNorm p n A ≤ J := H.path_last_biasNorm hp₁ g n
  have hB : H.pathNorm p n B ≤ J := by
    have he : B = A ∘ pathReverse n := by
      funext ω
      simp only [A,B,Function.comp_apply,pathReverse_apply,Fin.rev_last]
    rw [he,H.pathNorm_reverse]
    exact hA
  have he : (2 : ℝ) • F = (U-V)+(A-B) := by
    funext ω
    simp only [F,A,B,Pi.smul_apply,smul_eq_mul,Pi.add_apply,Pi.sub_apply,U,V,Function.comp_apply]
    rw [H.pathForward_sub_reverse]
    simp only [b,Pi.add_apply,Pi.sub_apply]
    ring
  have h := H.pathNorm_add_le hp₁ n (U-V) (A-B)
  rw [← he,H.pathNorm_smul hp₀ n F,abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
  have h' := h.trans (add_le_add (H.pathNorm_sub_le hp₁ n U V) (H.pathNorm_sub_le hp₁ n A B))
  change 2*H.jumpNorm p n g ≤ _ at h'
  have hmul := mul_le_mul_of_nonneg_right hC₁ hJ
  linarith

private theorem NH_eq_ofReal_jumpNorm {p : ℝ} (hp : 0 < p) (n : ℕ) (g : W → ℝ) :
    H.NH p n g = ENNReal.ofReal (H.jumpNorm p n g) := by
  have h := H.NH_rpow_eq_sum hp n g Finset.univ (fun _ _ _ _ => ⟨Finset.mem_univ _,Finset.mem_univ _⟩)
  have hsum : 0 ≤ ∑ ω : Paths W n, H.pathWeight n ω * |g (ω (Fin.last n))-g (ω 0)|^p :=
    Finset.sum_nonneg fun ω _ => mul_nonneg (H.pathWeight_nonneg n ω) (by positivity)
  have hh : ENNReal.ofReal (H.jumpNorm p n g)^p = H.NH p n g ^ p := by
    unfold jumpNorm pathNorm finiteMomentNorm
    dsimp only
    rw [← ENNReal.ofReal_rpow_of_nonneg hsum (one_div_pos.mpr hp).le,
      ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one,
      H.path_endpoints n (fun x y => |g y-g x|^p), h]
    congr 1
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    rw [abs_sub_comm (g y)]
    ring
  exact ENNReal.rpow_left_injective hp.ne' hh.symm

/-- The finite reversible-chain moment inequality used in Theorem A. -/
theorem npssBound_real {p : ℝ} (hp : 2 < p) : NPSSBound p := by
  intro W _ _ H g n
  have hp₀ : 0 < p := by linarith
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [H.NH_zero hp₀]
    exact zero_le
  rw [H.NH_eq_ofReal_jumpNorm hp₀, H.NH_eq_ofReal_jumpNorm hp₀,
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  refine (H.jumpNorm_le hp g hn).trans ?_
  gcongr
  · exact H.pathNorm_nonneg _ _ _
  · norm_num

end WeakMono.WeightedGraph

namespace WeakMono.WeightedGraph

open scoped NNReal ENNReal

/-- The uniform two-scale conclusion of Theorem A for all finite `p ≥ 1`. -/
theorem thmA_weakMonotone_all {p : ℝ} (hp : 1 ≤ p) (ε : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ (V : Type) [DecidableEq V] (G : WeightedGraph V), G.DiagLB ε →
      ∀ (f : V → ℝ), MemEllp G.m p f → ∀ r s : ℕ, 1 ≤ s → s ≤ r →
        (s : ℝ≥0∞) ^ (1 / min p 2) * G.NH p r f ≤ C * (r : ℝ≥0∞) ^ (1 / min p 2) * G.NH p s f :=
  thmA_weakMonotone_uniform hp ε (fun h => npssBound_real h)

/-- The uniform one-scale conclusion of Theorem A for all finite `p ≥ 1`. -/
theorem thmA_propP_all {p : ℝ} (hp : 1 ≤ p) :
    ∃ C : ℝ≥0, ∀ (V : Type) [DecidableEq V] (G : WeightedGraph V)
      (α : ℝ), 1 / min p 2 ≤ α → ∀ (f : V → ℝ), MemEllp G.m p f → ∀ r : ℕ, 1 ≤ r →
        G.NH p r f ≤ C * (r : ℝ≥0∞) ^ α * G.NH p 1 f :=
  thmA_propP_uniform hp (fun h => npssBound_real h)

end WeakMono.WeightedGraph
