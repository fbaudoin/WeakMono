import WeakMono.Basic

/-!
# Temporal regularity from sub-Gaussian bounds

The finite reversible-chain argument controls a second time difference
by the diagonal heat kernel. It only uses the contraction and energy
decay of the finite transition operators.
-/

open scoped BigOperators NNReal ENNReal

namespace WeakMono.WeightedGraph

section Finite

variable {W : Type} [Fintype W] [DecidableEq W] (H : WeightedGraph W)

/-- The finite operator `I - P`. -/
noncomputable def lapPf (u : W → ℝ) : W → ℝ := u - H.Pf 1 u

private theorem lapPf_comp (k : ℕ) (u : W → ℝ) :
    H.lapPf (H.Pf k u) = H.Pf k (H.lapPf u) := by
  simp only [lapPf, H.Pf_sub, H.Pf_comp]
  rw [Nat.add_comm 1 k]

theorem lapPf_selfadjoint (u v : W → ℝ) :
    H.ip (H.lapPf u) v = H.ip u (H.lapPf v) := by
  rw [lapPf, lapPf, H.ip_sub_left,H.ip_sub_right,H.ip_Pf_left]

private theorem lapPf_eq_edge_pairing (u v : W → ℝ) :
    2 * H.ip (H.lapPf u) v =
      ∑ x, ∑ y, ((H.transN 1 x y : ℝ) * H.m x) * ((u x - u y) * (v x - v y)) := by
  have hp (x y : W) :
      ((H.transN 1 x y : ℝ) * H.m x) * ((u x - u y) * (v x - v y)) =
        ((H.transN 1 x y : ℝ) * H.m x) * (u x * v x) +
        ((H.transN 1 x y : ℝ) * H.m x) * (u y * v y) -
        ((H.transN 1 x y : ℝ) * H.m x) * (u x * v y) -
        ((H.transN 1 x y : ℝ) * H.m x) * (v x * u y) := by ring
  have hleft :
      (∑ x, ∑ y, ((H.transN 1 x y : ℝ) * H.m x) * (u x * v x)) = H.ip u v := by
    unfold ip
    exact Finset.sum_congr rfl fun x _ => by
      simp only [mul_assoc]
      rw [← Finset.sum_mul, H.sum_transN_univ_real,one_mul]
      ring
  have hright :
      (∑ x, ∑ y, ((H.transN 1 x y : ℝ) * H.m x) * (u y * v y)) = H.ip u v := by
    rw [Finset.sum_comm]
    unfold ip
    apply Finset.sum_congr rfl
    intro y _
    have he (x : W) :
        (H.transN 1 x y : ℝ) * H.m x * (u y * v y) =
        (H.transN 1 y x : ℝ) * H.m y * (u y * v y) := by
      rw [mul_comm (H.transN 1 x y : ℝ),H.m_mul_transN_real,mul_comm (H.m y : ℝ)]
    simp_rw [he,mul_assoc]
    rw [← Finset.sum_mul,H.sum_transN_univ_real,one_mul]
    ring
  simp_rw [hp,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  rw [hleft,hright,H.sum_t_m_cross,H.sum_t_m_cross,H.ip_Pf_left 1 v u,
    H.ip_comm v (H.Pf 1 u),lapPf,H.ip_sub_left]
  ring

theorem lapPf_ip_nonneg (u : W → ℝ) : 0 ≤ H.ip (H.lapPf u) u := by
  have h := H.lapPf_eq_edge_pairing u u
  have hn : (0 : ℝ) ≤
      ∑ x, ∑ y, ((H.transN 1 x y : ℝ) * H.m x) * ((u x - u y) * (u x - u y)) :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
      mul_nonneg (by positivity) (mul_self_nonneg _)
  linarith

theorem lapPf_cauchy (u v : W → ℝ) :
    H.ip (H.lapPf u) v ^ 2 ≤ H.ip (H.lapPf u) u * H.ip (H.lapPf v) v := by
  let w (e : W × W) : ℝ := (H.transN 1 e.1 e.2 : ℝ) * H.m e.1
  let a (e : W × W) := u e.1 - u e.2
  let b (e : W × W) := v e.1 - v e.2
  have hc := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.univ : Finset (W × W))
    (r := fun e => w e * (a e * b e)) (f := fun e => w e * (a e * a e))
    (g := fun e => w e * (b e * b e))
    (fun e _ => mul_nonneg (by dsimp [w]; positivity) (mul_self_nonneg _))
    (fun e _ => mul_nonneg (by dsimp [w]; positivity) (mul_self_nonneg _))
    (fun e _ => by ring_nf; rfl)
  simp only [Fintype.sum_prod_type] at hc
  change (∑ x, ∑ y, ((H.transN 1 x y : ℝ) * H.m x) * ((u x - u y) * (v x - v y)))^2 ≤
    (∑ x, ∑ y, ((H.transN 1 x y : ℝ) * H.m x) * ((u x - u y) * (u x - u y))) *
    (∑ x, ∑ y, ((H.transN 1 x y : ℝ) * H.m x) * ((v x - v y) * (v x - v y))) at hc
  rw [← H.lapPf_eq_edge_pairing u v, ← H.lapPf_eq_edge_pairing u u,
    ← H.lapPf_eq_edge_pairing v v] at hc
  nlinarith only [hc]

omit [DecidableEq W] in
theorem ip_cauchy (u v : W → ℝ) :
    H.ip u v ^ 2 ≤ H.ip u u * H.ip v v := by
  unfold ip
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
  · exact fun x _ => mul_nonneg (mul_self_nonneg _) (by positivity)
  · exact fun x _ => mul_nonneg (mul_self_nonneg _) (by positivity)
  · intro x _
    ring_nf
    rfl

theorem ip_Pf_contraction (k : ℕ) (u : W → ℝ) :
    H.ip (H.Pf k u) (H.Pf k u) ≤ H.ip u u := by
  have hs (x : W) : H.Pf k u x ^ 2 ≤ ∑ y, (H.transN k x y : ℝ) * u y ^ 2 := by
    have hc := cs_aux (Finset.univ : Finset W)
      (fun y => (H.transN k x y : ℝ) * u y)
      (fun y => (H.transN k x y : ℝ)) (fun y => (H.transN k x y : ℝ) * u y ^ 2)
      (fun _ => by positivity) (fun _ => by positivity) (fun _ => by ring_nf; rfl)
    rw [H.sum_transN_univ_real,one_mul] at hc
    exact hc
  calc
    _ = ∑ x, H.Pf k u x ^ 2 * (H.m x : ℝ) := by simp only [ip,pow_two]
    _ ≤ ∑ x, (∑ y, (H.transN k x y : ℝ) * u y ^ 2) * (H.m x : ℝ) :=
      Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hs x) (by positivity)
    _ = _ := by
      rw [← H.sum_t_m_sq_right k u]
      simp only [Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

/-- Applying the finite Laplacian after `2t` transitions costs `(2εt)⁻¹` in the
finite weighted Euclidean norm. -/
theorem lapPf_L2 {ε : ℝ≥0} (hε : 0 < ε) (hLB : ∀ x, ε ≤ H.trans x x)
    {t : ℕ} (ht : 0 < t) (u : W → ℝ) :
    H.ip (H.lapPf (H.Pf (t+t) u)) (H.lapPf (H.Pf (t+t) u)) ≤
      H.ip u u / (2 * (ε : ℝ) * t) ^ 2 := by
  let v := H.lapPf (H.Pf (t+t) u)
  let d : ℝ := 2 * (ε : ℝ) * t
  have ht' : 0 < (t : ℝ) := by exact_mod_cast ht
  have hε' : 0 < (ε : ℝ) := by exact_mod_cast hε
  have hd : 0 < d := by dsimp [d]; positivity
  have he (f : W → ℝ) : H.ip (H.lapPf (H.Pf t f)) (H.Pf t f) ≤ H.ip f f / d := by
    have h := H.energy_decay_fin hε hLB f t
    rw [mul_comm (t : ℝ), ← le_div_iff₀ ht'] at h
    change H.ip (H.Pf t f) (H.Pf t f) - H.ip (H.Pf 1 (H.Pf t f)) (H.Pf t f) ≤ _ at h
    simpa only [d, lapPf,H.ip_sub_left,div_div] using h
  have heq : H.ip (H.lapPf (H.Pf t u)) (H.Pf t v) = H.ip v v := by
    rw [← H.ip_Pf_left, ← H.lapPf_comp, H.Pf_comp]
  have hc := H.lapPf_cauchy (H.Pf t u) (H.Pf t v)
  rw [heq] at hc
  have hprod := hc.trans (mul_le_mul (he u) (he v)
    (H.lapPf_ip_nonneg _) (div_nonneg (H.ip_self_nonneg _) hd.le))
  change H.ip v v ≤ H.ip u u / d ^ 2
  by_cases hv : H.ip v v = 0
  · exact hv ▸ div_nonneg (H.ip_self_nonneg _) (sq_nonneg _)
  have hvp : 0 < H.ip v v := lt_of_le_of_ne (H.ip_self_nonneg _) (Ne.symm hv)
  have hright : H.ip u u / d * (H.ip v v / d) = H.ip v v * (H.ip u u / d ^ 2) := by
    rw [div_mul_div_comm, pow_two]
    ring
  rw [hright] at hprod
  have hh : H.ip v v * H.ip v v ≤ H.ip v v * (H.ip u u / d ^ 2) := by
    simpa only [pow_two] using hprod
  exact (mul_le_mul_iff_right₀ hvp).1 hh


private noncomputable def deltaDensity (x : W) (z : W) : ℝ :=
  if z = x then ((H.m x : ℝ)⁻¹) else 0

private theorem ip_deltaDensity (u : W → ℝ) (x : W) : H.ip u (H.deltaDensity x) = u x := by
  unfold ip
  rw [Finset.sum_eq_single x]
  · have hm : (H.m x : ℝ) ≠ 0 := by exact_mod_cast (H.m_pos x).ne'
    simp [deltaDensity, hm]
  · intro y _ hne
    simp [deltaDensity,hne]
  · simp

private theorem Pf_deltaDensity (n : ℕ) (x y : W) :
    H.Pf n (H.deltaDensity x) y = (H.heatKernel n y x : ℝ) := by
  unfold Pf
  rw [Finset.sum_eq_single x]
  · simp [deltaDensity,heatKernel,div_eq_mul_inv]
  · intro z _ hne
    simp [deltaDensity,hne]
  · simp

private theorem ip_Pf_deltaDensity (n : ℕ) (x : W) :
    H.ip (H.Pf n (H.deltaDensity x)) (H.Pf n (H.deltaDensity x)) = (H.heatKernel (n+n) x x : ℝ) := by
  rw [← H.ip_Pf_left, H.Pf_comp, H.ip_deltaDensity, H.Pf_deltaDensity]

private theorem lapPf_two_apply (n : ℕ) (u : W → ℝ) (x : W) :
    H.lapPf (H.lapPf (H.Pf n u)) x =
      H.Pf n u x - 2 * H.Pf (n+1) u x + H.Pf (n+2) u x := by
  simp only [lapPf, H.Pf_sub, H.Pf_comp, Pi.sub_apply]
  rw [show 1+n=n+1 by omega, show 1+(n+1)=n+2 by omega]
  ring

/-- Finite squared second time difference, in terms of diagonal kernels. -/
theorem heatKernel_second_difference_sq_fin {ε : ℝ≥0} (hε : 0 < ε)
    (hLB : ∀ x, ε ≤ H.trans x x) {t : ℕ} (ht : 0 < t) (r : ℕ) (x y : W) :
    ((H.heatKernel (6*t+r) x y : ℝ) - 2 * H.heatKernel (6*t+r+1) x y +
        H.heatKernel (6*t+r+2) x y)^2 ≤
      ((H.heatKernel (t+t) x x : ℝ) / (2 * (ε : ℝ) * t)^2) *
        ((H.heatKernel (t+t) y y : ℝ) / (2 * (ε : ℝ) * t)^2) := by
  let dx := H.deltaDensity x
  let dy := H.deltaDensity y
  let s := t+t+t
  let a := H.lapPf (H.Pf s dx)
  let b := H.lapPf (H.Pf (s+r) dy)
  have heq : H.ip a b = ((H.heatKernel (6*t+r) x y : ℝ) -
      2 * H.heatKernel (6*t+r+1) x y + H.heatKernel (6*t+r+2) x y) := by
    change H.ip (H.lapPf (H.Pf s dx)) (H.lapPf (H.Pf (s+r) dy)) = _
    rw [H.lapPf_selfadjoint,H.ip_Pf_left, ← H.lapPf_comp, ← H.lapPf_comp,
      H.Pf_comp, H.ip_comm, ip_deltaDensity, H.lapPf_two_apply]
    have hn : s + (s+r) = 6*t+r := by dsimp [s]; omega
    rw [hn]
    simp only [dy,H.Pf_deltaDensity]
  have ha := H.lapPf_L2 hε hLB ht (H.Pf t dx)
  rw [H.Pf_comp] at ha
  change H.ip a a ≤ _ at ha
  dsimp only [dx] at ha
  rw [H.ip_Pf_deltaDensity] at ha
  have hb := H.lapPf_L2 hε hLB ht (H.Pf (t+r) dy)
  rw [H.Pf_comp, ← Nat.add_assoc] at hb
  change H.ip b b ≤ _ at hb
  have hb_norm : H.ip (H.Pf (t+r) dy) (H.Pf (t+r) dy) ≤ (H.heatKernel (t+t) y y : ℝ) := by
    dsimp only [dy]
    rw [Nat.add_comm t r, ← H.Pf_comp]
    exact (H.ip_Pf_contraction r _).trans_eq (H.ip_Pf_deltaDensity t y)
  have hb' := hb.trans (div_le_div_of_nonneg_right hb_norm (sq_nonneg _))
  have hc := H.ip_cauchy a b
  rw [heq] at hc
  exact hc.trans (mul_le_mul ha hb' (H.ip_self_nonneg b) (by positivity))

end Finite

end WeakMono.WeightedGraph

namespace WeakMono.WeightedGraph

variable {V : Type} [DecidableEq V] (G : WeightedGraph V)

/-- The diagonal second-difference bound transfers to the original graph because
only transitions through a fixed finite neighborhood enter the calculation. -/
theorem heatKernel_second_difference_sq {ε : ℝ≥0} (hε : 0 < ε)
    (hLB : ∀ x, ε ≤ G.trans x x) {t : ℕ} (ht : 0 < t) (r : ℕ) (x y : V) :
    ((G.heatKernel (6*t+r) x y : ℝ) - 2 * G.heatKernel (6*t+r+1) x y +
        G.heatKernel (6*t+r+2) x y)^2 ≤
      ((G.heatKernel (t+t) x x : ℝ) / (2 * (ε : ℝ) * t)^2) *
        ((G.heatKernel (t+t) y y : ℝ) / (2 * (ε : ℝ) * t)^2) := by
  let N := 6*t+r+2
  let F : Finset V := {x,y}
  let D := F.biUnion (G.reachUpTo (N+1))
  have hD (z : V) (hz : z ∈ F) (w : V) (hw : w ∈ G.reachUpTo (N+1) z) : w ∈ D :=
    Finset.mem_biUnion.mpr ⟨z,hz,hw⟩
  have hx : x ∈ F := by simp [F]
  have hy : y ∈ F := by simp [F]
  let a : {z // z ∈ D} := ⟨x,hD x hx x (G.self_mem_reachUpTo _ _)⟩
  let b : {z // z ∈ D} := ⟨y,hD y hy y (G.self_mem_reachUpTo _ _)⟩
  have hker {k : ℕ} (hk : k ≤ N) (u w : {z // z ∈ D}) (hw : (w : V) ∈ F) :
      (G.restrict D).heatKernel k u w = G.heatKernel k u w := by
    rw [heatKernel, heatKernel, G.restrict_m, G.restrict_transN_eq_of_mem D F N hD hk u w hw]
  have h := (G.restrict D).heatKernel_second_difference_sq_fin hε
    (fun z => (hLB z).trans (G.restrict_trans_self_ge D z)) ht r a b
  rw [hker (show 6*t+r ≤ N by dsimp [N]; omega) a b hy,
    hker (show 6*t+r+1 ≤ N by dsimp [N]; omega) a b hy,
    hker (le_refl N) a b hy,
    hker (show t+t ≤ N by dsimp [N]; omega) a a hx,
    hker (show t+t ≤ N by dsimp [N]; omega) b b hy] at h
  exact h

private theorem heatKernel_second_difference_le {ε : ℝ≥0} (hε : 0 < ε)
    (hLB : ∀ x, ε ≤ G.trans x x) {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hdiag : ∀ (k : ℕ), 1 ≤ k → ∀ x, (G.heatKernel k x x : ℝ) ≤ c * (k : ℝ)^(-a)) :
    ∀ (n : ℕ), 6 ≤ n → ∀ x y,
      |(G.heatKernel n x y : ℝ) - 2 * G.heatKernel (n+1) x y +
        G.heatKernel (n+2) x y| ≤ (c * 6^a / ((ε : ℝ) / 6)^2) * (n : ℝ)^(-a-2) := by
  intro n hn x y
  let t := n / 6
  let r := n % 6
  have ht : 0 < t := by dsimp [t]; omega
  have hnt : 6*t+r = n := by dsimp [t,r]; omega
  have hn12 : (n : ℝ) ≤ 12*(t : ℝ) := by
    exact_mod_cast (show n ≤ 12*t by dsimp [t]; omega)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have ht' : 0 < (t : ℝ) := by exact_mod_cast ht
  have hε' : 0 < (ε : ℝ) := by exact_mod_cast hε
  let B := c * 6^a / ((ε : ℝ) / 6)^2 * (n : ℝ)^(-a-2)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hbound (z : V) : (G.heatKernel (t+t) z z : ℝ) / (2*(ε : ℝ)*t)^2 ≤ B := by
    have hbase : (n : ℝ) / 6 ≤ (↑(t+t) : ℝ) := by push_cast; linarith
    have hexp := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < (n : ℝ)/6) hbase
      (neg_nonpos.mpr ha.le)
    rw [Real.div_rpow hn'.le (by norm_num : (0 : ℝ) ≤ 6), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 6),
      div_inv_eq_mul] at hexp
    have hdenom : (ε : ℝ) / 6 * n ≤ 2*(ε : ℝ)*t := by
      nlinarith [mul_nonneg hε'.le (sub_nonneg.mpr hn12)]
    calc
      _ ≤ (c * (n : ℝ)^(-a) * 6^a) / ((ε : ℝ) / 6 * n)^2 := by
        apply div_le_div₀
        · positivity
        · rw [mul_assoc]
          exact (hdiag _ (by omega) z).trans (mul_le_mul_of_nonneg_left hexp hc.le)
        · positivity
        · gcongr
      _ = B := by
        have he : (n : ℝ)^(-a-2) = (n : ℝ)^(-a) / (n : ℝ)^2 := by
          rw [Real.rpow_sub hn', Real.rpow_two]
        dsimp only [B]
        rw [he, mul_pow]
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring
  have h := G.heatKernel_second_difference_sq hε hLB ht r x y
  rw [hnt] at h
  have hsq := h.trans (mul_le_mul (hbound x) (hbound y) (by positivity) hB)
  have habs : |(G.heatKernel n x y : ℝ) - 2 * G.heatKernel (n+1) x y +
      G.heatKernel (n+2) x y|^2 ≤ B^2 := by
    rw [sq_abs, pow_two B]
    exact hsq
  nlinarith [abs_nonneg ((G.heatKernel n x y : ℝ) - 2 * G.heatKernel (n+1) x y +
      G.heatKernel (n+2) x y)]

end WeakMono.WeightedGraph

namespace WeakMono.WeightedGraph

private theorem discrete_taylor (u : ℕ → ℝ) {k : ℕ} (hk : 0 < k) {M D : ℝ} (hD : 0 ≤ D)
    (hu : ∀ i ≤ k, |u i| ≤ M)
    (hd : ∀ i < k, |u (i+2) - 2*u (i+1) + u i| ≤ D) :
    |u 1 - u 0| ≤ 2*M/k + ((k : ℝ)-1)*D := by
  let d : ℕ → ℝ := fun i => u (i+1) - u i
  have hdiff : ∀ i ≤ k, |d i - d 0| ≤ (i : ℝ)*D := by
    intro i hi
    induction i with
    | zero => simp
    | succ i ih =>
      have he : d (i+1) - d i = u (i+2) - 2*u (i+1) + u i := by dsimp [d]; ring
      calc
        |d (i+1) - d 0| ≤ |d (i+1) - d i| + |d i - d 0| := abs_sub_le _ _ _
        _ ≤ D + (i : ℝ)*D := by rw [he]; exact add_le_add (hd i (by omega)) (ih (by omega))
        _ = (↑(i+1) : ℝ)*D := by push_cast; ring
  have htelescope : ∑ i ∈ Finset.range k, d i = u k - u 0 := Finset.sum_range_sub u k
  have heq : (k : ℝ)*d 0 = (u k - u 0) + ∑ i ∈ Finset.range k, (d 0 - d i) := by
    rw [Finset.sum_sub_distrib, htelescope]
    simp
  have hs : |∑ i ∈ Finset.range k, (d 0 - d i)| ≤ (k : ℝ) * (((k : ℝ)-1)*D) := by
    calc
      _ ≤ ∑ i ∈ Finset.range k, |d 0 - d i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ Finset.range k, (((k : ℝ)-1)*D) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [abs_sub_comm]
        have hi' := Finset.mem_range.mp hi
        refine (hdiff i hi'.le).trans (mul_le_mul_of_nonneg_right ?_ hD)
        have hiR : (i : ℝ) + 1 ≤ k := by exact_mod_cast hi'
        linarith
      _ = _ := by simp
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hb : |u k - u 0| ≤ 2*M :=
    (abs_sub _ _).trans (by linarith [hu k le_rfl, hu 0 (Nat.zero_le k)])
  have h := (abs_add_le (u k - u 0) (∑ i ∈ Finset.range k, (d 0 - d i))).trans
    (add_le_add hb hs)
  rw [← heq, abs_mul, abs_of_pos hk'] at h
  have hr : 2*M + (k : ℝ)*(((k : ℝ)-1)*D) =
      (2*M/k + ((k : ℝ)-1)*D)*(k : ℝ) := by field_simp
  rw [hr, mul_comm (k : ℝ) |d 0|] at h
  change |d 0| ≤ _
  by_contra! hbad
  exact (not_lt_of_ge h) (mul_lt_mul_of_pos_right hbad hk')

private theorem discrete_taylor_exp (u : ℕ → ℝ) {n : ℕ} (hn : 0 < n)
    {A B a s : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hs : 0 ≤ s)
    (hu : ∀ i ≤ n, |u i| ≤ A * (n : ℝ)^(-a) * Real.exp (-s))
    (hd : ∀ i < n, |u (i+2) - 2*u (i+1) + u i| ≤ B * (n : ℝ)^(-a-2)) :
    |u 1 - u 0| ≤ (2*A+B) * (n : ℝ)^(-a-1) * Real.exp (-s/2) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  let z := Real.exp (-s/2)
  have hz : 0 < z := Real.exp_pos _
  have hz1 : z ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  let k := ⌈(n : ℝ)*z⌉₊
  have hk : 0 < k := Nat.ceil_pos.mpr (mul_pos hn' hz)
  have hkn : k ≤ n := by
    apply Nat.ceil_le.mpr
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hz1 hn'.le
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hk₁ : (n : ℝ)*z ≤ k := Nat.le_ceil _
  have hk₂ : (k : ℝ)-1 ≤ (n : ℝ)*z := by
    have h := Nat.ceil_lt_add_one (mul_nonneg hn'.le hz.le)
    change (k : ℝ) < (n : ℝ)*z+1 at h
    linarith
  have h := discrete_taylor u hk (show 0 ≤ B*(n : ℝ)^(-a-2) by positivity)
    (fun i hi => hu i (hi.trans hkn)) (fun i hi => hd i (hi.trans_le hkn))
  have hsquare : Real.exp (-s) = z*z := by
    dsimp [z]
    rw [← Real.exp_add]
    congr 1
    ring
  have hm : 2*(A*(n : ℝ)^(-a)*Real.exp (-s)) / k ≤
      2*A*(n : ℝ)^(-a-1)*z := by
    calc
      _ ≤ 2*(A*(n : ℝ)^(-a)*Real.exp (-s)) / ((n : ℝ)*z) := by
        exact div_le_div_of_nonneg_left (by positivity) (mul_pos hn' hz) hk₁
      _ = _ := by
        rw [hsquare, Real.rpow_sub hn', Real.rpow_one]
        field_simp [hn'.ne',hz.ne']
  have hδ : ((k : ℝ)-1)*(B*(n : ℝ)^(-a-2)) ≤ B*(n : ℝ)^(-a-1)*z := by
    calc
      _ ≤ (n : ℝ)*z*(B*(n : ℝ)^(-a-2)) :=
        mul_le_mul_of_nonneg_right hk₂ (by positivity)
      _ = _ := by
        have hs' : -a-2 = (-a-1)-1 := by ring
        rw [hs', Real.rpow_sub hn',Real.rpow_one]
        field_simp [hn'.ne']
  exact h.trans (by linarith [add_le_add hm hδ])

end WeakMono.WeightedGraph

namespace WeakMono.WeightedGraph

variable {V : Type} [DecidableEq V] (G : WeightedGraph V)

private theorem heat_exponent {dw r t : ℝ} (hdw : 2 ≤ dw) (hr : 0 ≤ r) (ht : 0 < t) :
    (r / t^(1/dw))^(dw/(dw-1)) = r^(dw/(dw-1)) / t^(1/(dw-1)) := by
  have hw : dw ≠ 0 := by linarith
  rw [Real.div_rpow hr (by positivity), ← Real.rpow_mul ht.le]
  congr 2
  field_simp

/-- The sub-Gaussian profile of a first time difference at scale `2n`. -/
theorem heatKernel_time_difference_uniform {df dw c₁ c₂ : ℝ} (hdf : 0 < df) (hdw : 2 ≤ dw)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) {ε : ℝ≥0} (hε' : 0 < ε) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ (V : Type) [DecidableEq V] (G : WeightedGraph V)
      (c₃ c₄ : ℝ), G.DiagLB ε → G.SubGaussianWith df dw c₁ c₂ c₃ c₄ →
    ∀ (n : ℕ), 6 ≤ n → ∀ x y,
      |(G.heatKernel (n+1) x y : ℝ) - G.heatKernel n x y| ≤
        K * (n : ℝ)^(-(df/dw)-1) *
          Real.exp (-c * ((G.dist x y : ℝ) / (n : ℝ)^(1/dw))^(dw/(dw-1))) := by
  have hdw' : 0 < dw := by linarith
  have hdw1 : 0 < dw - 1 := by linarith
  let a := df/dw
  let b := 1/(dw-1)
  have ha : 0 < a := div_pos hdf hdw'
  have hb : 0 < b := one_div_pos.mpr hdw1
  let B := c₁ * 6^a / ((ε : ℝ) / 6)^2
  have hε : 0 < (ε : ℝ) := by exact_mod_cast hε'
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨2*c₁+B,c₂/(2*2^b),by positivity,by positivity,?_⟩
  intro V _ G c₃ c₄ hLB ⟨hupper, _⟩ n hn x y
  have hdiag (k : ℕ) (hk : 1 ≤ k) (x : V) : (G.heatKernel k x x : ℝ) ≤ c₁*(k : ℝ)^(-a) := by
    have hp : (dw / (dw - 1) : ℝ) ≠ 0 := (div_pos hdw' hdw1).ne'
    simpa [G.dist_self', hp, a] using hupper k hk x x
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  let r := (G.dist x y : ℝ)
  have hr : 0 ≤ r := Nat.cast_nonneg _
  let s := c₂*r^(dw/(dw-1))/(2*(n : ℝ))^b
  have hs : 0 ≤ s := by dsimp [s]; positivity
  let u := fun j : ℕ => (G.heatKernel (n+j) x y : ℝ)
  have hu (i : ℕ) (hi : i ≤ n) : |u i| ≤ c₁ * (n : ℝ)^(-a) * Real.exp (-s) := by
    have hni : (n : ℝ) ≤ (↑(n+i) : ℝ) := by exact_mod_cast (show n ≤ n+i by omega)
    have hni' : 0 < (↑(n+i) : ℝ) := hn'.trans_le hni
    have hi' : (↑(n+i) : ℝ) ≤ 2*(n : ℝ) := by exact_mod_cast (show n+i ≤ 2*n by omega)
    have h := hupper (n+i) (by omega) x y
    change u i ≤ c₁ * (↑(n+i) : ℝ)^(-a) * Real.exp (-c₂ * (r / (↑(n+i) : ℝ)^(1/dw))^(dw/(dw-1))) at h
    rw [abs_of_nonneg (show 0 ≤ u i by dsimp [u]; positivity), heat_exponent hdw hr hni'] at *
    refine h.trans (mul_le_mul ?_ ?_ (Real.exp_pos _).le (by positivity))
    · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hn' hni (neg_nonpos.mpr ha.le)) hc₁.le
    · apply Real.exp_le_exp.mpr
      change -c₂ * (r^(dw/(dw-1)) / (↑(n+i) : ℝ)^b) ≤ -(c₂*r^(dw/(dw-1))/(2*(n : ℝ))^b)
      rw [neg_mul, ← mul_div_assoc, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hni' _)
        (Real.rpow_le_rpow hni'.le hi' hb.le)
  have hd (i : ℕ) (_ : i < n) : |u (i+2) - 2*u (i+1) + u i| ≤ B * (n : ℝ)^(-a-2) := by
    have h := G.heatKernel_second_difference_le hLB.1 hLB.2 ha hc₁ hdiag (n+i) (by omega) x y
    have heq : u (i+2) - 2*u (i+1) + u i = (G.heatKernel (n+i) x y : ℝ) -
        2*G.heatKernel (n+i+1) x y + G.heatKernel (n+i+2) x y := by
      simp only [u, ← Nat.add_assoc]
      ring
    rw [heq]
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hB)
    exact Real.rpow_le_rpow_of_nonpos hn' (by exact_mod_cast (show n ≤ n+i by omega)) (by linarith)
  have h := discrete_taylor_exp u (show 0 < n by omega) hc₁.le hB hs hu hd
  have he : -s/2 = -(c₂/(2*2^b)) * (r/(n : ℝ)^(1/dw))^(dw/(dw-1)) := by
    dsimp only [s]
    rw [heat_exponent hdw hr hn', Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hn'.le]
    ring
  rw [he] at h
  exact h

/-- The first time difference on a fixed graph. -/
theorem heatKernel_time_difference {ε : ℝ≥0} (hLB : G.DiagLB ε) {df dw : ℝ}
    (hSG : G.SubGaussian df dw) : ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
    ∀ (n : ℕ), 6 ≤ n → ∀ x y,
      |(G.heatKernel (n+1) x y : ℝ) - G.heatKernel n x y| ≤
        K * (n : ℝ)^(-(df/dw)-1) *
          Real.exp (-c * ((G.dist x y : ℝ) / (n : ℝ)^(1/dw))^(dw/(dw-1))) := by
  obtain ⟨hdf, hdw, c₁, c₂, c₃, c₄, h1, h2, -, -, h⟩ := hSG
  obtain ⟨K, c, hK, hc, H⟩ := heatKernel_time_difference_uniform hdf hdw h1 h2 hLB.1
  exact ⟨K, c, hK, hc, H V G c₃ c₄ hLB h⟩

end WeakMono.WeightedGraph

namespace WeakMono.WeightedGraph

variable {V : Type} [DecidableEq V] (G : WeightedGraph V)

private theorem heatKernel_time_difference_le_dilated {df dw c₁ c₂ c₃ c₄ : ℝ} (hdf : 0 < df)
    (hdw : 2 ≤ dw) (h1 : 0 < c₁) (h2 : 0 < c₂) (hc₃ : 0 < c₃) (hc₄ : 0 < c₄) {ε : ℝ≥0}
    (hε : 0 < ε) :
    ∃ (C : ℝ) (A : ℕ), 0 < C ∧ ∀ (V : Type) [DecidableEq V] (G : WeightedGraph V),
      G.Connected → G.DiagLB ε → G.SubGaussianWith df dw c₁ c₂ c₃ c₄ → ∀ (n : ℕ), 6 ≤ n → ∀ x y,
      |(G.heatKernel (n+1) x y : ℝ) - G.heatKernel n x y| ≤
        C / (n : ℝ) * ((G.heatKernel (A*n) x y : ℝ) + G.heatKernel (A*n+1) x y) := by
  obtain ⟨K,c,hK,hc,hderiv'⟩ := heatKernel_time_difference_uniform hdf hdw h1 h2 hε
  have hw : 0 < dw := by linarith
  let a := df/dw
  let b := 1/(dw-1)
  have hb : 0 < b := one_div_pos.mpr (by linarith)
  let A := max 2 ⌈(c₄/c)^(b⁻¹)⌉₊
  have hA2 : 2 ≤ A := le_max_left _ _
  have hA : 0 < (A : ℝ) := by exact_mod_cast (show 0 < A by omega)
  have hpow : c₄/c ≤ (A : ℝ)^b := by
    have h := (Nat.le_ceil ((c₄/c)^(b⁻¹))).trans
      (show (↑⌈(c₄/c)^(b⁻¹)⌉₊ : ℝ) ≤ A by exact_mod_cast (le_max_right 2 _))
    have hp := Real.rpow_le_rpow (by positivity) h hb.le
    rwa [Real.rpow_inv_rpow (by positivity) hb.ne'] at hp
  have hcoeff : c₄/(A : ℝ)^b ≤ c := by
    have h := (div_le_iff₀ hc).mp hpow
    apply (div_le_iff₀ (Real.rpow_pos_of_pos hA _)).mpr
    simpa [mul_comm] using h
  let C := K * (A : ℝ)^a / c₃
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,A,hC,?_⟩
  intro V _ G hconn hLB hSG n hn x y
  have hderiv := hderiv' V G c₃ c₄ hLB hSG
  obtain ⟨_, hlower⟩ := hSG
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  by_cases hdist : G.dist x y ≤ n+1
  · have hAn : n+1 ≤ A*n := by
      have hh := Nat.mul_le_mul_right n hA2
      omega
    have hAn' : 0 < (↑(A*n) : ℝ) := by exact_mod_cast (show 0 < A*n by omega)
    have hl := hlower (A*n) (by omega) x y (hdist.trans hAn)
    let r := (G.dist x y : ℝ)
    have hr : 0 ≤ r := Nat.cast_nonneg _
    have hprofile : Real.exp (-c * (r/(n : ℝ)^(1/dw))^(dw/(dw-1))) ≤
        Real.exp (-c₄ * (r/(↑(A*n) : ℝ)^(1/dw))^(dw/(dw-1))) := by
      rw [heat_exponent hdw hr hn', heat_exponent hdw hr hAn', Real.exp_le_exp]
      change -c * (r^(dw/(dw-1))/(n : ℝ)^b) ≤ -c₄ * (r^(dw/(dw-1))/(↑(A*n) : ℝ)^b)
      push_cast
      rw [Real.mul_rpow hA.le hn'.le]
      calc
        _ = -(c * (r^(dw/(dw-1))/(n : ℝ)^b)) := by ring
        _ ≤ -((c₄/(A : ℝ)^b) * (r^(dw/(dw-1))/(n : ℝ)^b)) := by
          exact neg_le_neg (mul_le_mul_of_nonneg_right hcoeff (by positivity))
        _ = _ := by simp only [div_eq_mul_inv, mul_inv_rev]; ring
    have hfac : K * (n : ℝ)^(-a-1) = C/(n : ℝ) * (c₃*(↑(A*n) : ℝ)^(-a)) := by
      push_cast
      rw [Real.mul_rpow hA.le hn'.le, Real.rpow_neg hA.le, Real.rpow_sub hn', Real.rpow_one]
      dsimp only [C]
      have hp : (A : ℝ)^a ≠ 0 := (Real.rpow_pos_of_pos hA _).ne'
      field_simp [hp, hc₃.ne', hn'.ne']
    calc
      _ ≤ K*(n : ℝ)^(-a-1) * Real.exp (-c*(r/(n : ℝ)^(1/dw))^(dw/(dw-1))) := hderiv n hn x y
      _ ≤ K*(n : ℝ)^(-a-1) * Real.exp (-c₄*(r/(↑(A*n) : ℝ)^(1/dw))^(dw/(dw-1))) :=
        mul_le_mul_of_nonneg_left hprofile (by positivity)
      _ ≤ _ := by
        rw [hfac, mul_assoc]
        exact mul_le_mul_of_nonneg_left hl (by positivity)
  · have hz (j : ℕ) (hj : j ≤ n+1) : G.heatKernel j x y = 0 := by
      have e : G.transN j x y = 0 := by
        by_contra hd
        exact hdist ((G.dist_le_of_transN_ne_zero hconn j x y hd).trans hj)
      simp [heatKernel,e]
    rw [hz n (by omega), hz (n+1) le_rfl]
    simp only [NNReal.coe_zero, sub_self, abs_zero]
    positivity

theorem sum_transN_le_one (n : ℕ) (x : V) (S : Finset V) :
    ∑ y ∈ S, (G.transN n x y : ℝ) ≤ 1 := by
  have he : ∑ y ∈ G.reach n x ∪ S, (G.transN n x y : ℝ) = 1 := by
    rw [← G.sum_reach_transN n x]
    symm
    apply Finset.sum_subset Finset.subset_union_left
    intro y _ h
    simp [G.transN_eq_zero_of_not_mem_reach n x y h]
  rw [← he]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right (by intros; positivity)

/-- The temporal regularity estimate `(∞→∞)` of Proposition 5.5. The constant depends only on
the exponents and the constants in (LB) and (SG). -/
theorem temporalReg_uniform {df dw c₁ c₂ c₃ c₄ : ℝ} (hdf : 0 < df) (hdw : 2 ≤ dw)
    (h1 : 0 < c₁) (h2 : 0 < c₂) (h3 : 0 < c₃) (h4 : 0 < c₄) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ (V : Type) [DecidableEq V] (G : WeightedGraph V),
      G.Connected → G.DiagLB ε → G.SubGaussianWith df dw c₁ c₂ c₃ c₄ → G.TemporalRegWith C := by
  obtain ⟨C,A,hC,hker'⟩ := heatKernel_time_difference_le_dilated hdf hdw h1 h2 h3 h4 hε
  refine ⟨max 12 (2*C),?_⟩
  intro V _ G hconn hLB hSG f M hM n hn x
  have hker := hker' V G hconn hLB hSG
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hM' : 0 ≤ M := (abs_nonneg _).trans (hM x)
  by_cases h6 : 6 ≤ n
  · let S := G.reach n x ∪ G.reach (n+1) x
    have hPn (k : ℕ) (hk : G.reach k x ⊆ S) :
        G.Pn k f x = ∑ y ∈ S, (G.transN k x y : ℝ) * f y := by
      rw [G.Pn_eq_sum]
      apply Finset.sum_subset hk
      intro y _ hy
      simp [G.transN_eq_zero_of_not_mem_reach k x y hy]
    have hm (k : ℕ) (y : V) : (G.heatKernel k x y : ℝ) * G.m y = G.transN k x y := by
      exact_mod_cast G.heatKernel_mul_m k x y
    have hdiff (y : V) : |(G.transN n x y : ℝ) - G.transN (n+1) x y| ≤
        C/(n : ℝ) * ((G.transN (A*n) x y : ℝ) + G.transN (A*n+1) x y) := by
      rw [← hm n y, ← hm (n+1) y, ← hm (A*n) y, ← hm (A*n+1) y,
        ← sub_mul, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ G.m y by positivity),
        abs_sub_comm, ← add_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hker n h6 x y) (by positivity)
    rw [hPn n Finset.subset_union_left, hPn (n+1) Finset.subset_union_right, ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ y ∈ S, |(G.transN n x y : ℝ) * f y - (G.transN (n+1) x y : ℝ) * f y| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ y ∈ S, C/(n : ℝ) * ((G.transN (A*n) x y : ℝ) + G.transN (A*n+1) x y) * M := by
        apply Finset.sum_le_sum
        intro y _
        rw [← sub_mul, abs_mul]
        exact mul_le_mul (hdiff y) (hM y) (abs_nonneg _) (by positivity)
      _ ≤ C/(n : ℝ)*(1+1)*M := by
        rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_add_distrib]
        gcongr
        · exact G.sum_transN_le_one _ x S
        · exact G.sum_transN_le_one _ x S
      _ = 2*C/(n : ℝ)*M := by ring
      _ ≤ _ := by gcongr; exact le_max_right _ _
  · have hn6 : (n : ℝ) ≤ 6 := by exact_mod_cast (show n ≤ 6 by omega)
    have h12 : 2 ≤ (12 : ℝ)/n := (le_div_iff₀ hn').mpr (by linarith)
    calc
      _ ≤ |G.Pn n f x| + |G.Pn (n+1) f x| := abs_sub _ _
      _ ≤ 2*M := by linarith [G.abs_Pn_le n f M hM x, G.abs_Pn_le (n+1) f M hM x]
      _ ≤ (12 : ℝ)/n*M := mul_le_mul_of_nonneg_right h12 hM'
      _ ≤ _ := by gcongr; exact le_max_left _ _

/-- The temporal regularity estimate on a fixed graph. -/
theorem temporalReg_of_subGaussian (hconn : G.Connected) {ε : ℝ≥0}
    (hLB : G.DiagLB ε) {df dw : ℝ} (hSG : G.SubGaussian df dw) : G.TemporalReg := by
  obtain ⟨hdf, hdw, c₁, c₂, c₃, c₄, h1, h2, h3, h4, h⟩ := hSG
  obtain ⟨C, H⟩ := temporalReg_uniform hdf hdw h1 h2 h3 h4 hLB.1
  exact ⟨C, H V G hconn hLB h⟩

/-- The sub-Gaussian temporal profile at every positive integer time. -/
theorem heatKernel_time_difference_all (hconn : G.Connected) {ε : ℝ≥0}
    (hLB : G.DiagLB ε) {df dw : ℝ} (hSG : G.SubGaussian df dw) :
    ∃ K c : ℝ, 0<K ∧ 0<c ∧ ∀ (n : ℕ), 1≤n → ∀ x y,
      |(G.heatKernel (n+1) x y:ℝ)-G.heatKernel n x y| ≤
        K*(n:ℝ)^(-(df/dw)-1)*Real.exp (-c*((G.dist x y:ℝ)/(n:ℝ)^(1/dw))^(dw/(dw-1))) := by
  obtain ⟨K,c,hK,hc,H⟩ := G.heatKernel_time_difference hLB hSG
  obtain ⟨m₀,hm₀,hm⟩ := G.mass_lower_of_SG hLB hSG
  have hdw : 0<dw := by linarith [hSG.2.1]
  have hw : 0<dw-1 := by linarith [hSG.2.1]
  let a := df/dw+1
  let b := dw/(dw-1)
  have ha : 0<a := add_pos (div_pos hSG.1 hdw) zero_lt_one
  have hb : 0<b := div_pos hdw hw
  let m := (m₀:ℝ)
  have hm' : 0<m := by exact_mod_cast hm₀
  let Q : ℝ := 2/m*6^a*Real.exp (c*6^b)
  refine ⟨max K Q,c,hK.trans_le (le_max_left _ _),hc,fun n hn x y => ?_⟩
  let d := (G.dist x y:ℝ)
  let r := d/(n:ℝ)^(1/dw)
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have hnn : 1≤(n:ℝ) := by exact_mod_cast hn
  rw [show -(df/dw)-1= -a by dsimp [a]; ring]
  change _≤max K Q*(n:ℝ)^(-a)*Real.exp (-c*r^b)
  by_cases hn₆ : 6≤n
  · have hh := H n hn₆ x y
    change _≤K*(n:ℝ)^(-(df/dw)-1)*Real.exp (-c*r^b) at hh
    rw [show -(df/dw)-1= -a by dsimp [a]; ring] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by positivity))
  · by_cases hf : n+1<G.dist x y
    · have h (j : ℕ) (hj : j≤n+1) : G.heatKernel j x y=0 := by
        have h₀ : G.transN j x y=0 := by
          by_contra hn
          exact (not_le_of_gt hf) ((G.dist_le_of_transN_ne_zero hconn j x y hn).trans hj)
        simp [heatKernel,h₀]
      rw [h _ le_rfl,h _ (Nat.le_succ n)]
      push_cast
      simp only [sub_self,abs_zero]
      positivity
    · have hB (t : ℕ) : (G.heatKernel t x y:ℝ)≤1/m := by
        have H' : (G.heatKernel t x y:ℝ)*(G.m y:ℝ)≤1 := by
          rw [show (G.heatKernel t x y:ℝ)*(G.m y:ℝ)=G.transN t x y by
            exact_mod_cast G.heatKernel_mul_m t x y]
          have h : (G.transN t x y:ℝ≥0∞)≤1 :=
            (le_tsum (fun z => (G.transN t x z:ℝ≥0∞)) y).trans_eq (G.tsum_transN t x)
          exact_mod_cast h
        have hy : 0<(G.m y:ℝ) := by exact_mod_cast G.m_pos y
        exact ((le_div_iff₀ hy).mpr H').trans
          (div_le_div_of_nonneg_left zero_le_one hm' (by exact_mod_cast hm y))
      have ht : |(G.heatKernel (n+1) x y:ℝ)-G.heatKernel n x y|≤2/m := by
        rw [show (2:ℝ)/m=1/m+1/m by ring]
        exact (abs_sub _ _).trans (by
          rw [abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
          exact add_le_add (hB _) (hB _))
      have hn₆' : (n:ℝ)≤6 := by exact_mod_cast (show n≤6 by omega)
      have hd : d≤6 := by dsimp [d]; exact_mod_cast (show G.dist x y≤6 by omega)
      have hr : r≤6 := (div_le_self (by positivity) (Real.one_le_rpow hnn (by positivity))).trans hd
      have hr0 : 0≤r := by dsimp [r,d]; positivity
      have h_exp : Real.exp (-c*6^b)≤Real.exp (-c*r^b) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
          (Real.rpow_le_rpow hr0 hr hb.le) (neg_nonpos.mpr hc.le))
      refine ht.trans ?_
      calc
        2/m = Q*6^(-a)*Real.exp (-c*6^b) := by
          dsimp only [Q]
          rw [Real.rpow_neg (by norm_num : (0:ℝ)≤6),
            show -c*6^b= -(c*6^b) by ring,Real.exp_neg]
          have h₁ : (6:ℝ)^a≠0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
          have h₂ : Real.exp (c*6^b)≠0 := (Real.exp_pos _).ne'
          field_simp
        _ ≤ _ := mul_le_mul
          (mul_le_mul (le_max_right _ _) (Real.rpow_le_rpow_of_nonpos hn' hn₆' (neg_nonpos.mpr ha.le))
            (by positivity) (by positivity)) h_exp (by positivity) (by positivity)

private theorem exp_decay_le_inverse_power {c w b M : ℝ}
    (hc : 0<c) (hw : 0<w) (hb : 0<b) (hM : 0<M) :
    ∃ A : ℝ, 0<A ∧ ∀ r : ℝ, 0≤r → Real.exp (-c*r^b)≤A*(1+r^w)^(-M) := by
  let j := ⌈w*M/b⌉₊
  let B : ℝ := (j.factorial:ℝ)/c^j
  have hB : 0<B := by dsimp [B]; positivity
  have hj : w*M≤b*j := (div_le_iff₀ hb).mp (Nat.le_ceil _)
    |>.trans_eq (mul_comm _ _)
  let A := (2:ℝ)^M*max 1 B
  have hA : 0<A := by dsimp [A]; positivity
  refine ⟨A,hA,fun r hr => ?_⟩
  have hR : 0<1+r^w := by positivity
  rw [Real.rpow_neg hR.le,← div_eq_mul_inv,le_div_iff₀ (Real.rpow_pos_of_pos hR _)]
  by_cases h : r≤1
  · have h₁ : Real.exp (-c*r^b)≤1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (by positivity))
    have h₂ : (1+r^w)^M≤(2:ℝ)^M :=
      Real.rpow_le_rpow hR.le (by linarith [Real.rpow_le_one hr h hw.le]) hM.le
    have H := mul_le_mul h₁ h₂ (by positivity) zero_le_one
    rw [one_mul] at H
    exact H.trans (le_mul_of_one_le_right (by positivity) (le_max_left _ _))
  · have hr' : 1≤r := le_of_not_ge h
    have hr0 : 0<r := zero_lt_one.trans_le hr'
    have h₁ : 1+r^w≤2*r^w := by linarith [Real.one_le_rpow hr' hw.le]
    have h₂ : (1+r^w)^M≤2^M*(r^b)^j := by
      refine (Real.rpow_le_rpow hR.le h₁ hM.le).trans ?_
      rw [Real.mul_rpow (by norm_num) (by positivity),← Real.rpow_natCast (r^b) j,← Real.rpow_mul hr,← Real.rpow_mul hr]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr' hj) (by positivity)
    have h₃ : (r^b)^j*Real.exp (-c*r^b)≤B := by
      have hc' : c^j≠0 := (pow_pos hc _).ne'
      have h₀ := Real.pow_div_factorial_le_exp (c*r^b) (by positivity) j
      rw [mul_pow,div_le_iff₀ (by positivity : (0:ℝ)<j.factorial)] at h₀
      dsimp only [B]
      rw [show -c*r^b= -(c*r^b) by ring,Real.exp_neg,← div_eq_mul_inv]
      apply (div_le_div_iff₀ (Real.exp_pos _) (pow_pos hc _)).mpr
      exact (le_of_eq (mul_comm _ _)).trans (h₀.trans_eq (mul_comm _ _))
    calc
      _ ≤ Real.exp (-c*r^b)*(2^M*(r^b)^j) := mul_le_mul_of_nonneg_left h₂ (by positivity)
      _ = 2^M*((r^b)^j*Real.exp (-c*r^b)) := by ring
      _ ≤ A := mul_le_mul_of_nonneg_left (h₃.trans (le_max_right _ _)) (by positivity)

/-- The polynomial temporal-kernel estimate used in Proposition 5.5. -/
theorem heatKernel_time_difference_polynomial (hconn : G.Connected) {ε : ℝ≥0}
    (hLB : G.DiagLB ε) {df dw M : ℝ} (hSG : G.SubGaussian df dw) (hM : 0<M) :
    ∃ C : ℝ, 0<C ∧ ∀ n : ℕ, 1≤n → ∀ x y,
      |(G.heatKernel (n+1) x y:ℝ)-G.heatKernel n x y| ≤
        C*(n:ℝ)^(-1-df/dw)*(1+(G.dist x y:ℝ)^dw/n)^(-M) := by
  obtain ⟨K,c,hK,hc,H⟩ := G.heatKernel_time_difference_all hconn hLB hSG
  have hdw : 0<dw := by linarith [hSG.2.1]
  have hb : 0<dw/(dw-1) := div_pos hdw (by linarith [hSG.2.1])
  obtain ⟨A,hA,h⟩ := exp_decay_le_inverse_power hc hdw hb hM
  refine ⟨K*A,by positivity,fun n hn x y => ?_⟩
  let r := (G.dist x y:ℝ)/(n:ℝ)^(1/dw)
  have hr : 0≤r := by dsimp [r]; positivity
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have hex : r^dw=(G.dist x y:ℝ)^dw/n := by
    dsimp only [r]
    rw [Real.div_rpow (by positivity) (by positivity),← Real.rpow_mul hn'.le,
      one_div_mul_cancel hdw.ne',Real.rpow_one]
  have H' := (H n hn x y).trans (mul_le_mul_of_nonneg_left (h r hr) (by positivity))
  rw [hex,show -(df/dw)-1= -1-df/dw by ring] at H'
  exact H'.trans_eq (by ring)

end WeakMono.WeightedGraph
