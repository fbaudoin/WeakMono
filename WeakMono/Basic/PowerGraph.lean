import WeakMono.Basic.FiniteReduction

/-!
# Power graphs and finite quadratic forms

The graph of the `s`-step walk, and the quadratic forms of the walk on a finite graph.
-/

open scoped ENNReal NNReal
open MeasureTheory

noncomputable section

namespace WeakMono

namespace WeightedGraph

variable {V : Type} (G : WeightedGraph V)

section Kernels

variable [DecidableEq V]

/-! ### Section 4.1: weak monotonicity under `(LB)` -/

/-- Minkowski's inequality for `𝒩_{p,n}`: `𝒩_{p,n}(f + g) ≤ 𝒩_{p,n}(f) + 𝒩_{p,n}(g)`. -/
theorem NH_add_fun_le {p : ℝ} (hp : 1 ≤ p) (n : ℕ) (f g : V → ℝ) :
    G.NH p n (f + g) ≤ G.NH p n f + G.NH p n g := by
  have hp0 : 0 < p := by linarith
  have hq : 0 ≤ 1 / p := (one_div_pos.mpr hp0).le
  have hpow : ∀ c w : ℝ≥0∞, (c * w ^ (1 / p)) ^ p = c ^ p * w := fun c w => by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
      ENNReal.rpow_one]
  obtain ⟨w, hw⟩ : ∃ w : V → V → ℝ≥0∞,
      ∀ x y, w x y = G.heatK n x y * (G.m x : ℝ≥0∞) * (G.m y : ℝ≥0∞) := ⟨_, fun _ _ => rfl⟩
  have hle : ∀ x y, ENNReal.ofReal |(f + g) x - (f + g) y| ^ p * w x y ≤
      (ENNReal.ofReal |f x - f y| * w x y ^ (1 / p) +
        ENNReal.ofReal |g x - g y| * w x y ^ (1 / p)) ^ p := by
    intro x y
    rw [← add_mul, hpow]
    apply mul_le_mul_of_nonneg_right _ zero_le
    apply ENNReal.rpow_le_rpow _ hp0.le
    rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    calc |(f + g) x - (f + g) y| = |(f x - f y) + (g x - g y)| := by
          simp only [Pi.add_apply]
          congr 1
          ring
      _ ≤ _ := abs_add_le' _ _
  unfold NH Nfun
  simp_rw [← hw]
  calc (∑' x, ∑' y, ENNReal.ofReal |(f + g) x - (f + g) y| ^ p * w x y) ^ (1 / p)
      ≤ (∑' x, ∑' y, (ENNReal.ofReal |f x - f y| * w x y ^ (1 / p) +
          ENNReal.ofReal |g x - g y| * w x y ^ (1 / p)) ^ p) ^ (1 / p) :=
        ENNReal.rpow_le_rpow (tsum_le_tsum fun x => tsum_le_tsum fun y => hle x y) hq
    _ ≤ (∑' x, ∑' y, (ENNReal.ofReal |f x - f y| * w x y ^ (1 / p)) ^ p) ^ (1 / p) +
        (∑' x, ∑' y, (ENNReal.ofReal |g x - g y| * w x y ^ (1 / p)) ^ p) ^ (1 / p) := by
        rw [tsum_tsum_eq_prod (fun x y => (ENNReal.ofReal |f x - f y| * w x y ^ (1 / p) +
            ENNReal.ofReal |g x - g y| * w x y ^ (1 / p)) ^ p),
          tsum_tsum_eq_prod (fun x y => (ENNReal.ofReal |f x - f y| * w x y ^ (1 / p)) ^ p),
          tsum_tsum_eq_prod (fun x y => (ENNReal.ofReal |g x - g y| * w x y ^ (1 / p)) ^ p)]
        exact tsum_Lp_add_le hp _ _
    _ = _ := by simp_rw [hpow]

section PowGraph

variable {W : Type} [Fintype W] [DecidableEq W] (G' : WeightedGraph W)

theorem sum_transN_univ (k : ℕ) (x : W) : ∑ y, G'.transN k x y = 1 := by
  have h := G'.tsum_transN k x
  rw [tsum_fintype] at h
  exact_mod_cast h

omit [Fintype W] in
theorem m_mul_transN_nnreal (k : ℕ) (x y : W) :
    G'.m x * G'.transN k x y = G'.m y * G'.transN k y x := by
  have h := G'.m_mul_transN k x y
  exact_mod_cast h

/-- The `s`-step graph `c^{(s)}_{xy} = m(x) π_s(x,y)` of a finite weighted graph. -/
def powGraph (s : ℕ) : WeightedGraph W where
  c x y := G'.m x * G'.transN s x y
  symm x y := G'.m_mul_transN_nnreal s x y
  nbr _ := Finset.univ
  c_eq_zero _ _ h := absurd (Finset.mem_univ _) h
  mass_pos x := by
    rw [← Finset.mul_sum, G'.sum_transN_univ s x, mul_one]
    exact G'.m_pos x

theorem powGraph_m (s : ℕ) (x : W) : (G'.powGraph s).m x = G'.m x := by
  show ∑ y ∈ Finset.univ, G'.m x * G'.transN s x y = _
  rw [← Finset.mul_sum, G'.sum_transN_univ s x, mul_one]

theorem powGraph_trans (s : ℕ) (x y : W) : (G'.powGraph s).trans x y = G'.transN s x y := by
  have hx : G'.m x ≠ 0 := (G'.m_pos x).ne'
  simp only [trans, powGraph_m]
  show G'.m x * G'.transN s x y / G'.m x = _
  field_simp

theorem powGraph_transN (s : ℕ) :
    ∀ (k : ℕ) (x y : W), (G'.powGraph s).transN k x y = G'.transN (k * s) x y
  | 0, x, y => by simp [transN]
  | k + 1, x, y => by
    have hck := G'.sum_eq_transN_add s (k * s) x y Finset.univ
      (fun z hz => absurd (Finset.mem_univ z) hz)
    have h : ((G'.powGraph s).transN (k + 1) x y : ℝ) =
        ∑ z, (G'.transN s x z : ℝ) * G'.transN (k * s) z y := by
      show ((∑ z ∈ Finset.univ, (G'.powGraph s).trans x z * (G'.powGraph s).transN k z y : ℝ≥0) : ℝ)
        = _
      push_cast
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [powGraph_trans, powGraph_transN s k z y]
    rw [show (k + 1) * s = s + k * s by ring]
    exact_mod_cast h.trans hck

theorem powGraph_NH (s k : ℕ) (p : ℝ) (g : W → ℝ) :
    (G'.powGraph s).NH p k g = G'.NH p (k * s) g := by
  unfold NH Nfun
  simp_rw [WeightedGraph.heatK_mul_m_mul_m, powGraph_m, powGraph_transN]

end PowGraph

/-- Averages of a nonincreasing sequence are nonincreasing:
`s ∑_{j<r} d_j ≤ r ∑_{j<s} d_j` for `s ≤ r`. -/
theorem avg_antitone_aux (d : ℕ → ℝ) (hd : ∀ j, d (j + 1) ≤ d j) {s r : ℕ} (hsr : s ≤ r) :
    (s : ℝ) * ∑ j ∈ Finset.range r, d j ≤ r * ∑ j ∈ Finset.range s, d j := by
  have hanti : Antitone d := antitone_nat_of_succ_le hd
  induction r, hsr using Nat.le_induction with
  | base => exact le_refl _
  | succ r hsr ih =>
    rw [Finset.sum_range_succ]
    have hsd : (s : ℝ) * d r ≤ ∑ j ∈ Finset.range s, d j := by
      calc (s : ℝ) * d r = ∑ j ∈ Finset.range s, d r := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ j ∈ Finset.range s, d j := Finset.sum_le_sum fun j hj =>
            hanti (by have := Finset.mem_range.mp hj; omega)
    push_cast
    linarith

section QuadForm

variable {W : Type} [Fintype W] [DecidableEq W] (H : WeightedGraph W)

/-- `P^k u(x) = ∑_y π_k(x,y) u(y)` on a finite graph. -/
def Pf (k : ℕ) (u : W → ℝ) (x : W) : ℝ := ∑ y, (H.transN k x y : ℝ) * u y

/-- `⟨u, v⟩ = ∑_x u(x) v(x) m(x)`. -/
def ip (u v : W → ℝ) : ℝ := ∑ x, u x * v x * (H.m x : ℝ)

theorem sum_transN_univ_real (k : ℕ) (x : W) : ∑ y, (H.transN k x y : ℝ) = 1 := by
  have h := H.sum_transN_univ k x
  exact_mod_cast h

theorem Pf_zero (u : W → ℝ) : H.Pf 0 u = u := by
  funext x
  simp only [Pf, transN]
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hy
    simp [Ne.symm hy]
  · intro h
    exact absurd (Finset.mem_univ x) h

theorem Pf_comp (j k : ℕ) (u : W → ℝ) : H.Pf j (H.Pf k u) = H.Pf (j + k) u := by
  funext x
  simp only [Pf, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← H.sum_eq_transN_add j k x y Finset.univ (fun z hz => absurd (Finset.mem_univ z) hz),
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun z _ => by ring

theorem Pf_sub (k : ℕ) (u v : W → ℝ) : H.Pf k (u - v) = H.Pf k u - H.Pf k v := by
  funext x
  simp only [Pf, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

omit [DecidableEq W] in
theorem ip_sub_left (u v w : W → ℝ) : H.ip (u - v) w = H.ip u w - H.ip v w := by
  simp only [ip, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

omit [DecidableEq W] in
theorem ip_sub_right (u v w : W → ℝ) : H.ip u (v - w) = H.ip u v - H.ip u w := by
  simp only [ip, Pi.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]

omit [DecidableEq W] in
theorem ip_self_nonneg (u : W → ℝ) : 0 ≤ H.ip u u :=
  Finset.sum_nonneg fun x _ => mul_nonneg (mul_self_nonneg _) (H.m x).2

/-- Self-adjointness of `P^k` in `ℓ²(m)` (reversibility). -/
theorem ip_Pf_left (k : ℕ) (u v : W → ℝ) : H.ip (H.Pf k u) v = H.ip u (H.Pf k v) := by
  simp only [ip, Pf, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  have h := H.m_mul_transN_real k x y
  linear_combination (u y * v x) * h

theorem sum_t_m_sq_left (k : ℕ) (u : W → ℝ) :
    ∑ x, ∑ y, (H.transN k x y : ℝ) * H.m x * u x ^ 2 = H.ip u u := by
  simp only [ip]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_mul, ← Finset.sum_mul, H.sum_transN_univ_real k x]
  ring

theorem sum_t_m_sq_right (k : ℕ) (u : W → ℝ) :
    ∑ x, ∑ y, (H.transN k x y : ℝ) * H.m x * u y ^ 2 = H.ip u u := by
  rw [Finset.sum_comm]
  simp only [ip]
  refine Finset.sum_congr rfl fun y _ => ?_
  calc ∑ x, (H.transN k x y : ℝ) * H.m x * u y ^ 2
      = ∑ x, (H.transN k y x : ℝ) * H.m y * u y ^ 2 :=
        Finset.sum_congr rfl fun x _ => by
          rw [mul_comm (H.transN k x y : ℝ), H.m_mul_transN_real]
          ring
    _ = u y * u y * H.m y := by
        rw [← Finset.sum_mul, ← Finset.sum_mul, H.sum_transN_univ_real k y]
        ring

theorem sum_t_m_cross (k : ℕ) (u v : W → ℝ) :
    ∑ x, ∑ y, (H.transN k x y : ℝ) * H.m x * (u x * v y) = H.ip (H.Pf k v) u := by
  simp only [ip, Pf]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun y _ => by ring

theorem sum_t_m_add_sq (k : ℕ) (u : W → ℝ) :
    ∑ x, ∑ y, (H.transN k x y : ℝ) * H.m x * (u x + u y) ^ 2 =
      2 * H.ip u u + 2 * H.ip (H.Pf k u) u := by
  have e : ∀ x y, (H.transN k x y : ℝ) * H.m x * (u x + u y) ^ 2 =
      (H.transN k x y : ℝ) * H.m x * u x ^ 2 + (H.transN k x y : ℝ) * H.m x * u y ^ 2 +
        2 * ((H.transN k x y : ℝ) * H.m x * (u x * u y)) := fun x y => by ring
  simp_rw [e, Finset.sum_add_distrib, ← Finset.mul_sum, H.sum_t_m_sq_left, H.sum_t_m_sq_right,
    H.sum_t_m_cross]
  ring

theorem sum_t_m_sub_sq (k : ℕ) (u : W → ℝ) :
    ∑ x, ∑ y, (H.transN k x y : ℝ) * H.m x * (u x - u y) ^ 2 =
      2 * H.ip u u - 2 * H.ip (H.Pf k u) u := by
  have e : ∀ x y, (H.transN k x y : ℝ) * H.m x * (u x - u y) ^ 2 =
      (H.transN k x y : ℝ) * H.m x * u x ^ 2 + (H.transN k x y : ℝ) * H.m x * u y ^ 2 -
        2 * ((H.transN k x y : ℝ) * H.m x * (u x * u y)) := fun x y => by ring
  simp_rw [e, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    H.sum_t_m_sq_left, H.sum_t_m_sq_right, H.sum_t_m_cross]
  ring

/-- `⟨(I + P^k) u, u⟩ ≥ 0`. -/
theorem ip_add_Pf_nonneg (k : ℕ) (u : W → ℝ) : 0 ≤ H.ip u u + H.ip (H.Pf k u) u := by
  have h := H.sum_t_m_add_sq k u
  have hnn : 0 ≤ ∑ x, ∑ y, (H.transN k x y : ℝ) * H.m x * (u x + u y) ^ 2 :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => by positivity
  linarith

theorem ip_Pf_two_mul (i : ℕ) (h : W → ℝ) :
    H.ip (H.Pf (2 * i) h) h = H.ip (H.Pf i h) (H.Pf i h) := by
  rw [two_mul, ← H.Pf_comp, H.ip_Pf_left]

theorem pair_nonneg (i : ℕ) (h : W → ℝ) :
    0 ≤ H.ip (H.Pf (2 * i) h) h + H.ip (H.Pf (2 * i + 1) h) h := by
  have e : H.ip (H.Pf (2 * i + 1) h) h = H.ip (H.Pf 1 (H.Pf i h)) (H.Pf i h) := by
    rw [show 2 * i + 1 = i + (1 + i) by ring, ← H.Pf_comp, H.ip_Pf_left, H.Pf_comp]
  rw [H.ip_Pf_two_mul, e]
  exact H.ip_add_Pf_nonneg 1 (H.Pf i h)

/-- `∑_{j<n} ⟨P^j h, h⟩ ≥ 0` (pairing even and odd powers). -/
theorem sum_ip_Pf_nonneg (h : W → ℝ) (n : ℕ) :
    0 ≤ ∑ j ∈ Finset.range n, H.ip (H.Pf j h) h := by
  have heven : ∀ i, 0 ≤ ∑ j ∈ Finset.range (2 * i), H.ip (H.Pf j h) h := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [show 2 * (i + 1) = 2 * i + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ]
      have := H.pair_nonneg i h
      linarith
  rcases Nat.even_or_odd' n with ⟨i, rfl | rfl⟩
  · exact heven i
  · rw [Finset.sum_range_succ]
    have h1 := H.ip_Pf_two_mul i h
    have h2 := H.ip_self_nonneg (H.Pf i h)
    have h3 := heven i
    linarith

theorem quad_step (g : W → ℝ) (k : ℕ) :
    H.ip (H.Pf k g) g - H.ip (H.Pf (k + 1) g) g ≤ H.ip g g - H.ip (H.Pf 1 g) g := by
  obtain ⟨h, hh⟩ : ∃ h : W → ℝ, h = g - H.Pf 1 g := ⟨_, rfl⟩
  have hterm : ∀ j, H.ip (H.Pf j h) h = H.ip (H.Pf j h) g - H.ip (H.Pf (j + 1) h) g := by
    intro j
    calc H.ip (H.Pf j h) h = H.ip (H.Pf j h) (g - H.Pf 1 g) := by rw [← hh]
      _ = H.ip (H.Pf j h) g - H.ip (H.Pf j h) (H.Pf 1 g) := H.ip_sub_right _ _ _
      _ = H.ip (H.Pf j h) g - H.ip (H.Pf (j + 1) h) g := by
          rw [← H.ip_Pf_left, H.Pf_comp, add_comm 1 j]
  have htel : ∑ j ∈ Finset.range k, H.ip (H.Pf j h) h =
      H.ip (H.Pf 0 h) g - H.ip (H.Pf k h) g := by
    rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_range_sub']
  have hnn := H.sum_ip_Pf_nonneg h k
  rw [htel, H.Pf_zero, hh, H.Pf_sub, H.ip_sub_left, H.ip_sub_left, H.Pf_comp k 1] at hnn
  linarith

theorem quad_main (g : W → ℝ) (n : ℕ) :
    H.ip g g - H.ip (H.Pf n g) g ≤ n * (H.ip g g - H.ip (H.Pf 1 g) g) := by
  have htel : H.ip g g - H.ip (H.Pf n g) g =
      ∑ k ∈ Finset.range n, (H.ip (H.Pf k g) g - H.ip (H.Pf (k + 1) g) g) := by
    rw [Finset.sum_range_sub', H.Pf_zero]
  rw [htel]
  calc _ ≤ ∑ k ∈ Finset.range n, (H.ip g g - H.ip (H.Pf 1 g) g) :=
        Finset.sum_le_sum fun k _ => H.quad_step g k
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem NH_two_sq (k : ℕ) (g : W → ℝ) :
    H.NH 2 k g ^ (2 : ℝ) =
      ENNReal.ofReal (∑ x, ∑ y, (H.transN k x y : ℝ) * H.m x * (g x - g y) ^ 2) := by
  rw [H.NH_rpow_eq (by norm_num : (0 : ℝ) < 2)]
  simp_rw [WeightedGraph.heatK_mul_m_mul_m, tsum_fintype]
  rw [ENNReal.ofReal_sum_of_nonneg (fun x _ => Finset.sum_nonneg fun y _ => by positivity)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun y _ => by positivity)]
  refine Finset.sum_congr rfl fun y _ => ?_
  have e1 : ENNReal.ofReal |g x - g y| ^ (2 : ℝ) = ENNReal.ofReal ((g x - g y) ^ 2) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num), Real.rpow_two, sq_abs]
  rw [e1, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]
  ring

/-- `𝒩_{2,n}² ≤ n 𝒩_{2,1}²` on a finite graph. -/
theorem NH_two_sq_le (n : ℕ) (g : W → ℝ) : H.NH 2 n g ^ (2 : ℝ) ≤ n * H.NH 2 1 g ^ (2 : ℝ) := by
  rw [H.NH_two_sq, H.NH_two_sq, H.sum_t_m_sub_sq, H.sum_t_m_sub_sq, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
  apply ENNReal.ofReal_le_ofReal
  have := H.quad_main g n
  linarith

end QuadForm
end Kernels
end WeightedGraph
end WeakMono
