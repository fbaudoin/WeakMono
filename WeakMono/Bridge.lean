import WeakMono.Basic
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Bridge operators on the full weighted spaces

The joint path weight has the one-step and the (n)-step pair weights as
its two marginals. This permits absolute rearrangement without a support
assumption on either input.
-/

open Filter
open scoped Classical BigOperators NNReal ENNReal Topology

noncomputable section

namespace WeakMono.WeightedGraph

variable {V : Type} [DecidableEq V] (G : WeightedGraph V)

/-- The atomic weight of a pair for the time-(j) kernel. -/
def pairWeight (j : ℕ) (u : V × V) : ℝ≥0∞ :=
  (G.m u.1 : ℝ≥0∞) * G.transN j u.1 u.2

theorem pairWeight_eq (j : ℕ) (u : V × V) :
    G.pairWeight j u = ENNReal.ofReal (G.nu j u.1 u.2) := by
  rw [pairWeight, G.nu_eq, mul_comm, ENNReal.ofReal_mul (by positivity)]
  simp

/-- Weight of the two outer endpoints and the pair of consecutive vertices
at an intermediate reference step. -/
def bridgeWeight (i s j : ℕ) (u a : V × V) : ℝ≥0∞ :=
  G.pairWeight s u * ((G.transN i u.1 a.1 : ℝ≥0∞) * G.transN j u.2 a.2)

theorem tsum_bridgeWeight_endpoint (i s j : ℕ) (u : V × V) :
    ∑' a, G.bridgeWeight i s j u a = G.pairWeight s u := by
  unfold bridgeWeight
  rw [ENNReal.tsum_mul_left, tsum_prod']
  simp_rw [ENNReal.tsum_mul_left, G.tsum_transN, mul_one]
  rw [G.tsum_transN, mul_one]

theorem tsum_bridgeWeight_middle (i s j : ℕ) (a : V × V) :
    ∑' u, G.bridgeWeight i s j u a = G.pairWeight (i+s+j) a := by
  have he (u v : V) :
      G.bridgeWeight i s j (u,v) a =
        (G.m a.1 : ℝ≥0∞) * ((G.transN i a.1 u : ℝ≥0∞) *
          ((G.transN s u v : ℝ≥0∞) * G.transN j v a.2)) := by
    unfold bridgeWeight pairWeight
    calc
      _ = ((G.m u : ℝ≥0∞) * G.transN i u a.1) *
          ((G.transN s u v : ℝ≥0∞) * G.transN j v a.2) := by ac_rfl
      _ = _ := by rw [G.m_mul_transN, mul_assoc]
  rw [tsum_prod']
  simp_rw [he, ENNReal.tsum_mul_left, ← G.transN_add]
  rw [← Nat.add_assoc]
  rfl

/-- The (p)-th power of the unscaled heat seminorm is the weighted
sum of the pair differences. -/
theorem tsum_pairDifference {p : ℝ} (hp : 0<p) (j : ℕ) (f : V → ℝ) :
    ∑' u : V × V, G.pairWeight j u * ENNReal.ofReal |f u.1-f u.2| ^ p =
      G.NH p j f ^ p := by
  rw [NH, Nfun, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one, tsum_prod']
  refine tsum_congr fun u => tsum_congr fun v => ?_
  rw [pairWeight, ← G.heatKernel_mul_m, ENNReal.coe_mul]
  simp only [heatK]
  ac_rfl

private theorem mul_le_rpow_add {p q : ℝ} (hpq : p.HolderConjugate q) (a b : ℝ≥0∞) :
    a*b≤a^p+b^q := by
  refine (ENNReal.young_inequality a b hpq).trans (add_le_add ?_ ?_)
  · have hp : (1:ℝ≥0∞)≤ENNReal.ofReal p := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.holderConjugate_iff.mp hpq).1.le
    rw [div_eq_mul_inv]
    exact mul_le_of_le_one_right' (show (ENNReal.ofReal p)⁻¹≤1 by simpa only [inv_one] using ENNReal.inv_le_inv.mpr hp)
  · have hq : (1:ℝ≥0∞)≤ENNReal.ofReal q := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.holderConjugate_iff.mp hpq.symm).1.le
    rw [div_eq_mul_inv]
    exact mul_le_of_le_one_right' (show (ENNReal.ofReal q)⁻¹≤1 by simpa only [inv_one] using ENNReal.inv_le_inv.mpr hq)

private theorem pairProduct_finite (j : ℕ) {p : ℝ} (hp : 1≤p) (H : V → V → ℝ)
    (hH : (p=1 ∧ ∃ M : ℝ≥0∞, M≠⊤ ∧ ∀ a : V × V, G.pairWeight j a≠0 →
        ENNReal.ofReal |H a.1 a.2|≤M) ∨
      ∃ q : ℝ, p.HolderConjugate q ∧
        (∑' a : V × V, G.pairWeight j a * ENNReal.ofReal |H a.1 a.2|^q)≠⊤)
    (f : V → ℝ) (hf : MemEllp G.m p f) :
    (∑' a : V × V, G.pairWeight j a *
      (ENNReal.ofReal |f a.1-f a.2| * ENNReal.ofReal |H a.1 a.2|))≠⊤ := by
  have hp0 : 0<p := by linarith
  have hD (t : ℕ) : (∑' a : V × V, G.pairWeight t a * ENNReal.ofReal |f a.1-f a.2|^p)≠⊤ := by
    rw [G.tsum_pairDifference hp0]
    exact ENNReal.rpow_ne_top_of_nonneg hp0.le
      (ne_top_of_le_ne_top (ENNReal.mul_ne_top (by norm_num) hf.ne) (G.NH_le_two_ellpNorm hp t f))
  rcases hH with ⟨rfl,M,hM,hH⟩ | ⟨q,hpq,hH⟩
  · have hBound (a : V × V) : G.pairWeight j a *
        (ENNReal.ofReal |f a.1-f a.2| * ENNReal.ofReal |H a.1 a.2|) ≤
          (G.pairWeight j a * ENNReal.ofReal |f a.1-f a.2|^((1:ℝ)))*M := by
      by_cases hw : G.pairWeight j a=0
      · simp [hw]
      · rw [ENNReal.rpow_one, mul_assoc]
        exact mul_le_mul_right (mul_le_mul_right (hH a hw) _) _
    apply ne_top_of_le_ne_top _ (tsum_le_tsum hBound)
    rw [ENNReal.tsum_mul_right]
    exact ENNReal.mul_ne_top (hD j) hM
  · have hBound (a : V × V) : G.pairWeight j a *
        (ENNReal.ofReal |f a.1-f a.2| * ENNReal.ofReal |H a.1 a.2|) ≤
          (G.pairWeight j a * ENNReal.ofReal |f a.1-f a.2|^p) +
            (G.pairWeight j a * ENNReal.ofReal |H a.1 a.2|^q) := by
      rw [← mul_add]
      exact mul_le_mul_right (mul_le_rpow_add hpq _ _) _
    apply ne_top_of_le_ne_top _ (tsum_le_tsum hBound)
    rw [tsum_add]
    exact ENNReal.add_ne_top.mpr ⟨hD j,hH⟩

private theorem bridgeProduct_finite (i s j : ℕ) {p : ℝ} (hp : 1≤p) (H : V → V → ℝ)
    (hH : (p=1 ∧ ∃ M : ℝ≥0∞, M≠⊤ ∧ ∀ a : V × V, G.pairWeight (i+s+j) a≠0 →
        ENNReal.ofReal |H a.1 a.2|≤M) ∨
      ∃ q : ℝ, p.HolderConjugate q ∧
        (∑' a : V × V, G.pairWeight (i+s+j) a * ENNReal.ofReal |H a.1 a.2|^q)≠⊤)
    (f : V → ℝ) (hf : MemEllp G.m p f) :
    (∑' u : V × V, ∑' a : V × V, G.bridgeWeight i s j u a *
      (ENNReal.ofReal |f u.1-f u.2| * ENNReal.ofReal |H a.1 a.2|))≠⊤ := by
  let D (u : V × V) := ENNReal.ofReal |f u.1-f u.2|
  let J (a : V × V) := ENNReal.ofReal |H a.1 a.2|
  have hp0 : 0<p := by linarith
  have hD : (∑' u : V × V, G.pairWeight s u * D u^p)≠⊤ := by
    rw [G.tsum_pairDifference hp0]
    exact ENNReal.rpow_ne_top_of_nonneg hp0.le
      (ne_top_of_le_ne_top (ENNReal.mul_ne_top (by norm_num) hf.ne) (G.NH_le_two_ellpNorm hp s f))
  have hOut : ∑' u : V × V, ∑' a : V × V, G.bridgeWeight i s j u a * D u^p =
      ∑' u : V × V, G.pairWeight s u * D u^p := by
    simp_rw [ENNReal.tsum_mul_right, G.tsum_bridgeWeight_endpoint]
  have hIn (q : ℝ) :
      ∑' u : V × V, ∑' a : V × V, G.bridgeWeight i s j u a * J a^q =
      ∑' a : V × V, G.pairWeight (i+s+j) a * J a^q := by
    rw [tsum_comm]
    simp_rw [ENNReal.tsum_mul_right, G.tsum_bridgeWeight_middle]
  change (∑' u, ∑' a, G.bridgeWeight i s j u a * (D u * J a))≠⊤
  rcases hH with ⟨rfl,M,hM,hH⟩ | ⟨q,hpq,hH⟩
  · have hBound (u a : V × V) : G.bridgeWeight i s j u a * (D u * J a) ≤
        (G.bridgeWeight i s j u a * D u^((1:ℝ)))*M := by
      by_cases hw : G.bridgeWeight i s j u a=0
      · simp [hw]
      · have hpos : G.pairWeight (i+s+j) a≠0 := by
          intro h
          apply hw
          apply le_antisymm _ (zero_le)
          rw [← h, ← G.tsum_bridgeWeight_middle]
          exact le_tsum (fun w => G.bridgeWeight i s j w a) u
        rw [ENNReal.rpow_one, mul_assoc]
        exact mul_le_mul_right (mul_le_mul_right (hH a hpos) _) _
    apply ne_top_of_le_ne_top _ (tsum_le_tsum fun u => tsum_le_tsum (hBound u))
    simp_rw [ENNReal.tsum_mul_right]
    simp_rw [G.tsum_bridgeWeight_endpoint]
    exact ENNReal.mul_ne_top hD hM
  · have hBound (u a : V × V) : G.bridgeWeight i s j u a * (D u * J a) ≤
        G.bridgeWeight i s j u a * D u^p + G.bridgeWeight i s j u a * J a^q := by
      rw [← mul_add]
      exact mul_le_mul_right (mul_le_rpow_add hpq _ _) _
    apply ne_top_of_le_ne_top _ (tsum_le_tsum fun u => tsum_le_tsum (hBound u))
    simp_rw [tsum_add]
    rw [hOut, hIn]
    exact ENNReal.add_ne_top.mpr ⟨hD,hH⟩

/-- The restriction of a pair function to a finite square. -/
def restrictPair (F : Finset V) (H : V → V → ℝ) (a b : V) : ℝ :=
  if a∈F ∧ b∈F then H a b else 0

theorem restrictPair_supported (F : Finset V) (H : V → V → ℝ) (a b : V)
    (h : restrictPair F H a b≠0) : a∈F ∧ b∈F := by
  by_contra hn
  exact h (ite_eq_right hn)

theorem restrictPair_antisymm (F : Finset V) {H : V → V → ℝ}
    (hH : ∀ a b, H b a = -H a b) (a b : V) :
    restrictPair F H b a = -restrictPair F H a b := by
  have h : (b∈F ∧ a∈F) ↔ (a∈F ∧ b∈F) := and_comm
  by_cases hab : a∈F ∧ b∈F
  · rw [restrictPair, restrictPair, ite_eq_left (h.mpr hab), ite_eq_left hab, hH a b]
  · rw [restrictPair, restrictPair, ite_eq_right (fun hs => hab (h.mp hs)), ite_eq_right hab, neg_zero]

theorem abs_restrictPair_le (F : Finset V) (H : V → V → ℝ) (a b : V) :
    |restrictPair F H a b|≤|H a b| := by
  unfold restrictPair
  split_ifs
  · exact le_rfl
  · simpa only [abs_zero] using abs_nonneg (H a b)

theorem bridgeT_restrictPair_eq (n s : ℕ) (H : V → V → ℝ) (v : V × V) {F : Finset V}
    (hu : v.1∈F) (hv : v.2∈F) :
    G.bridgeT n s (restrictPair (G.nbhd (n*s) F) H) v.1 v.2 = G.bridgeT n s H v.1 v.2 := by
  rw [G.bridgeT_eq_sum, G.bridgeT_eq_sum]
  refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun a ha =>
    Finset.sum_congr rfl fun b hb => ?_
  have hki : k*s≤n*s := Nat.mul_le_mul_right _ (Finset.mem_range.mp hk).le
  have hkj : (n-1-k)*s≤n*s := Nat.mul_le_mul_right _ (by omega)
  rw [restrictPair, ite_eq_left ⟨G.mem_nbhd_of_reach hu hki ha,G.mem_nbhd_of_reach hv hkj hb⟩]

private theorem pairIntegral_norm_eq (j : ℕ) (u : V × V) (z : ℝ) :
    ENNReal.ofReal |z*G.nu j u.1 u.2| = G.pairWeight j u * ENNReal.ofReal |z| := by
  have hn : 0≤G.nu j u.1 u.2 := by rw [G.nu_eq]; positivity
  rw [abs_mul, abs_of_nonneg hn, ENNReal.ofReal_mul (abs_nonneg _), G.pairWeight_eq, mul_comm]

private theorem bridge_pair_majorant (n s : ℕ) (H J : V → V → ℝ)
    (hJ : ∀ a b, |J a b|≤|H a b|) (v : V × V) (D : ℝ≥0∞) :
    G.pairWeight s v * (D * ENNReal.ofReal |G.bridgeT n s J v.1 v.2|) ≤
      ∑ k ∈ Finset.range n, ∑' a : V × V, G.bridgeWeight (k*s) s ((n-1-k)*s) v a *
        (D * ENNReal.ofReal |H a.1 a.2|) := by
  rw [G.bridgeT_eq_sum]
  have hAbs :
      |∑ k ∈ Finset.range n, ∑ a ∈ G.reach (k*s) v.1, ∑ b ∈ G.reach ((n-1-k)*s) v.2,
        (G.transN (k*s) v.1 a : ℝ) * G.transN ((n-1-k)*s) v.2 b * J a b| ≤
      ∑ k ∈ Finset.range n, ∑ a ∈ G.reach (k*s) v.1, ∑ b ∈ G.reach ((n-1-k)*s) v.2,
        (G.transN (k*s) v.1 a : ℝ) * G.transN ((n-1-k)*s) v.2 b * |H a b| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
    rw [abs_mul, abs_of_nonneg (by positivity : 0≤(G.transN (k*s) v.1 a : ℝ) *
      G.transN ((n-1-k)*s) v.2 b)]
    exact mul_le_mul_of_nonneg_left (hJ a b) (by positivity)
  refine (mul_le_mul_right (mul_le_mul_right (ENNReal.ofReal_le_ofReal hAbs) D) _).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => by positivity), Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity),
    Finset.mul_sum, Finset.mul_sum, tsum_prod']
  rw [tsum_eq_sum (s := G.reach (k*s) v.1)]
  · refine Finset.sum_le_sum fun a _ => ?_
    rw [tsum_eq_sum (s := G.reach ((n-1-k)*s) v.2)]
    · rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun b _ => le_of_eq ?_
      rw [bridgeWeight, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
      simp only [ENNReal.ofReal_coe_nnreal]
      ac_rfl
    · intro b hb
      simp only [bridgeWeight, G.transN_eq_zero_of_not_mem_reach _ _ _ hb, ENNReal.coe_zero, mul_zero, zero_mul]
  · intro a ha
    simp only [bridgeWeight, G.transN_eq_zero_of_not_mem_reach _ _ _ ha, ENNReal.coe_zero, mul_zero,
      zero_mul, tsum_zero]

/-- Lemma 4.9 for every `ℓ^p` function and every weighted conjugate test
function, with absolute convergence of both pairings. At `p=1` the
boundedness condition is only imposed on atoms of positive weight. -/
theorem bridge_identity_full (n s : ℕ) {p : ℝ} (hp : 1≤p) (f : V → ℝ)
    (hf : MemEllp G.m p f) (H : V → V → ℝ)
    (hH : (p=1 ∧ ∃ M : ℝ≥0∞, M≠⊤ ∧ ∀ a : V × V, G.pairWeight (n*s) a≠0 →
        ENNReal.ofReal |H a.1 a.2|≤M) ∨
      ∃ q : ℝ, p.HolderConjugate q ∧
        (∑' a : V × V, G.pairWeight (n*s) a * ENNReal.ofReal |H a.1 a.2|^q)≠⊤) :
    let L (a : V × V) := (f a.1-f a.2)*H a.1 a.2*G.nu (n*s) a.1 a.2
    let R (u : V × V) := (f u.1-f u.2)*G.bridgeT n s H u.1 u.2*G.nu s u.1 u.2
    Summable (fun a => |L a|) ∧ Summable (fun u => |R u|) ∧ (∑' a,L a) = ∑' u,R u := by
  dsimp only
  let D (u : V × V) := ENNReal.ofReal |f u.1-f u.2|
  let P (u : V × V) := G.pairWeight (n*s) u * (D u * ENNReal.ofReal |H u.1 u.2|)
  let Q (u : V × V) := ∑ k ∈ Finset.range n, ∑' a : V × V,
    G.bridgeWeight (k*s) s ((n-1-k)*s) u a * (D u * ENNReal.ofReal |H a.1 a.2|)
  have hP : (∑' u, P u)≠⊤ := G.pairProduct_finite (n*s) hp H hH f hf
  have hQ : (∑' u, Q u)≠⊤ := by
    dsimp only [Q]
    rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
    apply ENNReal.sum_ne_top.mpr
    intro k hk
    have hTime : k*s+s+(n-1-k)*s=n*s := by
      rw [show k*s+s=(k+1)*s by rw [Nat.add_mul, one_mul], ← Nat.add_mul, show k+1+(n-1-k)=n by
        have := Finset.mem_range.mp hk; omega]
    exact G.bridgeProduct_finite _ _ _ hp H (by rw [hTime]; exact hH) f hf
  have hL (J : V → V → ℝ) (hJ : ∀ a b, |J a b|≤|H a b|) (u : V × V) :
      ENNReal.ofReal |(f u.1-f u.2)*J u.1 u.2*G.nu (n*s) u.1 u.2| ≤ P u := by
    rw [G.pairIntegral_norm_eq, abs_mul, ENNReal.ofReal_mul (abs_nonneg _)]
    exact mul_le_mul_right (mul_le_mul_right (ENNReal.ofReal_le_ofReal (hJ _ _)) _) _
  have hR (J : V → V → ℝ) (hJ : ∀ a b, |J a b|≤|H a b|) (u : V × V) :
      ENNReal.ofReal |(f u.1-f u.2)*G.bridgeT n s J u.1 u.2*G.nu s u.1 u.2| ≤ Q u := by
    rw [G.pairIntegral_norm_eq, abs_mul, ENNReal.ofReal_mul (abs_nonneg _)]
    exact G.bridge_pair_majorant n s H J hJ u (D u)
  have summable_abs_of_bound {A : V × V → ℝ≥0∞} (hA : (∑' u,A u)≠⊤) {g : V × V → ℝ}
      (hg : ∀ u, ENNReal.ofReal |g u|≤A u) : Summable (fun u => |g u|) := by
    have H := ENNReal.summable_toReal (ne_top_of_le_ne_top hA (tsum_le_tsum hg))
    simpa only [ENNReal.toReal_ofReal (abs_nonneg _)] using H
  refine ⟨summable_abs_of_bound hP (hL H fun _ _ => le_rfl),
    summable_abs_of_bound hQ (hR H fun _ _ => le_rfl), ?_⟩
  let L (F : Finset V) (u : V × V) := (f u.1-f u.2)*restrictPair F H u.1 u.2*G.nu (n*s) u.1 u.2
  let R (F : Finset V) (u : V × V) :=
    (f u.1-f u.2)*G.bridgeT n s (restrictPair F H) u.1 u.2*G.nu s u.1 u.2
  have hFin (F : Finset V) : (∑' u,L F u) = ∑' u,R F u := by
    have hl := (summable_abs_of_bound hP (hL _ (abs_restrictPair_le F H))).of_abs
    have hr := (summable_abs_of_bound hQ (hR _ (abs_restrictPair_le F H))).of_abs
    rw [hl.tsum_prod' hl.prod_factor, hr.tsum_prod' hr.prod_factor]
    exact G.bridge_identity_of_supp n s f F _ (restrictPair_supported F H)
  have hl : Tendsto (fun F => ∑' u,L F u) atTop
      (𝓝 (∑' u : V × V,(f u.1-f u.2)*H u.1 u.2*G.nu (n*s) u.1 u.2)) := by
    apply tendsto_tsum_of_dominated_convergence (ENNReal.summable_toReal hP)
    · intro u
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop ({u.1,u.2} : Finset V)] with F hF
      simp [L, restrictPair, hF (by simp : u.1∈({u.1,u.2} : Finset V)),
        hF (by simp : u.2∈({u.1,u.2} : Finset V))]
    · refine Eventually.of_forall fun F u => ?_
      simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal (abs_nonneg _)] using
        ENNReal.toReal_mono (ne_top_of_tsum_ne_top hP u) (hL _ (abs_restrictPair_le F H) u)
  have hr : Tendsto (fun F => ∑' u,R F u) atTop
      (𝓝 (∑' u : V × V,(f u.1-f u.2)*G.bridgeT n s H u.1 u.2*G.nu s u.1 u.2)) := by
    apply tendsto_tsum_of_dominated_convergence (ENNReal.summable_toReal hQ)
    · intro u
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop (G.nbhd (n*s) ({u.1,u.2} : Finset V))] with F hF
      have hb (a b : V) (ha : a∈G.nbhd (n*s) ({u.1,u.2} : Finset V))
          (hb : b∈G.nbhd (n*s) ({u.1,u.2} : Finset V)) : restrictPair F H a b = H a b :=
        ite_eq_left ⟨hF ha,hF hb⟩
      have ht : G.bridgeT n s (restrictPair F H) u.1 u.2 = G.bridgeT n s H u.1 u.2 := by
        rw [G.bridgeT_eq_sum, G.bridgeT_eq_sum]
        refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun a ha =>
          Finset.sum_congr rfl fun b hb' => ?_
        have hka : k*s≤n*s := Nat.mul_le_mul_right _ (Finset.mem_range.mp hk).le
        have hkb : (n-1-k)*s≤n*s := Nat.mul_le_mul_right _ (by omega)
        rw [hb a b (G.mem_nbhd_of_reach (by simp) hka ha) (G.mem_nbhd_of_reach (by simp) hkb hb')]
      simp [R, ht]
    · refine Eventually.of_forall fun F u => ?_
      simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal (abs_nonneg _)] using
        ENNReal.toReal_mono (ne_top_of_tsum_ne_top hQ u) (hR _ (abs_restrictPair_le F H) u)
  exact tendsto_nhds_unique hl (hr.congr fun F => (hFin F).symm)

/-- The weighted pair norm, with its possible infinite value. -/
def pairNorm (w : V × V → ℝ≥0∞) (q : ℝ) (J : V → V → ℝ) : ℝ≥0∞ :=
  (∑' u : V × V, ENNReal.ofReal |J u.1 u.2|^q * w u)^(1/q)

omit [DecidableEq V] in
private theorem ofReal_finsetPairNorm (q : ℝ) (hq : 0<q) (F : Finset V) (w : V × V → ℝ)
    (hw : ∀ u, 0≤w u) (J : V → V → ℝ) :
    ENNReal.ofReal ((∑ a ∈ F, ∑ b ∈ F, |J a b|^q * w (a,b))^(1/q)) =
      (∑ u ∈ F ×ˢ F, ENNReal.ofReal |J u.1 u.2|^q * ENNReal.ofReal (w u))^(1/q) := by
  rw [← ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
      mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hw _)) (by positivity), Finset.sum_product]
  congr 1
  rw [ENNReal.ofReal_sum_of_nonneg (fun a _ => Finset.sum_nonneg fun b _ =>
    mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hw _))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun b _ => mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hw _))]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) _),
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq.le]

private theorem pairNorm_le_of_finite (n s : ℕ) {q : ℝ} (hq : 0<q)
    (w z : V × V → ℝ) (hw : ∀ u, 0≤w u) (hz : ∀ u, 0≤z u)
    {K : ℝ} (hK : 0≤K) (J : V → V → ℝ)
    (h : ∀ F : Finset V, ∀ H : V → V → ℝ, (∀ a b, H b a = -H a b) →
      (∀ a b, H a b≠0 → a∈F ∧ b∈F) →
      let R := G.nbhd (n*s) F
      (∑ a ∈ R, ∑ b ∈ R, |G.bridgeT n s H a b|^q*w (a,b))^(1/q) ≤
        K*(∑ a ∈ F, ∑ b ∈ F, |H a b|^q*z (a,b))^(1/q))
    (hJ : ∀ a b, J b a = -J a b) :
    pairNorm (ENNReal.ofReal ∘ w) q (G.bridgeT n s J)≤
      ENNReal.ofReal K * pairNorm (ENNReal.ofReal ∘ z) q J := by
  let B := ENNReal.ofReal K * pairNorm (ENNReal.ofReal ∘ z) q J
  have hpow (x : ℝ≥0∞) : (x^(1/q))^q=x := by
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hq.ne', ENNReal.rpow_one]
  suffices hh : ∑' u : V × V, ENNReal.ofReal |G.bridgeT n s J u.1 u.2|^q * ENNReal.ofReal (w u)≤B^q by
    have H := ENNReal.rpow_le_rpow hh (by positivity : 0≤1/q)
    rwa [← ENNReal.rpow_mul, mul_one_div_cancel hq.ne', ENNReal.rpow_one] at H
  rw [tsum_eq_iSup_sum]
  apply iSup_le
  intro T
  let S := T.image Prod.fst ∪ T.image Prod.snd
  let F := G.nbhd (n*s) S
  let R := G.nbhd (n*s) F
  let H := restrictPair F J
  have hTS (u : V × V) (hu : u∈T) : u.1∈S ∧ u.2∈S :=
    ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hu),
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ hu)⟩
  have hTR : T⊆R ×ˢ R := fun u hu => by
    obtain ⟨h₁,h₂⟩ := hTS u hu
    exact Finset.mem_product.mpr ⟨G.self_mem_nbhd _ (G.self_mem_nbhd _ h₁),
      G.self_mem_nbhd _ (G.self_mem_nbhd _ h₂)⟩
  have hfin := ENNReal.ofReal_le_ofReal
    (h F H (restrictPair_antisymm F hJ) (restrictPair_supported F J))
  rw [ENNReal.ofReal_mul hK, ofReal_finsetPairNorm q hq R w hw, ofReal_finsetPairNorm q hq F z hz] at hfin
  have hright : (∑ u ∈ F ×ˢ F, ENNReal.ofReal |H u.1 u.2|^q * ENNReal.ofReal (z u))^(1/q) ≤
      pairNorm (ENNReal.ofReal ∘ z) q J := by
    apply ENNReal.rpow_le_rpow _ (by positivity)
    refine (Finset.sum_le_sum fun u _ => ?_).trans (sum_le_tsum (F ×ˢ F))
    exact mul_le_mul_left (ENNReal.rpow_le_rpow
      (ENNReal.ofReal_le_ofReal (abs_restrictPair_le F J u.1 u.2)) hq.le) _
  have hraised := ENNReal.rpow_le_rpow (hfin.trans (mul_le_mul_right hright _)) hq.le
  rw [hpow] at hraised
  refine ((Finset.sum_congr rfl fun u hu => ?_).le.trans
    (Finset.sum_le_sum_of_subset_of_nonneg hTR (fun _ _ _ => zero_le))).trans hraised
  obtain ⟨h₁,h₂⟩ := hTS u hu
  rw [G.bridgeT_restrictPair_eq n s J u h₁ h₂]

/-- Lemma 4.10 on the full weighted space. -/
theorem bridge_L2_full (n s : ℕ) (J : V → V → ℝ) (hJ : ∀ a b, J b a= -J a b) :
    pairNorm (G.pairWeight s) 2 (G.bridgeT n s J)≤
      ENNReal.ofReal (Real.sqrt n)*pairNorm (G.pairWeight (n*s)) 2 J := by
  let w (j : ℕ) (u : V × V) : ℝ := (G.m u.1 : ℝ) * G.transN j u.1 u.2
  have hw (j : ℕ) (u : V × V) : 0≤w j u := by dsimp [w]; positivity
  have he (j : ℕ) : ENNReal.ofReal ∘ w j = G.pairWeight j := by
    funext u
    simp [w, pairWeight, ENNReal.ofReal_mul (by positivity : 0≤(G.m u.1 : ℝ))]
  rw [← he s, ← he (n*s)]
  apply G.pairNorm_le_of_finite n s (by norm_num : (0:ℝ)<2) (w s) (w (n*s)) (hw _) (hw _)
    (Real.sqrt_nonneg _) J _ hJ
  intro F H ha hH R
  have h := G.bridge_L2_s n s F H ha hH
  simp only [Real.rpow_two, sq_abs, w]
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by positivity : 0≤(n:ℝ))]
  apply Real.sqrt_le_sqrt
  simpa only [R, mul_comm, mul_left_comm, mul_assoc] using h

/-- Lemma 4.12 for the full weighted spaces and every finite `q≥2`. -/
theorem bridge_Lq_full {dw κ : ℝ} (hdw : 2≤dw) (hκ0 : 0<κ) (hκ : κ<dw)
    (hBE : G.WeakBE dw κ) :
    ∃ C : ℝ, 0≤C ∧ ∀ n s : ℕ, 1≤n → 1≤s → ∀ (J : V → V → ℝ),
      (∀ a b, J b a = -J a b) → ∀ q : ℝ, 2≤q →
      pairNorm (fun u => ENNReal.ofReal (1 + ((G.dist u.1 u.2 : ℝ)/(s:ℝ)^(1/dw))^κ)^(2-q) *
        G.pairWeight s u) q (G.bridgeT n s J)≤
        ENNReal.ofReal (2*Real.sqrt n^(2/q)*(C*(n:ℝ)^(1-κ/dw))^(1-2/q))*
          pairNorm (G.pairWeight (n*s)) q J := by
  obtain ⟨C,hC,h⟩ := G.bridge_Lq_s hdw hκ0 hκ hBE
  refine ⟨C,hC,fun n s hn hs J hJ q hq => ?_⟩
  let wt (u : V × V) : ℝ := 1 + ((G.dist u.1 u.2 : ℝ)/(s:ℝ)^(1/dw))^κ
  let z (u : V × V) : ℝ := (G.m u.1 : ℝ)*G.transN (n*s) u.1 u.2
  let w (u : V × V) : ℝ := wt u^(2-q)*((G.m u.1 : ℝ)*G.transN s u.1 u.2)
  have hz (u : V × V) : 0≤z u := by dsimp [z]; positivity
  have hw (u : V × V) : 0≤w u := mul_nonneg (Real.rpow_nonneg (by dsimp [wt]; positivity) _) (by positivity)
  have hz' : ENNReal.ofReal ∘ z = G.pairWeight (n*s) := by
    funext u
    simp [z, pairWeight, ENNReal.ofReal_mul (by positivity : 0≤(G.m u.1 : ℝ))]
  have hw' : ∀ u, (ENNReal.ofReal ∘ w) u = ENNReal.ofReal (wt u)^(2-q)*G.pairWeight s u := by
    intro u
    have hp : 0<wt u := by dsimp [wt]; positivity
    change ENNReal.ofReal (wt u^(2-q)*((G.m u.1:ℝ)*G.transN s u.1 u.2))=_
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg hp.le _), ENNReal.ofReal_rpow_of_pos hp,
      ENNReal.ofReal_mul (by positivity : 0≤(G.m u.1:ℝ))]
    simp [pairWeight]
  rw [← hz']
  change pairNorm (fun u => ENNReal.ofReal (wt u)^(2-q)*G.pairWeight s u) q _≤_
  simp_rw [← hw']
  apply G.pairNorm_le_of_finite n s (by linarith : 0<q) w z hw hz (by positivity) J _ hJ
  intro F H ha hsupp
  exact h n s hn hs F H ha hsupp q hq

/-- Changing the test function on zero-weight pairs leaves the bridge
unchanged on all positive-weight output pairs. -/
theorem bridgeT_congr_of_pairWeight_ne_zero (n s : ℕ) {H J : V → V → ℝ}
    (h : ∀ a : V × V, G.pairWeight (n*s) a≠0 → H a.1 a.2=J a.1 a.2)
    (u : V × V) (hu : G.pairWeight s u≠0) :
    G.bridgeT n s H u.1 u.2=G.bridgeT n s J u.1 u.2 := by
  rw [G.bridgeT_eq_sum,G.bridgeT_eq_sum]
  refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b _ => ?_
  by_cases ha : G.transN (k*s) u.1 a=0
  · simp [ha]
  by_cases hb : G.transN ((n-1-k)*s) u.2 b=0
  · simp [hb]
  have hw : G.bridgeWeight (k*s) s ((n-1-k)*s) u (a,b)≠0 := by
    exact mul_ne_zero hu (mul_ne_zero (by exact_mod_cast ha) (by exact_mod_cast hb))
  have htime : k*s+s+(n-1-k)*s=n*s := by
    rw [show k*s+s=(k+1)*s by rw [Nat.add_mul,one_mul],← Nat.add_mul,
      show k+1+(n-1-k)=n by have := Finset.mem_range.mp hk; omega]
  have hab : G.pairWeight (n*s) (a,b)≠0 := by
    intro hz
    have H := le_tsum (fun w => G.bridgeWeight (k*s) s ((n-1-k)*s) w (a,b)) u
    rw [G.tsum_bridgeWeight_middle,htime,hz] at H
    exact hw (le_antisymm H zero_le)
  rw [h (a,b) hab]

/-- Lemma 4.11 with the essential supremum on the input pair space. -/
theorem bridge_Linfty_full {dw κ : ℝ} (hdw : 2≤dw) (hκ0 : 0<κ) (hκ : κ<dw)
    (hBE : G.WeakBE dw κ) :
    ∃ C : ℝ, 0≤C ∧ ∀ n s : ℕ, 1≤n → 1≤s → ∀ (H : V → V → ℝ) (M : ℝ), 0≤M →
      (∀ a b, H b a = -H a b) → (∀ a : V × V, G.pairWeight (n*s) a≠0 → |H a.1 a.2|≤M) →
      ∀ u : V × V, G.pairWeight s u≠0 →
        |G.bridgeT n s H u.1 u.2|≤C*(n:ℝ)^(1-κ/dw)*
          ((1+((G.dist u.1 u.2:ℝ)/(s:ℝ)^(1/dw))^κ)*M) := by
  obtain ⟨C,hC,H⟩ := G.bridgeT_wBE_le hdw hκ0 hκ hBE
  refine ⟨C,hC,fun n s hn hs J M hM hJa hJ u hu => ?_⟩
  let J' (a b : V) := if G.pairWeight (n*s) (a,b)=0 then 0 else J a b
  have he (a b : V) : G.pairWeight (n*s) (b,a)=G.pairWeight (n*s) (a,b) := by
    unfold pairWeight
    exact G.m_mul_transN (n*s) b a
  have hJA (a b : V) : J' b a = -J' a b := by
    by_cases hz : G.pairWeight (n*s) (a,b)=0
    · have h' := (he a b).trans hz
      simp only [J',hz,h',ite_true,neg_zero]
    · have h' : G.pairWeight (n*s) (b,a)≠0 := fun h' => hz ((he a b).symm.trans h')
      simp only [J',hz,h',ite_false,hJa a b]

  have hb (a b : V) : |J' a b|≤M := by
    unfold J'
    split_ifs with h
    · rwa [abs_zero]
    · exact hJ (a,b) h
  have hEq : G.bridgeT n s J u.1 u.2=G.bridgeT n s J' u.1 u.2 :=
    G.bridgeT_congr_of_pairWeight_ne_zero n s
      (fun a ha => (ite_eq_right ha).symm) u hu
  rw [hEq]
  exact H n s hn hs J' M hJA hb u.1 u.2

/-- The contribution from a single split of the path in the bridge. -/
def bridgeTerm (i j : ℕ) (H : V → V → ℝ) (u v : V) : ℝ :=
  ∑ a ∈ G.reach i u, ∑ b ∈ G.reach j v,
    (G.transN i u a:ℝ)*G.transN j v b*H a b

theorem bridgeT_sum_terms (n s : ℕ) (H : V → V → ℝ) (u v : V) :
    G.bridgeT n s H u v=∑ k ∈ Finset.range n,G.bridgeTerm (k*s) ((n-1-k)*s) H u v :=
  G.bridgeT_eq_sum n s H u v

private def bridgeProbability (i j : ℕ) (u a : V × V) : ℝ≥0∞ :=
  (G.transN i u.1 a.1:ℝ≥0∞)*G.transN j u.2 a.2

private theorem tsum_bridgeProbability (i j : ℕ) (u : V × V) :
    ∑' a : V × V,G.bridgeProbability i j u a=1 := by
  rw [tsum_prod']
  simp_rw [bridgeProbability,ENNReal.tsum_mul_left,G.tsum_transN,mul_one]
  rw [G.tsum_transN]

private theorem bridgeTerm_abs_le (i j : ℕ) (H : V → V → ℝ) (u : V × V) :
    ENNReal.ofReal |G.bridgeTerm i j H u.1 u.2| ≤
      ∑' a : V × V,G.bridgeProbability i j u a*ENNReal.ofReal |H a.1 a.2| := by
  have H' :
      |G.bridgeTerm i j H u.1 u.2| ≤ ∑ a ∈ G.reach i u.1, ∑ b ∈ G.reach j u.2,
        (G.transN i u.1 a:ℝ)*G.transN j u.2 b*|H a b| := by
    unfold bridgeTerm
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
    rw [abs_mul,abs_of_nonneg (by positivity : 0≤(G.transN i u.1 a:ℝ)*G.transN j u.2 b)]
  refine (ENNReal.ofReal_le_ofReal H').trans ?_
  rw [tsum_prod',ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity),
    tsum_eq_sum (s := G.reach i u.1)]
  · refine Finset.sum_le_sum fun a _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),tsum_eq_sum (s := G.reach j u.2)]
    · refine Finset.sum_le_sum fun b _ => le_of_eq ?_
      rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity)]
      simp [bridgeProbability]
    · intro b hb
      simp [bridgeProbability,G.transN_eq_zero_of_not_mem_reach _ _ _ hb]
  · intro a ha
    simp [bridgeProbability,G.transN_eq_zero_of_not_mem_reach _ _ _ ha]

/-- Every split is a contraction for the essential supremum on the pair space. -/
theorem bridgeTerm_Linfty_le (i s j : ℕ) (H : V → V → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hH : ∀ a : V × V, G.pairWeight (i+s+j) a ≠ 0 → |H a.1 a.2| ≤ M)
    (u : V × V) (hu : G.pairWeight s u ≠ 0) :
    |G.bridgeTerm i j H u.1 u.2| ≤ M := by
  apply (ENNReal.ofReal_le_ofReal_iff hM).mp
  refine (G.bridgeTerm_abs_le i j H u).trans ?_
  calc
    _ ≤ ∑' a : V × V, G.bridgeProbability i j u a * ENNReal.ofReal M := by
      refine tsum_le_tsum fun a => ?_
      by_cases ha : G.bridgeProbability i j u a = 0
      · simp [ha]
      refine mul_le_mul_right (ENNReal.ofReal_le_ofReal (hH a ?_)) _
      intro hz
      have h := le_tsum (fun w => G.bridgeWeight i s j w a) u
      rw [G.tsum_bridgeWeight_middle,hz,show G.bridgeWeight i s j u a =
        G.pairWeight s u * G.bridgeProbability i j u a by rfl] at h
      exact (mul_ne_zero hu ha) (le_antisymm h zero_le)
    _ = _ := by rw [ENNReal.tsum_mul_right,G.tsum_bridgeProbability,one_mul]

/-- The bridge has essential-supremum operator norm at most `n`. -/
theorem bridge_Linfty_contraction (n s : ℕ) (H : V → V → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hH : ∀ a : V × V, G.pairWeight (n*s) a ≠ 0 → |H a.1 a.2| ≤ M)
    (u : V × V) (hu : G.pairWeight s u ≠ 0) :
    |G.bridgeT n s H u.1 u.2| ≤ (n : ℝ) * M := by
  rw [G.bridgeT_sum_terms]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _k ∈ Finset.range n, M := by
      refine Finset.sum_le_sum fun k hk => G.bridgeTerm_Linfty_le _ _ _ H M hM ?_ u hu
      have htime : k*s+s+(n-1-k)*s=n*s := by
        rw [show k*s+s=(k+1)*s by rw [Nat.add_mul,one_mul],← Nat.add_mul,
          show k+1+(n-1-k)=n by have := Finset.mem_range.mp hk; omega]
      simpa only [htime] using hH
    _ = _ := by simp

/-- Every single-split bridge is a contraction on weighted `L^q`. -/
theorem bridgeTerm_pairNorm_le (i s j : ℕ) {q : ℝ} (hq : 1≤q) (H : V → V → ℝ) :
    pairNorm (G.pairWeight s) q (G.bridgeTerm i j H)≤pairNorm (G.pairWeight (i+s+j)) q H := by
  have hq0 : 0<q := by linarith
  apply ENNReal.rpow_le_rpow _ (by positivity)
  have he (u : V × V) : ENNReal.ofReal |G.bridgeTerm i j H u.1 u.2|^q ≤
      ∑' a : V × V,G.bridgeProbability i j u a*ENNReal.ofReal |H a.1 a.2|^q :=
    (ENNReal.rpow_le_rpow (G.bridgeTerm_abs_le i j H u) hq0.le).trans
      (jensen_tsum _ _ (G.tsum_bridgeProbability i j u).le hq)
  calc
    _ ≤ ∑' u : V × V, G.pairWeight s u *
        ∑' a : V × V,G.bridgeProbability i j u a*ENNReal.ofReal |H a.1 a.2|^q :=
      tsum_le_tsum fun u => (mul_comm _ _).le.trans (mul_le_mul_right (he u) _)
    _ = _ := by
      have h (u a : V × V) :
          G.pairWeight s u*(G.bridgeProbability i j u a*ENNReal.ofReal |H a.1 a.2|^q) =
            G.bridgeWeight i s j u a*ENNReal.ofReal |H a.1 a.2|^q := by
        unfold bridgeProbability bridgeWeight
        ac_rfl
      simp_rw [← ENNReal.tsum_mul_left,h]
      rw [tsum_comm]
      simp_rw [ENNReal.tsum_mul_right,G.tsum_bridgeWeight_middle]
      exact tsum_congr fun a => mul_comm _ _

omit [DecidableEq V] in
private theorem pairNorm_add_le (w : V × V → ℝ≥0∞) {q : ℝ} (hq : 1≤q) (H J : V → V → ℝ) :
    pairNorm w q (fun a b => H a b+J a b)≤pairNorm w q H+pairNorm w q J := by
  simp only [pairNorm,tsum_prod']
  exact wsum2_Lp_le hq (fun a b => w (a,b)) (fun a b => H a b+J a b) H J (fun _ _ => abs_add_le _ _)

/-- The unweighted-in-distance bridge norm bound, without any regularity
hypothesis or antisymmetry restriction. -/
theorem bridge_pairNorm_le (n s : ℕ) {q : ℝ} (hq : 1≤q) (H : V → V → ℝ) :
    pairNorm (G.pairWeight s) q (G.bridgeT n s H)≤
      (n:ℝ≥0∞)*pairNorm (G.pairWeight (n*s)) q H := by
  let W := G.pairWeight s
  let J (k : ℕ) := G.bridgeTerm (k*s) ((n-1-k)*s) H
  have hT (k : ℕ) (hk : k∈Finset.range n) :
      pairNorm W q (J k)≤pairNorm (G.pairWeight (n*s)) q H := by
    have H' := G.bridgeTerm_pairNorm_le (k*s) s ((n-1-k)*s) hq H
    rwa [show k*s+s+(n-1-k)*s=n*s by
      rw [show k*s+s=(k+1)*s by rw [Nat.add_mul,one_mul],← Nat.add_mul,
        show k+1+(n-1-k)=n by have := Finset.mem_range.mp hk; omega]] at H'
  have hSum (F : Finset ℕ) :
      pairNorm W q (fun u v => ∑ k ∈ F,J k u v) ≤ ∑ k ∈ F,pairNorm W q (J k) := by
    induction F using Finset.induction_on with
    | empty => simp [pairNorm,show 0<q by linarith]
    | insert k F hk ih =>
      simp_rw [Finset.sum_insert hk]
      exact (pairNorm_add_le W hq _ _).trans (add_le_add_right ih _)
  have ht : G.bridgeT n s H=fun u v => ∑ k ∈ Finset.range n,J k u v :=
    funext fun u => funext fun v => G.bridgeT_sum_terms n s H u v
  rw [ht]
  exact (hSum (Finset.range n)).trans ((Finset.sum_le_sum hT).trans_eq (by simp [nsmul_eq_mul]))

/-- Swapping the two variables commutes with the bridge. -/
theorem bridge_swap (n s : ℕ) (H : V → V → ℝ) (u v : V) :
    G.bridgeT n s (fun a b => H b a) u v=G.bridgeT n s H v u := by
  simp only [G.bridgeT_sum_terms]
  rw [← Finset.sum_range_reflect (fun k => G.bridgeTerm (k*s) ((n-1-k)*s) H v u)]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [show n-1-(n-1-k)=k by have := Finset.mem_range.mp hk; omega]
  unfold bridgeTerm
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ac_rfl

theorem bridge_antisymm (n s : ℕ) (H : V → V → ℝ) (hH : ∀ a b, H b a = -H a b) (u v : V) :
    G.bridgeT n s H v u = -G.bridgeT n s H u v := by
  rw [← G.bridge_swap n s H u v]
  have he : (fun a b => H b a) = fun a b => (-1:ℝ)*H a b :=
    funext fun a => funext fun b => (hH a b).trans (neg_one_mul _).symm
  rw [he,G.bridgeT_smul,neg_one_mul]

end WeakMono.WeightedGraph
