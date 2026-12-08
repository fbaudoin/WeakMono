import WeakMono.HeatFromResistance

/-!
# Chaining near-diagonal lower bounds

The even-time kernel is convolved along a geodesic. Intermediate ball
volumes cancel the on-diagonal factors at each step.
-/

open scoped BigOperators NNReal ENNReal

namespace WeakMono.WeightedGraph

variable {V : Type} [DecidableEq V] (G : WeightedGraph V)

/-- A chain of near-diagonal bounds gives a lower bound with one geometric
factor per intermediate ball. -/
theorem heatKernel_lower_chain_even (hconn : G.Connected) {df β c₀ ρ cV : ℝ}
    (hdf : 0 < df) (hβ : 0 < β) (hc₀ : 0 < c₀) (hρ : 0 < ρ) (hcV : 0 < cV)
    (hVol : ∀ x (r : ℝ), 1 ≤ r → cV*r^df ≤ G.VB ⌊r⌋₊ x)
    (hker : ∀ (n : ℕ), 1 ≤ n → ∀ x y, (G.dist x y : ℝ) ≤ ρ*(n : ℝ)^(1/β) →
        c₀*(n : ℝ)^(-df/β) ≤ (G.heatKernel (n+n) x y : ℝ))
    {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ c₀*cV*(ρ/4)^df) {m s j : ℕ}
    (hs : 1 ≤ s) (hj : 1 ≤ j) (hjs : j*s ≤ m) (hr : 1 ≤ (ρ/4)*(s : ℝ)^(1/β))
    (z : ℕ → V) (hz : ∀ i < j, (G.dist (z i) (z (i+1)) : ℝ) ≤ (ρ/2)*(s : ℝ)^(1/β)) :
    c₀*(m : ℝ)^(-df/β)*q^(j-1) ≤ (G.heatKernel (m+m) (z 0) (z j) : ℝ) := by
  let r := (ρ/4)*(s : ℝ)^(1/β)
  let D := fun i : ℕ => G.ballF ⌊r⌋₊ (z i)
  let t := m-(j-1)*s
  let K := c₀*(m : ℝ)^(-df/β)
  have hs' : 0 < (s : ℝ) := by exact_mod_cast hs
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have ht : s ≤ t := by
    have h₁ : (j-1)*s+s = j*s := by rw [← Nat.succ_mul,show (j-1).succ=j by omega]
    dsimp [t]
    omega
  have htm : (j-1)*s+t = m := by dsimp [t]; omega
  have hprofile : r^df = (ρ/4)^df*(s : ℝ)^(df/β) := by
    dsimp only [r]
    rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_mul hs'.le]
    congr 2
    ring
  have hqVol (i : ℕ) : q ≤ (c₀*(s : ℝ)^(-df/β))*G.VB ⌊r⌋₊ (z i) := by
    have he : c₀*cV*(ρ/4)^df = (c₀*(s : ℝ)^(-df/β))*(cV*r^df) := by
      rw [hprofile, show -df/β = -(df/β) by ring,Real.rpow_neg hs'.le]
      have hn : (s : ℝ)^(df/β) ≠ 0 := by positivity
      field_simp [hn]
    exact hq'.trans (he.le.trans (mul_le_mul_of_nonneg_left (hVol (z i) r hr) (by positivity)))
  have hd (i : ℕ) {u : V} (hu : u ∈ D i) : (G.dist (z i) u : ℝ) ≤ r := by
    have hh : (G.dist (z i) u : ℝ) ≤ (⌊r⌋₊ : ℝ) := by exact_mod_cast (G.mem_ballF hconn).mp hu
    exact hh.trans (Nat.floor_le (by positivity))
  have hlocal (i : ℕ) (hi : i < j) {u w : V} (hu : u ∈ D i) (hw : w ∈ D (i+1)) :
      (G.dist u w : ℝ) ≤ ρ*(s : ℝ)^(1/β) := by
    have h₁ : (G.dist u w : ℝ) ≤ G.dist u (z i)+G.dist (z i) w := by
      exact_mod_cast G.dist_triangle hconn u (z i) w
    have h₂ : (G.dist (z i) w : ℝ) ≤ G.dist (z i) (z (i+1))+G.dist (z (i+1)) w := by
      exact_mod_cast G.dist_triangle hconn (z i) (z (i+1)) w
    rw [G.dist_comm' u (z i)] at h₁
    have hu' := hd i hu
    have hw' := hd (i+1) hw
    dsimp only [r] at hu' hw'
    linarith [hz i hi]
  have hstep (i : ℕ) (hi : i+1 ≤ j) (u : V) (hu : u ∈ D (j-(i+1))) :
      K*q^i ≤ (G.heatKernel ((i*s+t)+(i*s+t)) u (z j) : ℝ) := by
    induction i generalizing u with
    | zero =>
      have hlast : j-1+1=j := by omega
      have hY : z j ∈ D (j-1+1) := by
        rw [hlast]
        exact (G.mem_ballF hconn).mpr (by simp [G.dist_self'])
      have hdist := hlocal (j-1) (by omega) hu hY
      have ht' : (s : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
      have hdist' := hdist.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg s) ht' (by positivity : 0 ≤ 1/β)) hρ.le)
      have hh := hker t (hs.trans ht) u (z j) hdist'
      simp only [zero_mul,zero_add,pow_zero,mul_one]
      refine (mul_le_mul_of_nonneg_left ?_ hc₀.le).trans hh
      simp only [neg_div]
      exact Real.rpow_le_rpow_of_nonpos (by exact_mod_cast (show 0 < t by omega))
        (by exact_mod_cast (Nat.sub_le m ((j-1)*s))) (neg_nonpos.mpr (by positivity))
    | succ i ih =>
      let k := j-(i+2)
      have hk : k+1 = j-(i+1) := by dsimp [k]; omega
      let S := G.reach (s+s) u ∪ D (k+1)
      have hsplit : ((i+1)*s+t)+((i+1)*s+t) = (s+s)+((i*s+t)+(i*s+t)) := by
        rw [Nat.add_mul,one_mul]
        omega
      rw [hsplit,G.heatKernel_add_of_superset (s+s) ((i*s+t)+(i*s+t)) u (z j) S Finset.subset_union_left]
      have hbound (w : V) (hw : w ∈ D (k+1)) :
          (c₀*(s : ℝ)^(-df/β))*(K*q^i)*(G.m w : ℝ) ≤
            (G.heatKernel (s+s) u w : ℝ)*(G.heatKernel ((i*s+t)+(i*s+t)) (z j) w : ℝ)*(G.m w : ℝ) := by
        rw [G.heatKernel_symm _ (z j) w]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul (hker s hs u w (hlocal k (by dsimp [k]; omega) hu hw))
          (ih (by omega) w (hk ▸ hw)) (by positivity) (by positivity)
      calc
        _ = K*q^i*q := by rw [pow_succ,← mul_assoc]
        _ ≤ K*q^i*((c₀*(s : ℝ)^(-df/β))*G.VB ⌊r⌋₊ (z (k+1))) :=
          mul_le_mul_of_nonneg_left (hqVol (k+1)) (by positivity)
        _ = ∑ w ∈ D (k+1), (c₀*(s : ℝ)^(-df/β))*(K*q^i)*(G.m w : ℝ) := by
          rw [VB,Finset.mul_sum,Finset.mul_sum]
          exact Finset.sum_congr rfl fun w _ => by ring
        _ ≤ ∑ w ∈ D (k+1), (G.heatKernel (s+s) u w : ℝ)*
            (G.heatKernel ((i*s+t)+(i*s+t)) (z j) w : ℝ)*(G.m w : ℝ) :=
          Finset.sum_le_sum fun w hw => hbound w hw
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right (by intros; positivity)
  have h0 : z 0 ∈ D (j-(j-1+1)) := by
    rw [show j-(j-1+1)=0 by omega]
    exact (G.mem_ballF hconn).mpr (by simp [G.dist_self'])
  simpa only [htm] using hstep (j-1) (by omega) (z 0) h0

private theorem trans_step_lower (hconn : G.Connected) {η : ℝ≥0}
    (hη' : 0 < η) (hSelf : ∀ x, η ≤ G.trans x x) (hEdge : ∀ x y, G.toSimpleGraph.Adj x y → η ≤ G.trans x y) :
    ∀ n : ℕ, ∀ x y, G.dist x y ≤ n → η^n ≤ G.transN n x y := by
  intro n
  induction n with
  | zero =>
    intro x y h
    have e : x = y := hconn.dist_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
    subst y
    simp [transN]
  | succ n ih =>
    intro x y h
    have hstep : ∃ w ∈ G.nbr x, η ≤ G.trans x w ∧ G.dist w y ≤ n := by
      by_cases hxy : x = y
      · have hx : x ∈ G.nbr x := by
          by_contra hn
          have hc := G.c_eq_zero x x hn
          exact (ne_of_gt (hη'.trans_le (hSelf x))) (by simp [trans,hc])
        refine ⟨x,hx,hSelf x,?_⟩
        simp [hxy,G.dist_self']
      · obtain ⟨p,hp⟩ := hconn.exists_walk_length_eq_dist x y
        change p.length = G.dist x y at hp
        have hp' : 0 < p.length := by
          rw [hp]
          exact Nat.pos_of_ne_zero (fun e => hxy (hconn.dist_eq_zero_iff.mp e))
        let w := p.getVert 1
        have hw : G.toSimpleGraph.Adj x w := by
          have hh := p.adj_getVert_succ (by omega : 0 < p.length)
          simpa only [SimpleGraph.Walk.getVert_zero,zero_add] using hh
        have hdist := G.geodesic_dist_getVert hconn p hp (a := 1) (b := p.length) hp' le_rfl
        rw [SimpleGraph.Walk.getVert_length] at hdist
        have hnbr : w ∈ G.nbr x := by by_contra hw'; exact hw.2 (G.c_eq_zero x w hw')
        exact ⟨w,hnbr,hEdge x w hw,by dsimp [w]; omega⟩
    obtain ⟨w,hw,hη,hy⟩ := hstep
    change η^(n+1) ≤ ∑ z ∈ G.nbr x, G.trans x z * G.transN n z y
    rw [pow_succ']
    exact (mul_le_mul' hη (ih w y hy)).trans
      (Finset.single_le_sum (f := fun z => G.trans x z * G.transN n z y) (fun z _ => by positivity) hw)

end WeakMono.WeightedGraph

namespace WeakMono.WeightedGraph

variable {V : Type} [DecidableEq V] (G : WeightedGraph V)

private theorem profile_ratio {β d m j : ℝ} (hβ : 1 < β) (hd : 0 ≤ d) (hm : 0 < m) (hj : 0 < j) :
    ((d/j)/((m/j)^(1/β)))^(β/(β-1)) = (d/m^(1/β))^(β/(β-1))/j := by
  have hbase : (d/j)/((m/j)^(1/β)) = (d/m^(1/β))/j^(1-1/β) := by
    rw [Real.div_rpow hm.le hj.le,Real.rpow_sub hj,Real.rpow_one]
    field_simp [show m^(1/β) ≠ 0 by positivity,show j^(1/β) ≠ 0 by positivity]
  rw [hbase,Real.div_rpow (by positivity) (by positivity),← Real.rpow_mul hj.le,
    show (1-1/β)*(β/(β-1))=1 by field_simp,Real.rpow_one]

private theorem profile_eq {β d m : ℝ} (hβ : 1 < β) (hd : 0 ≤ d) (hm : 0 < m) :
    (d/m^(1/β))^(β/(β-1)) = d^(β/(β-1))/m^(1/(β-1)) := by
  rw [Real.div_rpow hd (by positivity),← Real.rpow_mul hm.le,
    show 1/β*(β/(β-1))=1/(β-1) by field_simp]

set_option maxHeartbeats 700000 in
/-- Chaining and the controlled edge probabilities give the full lower
profile at even times. -/
theorem subGaussian_lower_even_of_nearDiagonal (hconn : G.Connected) {ε ε₀ : ℝ≥0}
    (hLB : G.DiagLB ε) (hEdge : G.EdgeLB ε₀) {df β : ℝ} (hdf : 0 < df) (hβ₂ : 2 ≤ β)
    (hVol : G.VolGrowth df) {c₀ ρ : ℝ} (hc₀ : 0 < c₀) (hρ : 0 < ρ)
    (hker : ∀ (n : ℕ), 1 ≤ n → ∀ x y, (G.dist x y : ℝ) ≤ ρ*(n : ℝ)^(1/β) →
        c₀*(n : ℝ)^(-df/β) ≤ (G.heatKernel (n+n) x y : ℝ)) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (m : ℕ), 1 ≤ m → ∀ x y, G.dist x y ≤ m+m →
      c*(m : ℝ)^(-df/β)*Real.exp (-C*((G.dist x y : ℝ)/(m : ℝ)^(1/β))^(β/(β-1))) ≤
        (G.heatKernel (m+m) x y : ℝ) := by
  obtain ⟨cV,CV,hcV,hCV,hvol⟩ := G.VB_growth_real hconn hVol
  have hβ : 1 < β := by linarith
  have hβ₀ : 0 < β := by linarith
  have hβ' : 0 < β-1 := by linarith
  let p := β/(β-1)
  have hp : 0 < p := div_pos hβ₀ hβ'
  let A := (8/ρ)^p
  have hA : 0 < A := by dsimp [A]; positivity
  let q := min (1/2 : ℝ) (c₀*cV*(ρ/4)^df)
  have hq : 0 < q := lt_min (by norm_num) (by positivity)
  have hq₁ : q < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let η : ℝ≥0 := min (min ε ε₀) (1/2)
  have hη : 0 < η := lt_min (lt_min hLB.1 hEdge.1) (by norm_num)
  have hη' : 0 < (η : ℝ) := by exact_mod_cast hη
  have hη₁ : (η : ℝ) < 1 := by
    exact_mod_cast ((min_le_right (min ε ε₀) (1/2)).trans_lt (by norm_num : (1/2 : ℝ≥0) < 1))
  let T := max 1 ⌈(4/ρ)^β⌉₊
  have hT : 1 ≤ T := le_max_left _ _
  have hT' : 0 < (T : ℝ) := by exact_mod_cast hT
  let M := (T : ℝ)*(A+1)
  have hM : 0 < M := by dsimp [M]; positivity
  let B := max M (M^p)
  have hB : 0 < B := hM.trans_le (le_max_left _ _)
  let C := max (-(Real.log q)*A) (2*(-Real.log (η : ℝ))*B)
  have hlogq : 0 < -Real.log q := neg_pos.mpr (Real.log_neg hq hq₁)
  have hlogη : 0 < -Real.log (η : ℝ) := neg_pos.mpr (Real.log_neg hη' hη₁)
  have hC : 0 < C := (mul_pos hlogq hA).trans_le (le_max_left _ _)
  let c := min c₀ (1/CV)
  have hc : 0 < c := lt_min hc₀ (by positivity)
  refine ⟨c,C,hc,hC,fun m hm x y hxy => ?_⟩
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  let d := G.dist x y
  let S := ((d : ℝ)/(m : ℝ)^(1/β))^p
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hExp : Real.exp (-C*S) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  by_cases hd : d = 0
  · have hx : (G.dist x y : ℝ) ≤ ρ*(m : ℝ)^(1/β) := by
      change (d : ℝ) ≤ _
      rw [hd,Nat.cast_zero]
      positivity
    have hh := hker m hm x y hx
    calc
      _ ≤ c*(m : ℝ)^(-df/β)*1 := mul_le_mul_of_nonneg_left hExp (by positivity)
      _ ≤ c₀*(m : ℝ)^(-df/β) := by
        rw [mul_one]
        exact mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
      _ ≤ _ := hh
  have hd' : 0 < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd
  have hS' : 0 < S := by dsimp [S]; positivity
  let j := ⌈A*S⌉₊
  have hj : 1 ≤ j := Nat.ceil_pos.mpr (mul_pos hA hS')
  have hj' : 0 < (j : ℝ) := by exact_mod_cast hj
  have hjL : A*S ≤ (j : ℝ) := Nat.le_ceil _
  have hjU : (j : ℝ)-1 ≤ A*S := by
    have h := Nat.ceil_lt_add_one (mul_nonneg hA.le hS)
    change (j : ℝ) < A*S+1 at h
    linarith
  by_cases hgood : T*j ≤ m
  · let s := m/j
    have hsT : T ≤ s := (Nat.le_div_iff_mul_le (by omega : 0 < j)).mpr hgood
    have hs : 1 ≤ s := hT.trans hsT
    have hs' : 0 < (s : ℝ) := by exact_mod_cast hs
    have hmj : (m : ℝ)/(j : ℝ) ≤ 2*(s : ℝ) := by
      have h₀ := Nat.mod_add_div m j
      have h₁ := Nat.mod_lt m (by omega : 0 < j)
      have h₂ : m ≤ 2*s*j := by
        have hs₁ : j ≤ j*s := by simpa using Nat.mul_le_mul_left j hs
        have h₃ : m ≤ j*s+j := by dsimp only [s]; omega
        rw [mul_assoc,mul_comm s j,two_mul]
        omega
      exact (div_le_iff₀ hj').mpr (by exact_mod_cast h₂)
    have hsR : 4/ρ ≤ (s : ℝ)^(1/β) := by
      have hc : (4/ρ)^β ≤ (s : ℝ) := (Nat.le_ceil _).trans
        (by exact_mod_cast (le_max_right 1 ⌈(4/ρ)^β⌉₊).trans hsT)
      have h := Real.rpow_le_rpow (by positivity : 0 ≤ (4/ρ)^β) hc (by positivity : 0 ≤ 1/β)
      rw [one_div,Real.rpow_rpow_inv (by positivity) hβ₀.ne'] at h
      simpa only [one_div] using h
    have hr : 1 ≤ (ρ/4)*(s : ℝ)^(1/β) := by
      have h := mul_le_mul_of_nonneg_left hsR (show 0 ≤ ρ/4 by positivity)
      convert h using 1
      field_simp
    have hratio : ((d : ℝ)/j)/(((m : ℝ)/j)^(1/β)) ≤ ρ/8 := by
      have h : (((d : ℝ)/j)/(((m : ℝ)/j)^(1/β)))^p ≤ (ρ/8)^p := by
        change (((d : ℝ)/(j : ℝ))/(((m : ℝ)/(j : ℝ))^(1/β)))^(β/(β-1)) ≤ _
        rw [profile_ratio hβ hd'.le hm' hj']
        change S/(j : ℝ) ≤ (ρ/8)^p
        have he : (ρ/8)^p = 1/A := by
          dsimp only [A]
          rw [one_div, ← Real.inv_rpow (by positivity), inv_div]
        rw [he]
        exact (div_le_div_of_nonneg_left hS (by positivity) hjL).trans_eq (by field_simp)
      exact (Real.rpow_le_rpow_iff (by positivity) (by positivity) hp).mp h
    have hsPow : (((m : ℝ)/j)^(1/β)) ≤ 2*(s : ℝ)^(1/β) := by
      have h := Real.rpow_le_rpow (by positivity : 0 ≤ (m : ℝ)/j) hmj (by positivity : 0 ≤ 1/β)
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hs'.le] at h
      exact h.trans (mul_le_mul_of_nonneg_right
        (Real.rpow_le_self_of_one_le (by norm_num) ((div_le_one hβ₀).mpr (by linarith))) (by positivity))
    have hdj : (d : ℝ)/j ≤ (ρ/4)*(s : ℝ)^(1/β) := by
      have h := ((div_le_iff₀ (by positivity)).mp hratio).trans (mul_le_mul_of_nonneg_left hsPow (by positivity))
      exact h.trans_eq (by ring)
    let l := ⌈(d : ℝ)/j⌉₊
    have hld : d ≤ j*l := by
      have h : (d : ℝ)/(j : ℝ) ≤ l := Nat.le_ceil _
      have h' := (div_le_iff₀ hj').mp h
      rw [mul_comm] at h'
      exact_mod_cast h'
    have hl : (l : ℝ) ≤ (ρ/2)*(s : ℝ)^(1/β) := by
      have h := Nat.ceil_lt_add_one (by positivity : 0 ≤ (d : ℝ)/j)
      change (l : ℝ) < (d : ℝ)/j+1 at h
      linarith
    obtain ⟨w,hw⟩ := hconn.exists_walk_length_eq_dist x y
    have hw' : w.length = d := hw
    let z := fun i : ℕ => w.getVert (min (i*l) d)
    have hz₀ : z 0 = x := by simp [z]
    have hzJ : z j = y := by
      dsimp only [z]
      rw [min_eq_right hld,← hw',SimpleGraph.Walk.getVert_length]
    have hz (i : ℕ) (_ : i < j) : (G.dist (z i) (z (i+1)) : ℝ) ≤ (ρ/2)*(s : ℝ)^(1/β) := by
      have h₁ : min (i*l) d ≤ min ((i+1)*l) d := min_le_min_right _ (Nat.mul_le_mul_right _ (by omega))
      have h₂ := G.dist_getVert_le hconn w (min (i*l) d) (min ((i+1)*l) d) h₁
      have h₃ : min ((i+1)*l) d-min (i*l) d ≤ l := by rw [Nat.add_mul,one_mul]; omega
      exact (by exact_mod_cast (h₂.trans h₃) : (G.dist (z i) (z (i+1)) : ℝ) ≤ l).trans hl
    have hchain := G.heatKernel_lower_chain_even hconn hdf hβ₀ hc₀ hρ hcV
      (fun x r hr => (hvol x r hr).1) hker hq.le (min_le_right _ _) hs hj (by
        dsimp only [s]
        exact Nat.mul_div_le _ _) hr z hz
    rw [hz₀,hzJ] at hchain
    have hqexp : Real.exp (-C*S) ≤ q^(j-1) := by
      rw [← Real.exp_log hq, ← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      have hu := mul_le_mul_of_nonneg_right (le_max_left (-(Real.log q)*A) (2*(-Real.log (η : ℝ))*B)) hS
      have hh := mul_le_mul_of_nonneg_left hjU hlogq.le
      push_cast [Nat.cast_sub hj] at hh ⊢
      linarith
    exact (mul_le_mul (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)) hqexp
      (Real.exp_pos _).le (by positivity)).trans hchain
  · have hmB : (m : ℝ) ≤ B*S := by
      have hmT : (m : ℝ) ≤ (T : ℝ)*(A*S+1) := by
        have h : (m : ℝ) ≤ (T : ℝ)*(j : ℝ) := by exact_mod_cast (le_of_lt (lt_of_not_ge hgood))
        exact h.trans (mul_le_mul_of_nonneg_left (by linarith) hT'.le)
      by_cases hS₁ : 1 ≤ S
      · have hM' : (T : ℝ)*(A*S+1) ≤ M*S := by dsimp only [M]; nlinarith [mul_le_mul_of_nonneg_left hS₁ hT'.le]
        exact (hmT.trans hM').trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hS)
      · have hmM : (m : ℝ) ≤ M := by
          dsimp only [M]
          exact hmT.trans (mul_le_mul_of_nonneg_left
            (by nlinarith [mul_le_mul_of_nonneg_left (le_of_not_ge hS₁) hA.le]) hT'.le)
        have hpow : (m : ℝ)^p*S = (m : ℝ)*(d : ℝ)^p := by
          dsimp only [S,p]
          rw [profile_eq hβ hd'.le hm', ← mul_div_assoc, mul_comm ((m : ℝ)^_), mul_div_assoc,
            ← Real.rpow_sub hm',show β/(β-1)-1/(β-1)=1 by field_simp, Real.rpow_one,mul_comm]
        have hd₁ : 1 ≤ (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd
        calc
          _ ≤ (m : ℝ)*(d : ℝ)^p := le_mul_of_one_le_right hm'.le (Real.one_le_rpow hd₁ hp.le)
          _ = (m : ℝ)^p*S := hpow.symm
          _ ≤ M^p*S := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hm'.le hmM hp.le) hS
          _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hS
    have ht := G.trans_step_lower hconn hη (fun z => (min_le_left _ _).trans ((min_le_left _ _).trans (hLB.2 z)))
      (fun u v h => (min_le_left _ _).trans ((min_le_right _ _).trans (hEdge.2 u v h))) (m+m) x y hxy
    have hηpow : (η : ℝ)^(m+m) ≤ (G.transN (m+m) x y : ℝ) := by exact_mod_cast ht
    have hmY : (G.m y : ℝ) ≤ CV := by
      have h := (hvol y 1 le_rfl).2
      simp only [Nat.floor_one,Real.one_rpow,mul_one] at h
      exact (G.m_le_VB hconn 1 y).trans h
    have hlo : (η : ℝ)^(m+m)/CV ≤ (G.heatKernel (m+m) x y : ℝ) := by
      rw [heatKernel,NNReal.coe_div]
      exact div_le_div₀ (by positivity) hηpow (by exact_mod_cast G.m_pos y) hmY
    have hexp : Real.exp (-C*S) ≤ (η : ℝ)^(m+m) := by
      rw [← Real.exp_log hη', ← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_left hmB (show 0 ≤ 2*(-Real.log (η : ℝ)) by positivity)
      have h₂ := mul_le_mul_of_nonneg_right (le_max_right (-(Real.log q)*A) (2*(-Real.log (η : ℝ))*B)) hS
      push_cast
      linarith
    have hmPow : (m : ℝ)^(-df/β) ≤ 1 := by
      rw [← Real.rpow_zero (m : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm) (div_nonpos_of_nonpos_of_nonneg (by linarith) hβ₀.le)
    refine ((mul_le_mul_of_nonneg_right (mul_le_mul (min_le_right _ _) hmPow (by positivity) (by positivity))
      (Real.exp_pos _).le).trans (mul_le_mul_of_nonneg_left hexp (by positivity))).trans ?_
    simpa only [mul_one,div_eq_mul_inv,mul_comm] using hlo

end WeakMono.WeightedGraph

namespace WeakMono.WeightedGraph

variable {V : Type} [DecidableEq V] (G : WeightedGraph V)

/-- An upper profile and an even-time near-diagonal lower bound give the
two-sided sub-Gaussian kernel estimates. -/
theorem subGaussian_of_upper_and_nearDiagonal (hconn : G.Connected) {ε ε₀ : ℝ≥0}
    (hLB : G.DiagLB ε) (hEdge : G.EdgeLB ε₀) {df β : ℝ} (hdf : 0 < df) (hw : 2 ≤ β)
    (hVol : G.VolGrowth df) {Cu cu c₀ ρ : ℝ} (hCu : 0 < Cu) (hcu : 0 < cu)
    (hup : ∀ (n : ℕ), 1≤n → ∀ x y, (G.heatKernel n x y:ℝ) ≤ Cu*(n:ℝ)^(-(df/β))*
      Real.exp (-cu*((G.dist x y:ℝ)/(n:ℝ)^(1/β))^(β/(β-1))))
    (hc₀ : 0 < c₀) (hρ : 0 < ρ)
    (hlocal : ∀ (n : ℕ), 1 ≤ n → ∀ x y, (G.dist x y : ℝ) ≤ ρ*(n : ℝ)^(1/β) →
        c₀*(n : ℝ)^(-df/β) ≤ (G.heatKernel (n+n) x y : ℝ)) : G.SubGaussian df β := by
  obtain ⟨cl,Cl,hcl,hCl,hlow⟩ := G.subGaussian_lower_even_of_nearDiagonal
    hconn hLB hEdge hdf hw hVol hc₀ hρ hlocal
  have hβ : 1 < β := by linarith
  let b := 1/(β-1)
  have hb : 0 ≤ b := by dsimp [b]; positivity
  refine ⟨hdf,hw,Cu,cu,cl,Cl*2^b,hCu,hcu,hcl,by positivity,hup,?_⟩
  intro n hn x y hxy
  let m := (n+1)/2
  have hm : 1 ≤ m := by dsimp [m]; omega
  have hmn : m ≤ n := by dsimp [m]; omega
  have hn₂ : n ≤ m+m := by dsimp [m]; omega
  have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  let d := (G.dist x y : ℝ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have h := hlow m hm x y (hxy.trans hn₂)
  have hprof : (d/(m : ℝ)^(1/β))^(β/(β-1)) ≤ 2^b*(d/(n : ℝ)^(1/β))^(β/(β-1)) := by
    have hbase : (n : ℝ) ≤ 2*(m : ℝ) := by exact_mod_cast (show n ≤ 2*m by omega)
    have hp := Real.rpow_le_rpow hn'.le hbase hb
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hm'.le] at hp
    rw [profile_eq hβ hd hm',profile_eq hβ hd hn']
    change d^(β/(β-1))/(m : ℝ)^b ≤ 2^b*(d^(β/(β-1))/(n : ℝ)^b)
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    calc
      _ ≤ (d^(β/(β-1))/(m : ℝ)^b)*(2^b*(m : ℝ)^b) :=
        mul_le_mul_of_nonneg_left hp (by positivity)
      _ = _ := by field_simp [show ((m : ℝ)^b) ≠ 0 by positivity]
  have hExp : Real.exp (-(Cl*2^b)*(d/(n : ℝ)^(1/β))^(β/(β-1))) ≤
      Real.exp (-Cl*(d/(m : ℝ)^(1/β))^(β/(β-1))) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hprof hCl.le]
  have ha : (n : ℝ)^(-(df/β)) ≤ (m : ℝ)^(-df/β) := by
    rw [neg_div]
    exact Real.rpow_le_rpow_of_nonpos hm' hmn' (neg_nonpos.mpr (by positivity))
  change cl*(n : ℝ)^(-(df/β))*Real.exp (-(Cl*2^b)*(d/(n : ℝ)^(1/β))^(β/(β-1))) ≤ _
  refine (mul_le_mul (mul_le_mul_of_nonneg_left ha hcl.le) hExp (Real.exp_pos _).le (by positivity)).trans
    (h.trans ?_)
  have ht : m+m=n ∨ m+m=n+1 := by dsimp [m]; omega
  rcases ht with e | e
  · rw [e]
    exact le_add_of_nonneg_right (by positivity)
  · rw [e]
    exact le_add_of_nonneg_left (by positivity)

/-- Volume and the two resistance estimates yield the two-sided sub-Gaussian
bounds for a controlled lazy graph. -/
theorem subGaussian_of_resistance (hconn : G.Connected) {ε ε₀ : ℝ≥0}
    (hLB : G.DiagLB ε) (hEdge : G.EdgeLB ε₀) {df κ : ℝ} (hdf : 0 < df) (hκ : 0 < κ)
    (hVol : G.VolGrowth df) (hmass : ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ x, m₀ ≤ (G.m x : ℝ))
    (hPoint : G.PointVoltageBound κ) (hCut : G.BallCutoffBound κ) (hw : 2 ≤ df+κ) :
    G.SubGaussian df (df+κ) := by
  obtain ⟨Cu,cu,hCu,hcu,hup⟩ := G.subGaussian_upper_of_resistance hconn hLB hdf hκ hVol hmass hPoint hCut hw
  obtain ⟨c₀,ρ,hc₀,hρ,hlocal⟩ := G.near_diagonal_even_lower_of_resistance
    hconn hLB hdf hκ hVol hmass hPoint hCut hw
  exact G.subGaussian_of_upper_and_nearDiagonal hconn hLB hEdge hdf hw hVol hCu hcu hup hc₀ hρ hlocal

end WeakMono.WeightedGraph
