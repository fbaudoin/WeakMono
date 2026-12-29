import WeakMono.HeatMoment

/-! Weak Bakry–Émery regularity from repeated finite couplings. -/

open scoped Classical BigOperators NNReal

noncomputable section

namespace WeakMono.WeightedGraph

variable {V : Type} [DecidableEq V] (G : WeightedGraph V)

omit [DecidableEq V] in
/-- The Markov operator semigroup on arbitrary real functions. -/
theorem Pn_add_apply (n k : ℕ) (f : V → ℝ) :
    G.Pn (n+k) f=G.Pn n (G.Pn k f) := by
  induction n with
  | zero => rw [Nat.zero_add]; rfl
  | succ n ih =>
    rw [Nat.succ_add]
    funext x
    simp only [Pn,ih]

private theorem sum_prob_on {n : ℕ} {x : V} {S : Finset V} (hS : G.reach n x ⊆ S) :
    ∑ y ∈ S,(G.transN n x y:ℝ)=1 := by
  rw [← G.sum_reach_transN n x]
  symm
  exact Finset.sum_subset hS (fun y _ hy => by rw [G.transN_eq_zero_of_not_mem_reach n x y hy]; norm_num)

private theorem Pn_on {n : ℕ} {x : V} {S : Finset V} (hS : G.reach n x ⊆ S) (f : V → ℝ) :
    G.Pn n f x=∑ y ∈ S,(G.transN n x y:ℝ)*f y := by
  rw [G.Pn_eq_sum]
  exact Finset.sum_subset hS (fun y _ hy => by rw [G.transN_eq_zero_of_not_mem_reach n x y hy]; norm_num)

private theorem coupling_pair (hconn : G.Connected) {a C K R : ℝ} (ha : 0 < a) (ha' : a≤1/2)
    (hC : 0≤C) (hK : 4≤K) (hKC : 8*C≤a*K) (hR : 0<R) (n : ℕ)
    (hmoment : ∀ (x : V) (S : Finset V),
      ∑ y ∈ S,(G.transN n x y:ℝ)*(G.dist x y:ℝ) ≤ C*R)
    (hoverlap : ∀ x y, (G.dist x y:ℝ)≤R →
      a≤∑ z ∈ G.couplingSet n x y,min (G.transN n x z:ℝ) (G.transN n y z:ℝ))
    (f : V → ℝ) {M : ℝ} (hM : 0≤M) (hf : ∀ u v, |f u-f v| ≤ M*(1+2*(G.dist u v:ℝ)/(K*R))) :
    ∀ x y, |G.Pn n f x-G.Pn n f y| ≤ (1-a/2)*M*(1+2*(G.dist x y:ℝ)/R) := by
  intro x y
  let S := G.couplingSet n x y
  have hx : G.reach n x ⊆ S := Finset.subset_union_left
  have hy : G.reach n y ⊆ S := Finset.subset_union_right
  let p (z : V) := (G.transN n x z : ℝ)
  let q (z : V) := (G.transN n y z : ℝ)
  let d := (G.dist x y : ℝ)
  have hd : 0≤d := by dsimp [d]; positivity
  let J := ∑ z ∈ S,min (p z) (q z)
  have hJ : 0≤J := Finset.sum_nonneg fun z _ => le_min (by dsimp [p]; positivity) (by dsimp [q]; positivity)
  let a' : ℝ := if d≤R then a else 0
  have ha0 : 0≤a' := by dsimp [a']; split_ifs <;> linarith
  have haJ : a'≤J := by
    dsimp only [a']
    split_ifs with h
    · exact hoverlap x y h
    · exact hJ
  let r (z : V) := (a'/J)*min (p z) (q z)
  have hrκ : a'/J≤1 := by
    by_cases h : J=0
    · simp [h]
    · exact (div_le_one (lt_of_le_of_ne hJ (Ne.symm h))).mpr haJ
  have hr0 (z : V) : 0≤r z := by
    dsimp only [r]
    exact mul_nonneg (div_nonneg ha0 hJ) (le_min (by dsimp [p]; positivity) (by dsimp [q]; positivity))
  have hrp (z : V) : r z≤p z :=
    (mul_le_of_le_one_left (le_min (by dsimp [p]; positivity) (by dsimp [q]; positivity)) hrκ).trans (min_le_left _ _)
  have hrq (z : V) : r z≤q z :=
    (mul_le_of_le_one_left (le_min (by dsimp [p]; positivity) (by dsimp [q]; positivity)) hrκ).trans (min_le_right _ _)
  have hrsum : ∑ z ∈ S,r z=a' := by
    dsimp only [r]
    rw [← Finset.mul_sum]
    change a'/J*J=a'
    by_cases h : J=0
    · have h' : a'=0 := le_antisymm (h ▸ haJ) ha0
      rw [h',zero_div,zero_mul]
    · exact div_mul_cancel₀ _ h
  let P (z : V) := p z-r z
  let Q (z : V) := q z-r z
  let B := 1-a'
  have hB : 0<B := by dsimp [B,a']; split_ifs <;> linarith
  have hB₁ : B≤1 := by dsimp [B]; linarith
  have hp0 (z : V) : 0≤P z := sub_nonneg.mpr (hrp z)
  have hq0 (z : V) : 0≤Q z := sub_nonneg.mpr (hrq z)
  have hpS : ∑ z ∈ S,P z=B := by
    dsimp only [P,B]
    rw [Finset.sum_sub_distrib,G.sum_prob_on hx,hrsum]
  have hqS : ∑ z ∈ S,Q z=B := by
    dsimp only [Q,B]
    rw [Finset.sum_sub_distrib,G.sum_prob_on hy,hrsum]
  have hdiff : G.Pn n f x-G.Pn n f y=(∑ u ∈ S,P u*f u)-(∑ v ∈ S,Q v*f v) := by
    rw [G.Pn_on hx,G.Pn_on hy]
    dsimp only [P,Q,p,q]
    simp only [sub_mul,Finset.sum_sub_distrib]
    ring
  have hsum : ∑ u ∈ S,∑ v ∈ S,P u*Q v*(f u-f v) =
      B*(G.Pn n f x-G.Pn n f y) := by
    rw [hdiff]
    simp only [mul_sub,Finset.sum_sub_distrib]
    congr 1
    · have he (u : V) : ∑ v ∈ S,P u*Q v*f u = P u*f u*B := by
        simp_rw [mul_right_comm (P u)]
        rw [← Finset.mul_sum,hqS]
      simp_rw [he]
      rw [← Finset.sum_mul,mul_comm]
    · rw [Finset.sum_comm]
      have he (v : V) : ∑ u ∈ S,P u*Q v*f v = (Q v*f v)*B := by
        simp_rw [mul_assoc,mul_comm (P _)]
        rw [← Finset.mul_sum,hpS]
        ring
      simp_rw [he]
      rw [← Finset.sum_mul,mul_comm]
  have hprod (u v : V) : 0≤P u*Q v := mul_nonneg (hp0 u) (hq0 v)
  have hpM : ∑ u ∈ S,P u*(G.dist x u:ℝ)≤C*R :=
    (Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_right
      (sub_le_self _ (hr0 u)) (by positivity)).trans (hmoment x S)
  have hqM : ∑ v ∈ S,Q v*(G.dist y v:ℝ)≤C*R :=
    (Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right
      (sub_le_self _ (hr0 v)) (by positivity)).trans (hmoment y S)
  have hKR : 0<K*R := mul_pos (by linarith) hR
  let w (u v : V) : ℝ := (G.dist x u : ℝ)+d+(G.dist y v : ℝ)
  have hw (u v : V) : (G.dist u v:ℝ)≤w u v := by
    have hu := G.dist_triangle hconn u x v
    have hv := G.dist_triangle hconn x y v
    rw [G.dist_comm' u x] at hu
    change (G.dist u v:ℝ)≤(G.dist x u:ℝ)+(G.dist x y:ℝ)+(G.dist y v:ℝ)
    exact_mod_cast (show G.dist u v≤G.dist x u+G.dist x y+G.dist y v by omega)
  have htri :
      ∑ u ∈ S,∑ v ∈ S,P u*Q v*w u v =
        B*(∑ u ∈ S,P u*(G.dist x u:ℝ))+(B*B)*d+B*(∑ v ∈ S,Q v*(G.dist y v:ℝ)) := by
    dsimp only [w]
    simp only [mul_add,Finset.sum_add_distrib]
    have h₁ (u : V) : ∑ v ∈ S,P u*Q v*(G.dist x u:ℝ) = P u*(G.dist x u:ℝ)*B := by
      simp_rw [mul_right_comm (P u)]
      rw [← Finset.mul_sum,hqS]
      ring
    have h₂ (u : V) : ∑ v ∈ S,P u*Q v*d=P u*(B*d) := by
      simp_rw [mul_assoc]
      rw [← Finset.mul_sum,← Finset.sum_mul,hqS]
    have h₃ (u : V) : ∑ v ∈ S,P u*Q v*(G.dist y v:ℝ)=P u*(∑ v ∈ S,Q v*(G.dist y v:ℝ)) := by
      simp_rw [mul_assoc]
      rw [Finset.mul_sum]
    simp_rw [h₁,h₂,h₃]
    rw [← Finset.sum_mul,← Finset.sum_mul,← Finset.sum_mul,hpS]
    ring
  have hmass : ∑ u ∈ S,∑ v ∈ S,P u*Q v=B*B := by
    simp_rw [← Finset.mul_sum,hqS]
    rw [← Finset.sum_mul,hpS]
  have hweighted : B*|G.Pn n f x-G.Pn n f y| ≤
      B*(M*(B+2*(B*d+2*C*R)/(K*R))) := by
    rw [← abs_of_pos hB,← abs_mul,abs_of_pos hB,← hsum]
    calc
      _ ≤ ∑ u ∈ S,∑ v ∈ S,P u*Q v*|f u-f v| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
        simp [abs_mul,abs_of_nonneg (hp0 u),abs_of_nonneg (hq0 _)]
      _ ≤ ∑ u ∈ S,∑ v ∈ S,P u*Q v*(M*(1+2*w u v/(K*R))) := by
        refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
        exact mul_le_mul_of_nonneg_left ((hf u v).trans (by gcongr; exact hw u v)) (hprod u v)
      _ = M*(B*B+2*(B*(∑ u ∈ S,P u*(G.dist x u:ℝ))+(B*B)*d+
          B*(∑ v ∈ S,Q v*(G.dist y v:ℝ)))/(K*R)) := by
        have hterm (u v : V) : P u*Q v*(M*(1+2*w u v/(K*R))) =
            M*(P u*Q v+(2/(K*R))*(P u*Q v*w u v)) := by ring
        simp_rw [hterm]
        simp only [← Finset.mul_sum,Finset.sum_add_distrib]
        rw [hqS,← Finset.sum_mul,hpS,htri]
        ring
      _ ≤ M*(B*B+2*(B*(C*R)+(B*B)*d+B*(C*R))/(K*R)) := by gcongr
      _ = _ := by ring
  have hdiff2 := le_of_mul_le_mul_left hweighted hB
  have ha'le : B≤1-a+a*d/R := by
    by_cases h : d≤R
    · dsimp only [B,a']
      rw [ite_eq_left h]
      nlinarith only [show 0≤a*d/R by positivity]
    · have hD : 1≤d/R := (le_div_iff₀ hR).mpr (by linarith)
      dsimp only [B,a']
      rw [ite_eq_right h]
      have H := mul_le_mul_of_nonneg_left hD ha.le
      rw [← mul_div_assoc] at H
      linarith
  have hbound : B+2*(B*d+2*C*R)/(K*R) ≤ (1-a/2)*(1+2*d/R) := by
    have h0 : 4*C/K≤a/2 := by
      have h := (div_le_iff₀ (show 0<K by linarith)).mpr (show 4*C≤a/2*K by linarith)
      exact h
    have h1 : a+2/K≤2*(1-a/2) := by
      have h : 2/K≤1/2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
      linarith
    calc
      _ ≤ (1-a+a*d/R)+2*(d+2*C*R)/(K*R) := by
        refine add_le_add ha'le ?_
        have h := mul_le_mul_of_nonneg_right hB₁ hd
        rw [one_mul] at h
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (add_le_add_left h _) (by norm_num)) hKR.le
      _ = (1-a+4*C/K)+(a+2/K)*(d/R) := by
        field_simp [show K≠0 by linarith,hR.ne']
        ring
      _ ≤ (1-a/2)+(2*(1-a/2))*(d/R) :=
        add_le_add (by linarith) (mul_le_mul_of_nonneg_right h1 (by positivity))
      _ = _ := by ring
  exact hdiff2.trans ((mul_le_mul_of_nonneg_left hbound hM).trans_eq (by ring))

private def multiscaleTime (dw K : ℝ) : ℕ → ℝ → ℕ
  | 0,_ => 0
  | k+1,R => couplingTime dw R + multiscaleTime dw K k (K*R)

private theorem multiscaleTime_bound {dw K : ℝ} (hdw : 2≤dw) (hK : 4≤K) (k : ℕ) (R : ℝ)
    (hR : 1≤R) :
    (multiscaleTime dw K k R : ℝ) ≤ (4*2^dw)*((K^k*R)^dw-R^dw) := by
  have hdw' : 0 < dw := by linarith
  have hK' : 0<K := by linarith
  induction k generalizing R with
  | zero => simp [multiscaleTime]
  | succ k ih =>
    have hR' : 0 < R := by linarith
    have hkr : 1≤K*R := one_le_mul_of_one_le_of_one_le (by linarith) hR
    have h0 : (couplingTime dw R : ℝ) ≤ (4*2^dw)*R^dw := by
      have hc := Nat.ceil_lt_add_one (show 0≤(2*R)^dw by positivity)
      have hr : 1≤(2*R)^dw := Real.one_le_rpow (by linarith) hdw'.le
      have hh : (couplingTime dw R : ℝ)≤4*(2*R)^dw := by
        dsimp only [couplingTime]
        push_cast
        linarith
      rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) hR'.le,← mul_assoc] at hh
      exact hh
    have h1 : 2*R^dw≤(K*R)^dw := by
      rw [Real.mul_rpow hK'.le hR'.le]
      have h : (2:ℝ)≤K^dw := by
        calc
          _ ≤ K := by linarith
          _ = K^(1:ℝ) := (Real.rpow_one _).symm
          _ ≤ K^dw := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      exact mul_le_mul_of_nonneg_right h (by positivity)
    have hM : 0≤(4:ℝ)*2^dw := by positivity
    rw [multiscaleTime,Nat.cast_add,pow_succ,mul_assoc (K^k) K R]
    have hh := add_le_add h0 (ih (K*R) hkr)
    nlinarith only [hh,mul_le_mul_of_nonneg_left h1 hM]

/-- Proposition 5.1. The exponent `κ` and the constant in (wBE(κ)) are chosen before the graph:
they depend only on `d_f`, `d_w` and the constants in (LB) and (SG). The proof iterates a
coupling obtained from the overlap and the first moments of the kernel. -/
theorem exists_wBE_uniform {df dw c₁ c₂ c₃ c₄ : ℝ} (hdf : 0<df) (hdw2 : 2≤dw) (h1 : 0<c₁)
    (h2 : 0<c₂) (h3 : 0<c₃) (h4 : 0<c₄) {ε : ℝ≥0} (hε : 0<ε) :
    ∃ κ C : ℝ, 0<κ ∧ κ≤1 ∧ κ<dw ∧ ∀ (V : Type) [DecidableEq V] (G : WeightedGraph V),
      G.Connected → G.DiagLB ε → G.SubGaussianWith df dw c₁ c₂ c₃ c₄ → G.WeakBEWith dw κ C := by
  obtain ⟨a,C,ha,ha',hC,hscale'⟩ := coupling_scale_uniform hdf hdw2 h1 h2 h3 h4 hε
  let K := max 4 (8*C/a)
  let q := 1-a/2
  have hK : 4≤K := le_max_left _ _
  have hKC : 8*C≤a*K := by
    rw [mul_comm a]
    exact (div_le_iff₀ ha).mp (le_max_right _ _)
  have hq : 0<q := by dsimp [q]; linarith
  have hq' : q<1 := by dsimp [q]; linarith
  have hqhalf : (1/2:ℝ)≤q := by dsimp [q]; linarith
  have hK' : 1<K := by linarith
  let κ := -Real.log q/Real.log K
  have hκ : 0<κ := div_pos (by linarith [Real.log_neg hq hq']) (Real.log_pos hK')
  have hqκ : K^(-κ)=q := by
    rw [Real.rpow_def_of_pos (by linarith : 0<K)]
    have he : Real.log K*(-κ)=Real.log q := by
      dsimp only [κ]
      field_simp [(Real.log_pos hK').ne']

    rw [he,Real.exp_log hq]
  have hκ₁ : κ≤1 := by
    have H : K^(-(1:ℝ))≤q := by
      rw [Real.rpow_neg (by linarith : 0≤K),Real.rpow_one]
      calc
        K⁻¹ ≤ 1/2 := by rw [inv_eq_one_div,div_le_iff₀ (by linarith : 0<K)]; linarith
        _ ≤ q := hqhalf
    rw [← hqκ,Real.rpow_le_rpow_left_iff hK'] at H
    linarith
  let A : ℝ := 4*2^dw
  have hA : 0<A := by dsimp [A]; positivity
  let B : ℝ := (A^(1/dw)*K)^κ
  have hB : 0<B := by dsimp [B]; positivity
  refine ⟨κ,6*max 1 B,hκ,hκ₁,by linarith,?_⟩
  intro V _ G hconn hLB hSG f M hf n hn x y
  have hscale := hscale' V G hconn hLB hSG
  have hM : 0≤M := (abs_nonneg (f x)).trans (hf x)
  have hbase (g : V → ℝ) (hg : ∀ z, |g z|≤M) (u v : V) : |g u-g v|≤2*M := by
    exact (abs_sub _ _).trans (by linarith [hg u,hg v])
  by_cases hxy : x=y
  · subst y
    simp [G.dist_self',Real.zero_rpow hκ.ne']
  let d := (G.dist x y : ℝ)
  have hd : 1≤d := by
    dsimp only [d]
    have h : 1≤G.dist x y := Nat.one_le_iff_ne_zero.mpr (fun hz => hxy (hconn.dist_eq_zero_iff.mp hz))
    exact_mod_cast h
  have hd' : 0<d := by linarith
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have hdw : 0<dw := by linarith [hdw2]
  have hiter (k : ℕ) (R : ℝ) (hR : 1≤R) (g : V → ℝ) (hg : ∀ z, |g z|≤M) (u v : V) :
      |G.Pn (multiscaleTime dw K k R) g u-G.Pn (multiscaleTime dw K k R) g v| ≤
        (2*M*q^k)*(1+2*(G.dist u v:ℝ)/R) := by
    induction k generalizing R u v with
    | zero =>
      simp only [multiscaleTime,Pn,pow_zero,mul_one]
      exact (hbase g hg u v).trans (le_mul_of_one_le_right (by positivity)
        (le_add_of_nonneg_right (by positivity)))
    | succ k ih =>
      have hR' : 0<R := by linarith
      have hKR : 1≤K*R := one_le_mul_of_one_le_of_one_le hK'.le hR
      rw [multiscaleTime,G.Pn_add_apply]
      obtain ⟨hm,ho⟩ := hscale R hR
      have h := G.coupling_pair hconn ha ha' hC hK hKC hR' _ hm ho
        (G.Pn (multiscaleTime dw K k (K*R)) g) (show 0≤2*M*q^k by positivity)
        (fun a b => ih (K*R) hKR a b) u v
      exact h.trans_eq (by rw [pow_succ]; dsimp only [q]; ring)
  have hex : ∃ k : ℕ, (n:ℝ)<A*(K^k*d)^dw := by
    obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt ((n:ℝ)/A) hK'
    have hP : K^k≤(K^k*d)^dw := by
      have h₁ : 1≤K^k*d := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hK'.le) hd
      exact (le_mul_of_one_le_right (by positivity) hd).trans
        ((Real.rpow_one _).symm.le.trans (Real.rpow_le_rpow_of_exponent_le h₁ (by linarith [hdw2])))
    exact ⟨k,(by rw [mul_comm A]; exact (div_lt_iff₀ hA).mp hk : (n:ℝ)<A*K^k).trans_le
      (mul_le_mul_of_nonneg_left hP hA.le)⟩
  let k := Nat.find hex
  let j := k-1
  have hj : multiscaleTime dw K j d≤n := by
    by_cases h : k=0
    · simp [j,h,multiscaleTime]
    · have hh := Nat.find_min hex (m := j) (by dsimp [j]; omega)
      have h := (multiscaleTime_bound hdw2 hK j d hd).trans
        ((mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) hA.le).trans (le_of_not_gt hh))
      exact_mod_cast h
  have hns : (n:ℝ)<A*(K^(j+1)*d)^dw := (Nat.find_spec hex).trans_le
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK'.le (show k≤j+1 by dsimp [j]; omega)) hd'.le)
      hdw.le) hA.le)
  have hdiff : |G.Pn n f x-G.Pn n f y|≤6*M*q^j := by
    have hh : n=multiscaleTime dw K j d+(n-multiscaleTime dw K j d) := by omega
    let g := G.Pn (n-multiscaleTime dw K j d) f
    have hg : ∀ z, |g z|≤M := G.abs_Pn_le _ f M hf
    have h := hiter j d hd g hg x y
    dsimp only [g] at h
    have h1 : 1+2*(G.dist x y:ℝ)/d=3 := by
      change 1+2*d/d=3
      rw [mul_div_cancel_right₀ _ hd'.ne']
      norm_num
    rw [h1,← G.Pn_add_apply,← hh] at h
    exact h.trans_eq (by ring)
  have hqj : q^j≤B*(d/(n:ℝ)^(1/dw))^κ := by
    have H := Real.rpow_le_rpow hn'.le hns.le (show 0≤1/dw by positivity)
    rw [Real.mul_rpow hA.le (by positivity),← Real.rpow_mul (by positivity),mul_one_div_cancel hdw.ne',
      Real.rpow_one,pow_succ] at H
    have hN : 0<(n:ℝ)^(1/dw) := by positivity
    have hKj : 0<K^j := by positivity
    have he : (K^j)⁻¹≤(A^(1/dw)*K)*(d/(n:ℝ)^(1/dw)) := by
      rw [inv_eq_one_div,← mul_div_assoc,div_le_div_iff₀ hKj hN,one_mul]
      convert H using 1
      ring
    have h := Real.rpow_le_rpow (inv_nonneg.mpr hKj.le) he hκ.le
    rw [Real.inv_rpow hKj.le,← Real.rpow_neg hKj.le,← Real.rpow_natCast,
      ← Real.rpow_mul (by linarith : 0≤K),mul_comm (j:ℝ),Real.rpow_mul (by linarith : 0≤K),
      hqκ,Real.rpow_natCast,Real.mul_rpow (by positivity) (by positivity)] at h
    exact h
  let t := (d/(n:ℝ)^(1/dw))^κ
  change _ ≤ 6*max 1 B*min 1 t*M
  by_cases h : t≤1
  · rw [min_eq_right h]
    refine hdiff.trans ?_
    have ht : 0≤t := by dsimp [t]; positivity
    calc
      _ ≤ (6*M)*(B*t) := mul_le_mul_of_nonneg_left hqj (by positivity)
      _ ≤ (6*M)*(max 1 B*t) := by gcongr; exact le_max_right _ _
      _ = _ := by ring
  · rw [min_eq_left (le_of_not_ge h),mul_one]
    exact (hbase _ (G.abs_Pn_le n f M hf) x y).trans
      (mul_le_mul_of_nonneg_right (by linarith [le_max_left (1:ℝ) B]) hM)

/-- Proposition 5.1 on a fixed graph. -/
theorem exists_wBE_le_one_of_subGaussian (hconn : G.Connected) {ε : ℝ≥0}
    (hLB : G.DiagLB ε) {df dw : ℝ} (hSG : G.SubGaussian df dw) :
    ∃ κ : ℝ, 0<κ ∧ κ≤1 ∧ κ<dw ∧ G.WeakBE dw κ := by
  obtain ⟨hdf,hdw,c₁,c₂,c₃,c₄,h1,h2,h3,h4,h⟩ := hSG
  obtain ⟨κ,C,hκ,hκ₁,hκw,H⟩ := exists_wBE_uniform hdf hdw h1 h2 h3 h4 hLB.1
  exact ⟨κ,hκ,hκ₁,hκw,C,H V G hconn hLB h⟩

/-- The sub-Gaussian implication with the heat walk dimension as the upper bound. -/
theorem exists_wBE_of_subGaussian (hconn : G.Connected) {ε : ℝ≥0}
    (hLB : G.DiagLB ε) {df dw : ℝ} (hSG : G.SubGaussian df dw) :
    ∃ κ : ℝ, 0<κ ∧ κ<dw ∧ G.WeakBE dw κ := by
  obtain ⟨κ,hκ,_,hκw,hBE⟩ := G.exists_wBE_le_one_of_subGaussian hconn hLB hSG
  exact ⟨κ,hκ,hκw,hBE⟩

end WeakMono.WeightedGraph
