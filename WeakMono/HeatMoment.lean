import WeakMono.ResistanceExit

/-! First moments and local overlap of sub-Gaussian transition kernels. -/

open scoped Classical BigOperators NNReal ENNReal

noncomputable section

namespace WeakMono.WeightedGraph

variable {V : Type} [DecidableEq V] (G : WeightedGraph V)

/-- An upper sub-Gaussian kernel bound and upper volume growth control the
first moment of the transition law, with a constant chosen before the graph. -/
theorem firstMoment_uniform {df dw c₁ c₂ : ℝ} (hdf : 0<df) (hdw : 2≤dw) (hc₁ : 0<c₁) (hc₂ : 0<c₂)
    (CV : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (V : Type) [DecidableEq V] (G : WeightedGraph V),
      (∀ (n : ℕ), 1≤n → ∀ x y, (G.heatKernel n x y:ℝ)≤c₁*(n:ℝ)^(-(df/dw))*
        Real.exp (-c₂*((G.dist x y:ℝ)/(n:ℝ)^(1/dw))^(dw/(dw-1)))) →
      (∀ (x : V) (r : ℝ), 1≤r → G.Vol x r≤CV*ENNReal.ofReal (r^df)) →
      ∀ (n : ℕ), 1≤n → ∀ (x : V) (S : Finset V),
        ∑ y ∈ S, (G.transN n x y : ℝ)*(G.dist x y : ℝ) ≤ C*(n:ℝ)^(1/dw) := by
  let θ := dw/(dw-1)
  have hθ : 1≤θ := (le_div_iff₀ (by linarith)).mpr (by linarith)
  have hdw' : 0 < dw := by linarith
  obtain ⟨A,hA,hAB⟩ := exp_two_pow_bound hc₂ hθ (show 0≤df+1 by linarith)
  let C := 1+c₁*CV*A
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro V _ G hup hCV n hn x S
  let R := (n : ℝ)^(1/dw)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hR : 1≤R := Real.one_le_rpow (by exact_mod_cast hn) (by positivity)
  have hR' : 0 < R := by linarith
  let T (y : V) : ℝ≥0∞ := (G.transN n x y : ℝ≥0∞)*ENNReal.ofReal (G.dist x y : ℝ)
  let I (j : ℕ) (y : V) : ℝ≥0∞ := if G.jIdx R x y=j then T y else 0
  have hsplit : (∑' y,T y) = ∑' j : ℕ, ∑' y,I j y := by
    rw [tsum_comm]
    refine tsum_congr fun y => ?_
    simpa only [I,eq_comm] using (tsum_ite_eq (G.jIdx R x y) (fun _ => T y)).symm
  have h0 : (∑' y,I 0 y) ≤ ENNReal.ofReal R := by
    have H (y : V) : I 0 y ≤ ENNReal.ofReal R*(G.transN n x y : ℝ≥0∞) := by
      dsimp only [I,T]
      by_cases h : G.jIdx R x y=0
      · rw [ite_eq_left h,mul_comm (G.transN n x y : ℝ≥0∞)]
        apply mul_le_mul_left
        apply ENNReal.ofReal_le_ofReal
        simpa [h] using G.dist_le_jIdx hR' x y
      · rw [ite_eq_right h]
        exact zero_le
    exact (tsum_le_tsum H).trans_eq (by rw [ENNReal.tsum_mul_left,G.tsum_transN,mul_one])
  have hj (j : ℕ) : (∑' y,I (j+1) y) ≤
      ENNReal.ofReal (c₁*CV*A*R)*2⁻¹^(j+1) := by
    let B : ℝ := (2:ℝ)^(j+1)*R
    let b : ℝ := c₁*R^(-df)*Real.exp (-c₂*((2:ℝ)^j)^θ)
    have hb : 0 ≤ b := by dsimp [b]; positivity
    have hB : 1≤B := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hR
    have H (y : V) : I (j+1) y ≤ ENNReal.ofReal (b*B)*
        (if (G.dist x y : ℝ)≤B then (G.m y : ℝ≥0∞) else 0) := by
      dsimp only [I,T]
      by_cases h : G.jIdx R x y=j+1
      · have hd₁ : (G.dist x y : ℝ)≤B := by simpa [h,B] using G.dist_le_jIdx hR' x y
        have hd₂ := G.lt_dist_of_jIdx hR' x y (show 1≤G.jIdx R x y by omega)
        rw [h,show j+1-1=j by omega] at hd₂
        have hk (y : V) (h : (2:ℝ)^j*R≤G.dist x y) : (G.heatKernel n x y : ℝ)≤b := by
          have hr : (n:ℝ)^(-(df/dw))=R^(-df) := by
            dsimp only [R]
            rw [← Real.rpow_mul hn'.le]
            congr 1
            ring
          refine (hup n hn x y).trans ?_
          rw [hr]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Real.exp_le_exp.mpr
          apply mul_le_mul_of_nonpos_left _ (by linarith)
          exact Real.rpow_le_rpow (by positivity) ((le_div_iff₀ hR').mpr h) (by linarith)
        rw [ite_eq_left h,ite_eq_left hd₁,ENNReal.ofReal_mul hb]
        have hπ : (G.transN n x y : ℝ≥0∞) =
            ENNReal.ofReal (G.heatKernel n x y : ℝ)*(G.m y : ℝ≥0∞) := by
          rw [ENNReal.ofReal_coe_nnreal,← ENNReal.coe_mul,G.heatKernel_mul_m]
        rw [hπ,mul_right_comm (ENNReal.ofReal (G.heatKernel n x y : ℝ))]
        exact mul_le_mul_left (mul_le_mul' (ENNReal.ofReal_le_ofReal (hk y hd₂.le))
          (ENNReal.ofReal_le_ofReal hd₁)) _
      · rw [ite_eq_right h]
        exact zero_le
    calc
      _ ≤ ENNReal.ofReal (b*B)*G.Vol x B := by
        rw [G.Vol_eq_tsum,← ENNReal.tsum_mul_left]
        exact tsum_le_tsum H
      _ ≤ ENNReal.ofReal (b*B)*((CV : ℝ≥0∞)*ENNReal.ofReal (B^df)) :=
        mul_le_mul_right (hCV x B hB) _
      _ = ENNReal.ofReal (b*B*(CV*B^df)) := by
        have hCV' : 0≤(CV : ℝ) := by positivity
        rw [ENNReal.ofReal_mul (p := b*B) (by positivity),ENNReal.ofReal_mul hCV',ENNReal.ofReal_coe_nnreal]
      _ ≤ _ := by
        have hhalf : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (2:ℝ)⁻¹ := by
          rw [ENNReal.ofReal_inv_of_pos (by norm_num),ENNReal.ofReal_ofNat]
        rw [hhalf,← ENNReal.ofReal_pow (by positivity),
          ← ENNReal.ofReal_mul (by positivity),inv_eq_one_div]
        apply ENNReal.ofReal_le_ofReal
        have hpow : B*B^df = ((2:ℝ)^(j+1))^(df+1)*R^(df+1) := by
          rw [mul_comm B,← Real.rpow_add_one (by linarith : B≠0)]
          exact Real.mul_rpow (by positivity) hR'.le
        have hcancel : R^(-df)*R^(df+1)=R := by
          rw [← Real.rpow_add hR',show -df+(df+1)=1 by ring,Real.rpow_one]
        calc
          _ = c₁*CV*R*(Real.exp (-c₂*((2:ℝ)^j)^θ)*((2:ℝ)^(j+1))^(df+1)) := by
            dsimp only [b]
            rw [show ∀ x y z w : ℝ, x*y*(z*w)=x*z*(y*w) by intros; ring,hpow]
            linear_combination c₁*CV*Real.exp (-c₂*((2:ℝ)^j)^θ)*((2:ℝ)^(j+1))^(df+1)*hcancel
          _ ≤ c₁*CV*R*(A*(1/2)^(j+1)) :=
            mul_le_mul_of_nonneg_left (hAB j) (by positivity)
          _ = _ := by ring
  have hFull : (∑' y,T y) ≤ ENNReal.ofReal (C*R) := by
    rw [hsplit,tsum_eq_zero_add' CompleteLattice.summable]
    refine (add_le_add h0 (tsum_le_tsum hj)).trans_eq ?_
    rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric_add_one,ENNReal.one_sub_inv_two,inv_inv,
      ENNReal.inv_mul_cancel (by norm_num) (by norm_num),mul_one,
      ← ENNReal.ofReal_add hR'.le (by positivity)]
    congr 1
    dsimp only [C]
    ring
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [ENNReal.ofReal_sum_of_nonneg (by intros; positivity)]
  have he (y : V) : ENNReal.ofReal ((G.transN n x y : ℝ)*(G.dist x y : ℝ)) = T y := by
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_coe_nnreal]
  simp only [he]
  exact (sum_le_tsum S).trans hFull

/-- The first moment bound on a fixed graph. -/
theorem firstMoment_of_upper {df dw c₁ c₂ : ℝ} (hdf : 0<df) (hdw : 2≤dw) (hc₁ : 0<c₁) (hc₂ : 0<c₂)
    (hup : ∀ (n : ℕ), 1≤n → ∀ x y, (G.heatKernel n x y:ℝ)≤c₁*(n:ℝ)^(-(df/dw))*
      Real.exp (-c₂*((G.dist x y:ℝ)/(n:ℝ)^(1/dw))^(dw/(dw-1))))
    {CV : ℝ≥0} (hCV : ∀ (x : V) (r : ℝ), 1≤r → G.Vol x r≤CV*ENNReal.ofReal (r^df)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 1≤n → ∀ (x : V) (S : Finset V),
      ∑ y ∈ S, (G.transN n x y : ℝ)*(G.dist x y : ℝ) ≤ C*(n:ℝ)^(1/dw) := by
  obtain ⟨C,hC,H⟩ := firstMoment_uniform hdf hdw hc₁ hc₂ CV
  exact ⟨C,hC,H V G hup hCV⟩

/-- The first moment of the heat kernel is bounded by the walk scale. -/
theorem firstMoment_of_subGaussian {df dw : ℝ} (hSG : G.SubGaussian df dw) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 1≤n → ∀ (x : V) (S : Finset V),
      ∑ y ∈ S, (G.transN n x y : ℝ)*(G.dist x y : ℝ) ≤ C*(n:ℝ)^(1/dw) := by
  obtain ⟨CV,hCV⟩ := G.vol_upper_of_SG hSG
  obtain ⟨hdf,hdw,c₁,c₂,_,_,hc₁,hc₂,_,_,hup,_⟩ := hSG
  exact G.firstMoment_of_upper hdf hdw hc₁ hc₂ hup hCV

/-- A time long enough for transition laws from points separated by at most
the scale to share a definite amount of mass. -/
def couplingTime (dw R : ℝ) : ℕ := 2*⌈(2*R)^dw⌉₊

def couplingSet (n : ℕ) (x y : V) : Finset V := G.reach n x ∪ G.reach n y

/-- A lower bound on the volume at real radii, for the finite-ball mass. -/
private theorem VB_lower_real (hconn : G.Connected) {df : ℝ} {c : ℝ≥0}
    (h : ∀ x (r : ℝ), 1≤r → (c:ℝ≥0∞)*ENNReal.ofReal (r^df)≤G.Vol x r) (x : V) {r : ℝ} (hr : 1≤r) :
    (c:ℝ)*r^df ≤ G.VB ⌊r⌋₊ x := by
  have hr' : 0≤r := by linarith
  have he : G.Vol x r = ENNReal.ofReal (G.VB ⌊r⌋₊ x) := by
    rw [← G.Vol_eq_ofReal_VB hconn,G.Vol_eq_tsum,G.Vol_eq_tsum]
    refine tsum_congr fun y => ?_
    by_cases hy : (G.dist x y : ℝ) ≤ r
    · rw [ite_eq_left hy, ite_eq_left (show (G.dist x y : ℝ) ≤ (⌊r⌋₊ : ℝ) from by
        exact_mod_cast Nat.le_floor hy)]
    · rw [ite_eq_right hy,ite_eq_right (fun h => hy (h.trans (Nat.floor_le hr')))]
  have hl := h x r hr
  rw [he, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)] at hl
  exact (ENNReal.ofReal_le_ofReal_iff (G.VB_pos hconn _ _).le).mp hl

/-- At the coupling time of scale `R`, the first moment is at most `C R` and transition laws
from points at distance at most `R` share mass at least `a`. The constants depend only on the
exponents and on the constants in (LB) and (SG). -/
theorem coupling_scale_uniform {df dw c₁ c₂ c₃ c₄ : ℝ} (hdf : 0<df) (hdw2 : 2≤dw) (h1 : 0<c₁)
    (h2 : 0<c₂) (h3 : 0<c₃) (h4 : 0<c₄) {ε : ℝ≥0} (hε : 0<ε) :
    ∃ a C : ℝ, 0<a ∧ a≤1/2 ∧ 0≤C ∧ ∀ (V : Type) [DecidableEq V] (G : WeightedGraph V),
      G.Connected → G.DiagLB ε → G.SubGaussianWith df dw c₁ c₂ c₃ c₄ → ∀ R : ℝ, 1≤R →
      (∀ x (S : Finset V),
        ∑ y ∈ S, (G.transN (couplingTime dw R) x y : ℝ)*(G.dist x y : ℝ) ≤ C*R) ∧
      (∀ x y, (G.dist x y : ℝ)≤R →
        a ≤ ∑ z ∈ G.couplingSet (couplingTime dw R) x y,
          min (G.transN (couplingTime dw R) x z : ℝ) (G.transN (couplingTime dw R) y z : ℝ)) := by
  obtain ⟨CV,hCV⟩ := vol_upper_uniform hdf hdw2 h3 h4
  obtain ⟨D,hD,hM'⟩ := firstMoment_uniform hdf hdw2 h1 h2 CV
  obtain ⟨c,hc,hl'⟩ := heatKernel_two_mul_ge_uniform hdf hdw2 h3 h4 hε
  obtain ⟨cV',hcV',hV'⟩ := vol_lower_uniform hdf hdw2 h1 h2 h3 h4 hε
  let cV : ℝ := cV'
  have hcV : 0<cV := by exact_mod_cast hcV'
  let a := min (1/2 : ℝ) (c*4^(-df)*cV)
  have ha : 0<a := lt_min (by norm_num) (by positivity)
  refine ⟨a,8*D,ha,min_le_left _ _,by positivity,?_⟩
  intro V _ G hconn hLB hSG R hR
  have hM := hM' V G hSG.1 (hCV V G c₁ c₂ hSG)
  have hl := hl' V G c₁ c₂ hLB hSG
  have hV (x : V) (r : ℝ) (hr : 1≤r) : cV*r^df≤G.VB ⌊r⌋₊ x :=
    G.VB_lower_real hconn (hV' V G hLB hSG) x hr
  let n := ⌈(2*R)^dw⌉₊
  let H := (n:ℝ)^(1/dw)
  have hdw : 0 < dw := by linarith
  have h0 : 0 < R := by linarith
  have h2R : 1≤2*R := by linarith
  have hpow : 1≤(2*R)^dw := Real.one_le_rpow h2R hdw.le
  have hceil : (2*R)^dw ≤ (n:ℝ) := Nat.le_ceil _
  have hn : 1≤n := by exact_mod_cast hpow.trans hceil
  have hn' : (n:ℝ)≤2*(2*R)^dw := by
    have h := Nat.ceil_lt_add_one (show 0≤(2*R)^dw by positivity)
    change (n:ℝ)<(2*R)^dw+1 at h
    linarith
  have hlow : 2*R≤H := by
    have h := Real.rpow_le_rpow (by positivity) hceil (by positivity : 0≤1/dw)
    rwa [← Real.rpow_mul (by positivity),mul_one_div_cancel hdw.ne',Real.rpow_one] at h
  have hsc (k : ℝ) (hk : k≤4*(2*R)^dw) (hk0 : 0≤k) : k^(1/dw)≤8*R := by
    refine (Real.rpow_le_rpow hk0 hk (by positivity)).trans ?_
    rw [Real.mul_rpow (by norm_num) (by positivity),← Real.rpow_mul (by positivity),
      mul_one_div_cancel hdw.ne',Real.rpow_one]
    have h4 : (4:ℝ)^(1/dw)≤4 := Real.rpow_le_self_of_one_le (by norm_num)
      ((div_le_iff₀ hdw).mpr (by linarith))
    nlinarith only [mul_le_mul_of_nonneg_right h4 (show 0≤2*R by positivity)]
  have hH : H≤4*R := by
    dsimp only [H]
    refine (Real.rpow_le_rpow (Nat.cast_nonneg n) hn' (by positivity)).trans ?_
    rw [Real.mul_rpow (by norm_num) (by positivity),← Real.rpow_mul (by positivity),
      mul_one_div_cancel hdw.ne',Real.rpow_one]
    have h4 : (2:ℝ)^(1/dw)≤2 := Real.rpow_le_self_of_one_le (by norm_num)
      ((div_le_iff₀ hdw).mpr (by linarith))
    nlinarith only [mul_le_mul_of_nonneg_right h4 (show 0≤2*R by positivity)]
  refine ⟨fun x S => (hM (2*n) (by omega) x S).trans ?_,?_⟩
  · have h := hsc ((2*n : ℕ):ℝ) (by push_cast; linarith) (Nat.cast_nonneg _)
    change D*((2*n : ℕ):ℝ)^(1/dw)≤8*D*R
    exact (mul_le_mul_of_nonneg_left h hD.le).trans_eq (by ring)
  · intro x y hxy
    let S := G.couplingSet (2*n) x y
    let F := G.ballF ⌊R⌋₊ x
    let b := c*(4*R)^(-df)
    have hb : 0 < b := by dsimp [b]; positivity
    have hd (z : V) (hz : z∈F) : (G.dist x z : ℝ)≤R := by
      have h := (G.mem_ballF hconn).mp hz
      exact (by exact_mod_cast h : (G.dist x z : ℝ)≤⌊R⌋₊).trans (Nat.floor_le h0.le)
    have hx (z : V) (hz : z∈F) : b*(G.m z:ℝ) ≤ (G.transN (2*n) x z : ℝ) := by
      have h := hl n hn x z ((hd z hz).trans (by linarith))
      have he : b≤c*H^(-df) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (by linarith : 0<H) hH (by linarith)) hc.le
      exact (mul_le_mul_of_nonneg_right (he.trans h) (by positivity)).trans_eq (by
        exact_mod_cast G.heatKernel_mul_m (2*n) x z)
    have hy (z : V) (hz : z∈F) : b*(G.m z:ℝ) ≤ (G.transN (2*n) y z : ℝ) := by
      have h₁ : (G.dist y z : ℝ)≤(G.dist y x : ℝ)+(G.dist x z : ℝ) := by
        exact_mod_cast G.dist_triangle hconn y x z
      rw [G.dist_comm' y x] at h₁
      have h := hl n hn y z (by linarith [hd z hz])
      have he : b≤c*H^(-df) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (by linarith : 0<H) hH (by linarith)) hc.le
      exact (mul_le_mul_of_nonneg_right (he.trans h) (by positivity)).trans_eq (by
        exact_mod_cast G.heatKernel_mul_m (2*n) y z)
    have hsub : F⊆S := by
      intro z hz
      apply Finset.mem_union_left
      apply G.transN_ne_zero_mem
      have hh := hx z hz
      have hm : 0 < (G.m z : ℝ) := by exact_mod_cast G.m_pos z
      exact_mod_cast (show (G.transN (2*n) x z : ℝ)≠0 from (lt_of_lt_of_le (mul_pos hb hm) hh).ne')
    change a≤∑ z ∈ S,min _ _
    calc
      _ ≤ b*(cV*R^df) := by
        refine (min_le_right _ _).trans_eq ?_
        dsimp only [b]
        rw [Real.mul_rpow (by norm_num) h0.le,Real.rpow_neg h0.le]
        have hcancel : (R^df)⁻¹*R^df=1 := inv_mul_cancel₀ (by positivity)
        calc
          _ = c*4^(-df)*cV*1 := by ring
          _ = _ := by rw [← hcancel]; ring
      _ ≤ b*G.VB ⌊R⌋₊ x := mul_le_mul_of_nonneg_left (hV x R hR) hb.le
      _ = ∑ z ∈ F,b*(G.m z : ℝ) := by rw [VB,Finset.mul_sum]
      _ ≤ ∑ z ∈ F,min (G.transN (2*n) x z : ℝ) (G.transN (2*n) y z : ℝ) :=
        Finset.sum_le_sum fun z hz => le_min (hx z hz) (hy z hz)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => le_min (by positivity) (by positivity)

/-- The coupling bounds on a fixed graph. -/
theorem coupling_scale_bounds {df dw : ℝ} (hconn : G.Connected) {ε : ℝ≥0}
    (hLB : G.DiagLB ε) (hSG : G.SubGaussian df dw) :
    ∃ a C : ℝ, 0<a ∧ a≤1/2 ∧ 0≤C ∧ ∀ R : ℝ, 1≤R →
      (∀ x (S : Finset V),
        ∑ y ∈ S, (G.transN (couplingTime dw R) x y : ℝ)*(G.dist x y : ℝ) ≤ C*R) ∧
      (∀ x y, (G.dist x y : ℝ)≤R →
        a ≤ ∑ z ∈ G.couplingSet (couplingTime dw R) x y,
          min (G.transN (couplingTime dw R) x z : ℝ) (G.transN (couplingTime dw R) y z : ℝ)) := by
  obtain ⟨hdf,hdw,c₁,c₂,c₃,c₄,h1,h2,h3,h4,h⟩ := hSG
  obtain ⟨a,C,ha,ha',hC,H⟩ := coupling_scale_uniform hdf hdw h1 h2 h3 h4 hLB.1
  exact ⟨a,C,ha,ha',hC,H V G hconn hLB h⟩

end WeakMono.WeightedGraph
