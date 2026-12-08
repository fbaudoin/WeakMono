import WeakMono.VicsekEnergy
import WeakMono.KernelChaining

/-!
# The heat semigroup of the planar Vicsek graph

The diagonal cutoff gives a resistance exponent of one and supplies the
matching test functions for the critical exponents.
-/

open scoped Classical BigOperators NNReal ENNReal

noncomputable section

namespace WeakMono.Vicsek

set_option maxHeartbeats 600000 in
theorem graph_ball_cutoff : graph.BallCutoffBound 1 := by
  refine ⟨144,by norm_num,?_⟩
  intro x r hr
  have hr' : 0 < r := by linarith
  by_cases hs : r < 6
  · let f : Vertex → ℝ := fun y => if y=x then 1 else 0
    refine ⟨f,by simp [f],fun y => by dsimp only [f]; split_ifs <;> norm_num,?_ ,?_⟩
    · intro y hy
      have hyx : y=x := by simpa [f] using hy
      subst y
      exact (graph.mem_ballF graph_connected).mpr (by simp [graph.dist_self'])
    · calc
        _ ≤ 2*(graph.m x : ℝ≥0∞) := graph.singleton_energy_le x
        _ ≤ ENNReal.ofReal (144*r^(-(1 : ℝ))) := by
          have hm : (graph.m x : ℝ) ≤ 8 := by
            have h := unitLazy.mass_upper degree_le_four x
            norm_num at h
            exact h
          rw [Real.rpow_neg hr'.le,Real.rpow_one,← ENNReal.ofReal_coe_nnreal]
          rw [← show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by norm_num,← ENNReal.ofReal_mul (by norm_num)]
          apply ENNReal.ofReal_le_ofReal
          rw [← div_eq_mul_inv,le_div_iff₀ hr']
          nlinarith [mul_nonneg (show 0 ≤ (graph.m x : ℝ) by positivity) (show 0 ≤ 6-r by linarith)]
  · have hex : ∃ k : ℕ, r < 18*(3 : ℝ)^k := by
      obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (r/18) (by norm_num : (1 : ℝ) < 3)
      exact ⟨k,by linarith⟩
    let k := Nat.find hex
    have hk : r < 18*(3 : ℝ)^k := Nat.find_spec hex
    have hkr : 6*(3 : ℝ)^k ≤ r := by
      rcases Nat.eq_zero_or_pos k with h | h
      · rw [h,pow_zero]
        linarith
      · have hn := Nat.find_min hex (show k-1 < k by omega)
        have h₃ : (3 : ℝ)^k = (3 : ℝ)^(k-1)*3 := by
          conv_lhs => rw [show k=k-1+1 by omega,pow_succ]
        rw [h₃]
        linarith [le_of_not_gt hn]
    obtain ⟨f,hf,h01,hB,hE⟩ := graph_block_cutoff (p := 2) (by norm_num) (Nat.succ_pos k) x
    have hrad : 2*3^(k+1) ≤ ⌊r⌋₊ := Nat.le_floor (by push_cast; rw [pow_succ]; linarith)
    refine ⟨f,hf x rfl,h01,fun y hy => (graph.mem_ballF graph_connected).mpr
      (((graph.mem_ballF graph_connected).mp (hB y hy)).trans hrad),?_⟩
    rw [graph.NH_one (by norm_num)]
    refine hE.trans (ENNReal.ofReal_le_ofReal ?_)
    norm_num only [show (2 : ℝ)-1=1 by norm_num,Real.rpow_one,show (1 : ℝ)-2 = -1 by norm_num]
    rw [Real.rpow_neg (by positivity),Real.rpow_one,Real.rpow_neg hr'.le,Real.rpow_one,
      ← div_eq_mul_inv,← div_eq_mul_inv]
    apply (div_le_div_iff₀ (by positivity) hr').mpr
    rw [pow_succ]
    linarith

/-- Two-sided sub-Gaussian bounds on the concrete weighted Vicsek graph. -/
theorem graph_subGaussian : graph.SubGaussian volumeDimension walkDimension :=
  graph.subGaussian_of_resistance graph_connected graph_diagLB graph_edgeLB volumeDimension_pos
    (by norm_num : (0 : ℝ) < 1) graph_volGrowth ⟨2,by norm_num,unitLazy.mass_lower⟩
    (unitLazy.pointVoltageBound_one infinite_connected) graph_ball_cutoff
    (show 2 ≤ volumeDimension + 1 by linarith [one_le_volumeDimension])

private theorem volume_of_side (m : ℕ) : ((3 : ℝ)^m)^volumeDimension = (5 : ℝ)^m := by
  rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 3),mul_comm,Real.rpow_mul (by norm_num : (0:ℝ) ≤ 3),
    three_pow_volumeDimension,Real.rpow_natCast]

/-- The Vicsek cutoffs control support mass, norm and energy at arbitrarily large scales. -/
theorem critical_cutoffs {p : ℝ} (hp : 1≤p) :
    ∃ C : ℝ, 0<C ∧ ∀ K : ℝ, ∃ R : ℝ, K≤R ∧ 1≤R ∧ ∃ (f : Vertex → ℝ) (S : Finset Vertex),
      (∀ x, f x≠0 → x∈S) ∧ (∑ x ∈ S,(graph.m x:ℝ))≤C*R^volumeDimension ∧
      2*R^volumeDimension≤∑ x ∈ S,|f x|^p*(graph.m x:ℝ) ∧
      graph.gradNorm p f≤ENNReal.ofReal (C*R^(volumeDimension/p-sigma p volumeDimension)) := by
  have hp' : 0 < p := by linarith
  obtain ⟨_,CV,_,hCV,hvol⟩ := graph.VB_growth_real graph_connected graph_volGrowth
  let A : ℝ := 8*3^(p-1)
  let C : ℝ := max (CV*2^volumeDimension) (A^(1/p))
  have hA : 0 < A := by dsimp [A]; positivity
  have hC : 0 < C := (by positivity : 0 < A^(1/p)).trans_le (le_max_right _ _)
  refine ⟨C,hC,?_⟩
  intro K
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt K (by norm_num : (1:ℝ) < 3)
  let m := k+1
  let R : ℝ := (3 : ℝ)^m
  have hR : 1 ≤ R := one_le_pow₀ (by norm_num)
  have hKR : K ≤ R := hk.le.trans (by dsimp only [R,m]; rw [pow_succ]; linarith [pow_pos (by norm_num : (0:ℝ)<3) k])
  let o : Vertex := ⟨(0,0),⟨0,occupied_origin 0⟩⟩
  obtain ⟨f,hf,_,hB,hE⟩ := graph_block_cutoff hp (Nat.succ_pos k) o
  let S := graph.ballF (2*3^m) o
  refine ⟨R,hKR,hR,f,S,hB,?_,?_,?_⟩
  · have hfloor : ⌊2*R⌋₊ = 2*3^m := by
      rw [show 2*R = ((2*3^m : ℕ) : ℝ) by push_cast; rfl, Nat.floor_natCast]
    have h := (hvol o (2*R) (by linarith)).2
    rw [hfloor,Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity)] at h
    exact h.trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · let T := (cells m).attach.map (vertexEmbedding m)
    have hTV (x : Vertex) (hx : x∈T) : Occupied m x := (mem_points m x).mp hx
    have hblock (x : Vertex) (hx : x ∈ T) : block m x=block m o := by
      have hu := hTV x hx
      change ((x : Cell).1/3^m,(x : Cell).2/3^m) = ((0 : ℕ)/3^m,(0 : ℕ)/3^m)
      rw [Nat.zero_div,Nat.div_eq_of_lt hu.1,Nat.div_eq_of_lt hu.2.1]
    have hTS : T ⊆ S := fun x hx => (graph.mem_ballF graph_connected).mpr
        (dist_le_of_block_step m o x (Or.inl (hblock x hx).symm))
    calc
      _ = ∑ _x ∈ T,(2 : ℝ) := by simp [T,volume_of_side,R,cells_card,mul_comm]
      _ ≤ ∑ x ∈ T, |f x|^p*(graph.m x : ℝ) := by
        apply Finset.sum_le_sum
        intro x hx
        rw [hf x (hblock x hx),abs_one,Real.one_rpow,one_mul]
        exact unitLazy.mass_lower x
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hTS fun _ _ _ => by positivity
  · have he := ENNReal.rpow_le_rpow hE (by positivity : 0 ≤ 1/p)
    have hz : (1-p)/p = volumeDimension/p-sigma p volumeDimension := by unfold sigma; field_simp; ring
    change (graph.gradNorm p f ^ p) ^ (1 / p) ≤ ENNReal.ofReal (A * R^(1-p)) ^ (1/p) at he
    rw [← ENNReal.rpow_mul,mul_one_div_cancel hp'.ne',ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),Real.mul_rpow hA.le (by positivity),
      ← Real.rpow_mul (by positivity), show (1-p)*(1/p)=(1-p)/p by ring,hz] at he
    exact he.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))

/-- The two critical exponents for every finite `p ≥ 1` on the Vicsek graph. -/
theorem graph_critical {p : ℝ} (hp : 1 ≤ p) :
    WeakMonotone graph.m graph.heatK p (sigma p volumeDimension / walkDimension) ∧
      graph.critH p = sigma p volumeDimension / walkDimension ∧
      graph.BallAdmissible p (sigma p volumeDimension) ∧ graph.critB p = sigma p volumeDimension ∧
      ∃ C : ℝ≥0, ∀ f : Vertex → ℝ, MemEllp graph.m p f → ∀ r s : ℝ, 1 ≤ s → s ≤ r →
        ENNReal.ofReal (s ^ sigma p volumeDimension) * graph.Bfun p r f ≤
          C * ENNReal.ofReal (r ^ sigma p volumeDimension) * graph.Bfun p s f := by
  obtain ⟨C,hC,H⟩ := critical_cutoffs hp
  exact graph.critical_vicsek_type graph_connected graph_diagLB graph_subGaussian hp
    (c := 2) (Cc := C) (by norm_num) hC H

set_option maxHeartbeats 600000 in
/-- Sharpness of the supported inequality on the Vicsek graph. -/
theorem supported_exponent_lower {p e : ℝ} (hp : 1≤p)
    (h : ∃ K : ℝ, 0≤K ∧ ∀ (f : Vertex → ℝ) (S : Finset Vertex), (∀ x, f x≠0 → x∈S) →
      (∑ x ∈ S,|f x|^p*(graph.m x:ℝ))^(1/p)≤
        K*(∑ x ∈ S,(graph.m x:ℝ))^e*(graph.gradNorm p f).toReal) :
    sigma p volumeDimension/volumeDimension≤e := by
  obtain ⟨K,hK,H⟩ := h
  obtain ⟨C,hC,U⟩ := critical_cutoffs hp
  have hp0 : 0<p := by linarith
  let df := volumeDimension
  have hdf : 0<df := volumeDimension_pos
  let σ := sigma p df
  have hσ : 0<σ := by
    unfold σ sigma
    linarith [div_nonneg (sub_nonneg.mpr one_le_volumeDimension) hp0.le]
  let q := max e 0
  have hq : 0≤q := le_max_right _ _
  suffices hh : σ/df≤q by
    exact le_of_not_gt fun hlt => ((max_lt_iff.mpr ⟨hlt,div_pos hσ hdf⟩).not_ge hh)
  by_contra! hlt
  let δ := σ-df*q
  have hδ : 0<δ := by
    have H := (lt_div_iff₀ hdf).mp hlt
    dsimp [δ]
    linarith
  let B := K*C^q*C
  have hB : 0≤B := by positivity
  obtain ⟨R,hRlarge,hR,f,S,hS,hSm,hSp,hE⟩ := U ((B+1)^(1/δ))
  have hr : 0<R := by linarith
  have hSp' : 0<∑ x ∈ S,|f x|^p*(graph.m x:ℝ) := (by positivity : 0<2*R^df).trans_le hSp
  have hSne : S.Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty.mp hn,Finset.sum_empty] at hSp'
    exact (lt_irrefl _ hSp')
  let M := ∑ x ∈ S,(graph.m x:ℝ)
  have hM : 1≤M := by
    obtain ⟨x,hx⟩ := hSne
    have hm : (graph.m x : ℝ) ≤ M :=
      Finset.single_le_sum (f := fun y : Vertex => (graph.m y : ℝ))
        (fun _ _ => by positivity) hx
    exact ((by norm_num : (1:ℝ)≤2).trans (unitLazy.mass_lower x)).trans hm
  have hE' : (graph.gradNorm p f).toReal≤C*R^(df/p-σ) :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hE
  have hLower : R^(df/p)≤(∑ x ∈ S,|f x|^p*(graph.m x:ℝ))^(1/p) := by
    rw [show df/p=df*(1/p) by ring, Real.rpow_mul hr.le]
    exact Real.rpow_le_rpow (by positivity)
      ((le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ)≤2)).trans hSp)
      (by positivity : 0 ≤ 1/p)
  have hMe : M^e≤(C*R^df)^q :=
    (Real.rpow_le_rpow_of_exponent_le hM (le_max_left _ _)).trans
      (Real.rpow_le_rpow (by linarith) hSm hq)
  have hUp := (H f S hS).trans (mul_le_mul (mul_le_mul_of_nonneg_left hMe hK) hE'
    ENNReal.toReal_nonneg (by positivity))
  have hPow : R^(df/p)≤B*R^(df/p-δ) := by
    refine (hLower.trans hUp).trans_eq ?_
    rw [Real.mul_rpow hC.le (by positivity),← Real.rpow_mul hr.le]
    dsimp only [B,δ]
    rw [show K*(C^q*R^(df*q))*(C*R^(df/p-σ)) =
      (K*C^q*C)*(R^(df*q)*R^(df/p-σ)) by ring,← Real.rpow_add hr]
    congr 2
    ring
  have hδR : B+1≤R^δ := by
    have h := Real.rpow_le_rpow (by positivity) hRlarge hδ.le
    rwa [← Real.rpow_mul (by positivity),one_div_mul_cancel hδ.ne',Real.rpow_one] at h
  have hh : R^δ≤B := by
    apply (mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos hr (df/p-δ))).mp
    rw [← Real.rpow_add hr,show df/p-δ+δ=df/p by ring]
    simpa only [mul_comm B] using hPow
  linarith

end WeakMono.Vicsek
