import WeakMono.GasketVoltage
import WeakMono.CarpetBallCutoff

/-! Compactly supported gasket cutoffs with the resistance energy scale. -/

open scoped Classical BigOperators NNReal ENNReal

noncomputable section

namespace WeakMono.Gasket

private theorem energy_const (n : ℕ) (c : ℝ) : energy n (fun _ => c) = 0 := by
  simp [energy,triangle]

private theorem exists_harmonic_constant (n : ℕ) (a b c : ℝ) :
    ∃ f : Cell → ℝ, f (0,0)=a ∧ f (2^n,0)=b ∧ f (0,2^n)=c ∧
      energy n f=conductanceScale^n*triangle a b c ∧ (a=b → a=c → ∀ u, f u=a) := by
  by_cases h : a=b ∧ a=c
  · obtain ⟨rfl,rfl⟩ := h
    exact ⟨fun _ => a,rfl,rfl,rfl,by simp [energy_const,triangle],fun _ _ _ => rfl⟩
  · obtain ⟨f,h₀,h₁,h₂,hE⟩ := exists_harmonic n a b c
    exact ⟨f,h₀,h₁,h₂,hE,fun h₁ h₂ _ => (h ⟨h₁,h₂⟩).elim⟩

private theorem join_zero (m : ℕ) (a : Cell) :
    join m a (0,0) = (a.1*2^m,a.2*2^m) := by simp [DigitCells.join]

private theorem join_east_corner (m : ℕ) (a : Cell) :
    join m a (2^m,0)=join m (east a) (0,0) := by
  apply Prod.ext <;> simp [DigitCells.join,east,add_mul]

private theorem join_north_corner (m : ℕ) (a : Cell) :
    join m a (0,2^m)=join m (north a) (0,0) := by
  apply Prod.ext <;> simp [DigitCells.join,north,add_mul]

private theorem block_join_zero (m : ℕ) (a : Cell) :
    DigitCells.block 2 m (join m a (0,0))=a :=
  DigitCells.block_join (by decide) a (0,0) (by positivity) (by positivity)

private theorem local_cast_corner {m : ℕ} {a s : Cell} (hs : s∈cornerSet a 1) :
    ∃ u, InCell m u ∧ join m a u=join m s (0,0) := by
  simp only [cornerSet,Finset.mem_insert,Finset.mem_singleton] at hs
  obtain ⟨h0,h1,h2⟩ := corner_inCell m
  rcases hs with rfl|rfl|rfl
  · exact ⟨(0,0),h0,rfl⟩
  · exact ⟨(2^m,0),h1,join_east_corner m a⟩
  · exact ⟨(0,2^m),h2,join_north_corner m a⟩

private theorem commonCorner_mem_window {a b s : Cell} (ha : s∈cornerSet a 1) (hb : s∈cornerSet b 1) :
    a∈Carpet.blockWindow b := by
  have H (a s : Cell) (h : s∈cornerSet a 1) :
      a.1≤s.1 ∧ s.1≤a.1+1 ∧ a.2≤s.2 ∧ s.2≤a.2+1 := by
    simp only [cornerSet,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl|rfl <;> simp [east,north]
  obtain ⟨h₁,h₂,h₃,h₄⟩ := H a s ha
  obtain ⟨h₅,h₆,h₇,h₈⟩ := H b s hb
  simp only [Carpet.blockWindow,Finset.mem_product,Finset.mem_Icc]
  omega

private theorem energy_mono {l n : ℕ} (h : l≤n) (f : Cell → ℝ) : energy l f ≤ energy n f := by
  unfold energy
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun a ha => DigitCells.mem_cells.mpr (anchored_mono h (DigitCells.mem_cells.mp ha)))
    (fun a _ _ => triangle_nonneg _ _ _)

/-- A plateau covering one cell with harmonic interpolation in the
cells that share one of its outer vertices. -/
theorem graph_dyadic_cutoff (m : ℕ) (x : Vertex) :
    ∃ f : Vertex → ℝ, f x=1 ∧ (∀ y, 0≤f y ∧ f y≤1) ∧
      (∀ y, f y≠0 → y∈graph.ballF (2*2^m) x) ∧
      graph.NH 2 1 f ^ (2 : ℝ) ≤ ENNReal.ofReal (54*conductanceScale^m) := by
  obtain ⟨b,u,hb,hu,hx⟩ := exists_macro m x
  let V (s : Cell) : ℝ := if s∈cornerSet b 1 then 1 else 0
  let val (y : Cell) : ℝ := V (DigitCells.block 2 m y)
  choose g h0 h1 h2 hE hconst using fun a : Cell =>
    exists_harmonic_constant m (V a) (V (east a)) (V (north a))
  have hval (a : Cell) (_ : ∃ n, Anchored n a) (s : Cell) (hs : s∈cornerSet (0,0) (2^m)) :
      g a s=val (join m a s) := by
    simp only [cornerSet,Finset.mem_insert,Finset.mem_singleton,east,north,zero_add] at hs
    dsimp only [val]
    rcases hs with rfl|rfl|rfl
    · rw [block_join_zero,h0]
    · rw [join_east_corner,block_join_zero,h1]
    · rw [join_north_corner,block_join_zero,h2]
  obtain ⟨F,hF,hF₀⟩ := exists_pasted (fun a => ∃ n, Anchored n a) g val hval
  let f : Vertex → ℝ := fun y => F y
  let fc : Vertex → ℝ := fun y => Carpet.clip01 (f y)
  have hvb : V b=1 := ite_eq_left (by simp [cornerSet])
  have hvbe : V (east b)=1 := ite_eq_left (by simp [cornerSet])
  have hvbn : V (north b)=1 := ite_eq_left (by simp [cornerSet])
  have hfx : f x=1 := by
    change F x=1
    rw [← hx,hF b hb u hu,hconst b (hvb.trans hvbe.symm) (hvb.trans hvbn.symm),hvb]
  refine ⟨fc,by simp [fc,hfx,Carpet.clip01],
    fun y => ⟨le_min (le_max_right _ _) zero_le_one,min_le_right _ _⟩,?_ ,?_⟩
  · intro y hy
    have H : F y≠0 := by
      intro he
      exact hy (by simp [fc,f,he,Carpet.clip01])
    have hex : ∃ a s : Cell, (∃ n, Anchored n a) ∧ InCell m s ∧ join m a s=(y : Cell) := by
      by_contra hn
      exact H (hF₀ y hn)
    obtain ⟨a,s,ha,hs,hy'⟩ := hex
    have hgs : g a s≠0 := fun h => H (hy' ▸ (hF a ha s hs).trans h)
    have hshare : ∃ z, z∈cornerSet a 1 ∧ z∈cornerSet b 1 := by
      by_contra hn
      have hv (z : Cell) (hz : z∈cornerSet a 1) : V z=0 :=
        ite_eq_right fun hz' => hn ⟨z,hz,hz'⟩
      have hA := hv a (by simp [cornerSet])
      have hB := hv (east a) (by simp [cornerSet])
      have hC := hv (north a) (by simp [cornerSet])
      exact hgs ((hconst a (hA.trans hB.symm) (hA.trans hC.symm) s).trans hA)
    obtain ⟨z,hza,hzb⟩ := hshare
    obtain ⟨p,hp,hep⟩ := local_cast_corner hzb (m := m)
    obtain ⟨q,hq,heq⟩ := local_cast_corner hza (m := m)
    let w := place m b hb p hp
    have hdist₁ := cellDistance_le (y := w) hb hu hp hx rfl
    have hdist₂ := cellDistance_le (x := w) ha hq hs (heq.trans hep.symm) hy'
    exact (graph.mem_ballF graph_connected).mpr
      ((graph.dist_triangle graph_connected x w y).trans (by omega))
  · have hstage (n : ℕ) : energy (n+m) F≤27*conductanceScale^m := by
      rw [energy_split]
      have hloc (a : Cell) (ha : a∈anchors n) :
          energy m (F ∘ join m a) ≤ if a∈Carpet.blockWindow b then 3*conductanceScale^m else 0 := by
        have he : energy m (F ∘ join m a)=energy m (g a) :=
          energy_eq_of_agree (fun z hz => hF a ⟨n,DigitCells.mem_cells.mp ha⟩ z hz)
        rw [he,hE a]
        by_cases H : a∈Carpet.blockWindow b
        · rw [ite_eq_left H,mul_comm 3]
          apply mul_le_mul_of_nonneg_left _ (pow_nonneg conductanceScale_pos.le m)
          unfold triangle
          dsimp only [V]
          split_ifs <;> norm_num
        · rw [ite_eq_right H]
          have hv (z : Cell) (hz : z∈cornerSet a 1) : V z=0 := by
            exact ite_eq_right fun he => H (commonCorner_mem_window hz he)
          rw [hv a (by simp [cornerSet]),hv (east a) (by simp [cornerSet]),
            hv (north a) (by simp [cornerSet])]
          norm_num [triangle]
      calc
        _ ≤ ∑ a ∈ anchors n, if a∈Carpet.blockWindow b then 3*conductanceScale^m else 0 :=
          Finset.sum_le_sum hloc
        _ = (((anchors n).filter (fun a => a∈Carpet.blockWindow b)).card : ℝ)*(3*conductanceScale^m) := by
          rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
        _ ≤ _ := by
          have hcard : ((anchors n).filter (fun a => a∈Carpet.blockWindow b)).card≤9 :=
            (Finset.card_le_card fun _ h => (Finset.mem_filter.mp h).2).trans (Carpet.blockWindow_card b)
          have hh : (((anchors n).filter (fun a => a∈Carpet.blockWindow b)).card : ℝ)≤9 := by
            exact_mod_cast hcard
          nlinarith only [mul_le_mul_of_nonneg_right hh (mul_nonneg (by norm_num : (0:ℝ)≤3) (pow_nonneg conductanceScale_pos.le m))]
    have hfull (n : ℕ) : energy n F≤27*conductanceScale^m := by
      by_cases hn : m≤n
      · have h := hstage (n-m)
        rwa [show n-m+m=n by omega] at h
      · exact (energy_mono (by omega : n≤0+m) F).trans (hstage 0)
    have hfE : graph.NH 2 1 f ^ (2 : ℝ) ≤ ENNReal.ofReal (54*conductanceScale^m) := by
      rw [graph_NH_energy]
      have h : (⨆ n, ENNReal.ofReal (energy n F)) ≤ ENNReal.ofReal (27*conductanceScale^m) :=
        iSup_le fun n => ENNReal.ofReal_le_ofReal (hfull n)
      exact (mul_le_mul_right h 2).trans_eq (by
        rw [← show ENNReal.ofReal (2 : ℝ)=2 by norm_num,← ENNReal.ofReal_mul (by norm_num)]
        ring_nf)
    rw [graph.NH_one (by norm_num)] at hfE ⊢
    exact (ENNReal.rpow_le_rpow
      (graph.gradNorm_le_of_abs_le (by norm_num) (u := fc) (v := f) fun v w => Carpet.abs_clip01_sub _ _)
      (by norm_num : (0 : ℝ)≤2)).trans hfE

/-- At every radius at least one, a unit cutoff has the resistance energy scale. -/
theorem graph_ball_cutoff : graph.BallCutoffBound resistanceExponent := by
  refine ⟨54*(4:ℝ)^resistanceExponent,by positivity,?_⟩
  intro x r hr
  have hr' : 0 < r := by linarith
  by_cases hs : r<2
  · let f : Vertex → ℝ := fun y => if y=x then 1 else 0
    refine ⟨f,by simp [f],fun y => by dsimp only [f]; split_ifs <;> norm_num,?_ ,?_⟩
    · intro y hy
      have he : y=x := by simpa [f] using hy
      subst y
      exact (graph.mem_ballF graph_connected).mpr (by simp [graph.dist_self'])
    · calc
        _ ≤ 2*(graph.m x : ℝ≥0∞) := graph.singleton_energy_le x
        _ ≤ ENNReal.ofReal (54*4^resistanceExponent*r^(-resistanceExponent)) := by
          have hM : (graph.m x : ℝ)≤18 := by
            have h := unitLazy.mass_upper degree_le_nine x
            norm_num at h
            exact h
          rw [Real.rpow_neg hr'.le,← div_eq_mul_inv,← ENNReal.ofReal_coe_nnreal]
          rw [← show ENNReal.ofReal (2 : ℝ)=2 by norm_num,← ENNReal.ofReal_mul (by norm_num)]
          apply ENNReal.ofReal_le_ofReal
          apply (le_div_iff₀ (by positivity)).mpr
          have hpow := Real.rpow_le_rpow hr'.le (by linarith : r≤4) resistanceExponent_pos.le
          nlinarith only [mul_le_mul_of_nonneg_right hM (Real.rpow_nonneg hr'.le resistanceExponent),
            hpow,Real.rpow_nonneg (by norm_num : (0 : ℝ)≤4) resistanceExponent]
  · have hex : ∃ k : ℕ, r<4*(2:ℝ)^k := by
      obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (r/4) (by norm_num : (1:ℝ)<2)
      exact ⟨k,by linarith⟩
    let k := Nat.find hex
    have hk : r<4*(2:ℝ)^k := Nat.find_spec hex
    have hkr : 2*(2:ℝ)^k≤r := by
      rcases Nat.eq_zero_or_pos k with h | h
      · rw [h,pow_zero]
        linarith
      · have hn := Nat.find_min hex (show k-1<k by omega)
        have he : (2:ℝ)^k=(2:ℝ)^(k-1)*2 := by
          conv_lhs => rw [show k=k-1+1 by omega,pow_succ]
        rw [he]
        linarith [le_of_not_gt hn]
    have hrad : 2*2^k≤⌊r⌋₊ := Nat.le_floor (by exact_mod_cast hkr)
    obtain ⟨f,hf,h01,hB,hE⟩ := graph_dyadic_cutoff k x
    refine ⟨f,hf,h01,fun y hy => (graph.mem_ballF graph_connected).mpr
      (((graph.mem_ballF graph_connected).mp (hB y hy)).trans hrad),hE.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    have h := Real.rpow_le_rpow hr'.le hk.le resistanceExponent_pos.le
    rw [Real.mul_rpow (by norm_num : (0:ℝ)≤4) (by positivity),← resistanceScale_pow_eq] at h
    rw [conductanceScale_eq_inv,inv_pow,Real.rpow_neg hr'.le,← div_eq_mul_inv,← div_eq_mul_inv]
    exact (div_le_div_iff₀ (pow_pos resistanceScale_pos _) (by positivity)).mpr (by linarith)

end WeakMono.Gasket
