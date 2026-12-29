import WeakMono.Basic

/-!
# Resistance estimates under sub-Gaussian bounds

The upper estimate follows by telescoping averages of a voltage on balls. The estimate is expressed variationally as a bound on
point evaluations in terms of edge energy.
-/

open scoped BigOperators NNReal ENNReal

namespace WeakMono.WeightedGraph

variable {V : Type} [DecidableEq V] (G : WeightedGraph V)

open scoped Classical in
/-- The quadratic time comparison holds for arbitrary voltages, by applying
it to expanding finite reflecting restrictions. -/
theorem NH_two_sq_le_general (n : ℕ) (f : V → ℝ) :
    G.NH 2 n f ^ (2 : ℝ) ≤ n * G.NH 2 1 f ^ (2 : ℝ) := by
  let J (j : ℕ) (e : V × V) : ℝ≥0∞ :=
    ENNReal.ofReal |f e.1-f e.2|^(2 : ℝ)*(G.transN j e.1 e.2 : ℝ≥0∞)*G.m e.1
  have he (j : ℕ) : G.NH 2 j f ^ (2 : ℝ) = ∑' e : V × V,J j e := by
    rw [G.NH_rpow_eq (by norm_num),tsum_prod']
    simp only [J,G.heatK_mul_m_mul_m,mul_assoc]
  rw [he n,tsum_eq_iSup_sum' (fun S : Finset V => S ×ˢ S)]
  · apply iSup_le
    intro S
    let D := S.biUnion (G.reachUpTo (n+1))
    let H := G.restrict D
    let g : ↥D → ℝ := f ∘ Subtype.val
    have hD (x : V) (hx : x∈S) (y : V) (hy : y∈G.reachUpTo (n+1) x) : y∈D :=
      Finset.mem_biUnion.mpr ⟨x,hx,hy⟩
    have hSD : S ⊆ D := fun x hx => hD x hx x (G.self_mem_reachUpTo _ x)
    let E : ↥D × ↥D ↪ V × V :=
      ⟨fun q => (q.1,q.2),fun q r h => Prod.ext (Subtype.ext (congrArg Prod.fst h))
        (Subtype.ext (congrArg Prod.snd h))⟩
    let L (j : ℕ) (e : ↥D × ↥D) : ℝ≥0∞ :=
      ENNReal.ofReal |g e.1-g e.2|^(2 : ℝ)*(H.transN j e.1 e.2 : ℝ≥0∞)*H.m e.1
    have hH (j : ℕ) : H.NH 2 j g ^ (2 : ℝ) = ∑' e : ↥D × ↥D,L j e := by
      rw [H.NH_rpow_eq (by norm_num),tsum_prod']
      simp only [L,H.heatK_mul_m_mul_m,mul_assoc]
    have hn (a b : ↥D) (hb : (b : V)∈S) : L n (a,b)=J n (a,b) := by
      dsimp only [L,J,H,g,Function.comp_apply]
      rw [G.restrict_m,G.restrict_transN_eq_of_mem D S n hD le_rfl a b hb]
    have h1 (a b : ↥D) : L 1 (a,b)=J 1 (a,b) := by
      dsimp only [L,J,H,g,Function.comp_apply]
      by_cases h : a=b
      · subst b
        simp
      · have hv : (a : V) ≠ (b : V) := fun h' => h (Subtype.ext h')
        rw [mul_assoc,mul_assoc,← ENNReal.coe_mul,← ENNReal.coe_mul,
          (G.restrict D).transN_one,G.transN_one,
          mul_comm ((G.restrict D).trans a b),mul_comm (G.trans (a : V) (b : V)),
          (G.restrict D).m_mul_trans,G.m_mul_trans]
        change _ * (G.restrictC D a b : ℝ≥0∞) = _ * (G.c a b : ℝ≥0∞)
        rw [restrictC,ite_eq_right hv]
    have hNS : (∑ e ∈ S ×ˢ S,J n e) ≤ H.NH 2 n g ^ (2 : ℝ) := by
      rw [Finset.sum_product,hH,tsum_prod']
      let s : Finset ↥D := D.attach.filter (fun x : ↥D => (x : V)∈S)
      have hs : s.map ⟨Subtype.val,Subtype.val_injective⟩ = S := by
        ext x
        rw [Finset.mem_map]
        constructor
        · rintro ⟨a,ha,rfl⟩
          exact (Finset.mem_filter.mp ha).2
        · intro hx
          exact ⟨⟨x,hSD hx⟩,Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,hx⟩,rfl⟩
      rw [← hs]
      simp only [Finset.sum_map,Function.Embedding.coeFn_mk]
      refine (Finset.sum_le_sum fun a ha => ?_).trans (sum_le_tsum s)
      refine (Finset.sum_le_sum fun b hb => (hn a b (Finset.mem_filter.mp hb).2).symm.le).trans (sum_le_tsum s)
    have h1S : H.NH 2 1 g ^ (2 : ℝ) ≤ G.NH 2 1 f ^ (2 : ℝ) := by
      rw [hH,he]
      have h : (∑' e : ↥D × ↥D,L 1 e) = ∑' e : ↥D × ↥D,J 1 (E e) :=
        tsum_congr fun ⟨a,b⟩ => h1 a b
      rw [h]
      exact tsum_comp_le_tsum_of_injective E.injective (J 1)
    exact hNS.trans ((H.NH_two_sq_le n g).trans (mul_le_mul_right h1S _))
  · intro s
    exact ⟨s.image Prod.fst ∪ s.image Prod.snd,fun e he => Finset.mem_product.mpr
      ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ he),
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ he)⟩⟩

omit [DecidableEq V] in
private theorem finite_pair_energy_le (S T : Finset V) {r : ℝ} (f : V → ℝ)
    (hr : ∀ x ∈ S, ∀ y ∈ T, (G.dist x y : ℝ) ≤ r) :
    ENNReal.ofReal (∑ x ∈ S, ∑ y ∈ T, (f x - f y)^2 * ((G.m x : ℝ) * G.m y)) ≤
      G.Xfun 2 r f := by
  have hf (x y : V) : ENNReal.ofReal ((f x-f y)^2 * ((G.m x : ℝ)*G.m y)) =
      ENNReal.ofReal |f x-f y| ^ (2 : ℝ) * ((G.m x : ℝ≥0∞)*G.m y) := by
    rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs,
      ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]
  rw [ENNReal.ofReal_sum_of_nonneg (by intros; positivity)]
  refine (Finset.sum_le_sum fun x hx => ?_).trans (sum_le_tsum S)
  rw [ENNReal.ofReal_sum_of_nonneg (by intros; positivity)]
  refine (Finset.sum_le_sum fun y hy => ?_).trans (sum_le_tsum T)
  rw [hf, ite_eq_left (hr x hx y hy)]

private theorem jensen_avgB_pair_two (hconn : G.Connected) (s t : ℕ) (x y : V) (f : V → ℝ) :
    (G.avgB s x f - G.avgB t y f)^2 ≤
      (∑ u ∈ G.ballF s x, ∑ v ∈ G.ballF t y, (f u - f v)^2 * ((G.m u : ℝ) * G.m v)) /
        (G.VB s x * G.VB t y) := by
  have hVx := G.VB_pos hconn s x
  have hVy := G.VB_pos hconn t y
  let S := G.ballF s x
  let T := G.ballF t y
  let w : V × V → ℝ := fun q => (G.m q.1 : ℝ) * G.m q.2
  let c : V × V → ℝ := fun q => f q.1 - f q.2
  have hW : ∑ q ∈ S ×ˢ T, w q = G.VB s x * G.VB t y := by
    rw [Finset.sum_product]
    change (∑ u ∈ S, ∑ v ∈ T, (G.m u : ℝ)*G.m v) =
      (∑ u ∈ S, (G.m u : ℝ)) * (∑ v ∈ T, (G.m v : ℝ))
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun u _ => (Finset.mul_sum T _ _).symm
  have he : G.avgB s x f - G.avgB t y f = (∑ q ∈ S ×ˢ T, w q * c q) / (G.VB s x * G.VB t y) := by
    rw [Finset.sum_product, avgB, avgB, div_sub_div _ _ hVx.ne' hVy.ne']
    congr 1
    change (∑ u ∈ S, f u * (G.m u : ℝ)) * (∑ v ∈ T, (G.m v : ℝ)) -
      (∑ u ∈ S, (G.m u : ℝ)) * (∑ v ∈ T, f v * (G.m v : ℝ)) =
      ∑ u ∈ S, ∑ v ∈ T, (G.m u : ℝ)*G.m v*(f u-f v)
    simp only [mul_sub, Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ => by ring
    · rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ => by ring
  have hj := jensen_avg (S ×ˢ T) w c (fun _ _ => by dsimp [w]; positivity)
    (by rw [hW]; positivity) (show (1 : ℝ) ≤ 2 by norm_num)
  rw [hW, ← he, Real.rpow_two, sq_abs, Finset.sum_product] at hj
  refine hj.trans_eq ?_
  congr 1
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  simp only [c, w, Real.rpow_two, sq_abs]
  ring

private theorem avgB_zero (hconn : G.Connected) (x : V) (f : V → ℝ) : G.avgB 0 x f = f x := by
  have hball : G.ballF 0 x = {x} := by
    ext y
    rw [G.mem_ballF hconn, Finset.mem_singleton, Nat.le_zero, dist, hconn.dist_eq_zero_iff]
    exact eq_comm
  have hm : (G.m x : ℝ) ≠ 0 := by exact_mod_cast (G.m_pos x).ne'
  simp [avgB, VB, hball, hm]

private theorem VB_zero (hconn : G.Connected) (x : V) : G.VB 0 x = G.m x := by
  have hball : G.ballF 0 x = {x} := by
    ext y
    rw [G.mem_ballF hconn, Finset.mem_singleton, Nat.le_zero, dist, hconn.dist_eq_zero_iff]
    exact eq_comm
  simp [VB, hball]

private theorem Xfun_two_uniform {df dw c₃ c₄ : ℝ} (hdf : 0 < df) (hdw2 : 2 ≤ dw)
    (h3 : 0 < c₃) (h4 : 0 < c₄) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (V : Type) [DecidableEq V] (G : WeightedGraph V) (c₁ c₂ : ℝ),
      G.DiagLB ε → G.SubGaussianWith df dw c₁ c₂ c₃ c₄ → ∀ (r : ℝ), 1 ≤ r → ∀ f : V → ℝ,
      ∀ E : ℝ, 0 ≤ E → G.NH 2 1 f ^ (2 : ℝ) ≤ ENNReal.ofReal E →
        G.Xfun 2 r f ≤ ENNReal.ofReal (K * r^(dw+df) * E) := by
  obtain ⟨c,hc,hX'⟩ := Xfun_le_NH_two_mul_uniform hdf hdw2 h3 h4 hε
  have hdw : 0 < dw := by linarith
  refine ⟨4*2^(df/dw)/c,by positivity,?_⟩
  intro V _ G c₁ c₂ hLB hSG r hr f E hE henergy
  have hX := hX' V G c₁ c₂ hLB hSG
  have hr' : 0 < r := by linarith
  have hp : 1 ≤ r^dw := Real.one_le_rpow hr hdw.le
  let n := ⌈r^dw⌉₊
  have hn : r^dw ≤ (n : ℝ) := Nat.le_ceil _
  have hn₂ : (n : ℝ) ≤ 2*r^dw := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ r^dw by positivity)
    change (n : ℝ) < r^dw+1 at h
    linarith
  have hn' : 1 ≤ n := by exact_mod_cast hp.trans hn
  let ρ := (n : ℝ)^(1/dw)
  have hrρ : r ≤ ρ := by
    have h := Real.rpow_le_rpow (by positivity) hn (by positivity : 0 ≤ 1/dw)
    rwa [← Real.rpow_mul hr'.le, mul_one_div_cancel hdw.ne', Real.rpow_one] at h
  have hρ : 0 < ρ := hr'.trans_le hrρ
  have hρdf : ρ^df ≤ 2^(df/dw)*r^df := by
    dsimp only [ρ]
    rw [← Real.rpow_mul (Nat.cast_nonneg n), show 1 / dw * df = df/dw by ring]
    calc
      _ ≤ (2*r^dw)^(df/dw) := Real.rpow_le_rpow (Nat.cast_nonneg n) hn₂ (by positivity)
      _ = _ := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity : 0 ≤ r^dw),
          ← Real.rpow_mul hr'.le, mul_div_cancel₀ _ hdw.ne']
  calc
    _ ≤ G.Xfun 2 ρ f := G.Xfun_mono hrρ f
    _ ≤ ENNReal.ofReal ((c * ρ^(-df))⁻¹) * G.NH 2 (2*n) f ^ (2 : ℝ) := hX n hn' 2 (by norm_num) f
    _ ≤ ENNReal.ofReal ((c * ρ^(-df))⁻¹) * ((↑(2*n) : ℝ≥0∞) * ENNReal.ofReal E) := by
      apply mul_le_mul_right
      refine (show G.NH 2 (2*n) f ^ (2 : ℝ) ≤ (↑(2*n) : ℝ≥0∞) * G.NH 2 1 f ^ (2 : ℝ) by
        exact G.NH_two_sq_le_general (2*n) f).trans ?_
      gcongr
    _ ≤ _ := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg (2*n)),
        ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have he : (c * ρ^(-df))⁻¹ = ρ^df / c := by
        rw [Real.rpow_neg hρ.le, mul_inv_rev, inv_inv, div_eq_mul_inv]
      have hn₂' : (↑(2*n) : ℝ) ≤ 4*r^dw := by push_cast; linarith
      calc
        _ = ρ^df / c * (↑(2*n) * E) := by rw [he]
        _ ≤ (2^(df/dw)*r^df)/c*(4*r^dw*E) := by
          exact mul_le_mul (div_le_div_of_nonneg_right hρdf hc.le)
            (mul_le_mul_of_nonneg_right hn₂' hE) (by positivity) (by positivity)
        _ = _ := by rw [Real.rpow_add hr']; ring

end WeakMono.WeightedGraph

namespace WeakMono.WeightedGraph

variable {V : Type} [DecidableEq V] (G : WeightedGraph V)

/-- The sub-Gaussian point-resistance upper bound in voltage form. Here `E`
bounds the directed energy, which counts both orientations of each edge. The
constant depends only on the exponents and the constants in (LB) and (SG). -/
theorem point_resistance_upper_uniform {df dw c₁ c₂ c₃ c₄ : ℝ} (hdf : 0 < df) (hdw : 2 ≤ dw)
    (h1 : 0 < c₁) (h2 : 0 < c₂) (h3 : 0 < c₃) (h4 : 0 < c₄) {ε : ℝ≥0} (hε : 0 < ε)
    (hdfw : df < dw) :
    ∃ C : ℝ, 0 < C ∧ ∀ (V : Type) [DecidableEq V] (G : WeightedGraph V),
      G.Connected → G.DiagLB ε → G.SubGaussianWith df dw c₁ c₂ c₃ c₄ →
      ∀ (f : V → ℝ), ∀ E : ℝ, 0 ≤ E →
      G.NH 2 1 f ^ (2 : ℝ) ≤ ENNReal.ofReal E → ∀ x y,
        (f x - f y)^2 ≤ C * (G.dist x y : ℝ)^(dw-df) * E := by
  obtain ⟨K,hK,hpair'⟩ := Xfun_two_uniform hdf hdw h3 h4 hε
  obtain ⟨m₀,hm₀,hm'⟩ := mass_lower_uniform (df := df) hdw h1 hε
  obtain ⟨cV,hcV,hV'⟩ := vol_lower_uniform hdf hdw h1 h2 h3 h4 hε
  have hm₀' : 0 < (m₀ : ℝ) := by exact_mod_cast hm₀
  have hcV' : 0 < (cV : ℝ) := by exact_mod_cast hcV
  let ν : ℝ := min (m₀ : ℝ) (cV/(3 : ℝ)^df)
  have hν : 0 < ν := lt_min hm₀' (by positivity)
  let θ := (dw-df)/2
  have hθ : 0 < θ := by dsimp [θ]; linarith
  let B := Real.sqrt (K*3^(dw+df)/ν^2)
  have hB : 0 < B := Real.sqrt_pos.2 (by positivity)
  let η := (2 : ℝ)^(-θ)
  have hη : 0 < η := by dsimp [η]; positivity
  have hη₁ : η < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hθ)
  let A := B/(1-η)
  have hA : 0 < A := div_pos hB (sub_pos.mpr hη₁)
  have hAB : A*η+B = A := by
    dsimp only [A]
    field_simp [show 1-η ≠ 0 by linarith]
    ring
  refine ⟨(2*A+B)^2, by positivity, ?_⟩
  intro V _ G hconn hLB hSG f E hE henergy x y
  have hpair := hpair' V G c₁ c₂ hLB hSG
  have hm := hm' V G c₂ c₃ c₄ hLB hSG
  have hV := hV' V G hLB hSG
  have hVlower (s : ℕ) (hs : 1 ≤ s) (z : V) : (cV : ℝ) * (s : ℝ)^df ≤ G.VB s z := by
    have hv := hV z (s : ℝ) (by exact_mod_cast hs)
    rw [G.Vol_eq_ofReal_VB hconn, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (by positivity)] at hv
    exact (ENNReal.ofReal_le_ofReal_iff (G.VB_pos hconn s z).le).mp hv
  have hvol (r s : ℕ) (hr : 1 ≤ r) (hs : r ≤ 3*s) (z : V) :
      ν * (r : ℝ)^df ≤ G.VB s z := by
    have hsr : (r : ℝ) ≤ 3*(s : ℝ) := by exact_mod_cast hs
    have hh := Real.rpow_le_rpow (by positivity) hsr hdf.le
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) (Nat.cast_nonneg s)] at hh
    calc
      _ ≤ (cV/(3 : ℝ)^df) * (r : ℝ)^df :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ ≤ (cV/(3 : ℝ)^df) * ((3 : ℝ)^df*(s : ℝ)^df) :=
        mul_le_mul_of_nonneg_left hh (by positivity)
      _ = (cV : ℝ)*(s : ℝ)^df := by rw [← mul_assoc, div_mul_cancel₀ _ (by positivity)]
      _ ≤ _ := hVlower s (by omega) z
  have hdiff (r s t : ℕ) (hr : 1 ≤ r) (hsr : s ≤ r) (htr : t ≤ r) (u v : V)
      (huv : G.dist u v ≤ r)
      (hvs : ν*(r : ℝ)^df ≤ G.VB s u) (hvt : ν*(r : ℝ)^df ≤ G.VB t v) :
      |G.avgB s u f - G.avgB t v f| ≤ B * (r : ℝ)^θ * Real.sqrt E := by
    have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
    have hr₃ : (1 : ℝ) ≤ 3 * r := by exact_mod_cast (show 1 ≤ 3*r by omega)
    let F := ∑ a ∈ G.ballF s u, ∑ b ∈ G.ballF t v, (f a-f b)^2 * ((G.m a : ℝ)*G.m b)
    have hF : F ≤ K * (3*(r : ℝ))^(dw+df) * E := by
      apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
      refine (G.finite_pair_energy_le (G.ballF s u) (G.ballF t v) f ?_).trans
        (hpair (3*r) hr₃ f E hE henergy)
      intro a ha b hb
      have hau := (G.mem_ballF hconn).mp ha
      have hbv := (G.mem_ballF hconn).mp hb
      have h₁ := G.dist_triangle hconn a u b
      have h₂ := G.dist_triangle hconn u v b
      rw [G.dist_comm' a u] at h₁
      exact_mod_cast (show G.dist a b ≤ 3*r by omega)
    have hden : 0 < (ν*(r : ℝ)^df)^2 := by positivity
    have hsq : (G.avgB s u f-G.avgB t v f)^2 ≤ (B*(r : ℝ)^θ*Real.sqrt E)^2 := by
      calc
        _ ≤ F / (G.VB s u * G.VB t v) := G.jensen_avgB_pair_two hconn s t u v f
        _ ≤ (K * (3*(r : ℝ))^(dw+df) * E)/(ν*(r : ℝ)^df)^2 := by
          apply div_le_div₀ (by positivity) hF hden
          rw [pow_two]
          exact mul_le_mul hvs hvt (by positivity) (G.VB_pos hconn s u).le
        _ = _ := by
          have hp : ((r : ℝ)^θ)^2 = (r : ℝ)^(dw-df) := by
            rw [← Real.rpow_two, ← Real.rpow_mul hr'.le]
            congr 1
            dsimp [θ]
            ring
          have hpow : (r : ℝ)^(dw-df) * ((r : ℝ)^df)^2 = (r : ℝ)^(dw+df) := by
            rw [pow_two, ← Real.rpow_add hr', ← Real.rpow_add hr']
            congr 1
            ring
          have hB₂ : B^2 = K*3^(dw+df)/ν^2 := Real.sq_sqrt (by positivity)
          rw [mul_pow (ν : ℝ), mul_pow (B*(r : ℝ)^θ), mul_pow B, hB₂, hp, Real.sq_sqrt hE,
            Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hr'.le, ← hpow]
          field_simp [show ((r : ℝ)^df) ≠ 0 by positivity, hν.ne']
    have hnon : 0 ≤ B*(r : ℝ)^θ*Real.sqrt E := by positivity
    rw [← sq_abs (G.avgB s u f-G.avgB t v f)] at hsq
    nlinarith [abs_nonneg (G.avgB s u f - G.avgB t v f)]
  have hcenter (z : V) (r : ℕ) (hr : 1 ≤ r) :
      |f z-G.avgB r z f| ≤ A * (r : ℝ)^θ * Real.sqrt E := by
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
      by_cases h₁ : r = 1
      · subst r
        have hv : ν * (↑(1 : ℕ) : ℝ)^df ≤ G.VB 0 z := by
          rw [G.VB_zero hconn]
          simp only [Nat.cast_one, Real.one_rpow, mul_one]
          exact (min_le_left (m₀ : ℝ) (cV/(3 : ℝ)^df)).trans
            (show (m₀ : ℝ) ≤ G.m z by exact_mod_cast hm z)
        have h := hdiff 1 0 1 le_rfl (by omega) le_rfl z z (by rw [G.dist_self']; omega) hv
          (hvol 1 1 le_rfl (by omega) z)
        rw [G.avgB_zero hconn] at h
        have hBA : B ≤ A := by nlinarith [mul_nonneg hA.le hη.le]
        exact h.trans (by gcongr)
      · let s := r/2
        have hs : 1 ≤ s := by dsimp [s]; omega
        have hsr : s < r := by dsimp [s]; omega
        have hsr₃ : r ≤ 3*s := by dsimp [s]; omega
        have hhalf : (s : ℝ) ≤ (r : ℝ)/2 := by
          have h : (s : ℝ)*2 ≤ r := by exact_mod_cast (show s*2 ≤ r by dsimp [s]; omega)
          linarith
        have hpow : (s : ℝ)^θ ≤ η*(r : ℝ)^θ := by
          have h := Real.rpow_le_rpow (Nat.cast_nonneg s) hhalf hθ.le
          rw [Real.div_rpow hr'.le (by norm_num : (0 : ℝ) ≤ 2)] at h
          dsimp only [η]
          rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), mul_comm, ← div_eq_mul_inv]
          exact h
        calc
          _ ≤ |f z-G.avgB s z f|+|G.avgB s z f-G.avgB r z f| := abs_sub_le _ _ _
          _ ≤ A*(s : ℝ)^θ*Real.sqrt E + B*(r : ℝ)^θ*Real.sqrt E :=
            add_le_add (ih s hsr hs) (hdiff r s r hr hsr.le le_rfl z z (by simp [G.dist_self'])
              (hvol r s hr hsr₃ z) (hvol r r hr (by omega) z))
          _ ≤ A*(η*(r : ℝ)^θ)*Real.sqrt E+B*(r : ℝ)^θ*Real.sqrt E := by gcongr
          _ = _ := by linear_combination (r : ℝ)^θ*Real.sqrt E*hAB
  by_cases hxy : x = y
  · subst y
    rw [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    positivity
  let r := G.dist x y
  have hr : 1 ≤ r := by
    apply Nat.one_le_iff_ne_zero.mpr
    exact fun hz => hxy ((SimpleGraph.Connected.dist_eq_zero_iff hconn).mp hz)
  have h := hdiff r r r hr le_rfl le_rfl x y le_rfl
    (hvol r r hr (by omega) x) (hvol r r hr (by omega) y)
  have ha : |f x-f y| ≤ (2*A+B)*(r : ℝ)^θ*Real.sqrt E := by
    calc
      _ ≤ |f x-G.avgB r x f| + (|G.avgB r x f-G.avgB r y f| + |G.avgB r y f-f y|) := by
        have h₁ := abs_sub_le (f x) (G.avgB r x f) (f y)
        have h₂ := abs_sub_le (G.avgB r x f) (G.avgB r y f) (f y)
        linarith
      _ ≤ A*(r : ℝ)^θ*Real.sqrt E + (B*(r : ℝ)^θ*Real.sqrt E + A*(r : ℝ)^θ*Real.sqrt E) := by
        rw [abs_sub_comm (G.avgB r y f)]
        exact add_le_add (hcenter x r hr) (add_le_add h (hcenter y r hr))
      _ = _ := by ring
  calc
    _ = |f x-f y|^2 := (sq_abs _).symm
    _ ≤ ((2*A+B)*(r : ℝ)^θ*Real.sqrt E)^2 := by gcongr
    _ = _ := by
      have hr' : 0 ≤ (r : ℝ) := by positivity
      rw [mul_pow, mul_pow, Real.sq_sqrt hE, ← Real.rpow_two ((r : ℝ)^θ), ← Real.rpow_mul hr']
      change _ = (2*A+B)^2 * (r : ℝ)^(dw-df) * E
      rw [show θ*2 = dw-df by dsimp [θ]; ring]

/-- The point-resistance upper bound on a fixed graph. -/
theorem point_resistance_upper_general_of_subGaussian (hconn : G.Connected) {ε : ℝ≥0}
    (hLB : G.DiagLB ε) {df dw : ℝ} (hSG : G.SubGaussian df dw) (hdfw : df < dw) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : V → ℝ), ∀ E : ℝ, 0 ≤ E →
      G.NH 2 1 f ^ (2 : ℝ) ≤ ENNReal.ofReal E → ∀ x y,
        (f x - f y)^2 ≤ C * (G.dist x y : ℝ)^(dw-df) * E := by
  obtain ⟨hdf, hdw, c₁, c₂, c₃, c₄, h1, h2, h3, h4, h⟩ := hSG
  obtain ⟨C, hC, H⟩ := point_resistance_upper_uniform hdf hdw h1 h2 h3 h4 hLB.1 hdfw
  exact ⟨C, hC, H V G hconn hLB h⟩

end WeakMono.WeightedGraph
