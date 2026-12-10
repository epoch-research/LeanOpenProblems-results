import Submission.DistanceEstimateImports
import Submission.PhysicalRows
import Submission.LowRankTest
import Submission.StudyPointBound
import Submission.EuclideanBase

/-! # Distance Endpoint and its supporting estimates -/

section File_GridUpper
/-  # The integer-grid upper bound on the minimum number of distinct distances -/
open scoped EuclideanGeometry
namespace Erdos1083
private def gridEmb (d k : ℕ) : (Fin d → Fin (k+1)) ↪ ℝ^d where
  toFun a := WithLp.toLp 2 (fun i ↦ ((a i).val : ℝ))
  inj' := by
    intro a b h
    have h' := WithLp.toLp_injective 2 h
    funext i
    apply Fin.ext
    exact_mod_cast congrFun h' i
private lemma cast_nat_dist (a b : ℕ) : dist (a : ℝ) (b : ℝ) = (Nat.dist a b : ℝ) := by
  rw [Real.dist_eq]
  rcases le_total a b with hab | hba
  · rw [Nat.dist_eq_sub_of_le hab, Nat.cast_sub hab, abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hab))]
    ring
  · rw [Nat.dist_eq_sub_of_le_right hba, Nat.cast_sub hba, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hba))]
private lemma grid_dist_mem (d k : ℕ) (a b : Fin d → Fin (k+1))
    (h : gridEmb d k a ≠ gridEmb d k b) :
    dist (gridEmb d k a) (gridEmb d k b) ∈
      (Finset.Ioc 0 (d*k^2)).image (fun n : ℕ ↦ Real.sqrt n) := by
  classical
  let m := ∑ i, (Nat.dist (a i) (b i))^2
  have he : dist (gridEmb d k a) (gridEmb d k b) = Real.sqrt m := by
    rw [EuclideanSpace.dist_eq]
    change Real.sqrt (∑ i, dist ((a i).val : ℝ) ((b i).val : ℝ) ^ 2) = _
    simp only [cast_nat_dist, m, Nat.cast_sum, Nat.cast_pow]
  refine Finset.mem_image.mpr ⟨m, Finset.mem_Ioc.mpr ⟨?_, ?_⟩, he.symm⟩
  · by_contra! hm
    have : m = 0 := by omega
    exact dist_ne_zero.mpr h (by simp [he, this])
  · calc
      m ≤ ∑ _ : Fin d, k ^ 2 := Finset.sum_le_sum (fun i _ ↦ Nat.pow_le_pow_left (by
        have ha := (a i).isLt
        have hb := (b i).isLt
        dsimp [Nat.dist]
        omega) 2)
      _ = d*k^2 := by simp
theorem minimalDistinctDistances_grid_upper {d k n : ℕ} (hn : n ≤ (k+1)^d) :
    minimalDistinctDistances (ℝ^d) n ≤ d*k^2 := by
  classical
  let G := Finset.univ.map (gridEmb d k)
  have hG : G.card = (k+1)^d := by simp [G]
  obtain ⟨S, hS, hnS⟩ := Finset.exists_subset_card_eq (s := G) (hG.symm ▸ hn)
  apply (Nat.sInf_le (s := {m : ℕ | ∃ s : Finset (ℝ^d), s.card = n ∧ distinctDistances s = m})
    (m := distinctDistances S) ⟨S, hnS, rfl⟩).trans
  let T := (Finset.Ioc 0 (d*k^2)).image (fun n : ℕ ↦ Real.sqrt n)
  have hsub : distanceSet S ⊆ T := by
    rintro x hx
    obtain ⟨⟨u,v⟩, huv, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hu,hv,hne⟩ := Finset.mem_offDiag.mp huv
    obtain ⟨a, -, ha⟩ := Finset.mem_map.mp (hS hu)
    obtain ⟨b, -, hb⟩ := Finset.mem_map.mp (hS hv)
    change gridEmb d k a = u at ha
    change gridEmb d k b = v at hb
    subst u; subst v
    exact grid_dist_mem d k a b hne
  calc
    distinctDistances S = (distanceSet S).card := rfl
    _ ≤ T.card := Finset.card_le_card hsub
    _ ≤ (Finset.Ioc 0 (d*k^2)).card := Finset.card_image_le
    _ = d*k^2 := by simp
theorem minimalDistinctDistances_rpow_upper {d n : ℕ} (hd : 0 < d) :
    (minimalDistinctDistances (ℝ^d) n : ℝ) ≤ (d : ℝ) * (n : ℝ) ^ ((2 : ℝ) / (d : ℝ)) := by
  let r : ℝ := (n : ℝ) ^ ((1:ℝ)/(d:ℝ))
  have hn : (0:ℝ) ≤ n := by positivity
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hr : 0 ≤ r := Real.rpow_nonneg hn _
  have hrd : r^d = n := by
    dsimp [r]
    rw [← Real.rpow_mul_natCast hn, one_div_mul_cancel (ne_of_gt hd'), Real.rpow_one]
  have hk : n ≤ (⌊r⌋₊+1)^d := by
    have hreal : (n : ℝ) ≤ ((⌊r⌋₊ : ℝ) + 1)^d := by
      rw [← hrd]
      exact pow_le_pow_left₀ hr (Nat.lt_floor_add_one r).le d
    exact_mod_cast hreal
  calc
    (minimalDistinctDistances (ℝ^d) n : ℝ) ≤ (d : ℝ) * (⌊r⌋₊ : ℝ)^2 := by
      exact_mod_cast minimalDistinctDistances_grid_upper hk
    _ ≤ (d : ℝ) * r^2 := by
      gcongr
      exact Nat.floor_le hr
    _ = (d : ℝ) * (n : ℝ) ^ ((2:ℝ)/(d : ℝ)) := by
      dsimp [r]
      rw [← Real.rpow_mul_natCast hn]
      push_cast
      ring_nf
end Erdos1083
end File_GridUpper

section File_Growth
/-  Asymptotic growth criteria used to express distinct distance counts. -/
open Filter
open scoped Topology
namespace Erdos1083
theorem exists_rpow_iff_tendsto_logb (f : ℕ → ℝ) (a : ℝ) :
    (∃ o : ℕ → ℝ, o =o[atTop] (1 : ℕ → ℝ) ∧
      ∀ᶠ n : ℕ in atTop, f n = (n : ℝ) ^ (a - o n)) ↔
    (∀ᶠ n : ℕ in atTop, 0 < f n) ∧
      Tendsto (fun n : ℕ => Real.logb (n : ℝ) (f n)) atTop (𝓝 a) := by
  have hlarge : ∀ᶠ n : ℕ in atTop, 1 < (n : ℝ) := by
    filter_upwards [eventually_gt_atTop (1 : ℕ)] with n hn using by exact_mod_cast hn
  constructor
  · rintro ⟨o, ho, heq⟩
    have ho' : Tendsto o atTop (𝓝 0) := (Asymptotics.isLittleO_one_iff ℝ).1 ho
    constructor
    · filter_upwards [hlarge, heq] with n hn hf
      exact hf ▸ Real.rpow_pos_of_pos (lt_trans zero_lt_one hn) _
    · have huv : Tendsto (fun n : ℕ => a - o n) atTop (𝓝 a) := by
        simpa using (tendsto_const_nhds (x := a) |>.sub ho')
      refine huv.congr' ?_
      filter_upwards [hlarge, heq] with n hn hf
      simp only [hf, Real.logb_rpow (lt_trans zero_lt_one hn) hn.ne']
  · rintro ⟨hpos, hlim⟩
    refine ⟨fun n => a - Real.logb n (f n), (Asymptotics.isLittleO_one_iff ℝ).2 ?_, ?_⟩
    · simpa using (tendsto_const_nhds (x := a) |>.sub hlim)
    · filter_upwards [hlarge, hpos] with n hn hf
      simp only [sub_sub_cancel, Real.rpow_logb (lt_trans zero_lt_one hn) hn.ne' hf]
theorem exists_rpow_iff_sandwich (f : ℕ → ℝ) (a : ℝ) :
    (∃ o : ℕ → ℝ, o =o[atTop] (1 : ℕ → ℝ) ∧
      ∀ᶠ n : ℕ in atTop, f n = (n : ℝ) ^ (a - o n)) ↔
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ (a - ε) ≤ f n ∧ f n ≤ (n : ℝ) ^ (a + ε) := by
  rw [exists_rpow_iff_tendsto_logb]
  have hlarge : ∀ᶠ n : ℕ in atTop, 1 < (n : ℝ) := by
    filter_upwards [eventually_gt_atTop (1 : ℕ)] with n hn using by exact_mod_cast hn
  constructor
  · rintro ⟨hpos, ht⟩ ε hε
    obtain ⟨h₁, h₂⟩ := tendsto_order.mp ht
    filter_upwards [hlarge, hpos, h₁ (a - ε) (by linarith), h₂ (a + ε) (by linarith)]
      with n hn hf hlo hhi
    exact ⟨(Real.le_logb_iff_rpow_le hn hf).mp hlo.le,
      (Real.logb_le_iff_le_rpow hn hf).mp hhi.le⟩
  · intro h
    have hpos : ∀ᶠ n : ℕ in atTop, 0 < f n := by
      filter_upwards [hlarge, h 1 zero_lt_one] with n hn h'
      exact (Real.rpow_pos_of_pos (lt_trans zero_lt_one hn) _).trans_le h'.1
    refine ⟨hpos, tendsto_order.mpr ⟨?_, ?_⟩⟩
    · intro b hb
      filter_upwards [hlarge, hpos, h ((a - b) / 2) (by linarith)] with n hn hf h'
      have H := (Real.le_logb_iff_rpow_le hn hf).mpr h'.1
      linarith
    · intro b hb
      filter_upwards [hlarge, hpos, h ((b - a) / 2) (by linarith)] with n hn hf h'
      have H := (Real.logb_le_iff_le_rpow hn hf).mpr h'.2
      linarith
theorem exists_rpow_iff_lower {f : ℕ → ℝ} {a C : ℝ}
    (hupper : ∀ᶠ n : ℕ in atTop, f n ≤ C * (n : ℝ) ^ a) :
    (∃ o : ℕ → ℝ, o =o[atTop] (1 : ℕ → ℝ) ∧
      ∀ᶠ n : ℕ in atTop, f n = (n : ℝ) ^ (a - o n)) ↔
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (a - ε) ≤ f n := by
  rw [exists_rpow_iff_sandwich]
  constructor
  · exact fun h ε hε => (h ε hε).mono fun _ hn => hn.1
  · intro h ε hε
    have hg : Tendsto (fun n : ℕ => (n : ℝ) ^ ε) atTop atTop :=
      (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
    filter_upwards [h ε hε, hupper, hg.eventually_ge_atTop C, eventually_gt_atTop (0 : ℕ)]
      with n hl hu hc hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    refine ⟨hl, hu.trans ?_⟩
    rw [Real.rpow_add hn', mul_comm C]
    gcongr
theorem lower_minimalDistinctDistances_iff {X : Type*} [MetricSpace X] [Infinite X]
    (b : ℝ) (n : ℕ) :
    b ≤ (minimalDistinctDistances X n : ℝ) ↔
      ∀ P : Finset X, P.card = n → b ≤ (distinctDistances P : ℝ) := by
  let S : Set ℕ := {m | ∃ P : Finset X, P.card = n ∧ distinctDistances P = m}
  have hS : S.Nonempty := by
    obtain ⟨P, hP⟩ := Infinite.exists_subset_card_eq X n
    exact ⟨distinctDistances P, P, hP, rfl⟩
  change b ≤ (sInf S : ℕ) ↔ _
  constructor
  · intro h P hP
    have hm : distinctDistances P ∈ S := ⟨P, hP, rfl⟩
    exact h.trans (Nat.cast_le.mpr (Nat.sInf_le hm))
  · intro h
    obtain ⟨P, hP, he⟩ := Nat.sInf_mem hS
    simpa only [← he] using h P hP
theorem minimalDistinctDistances_rpow_iff {X : Type*} [MetricSpace X] [Infinite X] {a C : ℝ}
    (hupper : ∀ᶠ n : ℕ in atTop, (minimalDistinctDistances X n : ℝ) ≤ C * (n : ℝ) ^ a) :
    (∃ o : ℕ → ℝ, o =o[atTop] (1 : ℕ → ℝ) ∧
      ∀ᶠ n : ℕ in atTop, (minimalDistinctDistances X n : ℝ) = (n : ℝ) ^ (a - o n)) ↔
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∀ P : Finset X, P.card = n → (n : ℝ) ^ (a - ε) ≤ (distinctDistances P : ℝ) := by
  rw [exists_rpow_iff_lower (f := fun n => (minimalDistinctDistances X n : ℝ)) hupper]
  simp only [lower_minimalDistinctDistances_iff]
end Erdos1083
end File_Growth

section File_SphericalSectionRank
/-  # Boundary interpolation for the spherical two-dimensional motion packets -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Quaternion BigOperators Polynomial
open MvPolynomial
namespace Erdos1083.SphericalSection
abbrev A := ℍ[ℝ]
abbrev Q := ℍ[ℂ]
abbrev V := Fin 4 → ℂ
abbrev R := MvPolynomial (Fin 4) ℂ
def lift : A →+* Q where
  toFun q := ⟨q.re, q.imI, q.imJ, q.imK⟩
  map_one' := by ext <;> simp
  map_zero' := by ext <;> simp
  map_mul' a b := by ext <;> simp
  map_add' a b := by ext <;> simp
@[simp] theorem lift_re (a : A) : (lift a).re = a.re := rfl
@[simp] theorem lift_imI (a : A) : (lift a).imI = a.imI := rfl
@[simp] theorem lift_imJ (a : A) : (lift a).imJ = a.imJ := rfl
@[simp] theorem lift_imK (a : A) : (lift a).imK = a.imK := rfl
abbrev ii : Q := (Complex.I : ℂ)
theorem ii_sq : ii * ii = -1 := by
  rw [← Quaternion.coe_mul, Complex.I_mul_I]; simp
theorem ii_comm (x : Q) : ii * x = x * ii := Quaternion.coe_commutes ..
def Good (a : A) : Prop := a.re = 0 ∧ Quaternion.normSq a = 1
theorem Good.sq {a : A} (h : Good a) : a * a = -1 := by
  have ha : a.im = a := Quaternion.ext _ _ h.1.symm rfl rfl rfl
  simpa [ha, pow_two, h.2] using Quaternion.im_sq a
theorem Good.lift_sq {a : A} (h : Good a) : lift a * lift a = -1 := by
  rw [← map_mul, h.sq]; simp
def boundaryFactor (a : A) : Q := 1 - ii * lift a
private theorem factor_right {a : A} (h : Good a) :
    boundaryFactor a * lift a = boundaryFactor a * ii := by
  have e := ii_comm (lift a)
  simp only [boundaryFactor, sub_mul, one_mul, mul_assoc, h.lift_sq]
  rw [← e, ← mul_assoc, ii_sq, mul_neg_one ii, neg_one_mul (lift a), sub_neg_eq_add, sub_neg_eq_add, add_comm]
private theorem factor_left {a : A} (h : Good a) :
    lift a * boundaryFactor a = ii * boundaryFactor a := by
  simp only [boundaryFactor, mul_sub, mul_one]
  rw [← mul_assoc, ← ii_comm, mul_assoc, h.lift_sq, ← mul_assoc, ii_sq, mul_neg_one ii, neg_one_mul (lift a), sub_neg_eq_add, sub_neg_eq_add, add_comm]
def raw (a b : A) : Q := boundaryFactor b * boundaryFactor a
private theorem raw_right {a b : A} (h : Good a) : raw a b * lift a = raw a b * ii := by
  simp only [raw, mul_assoc, factor_right h]
private theorem raw_left {a b : A} (h : Good b) : lift b * raw a b = ii * raw a b := by
  simp only [raw, ← mul_assoc, factor_left h]
theorem raw_expand (a b : A) : raw a b = lift (1 - b*a) + (-ii) * lift (a+b) := by
  simp only [raw, boundaryFactor, sub_mul, mul_sub, mul_one, one_mul, map_sub, map_one,
    map_add, map_mul]
  have h : ii * lift b * (ii * lift a) = -(lift b * lift a) := by
    rw [← mul_assoc, mul_assoc ii (lift b), ← ii_comm, ← mul_assoc, ii_sq, neg_one_mul (lift b), neg_mul (lift b) (lift a)]
  rw [h, neg_mul ii (lift a + lift b), mul_add]; abel
@[simp] theorem raw_re {a b : A} (ha : Good a) (hb : Good b) :
    (raw a b).re = ((1 - b*a).re : ℝ) := by
  rw [raw_expand]; simp [ii, ha.1, hb.1]
theorem denom_pos {a b : A} (ha : Good a) (hb : Good b) (h : b ≠ -a) :
    0 < (1 - b*a).re := by
  have hpos : 0 < Quaternion.normSq (a+b) := lt_of_le_of_ne Quaternion.normSq_nonneg
    (Ne.symm (Quaternion.normSq_ne_zero.mpr (by intro H; exact h (by simpa using eq_neg_of_add_eq_zero_right H))))
  have A := ha.2; have B := hb.2
  simp only [Quaternion.normSq_def', Quaternion.re_add, Quaternion.imI_add,
    Quaternion.imJ_add, Quaternion.imK_add, ha.1, hb.1] at A B hpos
  simp [ha.1, hb.1]; nlinarith
def den (a b : A) : ℂ := ((1 - b*a).re : ℝ)
def packet (a b : A) (t : ℂ) : Q := ((den a b)⁻¹ : ℂ) • (lift (1 - b*a) + (t : Q) * lift (a+b))
def boundary (a b : A) : Q := (den a b)⁻¹ • raw a b
theorem packet_boundary (a b : A) : packet a b (-Complex.I) = boundary a b := by
  simp only [boundary, packet, raw_expand, Quaternion.coe_neg]
@[simp] theorem boundary_re {a b : A} (ha : Good a) (hb : Good b) (hn : den a b ≠ 0) :
    (boundary a b).re = 1 := by
  change (den a b)⁻¹ * (raw a b).re = 1
  rw [raw_re ha hb]; exact inv_mul_cancel₀ hn
private theorem boundary_ne {a b : A} (ha : Good a) (hb : Good b) (hn : den a b ≠ 0) :
    boundary a b ≠ 0 := by
  intro h; have H := congrArg (fun q : Q => q.re) h; simp [ha,hb,hn] at H
@[simp] theorem boundary_right {a b : A} (ha : Good a) : boundary a b * lift a = boundary a b * ii := by
  simp only [boundary, ← Quaternion.coe_mul_eq_smul, mul_assoc, raw_right ha]
@[simp] theorem boundary_left {a b : A} (hb : Good b) : lift b * boundary a b = ii * boundary a b := by
  simp only [boundary, ← Quaternion.coe_mul_eq_smul, ← mul_assoc]
  rw [← Quaternion.coe_commutes, ← Quaternion.coe_commutes (den a b)⁻¹ ii, mul_assoc, mul_assoc, raw_left hb]
private theorem defect_right_ne {a b c : A} (ha : Good a) (hb : Good b) (hn : den a b ≠ 0) (hc : c ≠ a) :
    boundary a b * (lift c - ii) ≠ 0 := by
  intro H
  have hz : boundary a b * lift (c - a) = 0 := by
    simpa [map_sub, mul_sub, boundary_right ha] using H
  have hu : IsUnit (lift (c-a)) := (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hc)).map lift
  exact boundary_ne ha hb hn (hu.mul_left_eq_zero.mp hz)
private theorem defect_left_ne {a b c : A} (ha : Good a) (hb : Good b) (hn : den a b ≠ 0) (hc : c ≠ b) :
    (lift c - ii) * boundary a b ≠ 0 := by
  intro H
  have hz : lift (c - b) * boundary a b = 0 := by
    simpa [map_sub, sub_mul, boundary_left hb] using H
  have hu : IsUnit (lift (c-b)) := (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hc)).map lift
  exact boundary_ne ha hb hn (hu.mul_right_eq_zero.mp hz)
def coords : Q ≃ₗ[ℂ] V := QuaternionAlgebra.linearEquivTuple (-1) 0 (-1)
private def linPoly (L : V →ₗ[ℂ] ℂ) : R :=
  ∑ i, L (Pi.single i 1) • X i
private theorem eval_linPoly (L : V →ₗ[ℂ] ℂ) (v : V) : eval v (linPoly L) = L v := by
  have hv : ∑ i, v i • (Pi.single i 1 : V) = v := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply, Pi.smul_apply]
  conv_rhs => rw [← hv]
  simp only [linPoly, map_sum, map_smul, smul_eq_mul]
  simp [Algebra.smul_def, mul_comm]
private theorem linPoly_deg (L : V →ₗ[ℂ] ℂ) : (linPoly L).totalDegree ≤ 1 := by
  refine (totalDegree_finsetSum ..).trans (Finset.sup_le fun i _ => ?_)
  exact (totalDegree_smul_le ..).trans (le_of_eq (totalDegree_X i))
private def rightM (a : Q) : Q →ₗ[ℂ] Q where
  toFun b := b * a
  map_add' := fun _ _ => add_mul ..
  map_smul' s b := by
    change (s • b) * a = s • (b * a)
    simp only [← Quaternion.coe_mul_eq_smul, mul_assoc]
private def leftM (a : Q) : Q →ₗ[ℂ] Q where
  toFun b := a * b
  map_add' := fun _ _ => mul_add ..
  map_smul' s b := by
    change a * (s • b) = s • (a * b)
    simp only [← Quaternion.coe_mul_eq_smul, ← mul_assoc]
    rw [Quaternion.coe_commutes]
private theorem coordWitness (T : Q →ₗ[ℂ] Q) (q : Q) (h : T q ≠ 0) :
    ∃ f : R, f.totalDegree ≤ 1 ∧ eval (coords q) f ≠ 0 ∧
      ∀ w, T w = 0 → eval (coords w) f = 0 := by
  have H : coords (T q) ≠ 0 := by simpa using h
  obtain ⟨i, hi⟩ : ∃ i, coords (T q) i ≠ 0 := by contrapose! H; exact funext H
  let L : V →ₗ[ℂ] ℂ := (LinearMap.proj i).comp (coords.toLinearMap.comp (T.comp coords.symm.toLinearMap))
  refine ⟨linPoly L, linPoly_deg L, ?_, ?_⟩
  · simpa [eval_linPoly,L] using hi
  · intro w hw; simp [eval_linPoly,L,hw]
theorem exists_separator (S T : Finset A) (ha : ∀ a ∈ S, Good a)
    (hb : ∀ b ∈ T, Good b) (hn : ∀ a ∈ S, ∀ b ∈ T, den a b ≠ 0)
    {a b : A} (haS : a ∈ S) (hbT : b ∈ T) :
    ∃ f : R, f.totalDegree ≤ S.card + T.card ∧
      eval (coords (boundary a b)) f ≠ 0 ∧
      ∀ a' ∈ S, ∀ b' ∈ T, (a',b') ≠ (a,b) → eval (coords (boundary a' b')) f = 0 := by
  classical
  let q := boundary a b
  have hA : ∀ a' ∈ S.erase a, ∃ f : R, f.totalDegree ≤ 1 ∧ eval (coords q) f ≠ 0 ∧
      ∀ b' ∈ T, eval (coords (boundary a' b')) f = 0 := by
    intro c hc
    obtain ⟨f, hd, hq, hf⟩ := coordWitness (rightM (lift c - ii)) q
      (defect_right_ne (ha a haS) (hb b hbT) (hn a haS b hbT) (Finset.ne_of_mem_erase hc))
    exact ⟨f, hd, hq, fun d _ => hf _ (by simp [rightM,mul_sub, boundary_right (ha _ (Finset.mem_of_mem_erase hc))])⟩
  have hB : ∀ b' ∈ T.erase b, ∃ f : R, f.totalDegree ≤ 1 ∧ eval (coords q) f ≠ 0 ∧
      ∀ a' ∈ S, eval (coords (boundary a' b')) f = 0 := by
    intro c hc
    obtain ⟨f, hd, hq, hf⟩ := coordWitness (leftM (lift c - ii)) q
      (defect_left_ne (ha a haS) (hb b hbT) (hn a haS b hbT) (Finset.ne_of_mem_erase hc))
    exact ⟨f, hd, hq, fun d _ => hf _ (by simp [leftM,sub_mul, boundary_left (hb _ (Finset.mem_of_mem_erase hc))])⟩
  choose! f hf₁ hf₂ hf₃ using hA
  choose! g hg₁ hg₂ hg₃ using hB
  refine ⟨(∏ x ∈ S.erase a, f x) * (∏ y ∈ T.erase b, g y), ?_, ?_, ?_⟩
  · apply (totalDegree_mul _ _).trans (Nat.add_le_add ?_ ?_)
    · exact (totalDegree_finsetProd _ _).trans ((Finset.sum_le_card_nsmul _ _ 1 hf₁).trans (by simp [Finset.card_erase_le]))
    · exact (totalDegree_finsetProd _ _).trans ((Finset.sum_le_card_nsmul _ _ 1 hg₁).trans (by simp [Finset.card_erase_le]))
  · simp only [map_mul, map_prod]; exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr hf₂) (Finset.prod_ne_zero_iff.mpr hg₂)
  · intro c hc d hd hne; simp only [map_mul, map_prod, mul_eq_zero]
    by_cases hca : c = a
    · have hdb : d ≠ b := by rintro rfl; exact hne (by rw [hca])
      have hmem := Finset.mem_erase.mpr ⟨hdb,hd⟩
      exact Or.inr (Finset.prod_eq_zero hmem (hg₃ _ hmem c hc))
    · have hmem := Finset.mem_erase.mpr ⟨hca,hc⟩
      exact Or.inl (Finset.prod_eq_zero hmem (hf₃ _ hmem d hd))
def normPoly : R := ∑ i : Fin 4, (X i)^2
private theorem normPoly_deg : normPoly.totalDegree ≤ 2 := by
  apply (totalDegree_finsetSum ..).trans (Finset.sup_le fun i _ => ?_)
  simp [totalDegree_X_pow]
theorem eval_normPoly (q : Q) : eval (coords q) normPoly = Quaternion.normSq q := by
  simp [normPoly, Fin.sum_univ_four, Quaternion.normSq_def']; rfl
private theorem boundary_norm {a b : A} (ha : Good a) : Quaternion.normSq (boundary a b) = 0 := by
  have hi : Quaternion.normSq ii = -1 := by rw [Quaternion.normSq_coe, Complex.I_sq]
  have h1 : Quaternion.normSq (lift a) = 1 := by
    simpa only [Quaternion.normSq_def',lift_re,lift_imI,lift_imJ,lift_imK,
      ← Complex.ofReal_pow, ← Complex.ofReal_add, Complex.ofReal_one] using congrArg Complex.ofReal ha.2
  have H := congrArg Quaternion.normSq (@boundary_right a b ha)
  simp only [map_mul, h1, hi, mul_one, mul_neg_one] at H
  linear_combination H / 2
def param (a b : A) : Fin 4 → ℂ[X] := fun i =>
  Polynomial.C ((den a b)⁻¹ * coords (lift (1-b*a)) i) +
    Polynomial.X * Polynomial.C ((den a b)⁻¹ * coords (lift (a+b)) i)
private theorem eval_param (a b : A) (t : ℂ) (i : Fin 4) :
    Polynomial.eval t (param a b i) = coords (packet a b t) i := by
  simp only [param, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul,
    Polynomial.eval_C, packet, Quaternion.coe_mul_eq_smul, map_smul, map_add, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  ring
def restriction (a b : A) : R →ₐ[ℂ] ℂ[X] := aeval (param a b)
private theorem eval_restriction (a b : A) (t : ℂ) (f : R) :
    Polynomial.eval t (restriction a b f) = eval (coords (packet a b t)) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [restriction]
  | add p q hp hq => simp [hp,hq]
  | mul_X p i hp => simp [hp,restriction,eval_param] at *
private theorem restriction_norm_ne {a b : A} (hn : den a b ≠ 0) :
    restriction a b normPoly ≠ 0 := by
  intro H
  have H0 := congrArg (Polynomial.eval 0) H
  rw [eval_restriction, eval_normPoly] at H0
  have h0 : packet a b 0 = ((den a b)⁻¹ : ℂ) • lift (1-b*a) := by simp [packet]
  rw [h0, ← Quaternion.coe_mul_eq_smul, map_mul, Quaternion.normSq_coe, Polynomial.eval_zero] at H0
  have h1 : Quaternion.normSq (lift (1-b*a)) ≠ 0 := by
    have h2 : (1-b*a) ≠ 0 := by intro hz; apply hn; simp [den,hz]
    have H2 := Quaternion.normSq_ne_zero.mpr h2
    simpa only [Quaternion.normSq_def',lift_re,lift_imI,lift_imJ,lift_imK,
      ← Complex.ofReal_pow, ← Complex.ofReal_add, ne_eq, Complex.ofReal_eq_zero] using H2
  exact mul_ne_zero (pow_ne_zero 2 (inv_ne_zero hn)) h1 H0
theorem linearIndependent_mul_boundary_pow {K ι : Type*} [Field K] [Fintype ι]
    (δ : ι → ι → K[X]) (G : ι → K[X]) (t : ι → K)
    (hdiag : ∀ i, (δ i i).eval (t i) ≠ 0)
    (hoff : ∀ i j, i ≠ j → (δ i j).eval (t j) = 0)
    (hG : ∀ i, G i ≠ 0) (hG0 : ∀ i, (G i).eval (t i) = 0) :
    ∀ m : ℕ, LinearIndependent K (fun (j : Fin m × ι) => fun i => δ j.2 i * G i ^ j.1.val) := by
  classical
  intro m
  rw [Fintype.linearIndependent_iff]
  induction m with
  | zero => exact fun c h ⟨k,i⟩ => Fin.elim0 k
  | succ m ih =>
    intro c hc
    have hf (i : ι) : (∑ j : ι, c (0,j) • δ j i) +
        (∑ k : Fin m, ∑ j : ι, c (k.succ,j) • (δ j i * G i ^ k.val)) * G i = 0 := by
      have H := congrFun hc i
      simpa only [Fintype.sum_prod_type, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ,
        Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, pow_zero, mul_one,
        Finset.sum_mul, smul_mul_assoc, pow_succ, mul_assoc] using H
    have hc0 (i : ι) : c (0,i) = 0 := by
      have H := congrArg (Polynomial.eval (t i)) (hf i)
      simp only [Polynomial.eval_add, Polynomial.eval_mul, hG0, mul_zero, add_zero,
        Polynomial.eval_finsetSum, Polynomial.eval_smul, smul_eq_mul, Polynomial.eval_zero] at H
      rw [Finset.sum_eq_single i (fun j _ hji => by simp [hoff j i hji]) (by simp)] at H
      exact (mul_eq_zero.mp H).resolve_right (hdiag i)
    have htail : (∑ j : Fin m × ι,
        c (j.1.succ,j.2) • (fun i => δ j.2 i * G i ^ (j.1.val))) = 0 := by
      funext i; have H := hf i
      simp only [hc0, zero_smul, Finset.sum_const_zero, zero_add] at H
      simpa only [Fintype.sum_prod_type, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] using
        (mul_eq_zero.mp H).resolve_right (hG i)
    rintro ⟨k,i⟩; refine Fin.cases (hc0 i) (fun k' => ?_) k
    exact ih (fun j => c (j.1.succ,j.2)) htail (k',i)
theorem packet_restrictions_independent (S T : Finset A) (ha : ∀ a ∈ S, Good a)
    (hb : ∀ b ∈ T, Good b) (hn : ∀ a ∈ S, ∀ b ∈ T, den a b ≠ 0)
    (E : Finset (A × A)) (hE : E ⊆ S ×ˢ T) (m : ℕ) :
    ∃ f : Fin m × E → R,
      (∀ j, (f j).totalDegree ≤ S.card + T.card + 2*m) ∧
      LinearIndependent ℂ (fun j => fun e : E => restriction e.1.1 e.1.2 (f j)) := by
  classical
  have hA (e : E) : e.1.1 ∈ S := (Finset.mem_product.mp (hE e.2)).1
  have hB (e : E) : e.1.2 ∈ T := (Finset.mem_product.mp (hE e.2)).2
  choose f hdeg he ho using fun e : E => exists_separator S T ha hb hn (hA e) (hB e)
  let G : E → ℂ[X] := fun i => restriction i.1.1 i.1.2 normPoly
  let δ : E → E → ℂ[X] := fun i j => restriction j.1.1 j.1.2 (f i)
  have h0 (i : E) : (δ i i).eval (-Complex.I) ≠ 0 := by simpa [δ,eval_restriction,packet_boundary] using he i
  have h1 (i j : E) (hij : i ≠ j) : (δ i j).eval (-Complex.I) = 0 := by
    simpa [δ,eval_restriction,packet_boundary] using ho i _ (hA j) _ (hB j) (fun H => hij (Subtype.ext H.symm))
  have h2 (i : E) : G i ≠ 0 := restriction_norm_ne (hn _ (hA i) _ (hB i))
  have h3 (i : E) : (G i).eval (-Complex.I) = 0 := by
    simp [G,eval_restriction,packet_boundary,eval_normPoly,boundary_norm (ha _ (hA i))]
  refine ⟨fun j => f j.2 * normPoly^j.1.val, ?_, ?_⟩
  · intro j
    exact (totalDegree_mul _ _).trans (Nat.add_le_add (hdeg j.2) ((totalDegree_pow ..).trans
      (by nlinarith [normPoly_deg, j.1.isLt])))
  · simpa [δ,G] using linearIndependent_mul_boundary_pow δ G (fun _ => -Complex.I) h0 h1 h2 h3 m
end Erdos1083.SphericalSection
end
end File_SphericalSectionRank

section File_SphericalMotion
/-  # Real motion lines for points on the unit sphere -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Quaternion BigOperators Polynomial
namespace Erdos1083.SphericalMotion
open Erdos1083.SphericalSection
abbrev Vec := Fin 3 → ℝ
def pureVec : Vec →ₗ[ℝ] A where
  toFun v := ⟨0, v 0, v 1, v 2⟩
  map_add' x y := by ext <;> simp
  map_smul' r x := by ext <;> simp
def vec : A →ₗ[ℝ] Vec where
  toFun q := ![q.imI,q.imJ,q.imK]
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' r x := by ext i; fin_cases i <;> simp
@[simp] theorem vec_pure (v : Vec) : vec (pureVec v) = v := by ext i; fin_cases i <;> rfl
@[simp] theorem pure_vec (q : A) (h : q.re = 0) : pureVec (vec q) = q := by
  refine Quaternion.ext _ _ ?_ rfl rfl rfl; exact h.symm
@[simp] theorem pure_re (v : Vec) : (pureVec v).re = 0 := rfl
def dot (x y : Vec) : ℝ := ∑ i, x i * y i
def rden (a b : A) : ℝ := (1-b*a).re
def baseQ (a b : A) : A := (rden a b)⁻¹ • (1-b*a)
def dirQ (a b : A) : A := (rden a b)⁻¹ • (a+b)
def realPacket (a b : A) (t : ℝ) : A := baseQ a b + t • dirQ a b
@[simp] theorem base_re {a b : A} (hn : rden a b ≠ 0) : (baseQ a b).re = 1 := by
  change (rden a b)⁻¹ * rden a b = 1; exact inv_mul_cancel₀ hn
@[simp] theorem dir_re {a b : A} (ha : Good a) (hb : Good b) : (dirQ a b).re = 0 := by
  change (rden a b)⁻¹ * (a.re+b.re) = 0; simp [ha.1,hb.1]
private theorem rden_ne {a b : A} (ha : Good a) (hb : Good b) (h : b ≠ -a) : rden a b ≠ 0 :=
  (denom_pos ha hb h).ne'
private theorem raw_intertwines {a b : A} (ha : Good a) (hb : Good b) :
    (1-b*a)*a = b*(1-b*a) := by
  rw [sub_mul, one_mul, mul_sub, mul_one, mul_assoc b a a, ← mul_assoc b b a, ha.sq, hb.sq,
    mul_neg_one b, neg_one_mul a, sub_neg_eq_add, sub_neg_eq_add, add_comm]
private theorem times_source {a b : A} (ha : Good a) : (1-b*a)*a = a+b := by
  rw [sub_mul, one_mul, mul_assoc, ha.sq, mul_neg_one, sub_neg_eq_add]
private theorem dir_intertwines {a b : A} (ha : Good a) (hb : Good b) :
    (a+b)*a = b*(a+b) := by rw [add_mul,mul_add,ha.sq,hb.sq,add_comm]
private theorem q_smul_mul (s : ℝ) (u v : A) : (s • u)*v = s • (u*v) := by
  rw [← Quaternion.coe_mul_eq_smul, ← Quaternion.coe_mul_eq_smul, mul_assoc]
private theorem q_mul_smul (u : A) (s : ℝ) (v : A) : u*(s • v) = s • (u*v) := by
  rw [← Quaternion.coe_mul_eq_smul, ← Quaternion.coe_mul_eq_smul, ← mul_assoc, ← Quaternion.coe_commutes s u, mul_assoc]
theorem match_realPacket {a b : A} (ha : Good a) (hb : Good b) (t : ℝ) :
    realPacket a b t * a = b * realPacket a b t := by
  rw [realPacket, add_mul, mul_add]
  simp only [baseQ,dirQ,q_smul_mul,q_mul_smul,raw_intertwines ha hb,dir_intertwines ha hb]
private theorem anticommutator {a : A} (ha : a.re=0) (p : A) :
    p*a+a*p = 2*((p.re : A)*a + ((p*a).re : A)) := by
  rw [two_mul]; ext <;> simp [ha] <;> ring
theorem commuting_eq {a w : A} (ha : Good a) (hc : w*a=a*w) :
    w = (w.re : A) - (((w*a).re : ℝ) : A)*a := by
  have H := anticommutator ha.1 w
  rw [← hc, ← two_mul] at H
  have H' := mul_left_cancel₀ (show (2:A) ≠ 0 by intro hh; have := congrArg (fun x : A => x.re) hh; change (2:ℝ)=0 at this; norm_num at this) H
  have H'' := congrArg (fun p : A => - (p*a)) H'
  simpa only [mul_assoc, ha.sq, mul_neg_one, neg_neg, add_mul, neg_add_rev,
    sub_eq_add_neg, add_comm] using H''
theorem matches_iff {a b q : A} (ha : Good a) (hb : Good b) (hn : b ≠ -a) (hq : q.re = 1) :
    q*a=b*q ↔ ∃ t : ℝ, q = realPacket a b t := by
  constructor
  · intro H
    let u : A := 1-b*a
    have u0 : u ≠ 0 := by intro e; exact rden_ne ha hb hn (congrArg (fun q : A=>q.re) e)
    have huu : u*a=b*u := raw_intertwines ha hb
    let w := u⁻¹*q
    have hw : q=u*w := by simp [w,u0]
    have hwc : w*a=a*w := by
      apply mul_left_cancel₀ u0
      rw [←mul_assoc, ←hw, ←mul_assoc, huu, mul_assoc, ←hw,H]
    have hd := commuting_eq ha hwc
    have hq' : q = w.re • (1-b*a) - (w*a).re • (a+b) := by
      calc
        q = u*((w.re:A)-(((w*a).re:ℝ):A)*a) := hw.trans (congrArg (u*·) hd)
        _ = _ := by
          rw [mul_sub, Quaternion.mul_coe_eq_smul, Quaternion.coe_mul_eq_smul, q_mul_smul]
          rw [show u*a=a+b from times_source ha]
    have hs' := congrArg (fun q : A => q.re) hq'
    have hs : w.re * rden a b = 1 := by simpa [rden,hq,ha.1,hb.1] using hs'.symm
    have hd0 := rden_ne ha hb hn
    have hwr : w.re = (rden a b)⁻¹ := by field_simp [hd0]; exact hs
    refine ⟨-(w*a).re * rden a b, ?_⟩
    rw [hq', realPacket, baseQ, dirQ, hwr, smul_smul, mul_assoc (-(w*a).re), mul_inv_cancel₀ hd0,
      mul_one, neg_smul, sub_eq_add_neg]
  · rintro ⟨t,rfl⟩; exact match_realPacket ha hb t
def action (q : A) : A →ₗ[ℝ] A where
  toFun p := q*p*q⁻¹
  map_add' p r := by simp [add_mul,mul_add]
  map_smul' t p := by simp only [RingHom.id_apply, q_mul_smul, q_smul_mul]
private theorem re_swap (a b : A) : (a*b).re = (b*a).re := by simp [mul_comm]
theorem action_re {q : A} (hq : q ≠ 0) (a : A) : (action q a).re = a.re := by
  change (q*a*q⁻¹).re = a.re
  rw [re_swap, ← mul_assoc, inv_mul_cancel₀ hq, one_mul]
theorem action_good {q a : A} (hq : q ≠ 0) (ha : Good a) : Good (action q a) := by
  refine ⟨(action_re hq a).trans ha.1, ?_⟩
  change Quaternion.normSq (q*a*q⁻¹) = 1
  simp [ha.2, Quaternion.normSq_ne_zero.mpr hq]
private theorem q1_ne {q : A} (hq : q.re=1) : q ≠ 0 := by intro h; simp [h] at hq
theorem action_eq_iff {q a b : A} (hq : q ≠ 0) : action q a = b ↔ q*a=b*q :=
  (isUnit_iff_ne_zero.mpr hq).mul_inv_eq_iff_eq_mul
def tangentMap (q : A) : Vec →ₗ[ℝ] Vec :=
  vec.comp ((LinearMap.id (R:=ℝ) (M:=A) + action q).comp pureVec)
theorem tangentMap_bijective {q : A} (hq : q.re=1) : Function.Bijective (tangentMap q) := by
  suffices h : Function.Injective (tangentMap q) from ⟨h, LinearMap.injective_iff_surjective.mp h⟩
  rw [← LinearMap.ker_eq_bot,Submodule.eq_bot_iff]
  intro x hx
  let p := pureVec x
  have hp0 : p.re = 0 := rfl
  change vec (p + action q p) = 0 at hx
  have hA : (p + action q p).re = 0 := by simp [action_re (q1_ne hq), hp0]
  have hsum : p + action q p = 0 := by rw [←pure_vec _ hA, hx, map_zero]
  have hc : p*q + q*p = 0 := by simpa [action,add_mul,mul_assoc,q1_ne hq] using congrArg (·*q) hsum
  have hanti := anticommutator hp0 q
  rw [add_comm _ (p*q), hc, hq, Quaternion.coe_one,one_mul] at hanti
  have hh := congrArg vec hanti
  rw [two_mul, map_add, map_add] at hh
  simp only [p,vec_pure,map_zero] at hh
  have hz : ∀ r : ℝ, vec (r:A)=0 := fun _ => by ext i; fin_cases i <;> rfl
  simp only [hz,add_zero] at hh
  have hi (i : Fin 3) := congrFun hh i
  ext i; have H : 0 = x i+x i := hi i; change x i=0; linarith
private theorem sum_decompose (x : Vec) : ∑ i, x i • (Pi.single i 1 : Vec) = x := by
  ext j; simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply]
def normalMap (n : Vec) : Vec →ₗ[ℝ] ℝ where
  toFun x := ∑ i, n i*x i
  map_add' _ _ := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' t _ := by simp [Finset.mul_sum, mul_left_comm]
theorem tangent_normal {q : A} (hq : q.re = 1) {n : Vec} (hn : n ≠ 0) :
    ∃ w : Vec, w ≠ 0 ∧ ∀ a b : A, Good a → Good b → b ≠ -a → q*a=b*q →
      dot n (vec (dirQ a b)) = 0 → dot w (vec a) = 0 := by
  let F : Vec →ₗ[ℝ] ℝ := (normalMap n).comp (tangentMap q)
  let w : Vec := fun i => F (Pi.single i 1)
  have hF (x : Vec) : dot w x = F x := by
    conv_rhs => rw [←sum_decompose x]
    simp [dot,w,mul_comm]
  refine ⟨w, ?_, ?_⟩
  · intro h
    apply hn; ext i
    obtain ⟨x,hx⟩ := (tangentMap_bijective hq).2 (Pi.single i 1)
    have h0 : dot w x = 0 := by simp [dot,h]
    rw [hF] at h0
    simpa [F,hx,normalMap,Pi.single_apply] using h0
  · intro a b ha hb hab H htest
    rw [hF]
    have hb' := (action_eq_iff (q1_ne hq)).mpr H
    have hs : tangentMap q (vec a) = vec (a+b) := by simp [tangentMap,pure_vec _ ha.1,hb']
    change normalMap n (tangentMap q (vec a)) = 0
    rw [hs]
    change normalMap n (vec ((rden a b)⁻¹ • (a+b))) = 0 at htest
    simp only [map_smul,smul_eq_mul,mul_eq_zero,inv_eq_zero, rden_ne ha hb hab,false_or] at htest
    exact htest
theorem not_commuting {a c : A} (ha : Good a) (hc : Good c) (hne : c ≠ a) (hop : c ≠ -a) : c*a ≠ a*c := by
  intro H
  let r : ℝ := -(c*a).re
  have hr : c = (r:A)*a := by
    calc
      c = (c.re:A) - (((c*a).re:ℝ):A)*a := commuting_eq ha H
      _ = _ := by rw [hc.1,Quaternion.coe_zero,zero_sub,show (r:A) = -(↑(c*a).re : A) from Quaternion.coe_neg (c*a).re,neg_mul]
  have hs := congrArg Quaternion.normSq hr
  rw [map_mul, Quaternion.normSq_coe,ha.2,hc.2, mul_one] at hs
  have hsq : (r-1)*(r+1)=0 := by nlinarith
  rcases mul_eq_zero.mp hsq with hp | hm
  · rw [show r=1 by linarith, Quaternion.coe_one,one_mul] at hr; exact hne hr
  · rw [show r= -1 by linarith, Quaternion.coe_neg, Quaternion.coe_one,neg_one_mul a] at hr; exact hop hr
private theorem two_commuters_scalar {a c w : A} (ha : Good a) (hc : Good c) (hne : c≠a) (hop : c≠-a)
    (ha' : w*a=a*w) (hc' : w*c=c*w) : w = (w.re:A) := by
  let r : ℝ := (w*a).re
  have he : w = (w.re:A) - (r:A)*a := commuting_eq ha ha'
  have hx : ((w.re:A) - (r:A)*a)*c = c*((w.re:A)-(r:A)*a) := congrArg (·*c) he.symm |>.trans (hc'.trans (congrArg (c*·) he))
  rw [sub_mul,mul_sub,Quaternion.coe_commutes w.re,←mul_assoc c,←Quaternion.coe_commutes r c,
    mul_assoc,mul_assoc] at hx
  have h := sub_right_inj.mp hx
  by_cases hr : r=0
  · simpa [hr] using he
  · have hq : (r:A) ≠ 0 := by intro H; apply hr; simpa using congrArg (fun z : A=>z.re) H
    exact False.elim (not_commuting ha hc hne hop (mul_left_cancel₀ hq h).symm)
theorem eq_of_two_matches {a b c d p q : A} (ha : Good a) (hc : Good c) (hne : c≠a) (hop : c≠-a)
    (hp : p.re=1) (hq : q.re=1) (H₁ : p*a=b*p) (H₂ : p*c=d*p) (J₁ : q*a=b*q) (J₂ : q*c=d*q) : p=q := by
  let w := p⁻¹*q
  have H : p*w=q := by simp [w,q1_ne hp]
  have commutes (x y : A) (h1 : p*x=y*p) (h2 : q*x=y*q) : w*x=x*w := by
    apply mul_left_cancel₀ (q1_ne hp)
    rw [←mul_assoc,H,←mul_assoc,h1,mul_assoc,H,h2]
  have hw := two_commuters_scalar ha hc hne hop (commutes a b H₁ J₁) (commutes c d H₂ J₂)
  rw [hw] at H
  have hre := congrArg (fun x : A=>x.re) H
  simp [hp,hq] at hre
  simpa [hre] using H
theorem normSq_sub_good {a c : A} (ha : Good a) (hc : Good c) :
    Quaternion.normSq (a-c) = 2+2*(a*c).re := by
  have A := ha.2; have C := hc.2
  simp only [Quaternion.normSq_def', ha.1,hc.1] at A C
  simp [Quaternion.normSq_def',ha.1,hc.1]; nlinarith
private theorem perp_anti (a c : A) (ha : Good a) (hc : Good c) :
    (c+(((c*a).re : ℝ):A)*a)*a + a*(c+(((c*a).re : ℝ):A)*a)=0 := by
  have H := anticommutator ha.1 c
  rw [hc.1,Quaternion.coe_zero,zero_mul,zero_add] at H
  rw [add_mul,mul_add,mul_assoc,←mul_assoc a,←Quaternion.coe_commutes (c*a).re a,
    mul_assoc,ha.sq,mul_neg_one]
  have HH : c*a+a*c-2*(((c*a).re:ℝ):A)=0 := sub_eq_zero.mpr H
  rw [two_mul] at HH; abel_nf at HH ⊢; exact HH
private theorem perp_sq (a c : A) (ha : Good a) (hc : Good c) :
    (c+(((c*a).re : ℝ):A)*a)*(c+(((c*a).re : ℝ):A)*a) = -1 + ((((c*a).re)^2 : ℝ):A) := by
  let s : ℝ := (c*a).re
  have H := anticommutator ha.1 c
  rw [hc.1,Quaternion.coe_zero,zero_mul,zero_add] at H
  change (c+(s:A)*a)*(c+(s:A)*a) = -1 + ((s^2:ℝ):A)
  have H2 : (s:A)*(c*a)+(s:A)*(a*c) = (s:A)*(2*(s:A)) := by rw [← mul_add,H]
  rw [Quaternion.coe_pow]
  rw [mul_add,add_mul,add_mul, hc.sq,←mul_assoc c,←Quaternion.coe_commutes s c]
  have H3 : (s:A)*a*((s:A)*a) = -((s:A)*(s:A)) := by
    rw [mul_assoc,←mul_assoc a,←Quaternion.coe_commutes s a,mul_assoc,ha.sq,mul_neg_one,mul_neg]
  rw [mul_assoc (s:A) a c,mul_assoc (s:A) c a,H3,pow_two]
  rw [two_mul,mul_add] at H2
  calc
    _ = -1 + ((s:A)*(c*a)+(s:A)*(a*c)) - (s:A)*(s:A) := by abel
    _ = _ := by rw [H2]; abel
private theorem comm_and_match {a c e : A} (ha : Good a) (hc : Good c) (he : Good e) (hr : (c*a).re = (e*a).re) :
    ∃ t : A, t ≠ 0 ∧ t*a=a*t ∧ t*c=e*t := by
  let z : A := (((c*a).re:ℝ):A)*a
  let u := c+z
  let v := e+z
  have hu : u*a= -(a*u) := eq_neg_iff_add_eq_zero.mpr (perp_anti a c ha hc)
  have hv : v*a= -(a*v) := eq_neg_iff_add_eq_zero.mpr (by simpa only [v,z,hr] using perp_anti a e ha he)
  have H : u*u=v*v := by
    dsimp only [u,v,z]
    rw [perp_sq a c ha hc, hr,←perp_sq a e ha he]
  have finish (t : A) (ht : t*a=a*t) (huv : t*u=v*t) : t*c=e*t := by
    have hz : t*z=z*t := by dsimp only [z]; rw [←mul_assoc,←Quaternion.coe_commutes (c*a).re t, mul_assoc, ht,mul_assoc]
    rw [show c=u-z by simp [u], show e=v-z by simp [v], mul_sub,sub_mul,huv,hz]
  by_cases hu0 : u = 0
  · have hv0 : v = 0 := by simpa [hu0] using H.symm
    exact ⟨1,one_ne_zero,by simp,finish 1 (by simp) (by simp [hu0,hv0])⟩
  by_cases hplus : v+u = 0
  · have hvu : v = -u := eq_neg_of_add_eq_zero_left hplus
    have ha0 : a≠0 := by intro hh; have H := ha.2; simp [hh] at H
    exact ⟨a,ha0,rfl,finish a rfl (by rw [hvu,neg_mul,hu,neg_neg])⟩
  · let t := (v+u)*u
    have h1 : t*a=a*t := by
      change (v+u)*u*a=a*((v+u)*u)
      rw [mul_assoc,hu,mul_neg,←mul_assoc,add_mul,hu,hv,←neg_add,neg_mul,neg_neg,←mul_add,mul_assoc]
    have h2 : t*u=v*t := by
      change (v+u)*u*u=v*((v+u)*u)
      simp only [add_mul,mul_add,mul_assoc]
      have HH := congrArg (·*u) H
      rw [mul_assoc,mul_assoc] at HH
      rw [HH,add_comm]
    exact ⟨t,mul_ne_zero hplus hu0,h1,finish t h1 h2⟩
theorem exists_two_matches {a b c d : A} (ha : Good a) (hb : Good b) (hc : Good c) (hd : Good d)
    (hop : b ≠ -a) (H : Quaternion.normSq (a-c) = Quaternion.normSq (b-d)) :
    ∃ q : A, q ≠ 0 ∧ q*a = b*q ∧ q*c=d*q := by
  let s : A := 1-b*a
  have hs : s≠0 := by intro e; exact rden_ne ha hb hop (congrArg (fun z : A=>z.re) e)
  have hs1 : s*a=b*s := raw_intertwines ha hb
  let e := action s⁻¹ d
  have he := action_good (inv_ne_zero hs) hd
  have h2 : s*e=d*s := by simp [e,action,←mul_assoc,hs]
  have h3 : action s (a*e) = b*d := by
    change s*(a*e)*s⁻¹ = b*d
    rw [←mul_assoc s, hs1,mul_assoc b s e,h2,←mul_assoc b d s,mul_assoc,mul_inv_cancel₀ hs,mul_one]
  have hr : (c*a).re=(e*a).re := by
    have h4 := congrArg (fun z : A=>z.re) h3
    rw [action_re hs] at h4
    rw [re_swap c,re_swap e,h4]
    rw [normSq_sub_good ha hc, normSq_sub_good hb hd] at H
    linarith
  obtain ⟨t,ht,h1,h2'⟩ := comm_and_match ha hc (show Good e from he) hr
  refine ⟨s*t,mul_ne_zero hs ht,?_,?_⟩
  · rw [mul_assoc,h1,←mul_assoc,hs1,mul_assoc]
  · rw [mul_assoc,h2',←mul_assoc,h2,mul_assoc]
def chart (x : Vec) : A := 1+pureVec x
@[simp] theorem chart_re (x : Vec) : (chart x).re=1 := by simp [chart]
@[simp] theorem vec_chart (x : Vec) : vec (chart x)=x := by
  rw [chart,map_add,vec_pure,show vec 1=0 by ext i; fin_cases i <;> rfl,zero_add]
private theorem eq_of_vec_re {p q : A} (hr : p.re=q.re) (hv : vec p=vec q) : p=q :=
  Quaternion.ext _ _ hr (congrFun hv 0) (congrFun hv 1) (congrFun hv 2)
theorem chart_vec {q : A} (hq : q.re=1) : chart (vec q)=q := eq_of_vec_re (by simp [hq]) (by simp)
theorem match_chart_iff {x : Vec} {a b : A} (ha : Good a) (hb : Good b) (hop : b≠-a) :
    chart x*a=b*chart x ↔ ∃ t : ℝ, x=vec (baseQ a b) + t • vec (dirQ a b) := by
  rw [matches_iff ha hb hop (chart_re _)]
  refine exists_congr fun t => ⟨fun h => ?_,fun h => ?_⟩
  · simpa [realPacket] using congrArg vec h
  · apply eq_of_vec_re <;> simp [h,realPacket,base_re (rden_ne ha hb hop),dir_re ha hb]
private def lmul (a : A) : A →ₗ[ℝ] A where
  toFun x := a*x
  map_add' _ _ := mul_add ..
  map_smul' r x := q_mul_smul a r x
private def rmul (a : A) : A →ₗ[ℝ] A where
  toFun x := x*a
  map_add' _ _ := add_mul ..
  map_smul' r x := q_smul_mul r x a
private def realPart : A →ₗ[ℝ] ℝ := QuaternionAlgebra.reₗ (-1:ℝ) 0 (-1)
theorem exists_common_chart (S T G : Finset A) (hST : ∀a∈S,∀b∈T,b≠-a) (hG : ∀q∈G,q≠0) :
    ∃ h : A, h ≠ 0 ∧ (∀ q ∈ G, (h*q).re ≠ 0) ∧ (∀ a ∈ S, ∀ b ∈ T, action h b ≠ -a) := by
  classical
  let F : (Unit ⊕ G ⊕ S × T) → Submodule ℝ A := fun i => match i with
    | .inl _ => ⊥
    | .inr (.inl q) => (realPart.comp (rmul q.1)).ker
    | .inr (.inr (a,b)) => (rmul b.1+lmul a.1).ker
  have hf (i) : F i ≠ ⊤ := by
    rcases i with _ | q | ⟨a,b⟩
    · exact bot_ne_top
    · intro H
      have hh : q.val⁻¹ ∈ F (.inr (.inl q)) := by rw [H]; trivial
      change (q.val⁻¹*q.val).re = 0 at hh
      simp [hG _ q.2] at hh
    · intro H
      have hh : (1:A) ∈ F (.inr (.inr (a,b))) := by rw [H]; trivial
      change 1*b.1+a.1*1=0 at hh
      rw [one_mul,mul_one] at hh
      exact hST _ a.2 _ b.2 (eq_neg_of_add_eq_zero_left hh)
  obtain ⟨h,hh⟩ := Submodule.exists_forall_notMem_of_forall_ne_top F hf
  have h0 : h ≠ 0 := fun H => hh (.inl ()) (by simp [H,F])
  refine ⟨h,h0,fun q hq => hh (.inr (.inl ⟨q,hq⟩)),?_⟩
  intro a ha b hb H
  apply hh (.inr (.inr (⟨a,ha⟩,⟨b,hb⟩)))
  change h*b+a*h=0
  rw [(action_eq_iff h0).mp H,neg_mul,neg_add_cancel]
def normalize (p : A) : A := p.re⁻¹ • p
@[simp] theorem normalize_re {p : A} (hr : p.re≠0) : (normalize p).re=1 := by
  change p.re⁻¹*p.re=1; exact inv_mul_cancel₀ hr
theorem normalize_match {p a b : A} (h : p*a=b*p) : (normalize p)*a=b*(normalize p) := by
  rw [normalize,q_smul_mul,q_mul_smul,h]
theorem shifted_match {h p a b : A} (hh : h≠0) (H : p*a=b*p) :
    normalize (h*p)*a = action h b * normalize (h*p) := by
  apply normalize_match
  rw [mul_assoc,H]
  change h*(b*p)=(h*b*h⁻¹)*(h*p)
  rw [mul_assoc (h*b), inv_mul_cancel_left₀ hh, mul_assoc]
end Erdos1083.SphericalMotion
end
end File_SphericalMotion

section File_SphericalInstance
/-  # Three-coordinate adapters for the spherical line packets -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Quaternion Polynomial Finset BigOperators
open MvPolynomial
open Erdos1083.SphericalSection Erdos1083.SphericalMotion
namespace Erdos1083.SphericalInstance
abbrev Poly := MvPolynomial (Fin 3) ℂ
def affParam (x v : Vec) (i : Fin 3) : ℂ[X] :=
  Polynomial.C (x i : ℂ) + Polynomial.X * Polynomial.C (v i : ℂ)
def rest (x v : Vec) : Poly →ₐ[ℂ] ℂ[X] := aeval (affParam x v)
def vars3 : Fin 4 → Poly := Fin.cases 1 X
def project : SphericalSection.R →ₐ[ℂ] Poly := aeval vars3
private theorem var_deg (i : Fin 4) : (vars3 i).totalDegree ≤ 1 := by
  induction i using Fin.cases <;> simp [vars3]
private theorem linear_subst_deg {σ τ K : Type*} [Field K]
    (y : σ → MvPolynomial τ K) (hy : ∀ i, (y i).totalDegree ≤ 1) (f : MvPolynomial σ K) :
    (aeval y f).totalDegree ≤ f.totalDegree := by
  classical
  conv_lhs => rw [←support_sum_monomial_coeff f]
  rw [map_sum]
  apply totalDegree_finsetSum_le
  intro m hm
  rw [aeval_monomial, algebraMap_eq]
  apply (totalDegree_mul _ _).trans
  simp only [totalDegree_C, zero_add, Finsupp.prod]
  refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans ?_).trans (le_totalDegree hm))
  simpa using Nat.mul_le_mul_left (m _) (hy _)
private theorem params_eq {a b : A} (ha : Good a) (hb : Good b) (hn : rden a b≠0) (i : Fin 4) :
    (rest (vec (baseQ a b)) (vec (dirQ a b))) (vars3 i) = param a b i := by
  have eqP : ∀ j : Fin 4,
      param a b j = Polynomial.C ((Quaternion.equivTuple ℝ (baseQ a b) j:ℝ):ℂ) +
        Polynomial.X*Polynomial.C ((Quaternion.equivTuple ℝ (dirQ a b) j:ℝ):ℂ) := by
    have hh (q : A) (j : Fin 4) : coords (lift q) j = ((Quaternion.equivTuple ℝ q j:ℝ):ℂ) := by fin_cases j <;> rfl
    have hs (q : A) (s : ℝ) (j : Fin 4) : Quaternion.equivTuple ℝ (s • q) j = s * Quaternion.equivTuple ℝ q j := by fin_cases j <;> rfl
    intro j; simp only [param,hh,den,baseQ,dirQ,hs,Complex.ofReal_mul, Complex.ofReal_inv,rden]
  rw [eqP]
  cases i using Fin.cases with
  | zero => simp [vars3, Quaternion.equivTuple_apply, base_re hn, dir_re ha hb]
  | succ i =>
    change (aeval _) (X i : Poly) = _
    rw [aeval_X]
    fin_cases i <;> rfl
private theorem restriction_project {a b : A} (ha : Good a) (hb : Good b) (hn : rden a b≠0) (f : R) :
    (rest (vec (baseQ a b)) (vec (dirQ a b))) (project f) = restriction a b f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [project,restriction]
  | add f g hf hg => simp [hf,hg]
  | mul_X f i hf =>
    simp only [map_mul,hf]
    have hu : project (X i) = vars3 i := aeval_X vars3 i
    have hv : restriction a b (X i) = param a b i := aeval_X (param a b) i
    rw [hu,hv,params_eq ha hb hn]
theorem affParam_rank (S T : Finset A) (hS : ∀a∈S, Good a) (hT : ∀b∈T, Good b)
    (hST : ∀a∈S, ∀b∈T, b≠ -a) (E : Finset (A×A)) (hE : E ⊆ S×ˢT) (m : ℕ) :
    ∃ f : Fin m × E → Poly, (∀ j, (f j).totalDegree ≤ S.card + T.card + 2*m) ∧
      LinearIndependent ℂ (fun j => fun e : E =>
        rest (vec (baseQ e.1.1 e.1.2)) (vec (dirQ e.1.1 e.1.2)) (f j)) := by
  have hD (a) (ha:a∈S) (b) (hb:b∈T) : rden a b ≠ 0 := (denom_pos (hS _ ha) (hT _ hb) (hST _ ha _ hb)).ne'
  obtain ⟨f,hd,hi⟩ := packet_restrictions_independent S T hS hT (fun a ha b hb => by
    change ((rden a b:ℝ):ℂ) ≠ 0; exact_mod_cast hD _ ha _ hb) E hE m
  refine ⟨fun j => project (f j), fun j => (linear_subst_deg vars3 var_deg _).trans (hd j), ?_⟩
  have h (e:E) (j) := restriction_project (hS _ (Finset.mem_product.mp (hE e.2)).1)
    (hT _ (Finset.mem_product.mp (hE e.2)).2)
    (hD _ (Finset.mem_product.mp (hE e.2)).1 _ (Finset.mem_product.mp (hE e.2)).2) (f j)
  simpa only [h] using hi
abbrev Site := EuclideanSpace ℝ (Fin 3)
def site (x : Site) : A := pureVec x.ofLp
theorem site_injective : Function.Injective site := by
  intro x y H
  have HH := congrArg vec H
  apply WithLp.ofLp_injective 2; simpa [site] using HH
theorem site_neg (x : Site) : site (-x) = -site x := map_neg pureVec x.ofLp
private theorem normSq_site (x : Site) : Quaternion.normSq (site x) = ‖x‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three,Quaternion.normSq_def']
  change 0^2+x.ofLp 0^2+x.ofLp 1^2+x.ofLp 2^2=_; ring
theorem site_good {x : Site} (hx : ‖x‖=1) : Good (site x) :=
  ⟨rfl, by rw [normSq_site,hx,one_pow]⟩
private theorem normSq_site_sub (x y : Site) : Quaternion.normSq (site x-site y) = dist x y^2 := by
  rw [dist_eq_norm_sub,←normSq_site]
  congr 1; exact (map_sub pureVec x.ofLp y.ofLp).symm
private def sourceEmb : Site ↪ A := ⟨site,site_injective⟩
theorem act_inj {h : A} (hh : h ≠ 0) : Function.Injective (action h) := by
  intro x y H
  have H' := congrArg (fun z : A => h⁻¹*z*h) H
  simpa [action,mul_assoc,hh] using H'
private def targetEmb (h : A) (hh : h ≠ 0) : Site ↪ A := ⟨fun x => action h (site x), (act_inj hh).comp site_injective⟩
def pBase (h : A) (z : Site×Site) := vec (baseQ (site z.1) (action h (site z.2)))
def pDir (h : A) (z : Site×Site) := vec (dirQ (site z.1) (action h (site z.2)))
theorem rank_rotated (P : Finset Site) (hP : ∀x∈P, ‖x‖=1) {h:A} (hh:h≠0)
    (hST : ∀a∈P,∀b∈P, action h (site b) ≠ -site a) (Y : Finset (Site×Site))
    (hY : Y⊆P×ˢP) (m : ℕ) :
    ∃ f : Fin m × Y → Poly, (∀j, (f j).totalDegree ≤ P.card + P.card +2*m) ∧
      LinearIndependent ℂ (fun j => fun e:Y => rest (pBase h e.val) (pDir h e.val) (f j)) := by
  classical
  let tEmb := targetEmb h hh
  let ι := sourceEmb.prodMap tEmb
  let e := Finset.equivMap ι Y
  have hS : ∀a∈P.map sourceEmb, Good a := by
    intro a ha; obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp ha; exact site_good (hP _ hx)
  have hT : ∀b∈P.map tEmb, Good b := by
    intro a ha; obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp ha; exact action_good hh (site_good (hP _ hx))
  have hA : ∀a∈P.map sourceEmb, ∀b∈P.map tEmb, b ≠ -a := by
    intro a ha b hb; obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hb; exact hST _ hx _ hy
  have hE : Y.map ι ⊆ (P.map sourceEmb) ×ˢ (P.map tEmb) := by
    intro k hk; obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hk
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp (hY hz)
    exact Finset.mem_product.mpr ⟨Finset.mem_map.mpr ⟨z.1,ha,rfl⟩, Finset.mem_map.mpr ⟨z.2,hb,rfl⟩⟩
  obtain ⟨f,hd,hli⟩ := affParam_rank (P.map sourceEmb) (P.map tEmb) hS hT hA _ hE m
  let ei := (Equiv.refl (Fin m)).prodCongr e
  refine ⟨f ∘ ei, fun j => by simpa using hd (ei j),?_⟩
  exact (hli.comp _ ei.injective).map' (LinearEquiv.funCongrLeft ℂ ℂ[X] e).toLinearMap
    (LinearMap.ker_eq_bot.mpr (LinearEquiv.funCongrLeft ℂ ℂ[X] e).injective)
def On (h : A) (x : Vec) (z : Site×Site) := ∃t:ℝ, pBase h z+t • pDir h z=x
theorem on_iff {a b : Site} (ha:‖a‖=1) (hb:‖b‖=1) (h:A) (hh:h≠0) (hop:action h (site b)≠-site a) (x : Vec) :
    On h x (a,b) ↔ chart x*site a = action h (site b) * chart x := by
  rw [match_chart_iff (site_good ha) (action_good hh (site_good hb)) hop]
  exact exists_congr fun _ => eq_comm
theorem exists_label_frame (P : Finset Site) (hP : ∀x∈P, ‖x‖=1) (hopp : ∀a∈P,∀b∈P,b≠-a) :
    ∃ h : A, h ≠ 0 ∧ (∀a∈P,∀b∈P, action h (site b)≠ -site a) ∧
      ∀a∈P,∀b∈P,∀c∈P,∀d∈P, dist a c=dist b d → ∃x:Vec, On h x (a,b) ∧ On h x (c,d) := by
  classical
  have noAnt (a) (ha:a∈P) (b) (hb:b∈P) : site b ≠ -site a := by
    rw [←site_neg]; exact fun H => hopp _ ha _ hb (site_injective H)
  let K := (P×P)×(P×P)
  let witnessProp (k : K) (q : A) := q ≠ 0 ∧ (dist k.1.1.val k.2.1.val=dist k.1.2.val k.2.2.val →
      q*site k.1.1.val=site k.1.2.val*q ∧ q*site k.2.1.val=site k.2.2.val*q)
  have hf (k:K) : ∃q, witnessProp k q := by
    by_cases H : dist k.1.1.val k.2.1.val=dist k.1.2.val k.2.2.val
    · obtain ⟨q,hq,h1,h2⟩ := exists_two_matches (site_good (hP _ k.1.1.2)) (site_good (hP _ k.1.2.2))
        (site_good (hP _ k.2.1.2)) (site_good (hP _ k.2.2.2))
        (noAnt _ k.1.1.2 _ k.1.2.2) (by rw [normSq_site_sub,normSq_site_sub,H])
      exact ⟨q,hq,fun _ => ⟨h1,h2⟩⟩
    · exact ⟨1,one_ne_zero, fun e=> (H e).elim⟩
  choose q hq using hf
  obtain ⟨h,hh,hframe,hopp'⟩ := exists_common_chart (P.map sourceEmb) (P.map sourceEmb) (Finset.univ.image q)
    (by intro a ha b hb; obtain ⟨y,hy,rfl⟩:=Finset.mem_map.mp ha; obtain ⟨z,hz,rfl⟩:=Finset.mem_map.mp hb; exact noAnt _ hy _ hz)
    (by intro p hp; obtain ⟨k,-,rfl⟩:=Finset.mem_image.mp hp; exact (hq k).1)
  have hs' (a) (ha:a∈P) (b) (hb:b∈P) := hopp' _ (Finset.mem_map.mpr ⟨a,ha,rfl⟩) _ (Finset.mem_map.mpr ⟨b,hb,rfl⟩)
  refine ⟨h,hh,hs',?_⟩
  intro a ha b hb c hc d hd He
  let k : K := ((⟨a,ha⟩,⟨b,hb⟩),(⟨c,hc⟩,⟨d,hd⟩))
  obtain ⟨h1,h2⟩ := (hq k).2 He
  let p := normalize (h * q k)
  have hr : p.re=1 := normalize_re (hframe _ (Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩))
  refine ⟨vec p,(on_iff (hP _ ha) (hP _ hb) h hh (hs' _ ha _ hb) _).2 ?_,
    (on_iff (hP _ hc) (hP _ hd) h hh (hs' _ hc _ hd) _).2 ?_⟩
  · rw [chart_vec hr]; exact shifted_match hh h1
  · rw [chart_vec hr]; exact shifted_match hh h2
end Erdos1083.SphericalInstance
end
end File_SphericalInstance

section File_SphericalStars
/-  # Regular stars and tangent-plane clipping for spherical motion packets -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Finset BigOperators
open Erdos1083.SphericalMotion Erdos1083.SphericalSection
namespace Erdos1083.SphericalInstance
private theorem fst_star_inj (P : Finset Site) (hP : ∀x ∈ P, ‖x‖=1) {h:A} (hh:h≠0)
    (hST : ∀a∈P,∀b∈P,action h (site b)≠ -site a) (p : Vec) :
    Set.InjOn (Prod.fst : Site×Site → Site) ↑(SegmentEnergy.star (P ×ˢ P) (pBase h) (pDir h) p) := by
  rintro ⟨a,b⟩ hz ⟨a',b'⟩ hz' he
  change a=a' at he; subst a'
  obtain ⟨hl,hon⟩ := SegmentEnergy.mem_star.mp hz
  obtain ⟨hl',hon'⟩ := SegmentEnergy.mem_star.mp hz'
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp hl
  obtain ⟨_,hb'⟩ := Finset.mem_product.mp hl'
  have h₁ := (on_iff (hP _ ha) (hP _ hb) h hh (hST _ ha _ hb) p).1 hon
  have h₂ := (on_iff (hP _ ha) (hP _ hb') h hh (hST _ ha _ hb') p).1 hon'
  have hp : chart p ≠ 0 := by intro H; simpa [H] using chart_re p
  exact Prod.ext rfl (site_injective ((act_inj hh) (mul_right_cancel₀ hp (h₁.symm.trans h₂))))
theorem star_card (P : Finset Site) (hP : ∀x∈P,‖x‖=1) {h:A} (hh:h≠0)
    (hST : ∀a∈P,∀b∈P,action h (site b)≠ -site a) (p : Vec) :
    (SegmentEnergy.star (P ×ˢ P) (pBase h) (pDir h) p).card ≤ P.card :=
  Finset.card_le_card_of_injOn Prod.fst
    (fun _ hz => (Finset.mem_product.mp (SegmentEnergy.mem_star.mp hz).1).1) (fst_star_inj P hP hh hST p)
theorem uniq_labels (P : Finset Site) (hP : ∀x∈P,‖x‖=1) (hanti : ∀x∈P, -x ∉ P) {h:A} (hh:h≠0)
    (hST : ∀a∈P,∀b∈P,action h (site b)≠ -site a) :
    ∀ z ∈ P ×ˢ P, ∀ z' ∈ P ×ˢ P, ∀ p q : Vec, p ≠ q → On h p z → On h q z → On h p z' → On h q z' → z=z' := by
  rintro ⟨a,b⟩ hl ⟨c,d⟩ hl' p q hpq h1 h2 h3 h4
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp hl
  obtain ⟨hc,hd⟩ := Finset.mem_product.mp hl'
  by_cases H : a=c
  · exact fst_star_inj P hP hh hST p (SegmentEnergy.mem_star.mpr ⟨hl,h1⟩) (SegmentEnergy.mem_star.mpr ⟨hl',h3⟩) H
  exfalso; apply hpq
  have h := eq_of_two_matches (site_good (hP _ ha)) (site_good (hP _ hc)) (fun e => H (site_injective e).symm)
    (by intro e; rw [←site_neg] at e; exact hanti _ ha (site_injective e ▸ hc))
    (chart_re p) (chart_re q)
    ((on_iff (hP _ ha) (hP _ hb) _ hh (hST _ ha _ hb) _).1 h1)
    ((on_iff (hP _ hc) (hP _ hd) _ hh (hST _ hc _ hd) _).1 h3)
    ((on_iff (hP _ ha) (hP _ hb) _ hh (hST _ ha _ hb) _).1 h2)
    ((on_iff (hP _ hc) (hP _ hd) _ hh (hST _ hc _ hd) _).1 h4)
  simpa only [vec_chart] using congrArg vec h
private def planeForm (n : Vec) : Site →ₗ[ℝ] ℝ :=
  (normalMap n).comp (WithLp.linearEquiv 2 ℝ Vec).toLinearMap
private theorem ker_finrank {n : Vec} (hn : n ≠ 0) : Module.finrank ℝ (planeForm n).ker ≤ 2 := by
  have hk : (planeForm n).ker ≠ ⊤ := by
    intro h; apply hn; ext i
    have H : WithLp.toLp 2 (Pi.single i (1:ℝ) : Vec) ∈ (planeForm n).ker := by rw [h]; trivial
    change (∑ j, n j * (Pi.single i (1:ℝ) : Vec) j) = 0 at H
    simpa [Pi.single_apply] using H
  have hf := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hk)
  have hf' : Module.finrank ℝ (planeForm n).ker < 3 := by simpa using hf
  omega
private theorem span_pair_eq_ker (P : Finset Site) (hsep : ProjectivePrune.Separated P) {a b : Site}
    (ha : a ∈ P) (hb : b ∈ P) (ha0 : a ≠ 0) (hab : a ≠ b) {n : Vec} (hn : n≠0)
    (h1 : a ∈ (planeForm n).ker) (h2 : b ∈ (planeForm n).ker) :
    Submodule.span ℝ ({a,b} : Set Site) = (planeForm n).ker := by
  have H : Submodule.span ℝ ({a} : Set Site) < Submodule.span ℝ ({a,b} : Set Site) := by
    apply lt_of_le_of_ne (Submodule.span_mono (by simp))
    intro e
    have hb' : b ∈ Submodule.span ℝ ({a,b} : Set Site) := Submodule.subset_span (by simp)
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (e.symm ▸ hb')
    exact hab (hsep _ ha _ hb c hc)
  have h12 := Submodule.finrank_lt_finrank_of_lt H
  rw [finrank_span_singleton ha0] at h12
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.span_le.mpr
    intro x hx; rcases Set.mem_insert_iff.mp hx with rfl | h
    · exact h1
    · exact Set.mem_singleton_iff.mp h ▸ h2
  · exact (ker_finrank hn).trans h12
set_option maxHeartbeats 800000 in
theorem clip_star (P : Finset Site) (hP : ∀x∈P,‖x‖=1) (hanti : ∀x∈P,-x∉P) {h:A} (hh:h≠0)
    (hST : ∀a∈P,∀b∈P,action h (site b)≠ -site a) (T : ℕ) :
    ∀ p, ∀ U ⊆ SegmentEnergy.star (P ×ˢ P) (pBase h) (pDir h) p, ∀ w : Vec, w ≠ 0 →
      (∀ z ∈ U, ∑ i, w i * pDir h z i = 0) → T < U.card →
      ∀ z ∈ U, ∀ z' ∈ U, (z.1,z'.1) ∉ P.offDiag \ ProjectivePrune.prDiscarded P T := by
  classical
  intro p U hU w hw hwdht hc z hz z' hz' hgood
  have hmem (y : Site×Site) (hy : y ∈ U) := SegmentEnergy.mem_star.mp (hU hy)
  have hP1 (y : Site×Site) (hy:y∈U) := (Finset.mem_product.mp (hmem _ hy).1).1
  have hP2 (y : Site×Site) (hy:y∈U) := (Finset.mem_product.mp (hmem _ hy).1).2
  obtain ⟨n,hn,hPull⟩ := tangent_normal (chart_re p) hw
  have hF (y : Site×Site) (hy:y∈U) : y.1 ∈ (planeForm n).ker := by
    obtain ⟨a,b⟩ := y
    have ha : a ∈ P := hP1 (a,b) hy
    have hb : b ∈ P := hP2 (a,b) hy
    have hG : Good (action h (site b)) := action_good hh (site_good (hP b hb))
    have hm := (on_iff (hP a ha) (hP b hb) h hh (hST a ha b hb) p).1 (hmem (a,b) hy).2
    have hdir := hwdht (a,b) hy
    change dot w (vec (dirQ (site a) (action h (site b)))) = 0 at hdir
    change dot n a.ofLp = 0
    have H := hPull (site a) (action h (site b)) (site_good (hP a ha)) hG (hST a ha b hb) hm hdir
    simpa only [site,vec_pure] using H
  obtain ⟨hle,hnot⟩ := Finset.mem_sdiff.mp hgood
  have sep := ProjectivePrune.separated_of_unit_noAntipodes P hP hanti
  have haz := hP _ (hP1 _ hz)
  have hspan := span_pair_eq_ker P sep (hP1 _ hz) (hP1 _ hz') (fun e => by simp [e] at haz)
    (Finset.mem_offDiag.mp hle).2.2 hn (hF _ hz) (hF _ hz')
  apply hnot
  apply Finset.mem_filter.mpr ⟨hle,?_⟩
  rw [hspan]
  exact hc.le.trans <| Finset.card_le_card_of_injOn Prod.fst
    (fun y hy => Finset.mem_filter.mpr ⟨hP1 y hy,hF y hy⟩) ((fst_star_inj P hP hh hST p).mono hU)
end Erdos1083.SphericalInstance
end
end File_SphericalStars

section File_SphericalEstimate
/-  # Almost-linear chord-distance palette bound on the two-sphere -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Finset BigOperators
open Finset
open Erdos1083.SphericalMotion Erdos1083.SphericalSection
namespace Erdos1083.SphericalInstance
theorem low_edges (P : Finset Site) (hP : ∀x∈P,‖x‖=1) {h:A} (hh:h≠0)
    (hST : ∀a∈P,∀b∈P,action h (site b)≠ -site a) (r : ℕ) :
    (SegmentEnergy.lowEdges (P ×ˢ P) (pBase h) (pDir h) r).card ≤ 50*(r+1)*P.card^3 := by
  classical
  by_cases h0 : P=∅
  · simp [h0, SegmentEnergy.lowEdges]
  have hn : 1 ≤ P.card := card_pos.mpr (nonempty_iff_ne_empty.mpr h0)
  let n := P.card
  have hD : n+n+2*n+1 ≤ 5*n := by dsimp only [n]; omega
  have hDR : (n+n+2*n)*r+1 ≤ n*(4*r+1) := by dsimp only [n] at *; nlinarith only [hn]
  have hK : (n+n+2*n+1)*((n+n+2*n)*r+1) ≤ n*(25*(r+1)*n) := by
    calc _ ≤ (5*n)*(n*(4*r+1)) := Nat.mul_le_mul hD hDR
         _ ≤ _ := by nlinarith only [Nat.zero_le (n*n*r), Nat.zero_le (n*n)]
  have hl := LowLineEdges.low_edges_bound_of_affine_rank (P ×ˢ P) (pBase h) (pDir h) hn
    (fun E hE => rank_rotated P hP hh hST E hE n) hK
  change (SegmentEnergy.lowEdges (P ×ˢ P) (pBase h) (pDir h) r).card ≤ _ at hl
  exact hl.trans_eq (by simp only [Finset.card_product,n]; ring)
theorem chord_energy (P : Finset Site) (hP : ∀x∈P,‖x‖=1) (hanti : ∀x∈P,-x∉P) (T:ℕ) :
    (P.offDiag \ ProjectivePrune.prDiscarded P T).card^2 ≤ distinctDistances P *
      (50*(4*T+1)*P.card^3 + ((Nat.log 2 P.card+1)*(Nat.log 2 (P.card^2)+1))*(80000*P.card^3)) := by
  classical
  let D := P.offDiag \ ProjectivePrune.prDiscarded P T
  have hD : D ⊆ P.offDiag := sdiff_subset
  obtain ⟨h,hh,hST,hcov⟩ := exists_label_frame P hP (fun a ha _ hb he => hanti a ha (he ▸ hb))
  have hE := SegmentEnergy.good_energy P D hD (fun z => dist z.1 z.2) (distanceSet P)
    (fun _ hz => mem_image_of_mem _ (hD hz)) (pBase h) (pDir h) T (fun u hu w hw he => by
      obtain ⟨ha,hb,_⟩ := mem_offDiag.mp (hD hu); obtain ⟨hc,hd,_⟩ := mem_offDiag.mp (hD hw)
      exact hcov u.1 ha w.1 hc u.2 hb w.2 hd he)
    (star_card P hP hh hST) (uniq_labels P hP hanti hh hST) (clip_star P hP hanti hh hST T)
  exact hE.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right (low_edges P hP hh hST (4*T)) _))
theorem bound_noAntipodes {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ P : Finset Site, (∀x∈P,‖x‖=1) → (∀x∈P,-x∉P) →
      (P.card:ℝ) ≤ C*((distinctDistances P:ℝ)+1)^(1+ε) := by
  classical
  let T : ℕ := 100000000
  let K := 50*(4*T+1)
  obtain ⟨C,hC,H⟩ := SegmentEnergy.uniform_palette K hε
  refine ⟨C,hC,?_⟩
  intro P hP hanti
  let B := ProjectivePrune.prDiscarded P T
  have hB : B ⊆ P.offDiag := Finset.filter_subset ..
  have hb := PalettePrune.projective_discarded_bound PlanarST.partition2D P hP hanti (t:=T) (by decide)
  have hb' : (B.card:ℝ) ≤ 3000000*(P.card:ℝ)^2/100000000 + 4*P.card*((2*distinctDistances P+1:ℕ):ℝ) := by
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,T] using hb
  apply H
  apply (SegmentEnergy.many_good_or_small_finset P B hB (distinctDistances P) (2*distinctDistances P+1) (by omega) hb').imp_right
  intro hgood
  exact SegmentEnergy.palette_linear_log _ _ _ _ K hgood le_rfl (chord_energy P hP hanti T)
theorem sphere_bound {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ P : Finset Site, (∀x∈P,‖x‖=1) → (P.card:ℝ) ≤ C*((distinctDistances P:ℝ)+1)^(1+ε) := by
  classical
  obtain ⟨C,hC,H⟩ := bound_noAntipodes hε
  refine ⟨2*C,by linarith,?_⟩
  intro P hP
  obtain ⟨Q,hQ,hhalf,hanti⟩ := ProjectivePrune.exists_noAntipodes_subset P (fun h => by simpa using hP 0 h)
  have hQp := H Q (fun x hx => hP x (hQ hx)) hanti
  have hPal : distinctDistances Q ≤ distinctDistances P :=
    card_le_card (image_subset_image (offDiag_mono hQ))
  calc (P.card:ℝ) ≤ 2 * (Q.card:ℝ) := by exact_mod_cast hhalf
       _ ≤ 2 * (C * ((distinctDistances Q:ℝ)+1)^(1+ε)) := by gcongr
       _ ≤ 2 * (C * ((distinctDistances P:ℝ)+1)^(1+ε)) := by gcongr
       _ = _ := by ring
end Erdos1083.SphericalInstance
end
end File_SphericalEstimate

section File_SphericalBase
/-  # The two-sphere base case of distance dimension induction -/
namespace Erdos1083.SphericalBase
theorem spherical_two : DimensionCap.Spherical 2 := by
  intro ε hε
  simpa only [Nat.cast_ofNat, show (2:ℝ)/2=1 by norm_num] using SphericalInstance.sphere_bound hε
end Erdos1083.SphericalBase
end File_SphericalBase

section File_DistanceEndpoint
/-  # Exact exponent endpoint of the simultaneous dimension induction -/
open Filter
open scoped EuclideanGeometry
namespace Erdos1083.DistanceEndpoint
theorem base : DimensionCap.Euclidean 2 ∧ DimensionCap.Spherical 2 :=
  ⟨EuclideanBase.euclidean_two, SphericalBase.spherical_two⟩
theorem exponent_of_cap {d : ℕ} (hd : 0 < d) (h : DimensionCap.Euclidean d) :
    ∃ o : ℕ → ℝ, o =o[atTop] (1 : ℕ → ℝ) ∧ ∀ᶠ n : ℕ in atTop,
      (minimalDistinctDistances (ℝ^d) n : ℝ) = (n:ℝ)^((2:ℝ)/(d:ℝ)-o n) := by
  let _ : NeZero d := ⟨hd.ne'⟩
  exact (minimalDistinctDistances_rpow_iff (Eventually.of_forall fun _ => minimalDistinctDistances_rpow_upper hd)).mpr
    (DimensionCap.Euclidean.eventual_lower hd h)
theorem of_dimension_steps
    (hE3 : DimensionCap.Euclidean 3) (hS3 : DimensionCap.Spherical 3)
    (hE : ∀ d : ℕ, 4 ≤ d → (∀ j : ℕ, 2 ≤ j → j < d → DimensionCap.Euclidean j ∧ DimensionCap.Spherical j) →
      DimensionCap.Euclidean d)
    (hS : ∀ d : ℕ, 4 ≤ d → (∀ j : ℕ, 2 ≤ j → j < d → DimensionCap.Euclidean j ∧ DimensionCap.Spherical j) →
      DimensionCap.Spherical d) :
    ∀ d : ℕ, 3 ≤ d → ∃ o : ℕ → ℝ, o =o[atTop] (1 : ℕ → ℝ) ∧
      ∀ᶠ n : ℕ in atTop,
        (minimalDistinctDistances (ℝ^d) n : ℝ) = (n : ℝ) ^ ((2 : ℝ) / (d : ℝ) - o n) := by
  intro d hd
  apply exponent_of_cap (by omega)
  exact (DimensionCap.simultaneous base ⟨hE3,hS3⟩ (fun k hk ih => ⟨hE k hk ih,hS k hk ih⟩) d (by omega)).1
end Erdos1083.DistanceEndpoint
end File_DistanceEndpoint

