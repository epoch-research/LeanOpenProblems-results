import Submission.QuaternionMotions
import Submission.StudyPointBound
import Submission.PreparedDirectionTests
import Submission.MotionMomentPackets
import Submission.Sphere3CountInput
import Submission.PlaneCurveTests
import Submission.OrdinaryCutFamily31
import Submission.Spherical3LineEventual
import Submission.GnomonicLineCap
import Submission.PhysicalRows
import Submission.ReducedUnion
import Submission.StudyMoment
import Submission.ShiftedDimension
import Submission.RetainedCurveCap
import Submission.DistanceEndpoint
import Submission.EuclideanThreeProfile
import Submission.Sphere3CountOfRadial
import Submission.PhysicalProjectionBound

/-! # Cayley Distance Endpoint and its supporting estimates -/

section File_EuclideanCloudClipping
/-  # Source-cardinality clipping for Euclidean pairs -/
namespace Erdos1083.EuclideanCloudClipping
open CloudCharge
open scoped EuclideanGeometry
variable {k : Type} [Field k] {d m : ℕ} {ι : Type*}
abbrev a (ρ : ℝ →+* k) (z : ℝ^d × ℝ^d) (i : Fin d) : k := ρ (z.1 i)
abbrev b (ρ : ℝ →+* k) (z : ℝ^d × ℝ^d) (i : Fin d) : k := ρ (z.2 i)
abbrev rootB (ρ : ℝ →+* k) (z : ℝ^(m+1) × ℝ^(m+1)) : Fin (m+1) → k :=
  Fin.cons (-b ρ z 0) (Fin.tail (b ρ z))
def raw (ρ : ℝ →+* k) (p q : ℝ^d × ℝ^d) : Fin d ⊕ Fin d → k :=
  Sum.elim (b ρ q - b ρ p) (a ρ q - a ρ p)
private theorem map_dist_sq (ρ : ℝ →+* k) (x y : ℝ^d) :
    ρ (dist x y ^ 2) = ∑ i, (ρ (x i) - ρ (y i)) ^ 2 := by
  simp only [EuclideanSpace.dist_sq_eq, Real.dist_eq, sq_abs, map_sum, map_pow, map_sub]
theorem eqDist_iff (ρ : ℝ →+* k) (z q : ℝ^d × ℝ^d) :
    EqDist (a ρ z) (b ρ z) (a ρ q) (b ρ q) ↔ dist z.1 q.1 = dist z.2 q.2 := by
  unfold EqDist a b
  rw [← map_dist_sq ρ z.1 q.1, ← map_dist_sq ρ z.2 q.2, ρ.injective.eq_iff,
    sq_eq_sq₀ dist_nonneg dist_nonneg]
theorem eqDist_of_dist_eq (ρ : ℝ →+* k) {z q : ℝ^d × ℝ^d}
    (h : dist z.1 q.1 = dist z.2 q.2) : EqDist (a ρ z) (b ρ z) (a ρ q) (b ρ q) :=
  (eqDist_iff ρ z q).2 h
private theorem rootB_sq (ρ : ℝ →+* k) (z q : ℝ^(m+1) × ℝ^(m+1)) :
    (∑ i, (rootB ρ z i - rootB ρ q i) ^ 2) = ∑ i, (b ρ z i - b ρ q i) ^ 2 := by
  apply Finset.sum_congr rfl
  intro i _
  refine Fin.cases ?_ (fun _ => rfl) i
  change (-b ρ z 0 - -b ρ q 0) ^ 2 = (b ρ z 0 - b ρ q 0) ^ 2
  ring
theorem card_le_source {X Y : Type*} [PseudoMetricSpace X] [MetricSpace Y]
    {U : Finset ι} {Q : Finset X} (tag : ι → X × Y) (hi : Set.InjOn tag ↑U)
    (hs : ∀ i ∈ U, (tag i).1 ∈ Q)
    (hc : ∀ i ∈ U, ∀ j ∈ U, dist (tag i).1 (tag j).1 = dist (tag i).2 (tag j).2) :
    U.card ≤ Q.card := by
  apply Finset.card_le_card_of_injOn (fun i => (tag i).1) (fun i h => hs i h)
  intro i hiU j hjU he
  apply hi hiU hjU
  refine Prod.ext he (dist_eq_zero.mp ?_)
  simpa only [he, dist_self] using (hc i hiU j hjU).symm
theorem rootTagged (ρ : ℝ →+* k) {Q : Finset (ℝ^(m+1))} {Z : Finset ι}
    (tag : ι → ℝ^(m+1) × ℝ^(m+1)) (hi : Set.InjOn tag ↑Z)
    (hs : ∀ i ∈ Z, (tag i).1 ∈ Q) {D mult : ℕ} (hQ : Q.card ≤ mult * D ^ m) :
    PointClip Z (fun i => a ρ (tag i)) (fun i => rootB ρ (tag i)) D mult := by
  intro U hU hn
  refine (card_le_source tag (hi.mono hU) (fun i h => hs i (hU h)) ?_).trans hQ
  intro i hiU j hjU
  apply (eqDist_iff ρ (tag i) (tag j)).1
  simpa only [EqDist, rootB_sq] using hn i hiU j hjU
theorem root (ρ : ℝ →+* k) (Q : Finset (ℝ^(m+1))) {D : ℕ} (hQ : Q.card ≤ D ^ m) :
    PointClip (Q ×ˢ Q) (a ρ) (rootB ρ) D 1 :=
  rootTagged ρ (Q := Q) id Function.injective_id.injOn
    (fun _ h => (Finset.mem_product.mp h).1) (by simpa only [one_mul] using hQ)
theorem raysTagged (ρ : ℝ →+* k) (p : ℝ^(m+1) × ℝ^(m+1)) {Q : Finset (ℝ^(m+1))}
    {Z : Finset ι} (tag : ι → ℝ^(m+1) × ℝ^(m+1)) (hi : Set.InjOn tag ↑Z)
    (hs : ∀ i ∈ Z, (tag i).1 ∈ Q) {D mult : ℕ} (hm : 1 ≤ m)
    (hQ : Q.card ≤ mult * D ^ (m-1)) : RayClip Z (fun i => raw ρ p (tag i)) D mult := by
  intro U hU hn
  have hcard : U.card ≤ Q.card := by
    apply card_le_source tag (hi.mono hU) (fun i h => hs i (hU h))
    intro i hiU j hjU
    apply (eqDist_iff ρ (tag i) (tag j)).1
    simpa only [one_smul, EqDist, raw, Function.comp_apply, Sum.elim_inr, Sum.elim_inl,
      Pi.sub_apply, sub_sub_sub_cancel_right] using hn i hiU j hjU 1 1
  change U.card * D ≤ mult * D ^ m
  calc
    U.card * D ≤ (mult * D ^ (m-1)) * D := Nat.mul_le_mul_right D (hcard.trans hQ)
    _ = mult * D ^ m := by rw [Nat.mul_assoc, ← pow_succ, Nat.sub_add_cancel hm]
theorem rays (ρ : ℝ →+* k) (p : ℝ^(m+1) × ℝ^(m+1)) {Q : Finset (ℝ^(m+1))}
    {Z : Finset (ℝ^(m+1) × ℝ^(m+1))} (hZ : Z ⊆ Q ×ˢ Q) {D mult : ℕ} (hm : 1 ≤ m)
    (hQ : Q.card ≤ D ^ (m-1)) (hmult : 1 ≤ mult) : RayClip Z (raw ρ p) D mult :=
  raysTagged ρ p (Q := Q) id Function.injective_id.injOn
    (fun _ h => (Finset.mem_product.mp (hZ h)).1) hm (hQ.trans (Nat.le_mul_of_pos_left _ hmult))
end Erdos1083.EuclideanCloudClipping
end File_EuclideanCloudClipping

section File_EuclideanHigher
/-  # The higher-dimensional Euclidean incidence profile -/
noncomputable section
namespace Erdos1083.EuclideanHigher
open Filter PhysicalRows HouseholderRows HouseholderScale EuclideanCloudClipping
open scoped EuclideanGeometry
variable {K : Type} [Field K] [Algebra ℂ K]
local notation "ρ" => algebraMap ℝ ℂ
private theorem unitMarginal {d D : ℕ} {p : ℝ^d} {B : Finset (ℝ^d)}
    (T : PreparedDirectionTests.Tests.{0} B (· - p) D) {J : Type*} (x : J → ℝ^d)
    (hx : ∀ j, x j ∈ B) :
    AngularFieldRank.Marginal (fun j => (IntrinsicEuclideanRay.dir p (x j)).ofLp) D :=
  SampleRegular.marginal_of_values (fun v : ℝ^d => v.ofLp) (B.image (IntrinsicEuclideanRay.dir p))
    (fun j => IntrinsicEuclideanRay.dir p (x j)) (fun j => Finset.mem_image_of_mem _ (hx j))
    (T.unit (EuclideanSpace.basisFun (Fin d) ℝ))
theorem tests {m D R mult : ℕ} {Q : Finset (ℝ^(m+1))} {S : Finset (Label (ℝ^(m+1)))}
    (hm : 1 ≤ m) (hS : S ⊆ Q.offDiag) (hs : distinctDistances Q ≤ D) (hR : R ≤ D)
    (hp : Q.card ≤ D^m) (hc : Q.card ≤ D^(m-1)) (hmu : 1 ≤ mult)
    (hf : ∀ p w, fiber Q S p (fun x => unitVec (x-p)) w ≤ mult)
    (hr : ∀ p ∈ Q, PreparedDirectionTests.Tests.{0} (row Q S p) (· - p) R)
    (act : Unit → ℝ^(m+1) → ℝ^(m+1)) :
    Tests K (Q ×ˢ Q) (accepted Q S act (fun _ => False)) (a ρ) (b ρ) D 8 mult := by
  classical
  constructor
  · exact ⟨4*distinctDistances Q, by omega, PhysicalCloudInputs.euclidean_root_reg Q ρ le_rfl⟩
  · exact EuclideanCloudClipping.root ρ Q hp
  · intro p hpQ
    rw [accepted_false]
    refine ⟨R+R+2*(2*D+1), by omega, ?_⟩
    let Z := candidates Q S p
    have hmemb {x y : ℝ^(m+1)} (hxy : (x,y) ∈ S) : y ∈ row Q S x := by
      simpa only [row, Finset.mem_filter] using And.intro (Finset.mem_offDiag.mp (hS hxy)).2.1 hxy
    have hs1 (q : Label (ℝ^(m+1))) (hq : q ∈ Z) := ((mem_candidates ..).mp hq).2.1
    have hs2 (q : Label (ℝ^(m+1))) (hq : q ∈ Z) := ((mem_candidates ..).mp hq).2.2.1
    apply PhysicalCloudInputs.euclidean_ray_reg (K:=K) (Z:=Z) p
      (fun q hq => ((mem_candidates ..).mp hq).2.2.2)
      (fun q hq => (Finset.mem_offDiag.mp (hS (hs1 q hq))).2.2)
      (row Q S p.1) (fun q hq => hmemb (hs1 q hq)) _
      (unitMarginal (hr p.1 (Finset.mem_product.mp hpQ).1) (fun q : Z => q.val.1)
        (fun q => hmemb (hs1 q.val q.property)))
      (unitMarginal (hr p.2 (Finset.mem_product.mp hpQ).2) (fun q : Z => q.val.2)
        (fun q => hmemb (hs2 q.val q.property))) ρ (2*D+1)
    intro u
    refine le_trans (le_of_eq ?_) (hf p.1 u)
    unfold fiber
    apply congrArg Finset.card
    exact @Finset.filter_congr_decidable _ (row Q S p.1)
      (fun x => IntrinsicEuclideanRay.dir p.1 x = u) (fun _ => inferInstance)
      (fun _ => Classical.propDecidable _)
  · intro p _
    rw [accepted_false]
    exact EuclideanCloudClipping.rays ρ p (Q:=Q)
      (fun q hq => ((mem_candidates ..).mp hq).1) hm
      (hc.trans (Nat.pow_le_pow_left (by omega) _)) hmu
theorem profile_of_projector {m fee : ℕ} (hm : 3 ≤ m)
    (ih : ∀ j, 2 ≤ j → j < m+1 → DimensionCap.Euclidean j ∧ DimensionCap.Spherical j)
    {M : Matrix (Fin (m+1)) (Fin (m+1)) K} (law : Projector (Label (ℝ^(m+1))) ℂ m 8 fee M) :
    RankProfile Unit K m (fun _ : Finset (ℝ^(m+1)) => True) := by
  intro δ hδ ξ hξ
  refine ⟨allowance 1 fee 100000000, allowance_nonneg .., ?_⟩
  have hprepare := PreparedDirectionTests.euclidean.{0} (d:=m+1) (by omega) ih hδ 1 le_rfl
  filter_upwards [hprepare, eventually_ge_atTop 1] with n hrows hn
  intro Q hcard _ hpal
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hexp : (2:ℝ)/(m+1 : ℕ) = alpha m := by simp only [alpha,Nat.cast_add,Nat.cast_one]
  obtain ⟨S,hS,hden,hf,hr⟩ := hrows Q hcard.le (by simp [hcard]) (by simpa only [hexp] using hpal)
  let D := degree m n ξ
  have hlo : (n:ℝ)^(alpha m+ξ) ≤ D := (degree_bounds (m:=m) hn hξ.le).2.1
  have hs : distinctDistances Q ≤ D := by
    have h' := (hpal.le.trans (Real.rpow_le_rpow_of_exponent_le hn' (show alpha m-δ ≤ alpha m+ξ by linarith))).trans hlo
    exact_mod_cast h'
  have hR : ⌊(n:ℝ)^((2:ℝ)/(m+1 : ℕ))⌋₊ ≤ D := by
    rw [hexp]
    exact_mod_cast (Nat.floor_le (by positivity : 0 ≤ (n:ℝ)^(alpha m))).trans
      ((Real.rpow_le_rpow_of_exponent_le hn' (show alpha m ≤ alpha m+ξ by linarith)).trans hlo)
  let act : Unit → ℝ^(m+1) → ℝ^(m+1) := fun _ x => x
  have htest := tests (K:=K) (D:=D) (by omega) hS hs hR (hcard.le.trans (size_le_degree (by omega) hn hξ.le).2)
    (hcard.le.trans (all_sites_le_angular_power hm hn hξ.le)) (by decide) hf hr act
  refine ⟨Q,by rfl,?_⟩
  exact exists_control (by omega) hn hξ.le law act (fun _ => False) (a ρ) (b ρ) htest
    hS hden (by simp only [one_mul,hcard,le_rfl]) hcard.le
    (fun _ _ _ _ he => eqDist_of_dist_eq ρ he) (Cover.no_high _ _ _ (by positivity))
theorem of_projector {m fee : ℕ} (hm : 3 ≤ m)
    (ih : ∀ j, 2 ≤ j → j < m+1 → DimensionCap.Euclidean j ∧ DimensionCap.Spherical j)
    {M : Matrix (Fin (m+1)) (Fin (m+1)) K} (law : Projector (Label (ℝ^(m+1))) ℂ m 8 fee M) :
    DimensionCap.Euclidean (m+1) := by
  let _ : Infinite K := Infinite.of_injective (algebraMap ℂ K) (algebraMap ℂ K).injective
  exact euclidean_of_profile (profile_of_projector hm ih law)
end Erdos1083.EuclideanHigher
end
end File_EuclideanHigher

section File_HigherSphereSetup
/-  # Physical data on one retained high-dimensional spherical cloud -/
namespace Erdos1083.HigherSphereSetup
open Filter Finset HouseholderScale SphericalCoordinates PhysicalRows
open scoped BigOperators Matrix RealInnerProductSpace
structure Data {m : ℕ} (Q : Finset (E ((m+1)+1))) (S : Finset (HouseholderRows.Label (E ((m+1)+1))))
    (R : Frame (m+1)) (D : ℕ) : Prop where
  unit : UnitCloud Q
  noAnti : NoAntipodes Q
  good : Good R Q
  edge : S ⊆ Q.offDiag
  dense : Q.card^2 ≤ 4 * S.card
  pal : distinctDistances Q ≤ D
  pointBudget : Q.card ≤ D^m
  rayBudget : Q.card ≤ (2*D+1)^((m+1)-2)
  fibers : ∀ p u, PhysicalRows.fiber Q S p (radial p) u ≤ 100000000
  tests : ∀ {ι : Type} (p : E ((m+1)+1)), p ∈ Q → ∀ x : ι → E ((m+1)+1),
    (∀ i, (p,x i) ∈ S) → AngularFieldRank.Marginal (fun i => (radial p (x i)).ofLp) D
private theorem radial_test {d D : ℕ} {p : E (d+1)} {Q : Finset (E (d+1))}
    {S : Finset (E (d+1) × E (d+1))} (hu : ‖p‖=1) (hS : S ⊆ Q.offDiag)
    (h : PreparedDirectionTests.Tests.{0} (row Q S p) (PinDimension.tangentProjection p) D)
    {ι : Type} (x : ι → E (d+1)) (hx : ∀ i, (p,x i) ∈ S) :
    AngularFieldRank.Marginal (fun i => (radial p (x i)).ofLp) D := by
  classical
  let W := (ℝ ∙ p)ᗮ
  let b := stdOrthonormalBasis ℝ W
  let v := fun x : E (d+1) => unitVec (PinDimension.tangentProjection p x)
  have memRow (i : ι) : x i ∈ row Q S p := by
    simp only [row, mem_filter]
    exact ⟨(mem_offDiag.mp (hS (hx i))).2.1, hx i⟩
  have H := SampleRegular.marginal_tangent W b ((row Q S p).image v) (fun i => v (x i))
    (fun i => mem_image_of_mem _ (memRow i)) (h.unit b)
  have eq (y : E (d+1)) : (v y : E (d+1)) = radial p y :=
    PreparedDirectionTests.coe_unit_tangent hu y
  simpa only [eq] using H
theorem eventual_data {m : ℕ} (hm : 3 ≤ m)
    (ih : ∀ j, 2 ≤ j → j < m+1 → DimensionCap.Spherical j)
    {δ ξ : ℝ} (hδ : 0 < δ) (hξ : 0 < ξ) : ∀ᶠ n : ℕ in atTop,
    ∀ P : Finset (E ((m+1)+1)), P.card = n → UnitCloud P →
      (distinctDistances P:ℝ) < (n:ℝ)^(alpha m - δ) →
      ∃ Q ⊆ P, n ≤ 2*Q.card ∧ Q.card ≤ n ∧
        ∃ (S : Finset (HouseholderRows.Label (E ((m+1)+1)))) (R : Frame (m+1)),
          Data Q S R (degree m n ξ) := by
  have hd : 4 ≤ m+1 := by omega
  filter_upwards [PreparedDirectionTests.spherical.{0} hd ih hδ 2 (by norm_num),
    eventually_ge_atTop (1:ℕ)] with n hrow hn
  intro P hP hu hpal
  obtain ⟨Q,hQP,hQ,hanti⟩ := antipodal_slice hu
  have hden : n ≤ 2*Q.card := hP ▸ hQ
  have hi : Q.card ≤ n := hP ▸ card_le_card hQP
  have huu : UnitCloud Q := fun x hx => hu x (hQP hx)
  obtain ⟨R,hR⟩ := exists_good Q huu hanti
  have hpalQ : (distinctDistances Q:ℝ) < (n:ℝ)^(alpha m - δ) :=
    lt_of_le_of_lt (Nat.cast_le.mpr (DistanceSlice.subset_palette hQP)) hpal
  have ha : 2/((m+1:ℕ):ℝ) = alpha m := by simp [alpha]
  obtain ⟨S,hS,hdense,hfib,htest⟩ := hrow Q huu hanti hi (by exact_mod_cast hden) (ha.symm ▸ hpalQ)
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hD := (degree_bounds (m:=m) hn hξ.le).2.1
  have hpD : distinctDistances Q ≤ degree m n ξ := Nat.cast_le.mp <| hpalQ.le.trans <|
    (Real.rpow_le_rpow_of_exponent_le hn1 (show alpha m-δ ≤ alpha m+ξ by linarith)).trans hD
  have hid : ⌊(n:ℝ)^((2:ℝ)/(m+1:ℕ))⌋₊ ≤ degree m n ξ := by
    rw [ha]
    exact (Nat.floor_le_ceil _).trans (Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le hn1 (le_add_of_nonneg_right hξ.le)))
  let D := degree m n ξ
  have hray : Q.card ≤ (2*D+1)^((m+1)-2) := by
    rw [show m+1-2=m-1 by omega]
    exact (hi.trans (all_sites_le_angular_power hm hn hξ.le)).trans (Nat.pow_le_pow_left (by omega : D ≤ 2*D+1) _)
  refine ⟨Q,hQP,hden,hi,S,R,huu,hanti,hR,hS,hdense,hpD,hi.trans (size_le_degree (m:=m) (by omega) hn hξ.le).2,hray,hfib,?_⟩
  intro ι p hp x hx i
  obtain ⟨f,hf,hv,hz⟩ := radial_test (huu p hp) hS (htest p hp) x hx i
  exact ⟨f,hf.trans hid,hv,hz⟩
end Erdos1083.HigherSphereSetup
end File_HigherSphereSetup

section File_HigherSphereProfile
/-  # The projected-rank profile on unit spheres in intrinsic dimension ≥ 4 -/
namespace Erdos1083.HigherSphereProfile
open SphericalCoordinates HouseholderRows HouseholderScale HigherSphereSetup PhysicalRows
open Filter Finset
open scoped Matrix BigOperators
variable {k K : Type} [Field k] [Field K] [Algebra k K] {m : ℕ}
abbrev Space (m : ℕ) := E ((m+1)+1)
variable {Q : Finset (Space m)} {S : Finset (Label (Space m))} {R : Frame (m+1)} {D : ℕ}
theorem eqd (ρ : ℝ →+* k) (hu : UnitCloud Q) (hg : Good R Q) {p z : Label (Space m)}
    (hp : p ∈ Q ×ˢ Q) (hz : z ∈ Q ×ˢ Q) (he : dist p.1 z.1 = dist p.2 z.2) :
    CloudCharge.EqDist (ρ ∘ (affine R p).1) (ρ ∘ (affine R p).2) (ρ ∘ (affine R z).1) (ρ ∘ (affine R z).2) := by
  have h := sub_eq_zero.mp ((chord_iff_null hu hg hp hz).mp he)
  simp only [Prod.fst_sub, Prod.snd_sub, B_apply, Pi.sub_apply] at h
  simpa only [map_sum, map_mul, map_sub, Function.comp_apply, sq, CloudCharge.EqDist] using congrArg ρ h
theorem tests (ρ : ℝ →+* k) (hm : 1 ≤ m) (h : Data Q S R D) :
    Tests K (Q ×ˢ Q) (accepted Q S SphericalExceptional.act (fun _ => False))
      (fun i => ρ ∘ (affine R i).1) (fun i => ρ ∘ (affine R i).2) D 8 100000000 := by
  classical
  let C := CongruenceClipping.spherical h.unit h.good
  let a := C.a ρ
  let b := C.b ρ
  let U := Q ×ˢ Q
  let Z := accepted Q S SphericalExceptional.act (fun _ => False)
  have hz (p : Label (Space m)) {z : Label (Space m)} (hz : z ∈ Z p) : z ∈ U ∧
      (p.1,z.1) ∈ S ∧ (p.2,z.2) ∈ S ∧ dist p.1 z.1 = dist p.2 z.2 :=
    (mem_candidates ..).mp (accepted_subset _ _ _ _ _ hz)
  change Tests K U Z a b D 8 100000000
  constructor
  · exact ⟨8*distinctDistances Q,Nat.mul_le_mul_left 8 h.pal,PhysicalCloudInputs.spherical_root_reg h.unit h.good ρ le_rfl⟩
  · apply PhysicalClipInputs.root ρ C (A:=Q) (B:=Q) Subset.rfl Subset.rfl id (Function.injective_id.injOn) (fun _ i => i)
    simpa only [min_self,one_mul] using h.pointBudget
  · intro p hp
    let L := 2*D+1
    refine ⟨D+D+2*L,(by dsimp [L]; omega),?_⟩
    have hc (u : (Space m)) : ((row Q S p.1).filter (fun x => radial p.1 x = u)).card ≤ 100000000 := by
      refine (le_of_eq ?_).trans (h.fibers p.1 u)
      unfold fiber
      apply congrArg Finset.card
      ext y
      simp only [mem_filter]
    apply PhysicalCloudInputs.spherical_ray_reg h.unit h.noAnti h.good hp
      (fun _ i => (hz p i).1) (fun _ i => (hz p i).2.2.2)
      (fun _ i => (mem_offDiag.mp (h.edge (hz p i).2.1)).2.2) (row Q S p.1) ?_ hc
      (h.tests p.1 (mem_product.mp hp).1 (fun z : Z p => z.val.1) fun z => (hz p z.2).2.1)
      (h.tests p.2 (mem_product.mp hp).2 (fun z : Z p => z.val.2) fun z => (hz p z.2).2.2.1) ρ L
    intro z i
    simp only [row,mem_filter]
    exact ⟨(mem_product.mp (hz p i).1).1, (hz p i).2.1⟩
  · intro p hp
    apply PhysicalClipInputs.rays ρ C p hp id (Function.injective_id.injOn) (fun _ i => (hz p i).1) (raw a b p) ?_ (by omega)
      (h.rayBudget.trans (Nat.le_mul_of_pos_left _ (by decide)))
    exact fun _ _ => ⟨1,one_ne_zero,(one_smul ..).symm,(one_smul ..).symm⟩
theorem profile {fee : ℕ} {M : Matrix (Fin (m+1)) (Fin (m+1)) K}
    (hm : 3 ≤ m) (ih : ∀ j, 2 ≤ j → j < m+1 → DimensionCap.Spherical j) (ρ : ℝ →+* k)
    (law : Projector (Label (Space m)) k m 8 fee M) :
    RankProfile (Frame (m+1)) K m (fun P : Finset (Space m) => ∀ x ∈ P, ‖x‖ = 1) := by
  intro δ hδ ξ hξ
  refine ⟨allowance 2 fee 100000000,allowance_nonneg ..,?_⟩
  filter_upwards [eventual_data hm ih hδ hξ, eventually_ge_atTop (1:ℕ)] with n prep hn
  intro P hP hu hpal
  obtain ⟨Q,hQP,hnQ,hQn,S,R,dat⟩ := prep P hP hu hpal
  exact ⟨Q,hQP,exists_control (by omega) hn hξ.le law SphericalExceptional.act (fun _ => False)
    (fun i => ρ ∘ (affine R i).1) (fun i => ρ ∘ (affine R i).2) (tests ρ (by omega) dat) dat.edge dat.dense
    hnQ hQn (fun _ hp _ hq he => eqd ρ dat.unit dat.good hp hq he) (Cover.no_high _ _ _ (by positivity))⟩
theorem cap [Infinite K] {fee : ℕ} {M : Matrix (Fin (m+1)) (Fin (m+1)) K}
    (hm : 3 ≤ m) (ih : ∀ j, 2 ≤ j → j < m+1 → DimensionCap.Spherical j) (ρ : ℝ →+* k)
    (law : Projector (Label (Space m)) k m 8 fee M) : DimensionCap.Spherical (m+1) :=
  spherical_of_profile (profile hm ih ρ law)
end Erdos1083.HigherSphereProfile
end File_HigherSphereProfile

section File_EuclideanThreeRowTests
/-  # Genuine split-chart tests for the high-motion Euclidean three-dimensional step -/
noncomputable section
namespace Erdos1083.EuclideanThreeRowTests
open EuclideanThreeMeasurements HouseholderRows HouseholderScale CloudCharge
open scoped Finset BigOperators Matrix
variable {k K : Type} [Field k] [Field K] [Algebra k K]
abbrev act := ExceptionalEuclidean.act (ι:=Fin 3)
abbrev src (ρ : ℝ →+* k) (p : Point) : Fin 3 → k := ρ ∘ p.1.ofLp
abbrev dst (ρ : ℝ →+* k) (p : Point) : Fin 3 → k := ρ ∘ p.2.ofLp
abbrev High (Q : Finset X) (n : ℕ) (ξ : ℝ) := ExceptionalCover.highAt Q act ((n:ℝ)^(2/3+ξ))
theorem eqDist_of_dist (ρ : ℝ →+* k) (p t : Point) (h : dist p.1 t.1 = dist p.2 t.2) :
    EqDist (src ρ p) (dst ρ p) (src ρ t) (dst ρ t) := by
  change CongruenceClipping.sqDiff (ρ∘p.1.ofLp) (ρ∘t.1.ofLp) = CongruenceClipping.sqDiff (ρ∘p.2.ofLp) (ρ∘t.2.ofLp)
  rw [CongruenceClipping.sqDiff_co,CongruenceClipping.sqDiff_co,h]
theorem tests (ρ : ℝ →+* k) {Q : Finset X} {S : Finset Point} {n J : ℕ} {ξ θ : ℝ}
    (hn : 1 ≤ n) (hξ : 0 ≤ ξ) (hθ : θ ≤ ξ) (hle : Q.card ≤ n) (hpal : distinctDistances Q ≤ degree 2 n ξ)
    (hJ : J ≤ degree 2 n ξ) (hS : S ⊆ Q.offDiag) (h : Data S J) :
    Tests K (Q ×ˢ Q) (accepted Q S act (High Q n θ)) (src ρ) (dst ρ) (degree 2 n ξ) 8 100000000 := by
  classical
  let D := degree 2 n ξ
  let L := 2*D+1
  let C := CongruenceClipping.euclidean Q
  have hsD : Q.card ≤ 1*D^2 := by simpa only [one_mul] using hle.trans (size_le_degree (m:=2) (by decide) hn hξ).2
  have htD : ⌈(n:ℝ)^(2/3+ξ)⌉₊ ≤ L := by
    have he : (2 / 3 : ℝ) = alpha 2 := by norm_num [alpha]
    rw [he]
    change D ≤ 2*D+1
    omega
  constructor
  · exact ⟨4*distinctDistances Q, by omega, PhysicalCloudInputs.euclidean_root_reg Q ρ le_rfl⟩
  · apply PhysicalClipInputs.root ρ C (Finset.Subset.refl Q) (Finset.Subset.refl Q) id
      (Set.injOn_id _) (fun _ hz => hz)
    simpa only [min_self] using hsD
  · intro p _hp
    let Z := accepted Q S act (High Q n θ) p
    have src_keep (z) (hz : z ∈ Z) := ((mem_accepted ..).mp hz).2.1
    have dst_keep (z) (hz : z ∈ Z) := ((mem_accepted ..).mp hz).2.2.1
    have congr (z) (hz : z ∈ Z) := ((mem_accepted ..).mp hz).2.2.2
    let B := Z.image Prod.fst
    have hB (x) (hx : x ∈ B) : (p.1,x) ∈ S := by
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx; exact src_keep _ hz
    have hne (z) (hz : z∈Z) : p.1 ≠ z.1 := (Finset.mem_offDiag.mp (hS (src_keep z hz))).2.2
    obtain ⟨hsrc,hdst⟩ := h.pair p Z src_keep dst_keep
    refine ⟨J+J+2*L,?_,?_⟩
    · dsimp [L,D]; omega
    · exact PhysicalCloudInputs.euclidean_ray_reg p (Z:=Z) congr hne B
        (fun _ hz => Finset.mem_image_of_mem _ hz) (h.fiber _ _ hB) hsrc hdst ρ L
  · intro p hp
    apply PhysicalClipInputs.low_three (m:=100000000) ρ C p hp hn hθ htD (by decide) id (Set.injOn_id _)
      (accepted_unhit Q S act (High Q n θ) p) (raw (src ρ) (dst ρ) p)
    intro t _
    exact ⟨1,one_ne_zero,(one_smul _ _).symm,(one_smul _ _).symm⟩
theorem controlled (ρ : ℝ →+* k) {n J fee : ℕ} {ξ : ℝ} {Q : Finset X} {S : Finset Point}
    (hn : 1 ≤ n) (hξ : 0 ≤ ξ) (hle : Q.card ≤ n) (hden : n ≤ 2*Q.card)
    (hpal : distinctDistances Q ≤ degree 2 n ξ) (hJ : J ≤ degree 2 n ξ) (hS : S ⊆ Q.offDiag)
    (hdense : Q.card^2 ≤ 4*S.card) (h : Data S J)
    (ev : Cover Q act (High Q n ξ) ((n:ℝ)^(10/3+ξ))) {M : Matrix (Fin 3) (Fin 3) K}
    (law : Projector Point k 2 8 fee M) :
    ∃ w : Ranked Q (SphericalCoordinates.AffMotion 3) K 2 (degree 2 n ξ), Control w n ξ (allowance 2 fee 100000000) := by
  apply exists_control (by decide) hn hξ law act (High Q n ξ) (src ρ) (dst ρ)
    (tests ρ hn hξ le_rfl hle hpal hJ hS h) hS hdense hden hle
    (fun p _ t _ he => eqDist_of_dist ρ p t he)
  norm_num [alpha] at *
  exact ev
theorem law (ρ : ℝ →+* k) {M : Matrix (Fin 3) (Fin 3) K} {fee : ℕ}
    (proj : Projector Point k 2 8 fee M) : ControlLaw K fee := by
  intro n J ξ Q S hn hξ hle hden hpal hJ hS hdense h hm
  exact controlled ρ hn hξ hle hden hpal hJ hS hdense h
    (Cover.of_moment Q act _ _ hm) proj
end Erdos1083.EuclideanThreeRowTests
end
end File_EuclideanThreeRowTests

section File_PlaneRadialMarginal
/-  # From the endpoint cone cap at a good pin to plane direction selectors -/
noncomputable section
open MvPolynomial Finset
namespace Erdos1083.PlaneRadialMarginal
open AngularFieldRank RadialForms
variable {K L α ι : Type*} [Field K] [Field L]
open scoped Classical in
theorem marginal_on_plane (Y : Finset (Fin 2 → K)) (B : ℕ)
    (hc : ∀ p : MvPolynomial (Fin 2) K, p ≠ 0 →
      (Y.filter fun z => eval z p = 0).card ≤ B*p.totalDegree)
    (x : ι → Fin 2 → K) (hx : ∀ i, x i ∈ Y) : Marginal x (16*(B+1)) := by
  obtain ⟨f,g,hf,_,hD,hE,hfg,hcop⟩ := PlaneCurveTests.exists_complete_intersection Y B hc
  intro i
  obtain ⟨F,hdeg,h1,h0⟩ := PlaneCISelectors.exists_selector f g hf hcop hD hE
    (hfg _ (hx i)).1 (hfg _ (hx i)).2
  exact ⟨F,by omega,h1,fun j => h0 _ (hfg _ (hx j)).1 (hfg _ (hx j)).2⟩
open scoped Classical in
def Cap (P : Finset α) (u : α → Fin 3 → L) (B : ℕ) : Prop :=
  ∀ p : MvPolynomial (Fin 2) L, p ≠ 0 →
    (P.filter fun x => u x 0 ≠ 0 ∧ eval (affineDir (u x)) p = 0).card ≤ B*p.totalDegree
theorem affineDir_map {d : ℕ} (ρ : K →+* L) (x : Fin (d+1) → K) :
    affineDir (ρ ∘ x) = ρ ∘ affineDir x := by
  ext j
  exact (map_div₀ ρ _ _).symm
theorem marginal_of_embedded (ρ : K →+* L) {P : Finset α} {u : α → Fin 3 → L}
    {B : ℕ} (hc : Cap P u B) (x : ι → Fin 2 → K)
    (hx : ∀ i, ∃ a ∈ P, u a 0 ≠ 0 ∧ affineDir (u a) = ρ ∘ x i) :
    Marginal x (16*(B+1)) := by
  classical
  let v (a : α) : Fin 2 → K := Function.invFun ρ ∘ affineDir (u a)
  let A := P.filter fun a => u a 0 ≠ 0 ∧ affineDir (u a) = ρ ∘ v a
  let Y := A.image v
  apply marginal_on_plane Y B ?_ x ?_
  · intro p hp
    let g := map ρ p
    have hg : g ≠ 0 := fun h => hp (map_injective ρ ρ.injective (h.trans (map_zero _).symm))
    let F := P.filter fun a => u a 0 ≠ 0 ∧ eval (affineDir (u a)) g = 0
    calc
      _ ≤ (F.image v).card := by
        apply card_le_card
        intro z hz
        obtain ⟨hzY,hzP⟩ := mem_filter.mp hz
        obtain ⟨a,ha,rfl⟩ := mem_image.mp hzY
        obtain ⟨haP,ha0,haρ⟩ := mem_filter.mp ha
        refine mem_image.mpr ⟨a, mem_filter.mpr ⟨haP,ha0,?_⟩, rfl⟩
        rw [haρ, ← map_eval, hzP, map_zero]
      _ ≤ F.card := card_image_le
      _ ≤ B*g.totalDegree := hc g hg
      _ ≤ B*p.totalDegree := Nat.mul_le_mul_left _ (ProjectiveTransport.totalDegree_map_le ρ p)
  · intro i
    obtain ⟨a,ha,ha0,haρ⟩ := hx i
    have hv : v a = x i := by
      ext j
      exact (congrArg (Function.invFun ρ) (congrFun haρ j)).trans (Function.leftInverse_invFun ρ.injective _)
    exact mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,ha0,hv.symm ▸ haρ⟩,hv⟩
theorem marginal_of_displacements (ρ : K →+* L) {P : Finset α} {u : α → Fin 3 → L}
    {B : ℕ} (hc : Cap P u B) (x : ι → Fin 3 → K) (hopen : ∀ i, x i 0 ≠ 0)
    (hx : ∀ i, ∃ a ∈ P, u a = ρ ∘ x i) :
    Marginal (fun i => affineDir (x i)) (16*(B+1)) := by
  apply marginal_of_embedded ρ hc
  intro i
  obtain ⟨a,ha,hu⟩ := hx i
  refine ⟨a,ha,by rw [hu]; exact (map_ne_zero ρ).mpr (hopen i),?_⟩
  rw [hu,affineDir_map]
end Erdos1083.PlaneRadialMarginal
end
end File_PlaneRadialMarginal

section File_SphereTangentPatch
/-  # From gnomonic slopes to actual unit tangent marginals -/
namespace Erdos1083.SphericalCoordinates
open AngularFieldRank
open scoped RealInnerProductSpace
variable {d : ℕ}
theorem siteSlope_eq_zero_iff (R : Frame d) (p x : E (d+1)) (hp : R p 0 ≠ 0) :
    siteSlope R p x = 0 ↔ ∃ c : ℝ, x = c • p := by
  constructor
  · intro hx
    refine ⟨R x 0 / R p 0, R.injective ?_⟩
    rw [map_smul]
    apply PiLp.ext
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · change R x 0 = (R x 0 / R p 0)* R p 0; field_simp
    · have hj := congrFun hx j
      change R x j.succ - R x 0*((R p 0)⁻¹ * R p j.succ) = 0 at hj
      change R x j.succ = (R x 0 / R p 0) * R p j.succ
      rw [div_eq_mul_inv,mul_assoc]; exact sub_eq_zero.mp hj
  · rintro ⟨c,rfl⟩; rw [map_smul,siteSlope_self R p hp,smul_zero]
theorem siteSlope_inj_tangent (R : Frame d) (p : E (d+1)) (hu : ‖p‖=1)
    (hp : R p 0 ≠ 0) {v w : E (d+1)} (hv : ⟪p,v⟫=0) (hw : ⟪p,w⟫=0)
    (h : siteSlope R p v = siteSlope R p w) : v=w := by
  obtain ⟨c,hc⟩ := (siteSlope_eq_zero_iff R p (v-w) hp).mp (by rw [map_sub,h,sub_self])
  have ht : ⟪p,v-w⟫ = 0 := by rw [inner_sub_right,hv,hw,sub_self]
  rw [hc,real_inner_smul_right,real_inner_self_eq_norm_sq,hu] at ht
  have hz : c=0 := by simpa using ht
  exact sub_eq_zero.mp (by simpa [hz] using hc)
@[simp] theorem inner_radial_eq_zero {p : E (d+1)} (hu : ‖p‖=1) (q : E (d+1)) :
    ⟪p,radial p q⟫=0 := by
  simp [radial,residual,real_inner_smul_right,inner_sub_right,hu]
section Patch
variable {ι τ : Type*}
noncomputable def quotientCoords (L : V d →ₗ[ℝ] (ℝ × (τ → ℝ))) (v : V d) : τ → ℝ :=
  ((L v).1)⁻¹ • (L v).2
@[simp] theorem quotientCoords_nonzero_smul (L : V d →ₗ[ℝ] (ℝ × (τ → ℝ))) (v : V d)
    {c : ℝ} (hc : c ≠ 0) : quotientCoords L (c • v) = quotientCoords L v := by
  ext j
  change ((L (c • v)).1)⁻¹ * (L (c • v)).2 j = _
  rw [map_smul]
  change (c * (L v).1)⁻¹ * (c * (L v).2 j) = ((L v).1)⁻¹ * (L v).2 j
  rw [mul_inv_rev]; field_simp
private lemma normalized_eq (L : V d →ₗ[ℝ] (ℝ × (τ → ℝ))) (hL : Function.Injective L)
    {v w : V d} (hv : (L v).1 ≠ 0) (hw : (L w).1 ≠ 0)
    (he : quotientCoords L v = quotientCoords L w) : (L v).1⁻¹ • v = (L w).1⁻¹ • w := by
  apply hL; rw [map_smul,map_smul]; apply Prod.ext _ he
  change (L v).1⁻¹*(L v).1 = (L w).1⁻¹*(L w).1
  rw [inv_mul_cancel₀ hv,inv_mul_cancel₀ hw]
theorem radial_marginal_of_site_patch (R : Frame d) (p : E (d+1)) (hp : R p 0≠0)
    (hu : ‖p‖ = 1) (q : ι → E (d+1)) (hq : ∀i, R (q i) 0 ≠ 0)
    (hr : ∀i, residual p (q i) ≠ 0) (L : V d →ₗ[ℝ] (ℝ × (τ → ℝ)))
    (hL : Function.Injective L) (hden : ∀i, (L (site R (q i)-site R p)).1 ≠ 0) {D : ℕ}
    (hSites : Marginal (fun i => quotientCoords L (site R (q i) - site R p)) D) :
    Marginal (fun i => (radial p (q i)).ofLp) (D+1) := by
  let u (i : ι) := radial p (q i)
  let s (i : ι) := site R (q i) - site R p
  let z (i : ι) := siteSlope R p (u i)
  let c (i : ι) := ‖residual p (q i)‖⁻¹ * R (q i) 0
  have hspec (i) : z i = c i • s i := siteSlope_radial R p _ hp (hq i)
  have hc (i) : c i ≠ 0 := mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr (hr i))) (hq i)
  have hne (i) : (L (z i)).1 ≠ 0 := by rw [hspec,map_smul]; exact mul_ne_zero (hc i) (hden i)
  let e := WithLp.linearEquiv 2 ℝ (V (d+1))
  let T := (L.comp (siteSlope R p)).comp e.symm.toLinearMap
  let δ := (LinearMap.fst ℝ ℝ (τ → ℝ)).comp T
  let g (j : τ) := (LinearMap.proj j).comp ((LinearMap.snd ℝ ℝ (τ → ℝ)).comp T)
  have hpatch (i) : patch δ g (u i).ofLp = quotientCoords L (s i) := by
    change quotientCoords L (z i) = _
    rw [hspec,quotientCoords_nonzero_smul _ _ (hc i)]
  apply marginal_of_patch (fun i => (u i).ofLp) (fun i => radial_sum_sq (hr i)) δ g
    (fun i => hne i) ?_ (by simpa only [hpatch] using hSites)
  intro i l he
  change quotientCoords L (z l) = quotientCoords L (z i) at he
  have hz := normalized_eq L hL (hne l) (hne i) he
  apply same_of_full_coordinates (radial_sum_sq (hr l)) (radial_sum_sq (hr i)) (hne l)
  change e ((L (z l)).1⁻¹ • u l) = e ((L (z i)).1⁻¹ • u i)
  apply congrArg e
  apply siteSlope_inj_tangent R p hu hp
  · rw [real_inner_smul_right,inner_radial_eq_zero hu,mul_zero]
  · rw [real_inner_smul_right,inner_radial_eq_zero hu,mul_zero]
  · rw [map_smul,map_smul]; exact hz
theorem radial_marginal_of_ratios (R : Frame (d+1)) (p : E ((d+1)+1)) (hp : R p 0≠0)
    (hu : ‖p‖ = 1) (q : ι → E ((d+1)+1)) (hq : ∀i, R (q i) 0 ≠ 0)
    (hr : ∀i, residual p (q i) ≠ 0)
    (hden : ∀i, site R (q i) 0 - site R p 0 ≠ 0) {D : ℕ}
    (hSites : Marginal (fun i (j : Fin d) => (site R (q i) j.succ - site R p j.succ) /
      (site R (q i) 0 - site R p 0)) D) :
    Marginal (fun i => (radial p (q i)).ofLp) (D+1) := by
  let e := (Fin.consLinearEquiv ℝ (fun _ : Fin (d+1) => ℝ)).symm
  apply radial_marginal_of_site_patch R p hp hu q hq hr e.toLinearMap e.injective hden
  convert hSites using 1
  ext i j
  change (site R (q i) 0 - site R p 0)⁻¹ * (site R (q i) j.succ - site R p j.succ) = _
  rw [div_eq_mul_inv,mul_comm]
end Patch
end Erdos1083.SphericalCoordinates
end File_SphereTangentPatch

section File_PhysicalRadialMarginal
/-  # Low-degree physical angular selectors for good pins in E³ and S³ -/
noncomputable section
open MvPolynomial Finset
open scoped RealInnerProductSpace
namespace Erdos1083.PhysicalRadialMarginal
open AngularFieldRank RadialForms PlaneRadialMarginal SphericalCoordinates
variable {ι α L : Type*} [Field L]
theorem euclidean_of_ratios {d D : ℕ} (z : ι → E (d+1)) (hopen : ∀i, z i 0 ≠ 0)
    (h : Marginal (fun i => affineDir (z i).ofLp) D) :
    Marginal (fun i => (‖z i‖⁻¹ • z i).ofLp) (D+1) := by
  let x (i : ι) := ‖z i‖⁻¹ • z i
  let δ := LinearMap.proj (R := ℝ) (φ := fun _ : Fin (d+1) => ℝ) 0
  let g (j : Fin d) := LinearMap.proj (R := ℝ) (φ := fun _ : Fin (d+1) => ℝ) j.succ
  have hn (i) : z i ≠ 0 := fun he => hopen i (he ▸ rfl)
  have hd (i) : x i 0 ≠ 0 := mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr (hn i))) (hopen i)
  have hpatch (i) : patch δ g (x i).ofLp = affineDir (z i).ofLp := by
    ext j
    change (‖z i‖⁻¹ * z i 0)⁻¹ * (‖z i‖⁻¹ * z i j.succ) = z i j.succ / z i 0
    have ht := norm_ne_zero_iff.mpr (hn i)
    field_simp
  have hsq (i) : ∑ j, (x i j)^2 = 1 := by
    have h1 : ‖x i‖ = 1 := by simp [x, norm_smul, hn i]
    have he := real_inner_self_eq_norm_sq (x i)
    rw [EuclideanSpace.inner_eq_star_dotProduct, h1] at he
    simpa [dotProduct,sq] using he
  apply marginal_of_patch (fun i => (x i).ofLp) hsq δ g hd ?_ (by simpa only [hpatch] using h)
  intro i l he
  apply same_of_full_coordinates (hsq l) (hsq i) (hd l)
  funext j
  refine Fin.cases ?_ (fun k => ?_) j
  · change (x l 0)⁻¹ * (x l 0) = (x i 0)⁻¹ * (x i 0)
    simp [hd]
  · exact congrFun he k
theorem euclidean (ρ : ℝ →+* L) {P : Finset α} {u : α → Fin 3 → L} {B : ℕ}
    (hc : Cap P u B) (p : E 3) (q : ι → E 3) (hopen : ∀ i, (q i-p) 0 ≠ 0)
    (hq : ∀ i, ∃ a ∈ P, u a = ρ ∘ (q i-p).ofLp) :
    Marginal (fun i => (‖q i-p‖⁻¹ • (q i-p)).ofLp) (16*(B+1)+1) := by
  apply euclidean_of_ratios (d := 2) (fun i => q i-p) hopen
  exact marginal_of_displacements ρ hc _ hopen hq
theorem spherical (ρ : ℝ →+* L) {P : Finset α} {u : α → Fin 3 → L} {B : ℕ}
    (hc : Cap P u B) (R : Frame 3) (p : E 4) (hp : R p 0 ≠ 0) (hu : ‖p‖ = 1)
    (q : ι → E 4) (hR : ∀ i, R (q i) 0 ≠ 0) (hr : ∀ i, residual p (q i) ≠ 0)
    (hopen : ∀ i, (site R (q i) - site R p) 0 ≠ 0)
    (hq : ∀ i, ∃ a ∈ P, u a = ρ ∘ (site R (q i) - site R p)) :
    Marginal (fun i => (radial p (q i)).ofLp) (16*(B+1)+1) := by
  apply radial_marginal_of_ratios (d := 2) R p hp hu q hR hr hopen
  exact marginal_of_displacements ρ hc (fun i => site R (q i) - site R p) hopen hq
theorem euclidean_row (ρ : ℝ →+* L) {P : Finset (E 3)} (p : E 3) {B : ℕ}
    (hc : Cap P (fun q => ρ ∘ (q-p).ofLp) B) (q : ι → E 3)
    (hq : ∀ i, q i ∈ P) (hopen : ∀ i, (q i-p) 0 ≠ 0) :
    Marginal (fun i => (‖q i-p‖⁻¹ • (q i-p)).ofLp) (16*(B+1)+1) :=
  euclidean ρ hc p q hopen (fun i => ⟨q i,hq i,rfl⟩)
theorem spherical_row (ρ : ℝ →+* L) {P : Finset (E 4)} (hu : UnitCloud P)
    (hn : NoAntipodes P) {R : Frame 3} (hR : Good R P) {p : E 4} (hp : p ∈ P) {B : ℕ}
    (hc : Cap P (fun q => ρ ∘ (site R q - site R p)) B) (q : ι → E 4)
    (hq : ∀ i, q i ∈ P) (hopen : ∀ i, (site R (q i) - site R p) 0 ≠ 0) :
    Marginal (fun i => (radial p (q i)).ofLp) (16*(B+1)+1) := by
  apply spherical ρ hc R p (hR.site p hp) (hu p hp) q (fun i => hR.site _ (hq i)) ?_ hopen
    (fun i => ⟨q i,hq i,rfl⟩)
  intro i
  apply residual_ne_zero hu hn hp (hq i)
  rintro rfl
  simpa using hopen i
theorem sub_maps (ρ : ℝ →+* L) (b a : Fin 3 → ℝ) :
    (ρ ∘ b) - (ρ ∘ a) = ρ ∘ (b-a) := funext fun j => (map_sub ρ (b j) (a j)).symm
theorem spherical_kept (ρ : ℝ →+* L) {P : Finset (E 4)} (hu : UnitCloud P)
    (hn : NoAntipodes P) {R : Frame 3} (hR : Good R P) {p : E 4} (hp : p ∈ P) {B : ℕ}
    (hc : Cap P (fun x => (ρ ∘ site R x) - (ρ ∘ site R p)) B) (q : ι → E 4)
    (hq : ∀ i, q i ∈ P) (hopen : ∀ i, ρ (site R (q i) 0) - ρ (site R p 0) ≠ 0) :
    Marginal (fun i => (radial p (q i)).ofLp) (16*(B+1)+1) := by
  apply spherical_row ρ hu hn hR hp (by simpa only [sub_maps] using hc) q hq
  intro i
  change site R (q i) 0 - site R p 0 ≠ 0
  simpa only [← map_sub, map_ne_zero] using hopen i
end Erdos1083.PhysicalRadialMarginal
end
end File_PhysicalRadialMarginal

section File_GnomonicInputs
/-  # Using a fixed positive gnomonic frame in the spherical coordinate API -/
namespace Erdos1083.GnomonicInputs
open SphericalCoordinates
variable {d : ℕ} {P : Finset (E (d+1))} {R : Frame d}
theorem good_of_pos (hpos : ∀ x ∈ P, 0 < R x 0) : Good R P := by
  refine ⟨fun x hx ↦ (hpos x hx).ne', ?_⟩
  intro x hx y hy
  change R x 0 + R y 0 ≠ 0
  exact (add_pos (hpos x hx) (hpos y hy)).ne'
theorem noAntipodes_of_pos (hpos : ∀ x ∈ P, 0 < R x 0) : NoAntipodes P := by
  intro x hx hneg
  have h : R x 0 < 0 := by simpa using hpos (-x) hneg
  exact (hpos x hx).asymm h
theorem site_injOn_of_pos (hp : UnitCloud P) (hpos : ∀ x ∈ P, 0 < R x 0) :
    Set.InjOn (SphericalCoordinates.site R) (P : Set (E (d+1))) := by
  intro x hx y hy hxy
  by_contra hne
  obtain ⟨f, _, h1, h0⟩ :=
    selects_site_metric hp (noAntipodes_of_pos hpos) R (good_of_pos hpos).site x hx
  rw [hxy, h0 y hy (Ne.symm hne)] at h1
  exact zero_ne_one h1
end Erdos1083.GnomonicInputs
end File_GnomonicInputs

section File_GnomonicSelection
/-  # A uniformly large positive affine-chart subcloud of a finite spherical cloud -/
namespace Erdos1083.GnomonicSelection
open SphericalCoordinates
theorem exists_positive_half {d : ℕ} (P : Finset (E (d+1))) (hP : ∀ p ∈ P, p ≠ 0) :
    ∃ Q ⊆ P, ∃ R : E (d+1) ≃ₗᵢ[ℝ] E (d+1),
      P.card ≤ 2*Q.card ∧ ∀ p ∈ Q, 0 < (R p) 0 := by
  classical
  obtain ⟨R,hR⟩ := exists_frame_avoiding P hP
  let pos (x : E (d+1)) := 0 < (R x) 0
  have hc := Finset.card_filter_add_card_filter_not (s:=P) pos
  by_cases hm : P.card ≤ 2 * (P.filter pos).card
  · exact ⟨P.filter pos, Finset.filter_subset ..,R, hm, fun x hx ↦ (Finset.mem_filter.mp hx).2⟩
  refine ⟨_,Finset.filter_subset (fun x ↦ ¬pos x) P, R.trans (LinearIsometryEquiv.neg ℝ), by omega, ?_⟩
  intro x hx
  obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hx
  change 0 < -((R x) 0)
  exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt h₂) (hR x h₁))
end Erdos1083.GnomonicSelection
end File_GnomonicSelection

section File_Spherical3Retained
/-  # A single retained cloud for the spherical three-dimensional incidence and motion bounds -/
namespace Erdos1083.Spherical3Retained
open Filter SphericalCoordinates
attribute [local instance low] Classical.propDecidable
structure Prepared (P Q : Finset (E 4)) (R : Frame 3) : Prop where
  subset : Q ⊆ P
  size : P.card ≤ 4*Q.card
  unit : UnitCloud Q
  pos : ∀ q ∈ Q, 0 < R q 0
  plane_cap : ∀ U : Submodule ℝ (E 4), Module.finrank ℝ U ≤ 2 →
    (Q.filter (· ∈ U)).card ≤ P.card.sqrt
variable {P Q : Finset (E 4)} {R : Frame 3}
theorem Prepared.good (h : Prepared P Q R) : Good R Q := GnomonicInputs.good_of_pos h.pos
theorem Prepared.noAntipodes (h : Prepared P Q R) : NoAntipodes Q :=
  GnomonicInputs.noAntipodes_of_pos h.pos
theorem Prepared.injOn (h : Prepared P Q R) : Set.InjOn (site R) (Q : Set (E 4)) :=
  GnomonicInputs.site_injOn_of_pos h.unit h.pos
theorem Prepared.line_cap (h : Prepared P Q R) (a b : V 3) :
    (Q.filter fun p ↦ ∃ t : ℝ, site R p = b + t • a).card ≤ P.card.sqrt :=
  GnomonicLineCap.incidence_le R Q h.good.site h.plane_cap a b
theorem Prepared.palette (h : Prepared P Q R) : distinctDistances Q ≤ distinctDistances P := by
  classical
  exact Finset.card_le_card (Finset.image_subset_image (Finset.offDiag_mono h.subset))
theorem select (P : Finset (E 4)) (hp : UnitCloud P)
    (hgap : Spherical3HeavyLines.cutoff * (distinctDistances P+2)^3 < P.card^2) :
    ∃ (Q : Finset (E 4)) (R : Frame 3), Prepared P Q R := by
  classical
  obtain ⟨A,hA,ha,_,hpc⟩ := Spherical3HeavyLines.prune P hp hgap
  obtain ⟨Q,hQ,R,hq,hpos⟩ := GnomonicSelection.exists_positive_half A fun p hp' hh ↦ by
    simpa [hh] using hp p (hA hp')
  refine ⟨Q,R,⟨hQ.trans hA,by omega,fun x hx ↦ hp x (hA (hQ hx)),hpos,fun U hU ↦ ?_⟩⟩
  exact (Finset.card_le_card (Finset.filter_subset_filter _ hQ)).trans (hpc U hU)
theorem eventually_rescale {a b : ℝ} (hab : a < b) (hb : 0 ≤ b) {C : ℕ} (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, n ≤ C*q → (n:ℝ)^a ≤ (q:ℝ)^b := by
  have hh := ((tendsto_rpow_atTop (sub_pos.mpr hab)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop ((C:ℝ)^b)
  filter_upwards [hh,eventually_gt_atTop 0] with n hn hpos q hq
  change (C:ℝ)^b ≤ (n:ℝ)^(b-a) at hn
  have hR : 0 < (n:ℝ) := by exact_mod_cast hpos
  have hc : 0 < (C:ℝ) := by exact_mod_cast hC
  apply le_of_mul_le_mul_left (a := (C:ℝ)^b) _ (Real.rpow_pos_of_pos hc b)
  calc (C:ℝ)^b * (n:ℝ)^a ≤ (n:ℝ)^(b-a) * (n:ℝ)^a := by gcongr
       _ = (n:ℝ)^b := by rw [←Real.rpow_add hR, sub_add_cancel]
       _ ≤ ((C:ℝ)*(q:ℝ))^b := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hq) hb
       _ = (C:ℝ)^b*(q:ℝ)^b := Real.mul_rpow (by positivity) (by positivity)
theorem eventually_prepared {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ P : Finset (E 4), P.card = n → UnitCloud P →
      (distinctDistances P:ℝ) < (n:ℝ)^((2:ℝ)/3-δ) →
      ∃ (Q : Finset (E 4)) (R : Frame 3), Prepared P Q R ∧
        (distinctDistances Q:ℝ) < (Q.card:ℝ)^((2:ℝ)/3-min (δ/2) (1/3)) ∧
        (distinctDistances Q+1)^3 ≤ Q.card^2 ∧ 256*(distinctDistances Q+1) ≤ Q.card := by
  have he : (2:ℝ)/3-δ < 2/3-min (δ/2) (1/3) := by linarith [min_le_left (δ/2) ((1:ℝ)/3)]
  have hf : 0 ≤ (2:ℝ)/3-min (δ/2) (1/3) := by linarith [min_le_right (δ/2) ((1:ℝ)/3)]
  filter_upwards [Spherical3HeavyLines.eventual_gap Spherical3HeavyLines.cutoff hδ,
    Spherical3HeavyLines.eventual_gap (16*256^3) hδ, eventually_rescale he hf (C:=4) (by decide)]
    with n hn hn' hs P hcard hunit hgap
  subst n
  obtain ⟨Q,R,hQ⟩ := select P hunit (hn _ hgap)
  refine ⟨Q,R,hQ, lt_of_le_of_lt (by exact_mod_cast hQ.palette) (hgap.trans_le (hs _ hQ.size)), ?_⟩
  have hlarge := hn' _ hgap
  have he₁ := Nat.pow_le_pow_left hQ.size 2
  have hcount : (256*(distinctDistances Q+1))^3 ≤ Q.card^2 := by
    have hmul := calc (256*(distinctDistances Q+1))^3 *16 ≤ 16*256^3 * (distinctDistances P+2)^3 := by
                          rw [mul_pow]; have : distinctDistances Q + 1 ≤ distinctDistances P + 2 := by have := hQ.palette; omega
                          calc 256^3*(distinctDistances Q+1)^3*16 = 16*256^3*(distinctDistances Q+1)^3 := by ring
                               _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left this 3)
                      _ ≤ (4*Q.card)^2 := hlarge.le.trans he₁
    nlinarith
  have hq : (distinctDistances Q+1)^3 ≤ Q.card^2 :=
    (Nat.pow_le_pow_left (show distinctDistances Q+1 ≤ 256*(distinctDistances Q+1) by omega) 3).trans hcount
  have h3 : 256*(distinctDistances Q+1) ≤ Q.card := by
    by_contra! hc
    have hlt := Nat.pow_lt_pow_left hc (show 3 ≠ 0 by decide)
    have hpos : 0 < Q.card := by
      by_contra! hneg; rw [Nat.eq_zero_of_le_zero hneg] at hcount
      exact (not_le_of_gt (by positivity : 0 < (256*(distinctDistances Q+1))^3)) hcount
    exact (not_lt_of_ge (hcount.trans (Nat.pow_le_pow_right hpos (by decide : 2 ≤ 3)))) hlt
  exact ⟨hq,h3⟩
end Erdos1083.Spherical3Retained
end File_Spherical3Retained

section File_PhysicalRadialRows
/-  # Dense E³ and S³ rows with affordable selectors on unit directions -/
noncomputable section
open Finset
namespace Erdos1083.PhysicalRadialRows
open SphericalCoordinates PhysicalRows AngularFieldRank PlaneRadialMarginal
variable {X ι L : Type*} [Field L]
private theorem mem_row {Q : Finset X} {S : Finset (X × X)} {p x : X} :
    x ∈ row Q S p ↔ x ∈ Q ∧ (p,x) ∈ S := by simp [row]
open scoped Classical in
def pivotZero (Q : Finset X) (z : X → Fin 3 → L) (p : X) : Finset X :=
  Q.filter fun q => (z q-z p) 0 = 0
structure Tested {d : ℕ} (Q : Finset (E d)) (S : Finset (E d × E d))
    (dir : E d → E d → E d) (D : ℕ) : Prop where
  subset : S ⊆ Q.offDiag
  dense : Q.card^2 ≤ 4*S.card
  fibers : ∀ p u, fiber Q S p (dir p) u ≤ 100000000
  tests : ∀ p, Marginal (fun a : row Q S p => (dir p a).ofLp) D
private theorem row_test {d : ℕ} {Q G : Finset (E d)} {B D : ℕ}
    (z : E d → Fin 3 → L) (hG : G ⊆ Q) (hcap : ∀ p ∈ G, Cap Q (fun q => z q - z p) B)
    (dir : E d → E d → E d) (discard : Finset (E d × E d))
    (Dgood : 16*(B+1)+1 ≤ D)
    (test : ∀ p ∈ Q, ∀ R : Finset (E d), (∀ x ∈ R,x∈Q) → (∀ x ∈ R, (z x-z p) 0 ≠ 0) →
      Cap Q (fun q => z q-z p) B → Marginal (fun a : R => (dir p a).ofLp) (16*(B+1)+1))
    (p : E d) : Marginal (fun a : row Q (kept Q G discard (pivotZero Q z)) p => (dir p a).ofLp) D := by
  classical
  let R := row Q (kept Q G discard (pivotZero Q z)) p
  have hs {q} (hq : q∈R) := mem_kept.mp (mem_row.mp hq).2
  intro i
  have hg := (hs i.2).2.1
  have hf : Marginal (fun a : R => (dir p a).ofLp) (16*(B+1)+1) :=
    test p (hG hg) R (fun x hx => (hs hx).1.2.1) (fun x hx he => (hs hx).2.2.2 <| mem_filter.mpr ⟨(hs hx).1.2.1,he⟩) (hcap p hg)
  obtain ⟨f,hdeg,h1,h0⟩ := hf i
  exact ⟨f,hdeg.trans Dgood,h1,h0⟩
theorem spherical (ρ : ℝ →+* L) (Q G : Finset (E 4)) (hu : UnitCloud Q)
    (ha : NoAntipodes Q) (R : Frame 3) (hR : Good R Q) (hG : G ⊆ Q)
    (hGbig : Q.card ≤ 2*G.card) (hn : 256*(distinctDistances Q+1) ≤ Q.card)
    (hpiv : ∀ p ∈ G, (pivotZero Q (fun x => ρ ∘ site R x) p).card*8 ≤ Q.card)
    {B D : ℕ} (hcap : ∀ p ∈ G, Cap Q (fun q => (ρ ∘ site R q) - (ρ ∘ site R p)) B)
    (hD : 16*(B+1)+1 ≤ D) :
    ∃ S, Tested Q S radial D := by
  let z (p : E 4) := ρ ∘ site R p
  let ex := pivotZero Q z
  let t : ℕ := 100000000
  let disc := ProjectivePrune.prDiscarded Q t
  refine ⟨kept Q G disc ex,kept_subset ..,spherical_dense Q G hu ha ex hG hGbig (le_refl t) hn hpiv,
    spherical_fibers Q G ex t, row_test z hG hcap (radial (d:=3)) disc hD ?_⟩
  intro p hp V hQ ho hc
  exact PhysicalRadialMarginal.spherical_kept ρ hu ha hR hp hc (fun q : V => q.val) (fun q => hQ _ q.2)
    (fun q => ho _ q.2)
end Erdos1083.PhysicalRadialRows
end
end File_PhysicalRadialRows

section File_Sphere3RowSupply
/-  # Tested physical tangent rows on any retained three-sphere cloud -/
namespace Erdos1083.Sphere3RowSupply
open Filter SphericalCoordinates PhysicalRadialRows
theorem tested_of_good (pins : GoodPinSupply) {ξ : ℝ} (hξ : 0 < ξ) :
    ∀ᶠ n : ℕ in atTop, ∀ (Q : Finset (E 4)) (R : Frame 3),
      UnitCloud Q → NoAntipodes Q → Good R Q → Set.InjOn (site R) (Q : Set (E 4)) →
      Q.card ≤ n → n ≤ 4 * Q.card → (distinctDistances Q : ℝ) ≤ (n : ℝ) ^ (2/3 : ℝ) →
      256 * (distinctDistances Q + 1) ≤ Q.card →
      ∃ S, Tested Q S radial ⌈(n : ℝ) ^ (2/3 + ξ)⌉₊ := by
  filter_upwards [pins ξ hξ] with n hn Q R hu ha hR hi hq hnq hs h256
  obtain ⟨G,B,hG,hsize,hpiv,hcap,hB⟩ := hn Q R hu hR.site hi hq hnq hs
  refine PhysicalRadialRows.spherical (RingHom.id ℝ) Q G hu ha R hR hG hsize h256 ?_ (B := B) ?_ hB
  · intro p hp
    rw [Nat.mul_comm]; exact hpiv p hp
  · intro p hp f hf
    refine (Finset.card_le_card ?_).trans (hcap p hp f hf)
    intro x hx
    obtain ⟨hxQ,h0,hz⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨hxQ,h0,?_⟩
    have dir (v : Fin 3 → ℝ) :
        (fun j : Fin 2 => (v 0)⁻¹ * v j.succ) = RadialForms.affineDir v :=
      funext fun _ => (div_eq_inv_mul _ _).symm
    rw [dir]; exact hz
end Erdos1083.Sphere3RowSupply
end File_Sphere3RowSupply

section File_Sphere3PreparedRows
/-  # Spherical three-space: one retained cloud, frame and tested graph -/
namespace Erdos1083.Sphere3RowSupply
open Filter SphericalCoordinates Spherical3Retained PhysicalRadialRows
theorem prepared_tested_of_good (pins : GoodPinSupply) {δ ξ : ℝ} (hδ : 0 < δ) (hξ : 0 < ξ) :
    ∀ᶠ n : ℕ in atTop, ∀ P : Finset (E 4), P.card = n → UnitCloud P →
      (distinctDistances P : ℝ) < (n : ℝ)^((2:ℝ)/3 - δ) →
      ∃ (Q : Finset (E 4)) (R : Frame 3) (S : Finset (E 4 × E 4)),
        Prepared P Q R ∧
        (distinctDistances Q : ℝ) < (Q.card : ℝ)^((2:ℝ)/3 - min (δ/2) (1/3)) ∧
        (distinctDistances Q + 1)^3 ≤ Q.card^2 ∧ 256 * (distinctDistances Q + 1) ≤ Q.card ∧
        (distinctDistances Q : ℝ) ≤ (n : ℝ)^(2/3 : ℝ) ∧
        Tested Q S radial ⌈(n : ℝ)^(2/3 + ξ)⌉₊ ∧ n^2 ≤ 64 * S.card := by
  filter_upwards [eventually_prepared hδ, tested_of_good pins hξ, eventually_ge_atTop 1]
    with n hprep rows hn P hcard hunit hgap
  obtain ⟨Q,R,hQ,hgapQ,hcube,h256⟩ := hprep P hcard hunit hgap
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hs : (distinctDistances Q : ℝ) ≤ (n : ℝ)^(2/3 : ℝ) :=
    (Nat.cast_le.mpr hQ.palette).trans (hgap.le.trans (Real.rpow_le_rpow_of_exponent_le hn' (by linarith)))
  have hq : Q.card ≤ n := hcard ▸ Finset.card_le_card hQ.subset
  have hsize : n ≤ 4 * Q.card := hcard ▸ hQ.size
  obtain ⟨S,hS⟩ := rows Q R hQ.unit hQ.noAntipodes hQ.good hQ.injOn hq hsize hs h256
  refine ⟨Q,R,S,hQ,hgapQ,hcube,h256,hs,hS,?_⟩
  calc n^2 ≤ (4 * Q.card)^2 := Nat.pow_le_pow_left hsize 2
       _ = 16 * Q.card^2 := by ring
       _ ≤ 16 * (4 * S.card) := Nat.mul_le_mul_left _ hS.dense
       _ = 64 * S.card := by ring
end Erdos1083.Sphere3RowSupply
end File_Sphere3PreparedRows

section File_Sphere3RowProfile
/-  # Three-sphere rank profile from the three model-wise suppliers -/
namespace Erdos1083.Sphere3RowProfile
open Filter SphericalCoordinates Sphere3RowSupply HouseholderScale HouseholderRows
variable {K : Type} [Field K] {fee : ℕ}
theorem profile (pins : GoodPinSupply) (law : SphericalThreeMeasurements.ControlLaw K fee)
    (motion : ∀ ξ : ℝ, 0 < ξ → HighMotionSupply.spherical ξ) :
    RankProfile (Frame 3) K 2 (fun P : Finset (E 4) => UnitCloud P) := by
  intro δ hδ ξ hξ
  refine ⟨_, allowance_nonneg 4 fee 100000000, ?_⟩
  filter_upwards [prepared_tested_of_good pins hδ hξ, motion ξ hξ, eventually_ge_atTop 1]
    with n rows hm hn P hc hu hgap
  rw [show alpha 2 = (2/3 : ℝ) by norm_num [alpha]] at hgap
  obtain ⟨Q,R,S,hQ,_,hcube,_,hp,hT,_⟩ := rows P hc hu hgap
  have hi : Q.card ≤ n := hc ▸ Finset.card_le_card hQ.subset
  have lo : n ≤ 4 * Q.card := hc ▸ hQ.size
  have mt := hm R Q hQ.unit hQ.noAntipodes hQ.good.site hi lo
    ((Nat.pow_le_pow_left (Nat.le_succ _) 3).trans hcube) (hc ▸ hQ.line_cap)
  exact ⟨Q,hQ.subset,law hQ.unit hQ.noAntipodes hQ.good hT.subset hT.dense hT.tests hT.fibers
    hn hξ.le hi lo hp le_rfl mt⟩
theorem cap [Infinite K] (pins : GoodPinSupply) (law : SphericalThreeMeasurements.ControlLaw K fee)
    (motion : ∀ ξ : ℝ, 0 < ξ → HighMotionSupply.spherical ξ) : DimensionCap.Spherical 3 :=
  spherical_of_profile (profile pins law motion)
end Erdos1083.Sphere3RowProfile
end File_Sphere3RowProfile

section File_PhysicalChartPackets
/-  # Physical rank and interpolation packets for metric configurations -/
namespace Erdos1083.PhysicalRank
open Finset PolynomialPackets MvPolynomial
variable {d : ℕ}
private lemma rankConstant_pos (d C : ℕ) : 0 < rankConstant d C := by unfold rankConstant; positivity
theorem euclidean_packets (L : Type*) [Field L] [Algebra ℝ L] [Infinite L]
    (P : Finset (E d)) (B : ℝ) (C : ℕ) (hcurve : RealCurveCap L (fun a : E d => a.ofLp) P B)
    (hslice : ∀D, 0 < D → SliceBound L (Fin d) D C) :
    MotionMoment3.Packets P (Deltas (fun a : E d => a.ofLp)) B (rankConstant d C) := by
  apply packets_of_rows P _ B _ (rankConstant_pos d C)
  intro D k hD hk hB T hTP hsize
  exact euclidean_rank L P T hTP hD hk hB hsize hcurve (fun Q hQ => by
    let := hQ; exact (Affine.hasDegree_of_prime Q).upper) (hslice D hD)
theorem gnomonic_packets (L : Type*) [Field L] [Algebra ℝ L] [Infinite L]
    (R : E (d+1) ≃ₗᵢ[ℝ] E (d+1)) (P : Finset (E (d+1))) (B : ℝ) (C : ℕ)
    (hP : ∀p∈P, ‖p‖=1) (hR : ∀p∈P, (R p) 0≠0)
    (hcurve : RealCurveCap L (gnomonic R) P B) (hslice : ∀D, 0 < D → SliceBound L (Fin d) D C) :
    MotionMoment3.Packets P (Deltas (gnomonic R)) B (rankConstant d C) := by
  apply packets_of_rows P _ B _ (rankConstant_pos d C)
  intro D k hD hk hB T hTP hsize
  exact gnomonic_rank L R P T hP hR hTP hD hk hB hsize hcurve (fun Q hQ => by
    let := hQ; exact (Affine.hasDegree_of_prime Q).upper) (hslice D hD)
end Erdos1083.PhysicalRank
end File_PhysicalChartPackets

section File_AsymptoticMotionMoment
/-  # Uniform high-motion moment after retaining a large physical subcloud -/
namespace Erdos1083.MotionMoment3
open Filter Finset ColoredLocalization
open scoped Topology
noncomputable section
attribute [local instance] Classical.propDecidable
private lemma eventual_power (t M : ℝ) (ht : 0 < t) :
    ∀ᶠ n : ℕ in atTop, M ≤ (n:ℝ)^t :=
  ((tendsto_rpow_atTop ht).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop M
private lemma eventual_log₂ {t : ℝ} (ht : 0 < t) :
    ∀ᶠ n : ℕ in atTop, 16*((n.log2 : ℝ)+1) ≤ (n:ℝ)^t := by
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h := ((isLittleO_log_rpow_atTop ht).comp_tendsto (tendsto_natCast_atTop_atTop (R:=ℝ))).bound
    (show 0 < Real.log 2 / 32 by positivity)
  filter_upwards [h,eventual_power t 32 ht,eventually_ge_atTop (1:ℕ)] with n hn hlarge hpos
  have h1 : 1 ≤ (n:ℝ) := by exact_mod_cast hpos
  change ‖Real.log (n:ℝ)‖ ≤ _ * ‖(n:ℝ)^t‖ at hn
  rw [Real.norm_of_nonneg (Real.log_nonneg h1),Real.norm_of_nonneg (by positivity)] at hn
  have h2 : ((n.log2:ℝ)*Real.log 2) ≤ Real.log n := (le_div_iff₀ hL).mp (Real.log2_le_logb n)
  have h3 : (n.log2:ℝ) ≤ (n:ℝ)^t/32 := le_of_mul_le_mul_right (h2.trans (hn.trans_eq (by ring))) hL
  linarith
variable {γ : Type*}
def slack (θ : ℝ) := min (1/100) (θ/20)
lemma slack_pos {θ : ℝ} (hθ : 0 < θ) : 0 < slack θ := lt_min (by norm_num) (by positivity)
theorem eventual_high_tail (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    (θ : ℝ) (hθ : 0 < θ) :
    ∀ᶠ n : ℕ in atTop, ∀ (P : Finset E) (G : Finset γ) (f : γ → E → E) (I : ℕ → Finset E → Prop)
      (B a z : ℝ) (c : ℕ), P.card ≤ n → (n:ℝ) ≤ (n:ℝ)^(slack θ) * P.card →
      (∀g∈G, Isometry (f g)) → B ≤ (n:ℝ)^((1:ℝ)/2+slack θ) →
      0 ≤ a → a ≤ (n:ℝ)^(slack θ) → 0 ≤ z → z ≤ (n:ℝ)^(slack θ) → (c:ℝ) ≤ (n:ℝ)^(slack θ) →
      Packets P I B c → LocalEstimate P I G f a z →
      (∑g∈G with (n:ℝ)^((2:ℝ)/3+θ) ≤ (mass (f g) P P:ℝ), (mass (f g) P P:ℝ)^2) ≤ (n:ℝ)^((10:ℝ)/3+θ) := by
  let ε := slack θ
  have he : 0 < ε := slack_pos hθ
  have hs : ε ≤ (1:ℝ)/100 := min_le_left _ _
  have ht : ε ≤ θ/20 := min_le_right _ _
  obtain ⟨H,hH,h⟩ := high_moment E
  filter_upwards [eventual_power ε (144*H) he,eventually_ge_atTop (1:ℕ),
    eventual_power ((1:ℝ)/2) 2 (by norm_num),eventual_log₂ he] with n hHo hn hn2 hlog
  intro P G f I B a z c hp hnP hf hB ha ha' hz hz' hc hpack hloc
  let x : ℝ := n
  let N : ℝ := P.card
  let r := x^ε
  let K := r^6
  have hx : 1 ≤ x := by dsimp [x]; exact_mod_cast hn
  have hxn : 0 ≤ x := zero_le_one.trans hx
  have hxp : 0 < x := zero_lt_one.trans_le hx
  have hr : 1 ≤ r := Real.one_le_rpow hx he.le
  have hN : N≤x := by dsimp [N,x]; exact_mod_cast hp
  have hN' : x^(1-ε) ≤ N := by
    apply le_of_mul_le_mul_left (a:=r) _ (zero_lt_one.trans_le hr)
    calc r*x^(1-ε) = x := by dsimp only [r]; rw [←Real.rpow_add hxp,show ε+(1-ε)=1 by ring,Real.rpow_one]
         _ ≤ r*N := hnP
  have h2 : 2 ≤ P.card := by
    have hNP : (2:ℝ) ≤ N := hn2.trans ((Real.rpow_le_rpow_of_exponent_le hx (by linarith : 1/2≤1-ε)).trans hN')
    dsimp only [N] at hNP; exact_mod_cast hNP
  have hpw (j : ℕ) : r^j = x^((j:ℝ)*ε) := by
    rw [←Real.rpow_natCast,show ((j:ℝ)*ε)=ε*j by ring,Real.rpow_mul hxn]
  have hKe : K=x^(6*ε) := by simpa [K] using hpw 6
  have hKs : K^2 = x^(12*ε) := by rw [hKe,← Real.rpow_natCast,← Real.rpow_mul hxn]; norm_num; ring_nf
  have hK : 1 ≤ K := one_le_pow₀ hr
  have hC : 4*(H:ℝ)*a*(2*(c:ℝ)+4)^2 ≤ K := calc
    _ ≤ 4*(H:ℝ)*r*(6*r)^2 := by gcongr; linarith
    _ = 144*(H:ℝ)*r^3 := by ring
    _ ≤ r * r^3 := by gcongr
    _ = r^4 := by ring
    _ ≤ r^6 := pow_le_pow_right₀ hr (by decide)
  have hR : K ≤ N ^ ((1:ℝ)/12) := calc
    _ = x^(6*ε) := hKe
    _ ≤ x^((1-ε)*(1/12)) := Real.rpow_le_rpow_of_exponent_le hx (by linarith)
    _ = (x^(1-ε))^((1:ℝ)/12) := Real.rpow_mul hxn _ _
    _ ≤ _ := Real.rpow_le_rpow (by positivity) hN' (by norm_num)
  have hB' : B ≤ K^2 * N ^ ((1:ℝ)/2) := calc
    _ ≤ x^((1:ℝ)/2+ε) := hB
    _ ≤ x^(12*ε + (1-ε)*(1/2)) := Real.rpow_le_rpow_of_exponent_le hx (by linarith)
    _ = K^2 * (x^(1-ε))^((1:ℝ)/2) := by rw [Real.rpow_add hxp,←Real.rpow_mul hxn,hKs]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hN' (by norm_num)) (sq_nonneg _)
  have hcut : K*N^((2:ℝ)/3) ≤ x^((2:ℝ)/3+θ) := calc
    _ ≤ x^(6*ε) * x^((2:ℝ)/3) := by rw [hKe]; gcongr
    _ = x^(6*ε+2/3) := (Real.rpow_add hxp _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  have haH := h G f P I c B K a z h2 hf ha hz hK hC hR hB' hpack hloc
  have hsub : (G.filter fun g => x^((2:ℝ)/3+θ) ≤ (mass (f g) P P:ℝ)) ⊆
      G.filter fun g => K * N^((2:ℝ)/3) ≤ (mass (f g) P P:ℝ) := by
    intro g hg
    exact mem_filter.mpr ⟨(mem_filter.mp hg).1,hcut.trans (mem_filter.mp hg).2⟩
  apply (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)).trans (haH.trans _)
  have hl : P.card.log2 ≤ n.log2 := by simpa only [Nat.log2_eq_log_two] using Nat.log_mono_right (b:=2) hp
  have hlg : 16*((P.card.log2:ℝ)+1) ≤ r := (show 16*((P.card.log2:ℝ)+1) ≤ 16*((n.log2:ℝ)+1) by gcongr).trans hlog
  calc ((P.card.log2:ℝ)+1)*(16*z*K^2*N^((10:ℝ)/3)) = (16*((P.card.log2:ℝ)+1))*z*K^2*N^((10:ℝ)/3) := by ring
       _ ≤ r*r*K^2*x^((10:ℝ)/3) := by gcongr
       _ = x^((10:ℝ)/3+14*ε) := by
         rw [hKs,show r*r=x^(2*ε) by simpa [sq] using hpw 2,←Real.rpow_add hxp,←Real.rpow_add hxp]; congr 1; ring
       _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx (by linarith)
theorem eventual_high_tail_const (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    (θ : ℝ) (hθ : 0 < θ) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ (P : Finset E) (G : Finset γ) (f : γ → E → E) (I : ℕ → Finset E → Prop)
      (B a z : ℝ) (c : ℕ), P.card ≤ n → (n:ℝ) ≤ C * P.card →
      (∀g∈G, Isometry (f g)) → B ≤ C*(n:ℝ)^((1:ℝ)/2) →
      0 ≤ a → a ≤ C → 0 ≤ z → z ≤ C*(n:ℝ)^(slack θ/2) → (c:ℝ) ≤ C →
      Packets P I B c → LocalEstimate P I G f a z →
      (∑g∈G with (n:ℝ)^((2:ℝ)/3+θ) ≤ (mass (f g) P P:ℝ), (mass (f g) P P:ℝ)^2) ≤ (n:ℝ)^((10:ℝ)/3+θ) := by
  have hε := slack_pos hθ
  filter_upwards [eventual_high_tail (γ:=γ) E θ hθ, eventual_power (slack θ) C hε,
    eventual_power (slack θ/2) C (by positivity),eventually_gt_atTop (0:ℕ)] with n h hc hch hp
  have hn : 0 < (n:ℝ) := by exact_mod_cast hp
  intro P G f I B a z c hnP hret hf hB ha haC hz hzC hcc hpack hloc
  apply h P G f I B a z c hnP (hret.trans (by gcongr)) hf _ ha (haC.trans hc) hz _ (hcc.trans hc) hpack hloc
  · rw [Real.rpow_add hn]; exact hB.trans (by rw [mul_comm C]; gcongr)
  · calc z ≤ C*(n:ℝ)^(slack θ/2) := hzC
         _ ≤ (n:ℝ)^(slack θ/2)*(n:ℝ)^(slack θ/2) := by gcongr
         _ = _ := by rw [← Real.rpow_add hn]; congr 1; ring
end
end Erdos1083.MotionMoment3
end File_AsymptoticMotionMoment

section File_PhysicalChartMoment
/-  # High partial isometries with chart-wise interpolation and curve caps -/
namespace Erdos1083.PhysicalRank
open Finset Filter PolynomialPackets ColoredLocalization MotionMoment3
noncomputable section
attribute [local instance] Classical.propDecidable
variable {γ : Type*}
private lemma adapt {n : ℕ} (hn : 0 < n) (s : ℝ) (z M A : ℝ) (hz : z ≤ M*(n:ℝ)^(2*(s/4)))
    (hM : M ≤ A) : z ≤ A*(n:ℝ)^(s/2) := by
  calc z ≤ M*(n:ℝ)^(2*(s/4)) := hz
       _ = M*(n:ℝ)^(s/2) := by ring_nf
       _ ≤ _ := by gcongr
theorem eventual_euclidean_curve_tail (L : Type*) [Field L] [Algebra ℝ L] [Infinite L]
    (C : ℕ) (M θ : ℝ) (hθ : 0 < θ) (hslice : ∀D, 0 < D → SliceBound L (Fin 3) D C) :
    ∀ᶠ n : ℕ in atTop, ∀(P:Finset (E 3)) (G:Finset γ) (f:γ→E 3→E 3) (B a z:ℝ),
      P.card ≤ n → (n:ℝ) ≤ M*P.card → (∀g∈G, Isometry (f g)) → B ≤ M*(n:ℝ)^((1:ℝ)/2) →
      0 ≤ a → a ≤ M → 0 ≤ z → z ≤ M*(n:ℝ)^(2*(slack θ/4)) →
      RealCurveCap L (fun p : E 3 => p.ofLp) P B → LocalEstimate P (Deltas (fun p : E 3 => p.ofLp)) G f a z →
      (∑g∈G with (n:ℝ)^((2:ℝ)/3+θ) ≤ (mass (f g) P P:ℝ), (mass (f g) P P:ℝ)^2) ≤ (n:ℝ)^((10:ℝ)/3+θ) := by
  let A := max M (rankConstant 3 C : ℝ)
  have hA : M ≤ A := le_max_left _ _
  filter_upwards [eventual_high_tail_const (γ:=γ) (E 3) θ hθ A,eventually_gt_atTop (0:ℕ)] with n h hn
  intro P G f B a z hPn hRet hf hB ha haM hz hzM hcurve hloc
  apply h P G f _ B a z _ hPn (hRet.trans (by gcongr)) hf (hB.trans (by gcongr)) ha (haM.trans hA) hz
    (adapt hn _ _ _ _ hzM hA) (le_max_right _ _) (euclidean_packets L P B C hcurve hslice) hloc
theorem eventual_gnomonic_curve_tail (L : Type*) [Field L] [Algebra ℝ L] [Infinite L]
    (C : ℕ) (M θ : ℝ) (hθ : 0 < θ) (hslice : ∀D, 0 < D → SliceBound L (Fin 3) D C) :
    ∀ᶠ n : ℕ in atTop, ∀(R:E 4 ≃ₗᵢ[ℝ] E 4) (P:Finset (E 4)) (G:Finset γ) (f:γ→E 4→E 4) (B a z:ℝ),
      (∀p∈P, ‖p‖=1) → (∀p∈P, (R p) 0≠0) → P.card ≤ n → (n:ℝ) ≤ M*P.card →
      (∀g∈G, Isometry (f g)) → B ≤ M*(n:ℝ)^((1:ℝ)/2) → 0 ≤ a → a ≤ M → 0 ≤ z → z ≤ M*(n:ℝ)^(2*(slack θ/4)) →
      RealCurveCap L (gnomonic R) P B → LocalEstimate P (Deltas (gnomonic R)) G f a z →
      (∑g∈G with (n:ℝ)^((2:ℝ)/3+θ) ≤ (mass (f g) P P:ℝ), (mass (f g) P P:ℝ)^2) ≤ (n:ℝ)^((10:ℝ)/3+θ) := by
  let A := max M (rankConstant 3 C : ℝ)
  have hA : M ≤ A := le_max_left _ _
  filter_upwards [eventual_high_tail_const (γ:=γ) (E 4) θ hθ A,eventually_gt_atTop (0:ℕ)] with n h hn
  intro R P G f B a z hu hR hPn hRet hf hB ha haM hz hzM hcurve hloc
  apply h P G f _ B a z _ hPn (hRet.trans (by gcongr)) hf (hB.trans (by gcongr)) ha (haM.trans hA) hz
    (adapt hn _ _ _ _ hzM hA) (le_max_right _ _) (gnomonic_packets L R P B C hu hR hcurve hslice) hloc
end
end Erdos1083.PhysicalRank
end File_PhysicalChartMoment

section File_RankedMotionTail
/-  # High motion estimates using the Study packet rank condition -/
namespace Erdos1083.RankedMotionTail
open Erdos1083 StudyPackets MotionMoment3 PhysicalRank PolynomialPackets ColoredLocalization Filter
noncomputable section
attribute [local instance low] Classical.propDecidable
private theorem coeff_le {c m e : ℝ} {j n : ℕ} (hcm : c ≤ m) (hc : 0 ≤ c)
    (hjn : j ≤ n) (he : 0 ≤ e) : c*(j:ℝ)^e ≤ m*(n:ℝ)^e :=
  mul_le_mul hcm (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hjn) he)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _) (hc.trans hcm)
theorem euclidean_filtered (L : Type*) [Field L] [Algebra ℝ L] [Infinite L]
    (C k q : ℕ) (hq : 0 < q) (m θ : ℝ) (hθ : 0 < θ)
    (hslice : ∀ D, 0 < D → SliceBound L (Fin 3) D C) :
    ∀ᶠ n : ℕ in atTop, ∀ (Q : Finset (E 3)) (G : Finset (E 3 ≃ᵃⁱ[ℝ] E 3)) (B : ℝ),
      Q.card ≤ n → (n:ℝ) ≤ m*Q.card → B ≤ m*(n:ℝ)^((1:ℝ)/2) →
      RealCurveCap L (fun x : E 3 => x.ofLp) Q B →
      EuLocalRank Q (Deltas (fun x : E 3 => x.ofLp)) k q →
      (∑ g ∈ G with (n:ℝ)^((2:ℝ)/3+θ) ≤ (mass (g : E 3 ≃ᵃⁱ[ℝ] E 3) Q Q:ℝ), (mass (g : E 3 ≃ᵃⁱ[ℝ] E 3) Q Q:ℝ)^2) ≤
        (n:ℝ)^((10:ℝ)/3+θ) := by
  have he : 0 < slack θ / 4 := div_pos (slack_pos hθ) (by norm_num)
  obtain ⟨a, _, H⟩ := euLocalEstimate k q hq he
  let M : ℝ := max m a
  have h₁ : m ≤ M := le_max_left _ _
  have h₂ : (a:ℝ) ≤ M := le_max_right _ _
  filter_upwards [eventual_euclidean_curve_tail (γ := E 3 ≃ᵃⁱ[ℝ] E 3) L C M θ hθ hslice] with n h
  intro Q G B hQ hret hB hcurve hrank
  exact h Q G (fun g => g) B a _ hQ (hret.trans (mul_le_mul_of_nonneg_right h₁ (by positivity)))
    (fun g _ => g.isometry) (hB.trans (mul_le_mul_of_nonneg_right h₁ (by positivity)))
    (Nat.cast_nonneg _) h₂ (by positivity) (coeff_le h₂ (Nat.cast_nonneg a) hQ (by positivity))
    hcurve (H Q _ G hrank)
theorem spherical_filtered (L : Type*) [Field L] [Algebra ℝ L] [Infinite L]
    (C k q : ℕ) (hq : 0 < q) (m θ : ℝ) (hθ : 0 < θ)
    (hslice : ∀ D, 0 < D → SliceBound L (Fin 3) D C) :
    ∀ᶠ n : ℕ in atTop, ∀ (R : E 4 ≃ₗᵢ[ℝ] E 4) (Q : Finset (E 4)) (G : Finset (E 4 ≃ₗᵢ[ℝ] E 4)) (B : ℝ),
      (∀ x ∈ Q, ‖x‖=1) → (∀ x ∈ Q, ∀ y ∈ Q, x ≠ -y) → (∀ x ∈ Q, (R x) 0 ≠ 0) →
      Q.card ≤ n → (n:ℝ) ≤ m*Q.card → B ≤ m*(n:ℝ)^((1:ℝ)/2) →
      RealCurveCap L (gnomonic R) Q B → SphLocalRank Q (Deltas (gnomonic R)) k q →
      (∑ g ∈ G with (n:ℝ)^((2:ℝ)/3+θ) ≤ (mass (g : E 4 ≃ₗᵢ[ℝ] E 4) Q Q:ℝ), (mass (g : E 4 ≃ₗᵢ[ℝ] E 4) Q Q:ℝ)^2) ≤
        (n:ℝ)^((10:ℝ)/3+θ) := by
  have he : 0 < slack θ / 4 := div_pos (slack_pos hθ) (by norm_num)
  obtain ⟨a, _, H⟩ := sphLocalEstimate k q hq he
  let M : ℝ := max m a
  have h₁ : m ≤ M := le_max_left _ _
  have h₂ : (a:ℝ) ≤ M := le_max_right _ _
  filter_upwards [eventual_gnomonic_curve_tail (γ := E 4 ≃ₗᵢ[ℝ] E 4) L C M θ hθ hslice] with n h
  intro R Q G B hu hn h0 hQ hret hB hcurve hrank
  exact h R Q G (fun g => g) B a _ hu h0 hQ (hret.trans (mul_le_mul_of_nonneg_right h₁ (by positivity)))
    (fun g _ => g.isometry) (hB.trans (mul_le_mul_of_nonneg_right h₁ (by positivity)))
    (Nat.cast_nonneg _) h₂ (by positivity) (coeff_le h₂ (Nat.cast_nonneg a) hQ (by positivity))
    hcurve (H Q _ G hu hn hrank)
def Tail {V M : Type*} (act : M → V → V) (Q : Finset V) (n : ℕ) (θ : ℝ) : Prop :=
  ∀ G : Finset M, (∀g∈G, ⌊(n:ℝ)^((2:ℝ)/3+θ)⌋₊ < mass (act g) Q Q) →
    (∑g∈G,(mass (act g) Q Q:ℝ)^2) ≤ (n:ℝ)^((10:ℝ)/3+θ)
lemma budget_of_nat_sqrt {n : ℕ} (hn : 1 ≤ n) {A : ℝ} (hA : 0 ≤ A) :
    A*((n.sqrt:ℝ)+1) ≤ (2*A) * (n:ℝ)^((1:ℝ)/2) := by
  have h1 : 1 ≤ (n:ℝ)^((1:ℝ)/2) := Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
  calc _ ≤ A*(2*(n:ℝ)^((1:ℝ)/2)) := by
            apply mul_le_mul_of_nonneg_left _ hA
            have h:=Real.nat_sqrt_le_real_sqrt (a:=n)
            rw [Real.sqrt_eq_rpow] at h; linarith
       _ = _ := by ring
end
end Erdos1083.RankedMotionTail
end File_RankedMotionTail

section File_MotionTailCover
/-  # A costed cover for all high-motion collisions on the retained physical cloud -/
namespace Erdos1083.RankedMotionTail
open Finset Filter PhysicalRank PolynomialPackets MotionMoment3 ExceptionalCover
noncomputable section
attribute [local instance low] Classical.propDecidable
variable {X γ : Type*}
def FilteredTail (act : γ → X → X) (Q : Finset X) (n : ℕ) (θ : ℝ) : Prop :=
  ∀ G : Finset γ, (∑g∈G with (n:ℝ)^((2:ℝ)/3+θ) ≤ (mass Q Q (act g):ℝ), (mass Q Q (act g):ℝ)^2) ≤
    (n:ℝ)^((10:ℝ)/3+θ)
abbrev CostedCover (act : γ → X → X) (Q : Finset X) (n : ℕ) (θ : ℝ) : Prop :=
  ∃ G : Finset γ, (∀g∈G,highAt Q act ((n:ℝ)^((2:ℝ)/3+θ)) g) ∧
    (∑g∈G, ((matchLabels Q act g).card:ℝ)^2) ≤ (n:ℝ)^((10:ℝ)/3+θ) ∧
    ∀p∈Q ×ˢ Q,∀q∈Q ×ˢ Q,q∈unhit Q act (highAt Q act ((n:ℝ)^((2:ℝ)/3+θ))) p ∨
      ∃g∈G,p∈matchLabels Q act g ∧ q∈matchLabels Q act g
theorem euclidean_moment (L : Type*) [Field L] [Algebra ℝ L] [Infinite L]
    (C k q : ℕ) (hq : 0 < q) (m θ : ℝ) (hθ : 0 < θ) (hslice : ∀D, 0 < D → SliceBound L (Fin 3) D C) :
    ∀ᶠ n : ℕ in atTop, ∀ (Q:Finset (E 3)) (B:ℝ), Q.card ≤ n → (n:ℝ) ≤ m*Q.card → B ≤ m*(n:ℝ)^((1:ℝ)/2) →
      RealCurveCap L (fun x : E 3 => x.ofLp) Q B → EuLocalRank Q (Deltas (fun x : E 3 => x.ofLp)) k q →
      FilteredTail (fun g : E 3 ≃ᵃⁱ[ℝ] E 3 => g) Q n θ := by
  filter_upwards [euclidean_filtered L C k q hq m θ hθ hslice] with n h
  exact fun Q B h1 h2 h3 h4 h5 G => h Q G B h1 h2 h3 h4 h5
theorem spherical_moment (L : Type*) [Field L] [Algebra ℝ L] [Infinite L]
    (C k q : ℕ) (hq : 0 < q) (m θ : ℝ) (hθ : 0 < θ) (hslice : ∀D, 0 < D → SliceBound L (Fin 3) D C) :
    ∀ᶠ n : ℕ in atTop, ∀(R : E 4 ≃ₗᵢ[ℝ] E 4) (Q : Finset (E 4)) (B : ℝ),
      (∀x∈Q,‖x‖=1) → (∀x∈Q,∀y∈Q,x≠ -y) → (∀x∈Q, (R x) 0 ≠ 0) →
      Q.card ≤ n → (n:ℝ) ≤ m*Q.card → B ≤ m*(n:ℝ)^((1:ℝ)/2) →
      RealCurveCap L (gnomonic R) Q B → SphLocalRank Q (Deltas (gnomonic R)) k q →
      FilteredTail (fun g : E 4 ≃ₗᵢ[ℝ] E 4 => g) Q n θ := by
  filter_upwards [spherical_filtered L C k q hq m θ hθ hslice] with n h
  exact fun R Q B hu hanti h0 h1 h2 h3 h4 h5 G => h R Q G B hu hanti h0 h1 h2 h3 h4 h5
end
end Erdos1083.RankedMotionTail
end File_MotionTailCover

section File_RetainedMotion
/-  # Motion moments at the original population scale -/
namespace Erdos1083.RetainedMotion
open Filter PhysicalRank MotionMoment3 RankedMotionTail PolynomialPackets
abbrev capBudget (n : ℕ) : ℝ := (2 * 10 ^ 15 : ℝ) * ((n.sqrt : ℝ) + 1)
private abbrev coeff : ℝ := 2 * (2 * 10 ^ 15)
private lemma size_bound {n j : ℕ} (hr : n ≤ 4 * j) : (n : ℝ) ≤ coeff * (j : ℝ) := by
  have h : (n : ℝ) ≤ 4 * (j : ℝ) := by exact_mod_cast hr
  exact h.trans (mul_le_mul_of_nonneg_right (by norm_num [coeff]) (Nat.cast_nonneg _))
private lemma cap_bound {n : ℕ} (hn : 1 ≤ n) : capBudget n ≤ coeff * (n : ℝ) ^ ((1 : ℝ)/2) :=
  budget_of_nat_sqrt hn (by positivity : (0 : ℝ) ≤ 2 * 10 ^ 15)
theorem euclidean (k q : ℕ) (hq : 0 < q) {θ : ℝ} (hθ : 0 < θ)
    (hslice : ∀ D, SliceBound ℂ (Fin 3) D 4) :
    ∀ᶠ n : ℕ in atTop, ∀ Q : Finset (E 3), Q.card ≤ n → n ≤ 4 * Q.card →
      RealCurveCap ℂ (fun x : E 3 => x.ofLp) Q (capBudget n) →
      EuLocalRank Q (Deltas (fun x : E 3 => x.ofLp)) k q →
      FilteredTail (fun g : E 3 ≃ᵃⁱ[ℝ] E 3 => g) Q n θ := by
  filter_upwards [eventually_ge_atTop 1, euclidean_moment ℂ 4 k q hq coeff θ hθ (fun D _ => hslice D)] with n hn h
  exact fun Q hQ hr hc hL => h Q _ hQ (size_bound hr) (cap_bound hn) hc hL
theorem spherical (k q : ℕ) (hq : 0 < q) {θ : ℝ} (hθ : 0 < θ)
    (hslice : ∀ D, SliceBound ℂ (Fin 3) D 4) :
    ∀ᶠ n : ℕ in atTop, ∀ (R : E 4 ≃ₗᵢ[ℝ] E 4) (Q : Finset (E 4)),
      (∀ x ∈ Q, ‖x‖ = 1) → (∀ x ∈ Q, ∀ y ∈ Q, x ≠ -y) → (∀ x ∈ Q, (R x) 0 ≠ 0) →
      Q.card ≤ n → n ≤ 4 * Q.card → RealCurveCap ℂ (gnomonic R) Q (capBudget n) →
      SphLocalRank Q (Deltas (gnomonic R)) k q →
      FilteredTail (fun g : E 4 ≃ₗᵢ[ℝ] E 4 => g) Q n θ := by
  filter_upwards [eventually_ge_atTop 1, spherical_moment ℂ 4 k q hq coeff θ hθ (fun D _ => hslice D)] with n hn h
  exact fun R Q hu ha hR hQ hr hc hL => h R Q _ hu ha hR hQ (size_bound hr) (cap_bound hn) hc hL
end Erdos1083.RetainedMotion
end File_RetainedMotion

section File_LocalRankMotion
/-  # The inclusive physical motion bound from local interpolation ranks -/
namespace Erdos1083.HighMotionSupply
open MotionMoment3 PolynomialPackets
theorem euclidean_of_localRanks (k q : ℕ) (hq : 0 < q) {θ : ℝ} (hθ : 0 < θ)
    (LE : ∀ Q : Finset (E 3), EuLocalRank Q (Deltas (fun p : E 3 ↦ p.ofLp)) k q) : euclidean θ := by
  filter_upwards [RetainedMotion.euclidean k q hq hθ (PhysicalRank.sliceBound_fin ℂ 3)]
    with n h Q hQ hr hs hl
  exact h Q hQ hr (RetainedCurveCap.euclidean Q hs hQ hl) (LE Q)
theorem spherical_of_localRanks (k q : ℕ) (hq : 0 < q) {θ : ℝ} (hθ : 0 < θ)
    (LS : ∀ (Q : Finset (E 4)) (R : E 4 ≃ₗᵢ[ℝ] E 4),
      (∀ p∈Q, ‖p‖=1) → (∀ p∈Q, (R p) 0 ≠ 0) → SphLocalRank Q (Deltas (PhysicalRank.gnomonic R)) k q) :
    spherical θ := by
  filter_upwards [RetainedMotion.spherical k q hq hθ (PhysicalRank.sliceBound_fin ℂ 3)]
    with n h R Q hu ha hR hQ hr hs hl
  have hneq (x) (hx : x∈Q) (y) (hy : y∈Q) : x ≠ -y := fun h ↦ ha y hy (h ▸ hx)
  have hi : Set.InjOn (PhysicalRank.gnomonic R) (Q : Set (E 4)) := fun x hx y hy e ↦
    (PhysicalRank.gnomonic_eq_or_neg R (hu x hx) (hu y hy) (hR x hx) (hR y hy) e).resolve_right (hneq x hx y hy)
  exact h R Q hu hneq hR hQ hr (RetainedCurveCap.spherical Q R hu hR hi hs hQ hl) (LS Q R hu hR)
end Erdos1083.HighMotionSupply
end File_LocalRankMotion

section File_FrameDistanceEndpoint
/-  # From the two canonical-frame estimates to the distance exponent -/
open Filter
open scoped EuclideanGeometry
namespace Erdos1083.DistanceEndpoint
theorem of_frame_bounds (fee : ℕ → ℕ) (k : ℕ)
    (pos : ∀ (T : Type) (m : ℕ), 1 ≤ m → PositiveFrameBounds.Bounds T m 8 (fee m))
    (study : StudyPointBound.Bounds k) :
    ∀ d : ℕ, 3 ≤ d → ∃ o : ℕ → ℝ, o =o[atTop] (1 : ℕ → ℝ) ∧
      ∀ᶠ n : ℕ in atTop,
        (minimalDistinctDistances (ℝ^d) n : ℝ) = (n : ℝ) ^ ((2 : ℝ) / (d : ℝ) - o n) := by
  have L := MotionMoment3.localRanks_of_canonicalPoint k study
  have motion (θ : ℝ) (hθ : 0 < θ) : HighMotionSupply.euclidean θ ∧ HighMotionSupply.spherical θ :=
    ⟨HighMotionSupply.euclidean_of_localRanks k 1 (by decide) hθ L.1,
     HighMotionSupply.spherical_of_localRanks k 1 (by decide) hθ L.2⟩
  refine of_dimension_steps ?_ ?_ ?_ ?_
  · refine EuclideanThreeProfile.cap (fun _ hη => Radial3Space.euclidean base.1 hη 2 16 (by decide)) ?_
      (EuclideanThreeRowTests.law Complex.ofRealHom (pos _ 2 (by decide)).projector)
      (fun θ hθ => (motion θ hθ).1)
    intro ι Q p B hc q hq ho
    exact PhysicalRadialMarginal.euclidean_row (RingHom.id ℝ) (P := Q) p (B := B) hc q hq ho
  · exact Sphere3RowProfile.cap (Sphere3RowSupply.GoodPinSupply.of_radial3_space base.2)
      (SphericalThreeTests.law Complex.ofRealHom (pos _ 2 (by decide)).projector)
      (fun θ hθ => (motion θ hθ).2)
  · intro d hd ih
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    exact EuclideanHigher.of_projector (by omega) ih (pos _ m (by omega)).projector
  · intro d hd ih
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    exact HigherSphereProfile.cap (by omega) (fun j hj hjd => (ih j hj hjd).2) Complex.ofRealHom
      (pos _ m (by omega)).projector
end Erdos1083.DistanceEndpoint
end File_FrameDistanceEndpoint

section File_CayleyProjectedRank
/-  # Projected point rank and angular wall occupancy in a signed generic frame -/
namespace Erdos1083.CayleyRank
open MvPolynomial CloudCharge
abbrev K (d : ℕ) := CanonicalFrameField.F ℂ (CayleyCenter.Edge d)
noncomputable abbrev matrix {d : ℕ} (t : Fin d) (sgn : K d) : Matrix (Fin d) (Fin d) (K d) :=
  MixedFrameField.signedCayley t sgn (CanonicalFrameField.u ℂ _)
variable {d : ℕ} {τ : Type*}
theorem point (hd : 2 ≤ d) (t : Fin d) (sgn : K d) (hsign : sgn = 1 ∨ sgn = -1)
    (E : Finset τ) (a b : τ → Fin d → ℂ) {q s m D b₀ : ℕ}
    (hD : 0 < D) (hs : s ≤ q*D) (hmass : E.card ≤ b₀*D^d)
    (hreg : PointReg (K:=K d) E a b s m) (hclip : PointClip E a b D m) :
    E.card ≤ cost d q * max m b₀ * Hilbert.imageHilbert
      (BaseSupport.cloud fun i : E => FrameCloud.proj (matrix t sgn) (a i) (b i)) D :=
  point_of_classifies (CanonicalFrameField.ds ℂ _) (CanonicalFrameField.joint_kernel ℂ _) (matrix t sgn)
    E a b hD hs hmass (fun c => CayleyClassification.canonical hd t sgn hsign c D) hreg hclip
theorem rays (hd : 2 ≤ d) (t : Fin d) (sgn : K d) (hsign : sgn = 1 ∨ sgn = -1)
    (E : Finset τ) (u : τ → Fin d ⊕ Fin d → ℂ) (g : τ → Fin d → K d) {q s m D : ℕ}
    (hD : 0 < D) (hs : s ≤ q*D) (hreg : RayReg (K:=K d) E u s D m) (hclip : RayClip E u D m)
    (hdir : ∀ i ∈ E, ∃ r : K d, FrameCloud.proj (matrix t sgn) (u i ∘ Sum.inr) (u i ∘ Sum.inl) = r • g i)
    (f : MvPolynomial (Fin d) (K d)) (hf : f ≠ 0) (hdeg : f.totalDegree ≤ D)
    (hw : ∀ i ∈ E, FrameCloud.onRay (g i) f = 0) : E.card ≤ cost d q * m * D^(d-1) :=
  rays_of_classifies (CanonicalFrameField.ds ℂ _) (CanonicalFrameField.joint_kernel ℂ _) (matrix t sgn)
    (by omega) E u g hD hs (fun c => CayleyClassification.canonical hd t sgn hsign c D) hreg hclip
      hdir f hf hdeg hw
end Erdos1083.CayleyRank
end File_CayleyProjectedRank

section File_CayleyPositiveFrame
/-  # The canonical positive-frame bounds from signed Cayley projection -/
namespace Erdos1083.CayleyRank
theorem positiveBounds (ι : Type*) {m : ℕ} (hm : 1 ≤ m) (q : ℕ) :
    PositiveFrameBounds.Bounds ι m q (cost (m+1) q) := by
  have hd : 2 ≤ m+1 := by omega
  constructor
  · intro E a b s D hD hs hmass hreg hclip
    have H := point hd (0 : Fin (m+1)) 1 (Or.inl rfl) E a b (b₀:=1) hD hs
      (by simpa only [one_mul] using hmass) hreg hclip
    rw [max_self,mul_one] at H
    exact H
  · intro E u s c D hD hs hreg hclip f hf hdeg hz
    exact rays hd (0 : Fin (m+1)) 1 (Or.inl rfl) E u (fun i => PositiveFrameBounds.ray (u i)) hD hs
      hreg hclip (fun _ _ => ⟨1, (one_smul _ _).symm⟩) f hf hdeg hz
end Erdos1083.CayleyRank
end File_CayleyPositiveFrame

section File_CayleyStudyBound
/-  # Signed Cayley point-rank bound for local three-dimensional motion packets -/
namespace Erdos1083.CayleyRank
theorem studyBound : StudyPointBound.Bounds (cost 3 4) := by
  intro sgn hs Z T a b D hd hm hr hc
  exact point (q := 4) (show 2 ≤ 3 by decide) 0 sgn hs T a b hd le_rfl hm hr hc
end Erdos1083.CayleyRank
end File_CayleyStudyBound

section File_CayleyDistanceEndpoint
/-  # The distinct-distance exponent in every fixed dimension at least three -/
open Filter
open scoped EuclideanGeometry
namespace Erdos1083.DistanceEndpoint
theorem of_cayley :
    ∀ d : ℕ, 3 ≤ d → ∃ o : ℕ → ℝ, o =o[atTop] (1 : ℕ → ℝ) ∧
      ∀ᶠ n : ℕ in atTop,
        (minimalDistinctDistances (ℝ^d) n : ℝ) = (n : ℝ) ^ ((2 : ℝ) / (d : ℝ) - o n) :=
  of_frame_bounds (fun m => CayleyRank.cost (m+1) 8) (CayleyRank.cost 3 4)
    (fun T _ hm => CayleyRank.positiveBounds T hm 8) CayleyRank.studyBound
end Erdos1083.DistanceEndpoint
end File_CayleyDistanceEndpoint

