import Submission.HigherSphereSetup
import Submission.PhysicalCloudInputs
import Submission.PhysicalClipInputs

/-! # The projected-rank profile on unit spheres in intrinsic dimension ≥ 4

Use the actual unscaled split secants of the accepted equal-chord pairs and the two
endpoint marginals on the retained directed edge set. At these dimensions the angular
clip costs at most all sites, so its cover has no exceptional motion. -/

namespace Erdos1083.HigherSphereProfile
open SphericalCoordinates HouseholderRows HouseholderScale HigherSphereSetup PhysicalRows
open Filter Finset
open scoped Matrix BigOperators

variable {k K : Type} [Field k] [Field K] [Algebra k K] {m : ℕ}
abbrev Space (m : ℕ) := E ((m+1)+1)
variable {Q : Finset (Space m)} {S : Finset (Label (Space m))} {R : Frame (m+1)} {D : ℕ}

/-- The ambient physical difference test, before choosing an orientation matrix. -/
theorem eqd (ρ : ℝ →+* k) (hu : UnitCloud Q) (hg : Good R Q) {p z : Label (Space m)}
    (hp : p ∈ Q ×ˢ Q) (hz : z ∈ Q ×ˢ Q) (he : dist p.1 z.1 = dist p.2 z.2) :
    CloudCharge.EqDist (ρ ∘ (affine R p).1) (ρ ∘ (affine R p).2) (ρ ∘ (affine R z).1) (ρ ∘ (affine R z).2) := by
  have h := sub_eq_zero.mp ((chord_iff_null hu hg hp hz).mp he)
  simp only [Prod.fst_sub, Prod.snd_sub, B_apply, Pi.sub_apply] at h
  simpa only [map_sum, map_mul, map_sub, Function.comp_apply, sq, CloudCharge.EqDist] using congrArg ρ h

/-- All four actual physical charges on one chart; unlike the dimension-three case this
uses no partial-motion energy or exceptional predicates. -/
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

/-- The profile has no physical hypothesis other than the spherical induction hypothesis.
Only the common orientation theorem for the fixed label type is used algebraically. -/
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

/-- The corresponding inductive cap in the exact type of the simultaneous dimension induction. -/
theorem cap [Infinite K] {fee : ℕ} {M : Matrix (Fin (m+1)) (Fin (m+1)) K}
    (hm : 3 ≤ m) (ih : ∀ j, 2 ≤ j → j < m+1 → DimensionCap.Spherical j) (ρ : ℝ →+* k)
    (law : Projector (Label (Space m)) k m 8 fee M) : DimensionCap.Spherical (m+1) :=
  spherical_of_profile (profile hm ih ρ law)

end Erdos1083.HigherSphereProfile
