import Submission.E101.Additive.PacketBound
import Submission.E101.Additive.PacketTangent
import Mathlib.LinearAlgebra.Projectivization.Collinear

/-! # Terminal projective metric-lift obstruction

`terminal_projective` speaks about **sets of actual projective points**:
the cap counts distinct rays, not slots or names, and rows impose only
projective dependence of the named witnesses. Independent rescalings of
representatives are allowed in the metric test. Separation in the lift is
*derived* by openness at the finite physical crop.
-/
noncomputable section
namespace E101.Terminal.Packet
open Pivot Pivot.Role Finset Filter Topology Projectivization
open scoped Classical LinearAlgebra.Projectivization

abbrev Rays (N : Role → Type*) := (r : Role) → N r → ℙ ℝ Vec

/-- Equivalently, the physical names are nonzero and injective as rays. -/
structure Separated {ι : Type*} (X : ι → Vec) : Prop where
  nz : ∀ i, X i ≠ 0
  pair : ∀ ⦃i j⦄, i ≠ j → LinearIndependent ℝ ![X i,X j]

theorem separated_iff {ι : Type*} {X : ι → Vec} : Separated X ↔
    ∃ nz : ∀ i, X i ≠ 0, Function.Injective (fun i => Projectivization.mk ℝ (X i) (nz i)) := by
  constructor
  · intro h; refine ⟨h.nz,?_⟩; intro i j e; by_contra ne
    obtain ⟨a,ha⟩ := (mk_eq_mk_iff' ℝ _ _ _ _).mp e.symm
    exact (LinearIndependent.pair_iff' (h.nz i)).mp (h.pair ne) a ha
  · rintro ⟨nz,inj⟩; refine ⟨nz,fun {i j} neq => (LinearIndependent.pair_iff' (nz i)).mpr ?_⟩
    intro a ha; exact neq (inj ((mk_eq_mk_iff' ℝ _ _ _ _).mpr ⟨a,ha⟩).symm)

private theorem separated_near {N : Role → Type*} [∀ r, Fintype (N r)] {T : Drawing N}
    (s : ∀ r, Separated (T r)) : ∀ᶠ Y in 𝓝 T, ∀ r, Separated (Y r) := by
  apply eventually_all.mpr; intro r
  have nz : ∀ᶠ Y in 𝓝 T, ∀ i, Y r i ≠ 0 := eventually_all.mpr fun i =>
    ((continuous_apply i).comp (continuous_apply r)).continuousAt.eventually_ne ((s r).nz i)
  have ap : ∀ᶠ Y in 𝓝 T, ∀ i j : N r, i ≠ j → LinearIndependent ℝ ![Y r i,Y r j] := by
    apply eventually_all.mpr; intro i; apply eventually_all.mpr; intro j
    by_cases eqn : i=j
    · exact Eventually.of_forall fun _ ne => False.elim (ne eqn)
    let pair (Y : Drawing N) := ![Y r i,Y r j]
    have ct : Continuous pair := by
      apply continuous_pi; intro k; fin_cases k
      · exact (continuous_apply i).comp (continuous_apply r)
      · exact (continuous_apply j).comp (continuous_apply r)
    exact ((ct.tendsto T).eventually ((s r).pair eqn).eventually).mono fun _ h _ => h
  filter_upwards [nz,ap] with Y hn hp; exact ⟨hn,fun {i j} ne => hp i j ne⟩

/-- The cap on all finite collinear *subsets of the image*. In particular
it is not an assertion about the affine scalar levels of any physical chart. -/
def FourRays {ι : Type*} (Q : ι → ℙ ℝ Vec) : Prop := ∀ A : Finset (ℙ ℝ Vec),
  (A : Set _) ⊆ Set.range Q → Projectivization.IsCollinear (A : Set (ℙ ℝ Vec)) → A.card ≤ 4

private theorem cap_of_rays {ι : Type*} [Fintype ι] {Y : ι → Vec} (s : Separated Y) {Q : ι → ℙ ℝ Vec}
    (eqn : ∀ i, Projectivization.mk ℝ (Y i) (s.nz i) = Q i) (cap : FourRays Q) : BankCap Y := by
  obtain ⟨_,inj⟩ := separated_iff.mp s
  have iq : Function.Injective Q := fun i j h => inj ((eqn i).trans (h.trans (eqn j).symm))
  refine ⟨s.nz,?_,?_⟩
  · rintro n m ⟨a,_,h⟩; exact inj ((mk_eq_mk_iff' ℝ _ _ _ _).mpr ⟨a,h⟩).symm
  · intro x d
    let U := univ.filter fun i => Y i ∈ plane x d
    change U.card ≤ 4
    rw [← card_image_of_injective U iq]
    apply cap (U.image Q) (fun v h => (mem_image.mp h).imp fun _ hi => hi.2)
    refine ⟨(plane x d).projectivization,?_,?_,?_⟩
    · rw [Subspace.submodule.apply_symm_apply]; infer_instance
    · rw [Subspace.submodule.apply_symm_apply]; exact finrank_range_le_card ![x,d]
    · intro v hv; obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
      rw [← eqn]; exact ((plane x d).mk_mem_projectivization_iff (s.nz i)).mpr (mem_filter.mp hi).2

variable {N : Role → Type*} [∀ r, Fintype (N r)] {z : ℝ} {k n : ℕ}

/-- Simultaneously realize the two triples by their original names. No
output of the redraw is postulated to have its physical value or ratio. -/
def RayRealizes (T : Named N z k n) (Q : Rays N) : Prop := ∀ w ∈ T.pairs, ∀ b,
  Projectivization.Dependent ![Q A w.1,Q B w.2,Q (out b) (rowName T w (out b))]

/-- Each actual ray has some representative within `ε` of its private
physical representative. Different names can use unrelated scales. -/
def RayClose {N : Role → Type*} (ε : ℝ) (T : Drawing N) (Q : Rays N) : Prop := ∀ r n,
  ∃ (v : Vec) (hv : v ≠ 0), Projectivization.mk ℝ v hv = Q r n ∧ dist v (T r n) < ε

private theorem realizes_of_rays {T : Named N z k n} {Y : Drawing N} (nz : ∀ r i, Y r i ≠ 0) {Q : Rays N}
    (eqn : ∀ r i, Projectivization.mk ℝ (Y r i) (nz r i) = Q r i) (h : RayRealizes T Q) : Realizes T Y := by
  intro w hw b independent
  let v := ![Y A w.1,Y B w.2,Y (out b) (rowName T w (out b))]
  have hn (i) : v i ≠ 0 := by fin_cases i <;> apply nz
  apply (dependent_iff_not_independent.mp (h w hw b))
  convert! Independent.mk v hn independent using 1
  funext i; fin_cases i <;> exact (eqn _ _).symm

/-- **Calibrated terminal theorem.** For each fixed real `z ≠ 0,1` and
reciprocal density `k`, every sufficiently large four-role `Sampler.Names`
with distinct physical name rays has a positive simultaneous projective
exclusion radius. Cap four on A,B,C suffices. The crop size bound precedes
the names; the radius is allowed to depend on the entire crop. -/
theorem terminal_projective {z : ℝ} (hz : z ≠ 0) (h1 : z ≠ 1) {k : ℕ} (hk : 0 < k) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (N : Role → Type*) [∀ r, Fintype (N r)] (T : Named N z k n),
      (∀ r, Separated (source T r)) → ∃ ε : ℝ, 0 < ε ∧ ∀ Q : Rays N, RayClose ε (source T) Q →
        RayRealizes T Q → (∀ b, FourRays (Q (role b))) → False := by
  obtain ⟨n₀,ban⟩ := terminal_bound hz h1 hk
  refine ⟨n₀,?_⟩; intro n large N inst T sep
  have inj (r) : Function.Injective (source T r) := by
    obtain ⟨_,inj⟩ := separated_iff.mp (sep r)
    intro i j h; exact inj ((mk_eq_mk_iff' ℝ _ _ _ _).mpr ⟨1,by rw [one_smul,h]⟩)
  obtain ⟨ε,pos,near⟩ := Metric.eventually_nhds_iff.mp ((ban n large N T inj).and (separated_near sep))
  refine ⟨ε,pos,?_⟩; intro Q close rows cap
  choose Y nz eqn small using close
  obtain ⟨deny,separated⟩ := near (y := Y) ((dist_pi_lt_iff pos).mpr fun r => (dist_pi_lt_iff pos).mpr (small r))
  exact deny (realizes_of_rays nz eqn rows) (fun b => cap_of_rays (separated _) (eqn _) (cap b))

/-- The quantifier order for arbitrarily accurate simultaneous lifts, with
no lower bound on their conditioning and no precision uniform in `n`. -/
theorem liftable_bound {z : ℝ} (hz : z ≠ 0) (h1 : z ≠ 1) {k : ℕ} (hk : 0 < k) :
    ∃ n₀ : ℕ, ∀ n, ∀ (N : Role → Type*) [∀ r, Fintype (N r)] (T : Named N z k n),
      (∀ r, Separated (source T r)) →
      (∀ ε : ℝ, 0 < ε → ∃ Q : Rays N, RayClose ε (source T) Q ∧ RayRealizes T Q ∧
        ∀ b, FourRays (Q (role b))) → n < n₀ := by
  obtain ⟨n₀,threshold⟩ := terminal_projective hz h1 hk
  refine ⟨n₀,?_⟩; intro n N inst T sep lift
  by_contra! large
  obtain ⟨ε,pos,exclude⟩ := threshold n large N T sep
  obtain ⟨Q,close,rows,cap⟩ := lift ε pos
  exact exclude Q close rows cap

end E101.Terminal.Packet
