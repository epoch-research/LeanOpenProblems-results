import Submission.Proof.BillWallsField
import Submission.Proof.HeightCalibrate

/-! # Pay the actual retained-table calibration costs
The `keep` keys are a subtype of the old sites. Its pool is trimmed, but
neither scale selection nor the final quadratic lower bound has to be
renormalized by the trimmed width. -/
namespace BillWalls
noncomputable section
open Audit104 Audit104.FollowForce Audit104.FollowLocal Audit104.SpanWall HeightCalibrate HeightCalibrate.Reading Finset Module
open scoped Classical
universe u i j t

def keepRate (B : ℕ) : ℝ := (4*(quantDen B:ℝ))⁻¹

theorem keepRate_pos {B : ℕ} (hB : 0 < B) : 0 < keepRate B := by
  unfold keepRate quantDen amp; positivity

theorem cap_pos (B : ℕ) : 0 < (heightCost B:ℝ) := by
  unfold heightCost passCost level anchorCost factor; positivity

variable {F : Type u} {I : Type i} {E : Type j} [Field F] [Algebra ℂ F] [Algebra (RatFunc ℂ) F]
  [IsScalarTower ℂ (RatFunc ℂ) F] [FunctionField ℂ F] {B : ℕ} {T : Slots I E} {A : Finset E} {R : Reading I E F}
  (O : Calibrated B T A R) (g : R.Good T A)

private theorem used_pins (T : Slots I E) (Y : Finset E) : used T Y ⊆ T.pins := by
  apply union_subset (union_subset _ _) _
  exacts [image_subset_iff.mpr (fun e _ ↦ T.own_mem e),image_subset_iff.mpr (fun e _ ↦ (T.end_mem e).1),
    image_subset_iff.mpr (fun e _ ↦ (T.end_mem e).2)]

omit [Algebra (RatFunc ℂ) F] [IsScalarTower ℂ (RatFunc ℂ) F] [FunctionField ℂ F] in
/-- One-place OP on the active parent restricts to any sublist, with the
*same* physical pin set in the OP test. No monotonicity of `f` is required. -/
theorem op_restrict {f : ℕ → ℝ} {U : Finset E} (sub : U ⊆ A) (mix : g.frame.UniformMixed ℂ f) :
    (g.mono sub).frame.UniformMixed ℂ f := by
  intro v pins within
  have pool : used T U ⊆ used T A :=
    union_subset_union (union_subset_union (image_mono _ sub) (image_mono _ sub)) (image_mono _ sub)
  apply le_trans _ (mix v pins (within.trans pool))
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun e : U ↦ (⟨e.val,sub e.property⟩ : A))
  · intro e he; exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he).2⟩
  · intro e _ d _ eq; exact Subtype.ext (congrArg (fun a : A ↦ a.val) eq)

theorem width : (O.frame g).n ≤ T.pins.card := card_le_card (used_pins T O.keep)

theorem retained_mass (hB : 0 < B) : keepRate B*(T.pins.card:ℝ)^2 ≤ O.keep.card := by
  have hp : 0 < 4*(quantDen B:ℝ) := inv_pos.mp (keepRate_pos hB)
  rw [keepRate,← div_eq_inv_mul]; apply (div_le_iff₀ hp).mpr
  have h : (T.pins.card:ℝ)^2 ≤ 4*(quantDen B:ℝ)*O.keep.card := by exact_mod_cast O.mass
  linarith only [h]

/-- AB is `q,r`, not FollowForce's `p,q`. It is the **AC** floor in
`O.floors` (with its endpoints reversed) that supplies `Calibration.least`. -/
theorem retained_calibration (hB : 0 < B) : (O.frame g).Calibration ℂ (keepRate B) (heightCost B) O.J := by
  refine ⟨keepRate_pos hB,cap_pos B,O.positive,?_,?_,O.frame_caps g⟩
  · rw [Fintype.card_coe]; apply le_trans _ (retained_mass O hB); gcongr; exacts [(keepRate_pos hB).le,width O g]
  · intro e; have h := (O.floors e e.property).2.1
    change O.J ≤ (Height.height ℂ (HeightCalibrate.D (R.pin (T.q e)) (R.pin (T.p e))):ℝ) at h
    rwa [D_symm] at h

/-- Fixed constants on the retained branch. `B` came from the active parent;
no input here identifies its original density with `keepRate B`. -/
structure AtDensity (B : ℕ) (f : ℕ → ℝ) (P : Prices) (N : ℕ) : Prop where
  cap_eq : P.C = heightCost B
  mass_eq : P.η = keepRate B
  run : Initializes.{u,i,j} P N (keepRate B) f

theorem retained_setup : ∃ Q : ℕ, 0 < Q ∧ ∀ {B : ℕ}, 0 < B → ∀ {f : ℕ → ℝ}, Tail f →
    ∃ (P : Prices) (N : ℕ), P.a = rate (keepRate B) Q ∧
      (∀ m ≥ P.L, f m ≤ (P.a/(20*P.C))^2*(m:ℝ)^2) ∧ AtDensity.{u,i,j} B f P N := by
  obtain ⟨Q,hQ,run⟩ := setup.{u,i,j}
  refine ⟨Q,hQ,?_⟩; intro B hB f tail
  obtain ⟨P,N,ha,hC,hm,ht,h⟩ := run (keepRate_pos hB) (keepRate_pos hB) (cap_pos B) tail
  exact ⟨P,N,ha,ht,hC,hm,h⟩

namespace AtDensity
variable {P : Prices} {N : ℕ} {f : ℕ → ℝ} (s : AtDensity.{u,i,j} B f P N)
include s

/-- Starts on `Calibrated.frame`, not an abstract layer table. -/
theorem prepare (hB : 0 < B) (hn : N ≤ T.pins.card) (mix : (O.frame g).UniformMixed ℂ f) :
    ∃ r ax G, Core P (O.frame g) T.pins.card O.J r ax G := by
  let : CharZero F := charZero_of_injective_ringHom (algebraMap ℂ F).injective
  let good := g.mono O.keep_sub
  apply s.run (O.frame g) (MinorExtract.of_reading good) hn (width O g) _ (MinorExtract.matched_reading good) _ mix
  · rw [s.mass_eq,Fintype.card_coe]; exact retained_mass O hB
  · rw [s.cap_eq]; exact retained_calibration O g hB

/-- For all eligible scales in `[P.start,n]` at once; `r,ax,G` do not
vary with the scale, seed envelope or interpolating basis. The site list `S`
is literally a restriction of the calibrated `keep` keys. -/
theorem field_walls (hB : 0 < B) (hn : N ≤ T.pins.card) (mix : (O.frame g).UniformMixed ℂ f) :
    ∃ (r : Hub) (ax : Axis) (G : Finset O.keep), ∀ {k : ℕ}, P.start ≤ k → k ≤ T.pins.card →
      ∀ {ι : Type t} [Fintype ι] (b : Basis ι (RatFunc ℂ) F), ((basisDiv b).degree:ℝ) ≤ P.seedCoeff*k.sqrt*O.J →
      ∃ S ⊆ G, P.captured*(T.pins.card:ℝ)^2 ≤ S.card ∧
        Carries ((O.frame g).nominate r).T S (8*k.sqrt) (ordinate (O.frame g) ax) (velocity (O.frame g) ax) := by
  obtain ⟨r,ax,G,c⟩ := s.prepare O g hB hn mix
  exact ⟨r,ax,G,fun hk kn _ _ b ↦ c.envelope_walls b (mem_L_basisDiv b) hk kn⟩

end AtDensity
end
end BillWalls
