import Submission.Proof.PhysicalSeedCoordinates
import Submission.Proof.StaticPayoff

/-! Select the robust AB parent at ambient density, then run the ordinary
amplifier at its own minimum-degree floor. The exceptional set is a function
of that parent only; its admissibility threshold does not involve depth. -/
namespace Audit104.PhysicalSeed
noncomputable section
open Finset HeightCalibrate Physical Reading SeedAmplify
open scoped Classical

abbrev Parent {U : MesoPack.Table} (A : Slotted U) (B : ℕ) := Active A.slots univ B
variable {U : MesoPack.Table} {A : Slotted U} {B : ℕ} (P : Parent A B)

/-- The postcondition on the selected parent, before making even the seed
cut. The type-0 interface includes every field produced by MatchedSlice. -/
def Robust := ∀ X : Finset ℂ, X.card ≤ exceptionCap B U.pins.card →
  ∀ (F : Type) [Field F] [Algebra ℂ F] [Algebra (RatFunc ℂ) F] [IsScalarTower ℂ (RatFunc ℂ) F] [FunctionField ℂ F]
    (G : Reading ℂ U.sites F), G.Good A.slots (P.P.C X) → Anchored G A.slots (P.P.C X) → Moving G (P.P.C X) →
    Nonempty (Calibrated B A.slots (P.P.C X) G)

theorem robust_first (ε : ℝ) (hε : 0 < ε) : ∃ B > 0, ∃ N : ℕ, ∀ U : MesoPack.Table, ∀ A : Slotted U,
    N ≤ U.pins.card → ε*(U.pins.card:ℝ)^2 ≤ U.sites.card → ∃ P : Parent A B, Robust P :=
  calibrated_restriction StaticPayoff.ordinary_sparse ε hε

abbrev parentTable := restrictSites P.P.A
def densityOf (B : ℕ) : ℝ := (block B : ℝ)⁻¹
def lost := exceptional MateGate.menu (parentTable P) (densityOf B)
abbrev remaining := P.P.C (lost P)
abbrev survivingTable := restrictSites (remaining P)

theorem block_pos (hB : 0 < B) : 0 < block B := by dsimp [block,amp]; positivity

theorem densityOf_pos (hB : 0 < B) : 0 < densityOf B := inv_pos.mpr (Nat.cast_pos.mpr (block_pos hB))

theorem parent_subset : (parentTable P).pins ⊆ U.pins := U.used_subset (by intro z h; obtain ⟨e,_,rfl⟩ := mem_image.mp h; exact e.property)

theorem parent_size : U.pins.card ≤ block B*(parentTable P).pins.card := by
  have am := P.P.mass; have dp := P.scale.initial; have tp := P.scale.pos
  have dd : 0 < P.scale.d*P.scale.d := Nat.mul_pos (by omega) (by omega)
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < P.P.A.card by omega)
  have he' : (e:ℂ) ∈ (parentTable P).sites := mem_image_of_mem _ he
  have p := (parentTable P).pin_mem _ he' 0
  exact (parent_minimum A P p).trans (Nat.mul_le_mul_left _ (((parentTable P).degree_le p).trans (Nat.sub_le ..)))

theorem parent_dense (hB : 0 < B) : Dense (parentTable P) (densityOf B) := by
  intro p hp; rw [densityOf,← div_eq_inv_mul]
  apply (div_le_iff₀ (Nat.cast_pos.mpr (block_pos hB))).mpr
  have h := (card_le_card (parent_subset P)).trans (parent_minimum A P hp)
  rw [mul_comm] at h; exact_mod_cast h

/-- Uniform little-oh also when priced in the ambient pin count. -/
theorem negligible (hB : 0 < B) (η : ℝ) (pos : 0 < η) : ∃ N : ℕ, ∀ {U : MesoPack.Table} {A : Slotted U}
    (P : Parent A B), N ≤ U.pins.card → ((lost P).card : ℝ) ≤ η * U.pins.card := by
  obtain ⟨n,hn⟩ := (StaticPayoff.rational_core _ (densityOf_pos hB)).1 η pos
  refine ⟨block B*n,?_⟩; intro U A P large
  have np := Nat.le_of_mul_le_mul_left (large.trans (parent_size P)) (block_pos hB)
  exact (hn _ np (parent_dense P hB)).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card (parent_subset P))) pos.le)

theorem admissible (hB : 0 < B) : ∃ N : ℕ, ∀ {U : MesoPack.Table} {A : Slotted U} (P : Parent A B),
    N ≤ U.pins.card → (lost P).card ≤ exceptionCap B U.pins.card := by
  obtain ⟨N,h⟩ := negligible hB _ (densityOf_pos hB)
  refine ⟨N,?_⟩; intro U A P large
  have small := h P large; rw [densityOf,← div_eq_inv_mul] at small
  apply (Nat.le_div_iff_mul_le (block_pos hB)).mpr
  exact_mod_cast (le_div_iff₀ (Nat.cast_pos.mpr (block_pos hB))).mp small

private theorem reserve_cut {I E : Type*} {T : Slots I E} {S : Finset E} (Q : Active T S B) {X : Finset I}
    (small : X.card ≤ exceptionCap B T.pins.card) : T.pins.card^2 ≤ rangeDen B*(Q.P.C X).card := by
  let C := Q.P.C X; let n := T.pins.card
  have cut := T.clean_loss Q.P.A X
  have eq := card_sdiff_add_card_eq_card (filter_subset .. : C ⊆ Q.P.A)
  change (Q.P.A \ C).card ≤ 3*X.card*n at cut
  change (Q.P.A \ C).card + C.card = Q.P.A.card at eq
  have bill := Nat.mul_le_mul_right n (Nat.mul_le_mul_left 3 small)
  exact Q.scale.reserve Q.P.A.card C.card Q.P.mass (by dsimp only [n] at *; omega)

theorem cut_mass {X : Finset ℂ} (hx : X.card ≤ exceptionCap B U.pins.card) :
    U.pins.card^2 ≤ rangeDen B*(P.P.C X).card := by
  simpa using reserve_cut P (X := X) (by simpa using hx)

theorem two_sites {X : Finset ℂ} (hx : X.card ≤ exceptionCap B U.pins.card) : 1 < (P.P.C X).card := by
  have large : 64*rangeDen B ≤ U.pins.card := by simpa using P.scale.large
  have pos := P.scale.rangePos; have mass := cut_mass P hx
  by_contra! no
  have small := mass.trans ((Nat.mul_le_mul_left (rangeDen B) no).trans_eq (Nat.mul_one _))
  have n := Nat.le_self_pow (by decide : 2 ≠ 0) U.pins.card
  omega

theorem surviving_pins {X : Finset ℂ} (hx : X.card ≤ exceptionCap B U.pins.card) :
    used A.slots (P.P.C X) = (parentTable P).pins \ X := by
  rw [survivor_eq P X (by simpa using hx),restrict_pins A]

/-- Identical induced marks in the two APIs, not merely a degree inequality. -/
theorem cut_sites (X : Finset ℂ) : (cut (parentTable P) ((parentTable P).pins \ X)).sites =
    (restrictSites (P.P.C X)).sites := by
  ext h; constructor
  · intro hh; obtain ⟨hz,hk⟩ := mem_filter.mp hh
    obtain ⟨e,he,rfl⟩ := mem_image.mp (show h ∈ P.P.A.image Subtype.val from hz)
    have safe (j : Fin 3) : U.w e j ∉ X := (mem_sdiff.mp (hk (mem_image_of_mem _ (mem_univ j)))).2
    exact mem_image_of_mem Subtype.val (show e ∈ P.P.C X from mem_filter.mpr ⟨he,safe 2,safe 0,safe 1⟩)
  · intro hh; obtain ⟨e,he,rfl⟩ := mem_image.mp (show h ∈ (P.P.C X).image Subtype.val from hh)
    obtain ⟨ea,hp,hq,hr⟩ := mem_filter.mp he
    have es : (e:ℂ) ∈ (parentTable P).sites := mem_image_of_mem _ ea
    apply mem_filter.mpr ⟨es,?_⟩; intro p pm
    obtain ⟨j,_,rfl⟩ := mem_image.mp pm
    exact mem_sdiff.mpr ⟨(parentTable P).pin_mem _ es j,by fin_cases j <;> first | exact hq | exact hr | exact hp⟩

/-- Uniform budgets independent of the particular table. The only certificates
retained are on the actual surviving parent, at depth `2*(r-1)`. -/
theorem seed_budget (hB : 0 < B) (r : ℕ) (hr : 0 < r) : ∃ price ≥ (0:ℝ), ∀ {U : MesoPack.Table} {A : Slotted U}
    (P : Parent A B), (lost P).card ≤ exceptionCap B U.pins.card →
    ∃ S ⊆ used A.slots (remaining P), (arity S:ℝ) ≤ price*(U.pins.card:ℝ)^((r:ℝ)⁻¹) ∧
      ∀ p ∈ used A.slots (remaining P), Built MateGate.menu (survivingTable P) S (2*(r-1)) p := by
  obtain ⟨price,nonneg,_,_,run⟩ := (StaticPayoff.rational_core _ (densityOf_pos hB)).2 r hr
  refine ⟨2*price,by positivity,?_⟩; intro U A P admitted
  obtain ⟨S,hS,nS,built⟩ := run _ (parent_dense P hB)
  have eq := surviving_pins P admitted
  refine ⟨S,eq ▸ hS,?_,?_⟩
  · have powle := Real.rpow_le_rpow (by positivity : (0:ℝ) ≤ (parentTable P).pins.card)
      (Nat.cast_le.mpr (card_le_card (parent_subset P))) (by positivity : 0 ≤ (r:ℝ)⁻¹)
    have c := nS.trans (mul_le_mul_of_nonneg_left powle nonneg)
    rw [arity_eq]; push_cast; linarith only [c]
  · intro p hp; have bp := (built p (eq ▸ hp)).1
    have pins : (parentTable P).pins \ lost P = (survivingTable P).pins :=
      eq.symm.trans (restrict_pins A (remaining P)).symm
    exact bp.lift ⟨pins.subset,(cut_sites P _).subset,rfl⟩ Subset.rfl

end
end Audit104.PhysicalSeed
