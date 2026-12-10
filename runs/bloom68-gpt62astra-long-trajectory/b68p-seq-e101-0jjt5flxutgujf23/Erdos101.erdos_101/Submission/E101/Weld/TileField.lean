import Submission.E101.Weld.TileCatalogue
import Submission.E101.Weld.TileEndpoint

/-! # Direct entry from a broad algebraic-field menu and its placements

`C.descend` is selected once from the menu in `L = k₀`. Its field, descended
templates and exceptional set have **no crop arguments**. When a crop is
supplied later, transport only the template entries. No root chart over the
smaller field is assumed. -/
namespace E101.Weld
open Matrix Finset Local Function
open scoped Classical NumberField
noncomputable section
variable {L I τ W P : Type*} [Field L] [CharZero L] {m : ℕ}

structure Descent (C : Catalogue τ I L m) where
  K : IntermediateField ℚ L
  nf : NumberField K
  cat : Catalogue τ I K m
  keys : cat.menu = C.menu
  indices : cat.slots = C.slots
  literal : ∀ t ∈ C.menu, ∀ i ∈ C.slots t, (K.val : K → L) ∘ cat.col t i = C.col t i
  broad : ∀ n, C.Broad n → cat.Broad n

instance {C : Catalogue τ I L m} (F : Descent C) : NumberField F.K := F.nf

def Catalogue.descend [Algebra.IsAlgebraic ℚ L] (C : Catalogue τ I L m) : Descent C := by
  apply Classical.choice
  obtain ⟨K,nf,T,keys,indices,lit,broad⟩ := C.number_field
  exact ⟨⟨K,nf,T,keys,indices,lit,broad⟩⟩

variable {C : Catalogue τ I L m} (F : Descent C) {D : Patch W P} {A η loss : ℝ}
  {s r N e b d R : ℕ} {G : Tile → Bool} {o : Tile}

def Descent.atlas (J : Atlas D A s G C (RingHom.id L)) : Atlas D A s G F.cat F.K.val.toRingHom where
  key := J.key
  num := J.num
  member u hu := F.keys ▸ J.member u hu
  maps u hu := F.indices ▸ J.maps u hu
  inj := J.inj
  changeTo := J.changeTo
  refl := J.refl
  read := J.read
  nonzero := J.nonzero
  placed w hw u hu i hi := by
    have eqn := F.literal _ (J.member u hu) _ (J.maps u hu hi)
    obtain ⟨a,ha,h⟩ := J.placed w hw u hu i hi
    exact ⟨a,ha,by change J.read w i = a • (J.changeTo w u : Mat m L).mulVec ((F.K.val : F.K → L) ∘ F.cat.col _ _); rw [eqn]; exact h⟩

/-- From the **ambient algebraic-field** template placement. Set `F :=
C.descend` before growing the crop. All seed transitions here refer to the
original ambient matrices. `M` belongs to the one fixed number field, and
the unit-matrix certificate works simultaneously off its one fixed `S`. -/
theorem Descent.crop [NeZero m] (J : Atlas D A s G C (RingHom.id L)) (H : D.Run A s G r N e d R η)
    (broad : C.Broad b) (cost : m*b ≤ e) (ht : loss < 1) (paid : D.Paid s G o R d η loss) :
    ∃ Z : Finset Tile, ∃ w ∈ Z, Z ⊆ square o R ∧ (1-loss)*(square o R).card ≤ Z.card ∧
      r * Z.card ≤ (Z.biUnion (D.rows s)).card ∧ ∀ z ∈ Z, G z = true ∧
      ∃ M : (Mat m F.K)ˣ, (∃ c : L, c ≠ 0 ∧ (J.changeTo w z : Mat m L) = c • (M:Mat m F.K).map F.K.val) ∧
        ∀ p ∉ F.cat.exceptions, Match (p.valuation F.K) (M:Mat m F.K) := by
  obtain ⟨Z,w,hw,sub,pop,rows,all⟩ := finite_weld (F.atlas J) H (F.broad _ broad) cost ht paid
  refine ⟨Z,w,hw,sub,pop,rows,fun z hz => ?_⟩
  obtain ⟨g,lift,places⟩ := all z hz
  exact ⟨g,(F.atlas J).relative w z,lift,places⟩

end
end E101.Weld
