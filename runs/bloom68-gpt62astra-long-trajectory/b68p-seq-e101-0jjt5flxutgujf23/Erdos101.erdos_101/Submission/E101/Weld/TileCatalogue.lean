import Submission.E101.Weld.TileAtlas
import Submission.E101.Weld.TileSubfield

/-! # Trim first, then generate one number field from the catalogue

No assumption that a basis at one root works globally. Coordinates here
are literal template coordinates, *not* coordinates in the physical plane.
Both the countable distribution trim and the field generation are at the
fixed tile side. Neither uses the union of lists in a growing crop. -/
namespace E101.Weld
open Matrix Submodule Module Finset Function Local Filter MeasureTheory
open scoped Classical Topology
noncomputable section

/-- Trimming a countable ordered-list mark at fixed side with an integrable
bill. Apply, for example, to `1 + J/s²` (or its passing-event restriction).
No condition on the mark-space topology or uniform-in-side tail estimate. -/
theorem trim_catalogue {Ω τ : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [Countable τ]
    (mark : Ω → τ) (hm : ∀ t, MeasurableSet {x | mark x = t}) {f : Ω → ℝ} (hi : Integrable f μ)
    {ε : ℝ} (he : 0 < ε) : ∃ menu : Finset τ, ∫ x in {x | mark x ∉ menu}, f x ∂μ < ε := by
  let S (s : Finset τ) := {x | mark x ∉ s}
  have meas (s : Finset τ) : MeasurableSet (S s) := by
    apply MeasurableSet.compl (s := {x | mark x ∈ s})
    have eqn : {x | mark x ∈ s} = ⋃ t ∈ s, {x | mark x = t} := by ext x; simp
    rw [eqn]; exact s.finite_toSet.measurableSet_biUnion (fun t _ => hm t)
  have cut : ⋂ s, S s = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr; intro x hx
    exact Set.mem_iInter.mp hx {mark x} (mem_singleton_self _)
  have anti : Antitone S := by
    intro a b hab x hn; change mark x ∉ a; exact fun hx => hn (Finset.mem_of_subset hab hx)
  have tend := tendsto_setIntegral_of_antitone meas anti ⟨∅,hi.integrableOn⟩
  rw [cut,setIntegral_empty] at tend
  exact (tend.eventually_lt_const he).exists

variable {K L I τ : Type*} [Field K] [Field L] {m b : ℕ}

/-- Certify a template from an actual broad whole-wire list. An injection
from its slots into that list (normally the inverse of the list numbering)
preserves multiplicities. The chart may be any common invertible map and
each column may have its own scalar. -/
theorem template_cap {W V : Type*} [AddCommGroup V] [Module K V] {U : Finset W} {x : W → V}
    (cap : Residue.HyperplaneCap K U x b) (J : Finset I) (pick : I → W) (maps : Set.MapsTo pick J U)
    (inj : Set.InjOn pick J) {q : I → V} (B : V ≃ₗ[K] V)
    (place : ∀ i ∈ J, ∃ c : K, x (pick i) = c • B (q i)) : Residue.HyperplaneCap K J q b := by
  intro f hf
  let g := f.comp B.symm.toLinearMap
  have ng : g ≠ 0 := fun h => hf (LinearMap.ext fun v => by simpa [g] using LinearMap.congr_fun h (B v))
  apply le_trans _ (cap g ng)
  apply card_le_card_of_injOn pick _ (inj.mono (filter_subset ..))
  intro i hi; obtain ⟨hj,zero⟩ := mem_filter.mp hi
  obtain ⟨c,eqn⟩ := place i hj
  exact mem_filter.mpr ⟨maps hj,by simp [g,eqn,zero]⟩

/-- Breadth descends to the field of definition, with multiplicities.
Only nonzero full minors are needed for this direction. -/
theorem cap_down (φ : K →+* L) (U : Finset I) {x : I → Vec m K} {X : I → Vec m L}
    (eqn : ∀ i ∈ U, φ ∘ x i = X i) (broad : Residue.HyperplaneCap L U X b) : Residue.HyperplaneCap K U x b := by
  intro f hf; apply (card_filter_le_iff ..).mpr
  intro S sub big; by_contra! all
  obtain ⟨a,ha,ind⟩ := basis_of_over_cap broad sub big
  let B : Mat m K := of fun j k => x (a k) j
  have col : (B.map φ).col = X ∘ a := funext fun j => eqn _ (sub (ha j))
  have unit := SubfieldTest.unit_of_map φ (U := B) (linearIndependent_cols_iff_isUnit.mp (col ▸ ind))
  have full := (linearIndependent_cols_iff_isUnit.mpr unit).span_eq_top_of_card_eq_finrank' (by simp)
  apply hf; apply LinearMap.ker_eq_top.mp; apply top_unique; rw [← full,span_le]
  rintro _ ⟨j,rfl⟩; exact all _ (ha j)

/-- One number field for the entire finite menu over an algebraic ambient
field. The same keys, slots and literal columns are certified, and *every*
characteristic-zero cap transfers. -/
theorem Catalogue.number_field [CharZero L] [Algebra.IsAlgebraic ℚ L] (C : Catalogue τ I L m) :
    ∃ K : IntermediateField ℚ L, NumberField K ∧ ∃ C' : Catalogue τ I K m,
      C'.menu = C.menu ∧ C'.slots = C.slots ∧
      (∀ t ∈ C.menu, ∀ i ∈ C.slots t, (K.val : K → L) ∘ C'.col t i = C.col t i) ∧
      ∀ n, C.Broad n → C'.Broad n := by
  let S := C.menu.biUnion fun t => (C.slots t).biUnion fun i => univ.image (C.col t i)
  let K := IntermediateField.adjoin ℚ (S : Set L)
  have : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin (S := (S : Set L))
    fun x _ => Algebra.IsIntegral.isIntegral x
  let pull (x : L) : K := if h : x ∈ K then ⟨x,h⟩ else 0
  let C' : Catalogue τ I K m := ⟨C.menu,C.slots,fun t i j => pull (C.col t i j)⟩
  have eqn (t) (ht : t ∈ C.menu) (i) (hi : i ∈ C.slots t) : (K.val : K → L) ∘ C'.col t i = C.col t i := by
    funext j; have mem : C.col t i j ∈ K := IntermediateField.subset_adjoin ℚ (S : Set L)
      (mem_biUnion.mpr ⟨t,ht,mem_biUnion.mpr ⟨i,hi,mem_image_of_mem _ (mem_univ j)⟩⟩)
    change ((pull _ : K):L) = _; simp [pull,mem]
  exact ⟨K,⟨⟩,C',rfl,rfl,eqn,fun _ h t ht => cap_down K.val.toRingHom _ (eqn t ht) (h t ht)⟩

end
end E101.Weld
