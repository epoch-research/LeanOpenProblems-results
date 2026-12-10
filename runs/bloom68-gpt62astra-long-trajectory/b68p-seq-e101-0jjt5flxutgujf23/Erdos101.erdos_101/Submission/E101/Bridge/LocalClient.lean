import Submission.E101.Bridge.LocalCover
import Submission.E101.Weld.ArithmeticAtlas

/-! # Reading the local data in the downstream interfaces

The first catalogue can be descended before fixing a radius. Central
arity, slice tests and interpolation below concern the actual named rays,
not an independent labeling of a finite configuration. -/
namespace E101.Bridge.Local
open Camera Process Weld Weld.Arithmetic MeasureTheory Filter Finset Stationary
open scoped Classical ENNReal
noncomputable section

/-- Local evidence for `Catalogue.descend` at the concrete public field;
no global algebra or field instance is installed. -/
theorem algebraic_k₀ : Algebra.IsAlgebraic ℚ Periods.k₀ :=
  ⟨fun x => (isAlgebraic_algebraMap_iff (R := ℚ) (A := ℝ) (S := Periods.k₀) (algebraMap Periods.k₀ ℝ).injective).mp (Periods.mem_k₀.mp x.property)⟩

theorem measurable_wires (A : ℝ) (s : ℕ) (u : Weld.Tile) : Measurable (wires A s u) :=
  measurable_collect fun i => (measurable_isRep i).and (measurableSet_le
    (((Code.measurable_off i).add ((Code.measurable_vel i).mul_const _)).sub_const _).abs measurable_const).mem

variable {Ω : Type} [MeasurableSpace Ω] [AddAction Cell Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {gap : ℝ} {X : Ω → Code} {m : ℕ} {k : Subfield ℝ} [Countable k] {L : Law k μ gap X m}
  {A a B ε β : ℝ} {s : ℕ} {z : Ω} {d : Data L A a B ε β s}
  {P : Patch Flag Cell} {H : Finset Weld.Tile}

namespace Data

abbrev descent (d : Data L A a B ε β s) [Algebra.IsAlgebraic ℚ k] : Descent d.cat := d.cat.descend

def k₀Descent {L₀ : Law Periods.k₀ μ gap X m} (d₀ : Data L₀ A a B ε β s) : Descent d₀.cat := by
  let _ := algebraic_k₀; exact d₀.descent

theorem measurable_frame (d : Data L A a B ε β s) (u : Weld.Tile) :
    @Measurable _ _ _ ⊤ (fun z => d.frame z u) := by
  let _ : MeasurableSpace (GLab k m) := ⊤
  exact (measurable_from_top (f := fun T : GLab k m => T⁻¹)).comp (L.measurable_lift (corner s u))

/-- Multiplicity-aware slice bound in the *old root's* actual coordinates,
including for an adaptively chosen proper slice. -/
theorem At.root_cap (hz : d.At z) {u : Weld.Tile} (good : d.G z u = true) :
    Residue.HyperplaneCap k (wires A s u (X z)) (L.view z).q d.b := by
  intro f hf; let T := glEquiv (d.frame z u); let g := f.comp T.toLinearMap
  have ng : g ≠ 0 := fun eqn => hf (LinearMap.ext fun v => by simpa [g] using LinearMap.congr_fun eqn (T.symm v))
  apply le_trans _ (d.broad _ (d.member_at good) g ng)
  have sub : Set.InjOn (d.num z u) ↑(@Finset.filter Flag (fun i => f ((L.view z).q i) = 0) (fun _ => Classical.propDecidable _) (wires A s u (X z))) :=
    (hz.slots u).injOn.mono fun _ h => ((@Finset.mem_filter Flag _ (fun _ => Classical.propDecidable _) _ _).mp h).1
  apply card_le_card_of_injOn (d.num z u) _ sub
  intro i hi
  obtain ⟨mem,zero⟩ := (@Finset.mem_filter Flag (fun i => f ((L.view z).q i) = 0) (fun _ => Classical.propDecidable _) _ i).mp hi
  obtain ⟨c,nz,place⟩ := hz.placed u i mem
  change (L.view z).q i = c • T (entry (d.key z u) (d.num z u i)) at place
  rw [place,map_smul,smul_eq_mul] at zero
  exact (@Finset.mem_filter ℕ _ (fun _ => Classical.propDecidable _) _ _).mpr ⟨(hz.slots u).mapsTo mem,(mul_eq_zero.mp zero).resolve_left nz⟩

/-- The four marked row names and their two actual interpolations in a
single target. Applies in particular to `U = Arithmetic.keptRows ...`. -/
theorem At.marked (hz : d.At z) (C : Complete (X z) gap A s H P) (w : Weld.Tile) {U : Finset Cell}
    (live : ∀ p ∈ U, (X z).live p = true) : Marked P ((hz.atlas C).read w) U := by
  let T := glEquiv (L.lift (corner s w) z)
  intro p hp; have hl := live p hp
  have read (j : Role) : (hz.atlas C).read w (P.slot p j) = T ((L.view z).q (p,j)) := by
    rw [hz.atlas_read,C.slot,← hz.geom.named (hz.valid.nameLaw.same_repOf (i := (p,j)) hl)]; rfl
  simp only [read]
  constructor
  · have independent := (hz.geom.pair_independent hz.valid hl (by decide : (0:Role) ≠ 1)).map' T.toLinearMap T.ker
    have eqn : (fun j => T ((L.view z).q (p,inRole j))) = T.toLinearMap ∘ ![(L.view z).q (p,0),(L.view z).q (p,1)] := by funext j; fin_cases j <;> rfl
    rw [eqn]; exact independent
  · intro j; obtain ⟨c,e,eqn⟩ := hz.geom.pencil p hl (outRole j) 0 1 (by fin_cases j <;> decide) (by fin_cases j <;> decide) (by decide)
    refine ⟨![c,e],?_⟩; rw [eqn,map_add,map_smul,map_smul,Fin.sum_univ_two]; rfl

variable [MeasurableConstVAdd Cell Ω]

theorem prob_bad (d : Data L A a B ε β s) (u : Weld.Tile) : μ.real {z | d.G z u = false} ≤ β := by
  let _ := (pairInvariant_iff_z2 μ).mp L.drawing.erg.toPairInvariant
  have eqn : {z | d.G z u = false} = (corner s u +ᵥ ·) ⁻¹' d.passᶜ := by ext; simp [G]
  rw [eqn,(measurePreserving_vadd _ μ).measureReal_preimage d.measurable_pass.compl.nullMeasurableSet]
  apply le_trans _ d.badCost
  calc _ = ∫ _ in d.passᶜ, (1:ℝ) ∂μ := by simp
       _ ≤ _ := integral_mono (integrable_const _) d.integrable.integrableOn (fun z => one_le_bill ..)

/-- Event for the second input arity. It controls every subbank/selection
of rows on the central square, even if the crop was constructed for a
smaller local strip. No sum of local arities enters the bound. -/
theorem central_event (d : Data L A a B ε β s) {γ : ℝ} (hγ : 0 < γ) : ∀ᶠ R : ℕ in atTop, ∀ o : Weld.Tile,
    ∃ E : Set Ω, MeasurableSet E ∧ 1-γ ≤ μ.real E ∧ ∀ᵐ z ∂μ, z ∈ E →
      ∀ (H : Finset Weld.Tile) (P : Patch Flag Cell), Complete (X z) gap A s H P → ∀ Z ⊆ square o R,
        ((P.used (Z.biUnion (P.rows s))).card:ℝ) ≤ B*side s R := by
  filter_upwards [d.central_strip hγ] with R rate o
  let w := 2*(2*(R:ℝ)+1)
  let fail := {z | B*side s R < ((wires w s o (X z)).card:ℝ)}
  have mf : MeasurableSet fail := measurableSet_lt measurable_const
    ((measurable_of_countable (fun U : Finset Flag => (U.card:ℝ))).comp ((measurable_wires _ _ _).comp L.drawing.measurable))
  have pf : μ.real fail < γ := rate o
  refine ⟨failᶜ,mf.compl,by rw [probReal_compl_eq_one_sub mf]; linarith,?_⟩
  filter_upwards [L.drawing.locallyFinite] with z loc pass H P C Z hZ
  have eqn : Z.biUnion (P.rows s) = @Finset.biUnion _ _ (fun _ _ => Classical.propDecidable _) Z (P.rows s) := by ext; simp only [mem_biUnion]
  rw [eqn]; apply P.used_le_of_strip (B := B) d.hs hZ
  change ¬ B*(side s R) < ((wires w s o (X z)).card:ℝ) at pass
  apply le_trans (b := ((wires w s o (X z)).card:ℝ)) _ (le_of_not_gt pass); apply Nat.cast_le.mpr; apply card_le_card
  intro i hi; obtain ⟨hb,off⟩ := mem_filter.mp hi; rw [C.off,C.vel] at off
  exact (mem_wires loc _ s o i).mpr ⟨C.rep _ hb,off⟩

end Data
end
end E101.Bridge.Local
