import Submission.CoreReady21
import Submission.RetainedLift12
import Submission.OrbitRows12

/-! Fixed-world arithmetic window families on the selected component of
the ordinal core. No field extension or independent realization of a
finite window is introduced: every coordinate is the named raw value. -/
namespace Erdos101.Seed.Ordinal.Pointer.Ready
open Board12 PrimaryGeo12 RankRows12 SeedCoords12 Exhaust12 WindowScene12 MeasureTheory
open scoped Classical
noncomputable section

variable {A D κ : Type*} [MeasurableSpace (Board12.World A D κ)] {μ : Measure (Board12.World A D κ)} [IsProbabilityMeasure μ]
variable {P : Pointer (Board12.World A D κ) (Fin 4) μ} {K : Set (Board12.World A D κ)} {U : P.Cut K}
variable {ax : Fin 4 → Fin 2 → κ} {go back : Fin 4 → D} {ω : Board12.World A D κ}
variable {t : Fin 4→Board12.Rank→ℤ} {Y J : Type*} [Nonempty Y]
variable {leg : Codes.Legal t (rowCode ax go back ω) Y J} {cov : Codes.Covered (rowCode ax go back ω)}
variable {O : OrbitBase P ω (Occ ax go back ω) (Codes.coherent_decode leg cov).Row} (R : P.Ready U O)
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- Expose the realized arithmetic output separately, so generic downstream
lemmas use exactly the same `DecidableEq` instances as `raw_family`.
The actual chosen field and occurrence coordinates are not existential
redraws. -/
def Family {E L : Type*} (rows : E → Finset L) (label : E×Fin 4 → L) (keep : L → Prop)
    (ax : Fin 4→Fin 2→κ) (v : Board12.Rank×κ→F) (loc : E→Board12.Rank) (Q : Set E)
    (disk : ℝ→Finset E) (outer : ℝ→Finset (Subtype keep)) : Prop :=
  let ix := mask loc ax Q
  let B := IntermediateField.adjoin ℚ (v '' ix)
  let active := fun e => (rows e).subtype keep
  Algebra.EssFiniteType ℚ B ∧
    (∃ seed:Finset (Board12.Rank×κ), (seed:Set _)⊆ix ∧ IntermediateField.adjoin ℚ (v '' (seed:Set _))=B) ∧
    ∃ (W : DenseWindows active) (S : Sample W) (scene : Scene S B),
      (∀r,W.sites r ⊆ outer r ∧ W.marks r=induced active (disk r) (W.sites r)) ∧
      ∀e∈Q,∀i,∀l:Subtype keep,label (e,i)=l.val →
        AffineSource12.map2 (algebraMap B F) (scene.xy l)=point ax v loc (e,i)

local notation "M" => orbitFrame O
local notation "Ωₖ" => Subtype (Frame.mask (orbitFrame O) K)
local notation "Wₖ" => R.data.web

/-- Equality of the represented rows is the original quotient equality. -/
lemma true_names (hr : ∀i e, O.row i e=(Codes.coherent_decode leg cov).row i e) (a b : Ωₖ × Fin 4) :
    (M).occurs a=(M).occurs b ↔ idOf (Codes.coherent_decode leg cov) (fun e:Ωₖ => e.val) a =
      idOf (Codes.coherent_decode leg cov) (fun e:Ωₖ => e.val) b := by
  apply ((M).occurs_same (K:=(M).mask K) a b).trans
  have eq (a : Ωₖ × Fin 4) : (M).name a.1.val a.2=idOf (Codes.coherent_decode leg cov) (fun e:Ωₖ => e.val) a := congrArg (Sigma.mk a.2) (hr a.2 a.1.val)
  rw [eq,eq]

/-- A selected concrete rank mask closed along equality of primary points
is row-saturated in the retained complex-rank web. -/
lemma saturate (hs : ∀e,O.site e=e.val) (hr : ∀i e,O.row i e=(Codes.coherent_decode leg cov).row i e)
    (v : Board12.Rank×κ→F) (sv : Agrees (sig ω) v) (c : Set Board12.Rank)
    (share : ∀ z y, P.shift z ω∈K → P.shift y ω∈K → ∀i, valuation ax v z i=valuation ax v y i → (z∈c ↔ y∈c)) :
    (Wₖ).Saturated (piece (O:=O) (K:=K) c) := by
  apply R.piece_saturated c
  intro e f he hf i h
  apply share _ _ he hf i
  rw [hs,hs]
  exact (row_point ax go back ω v sv leg cov i e f).mp ((hr i e).symm.trans (h.trans (hr i f)))

lemma incidence_closed {Q : Set Ωₖ} (sat : (Wₖ).Saturated Q) (a b : Ωₖ × Fin 4) (h : (M).occurs a=(M).occurs b) : a.1∈Q ↔ b.1∈Q := by
  have ha := ((M).occurs_listed R.data ((M).occurs a) a.1).mpr ⟨a.2,rfl⟩
  have hb := ((M).occurs_listed R.data ((M).occurs a) b.1).mpr ⟨b.2,h.symm⟩
  exact ⟨fun h'=>sat h' ha hb, fun h'=>sat h' hb ha⟩

/-- Interface for all the integrable sources: `O.site=Subtype.val` and
`O.row=(Codes.coherent_decode leg cov).row` are both reflexivity on the
actual `Board12.orbit_base`. Component closure uses only the true marked
points in the raw primary field; it need not be exhibited as an algebraic
subset or a priori given a finite density/seed. -/
theorem family (hs : ∀e, O.site e=e.val) (hr : ∀i e, O.row i e=(Codes.coherent_decode leg cov).row i e)
    (v : Board12.Rank×κ→F) (sv : Agrees (sig ω) v) (ad : Admits {g | PrimaryGeo12.hot ω g=1} ax v)
    (c : Set Board12.Rank) (share : ∀ z y, P.shift z ω∈K → P.shift y ω∈K →
      ∀ i, valuation ax v z i=valuation ax v y i → (z∈c ↔ y∈c)) :
    let Q := piece (O:=O) (K:=K) c
    Family (Wₖ).rows (M).occurs ((Wₖ).Supported Q) ax v (fun e : Ωₖ=>e.val.val) Q ((Wₖ).raw Q) ((Wₖ).pieceOuter R.parameters Q) := by
  intro Q
  let s : Ωₖ ↪ Occ ax go back ω := Function.Embedding.subtype _
  have sat : (Wₖ).Saturated Q := R.saturate hs hr v sv c share
  have sc := (Wₖ).scale_inputs R.parameters R.tails (by norm_num : (0:ℝ)<36) R.occupancy R.simple Q sat
  obtain ⟨T⟩ := R.telescope
  exact WindowScene12.raw_family ax go back ω leg cov s v sv ad (Wₖ).rows (M).occurs ((M).occurs_onto _) (true_names hr) ((M).occurs_listed R.data)
    T Q (R.incidence_closed sat) ((Wₖ).Supported Q) (fun _ => Iff.rfl) ((Wₖ).raw Q) ((Wₖ).pieceOuter R.parameters Q)
    (fun _ _ h => (Finset.mem_filter.mp h).2) sc

/-- On a selected block of kept sites, the field mask equals *all* raw
coordinate registers on this rank block, exactly the active-field mask
for the stationary component extension. -/
lemma mask_eq_block (hs : ∀e,O.site e=e.val) (axes : ∀k,∃i j,ax i j=k) (c : Set Board12.Rank)
    (inside : ∀g∈c, P.shift g ω∈K) (hot : ∀g∈c,P.shift g ω∈P.hot) :
    mask (fun e : Ωₖ => e.val.val) ax (piece (O:=O) (K:=K) c) = Prod.fst ⁻¹' c := by
  rw [mask_eq _ _ axes]
  congr 1
  ext z; constructor
  · rintro ⟨e,he,rfl⟩; change O.site e.val∈c at he; rwa [hs] at he
  · intro hz; obtain ⟨e,he⟩ := O.covers z (hot z hz)
    refine ⟨⟨e,?_⟩,?_,?_⟩
    · change P.shift (O.site e) ω∈K; rw [he]; exact inside _ hz
    · change O.site e∈c; rwa [he]
    · exact (hs e).symm.trans he

end
end Erdos101.Seed.Ordinal.Pointer.Ready
