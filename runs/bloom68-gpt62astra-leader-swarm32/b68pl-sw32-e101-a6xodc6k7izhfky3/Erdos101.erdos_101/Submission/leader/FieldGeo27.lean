import Submission.RankField27
import Submission.RawOrbit27
import Submission.PlanePatch12
import Submission.RowReach27

/-! The ordered field of an actual rank world draws its actual decoded orbit. The only
geometric hypotheses on the limit used below are *conclusions* of the finite chart
transfer. Coordinates, event identities and row IDs are unchanged throughout. -/
namespace Erdos101.FieldGeo27

open Filter MeasureTheory RankLaw27 StationaryLimit27 PrimaryMarks27 ShearedWeb12 RankRows12
noncomputable section

variable {A D K : Type*}

/-- The oracle is the stored sign column at the root, not the everywhere-corrected one.
These abbreviations fix the one order used for this world's intrinsic field. -/
abbrev Matches (ω : World A D K) : Prop :=
  letI := RankField27.order ω
  letI : IsStrictOrderedRing (RankField27.F ω) := RankField27.field_strict ω
  PrimaryGeo12.Agrees (PrimaryGeo12.sig ω) (RankField27.coords ω)

abbrev Admits (ax : Fin 4 → Fin 2 → K) (ω : World A D K) : Prop :=
  letI := RankField27.order ω
  letI : IsStrictOrderedRing (RankField27.F ω) := RankField27.field_strict ω
  PrimaryGeo12.Admits {x | PrimaryGeo12.hot ω x = 1} ax (RankField27.coords ω)

section Law
variable [TopologicalSpace A] [T2Space A] [SecondCountableTopology A] [MeasurableSpace A]
  [CompactSpace A] [BorelSpace A] [Countable D] [Countable K]
variable (side : ℕ → ℕ) (c : (j : ℕ) → Chart A D K (side j))
local notation "laws" => (μ side c : Measure (World A D K))

/-- Root the simultaneous coordinate observations at zero. On this same law the zero
and negative decisions for *every* polynomial are those of the primary geometry API. -/
theorem ae_agrees (hs : Tendsto side atTop atTop) : ∀ᵐ ω ∂laws, Matches ω := by
  filter_upwards [RankField27.coords_observed side c hs] with ω obs
  let _ := RankField27.order ω
  let _ : IsStrictOrderedRing (RankField27.F ω) := RankField27.field_strict ω
  apply PrimaryGeo12.agrees_of_nonneg
  have h0 : RankField27.coords ω ∘ move 0 = RankField27.coords ω := by
    funext x; simp [move]
  intro p
  -- The stored observation uses the fraction ring's ℚ-algebra, whereas the
  -- ordered-field API uses rational cast. Rational algebra structures are unique.
  rw [show (DivisionRing.toRatAlgebra : Algebra ℚ (RankField27.F ω)) =
      OreLocalization.instAlgebra from Subsingleton.elim _ _]
  have hr := obs 0 p
  rw [h0] at hr
  exact hr

/-- Transfer actual finite web signatures at all torus roots, using the ordinary
rank-law collar (no padded boards, extra subsequence, or geometry hypothesis on ω). -/
theorem ae_admits (ax : Fin 4 → Fin 2 → K) (hs : Tendsto side atTop atTop) (W : ℕ → Web)
    (len : ∀ j, (W j).S.card ≤ side j)
    (raw : ∀ j r, PrimaryGeo12.Raw ax (W j) (side j) r (states side c j r)) :
    ∀ᵐ ω ∂laws, Admits ax ω := by
  filter_upwards [ae_agrees side c hs, safe_laws side c hs] with ω hv safe
  let _ := RankField27.order ω
  let _ : IsStrictOrderedRing (RankField27.F ω) := RankField27.field_strict ω
  apply PrimaryGeo12.admits ax W side (states side c) raw ω (RankField27.coords ω) hv
    (fun s j r => r ∉ collar (side j) s) _ safe
  intro U
  obtain ⟨s, h⟩ := Board12.collar_cert side U
  refine ⟨s, 0, fun j _ r hr => Board12.lifted_interior (W j) (len j) r (h j r ?_)⟩
  simpa [collar, collar1, or_assoc] using hr

end Law

variable (ax : Fin 4 → Fin 2 → K) (dir : Fin 4 → Bool → D)

/-- Literally the event subtype of `RawOrbit27.orbit`. -/
abbrev Event (ω : World A D K) := {x // Codes.hot (RawOrbit27.code ax dir ω) x}

/-- No choice of representatives: the point label of an event is its own field point. -/
abbrev label (ω : World A D K) (a : Event ax dir ω × Fin 4) :=
  RowReach27.point ax ω a.1.val a.2

abbrev Drawn (ω : World A D K) : Prop :=
  letI := RankField27.order ω
  letI : IsStrictOrderedRing (RankField27.F ω) := RankField27.field_strict ω
  PrimaryGeo12.FinitelyDrawn (label ax dir ω)

/-- The decoded event subtype and the occupied set used by `Admits` have the same
underlying names. Use the literal subtype projection on each finite set of events. -/
theorem finitelyDrawn {ω : World A D K} (hz : Admits ax ω) : Drawn ax dir ω := by
  let _ := RankField27.order ω
  let _ : IsStrictOrderedRing (RankField27.F ω) := RankField27.field_strict ω
  intro S
  let n := (Function.Embedding.subtype (· ∈ S)).trans
    (Function.Embedding.subtype (Codes.hot (RawOrbit27.code ax dir ω)))
  apply PrimaryGeo12.Admits.drawing hz n
  intro e
  exact of_decide_eq_true e.val.property

/-- Cap on all collinear finite subsets of the model, whether or not they lie on a
marked event line. -/
theorem cap {ω : World A D K} (hz : Admits ax ω) (Q : Finset (RankField27.F ω × RankField27.F ω))
    (sub : (Q : Set (RankField27.F ω × RankField27.F ω)) ⊆ Set.range (label ax dir ω)) (col : Collinear (RankField27.F ω) (Q : Set (RankField27.F ω × RankField27.F ω))) :
    Q.card ≤ 4 := by
  let _ := RankField27.order ω
  let _ : IsStrictOrderedRing (RankField27.F ω) := RankField27.field_strict ω
  exact PrimaryGeo12.FinitelyDrawn.cap (finitelyDrawn ax dir hz) Q sub col

/-- The trace of a marked line in the full model is exactly its own four slot points. -/
theorem exact_trace {ω : World A D K} (hz : Admits ax ω) (e : Event ax dir ω) :
    (↑(line[RankField27.F ω, RowReach27.point ax ω e.val 0, RowReach27.point ax ω e.val 1]) : Set _) ∩
        Set.range (label ax dir ω) = Set.range (fun i => RowReach27.point ax ω e.val i) := by
  let _ := RankField27.order ω
  let _ : IsStrictOrderedRing (RankField27.F ω) := RankField27.field_strict ω
  exact PrimaryGeo12.FinitelyDrawn.exact_trace (finitelyDrawn ax dir hz) e

theorem ncard_exact {ω : World A D K} (hz : Admits ax ω) (e : Event ax dir ω) :
    ((↑(line[RankField27.F ω, RowReach27.point ax ω e.val 0, RowReach27.point ax ω e.val 1]) : Set _) ∩
        Set.range (label ax dir ω)).ncard = 4 := by
  let _ := RankField27.order ω
  let _ : IsStrictOrderedRing (RankField27.F ω) := RankField27.field_strict ω
  exact PrimaryGeo12.FinitelyDrawn.ncard_exact (finitelyDrawn ax dir hz) e

section Orbit
variable [TopologicalSpace A] [T2Space A] [SecondCountableTopology A] [MeasurableSpace A]
  [CompactSpace A] [BorelSpace A] [Countable D] [Countable K]
variable {law : Measure (World A D K)} {rev : D → D}
variable (H : RawPointer27.Data law rev) (flip : ∀ i b, rev (dir i b) = dir i (!b))
variable {ω : World A D K} (h : RawOrbit27.Accurate dir H flip ω)
variable (l : Codes.Legal Web.time (RawOrbit27.code ax dir ω) P P)
variable (b : Codes.Covered (RawOrbit27.code ax dir ω))
local notation "O" => RawOrbit27.orbit ax dir H flip h l b

/-- Equality in the actual coherent orbit quotient, iff both primary coordinates agree. -/
theorem orbit_row_iff (hm : Matches ω) (i : Fin 4) (e f : Event ax dir ω) :
    (O).row i e = (O).row i f ↔ RowReach27.point ax ω e.val i = RowReach27.point ax ω f.val i := by
  let _ := RankField27.order ω
  let _ : IsStrictOrderedRing (RankField27.F ω) := RankField27.field_strict ω
  exact PrimaryGeo12.row_point ax (dir · true) (dir · false) ω (RankField27.coords ω) hm l b i e f

/-- A comparison between arbitrary slots determines the slot as well as the row. No
transport between dependent row types is necessary on the right. -/
theorem point_eq_iff (hm : Matches ω) (hz : Admits ax ω) (i j : Fin 4) (e f : Event ax dir ω) :
    RowReach27.point ax ω e.val i = RowReach27.point ax ω f.val j ↔ i = j ∧ (O).row i e = (O).row i f := by
  let _ := RankField27.order ω
  let _ : IsStrictOrderedRing (RankField27.F ω) := RankField27.field_strict ω
  have fd := finitelyDrawn ax dir hz
  have same := orbit_row_iff ax dir H flip h l b hm i e f
  constructor
  · intro eq
    have ij : i = j := by
      rcases lt_trichotomy i j with hij | hij | hji
      · exact False.elim ((PrimaryGeo12.FinitelyDrawn.ordered fd e f hij).ne (congrArg Prod.fst eq))
      · exact hij
      · exact False.elim ((PrimaryGeo12.FinitelyDrawn.ordered fd f e hji).ne (congrArg Prod.fst eq.symm))
    subst j
    exact ⟨rfl, same.mpr eq⟩
  · rintro ⟨rfl, hr⟩
    exact same.mp hr

/-- Incidence of a model label on a marked line is exactly agreement in that slot
of the same decoded orbit. -/
theorem orbit_trace (hm : Matches ω) (hz : Admits ax ω) (e f : Event ax dir ω) (i : Fin 4) :
    RowReach27.point ax ω f.val i ∈
        line[RankField27.F ω, RowReach27.point ax ω e.val 0, RowReach27.point ax ω e.val 1] ↔
      (O).row i f = (O).row i e := by
  let _ := RankField27.order ω
  let _ : IsStrictOrderedRing (RankField27.F ω) := RankField27.field_strict ω
  exact (PrimaryGeo12.FinitelyDrawn.trace (finitelyDrawn ax dir hz) e f i).trans
    (orbit_row_iff ax dir H flip h l b hm i f e).symm
end Orbit

section Actual
variable [TopologicalSpace A] [T2Space A] [SecondCountableTopology A] [MeasurableSpace A]
  [CompactSpace A] [BorelSpace A] [Countable D] [Countable K]
variable (side : ℕ → ℕ) (c : (j : ℕ) → Chart A D K (side j))
local notation "laws" => (μ side c : Measure (World A D K))

/-- Finite drawings of the actual event labels on the actual rank-world measure. No
pointer, legal-code or coverage assumptions are needed for the cap geometry alone. -/
theorem ae_finitelyDrawn (hs : Tendsto side atTop atTop) (W : ℕ → Web)
    (len : ∀ j, (W j).S.card ≤ side j)
    (raw : ∀ j r, PrimaryGeo12.Raw ax (W j) (side j) r (states side c j r)) :
    ∀ᵐ ω ∂laws, Drawn ax dir ω :=
  (ae_admits side c ax hs W len raw).mono (fun _ hz => finitelyDrawn ax dir hz)

/-- All witnesses on one full-measure set, ready to use together with positive events
of the same law. `H` is the actual rank-law reader data (e.g. `data_of_chart`). The
quantified `h`, `l`, and `b` are the arguments of the orbit constructor, not data for a
separately chosen orbit. -/
theorem ae_orbit (hs : Tendsto side atTop atTop) (W : ℕ → Web)
    (len : ∀ j, (W j).S.card ≤ side j)
    (raw : ∀ j r, PrimaryGeo12.Raw ax (W j) (side j) r (states side c j r))
    (reads : ∀ j r S, Board12.Reads (W j) (side j) r S (RawOrbit27.code ax dir (states side c j r)))
    {rev : D → D} (H : RawPointer27.Data laws rev) (flip : ∀ i b, rev (dir i b) = dir i (!b)) :
    ∀ᵐ ω ∂laws, ∃ (h : RawOrbit27.Accurate dir H flip ω)
        (l : Codes.Legal Web.time (RawOrbit27.code ax dir ω) P P) (b : Codes.Covered (RawOrbit27.code ax dir ω)),
      let O := RawOrbit27.orbit ax dir H flip h l b
      Matches ω ∧ Admits ax ω ∧ Drawn ax dir ω ∧
        (∀ i (e f : Event ax dir ω), O.row i e = O.row i f ↔
          RowReach27.point ax ω e.val i = RowReach27.point ax ω f.val i) ∧
        (∀ i j (e f : Event ax dir ω), RowReach27.point ax ω e.val i = RowReach27.point ax ω f.val j ↔
          i = j ∧ O.row i e = O.row i f) := by
  filter_upwards [ae_agrees side c hs, ae_admits side c ax hs W len raw,
    RawOrbit27.ae_legal side c ax dir hs W len reads, RawOrbit27.ae_accurate dir H flip] with ω hm hz l h
  have b := RawOrbit27.covered ax dir H flip h
  exact ⟨h, l, b, hm, hz, finitelyDrawn ax dir hz, orbit_row_iff ax dir H flip h l b hm,
    point_eq_iff ax dir H flip h l b hm hz⟩
end Actual

end
end Erdos101.FieldGeo27
