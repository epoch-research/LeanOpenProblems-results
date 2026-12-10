import Mathlib.Order.Filter.FilterProduct
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.Tactic.DeriveFintype

/-!
# A generic column from large finite prefixes

`H k r` is the finite set of true labels in window `r` satisfying a prefix of tests.
No density extraction is performed here. `exists_supported` puts all these tests in one
ultrafilter over `(r,b)` while avoiding all finite sets of values of both coordinates.
The field construction uses ordinary filter germs, not a model-theoretic transfer principle.
`exists_generic_of_prefixMany` is the predicate-based entry point: it builds the field
and realizes all rows there, with no nesting hypothesis on user-chosen witnesses.
`Realization.square` gives the squares in this finitely generated field; `Supported.off_unit`
transfers a fixed excluded unit equation. Both coordinates must escape finite value sets;
individual transcendence, not algebraic independence, is asserted.
-/

namespace Erdos104.ColGeneric25

open Filter

noncomputable section

section Support

variable {R B F : Type*} (U : Ultrafilter R) (H : ℕ → R → Finset B)

/-- Cardinal prefix interface. No uniform positive density in the prefix length is needed. -/
def PrefixMany : Prop := ∀ k n : ℕ, ∀ᶠ r in U, n < (H k r).card

/-- Joint finite-value avoidance on true prefixes, the exact condition used for genericity. -/
def Escapes (z w : R × B → F) : Prop := ∀ (k : ℕ) (C : Finset F),
  ∀ᶠ r in U, ∃ b ∈ H k r, z (r,b) ∉ C ∧ w (r,b) ∉ C

variable {U H}

/-- The full set of labels satisfying the first `k` tests. Tests can encode adjacency,
fixed exclusions, or other true-edge restrictions. -/
def truePrefix (window : R → Finset B) (P : ℕ → R × B → Prop) (k : ℕ) (r : R) : Finset B := by
  classical
  exact (window r).filter (fun b => ∀ i < k, P i (r,b))

@[simp] theorem mem_truePrefix {window : R → Finset B} {P : ℕ → R × B → Prop} {k r b} :
    b ∈ truePrefix window P k r ↔ b ∈ window r ∧ ∀ i < k, P i (r,b) := by
  classical
  exact Finset.mem_filter

theorem truePrefix_antitone (window : R → Finset B) (P : ℕ → R × B → Prop) (r : R) :
    Antitone (fun k => truePrefix window P k r) := fun _ _ hij _ hb =>
  mem_truePrefix.2 ⟨(mem_truePrefix.mp hb).1, fun i hi => (mem_truePrefix.mp hb).2 i (hi.trans_le hij)⟩

/-- If density extraction returns arbitrary witness subfamilies they need not themselves
be nested: compare their cardinalities to those of the full prefixes. -/
theorem prefixMany_of_witnesses (window : R → Finset B) (P : ℕ → R × B → Prop)
    (h : ∀ k n : ℕ, ∀ᶠ r in U, ∃ T : Finset B, n < T.card ∧
      ∀ b ∈ T, b ∈ window r ∧ ∀ i < k, P i (r,b)) : PrefixMany U (truePrefix window P) := by
  intro k n
  filter_upwards [h k n] with r hr
  obtain ⟨T, hn, hT⟩ := hr
  exact hn.trans_le (Finset.card_le_card (fun b hb => mem_truePrefix.mpr (hT b hb)))

/-- At most `C.card` labels in each injective coordinate can be forbidden. -/
theorem escapes_of_injOn (h : PrefixMany U H) (window : R → Finset B)
    (sub : ∀ k r, H k r ⊆ window r) {z w : R × B → F}
    (hz : ∀ r, Set.InjOn (fun b => z (r,b)) (window r))
    (hw : ∀ r, Set.InjOn (fun b => w (r,b)) (window r)) : Escapes U H z w := by
  classical
  intro k C
  filter_upwards [h k (C.card + C.card)] with r hr
  let bad (f : R × B → F) := (H k r).filter (fun b => f (r,b) ∈ C)
  have bound (f : R × B → F) (hf : Set.InjOn (fun b => f (r,b)) (window r)) :
      (bad f).card ≤ C.card := by
    apply Finset.card_le_card_of_injOn (fun b => f (r,b))
    · exact fun _ hb => (Finset.mem_filter.mp hb).2
    · exact hf.mono (fun _ hb => sub k r (Finset.mem_filter.mp hb).1)
  obtain ⟨b, hb, hbc⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (((Finset.card_union_le (bad z) (bad w)).trans
      (Nat.add_le_add (bound z (hz r)) (bound w (hw r)))).trans_lt hr)
  refine ⟨b, hb, fun hz' => hbc (Finset.mem_union_left _ ?_),
    fun hw' => hbc (Finset.mem_union_right _ ?_)⟩
  · exact Finset.mem_filter.mpr ⟨hb, hz'⟩
  · exact Finset.mem_filter.mpr ⟨hb, hw'⟩

/-- Alternative for window-independent label coordinates with finite fibers globally.
The fiber sizes need not be uniformly bounded. -/
theorem escapes_of_finite_fibers (h : PrefixMany U H) {z w : B → F}
    (hz : ∀ c, (z ⁻¹' {c}).Finite) (hw : ∀ c, (w ⁻¹' {c}).Finite) :
    Escapes U H (fun x => z x.2) (fun x => w x.2) := by
  classical
  intro k C
  have pre (f : B → F) (hf : ∀ c, (f ⁻¹' {c}).Finite) : (f ⁻¹' (C : Set F)).Finite := by
    let := (tendstoCofinite_iff_finite_preimage_singleton f).2 hf
    exact TendstoCofinite.finite_preimage f C.finite_toSet
  let bad := ((pre z hz).union (pre w hw)).toFinset
  filter_upwards [h k bad.card] with r hr
  obtain ⟨b, hb, hbc⟩ := Finset.exists_mem_notMem_of_card_lt_card hr
  have hn : b ∉ (z ⁻¹' (C : Set F)) ∪ (w ⁻¹' (C : Set F)) := by simpa [bad] using hbc
  exact ⟨b, hb, fun hz' => hn (Or.inl hz'), fun hw' => hn (Or.inr hw')⟩

/-- One ultrafilter, supported on every true prefix and over the original window filter. -/
structure Supported (U : Ultrafilter R) (H : ℕ → R → Finset B) (z w : R × B → F)
    (V : Ultrafilter (R × B)) : Prop where
  project : V.map Prod.fst = U
  hit (k : ℕ) : ∀ᶠ (x : R × B) in V, x.2 ∈ H k x.1
  z_cofinite : Tendsto z V cofinite
  w_cofinite : Tendsto w V cofinite

/-- The filter before ultrafilter refinement: on a large set of windows, a tail of the
prefix and deletion of finitely many coordinate values suffices for membership. -/
private def prefixFilter (z w : R × B → F)
    (nested : ∀ i j, i ≤ j → ∀ᶠ r in U, H j r ⊆ H i r) : Filter (R × B) := by
  classical
  exact {
    sets := {s | ∃ (k : ℕ) (C : Finset F),
      ∀ᶠ r in U, ∀ b ∈ H k r, z (r,b) ∉ C → w (r,b) ∉ C → (r,b) ∈ s}
    univ_sets := ⟨0, ∅, .of_forall fun _ _ _ _ _ => Set.mem_univ _⟩
    sets_of_superset := by
      rintro s t ⟨k, C, h⟩ hst
      exact ⟨k, C, h.mono fun _ hr b hb hz hw => hst (hr b hb hz hw)⟩
    inter_sets := by
      rintro s t ⟨i, C, hi⟩ ⟨j, D, hj⟩
      refine ⟨max i j, C ∪ D, ?_⟩
      filter_upwards [hi, hj, nested i _ (le_max_left i j), nested j _ (le_max_right i j)]
        with r hs ht hsi htj
      intro b hb hz hw
      exact ⟨hs b (hsi hb) (fun h => hz (Finset.mem_union_left _ h))
          (fun h => hw (Finset.mem_union_left _ h)),
        ht b (htj hb) (fun h => hz (Finset.mem_union_right _ h))
          (fun h => hw (Finset.mem_union_right _ h))⟩ }

/-- The cofinite constraints are over *all of* `F`, with no countability assumption on it. -/
theorem exists_supported {z w : R × B → F}
    (nested : ∀ i j, i ≤ j → ∀ᶠ r in U, H j r ⊆ H i r) (escape : Escapes U H z w) :
    ∃ V, Supported U H z w V := by
  classical
  let L := prefixFilter z w nested
  have : NeBot L := forall_mem_nonempty_iff_neBot.mp (by
    rintro s ⟨k, C, hs⟩
    obtain ⟨r, hr, b, hb, hz, hw⟩ := (hs.and (escape k C)).exists
    exact ⟨(r,b), hr b hb hz hw⟩)
  let V := Ultrafilter.of L
  have liftSet {s : Set (R × B)} (k : ℕ) (C : Finset F)
      (h : ∀ᶠ r in U, ∀ b ∈ H k r, z (r,b) ∉ C → w (r,b) ∉ C → (r,b) ∈ s) : s ∈ V :=
    Ultrafilter.of_le L (show s ∈ L from ⟨k, C, h⟩)
  refine ⟨V, ⟨Ultrafilter.eq_of_le ?_, fun k => liftSet k ∅
    (.of_forall fun _ _ hb _ _ => hb), ?_, ?_⟩⟩
  · intro s hs
    exact liftSet 0 ∅ ((show ∀ᶠ r in U, r ∈ s from hs).mono fun _ hr _ _ _ _ => hr)
  · apply le_cofinite_iff_eventually_ne.mpr
    intro c
    exact liftSet 0 {c} (.of_forall fun _ _ _ hz _ he => hz (Finset.mem_singleton.mpr he))
  · apply le_cofinite_iff_eventually_ne.mpr
    intro c
    exact liftSet 0 {c} (.of_forall fun _ _ _ _ hw he => hw (Finset.mem_singleton.mpr he))

/-- A test imposed throughout a true prefix on `U`-large windows transfers to the column. -/
theorem Supported.eventually_of_prefix {z w : R × B → F} {V} (h : Supported U H z w V)
    (k : ℕ) {P : R × B → Prop} (test : ∀ᶠ r in U, ∀ b ∈ H k r, P (r,b)) :
    ∀ᶠ x in V, P x := by
  have ht : Tendsto Prod.fst (V : Filter (R × B)) U := by
    exact le_of_eq (congrArg Ultrafilter.toFilter h.project)
  exact (ht.eventually test).mp ((h.hit k).mono fun x hx Hx => Hx x.2 hx)

/-- In particular all of the prescribed adjacency/predicate flags hold row by row,
without claiming that a single finite-window column realizes infinitely many flags. -/
theorem Supported.test {window : R → Finset B} {P : ℕ → R × B → Prop} {z w : R × B → F} {V}
    (hv : Supported U (truePrefix window P) z w V) (i : ℕ) : ∀ᶠ x in V, P i x :=
  (hv.hit (i+1)).mono fun _ hx => (mem_truePrefix.mp hx).2 i (Nat.lt_succ_self i)

/-- Label predicates need not be algebraic. A fixed excluded label set remains excluded
in the lifted predicate on the generic label (the separate `off_unit` below is algebraic). -/
theorem Supported.label_notMem {z w : R × B → F} {V} (h : Supported U H z w V)
    (k : ℕ) (S : Set B) (outside : ∀ᶠ r in U, ∀ b ∈ H k r, b ∉ S) :
    Germ.LiftPred (· ∉ S) (Germ.ofFun (l := (V : Filter (R × B))) Prod.snd) :=
  h.eventually_of_prefix (P := fun x => x.2 ∉ S) k outside

end Support

section GermField

variable {I F σ : Type*} [Field F] (V : Ultrafilter I)

/-- Ambient field of scalar germs. The type synonym keeps the constant `F`-algebra local
rather than adding a global instance for all mathlib germs. -/
def Ultra (V : Ultrafilter I) (F : Type*) := Germ (V : Filter I) F

instance : Field (Ultra V F) := inferInstanceAs (Field (Germ (V : Filter I) F))

-- Prefer the constant embedding even when `F = ℚ` and a rational-cast algebra is available.
instance (priority := 1100) : Algebra F (Ultra V F) :=
  ((Germ.coeRingHom (V : Filter I)).comp (algebraMap F (I → F))).toAlgebra

instance [CharZero F] : CharZero (Ultra V F) :=
  (RingHom.charZero_iff (algebraMap F (Ultra V F)).injective).mp inferInstance

/-- Quotient map to the field, as an `F`-algebra homomorphism. -/
def germ : (I → F) →ₐ[F] Ultra V F where
  __ := Germ.coeRingHom (V : Filter I)
  commutes' _ := rfl

theorem germ_eq_iff {f g : I → F} : germ V f = germ V g ↔ f =ᶠ[V] g := Germ.coe_eq

theorem germ_ne_iff {f g : I → F} : germ V f ≠ germ V g ↔ ∀ᶠ x in V, f x ≠ g x :=
  (germ_eq_iff V).not.trans Ultrafilter.eventually_not.symm

/-- Finite roots of a nonzero polynomial suffice for transcendence over the constant field. -/
theorem transcendental_germ {f : I → F} (h : Tendsto f V cofinite) :
    Transcendental F (germ V f) := by
  rintro ⟨p, hp, hroot⟩
  have avoid := h.eventually (Polynomial.finite_setOfPred_isRoot hp).eventually_cofinite_notMem
  rw [Polynomial.aeval_algHom_apply, Polynomial.aeval_pi_apply] at hroot
  exact (germ_ne_iff V (g := 0)).2 avoid hroot

/-- Adjoin just the chosen scalar coordinate functions, not an infinite set of row witnesses. -/
def generated (X : σ → I → F) : IntermediateField F (Ultra V F) :=
  IntermediateField.adjoin F (Set.range fun s => germ V (X s))

/-- Keep the subtype algebra definitionally compatible with the germ embedding, including
at a concrete rational base when more general rational-cast instances are imported. -/
instance (priority := 1100) generatedAlgebra (X : σ → I → F) : Algebra F (generated V X) :=
  (generated V X).algebra'

theorem generated_fg [Finite σ] (X : σ → I → F) : (generated V X).FG :=
  IntermediateField.fg_adjoin_of_finite (Set.finite_range _)

instance [Finite σ] (X : σ → I → F) : Algebra.EssFiniteType F (generated V X) :=
  IntermediateField.essFiniteType_iff.mpr (generated_fg V X)

/-- A coordinate as an element of the generated field. -/
def coord (X : σ → I → F) (s : σ) : generated V X :=
  ⟨germ V (X s), IntermediateField.subset_adjoin F _ (Set.mem_range_self s)⟩

theorem transcendental_coord (X : σ → I → F) (s : σ) (h : Tendsto (X s) V cofinite) :
    Transcendental F (coord V X s) :=
  fun ha => transcendental_germ V h (ha.algHom (generated V X).val)

/-- Evaluating a polynomial in the generated field represents its pointwise evaluation. -/
theorem val_aeval (X : σ → I → F) (p : MvPolynomial σ F) :
    (MvPolynomial.aeval (coord V X) p : generated V X).val =
      germ V (fun x => MvPolynomial.eval (fun s => X s x) p) := by
  rw [show (MvPolynomial.aeval (coord V X) p : generated V X).val =
      (generated V X).val (MvPolynomial.aeval (coord V X) p) from rfl,
    MvPolynomial.comp_aeval_apply]
  change MvPolynomial.aeval (fun s => germ V (X s)) p = _
  rw [← MvPolynomial.comp_aeval_apply]
  apply congrArg (germ V)
  funext x
  exact MvPolynomial.comp_aeval_apply _ (Pi.evalAlgHom F (fun _ : I => F) x) p

/-- Polynomial equalities and disequalities can be transferred without choosing sections
or extending constants. This applies separately to any number of rows on the same `V`. -/
theorem aeval_eq_iff (X : σ → I → F) (p q : MvPolynomial σ F) :
    MvPolynomial.aeval (coord V X) p = MvPolynomial.aeval (coord V X) q ↔
      ∀ᶠ x in V, MvPolynomial.eval (fun s => X s x) p = MvPolynomial.eval (fun s => X s x) q := by
  rw [← (generated V X).val.injective.eq_iff]
  change (MvPolynomial.aeval (coord V X) p : generated V X).val =
    (MvPolynomial.aeval (coord V X) q : generated V X).val ↔ _
  rw [val_aeval, val_aeval, germ_eq_iff]
  rfl

theorem aeval_ne_iff (X : σ → I → F) (p q : MvPolynomial σ F) :
    MvPolynomial.aeval (coord V X) p ≠ MvPolynomial.aeval (coord V X) q ↔
      ∀ᶠ x in V, MvPolynomial.eval (fun s => X s x) p ≠ MvPolynomial.eval (fun s => X s x) q :=
  (aeval_eq_iff V X p q).not.trans Ultrafilter.eventually_not.symm

end GermField

section Palette

variable {I F E σ L : Type*} [Field E]

/-- A true speed identity with nonzero numerator. The scalar `t` is the sum of the two
selected speeds; its nonvanishing is a consequence, not an additional input. -/
structure LensWitness (D J t : E) : Prop where
  ne : J ≠ 0
  identity : J ^ 2 = t ^ 2 * (D * (D - 4))

variable {D J t : E}

theorem LensWitness.denom_ne (h : LensWitness D J t) : t ≠ 0 := by
  intro ht
  apply pow_ne_zero 2 h.ne
  simpa [ht] using h.identity

/-- The explicit square root in the field in which the identity holds. -/
theorem LensWitness.quotient_sq (h : LensWitness D J t) : (J / t) ^ 2 = D * (D - 4) := by
  rw [div_pow, div_eq_iff (pow_ne_zero _ h.denom_ne), mul_comm (D * (D - 4))]
  exact h.identity

theorem LensWitness.isSquare (h : LensWitness D J t) : IsSquare (D * (D - 4)) :=
  (isSquare_iff_exists_sq _).2 ⟨J / t, h.quotient_sq.symm⟩

/-- Select a *fixed* anchor speed and column palette index on this row only. No countable
intersection of large sets and no new germ for a varying witness is needed. -/
theorem select_palette (V : Ultrafilter I) [Finite L] (A : Finset F) (P : F → L → I → Prop)
    (h : ∀ᶠ x in V, ∃ s ∈ A, ∃ l, P s l x) : ∃ s ∈ A, ∃ l, ∀ᶠ x in V, P s l x := by
  obtain ⟨s, hs, hl⟩ := (Ultrafilter.eventually_exists_mem_iff A.finite_toSet).mp h
  exact ⟨s, hs, Ultrafilter.eventually_exists_iff.mp hl⟩

variable [Field F]

/-- Any polynomial `D,J` with row constants as coefficients, and any finite list of
column speed slots, can be used. The output identity lives in `generated V X` itself. -/
theorem polynomial_row (V : Ultrafilter I) (X : σ → I → F) [Finite L] (slot : L → σ)
    (A : Finset F) (d j : MvPolynomial σ F)
    (h : ∀ᶠ x in V, ∃ s ∈ A, ∃ l, LensWitness (MvPolynomial.eval (fun i => X i x) d)
      (MvPolynomial.eval (fun i => X i x) j) (s + X (slot l) x)) :
    ∃ s ∈ A, ∃ l, LensWitness (MvPolynomial.aeval (coord V X) d)
      (MvPolynomial.aeval (coord V X) j) (algebraMap F (generated V X) s + coord V X (slot l)) := by
  obtain ⟨s, hs, l, hl⟩ := select_palette V A _ h
  refine ⟨s, hs, l, ⟨?_, ?_⟩⟩
  · have hn := hl.mono fun _ hx => hx.ne
    simpa using (aeval_ne_iff V X j 0).2 (by simpa using hn)
  · let q := (MvPolynomial.C s + MvPolynomial.X (slot l)) ^ 2 * (d * (d - 4))
    have hi := hl.mono fun _ hx => hx.identity
    calc
      _ = MvPolynomial.aeval (coord V X) (j ^ 2) := (map_pow _ j 2).symm
      _ = MvPolynomial.aeval (coord V X) q :=
        (aeval_eq_iff V X (j ^ 2) q).2 (by simpa [q] using hi)
      _ = _ := by simp [q]

end Palette

section Column

/-- The generators are exactly `z,w,dz,dw` and the fixed `M` column speed entries. -/
inductive Slot (M : ℕ) where
  | z | w | dz | dw | speed (l : Fin M)
  deriving DecidableEq, Fintype

variable {M : ℕ} {I R B F E : Type*}

/-- Package scalar-valued columns; all entries may also depend on the window. -/
def slots (z w dz dw : I → F) (u : Fin M → I → F) : Slot M → I → F
  | .z => z
  | .w => w
  | .dz => dz
  | .dw => dw
  | .speed l => u l

/-- Split coordinates and velocities of a fixed anchor. -/
structure Pin (F : Type*) where
  z : F
  w : F
  dz : F
  dw : F

variable [Field F]

/-- Split squared distance from the fixed pin. -/
def Pin.D {K : Type*} [CommRing K] [Algebra F K] (a : Pin F) (v : Slot M → K) : K :=
  (v .z - algebraMap F K a.z) * (v .w - algebraMap F K a.w)

/-- Product rule for the velocity of the split squared distance. No derivation on the
ultrapower or the generated field is assumed. -/
def Pin.J {K : Type*} [CommRing K] [Algebra F K] (a : Pin F) (v : Slot M → K) : K :=
  (v .dz - algebraMap F K a.dz) * (v .w - algebraMap F K a.w) +
    (v .z - algebraMap F K a.z) * (v .dw - algebraMap F K a.dw)

variable [Field E] [Algebra F E]

/-- On a true row there is an actual choice from the row palette and the fixed column
palette giving the speed identity. In the generic field, `v` will be `coord V X`. -/
def Row (a : Pin F) (A : Finset F) (v : Slot M → E) : Prop :=
  ∃ s ∈ A, ∃ l : Fin M, LensWitness (a.D v) (a.J v) (algebraMap F E s + v (.speed l))

theorem Row.isSquare {a : Pin F} {A : Finset F} {v : Slot M → E} (h : Row a A v) :
    IsSquare (a.D v * (a.D v - 4)) := by
  obtain ⟨_, _, _, hl⟩ := h
  exact hl.isSquare

/-- Fixed-row specialization of `polynomial_row` to the two split-coordinate expressions. -/
theorem row_of_eventually (V : Ultrafilter I) (X : Slot M → I → F) (a : Pin F) (A : Finset F)
    (h : ∀ᶠ x in V, Row a A (fun i => X i x)) : Row a A (coord V X) := by
  let vars := MvPolynomial.X (R := F) (σ := Slot M)
  have h' := polynomial_row V X Slot.speed A (a.D vars) (a.J vars)
  simpa [Row, Pin.D, Pin.J, vars, MvPolynomial.algebraMap_eq] using
    h' (by simpa [Row, Pin.D, Pin.J, vars, MvPolynomial.algebraMap_eq] using h)

/-- Interface to the fixed-anchor field argument: all rows and both transcendence statements
in one and the same field. `row i` may choose a different speed index for each `i`. -/
structure Realization (a : ℕ → Pin F) (A : ℕ → Finset F) (v : Slot M → E) : Prop where
  z_trans : Transcendental F (v .z)
  w_trans : Transcendental F (v .w)
  row (i : ℕ) : Row (a i) (A i) v

theorem Realization.square {a : ℕ → Pin F} {A : ℕ → Finset F} {v : Slot M → E}
    (h : Realization a A v) (i : ℕ) : IsSquare ((a i).D v * ((a i).D v - 4)) :=
  (h.row i).isSquare

variable {U : Ultrafilter R} {H : ℕ → R → Finset B} {X : Slot M → R × B → F}

/-- End-to-end construction after the finite-intersection step. `H (i+1) r` must enforce
row `i` (and can enforce any additional predicates). No bound on the size of the row
palettes and no countability condition on the constant field are required. -/
theorem exists_generic_column
    (nested : ∀ i j, i ≤ j → ∀ᶠ r in U, H j r ⊆ H i r) (escape : Escapes U H (X .z) (X .w))
    (a : ℕ → Pin F) (A : ℕ → Finset F)
    (trueRow : ∀ i, ∀ᶠ r in U, ∀ b ∈ H (i+1) r, Row (a i) (A i) (fun s => X s (r,b))) :
    ∃ V, Supported U H (X .z) (X .w) V ∧ Realization a A (coord V X) := by
  obtain ⟨V, hv⟩ := exists_supported nested escape
  refine ⟨V, hv, ⟨transcendental_coord V X _ hv.z_cofinite,
    transcendental_coord V X _ hv.w_cofinite, fun i => row_of_eventually V X _ _ ?_⟩⟩
  exact hv.eventually_of_prefix (i+1) (trueRow i)

/-- Cardinal-prefix entry point. `P i (r,b)` is the actual marked adjacency/test, not its
polynomial relaxation. It holds `V`-eventually for every `i` by `Supported.test`.
For globally finite fibers instead of per-window injectivity, use `exists_generic_column`
with `escapes_of_finite_fibers`. -/
theorem exists_generic_of_prefixMany (window : R → Finset B) (P : ℕ → R × B → Prop)
    (h : PrefixMany U (truePrefix window P))
    (hz : ∀ r, Set.InjOn (fun b => X .z (r,b)) (window r))
    (hw : ∀ r, Set.InjOn (fun b => X .w (r,b)) (window r))
    (a : ℕ → Pin F) (A : ℕ → Finset F)
    (trueRow : ∀ i, ∀ᶠ r in U, ∀ b ∈ window r, P i (r,b) → Row (a i) (A i) (fun s => X s (r,b))) :
    ∃ V, Supported U (truePrefix window P) (X .z) (X .w) V ∧ Realization a A (coord V X) := by
  apply exists_generic_column (fun _ _ hij => .of_forall fun r => truePrefix_antitone window P r hij)
    (escapes_of_injOn h window (fun _ _ _ hb => (mem_truePrefix.mp hb).1) hz hw)
  intro i
  filter_upwards [trueRow i] with r hi
  intro b hb
  obtain ⟨hw, hP⟩ := mem_truePrefix.mp hb
  exact hi b hw (hP i (Nat.lt_succ_self i))

/-- If a true prefix excludes the fixed unit `(z-o)(w-o')=1` then the generic point is
outside this unit in the finitely generated field, not merely outside a set of labels. -/
theorem Supported.off_unit {V} (hv : Supported U H (X .z) (X .w) V) (k : ℕ) (o o' : F)
    (outside : ∀ᶠ r in U, ∀ b ∈ H k r, (X .z (r,b) - o) * (X .w (r,b) - o') ≠ 1) :
    (coord V X .z - algebraMap F (generated V X) o) *
      (coord V X .w - algebraMap F (generated V X) o') ≠ 1 := by
  let p : MvPolynomial (Slot M) F :=
    (MvPolynomial.X .z - MvPolynomial.C o) * (MvPolynomial.X .w - MvPolynomial.C o')
  have h := hv.eventually_of_prefix (P := fun x => (X .z x - o) * (X .w x - o') ≠ 1) k outside
  simpa [p] using (aeval_ne_iff V X p 1).2 (by simpa [p] using h)

end Column

end
end Erdos104.ColGeneric25
