import Submission.StarWindowParityColor
import Submission.StarWindowHostGeometry

/-!
# Host-major mergers and the RETAINED endpoint-host quotient

Only endpoint hosts enter the quotient relation. Shadow vertices have no
argument in this definition and cannot identify hosts. A visit merges all
current classes carrying an endpoint in its active host. Previously merged
classes never split. After every host is visited, the classes are exactly
the components of the retained endpoint-host multigraph (isolates excluded).
-/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
open SimpleGraph
open scoped BigOperators Classical
noncomputable section
namespace StarWindowSweep
variable {I H K : Type*} [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H]
variable (ends : I → Bool → H)

/-- This relation contains endpoint incidences only. -/
def SharesHost (i j : I) : Prop := ∃ b c, ends i b = ends j c

def endpointSetoid : Setoid I where
  r := Relation.EqvGen (SharesHost ends)
  iseqv := ⟨fun i => Relation.EqvGen.refl i,
    fun h => Relation.EqvGen.symm _ _ h,
    fun h1 h2 => Relation.EqvGen.trans _ _ _ h1 h2⟩

lemma shares_related {i j : I} (b c : Bool) (h : ends i b = ends j c) :
    (endpointSetoid ends).r i j := Relation.EqvGen.rel _ _ ⟨b, c, h⟩

/-- A current class is touched when it contains an ENDPOINT at h. The physical
adapter proves equivalence with containing a released connector edge. -/
def ClassTouches (r : Setoid I) (h : H) (i : I) : Prop :=
  ∃ j, r.r i j ∧ ∃ b, ends j b = h

lemma touches_congr (r : Setoid I) (h : H) {i j : I} (hij : r.r i j) :
    ClassTouches ends r h i ↔ ClassTouches ends r h j := by
  constructor
  · rintro ⟨k, hik, hk⟩; exact ⟨k, r.trans (r.symm hij) hik, hk⟩
  · rintro ⟨k, hjk, hk⟩; exact ⟨k, r.trans hij hjk, hk⟩

/-- Exactly one block merger, retaining all old equivalences. -/
def visit (r : Setoid I) (h : H) : Setoid I where
  r i j := r.r i j ∨ (ClassTouches ends r h i ∧ ClassTouches ends r h j)
  iseqv := {
    refl := fun _ => Or.inl (r.refl _)
    symm := fun hij => hij.elim (fun h => Or.inl (r.symm h)) (fun h => Or.inr h.symm)
    trans := by
      intro i j k hij hjk
      rcases hij with hij | ⟨hi, hj⟩ <;> rcases hjk with hjk | ⟨hj', hk⟩
      · exact Or.inl (r.trans hij hjk)
      · exact Or.inr ⟨(touches_congr ends r h hij).mpr hj', hk⟩
      · exact Or.inr ⟨hi, (touches_congr ends r h hjk).mp hj⟩
      · exact Or.inr ⟨hi, hk⟩ }

lemma visit_monotone (r : Setoid I) (h : H) : r ≤ visit ends r h := fun _ _ hij => Or.inl hij

lemma visit_consolidates (r : Setoid I) (h : H) {i j : I} {b c : Bool}
    (hi : ends i b = h) (hj : ends j c = h) : (visit ends r h).r i j :=
  Or.inr ⟨⟨i, r.refl i, b, hi⟩, ⟨j, r.refl j, c, hj⟩⟩

lemma visit_no_cross_component (r : Setoid I) (h : H) (hr : r ≤ endpointSetoid ends) :
    visit ends r h ≤ endpointSetoid ends := by
  intro i j hij
  rcases hij with hij | ⟨⟨i', hii', b, hi'⟩, ⟨j', hjj', c, hj'⟩⟩
  · exact hr hij
  · exact (endpointSetoid ends).trans (hr hii')
      ((endpointSetoid ends).trans (shares_related ends b c (hi'.trans hj'.symm))
        ((endpointSetoid ends).symm (hr hjj')))

/-- The host order may contain repeats. Completeness, not a unique order, is
what is needed for final consolidation. -/
def sweep (r : Setoid I) (hosts : List H) : Setoid I := hosts.foldl (visit ends) r

lemma sweep_monotone (r : Setoid I) (hosts : List H) : r ≤ sweep ends r hosts := by
  induction hosts generalizing r with
  | nil => exact le_rfl
  | cons h hs ih => exact (visit_monotone ends r h).trans (ih _)

lemma sweep_no_cross_component (r : Setoid I) (hosts : List H) (hr : r ≤ endpointSetoid ends) :
    sweep ends r hosts ≤ endpointSetoid ends := by
  induction hosts generalizing r with
  | nil => exact hr
  | cons h hs ih => exact ih _ (visit_no_cross_component ends r h hr)

lemma sweep_consolidates (r : Setoid I) (hosts : List H) {h : H} (hh : h ∈ hosts)
    {i j : I} {b c : Bool} (hi : ends i b = h) (hj : ends j c = h) :
    (sweep ends r hosts).r i j := by
  induction hosts generalizing r with
  | nil => simp at hh
  | cons h' hs ih =>
    rcases List.mem_cons.mp hh with rfl | hh
    · exact sweep_monotone ends (visit ends r h) hs (visit_consolidates ends r h hi hj)
    · exact ih (visit ends r h') hh

/-- Exact final quotient, not merely a bound on a surrogate tour count. -/
theorem sweep_eq_endpointSetoid (r : Setoid I) (hosts : List H)
    (hr : r ≤ endpointSetoid ends) (hall : ∀ h, h ∈ hosts) :
    sweep ends r hosts = endpointSetoid ends := by
  apply le_antisymm (sweep_no_cross_component ends r hosts hr)
  intro i j hij
  induction hij with
  | rel i j hij =>
    obtain ⟨b, c, he⟩ := hij
    exact sweep_consolidates ends r hosts (hall (ends i b)) rfl he.symm
  | refl i => exact (sweep ends r hosts).refl i
  | symm _ _ _ ih => exact (sweep ends r hosts).symm ih
  | trans _ _ _ _ _ ih1 ih2 => exact (sweep ends r hosts).trans ih1 ih2

/-- Nonloop support of the RETAINED endpoint-host multigraph. Loops survive
in the active component list even though a simple graph has no loop edges. -/
def quotientGraph : SimpleGraph H := StarWindowParityColor.supportGraph
  (fun i => ends i false) (fun i => ends i true) Finset.univ

lemma atom_hosts_reachable (i : I) (b c : Bool) :
    (quotientGraph ends).Reachable (ends i b) (ends i c) := by
  have h : (quotientGraph ends).Reachable (ends i false) (ends i true) := by
    by_cases he : ends i false = ends i true
    · rw [he]
    · exact (show (quotientGraph ends).Adj (ends i false) (ends i true) from
        ⟨he, i, Finset.mem_univ _, rfl⟩).reachable
  cases b <;> cases c
  · exact .rfl
  · exact h
  · exact h.symm
  · exact .rfl

lemma related_reachable {i j : I} (h : (endpointSetoid ends).r i j) :
    (quotientGraph ends).Reachable (ends i false) (ends j false) := by
  induction h with
  | rel i j h =>
    obtain ⟨b, c, hbc⟩ := h
    exact (atom_hosts_reachable ends i false b).trans (hbc ▸ atom_hosts_reachable ends j c false)
  | refl => exact .rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

lemma reachable_related {i j : I}
    (h : (quotientGraph ends).Reachable (ends i false) (ends j false)) :
    (endpointSetoid ends).r i j := by
  have aux {x : H} (hx : Relation.ReflTransGen (quotientGraph ends).Adj (ends i false) x) :
      ∃ k b, ends k b = x ∧ (endpointSetoid ends).r i k := by
    induction hx with
    | refl => exact ⟨i, false, rfl, (endpointSetoid ends).refl i⟩
    | @tail x y _ hxy ih =>
      obtain ⟨k, b, hk, hik⟩ := ih
      obtain ⟨_, a, _, ha⟩ := hxy
      rcases Sym2.eq_iff.mp ha with ⟨ha0, ha1⟩ | ⟨ha0, ha1⟩
      · exact ⟨a, true, ha1, (endpointSetoid ends).trans hik (shares_related ends b false (hk.trans ha0.symm))⟩
      · exact ⟨a, false, ha0, (endpointSetoid ends).trans hik (shares_related ends b true (hk.trans ha1.symm))⟩
  obtain ⟨k, b, hk, hik⟩ := aux ((reachable_iff_reflTransGen _ _).mp h)
  exact (endpointSetoid ends).trans hik (shares_related ends b false hk)

lemma related_iff_reachable (i j : I) : (endpointSetoid ends).r i j ↔
    (quotientGraph ends).Reachable (ends i false) (ends j false) :=
  ⟨related_reachable ends, reachable_related ends⟩

/-- Components with retained atoms, NOT all isolated host labels. -/
def retainedComponents : Finset (quotientGraph ends).ConnectedComponent :=
  Finset.univ.image fun i : I => (quotientGraph ends).connectedComponentMk (ends i false)

def classComponent : Quotient (endpointSetoid ends) → retainedComponents ends :=
  Quotient.lift (fun i => ⟨(quotientGraph ends).connectedComponentMk (ends i false),
    Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩)
    (by intro i j hij; exact Subtype.ext (ConnectedComponent.sound (related_reachable ends hij)))

lemma classComponent_bijective : Function.Bijective (classComponent ends) := by
  constructor
  · intro x y h
    induction x using Quotient.inductionOn with | _ i =>
      induction y using Quotient.inductionOn with | _ j =>
        apply Quotient.sound
        apply reachable_related ends
        exact ConnectedComponent.exact (congrArg Subtype.val h)
  · rintro ⟨c, hc⟩
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hc
    exact ⟨Quotient.mk _ i, rfl⟩

/-- The number of merged atom classes is exactly the actual retained quotient
component count, with loop-only components included. -/
theorem quotient_card : Fintype.card (Quotient (endpointSetoid ends)) = (retainedComponents ends).card := by
  simpa using Fintype.card_congr (Equiv.ofBijective (classComponent ends) (classComponent_bijective ends))

/-- Charging a shared color by r hosts, rather than one global cycle. -/
theorem quotient_card_le_hosts : Fintype.card (Quotient (endpointSetoid ends)) ≤ Fintype.card H := by
  let pick : Quotient (endpointSetoid ends) → H := fun q => ends q.out false
  apply Fintype.card_le_of_injective pick
  intro x y h
  have he := Quotient.sound (shares_related ends false false h)
  simpa only [Quotient.out_eq] using he

/-- A private color lives at ONE source host; it costs at most one cycle. -/
theorem private_quotient_card_le_one (host : H) (h : ∀ i b, ends i b = host) :
    Fintype.card (Quotient (endpointSetoid ends)) ≤ 1 := by
  apply Fintype.card_le_one_iff_subsingleton.mpr
  refine ⟨?_⟩
  intro x y
  induction x using Quotient.inductionOn with | _ i =>
    induction y using Quotient.inductionOn with | _ j =>
      exact Quotient.sound (shares_related ends false false ((h i false).trans (h j false).symm))

section PhysicalOwners
variable {V : Type*} [Fintype V] {G : SimpleGraph V}
variable (F : StarWindowHost.CycleFamily G) (owner : I → F.pieces)

/-- Every counted cycle has mandatory material; surjectivity is the exact
no-connector-only-piece condition. -/
def ownerClassEquiv (onto : Function.Surjective owner)
    (hexact : ∀ i j, owner i = owner j ↔ (endpointSetoid ends).r i j) :
    Quotient (endpointSetoid ends) ≃ F.pieces :=
  Equiv.ofBijective (Quotient.lift owner (fun i j h => (hexact i j).mpr h)) (by
    constructor
    · intro x y h
      induction x using Quotient.inductionOn with | _ i =>
        induction y using Quotient.inductionOn with | _ j =>
          exact Quotient.sound ((hexact i j).mp h)
    · intro C
      obtain ⟨i, rfl⟩ := onto C
      exact ⟨Quotient.mk _ i, rfl⟩)

/-- Exact count of ACTUAL simple cycles, not quotient walks. -/
theorem physical_cycle_count (onto : Function.Surjective owner)
    (hexact : ∀ i j, owner i = owner j ↔ (endpointSetoid ends).r i j) :
    F.pieces.card = (retainedComponents ends).card := by
  have hc := Fintype.card_congr (ownerClassEquiv ends F owner onto hexact)
  rw [Fintype.card_coe] at hc
  exact hc.symm.trans (quotient_card ends)
end PhysicalOwners

/-- Separate private/shared palettes give the intended bill, never Q*r. -/
theorem palette_bill (m : H → ℕ) (q : ℕ)
    (privateCount : (h : H) → Fin (16 * m h) → ℕ) (sharedCount : Fin q → ℕ)
    (hp : ∀ h c, privateCount h c ≤ 1) (hs : ∀ c, sharedCount c ≤ Fintype.card H) :
    (∑ h, ∑ c, privateCount h c) + (∑ c, sharedCount c) ≤
      16 * (∑ h, m h) + q * Fintype.card H := by
  have hprivate : (∑ h, ∑ c, privateCount h c) ≤ 16 * (∑ h, m h) := by
    calc
      _ ≤ ∑ h, ∑ _c : Fin (16 * m h), 1 := Finset.sum_le_sum fun h _ =>
        Finset.sum_le_sum fun c _ => hp h c
      _ = _ := by simp [Finset.mul_sum]
  have hshared : (∑ c, sharedCount c) ≤ q * Fintype.card H := by
    calc
      _ ≤ ∑ _c : Fin q, Fintype.card H := Finset.sum_le_sum fun c _ => hs c
      _ = _ := by simp
  exact Nat.add_le_add hprivate hshared
end StarWindowSweep
