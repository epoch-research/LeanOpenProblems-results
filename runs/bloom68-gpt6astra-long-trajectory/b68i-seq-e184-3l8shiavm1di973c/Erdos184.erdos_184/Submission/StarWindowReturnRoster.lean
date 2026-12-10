import Submission.StarWindowReturnClassification

/-!
# A complete paired original-request roster and supported normal return table

Every retained original atom contributes exactly its two original port
requests. A fixed finite equivalence enumerates these requests. The mate of a
request is the OTHER port of the SAME original atom; when that mate has
already been processed, its actual chosen endpoint is excluded. No order of
left/right requests, independence, or pairwise path existence is assumed.
Positive support of the actual normal history law constructs all literal
return pairs simultaneously, with global fresh-edge disjointness.
-/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
open SimpleGraph
open scoped BigOperators Classical
noncomputable section
namespace StarWindowReturn
open StarWindowAtom StarWindowFiniteKernel
variable {V H : Type*} [Fintype V] [DecidableEq V] [DecidableEq H]
variable {G : SimpleGraph V} {S : Finset V} {P : Partition G S}

namespace Roster
variable (D : Finset P.atoms)
abbrev size : ℕ := Fintype.card (D × Bool)

def enumeration : Fin (size D) ≃ D × Bool := (Fintype.equivFin (D × Bool)).symm

def position (a : D) (b : Bool) : Fin (size D) := (enumeration D).symm (a, b)

def request (i : Fin (size D)) : P.Request := ((enumeration D i).1.val, (enumeration D i).2)

def origin (i : Fin (size D)) : V := P.requestPort (request D i)

def source (i : Fin (size D)) : V := P.requestSource (request D i)

def otherPort (i : Fin (size D)) : V := (enumeration D i).1.val.val.port (!(enumeration D i).2)

def mate (i : Fin (size D)) : Fin (size D) :=
  position D (enumeration D i).1 (!(enumeration D i).2)

@[simp] lemma enumeration_position (a : D) (b : Bool) : enumeration D (position D a b) = (a, b) :=
  (enumeration D).apply_symm_apply _

@[simp] lemma request_position (a : D) (b : Bool) : request D (position D a b) = (a.val, b) := by
  simp [request]

@[simp] lemma origin_position (a : D) (b : Bool) : origin D (position D a b) = a.val.val.port b := by
  simp [origin, Partition.requestPort]

@[simp] lemma otherPort_position (a : D) (b : Bool) : otherPort D (position D a b) = a.val.val.port (!b) := by
  simp [otherPort]

@[simp] lemma mate_position (a : D) (b : Bool) : mate D (position D a b) = position D a (!b) := by simp [mate]

lemma position_injective : Function.Injective (fun z : D × Bool => position D z.1 z.2) :=
  (enumeration D).symm.injective

lemma request_injective : Function.Injective (request D) := by
  intro i j hij
  apply (enumeration D).injective
  exact Prod.ext (Subtype.ext (congrArg Prod.fst hij)) (congrArg (fun r : P.Request => r.2) hij)

/-- The at-most-one already chosen mate is the actual first new endpoint. -/
def firstEndpoint (i : Fin (size D)) (h : History V i.val) : Option V :=
  if hlt : (mate D i).val < i.val then some (h ⟨(mate D i).val, hlt⟩) else none

/-- Literal raw row counts, from ownership of the original port-source edges. -/
lemma row_count (rows : V → Finset V)
    (hrow : ∀ i, source D i ∈ rows (origin D i)) (x : V) :
    (Finset.univ.filter fun i => origin D i = x).card ≤ selectedCount S (rows x) := by
  apply Finset.card_le_card_of_injOn (source D)
  · intro i hi
    have hx := (Finset.mem_filter.mp hi).2
    exact Finset.mem_inter.mpr ⟨hx ▸ hrow i, (P.request_geometry (request D i)).2.2.1⟩
  · intro i hi j hj hs
    apply request_injective D
    apply P.requestEdge_injective
    have hp : origin D i = origin D j := (Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm
    change s(origin D i, source D i) = s(origin D j, source D j)
    rw [hp, hs]

/-- Excluding the literal earlier mate forces the two returned endpoints to
be distinct, whichever port happens to come first in the fixed enumeration. -/
lemma targets_distinct (h : History V (size D))
    (havoid : ∀ i, h i ∉ (firstEndpoint D i (historyPrefix h i.val i.isLt.le)).toFinset) (a : D) :
    h (position D a false) ≠ h (position D a true) := by
  let i := position D a false
  let j := position D a true
  have hij : i ≠ j := by
    intro he
    have hh := congrArg (enumeration D) he
    have : false = true := congrArg Prod.snd (by simpa only [i, j, enumeration_position] using hh : (a, false) = (a, true))
    cases this
  rcases lt_trichotomy i.val j.val with hlt | he | hgt
  · have hm : mate D j = i := by simp [i, j]
    have hchoice := havoid j
    simp only [firstEndpoint, hm, dif_pos hlt, Option.toFinset_some, Finset.mem_singleton] at hchoice
    exact Ne.symm hchoice
  · exact (hij (Fin.ext he)).elim
  · have hm : mate D i = j := by simp [i, j]
    have hchoice := havoid i
    simp only [firstEndpoint, hm, dif_pos hgt, Option.toFinset_some, Finset.mem_singleton] at hchoice
    exact hchoice
end Roster

variable (G : SimpleGraph V) (A S X : Finset V) (home : V → Option H)
variable (B : Atomization G S (retainedCross G S X home) (reservationRow G S X home) (spokeClass X home))
variable (D : Finset B.partition.atoms)

/-- Complete normal roster, not merely independent two-return marginals. -/
def normalRosterKernel (fallback : V) := normalScheduleKernel G A S home
  (Roster.origin D) (Roster.otherPort D) (Roster.firstEndpoint D) fallback

lemma normal_roster_rows (hSA : S ⊆ A)
    (hkind : ∀ a ∈ D, kind G S X home a.val = .normal) (i : Fin (Roster.size D)) :
    Roster.source D i ∈ externalAnchors G A home (Roster.origin D i) := by
  let e := Roster.enumeration D i
  have hg := B.partition.request_geometry (e.1.val, e.2)
  have hx := constructed_normal_ports G S X home B e.1.val.property (hkind e.1.val e.1.property) e.2
  exact (mem_externalAnchors G A home _ _).mpr ⟨hg.1, hSA hg.2.2.1, Ne.symm hx.2⟩

lemma normal_roster_available (hSA : S ⊆ A)
    (hkind : ∀ a ∈ D, kind G S X home a.val = .normal)
    (hgood : ∀ a ∈ D, ∀ b, ¬StarWindowBernoulli.bad (externalAnchors G A home (a.val.port b)).card
      (selectedCount S (externalAnchors G A home (a.val.port b))))
    (fallback : V) (h : History V (Roster.size D))
    (hh : 0 < (historyLaw (normalRosterKernel G A S X home B D fallback) (Roster.size D)).weight h)
    (i : Fin (Roster.size D)) : h i ∈ available (normalRow G A home (Roster.origin D i)) S
      (priorTargets (Roster.origin D) i (historyPrefix h i.val i.isLt.le)) (Roster.otherPort D i)
      (Roster.firstEndpoint D i (historyPrefix h i.val i.isLt.le)) := by
  apply schedule_history_available G A S home (Roster.origin D) (Roster.otherPort D) (Roster.firstEndpoint D) fallback
  · intro j
    exact hgood (Roster.enumeration D j).1.val (Roster.enumeration D j).1.property (Roster.enumeration D j).2
  · exact Roster.row_count D _ (normal_roster_rows G A S X home B D hSA hkind)
  · exact hh

/-- The positive complete history computes EVERY actual normal return pair. -/
def normalRosterPair (hSA : S ⊆ A)
    (hkind : ∀ a ∈ D, kind G S X home a.val = .normal)
    (hgood : ∀ a ∈ D, ∀ b, ¬StarWindowBernoulli.bad (externalAnchors G A home (a.val.port b)).card
      (selectedCount S (externalAnchors G A home (a.val.port b))))
    (fallback : V) (h : History V (Roster.size D))
    (hh : 0 < (historyLaw (normalRosterKernel G A S X home B D fallback) (Roster.size D)).weight h) (a : D) :
    ReturnPair G S home a.val.val := by
  have hav := normal_roster_available G A S X home B D hSA hkind hgood fallback h hh
  have hl := (mem_available _ _ _ _ _ _).mp (hav (Roster.position D a false))
  have hr := (mem_available _ _ _ _ _ _).mp (hav (Roster.position D a true))
  have hlg := normalRow_geometry G A home hl.1
  have hrg := normalRow_geometry G A home hr.1
  refine ⟨h (Roster.position D a false), h (Roster.position D a true), ?_, ?_, hl.2.1, hr.2.1,
    ?_, ?_, Roster.targets_distinct D h (fun i => ((mem_available _ _ _ _ _ _).mp (hav i)).2.2.2.2) a, ?_, ?_⟩
  · simpa [Shape.port] using hlg.1
  · simpa [Shape.port] using hrg.1
  · simpa [Shape.port] using hl.2.2.2.1
  · simpa [Shape.port] using hr.2.2.2.1
  · simpa [Shape.port] using hlg.2.2
  · simpa [Shape.port] using hrg.2.2

lemma normalRosterPair_rows (hSA : S ⊆ A)
    (hkind : ∀ a ∈ D, kind G S X home a.val = .normal)
    (hgood : ∀ a ∈ D, ∀ b, ¬StarWindowBernoulli.bad (externalAnchors G A home (a.val.port b)).card
      (selectedCount S (externalAnchors G A home (a.val.port b))))
    (fallback : V) (h : History V (Roster.size D))
    (hh : 0 < (historyLaw (normalRosterKernel G A S X home B D fallback) (Roster.size D)).weight h) (a : D) :
    (normalRosterPair G A S X home B D hSA hkind hgood fallback h hh a).left ∈ normalRow G A home a.val.val.left ∧
    (normalRosterPair G A S X home B D hSA hkind hgood fallback h hh a).right ∈ normalRow G A home a.val.val.right := by
  have hav := normal_roster_available G A S X home B D hSA hkind hgood fallback h hh
  exact ⟨by simpa [normalRosterPair, Shape.port] using ((mem_available _ _ _ _ _ _).mp (hav (Roster.position D a false))).1,
    by simpa [normalRosterPair, Shape.port] using ((mem_available _ _ _ _ _ _).mp (hav (Roster.position D a true))).1⟩

/-- All actual undirected fresh return edges in the normal table are distinct. -/
theorem normal_roster_edges_injective (hSA : S ⊆ A)
    (hkind : ∀ a ∈ D, kind G S X home a.val = .normal)
    (hgood : ∀ a ∈ D, ∀ b, ¬StarWindowBernoulli.bad (externalAnchors G A home (a.val.port b)).card
      (selectedCount S (externalAnchors G A home (a.val.port b))))
    (fallback : V) (h : History V (Roster.size D))
    (hh : 0 < (historyLaw (normalRosterKernel G A S X home B D fallback) (Roster.size D)).weight h) :
    Function.Injective (fun i => s(Roster.origin D i, h i)) := by
  apply schedule_history_edges_injective G A S home (Roster.origin D) (Roster.otherPort D) (Roster.firstEndpoint D) fallback
  · intro j
    exact hgood (Roster.enumeration D j).1.val (Roster.enumeration D j).1.property (Roster.enumeration D j).2
  · exact Roster.row_count D _ (normal_roster_rows G A S X home B D hSA hkind)
  · exact hh
end StarWindowReturn
