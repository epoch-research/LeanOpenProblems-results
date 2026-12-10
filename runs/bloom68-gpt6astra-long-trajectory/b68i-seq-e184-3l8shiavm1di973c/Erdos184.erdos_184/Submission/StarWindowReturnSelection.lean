import Submission.StarWindowReturnExceptionalHistory
import Submission.StarWindowAtomDebt

/-!
# The exact retained ORIGINAL atom lists and their actual return runs

Internal atoms are retained without adding edges. A normal or exceptional atom
is retained iff neither of its raw return rows is bad. Failed-cross and mixed
atoms are wholly omitted. These are computed finite sublists of the original
partition, not a selection/existence field. A `Run` consists of literal full
histories in the two constructed laws. Normalization proves a supported run
exists; no load test is claimed merely from this support statement.
-/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
open SimpleGraph
open scoped BigOperators Classical
noncomputable section
namespace StarWindowReturn.Assembly
open StarWindowAtom StarWindowFiniteKernel
variable {V H : Type*} [Fintype V] [DecidableEq V] [DecidableEq H]
variable (G : SimpleGraph V) (A S X : Finset V) (home : V → Option H)
variable (B : Atomization G S (retainedCross G S X home) (reservationRow G S X home) (spokeClass X home))

def internal : Finset B.partition.atoms := Finset.univ.filter fun a => kind G S X home a.val = .internal

def normal : Finset B.partition.atoms :=
  (Finset.univ.filter fun a => kind G S X home a.val = .normal) \ omittedNormal G S X home B A

def exceptional : Finset B.partition.atoms :=
  (Finset.univ.filter fun a => kind G S X home a.val = .exceptional) \ omittedExceptional G S X home B.partition A

def kept : Finset B.partition.atoms := internal G S X home B ∪ normal G A S X home B ∪ exceptional G A S X home B

def omitted : Finset B.partition.atoms := Finset.univ \ kept G A S X home B

lemma internal_kind {a : B.partition.atoms} (ha : a ∈ internal G S X home B) :
    kind G S X home a.val = .internal := (Finset.mem_filter.mp ha).2

lemma normal_kind {a : B.partition.atoms} (ha : a ∈ normal G A S X home B) :
    kind G S X home a.val = .normal := (Finset.mem_filter.mp (Finset.mem_sdiff.mp ha).1).2

lemma exceptional_kind {a : B.partition.atoms} (ha : a ∈ exceptional G A S X home B) :
    kind G S X home a.val = .exceptional := (Finset.mem_filter.mp (Finset.mem_sdiff.mp ha).1).2

lemma kept_kind {a : B.partition.atoms} (ha : a ∈ kept G A S X home B) :
    kind G S X home a.val = .internal ∨ kind G S X home a.val = .exceptional ∨ kind G S X home a.val = .normal := by
  rcases Finset.mem_union.mp ha with ha | ha
  · rcases Finset.mem_union.mp ha with ha | ha
    · exact Or.inl (internal_kind G S X home B ha)
    · exact Or.inr (Or.inr (normal_kind G A S X home B ha))
  · exact Or.inr (Or.inl (exceptional_kind G A S X home B ha))

lemma kept_internal {a : B.partition.atoms} (ha : a ∈ kept G A S X home B)
    (hk : kind G S X home a.val = .internal) : a ∈ internal G S X home B := by simp [internal, hk]

lemma kept_normal {a : B.partition.atoms} (ha : a ∈ kept G A S X home B)
    (hk : kind G S X home a.val = .normal) : a ∈ normal G A S X home B := by
  rcases Finset.mem_union.mp ha with ha | ha
  · rcases Finset.mem_union.mp ha with ha | ha
    · have hh := internal_kind G S X home B ha; simp [hk] at hh
    · exact ha
  · have hh := exceptional_kind G A S X home B ha; simp [hk] at hh

lemma kept_exceptional {a : B.partition.atoms} (ha : a ∈ kept G A S X home B)
    (hk : kind G S X home a.val = .exceptional) : a ∈ exceptional G A S X home B := by
  rcases Finset.mem_union.mp ha with ha | ha
  · rcases Finset.mem_union.mp ha with ha | ha
    · have hh := internal_kind G S X home B ha; simp [hk] at hh
    · have hh := normal_kind G A S X home B ha; simp [hk] at hh
  · exact ha

lemma normal_good {a : B.partition.atoms} (ha : a ∈ normal G A S X home B) (b : Bool) :
    ¬StarWindowBernoulli.bad (externalAnchors G A home (a.val.port b)).card
      (selectedCount S (externalAnchors G A home (a.val.port b))) := by
  have hn := (Finset.mem_sdiff.mp ha).2
  have hk := normal_kind G A S X home B ha
  intro hbad
  apply hn
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, hk, ?_⟩
  cases b
  · exact Or.inl hbad
  · exact Or.inr hbad

/-- Source host is read from the original selected interior, not its new target. -/
def sourceHost (hhost : ∀ v ∈ S, ∃ j, home v = some j) (a : B.partition.atoms) : H :=
  Classical.choose (hhost _ ((a.val.request_geometry (B.partition.valid _ a.property) false).2.2.1))

lemma sourceHost_eq (hhost : ∀ v ∈ S, ∃ j, home v = some j) (a : B.partition.atoms) :
    home (a.val.source false) = some (sourceHost G S X home B hhost a) :=
  Classical.choose_spec (hhost _ ((a.val.request_geometry (B.partition.valid _ a.property) false).2.2.1))

lemma exceptional_good (hhost : ∀ v ∈ S, ∃ j, home v = some j)
    {a : B.partition.atoms} (ha : a ∈ exceptional G A S X home B) (b : Bool) :
    ¬StarWindowBernoulli.bad (exceptionalRow G A home (sourceHost G S X home B hhost a) (a.val.port b)).card
      (selectedCount S (exceptionalRow G A home (sourceHost G S X home B hhost a) (a.val.port b))) := by
  have hn := (Finset.mem_sdiff.mp ha).2
  have hk := exceptional_kind G A S X home B ha
  intro hbad
  apply hn
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, hk, sourceHost G S X home B hhost a, sourceHost_eq G S X home B hhost a, ?_⟩
  cases b
  · exact Or.inl hbad
  · exact Or.inr hbad

/-- Exactly the entire original atoms omitted by the audited four causes. -/
lemma omitted_exact : omitted G A S X home B =
    (Finset.univ.filter fun a : B.partition.atoms => kind G S X home a.val = .mixed) ∪
      omittedCross G S X home B.partition ∪ omittedNormal G S X home B A ∪
      omittedExceptional G S X home B.partition A := by
  ext a
  simp only [omitted, kept, internal, normal, exceptional, omittedCross, omittedNormal, omittedExceptional,
    Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  cases hk : kind G S X home a.val <;> simp [hk, imp_iff_not_or]

variable (hhost : ∀ v ∈ S, ∃ j, home v = some j) (fallback : V)

def normalKernel := normalRosterKernel G A S X home B (normal G A S X home B) fallback

def exceptionalKernel := exceptionalRosterKernel G A S home X B (exceptional G A S X home B)
  (fun a => sourceHost G S X home B hhost a.val) fallback

/-- OUTPUT actual histories with literal positivity tests of the real kernels.
This record neither assumes a path nor asserts passing returned-load tests. -/
structure Run where
  normalHistory : History V (Roster.size (normal G A S X home B))
  normal_pos : 0 < (historyLaw (normalKernel G A S X home B fallback) (Roster.size (normal G A S X home B))).weight normalHistory
  exceptionalHistory : History V (Roster.size (exceptional G A S X home B))
  exceptional_pos : 0 < (historyLaw (exceptionalKernel G A S X home B hhost fallback) (Roster.size (exceptional G A S X home B))).weight exceptionalHistory

/-- Construct a supported physical run, using normalization of the real laws. -/
theorem exists_run : Nonempty (Run G A S X home B hhost fallback) := by
  obtain ⟨hN, hNpos⟩ := (historyLaw (normalKernel G A S X home B fallback)
    (Roster.size (normal G A S X home B))).exists_pos
  obtain ⟨hX, hXpos⟩ := (historyLaw (exceptionalKernel G A S X home B hhost fallback)
    (Roster.size (exceptional G A S X home B))).exists_pos
  exact ⟨⟨hN, hNpos, hX, hXpos⟩⟩
end StarWindowReturn.Assembly
