import Submission.StarWindowReturnAssembly
import Submission.StarWindowSourceExceptionalLaw

/-!
# Actual roster target counts dominate the complete emitted endpoint counts

The history count is a literal finite cardinality and equals the adapted
indicator partial sum. Each atom hitting a receiver is charged injectively to
one of its OWN two roster positions. Thus the two proved history tails really
bound the returned endpoint lists consumed by the complete-source and color
constructors; no abstract load field is substituted for this counting step.
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
open SimpleGraph
open scoped BigOperators Classical
noncomputable section
namespace StarWindowReturn
open StarWindowAtom StarWindowFiniteKernel StarWindowScalar
variable {V H J : Type*} [Fintype V] [DecidableEq V] [DecidableEq H] [DecidableEq J]
variable {G : SimpleGraph V} {S : Finset V} {P : Partition G S}

def targetCount {n : ℕ} (h : History V n) (y : V) : ℕ := (Finset.univ.filter fun i => h i = y).card

lemma partialSum_state (f : V → ℝ) (n : ℕ) (h : History V n) :
    partialSum (fun _ _ y => f y) n h = ∑ i, f (h i) := by
  induction n with
  | zero => simp [partialSum]
  | succ n ih =>
    rw [partialSum, ih, Fin.sum_univ_castSucc]
    rfl

lemma targetCount_eq_partialSum {n : ℕ} (h : History V n) (y : V) :
    (targetCount h y : ℝ) = partialSum (fun _ _ z => if z = y then 1 else 0) n h := by
  rw [partialSum_state]
  simp [targetCount]

namespace Roster
/-- An atom hitting a receiver owns a distinct one of its own two request
positions. The map is independent of the pairing/omission algorithm. -/
lemma hitting_le_targets (D : Finset P.atoms) (h : History V (size D)) (E : Finset J)
    (f : E → D) (hf : Function.Injective f) (targets : J → Finset V)
    (htargets : ∀ a : E, ∀ y ∈ targets a.val, ∃ b, h (position D (f a) b) = y) (y : V) :
    (E.filter fun a => y ∈ targets a).card ≤ targetCount h y := by
  let T := E.filter fun a => y ∈ targets a
  let toE (a : T) : E := ⟨a.val, (Finset.mem_filter.mp a.property).1⟩
  have hb : ∀ a : T, ∃ b, h (position D (f (toE a)) b) = y :=
    fun a => htargets (toE a) y (Finset.mem_filter.mp a.property).2
  choose b hb using hb
  let g : T → (Finset.univ.filter fun i => h i = y : Finset (Fin (size D))) := fun a =>
    ⟨position D (f (toE a)) (b a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb a⟩⟩
  have hg : Function.Injective g := by
    intro a c he
    have hp := congrArg Subtype.val he
    have hp' := congrArg (enumeration D) hp
    have heq : f (toE a) = f (toE c) := by simpa [g, enumeration_position] using congrArg Prod.fst hp'
    exact Subtype.ext (congrArg (fun x : E => x.val) (hf heq))
  have hc := Fintype.card_le_of_injective g hg
  simp only [Fintype.card_coe] at hc
  convert hc using 1 <;> congr!
end Roster

namespace Assembly.Run
variable {A S X : Finset V} {home : V → Option H}
variable {B : Atomization G S (retainedCross G S X home) (reservationRow G S X home) (spokeClass X home)}
variable {hhost : ∀ v ∈ S, ∃ j, home v = some j} {fallback : V}
variable (R : Run G A S X home B hhost fallback)

/-- Complete shared returned occurrences are charged to the ACTUAL normal run. -/
theorem normal_returned_count (hXA : Disjoint X A) (hSA : S ⊆ A) (y : V) :
    (R.frozen hXA hSA).returnedCount (R.frozen hXA hSA).sharedList y ≤ targetCount R.normalHistory y := by
  let F := R.frozen hXA hSA
  let E := F.sharedList
  let f : E → normal G A S X home B := fun a =>
    ⟨a.val.val, kept_normal G A S X home B a.val.property (Finset.mem_filter.mp a.property).2⟩
  have hf : Function.Injective f := by
    intro a b he
    exact Subtype.ext (Subtype.ext (congrArg (fun x : normal G A S X home B => x.val) he))
  apply Roster.hitting_le_targets (normal G A S X home B) R.normalHistory E f hf F.returned
  intro a z hz
  have hn : a.val.val ∈ normal G A S X home B := (f a).property
  have hret : F.returns a.val = some (R.normalPair hSA (f a)) := R.frozen_returns_normal hXA hSA a.val hn
  unfold Frozen.returned at hz
  rw [hret] at hz
  change z ∈ {R.normalHistory (Roster.position _ (f a) false), R.normalHistory (Roster.position _ (f a) true)} at hz
  rcases Finset.mem_insert.mp hz with hz | hz
  · exact ⟨false, hz.symm⟩
  · exact ⟨true, (Finset.mem_singleton.mp hz).symm⟩

/-- Complete exceptional returned occurrences are charged to their ACTUAL
source-private run, not to all source hosts times a global receiver bound. -/
theorem exceptional_returned_count (hXA : Disjoint X A) (hSA : S ⊆ A) (y : V) :
    (R.frozen hXA hSA).returnedCount (R.frozen hXA hSA).exceptionalList y ≤ targetCount R.exceptionalHistory y := by
  let F := R.frozen hXA hSA
  let E := F.exceptionalList
  let f : E → exceptional G A S X home B := fun a =>
    ⟨a.val.val, kept_exceptional G A S X home B a.val.property (Finset.mem_filter.mp a.property).2⟩
  have hf : Function.Injective f := by
    intro a b he
    exact Subtype.ext (Subtype.ext (congrArg (fun x : exceptional G A S X home B => x.val) he))
  apply Roster.hitting_le_targets (exceptional G A S X home B) R.exceptionalHistory E f hf F.returned
  intro a z hz
  have hx : a.val.val ∈ exceptional G A S X home B := (f a).property
  have hret : F.returns a.val = some (R.exceptionalPair hXA hSA (f a)) := R.frozen_returns_exceptional hXA hSA a.val hx
  unfold Frozen.returned at hz
  rw [hret] at hz
  change z ∈ {R.exceptionalHistory (Roster.position _ (f a) false), R.exceptionalHistory (Roster.position _ (f a) true)} at hz
  rcases Finset.mem_insert.mp hz with hz | hz
  · exact ⟨false, hz.symm⟩
  · exact ⟨true, (Finset.mem_singleton.mp hz).symm⟩
end Assembly.Run
end StarWindowReturn
