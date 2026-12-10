import Submission.WireTransfer.JointProjection
import Submission.WireTransfer.Trial

/-! # Trial adapter and the sole collision charge for joint realizations

No bad-input or frame-fiber estimates are reproved here. `card_clash_le` and
`card_clash_all_le` simply restrict the upstream genericity estimates to the
trials with genuine macro witnesses exhibiting a clash.
-/

namespace Erdos713.WT.JP

open WGeo

variable {P : Type*} [Fintype P] {q : ℕ} (G : Plane P q)

theorem defined_iff_trial (a : G.Trial) :
    TerminalDefined G a.1 a.2.2.1 ↔ G.UZDefined a ∧ G.TipDefined a :=
  ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2.2, h.2.2.1⟩, fun h => ⟨h.1.1, h.1.2, h.2.2, h.2.1⟩⟩

/-- Adapter from the exact predicates used by the terminal second-moment
experiment. The returned `h` and `tip` are its canonical computed labels. -/
noncomputable def trialLookup (a : G.Trial) (hu : G.UZDefined a) (ht : G.TipDefined a) : Lookup a.1 a.2.2.1 :=
  lookupOfDefined G a.1 a.2.2.1 ((defined_iff_trial G a).mpr ⟨hu, ht⟩)

@[simp] theorem trialLookup_h (a : G.Trial) (hu : G.UZDefined a) (ht : G.TipDefined a) :
    (trialLookup G a hu ht).h = Plane.Trial.h G a := rfl

@[simp] theorem trialLookup_tip (a : G.Trial) (hu : G.UZDefined a) (ht : G.TipDefined a) :
    (trialLookup G a hu ht).tip = Plane.Trial.tip G a := rfl

/-- Literal finite-sample constructor if the seven realizations are already
indexed by a single `Fin 7`. No choices/reindexings of named leaves are made. -/
noncomputable def familyOfTrial (a : G.Trial) (hu : G.UZDefined a) (ht : G.TipDefined a)
    (m : Fin 7 → Macro G.I)
    (em : ∀ j, (m j).input = inputs G a.1 a.2.1 a.2.2.1 a.2.2.2
      ((defined_iff_trial G a).mpr ⟨hu, ht⟩) j) :
    Family a.1 a.2.1 a.2.2.1 a.2.2.2 (trialLookup G a hu ht) where
  sec := fun s => m s.castSucc
  term := m (Fin.last 6)
  sec_input := fun s => (em s.castSucc).trans (inputs_sec ..)
  term_input := (em (Fin.last 6)).trans (inputs_terminal ..)

/-- A sample with *some actual family* exhibiting an ordinary label collision.
Undefined lookups and bad/nonexistent macros are not charged as clashes. -/
def Clash (F : Frame G.I) (r U V : P) : Prop :=
  ∃ (T : Lookup F U) (K : Family F r U V T), ¬K.data.Ordinary

theorem not_clash_of_generic {F : Frame G.I} {r U V : P}
    (hi : ∀ p, ¬G.I p p) (hg : G.ProjGeneric F r U V) : ¬Clash G F r U V := by
  rintro ⟨_, K, h⟩; exact h (G.ordinary_of_projGeneric hi hg K.data)

private theorem restrict_card {A : Type*} [Fintype A] (S T : A → Prop) (h : ∀ a, S a → T a) :
    Nat.card {a // S a} ≤ Nat.card {a // T a} := by
  classical simpa only [Nat.card_eq_fintype_card] using Fintype.card_subtype_mono S T h

/-- Fixed-frame loss for the actual joint-assembly event. Pure restriction of
`card_proj_collision_le`, so there is no extra constant per macro. -/
theorem card_clash_le (F : Frame G.I) (hi : ∀ p, ¬G.I p p) (hq : 1 ≤ q) (hn : Fintype.card P ≤ q^2) :
    Nat.card {t : P × P × P // Clash G F t.1 t.2.1 t.2.2} ≤ 454*q^5 :=
  (restrict_card _ _ (fun _ ⟨_, K, h⟩ => ⟨K.data, h⟩)).trans (G.card_proj_collision_le F hi hq hn)

/-- Global collision charge on the actual finite trial space, independently
of how the selected frame and good macros are distributed. -/
theorem card_clash_all_le (hi : ∀ p, ¬G.I p p) (hq : 1 ≤ q) (hn : Fintype.card P ≤ q^2) :
    Nat.card {a : G.Trial // Clash G a.1 a.2.1 a.2.2.1 a.2.2.2} ≤ 454*q^13 :=
  (restrict_card _ _ (fun _ h hg => not_clash_of_generic G hi hg h)).trans (G.card_proj_nongeneric_all_le hq hn)

end Erdos713.WT.JP
