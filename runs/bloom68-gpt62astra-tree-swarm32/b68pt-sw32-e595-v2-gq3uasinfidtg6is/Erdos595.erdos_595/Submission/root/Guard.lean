import Submission.HostClean
import Submission.CliqueRank

/-! A recursive guard ensures that prescribed backward neighborhoods cannot create a four-clique. -/

namespace E595Host

variable {V I : Type*} [LinearOrder I] [WellFoundedLT I]

/-- Prospective adjacency once the guards of the two ends have been determined. -/
private def guardedPair (lev : V → I) (want : V → Set V) (a b : V) (A B : Prop) : Prop :=
  (lev b < lev a ∧ b ∈ want a ∧ A) ∨ (lev a < lev b ∧ a ∈ want b ∧ B)

private def admissibleStep (lev : V → I) (want : V → Set V) (y : V)
    (old : ∀ x, lev x < lev y → Prop) : Prop :=
  ∀ a (ha : lev a < lev y), a ∈ want y →
    ∀ b (hb : lev b < lev y), b ∈ want y →
      ∀ d (hd : lev d < lev y), d ∈ want y →
        guardedPair lev want a b (old a ha) (old b hb) →
        guardedPair lev want a d (old a ha) (old d hd) →
        guardedPair lev want b d (old b hb) (old d hd) → False

private def admissible (lev : V → I) (want : V → Set V) (y : V) : Prop :=
  (InvImage.wf lev (wellFounded_lt (α := I))).fix (C := fun _ => Prop)
    (admissibleStep lev want) y

private theorem admissible_iff (lev : V → I) (want : V → Set V) (y : V) :
    admissible lev want y ↔ admissibleStep lev want y (fun v _ => admissible lev want v) :=
  Iff.of_eq (WellFounded.fix_eq _ _ _)

/-- A vertex gets its desired lower neighbors only when they do not span a triangle. -/
def guardGraph (lev : V → I) (want : V → Set V) : SimpleGraph V where
  Adj a b := guardedPair lev want a b (admissible lev want a) (admissible lev want b)
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun x h => by rcases h with h | h <;> exact (lt_irrefl (lev x)) h.1⟩

theorem guard_same (lev : V → I) (want : V → Set V) (a b : V) (h : lev a = lev b) :
    ¬ (guardGraph lev want).Adj a b := by
  rintro (h' | h')
  · exact (not_lt_of_ge h.le) h'.1
  · exact (not_lt_of_ge h.ge) h'.1

private theorem guard_earlier_data (lev : V → I) (want : V → Set V) {x y : V}
    (hxy : lev x < lev y) :
    (guardGraph lev want).Adj y x ↔ x ∈ want y ∧ admissible lev want y := by
  change ((_ ∧ _ ∧ _) ∨ (lev y < lev x ∧ _)) ↔ _
  simp [hxy, lt_asymm hxy]

theorem guard_earlier_iff (lev : V → I) (want : V → Set V) (x y : V) (hxy : lev x < lev y)
    (_lower : ∀ v ∈ want y, lev v < lev y) (hc : Clean (guardGraph lev want) (want y)) :
    (guardGraph lev want).Adj y x ↔ x ∈ want y := by
  have ho : admissible lev want y := (admissible_iff lev want y).2
    (fun a _ ha b _ hb d _ hd => hc a ha b hb d hd)
  rw [guard_earlier_data lev want hxy, and_iff_left ho]

theorem guard_cf4 (lev : V → I) (want : V → Set V) : (guardGraph lev want).CliqueFree 4 := by
  apply cf4_of_backTri (guardGraph lev want) lev (guard_same lev want)
  intro y a b d ha hb hd hya hyb hyd
  obtain ⟨hay, ho⟩ := (guard_earlier_data lev want ha).1 hya
  have hby := ((guard_earlier_data lev want hb).1 hyb).1
  have hdy := ((guard_earlier_data lev want hd).1 hyd).1
  exact (admissible_iff lev want y).1 ho a ha hay b hb hby d hd hdy

end E595Host
