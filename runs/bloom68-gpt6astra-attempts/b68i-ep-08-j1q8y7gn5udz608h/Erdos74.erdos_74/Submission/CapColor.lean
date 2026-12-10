import Submission.CapDefs

/-!
# Three-color extension from an annular cap

The colors on the retained prefix are unchanged. In an annular component the
next three levels receive the apex color, a color different from both it and
zero, and zero, respectively. Beyond the annulus the colors alternate zero and
one. No finiteness assumption is needed for this implication.
-/

namespace Erdos74Finite

open SimpleGraph

universe u
variable {V : Type u}

namespace CapColor

/-- A third color avoiding the given color and zero. -/
def third (a : Fin 3) : Fin 3 := if a = 1 then 2 else 1

lemma third_ne (a : Fin 3) : third a ≠ a := by
  unfold third
  split_ifs with h
  · subst a; decide
  · exact Ne.symm h

lemma third_ne_zero (a : Fin 3) : third a ≠ 0 := by
  unfold third
  split_ifs <;> decide

end CapColor

/-- Every three-coloring of a cap extends to the original levelled graph. -/
theorem cap_colorable (G : SimpleGraph V) (level : V → ℕ) {r : ℕ}
    (hlev : Levelled G level) (hr : 2 ≤ r) :
    (cap G level r).Colorable 3 → G.Colorable 3 := by
  classical
  rintro ⟨c⟩
  let alpha : V → Fin 3 := fun v =>
    c (.inr ((annulus G level r).connectedComponentMk v))
  let f : V → Fin 3 := fun v =>
    if hv : level v ≤ r then c (.inl ⟨v, hv⟩)
    else if level v = r + 1 then alpha v
    else if level v = r + 2 then CapColor.third (alpha v)
    else ⟨(level v - (r + 3)) % 2, by omega⟩
  have hpref (v : V) (hv : level v ≤ r) : f v = c (.inl ⟨v, hv⟩) := by
    simp [f, hv]
  have hfirst (v : V) (hv : level v = r + 1) : f v = alpha v := by
    simp [f, hv]
  have hsecond (v : V) (hv : level v = r + 2) :
      f v = CapColor.third (alpha v) := by
    simp [f, hv]
  have houter (v : V) (hv : r + 3 ≤ level v) :
      f v = ⟨(level v - (r + 3)) % 2, by omega⟩ := by
    have hn : ¬level v ≤ r := by omega
    have hne₁ : level v ≠ r + 1 := by omega
    have hne₂ : level v ≠ r + 2 := by omega
    simp [f, hn, hne₁, hne₂]
  have halpha {v w : V} (h : G.Adj v w)
      (hv₁ : r ≤ level v) (hv₂ : level v ≤ r + 3)
      (hw₁ : r ≤ level w) (hw₂ : level w ≤ r + 3) : alpha v = alpha w := by
    exact congrArg (fun C => c (.inr C))
      (ConnectedComponent.connectedComponentMk_eq_of_adj
        (show (annulus G level r).Adj v w from ⟨h, hv₁, hv₂, hw₁, hw₂⟩))
  have hforward {v w : V} (h : G.Adj v w) (hl : level v + 1 = level w) :
      f v ≠ f w := by
    by_cases hv : level v ≤ r
    · by_cases hw : level w ≤ r
      · rw [hpref v hv, hpref w hw]
        exact c.valid (show (cap G level r).Adj (.inl ⟨v, hv⟩) (.inl ⟨w, hw⟩) from h)
      · have hvr : level v = r := by omega
        have hwr : level w = r + 1 := by omega
        rw [hpref v hv, hfirst w hwr]
        exact c.valid (show (cap G level r).Adj (.inl ⟨v, hv⟩)
          (.inr ((annulus G level r).connectedComponentMk w)) from
          ⟨hvr, ConnectedComponent.connectedComponentMk_eq_of_adj
            (show (annulus G level r).Adj v w from
              ⟨h, by omega, by omega, by omega, by omega⟩)⟩)
    · by_cases hv₁ : level v = r + 1
      · have hw₂ : level w = r + 2 := by omega
        rw [hfirst v hv₁, hsecond w hw₂,
          halpha h (by omega) (by omega) (by omega) (by omega)]
        exact (CapColor.third_ne _).symm
      · by_cases hv₂ : level v = r + 2
        · have hw₃ : level w = r + 3 := by omega
          rw [hsecond v hv₂, houter w (by omega)]
          simpa [hw₃] using CapColor.third_ne_zero (alpha v)
        · rw [houter v (by omega), houter w (by omega)]
          intro heq
          have heq' := congrArg Fin.val heq
          dsimp at heq'
          omega
  refine ⟨Coloring.mk f ?_⟩
  intro v w h
  rcases hlev h with ⟨heq, hv⟩ | hl | hl
  · have hvr : level v ≤ r := by omega
    have hwr : level w ≤ r := by omega
    rw [hpref v hvr, hpref w hwr]
    exact c.valid (show (cap G level r).Adj (.inl ⟨v, hvr⟩) (.inl ⟨w, hwr⟩) from h)
  · exact hforward h hl
  · exact (hforward h.symm hl).symm

end Erdos74Finite
