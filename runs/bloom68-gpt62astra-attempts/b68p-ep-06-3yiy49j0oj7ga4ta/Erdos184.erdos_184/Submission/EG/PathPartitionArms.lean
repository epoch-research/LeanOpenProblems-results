import Submission.EG.Defs

/-! # The augmenting chain of arm reversals

An ordered pair is an arm of a path at a pivot: its first coordinate is a
neighbour of the pivot; its second is the far end. The near coordinates are all
distinct. Starting from a missing neighbour, follow arms *backwards* until a
free end is found. The inductive call removes the arm just traversed.
-/
namespace EG.PathPartition

abbrev Arms := Multiset (ℕ × ℕ)

def turn (T : Finset ℕ) (a : ℕ × ℕ) : ℕ × ℕ := if a.1 ∈ T then a.swap else a

abbrev near (A : Arms) := A.map Prod.fst
abbrev far (A : Arms) := A.map Prod.snd

@[simp] theorem turn_empty (a : ℕ × ℕ) : turn ∅ a = a := by simp [turn]

/-- Flipping a collection of arms does not change the multiset of their two ends. -/
theorem turn_conserves (A : Arms) (T : Finset ℕ) :
    near (A.map (turn T)) + far (A.map (turn T)) = near A + far A := by
  induction A using Multiset.induction with
  | empty => simp
  | cons a A ih =>
    rcases a with ⟨w,v⟩
    simp only [near, far, Multiset.map_cons, Multiset.cons_add, Multiset.add_cons] at *
    by_cases h : w ∈ T <;> simp [turn, h, ih, -Multiset.map_map, Multiset.cons_swap]

/-- `F` is the multiset of available ends on paths missing the pivot. -/
theorem augment_arms (A : Arms) (F : Multiset ℕ) (v : ℕ)
    (hn : (near A).Nodup) (hv : v ∉ near A) (start : v ∈ F + far A)
    (supply : ∀ w ∈ near A, w ∈ F + far A) :
    ∃ T : Finset ℕ, ∃ t ∈ F, near (A.map (turn T)) + {t} = near A + {v} := by
  by_cases hfree : v ∈ F
  · exact ⟨∅, v, hfree, by simp [near, turn]⟩
  have hvf : v ∈ far A := (Multiset.mem_add.mp start).resolve_left hfree
  obtain ⟨⟨w,z⟩, ha, hz⟩ := Multiset.mem_map.mp hvf
  change z = v at hz; subst z
  obtain ⟨R, hA⟩ := Multiset.exists_cons_of_mem ha
  have hv' : v ≠ w ∧ v ∉ near R := by simpa [hA, near] using hv
  have hn' : w ∉ near R ∧ (near R).Nodup := by simpa [hA, near] using hn
  have sup' (x : ℕ) (hx : x ∈ near A) : x ∈ F + far R := by
    have hne : x ≠ v := fun h => hv (h ▸ hx)
    have := supply x hx
    simpa [hA, far, hne] using this
  obtain ⟨B, t, ht, hB⟩ := augment_arms R F w hn'.2 hn'.1
    (sup' _ (by simp [hA, near])) (fun x hx => sup' x (by simp [hA, near, hx]))
  have hmap : R.map (turn (insert w B)) = R.map (turn B) := by
    apply Multiset.map_congr rfl
    intro a ha
    have hne : a.1 ≠ w := fun h => hn'.1 (h ▸ Multiset.mem_map_of_mem Prod.fst ha)
    simp [turn, hne]
  refine ⟨insert w B, t, ht, ?_⟩
  rw [hA]; simp only [Multiset.map_cons, near, Multiset.cons_add, hmap]
  simp only [near] at hB
  change (turn (insert w B) (w,v)).1 ::ₘ (Multiset.map Prod.fst (R.map (turn B)) + {t}) = w ::ₘ (Multiset.map Prod.fst R + {v})
  rw [hB]; simp [turn, add_comm, Multiset.cons_swap]
termination_by A.card
decreasing_by simp [hA]

end EG.PathPartition
