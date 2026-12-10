import Submission.Checks.WireAtomSetupClient
import Submission.StarWire.ChosenCopy

/-! # Containment of the ordinary wire graph in certified hosts -/

namespace Erdos713.WireCheap

open Filter SimpleGraph

/-- At the fixed base `131072`, every sufficiently large certified host contains `L`. -/
theorem eventually_contains_L : ∀ᶠ n : ℕ in atTop,
    ∀ (G : SimpleGraph (Fin n)) (A B : Finset (Fin n)),
      Nonempty (Supply G A B 131072) → WireGraph.L ⊑ G := by
  filter_upwards [WireAtomSetupClient.eventually_hbad] with n hn
  rintro G A B ⟨C⟩
  obtain ⟨S, h⟩ := C.exists_atom_sublink le_rfl
  exact ChosenCopy.copyL C.disj h.sub h.caps h.wide (WireAtomSetupClient.bad S) h.pos
    (hn h) (foot := fun _ _ => ∅) (by intro j m; simp [WireAtomSetupClient.bad])

/-- The copy rule common to the record-supply and pure-power front ends. -/
theorem hcopy : ∃ base : ℝ, ∀ᶠ n : ℕ in atTop,
    ∀ (G : SimpleGraph (Fin n)) (A B : Finset (Fin n)),
      Nonempty (Supply G A B base) → WireGraph.L ⊑ G :=
  ⟨131072, eventually_contains_L⟩

end Erdos713.WireCheap
