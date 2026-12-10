import Submission.WireAtomSetup
import Submission.WireGraph
import Submission.Checks.BinRarityClient

/-! Concrete seven-filter budget with the lengths and budget of `ChosenCopy.copyL`.
This client reuses the existing `seven` finite sum proof and the actual f337 selector.
It does not prove a new selection, rarity, or routing lemma. -/
namespace Erdos713.WireAtomSetupClient
open Finset Filter WireCheap WireAtomSetup WireRect StarAtom StarBip BinUse WireConflict
open scoped Classical

/-- Literal `BinUse` predicates with empty feet, for arbitrary shore equality decisions. -/
example {n : ℕ} {G : SimpleGraph (Fin n)} {A B : Finset (Fin n)} {C : Supply G A B 131072}
    {S : Links (↥A) (↥B)} [DecidableEq (Left S)] [DecidableEq (Right S)] (h : C.AtomBounds S) :
    SmallLoads univ (bip S).left
      (fun m z => z ∈ ordinaryLabels ((bip S).right m).val ∪ (∅ : Finset (Fin n)))
      (1/64) ((n : ℝ)^(-(0.01 : ℝ))) ∧
    SmallLoads univ (bip S).right
      (fun m z => z ∈ ordinaryLabels ((bip S).left m).val ∪ (∅ : Finset (Fin n)))
      (1/64) ((n : ℝ)^(-(0.01 : ℝ))) := by
  simpa only [union_empty] using And.intro (smallX h) (smallY h)

abbrev kWire (j : Fin 7) : ℕ := if j.val < 6 then 3997000 else 1999
abbrev KWire : ℕ := 239840008

private theorem period_eq (j : Fin 7) : Net.period (kWire j) - 1 = WireGraph.span j + 2 := by
  by_cases hj : j.val < 6 <;> simp [Net.period, kWire, WireGraph.span, hj]

/-- Actual tagged rejected atoms, using empty feet. This is the type `Bad j` in f363. -/
noncomputable abbrev bad {n : ℕ} {A B : Finset (Fin n)} (S : Links (↥A) (↥B)) (j : Fin 7) :=
  univ.filter fun m => ¬(bip S).Robust (vx S) (vy S) (fun _ => ∅) (WireGraph.span j + 2) KWire m

/-- Uniform in every supplied host of the given order; no external windows in the result. -/
theorem eventually_hbad : ∀ᶠ n : ℕ in atTop, ∀ {G : SimpleGraph (Fin n)} {A B : Finset (Fin n)}
    {C : Supply G A B 131072} {S : Links (↥A) (↥B)}, C.AtomBounds S →
    4 * ∑ j, (bad S j).card ≤ Fintype.card (F S) := by
  have hk (j : Fin 7) : 1999 ≤ kWire j := by unfold kWire; split <;> decide
  filter_upwards [BinRarityClient.windows 10 10 kWire (fun _ => KWire) (fun j => by have := hk j; omega)] with n wn
  intro G A B C S h
  let _ : DecidableEq (↥A ⊕ ↥B) := fun a b => Classical.propDecidable (a = b)
  let _ : DecidableEq (Left S) := fun a b => Classical.propDecidable (a = b)
  let _ : DecidableEq (Right S) := fun a b => Classical.propDecidable (a = b)
  have hu (m : F S) : ((bip S).own (vx S) (vy S) (fun _ => ∅) m).card ≤ 10 := by
    simpa only [Bip.own, union_empty, card_vx, card_vy] using
      card_union_le (vx S ((bip S).left m)) (vy S ((bip S).right m))
  simpa only [bad, period_eq] using BinRarityClient.seven kWire (fun _ => KWire) wn (bip S)
    (vx S) (vy S) (fun _ => ∅) (fun j => lt_of_lt_of_le (by decide : 0 < 1999) (hk j))
    h.edgeCap h.stateCap hu (by simp) (by simp)
    (by simpa only [union_empty] using tagged_smallX h)
    (by simpa only [union_empty] using tagged_smallY h)

/-- Direct use of the f337 selection on the *same* sublink, for arbitrary seven slot maps. -/
theorem eventually_selected : ∀ᶠ n : ℕ in atTop, ∀ {G : SimpleGraph (Fin n)} {A B : Finset (Fin n)}
    (C : Supply G A B 131072) (σ : Fin 7 → (Fin 4 ↪ Fin 8)),
    ∃ (S : Links (↥A) (↥B)), C.AtomBounds S ∧ ∃ (u : A) (v : B) (w : Fin 8 → ↥B × ↥A)
      (hw : w ∈ matchings (S u v) 8), ∀ j,
        (bip S).Robust (vx S) (vy S) (fun _ => ∅) (WireGraph.span j + 2) KWire
          (mkAtom S u v (w ∘ σ j) (comp_mem_matchings hw (σ j))) := by
  filter_upwards [eventually_hbad] with n hn
  intro G A B C σ
  obtain ⟨S, h⟩ := C.exists_atom_sublink le_rfl
  obtain ⟨u, v, w, hw, hg⟩ := exists_seven_good S _ h.caps h.wide σ (bad S) h.pos (hn h)
  exact ⟨S, h, u, v, w, hw, fun j => by simpa [bad] using hg j⟩

#print axioms WireAtomSetup.exists_setup
#print axioms WireAtomSetup.smallX
#print axioms WireAtomSetup.smallY
#print axioms eventually_hbad
#print axioms eventually_selected
end Erdos713.WireAtomSetupClient
