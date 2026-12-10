import FormalConjecturesUtil
import FormalConjecturesForMathlib.Combinatorics.Ramsey.Diagonal

/-!
# A finite, deliberately non-sharp, three-uniform Ramsey bound

The only Ramsey input is the proved two-uniform binomial bound.  The recursion
below applies it to the link of one vertex.  No infinitary or compactness
principle, and no unproved Ramsey assertion, is used.
-/

namespace UpperBound

/-- Every sufficiently large vertex set has a monochromatic triple system of
one of the two prescribed sizes. Colors on non-three-element sets are ignored. -/
def HasTripleRamseyProperty (N s t : ℕ) : Prop :=
  ∀ {m : ℕ} (c : Finset (Fin m) → Bool) (V : Finset (Fin m)), N ≤ V.card →
    (∃ S ⊆ V, S.card = s ∧ ∀ e ⊆ S, e.card = 3 → c e = false) ∨
    (∃ S ⊆ V, S.card = t ∧ ∀ e ⊆ S, e.card = 3 → c e = true)

/-- A completely explicit (very large) recursive upper bound. -/
def tripleBound : ℕ → ℕ → ℕ
  | 0, _ => 0
  | _ + 1, 0 => 0
  | s + 1, t + 1 =>
      (tripleBound s (t + 1) + tripleBound (s + 1) t).choose
        (tripleBound s (t + 1)) + 1
termination_by s t => s + t

theorem triple_mono_insert {m : ℕ} {c : Finset (Fin m) → Bool}
    {S : Finset (Fin m)} {v : Fin m} {b : Bool}
    (hS : ∀ e ⊆ S, e.card = 3 → c e = b)
    (hv : ∀ e ⊆ S, e.card = 2 → c (insert v e) = b) :
    ∀ e ⊆ insert v S, e.card = 3 → c e = b := by
  classical
  intro e he hcard
  by_cases hve : v ∈ e
  · have hsub : e.erase v ⊆ S := by
      intro x hx
      rcases Finset.mem_insert.mp (he (Finset.mem_of_mem_erase hx)) with h | h
      · exact (Finset.ne_of_mem_erase hx h).elim
      · exact h
    have htwo : (e.erase v).card = 2 := by
      rw [Finset.card_erase_of_mem hve, hcard]
    simpa only [Finset.insert_erase hve] using hv _ hsub htwo
  · apply hS e ?_ hcard
    intro x hx
    rcases Finset.mem_insert.mp (he hx) with h | h
    · exact (hve (h ▸ hx)).elim
    · exact h

theorem HasTripleRamseyProperty.step {Ns Nt s t : ℕ}
    (hs : HasTripleRamseyProperty Ns s (t + 1))
    (ht : HasTripleRamseyProperty Nt (s + 1) t) :
    HasTripleRamseyProperty ((Ns + Nt).choose Ns + 1) (s + 1) (t + 1) := by
  classical
  intro m c V hV
  obtain ⟨v, hv⟩ : V.Nonempty := Finset.card_pos.mp (by omega)
  have hcard : (Ns + Nt).choose Ns ≤ (V.erase v).card := by
    rw [Finset.card_erase_of_mem hv]
    omega
  have hram := Combinatorics.Diagonal.hasRamseyProperty_choose Ns Nt
    (fun e => c (insert v e)) (V.erase v) hcard
  rcases hram with ⟨R, hR, hRc, hRm⟩ | ⟨R, hR, hRc, hRm⟩
  · have hRV : R ⊆ V := hR.trans (Finset.erase_subset _ _)
    rcases hs c R (by omega) with ⟨S, hS, hSc, hSm⟩ | ⟨S, hS, hSc, hSm⟩
    · have hvS : v ∉ S := fun h => Finset.notMem_erase v V (hR (hS h))
      refine Or.inl ⟨insert v S, Finset.insert_subset hv (hS.trans hRV), ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hvS, hSc]
      · exact triple_mono_insert hSm (fun e he hc => hRm e (he.trans hS) hc)
    · exact Or.inr ⟨S, hS.trans hRV, hSc, hSm⟩
  · have hRV : R ⊆ V := hR.trans (Finset.erase_subset _ _)
    rcases ht c R (by omega) with ⟨S, hS, hSc, hSm⟩ | ⟨S, hS, hSc, hSm⟩
    · exact Or.inl ⟨S, hS.trans hRV, hSc, hSm⟩
    · have hvS : v ∉ S := fun h => Finset.notMem_erase v V (hR (hS h))
      refine Or.inr ⟨insert v S, Finset.insert_subset hv (hS.trans hRV), ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hvS, hSc]
      · exact triple_mono_insert hSm (fun e he hc => hRm e (he.trans hS) hc)

/-- Kernel-checked finiteness of the three-uniform Ramsey number, in the
subset-indexed form needed for geometric selection. -/
theorem hasTripleRamseyProperty (s t : ℕ) :
    HasTripleRamseyProperty (tripleBound s t) s t := by
  induction s generalizing t with
  | zero =>
    intro m c V _
    refine Or.inl ⟨∅, Finset.empty_subset _, by simp, ?_⟩
    intro e he hc
    have := Finset.subset_empty.mp he
    simp_all
  | succ s ihs =>
    induction t with
    | zero =>
      intro m c V _
      refine Or.inr ⟨∅, Finset.empty_subset _, by simp, ?_⟩
      intro e he hc
      have := Finset.subset_empty.mp he
      simp_all
    | succ t iht =>
      rw [tripleBound]
      exact HasTripleRamseyProperty.step (ihs (t + 1)) iht

/-- Diagonal selection, retaining the actual common color. -/
theorem homogeneous_triples (n : ℕ) {m : ℕ} (c : Finset (Fin m) → Bool)
    (V : Finset (Fin m)) (hV : tripleBound n n ≤ V.card) :
    ∃ S ⊆ V, S.card = n ∧ ∃ b : Bool, ∀ e ⊆ S, e.card = 3 → c e = b := by
  rcases hasTripleRamseyProperty n n c V hV with
    ⟨S, hS, hc, hm⟩ | ⟨S, hS, hc, hm⟩
  · exact ⟨S, hS, hc, false, hm⟩
  · exact ⟨S, hS, hc, true, hm⟩

end UpperBound

