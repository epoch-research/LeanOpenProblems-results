import FormalConjecturesUtil

/-!
# A coarse finite Ramsey theorem for triples

Only existence is needed for the happy-ending theorem. The proof reduces the
three-uniform, two-colour problem to the proved graph Ramsey bound by the usual
off-diagonal induction. No proposed sharp geometric bound is used.
-/

namespace ESHappyEnding

/-- All `r`-element subsets of `S` have colour `b`. -/
def Monochromatic {α : Type*} (c : Finset α → Bool) (r : ℕ) (b : Bool)
    (S : Finset α) : Prop :=
  ∀ e ⊆ S, e.card = r → c e = b

/-- Extending a monochromatic set by a vertex whose link has the same colour. -/
theorem monochromatic_insert {α : Type*} [DecidableEq α]
    {c : Finset α → Bool} {r : ℕ} {b : Bool} {S : Finset α} {v : α}
    (hS : Monochromatic c (r + 1) b S)
    (hv : Monochromatic (fun e => c (insert v e)) r b S) :
    Monochromatic c (r + 1) b (insert v S) := by
  intro e he hcard
  by_cases hve : v ∈ e
  · have hsub : e.erase v ⊆ S := by
      intro x hx
      have h := he (Finset.mem_of_mem_erase hx)
      rcases Finset.mem_insert.mp h with rfl | h
      · exact (Finset.notMem_erase _ _ hx).elim
      · exact h
    have hc : (e.erase v).card = r := by
      rw [Finset.card_erase_of_mem hve, hcard]
      omega
    simpa only [Finset.insert_erase hve] using hv (e.erase v) hsub hc
  · apply hS e ?_ hcard
    intro x hx
    rcases Finset.mem_insert.mp (he hx) with rfl | h
    · exact (hve hx).elim
    · exact h

/-- The off-diagonal three-uniform Ramsey property. -/
def RamseyThree (N s t : ℕ) : Prop :=
  ∀ {m : ℕ} (c : Finset (Fin m) → Bool) (V : Finset (Fin m)), N ≤ V.card →
    (∃ S ⊆ V, S.card = s ∧ Monochromatic c 3 false S) ∨
    (∃ S ⊆ V, S.card = t ∧ Monochromatic c 3 true S)

private theorem monochromatic_empty {α : Type*} (c : Finset α → Bool) (b : Bool) :
    Monochromatic c 3 b ∅ := by
  intro e he hc
  have : e = ∅ := Finset.subset_empty.mp he
  simp [this] at hc

/-- The three-uniform Ramsey property holds at some finite threshold. -/
theorem exists_ramsey_three (s t : ℕ) : ∃ N, RamseyThree N s t := by
  classical
  induction s generalizing t with
  | zero =>
      exact ⟨0, fun c V _ => Or.inl ⟨∅, Finset.empty_subset V, rfl,
        monochromatic_empty c false⟩⟩
  | succ s ihs =>
      induction t with
      | zero =>
          exact ⟨0, fun c V _ => Or.inr ⟨∅, Finset.empty_subset V, rfl,
            monochromatic_empty c true⟩⟩
      | succ t iht =>
          obtain ⟨Ns, hNs⟩ := ihs (t + 1)
          obtain ⟨Nt, hNt⟩ := iht
          let M := max Ns Nt
          refine ⟨(M + M).choose M + 1, ?_⟩
          intro m c V hV
          obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < V.card by omega)
          have htail : (M + M).choose M ≤ (V.erase v).card := by
            rw [Finset.card_erase_of_mem hv]
            omega
          have hgraph := Combinatorics.Diagonal.hasRamseyProperty_choose M M
            (fun e => c (insert v e)) (V.erase v) htail
          rcases hgraph with ⟨T, hTV, hTcard, hTmono⟩ | ⟨T, hTV, hTcard, hTmono⟩
          · have hsize : Ns ≤ T.card := by rw [hTcard]; exact le_max_left _ _
            rcases hNs c T hsize with ⟨S, hST, hScard, hSmono⟩ |
              ⟨S, hST, hScard, hSmono⟩
            · have hvS : v ∉ S := fun h => Finset.notMem_erase _ _ (hTV (hST h))
              refine Or.inl ⟨insert v S, ?_, ?_, ?_⟩
              · exact Finset.insert_subset hv (hST.trans (hTV.trans (Finset.erase_subset _ _)))
              · rw [Finset.card_insert_of_notMem hvS, hScard]
              · exact monochromatic_insert hSmono (fun e he hc => hTmono e (he.trans hST) hc)
            · exact Or.inr ⟨S, hST.trans (hTV.trans (Finset.erase_subset _ _)), hScard, hSmono⟩
          · have hsize : Nt ≤ T.card := by rw [hTcard]; exact le_max_right _ _
            rcases hNt c T hsize with ⟨S, hST, hScard, hSmono⟩ |
              ⟨S, hST, hScard, hSmono⟩
            · exact Or.inl ⟨S, hST.trans (hTV.trans (Finset.erase_subset _ _)), hScard, hSmono⟩
            · have hvS : v ∉ S := fun h => Finset.notMem_erase _ _ (hTV (hST h))
              refine Or.inr ⟨insert v S, ?_, ?_, ?_⟩
              · exact Finset.insert_subset hv (hST.trans (hTV.trans (Finset.erase_subset _ _)))
              · rw [Finset.card_insert_of_notMem hvS, hScard]
              · exact monochromatic_insert hSmono (fun e he hc => hTmono e (he.trans hST) hc)

/-- A diagonal finite Ramsey theorem, in the form used by the geometric proof. -/
theorem exists_ramsey_three_diagonal (n : ℕ) :
    ∃ N, ∀ c : Finset (Fin N) → Bool,
      ∃ S : Finset (Fin N), S.card = n ∧ ∃ b, Monochromatic c 3 b S := by
  obtain ⟨N, hN⟩ := exists_ramsey_three n n
  refine ⟨N, fun c => ?_⟩
  rcases hN c Finset.univ (by simp) with ⟨S, _, hS, hm⟩ | ⟨S, _, hS, hm⟩
  · exact ⟨S, hS, false, hm⟩
  · exact ⟨S, hS, true, hm⟩

end ESHappyEnding
