import Submission.JourneyDefs
import Submission.Find184Links

/-! # Finding one return journey in the capped channel packing -/

namespace EG184.Routing

universe u v

set_option exponentiation.threshold 1000 in
/-- At scale `s ≥ 2` the middles of a simple core chain exclude fewer than
`U.card` words of any batch. Together with the `3 * U.card` blocked words
this still leaves a port-labeled word for each link. -/
theorem find_journey_of_large {s : ℕ} (hs : 2 ≤ s) {V : Type u} {I : Type v} [Fintype I]
    (U : Finset V) (E : Finset (Sym2 V)) (C : I → Finset V) (B : Batch I V) (bad : Finset V)
    (lab : V → Label) (hlo : s^1000 ≤ U.card) (hI : Fintype.card I ≤ s^2)
    (hd : Pairwise fun i j ↦ Disjoint (C i) (C j)) (pack : Packed C E U B bad s)
    (ports : Ports B lab U.card) (H : I → Col → Finset (Sym2 V)) (cp : Colored V)
    (clean : Clean (mainNet E C H B bad) lab cp) (ht : terminalIn (scope C) cp.2)
    (blocked : (I × I) → Finset (List V)) (hb : ∀ ij, (blocked ij).card ≤ 3 * U.card) :
    ∃ r : List (Halt I V), Journey C lab cp r ∧
      (∀ z ∈ taggedLinks r, z.2 ∈ B z.1 ∧ z.2 ∉ blocked z.1) ∧ ((taggedLinks r).map Prod.fst).Nodup := by
  have budget : Fintype.card I * s^778 < U.card := calc
    _ ≤ s^2 * s^778 := Nat.mul_le_mul_right _ hI
    _ = s^780 := (pow_add s 2 778).symm
    _ < s^1000 := Nat.pow_lt_pow_right hs (by decide)
    _ ≤ U.card := hlo
  have pne : cp.2 ≠ [] := by
    intro h
    have := clean.1.2
    simp [h] at this
  let x := cp.2.getLast pne
  let y := cp.2.head pne
  have hx : cp.2.getLast? = some x := List.getLast?_eq_some_getLast pne
  have hy : cp.2.head? = some y := List.head?_eq_some_head pne
  obtain ⟨i, hxi⟩ := FindJourney.mem_scope.mp (ht.2 x hx)
  obtain ⟨j, hyj⟩ := FindJourney.mem_scope.mp (ht.1 y hy)
  have nr (z : V) (hz : z ∈ cp.2) : lab z ≠ (cp.1,true) := fun h ↦ clean.2.2 z hz (congrArg Prod.fst h)
  obtain ⟨t, hn, hc, hl⟩ := FindJourney.return_chain pack hd clean.2.1 hxi hyj hx hy
  exact FindJourney.journey_on_chain pack ports hb budget hxi hyj (nr x (List.mem_of_getLast? hx))
    (nr y (List.mem_of_head? hy)) hx hy hn hc hl

/-- Uniform one-path journey theorem. No restrictions on the internal
pools `H` are needed, and the blocked words need not belong to the batches. -/
theorem find_journey : ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ∀ {V : Type u} {I : Type v} [Fintype I]
    (U : Finset V) (E : Finset (Sym2 V)) (C : I → Finset V) (B : Batch I V) (bad : Finset V)
    (lab : V → Label), s^1000 ≤ U.card → U.card ≤ s^1001 → Fintype.card I ≤ s^2 →
    (Pairwise fun i j ↦ Disjoint (C i) (C j)) → (∀ i, C i ⊆ U) → proper E → supported E U →
    Packed C E U B bad s → Ports B lab U.card → ∀ (H : I → Col → Finset (Sym2 V)) (cp : Colored V),
    Clean (mainNet E C H B bad) lab cp → terminalIn (scope C) cp.2 →
    ∀ blocked : (I × I) → Finset (List V), (∀ ij, (blocked ij).card ≤ 3 * U.card) →
    ∃ r : List (Halt I V), Journey C lab cp r ∧
      (∀ z ∈ taggedLinks r, z.2 ∈ B z.1 ∧ z.2 ∉ blocked z.1) ∧ ((taggedLinks r).map Prod.fst).Nodup := by
  refine ⟨2, ?_⟩
  intro s hs V I inst U E C B bad lab hlo _hhi hI hd _hCU _hE _hEU pack ports H cp clean ht blocked hb
  exact find_journey_of_large hs U E C B bad lab hlo hI hd pack ports H cp clean ht blocked hb

end EG184.Routing
