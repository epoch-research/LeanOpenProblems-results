import FormalConjecturesUtil

/-! # Counting rich objects by ordered pairs of incident points -/

namespace Erdos104

variable {α β : Type*}

/-- Objects in the eligible class `S` that are incident to at least `k` points of `P`. -/
abbrev richObjectsIn (P : Finset α) (S : Set β) (R : β → α → Prop) (k : ℕ) : Set β :=
  {b ∈ S | k ≤ {p ∈ (P : Set α) | R b p}.ncard}

/-- From richness two onwards, all rich objects lie in a finite union of pair fibers. -/
theorem richObjectsIn_finite (P : Finset α) (S : Set β) (R : β → α → Prop)
    {k : ℕ} (hk : 2 ≤ k)
    (hfin : ∀ ⦃p q : α⦄, p ≠ q → {b ∈ S | R b p ∧ R b q}.Finite) :
    (richObjectsIn P S R k).Finite := by
  let fiber (z : α × α) := {b ∈ S | R b z.1 ∧ R b z.2}
  have hu : (⋃ z ∈ (P.offDiag : Set (α × α)), fiber z).Finite :=
    P.offDiag.finite_toSet.biUnion fun z hz ↦ hfin (Finset.mem_offDiag.mp hz).2.2
  refine hu.subset ?_
  intro b hb
  have htwo : 2 ≤ {p ∈ (P : Set α) | R b p}.ncard := hk.trans hb.2
  obtain ⟨p, hp, q, hq, hpq⟩ := (Set.one_lt_ncard (P.finite_toSet.sep (R b))).mp htwo
  exact Set.mem_iUnion₂.mpr
    ⟨(p, q), Finset.mem_offDiag.mpr ⟨hp.1, hq.1, hpq⟩, hb.1, hp.2, hq.2⟩

/-- Each `k`-rich object contributes at least `k * (k - 1)` ordered pairs; each ordered
pair of distinct points occurs for at most `t` objects. -/
theorem richObjectsIn_orderedPair_bound (P : Finset α) (S : Set β) (R : β → α → Prop)
    {k t : ℕ} (hk : 2 ≤ k)
    (hfin : ∀ ⦃p q : α⦄, p ≠ q → {b ∈ S | R b p ∧ R b q}.Finite)
    (hcard : ∀ ⦃p q : α⦄, p ≠ q → {b ∈ S | R b p ∧ R b q}.ncard ≤ t) :
    k * (k - 1) * (richObjectsIn P S R k).ncard ≤ t * (P.card * (P.card - 1)) := by
  classical
  have hM := richObjectsIn_finite P S R hk hfin
  let incident (b : β) (z : α × α) := R b z.1 ∧ R b z.2
  have habove (b : β) (hb : b ∈ hM.toFinset) :
      k * (k - 1) ≤ (P.offDiag.bipartiteAbove incident b).card := by
    have hRich : k ≤ (P.filter (R b)).card := by
      rw [← Set.ncard_coe_finset, Finset.coe_filter]
      exact (hM.mem_toFinset.mp hb).2
    have heq : P.offDiag.bipartiteAbove incident b = (P.filter (R b)).offDiag := by
      ext z
      simp only [Finset.mem_bipartiteAbove, Finset.mem_offDiag, Finset.mem_filter,
        incident, and_comm, and_left_comm, and_assoc]
    rw [heq, Finset.offDiag_card, ← Nat.mul_sub_one]
    exact Nat.mul_le_mul hRich (Nat.sub_le_sub_right hRich 1)
  have hbelow (z : α × α) (hz : z ∈ P.offDiag) :
      (hM.toFinset.bipartiteBelow incident z).card ≤ t := by
    have hne := (Finset.mem_offDiag.mp hz).2.2
    rw [← Set.ncard_coe_finset]
    refine (Set.ncard_le_ncard ?_ (hfin hne)).trans (hcard hne)
    intro b hb
    obtain ⟨hbM, hbz⟩ := (Finset.mem_bipartiteBelow incident).mp hb
    exact ⟨(hM.mem_toFinset.mp hbM).1, hbz⟩
  have h := Finset.card_mul_le_card_mul incident habove hbelow
  rw [← Set.ncard_eq_toFinset_card _ hM, Finset.offDiag_card, ← Nat.mul_sub_one] at h
  simpa only [Nat.mul_comm] using h

/-- Three-rich objects with pair multiplicity at most two. Use `S` to impose an
eligibility condition such as being a unit circle. -/
theorem three_mul_richObjectsIn_ncard_le (P : Finset α) (S : Set β) (R : β → α → Prop)
    (hfin : ∀ ⦃p q : α⦄, p ≠ q → {b ∈ S | R b p ∧ R b q}.Finite)
    (hcard : ∀ ⦃p q : α⦄, p ≠ q → {b ∈ S | R b p ∧ R b q}.ncard ≤ 2) :
    3 * (richObjectsIn P S R 3).ncard ≤ P.card * (P.card - 1) := by
  have h := richObjectsIn_orderedPair_bound P S R (k := 3) (by decide) hfin hcard
  change 6 * (richObjectsIn P S R 3).ncard ≤ 2 * (P.card * (P.card - 1)) at h
  omega

/-- Unrestricted version: both finiteness and the pair-counting bound for the set `M`
of all objects incident to at least three points. -/
theorem richObjects_finite_and_three_mul_ncard_le (P : Finset α) (R : β → α → Prop)
    (hfin : ∀ ⦃p q : α⦄, p ≠ q → {b | R b p ∧ R b q}.Finite)
    (hcard : ∀ ⦃p q : α⦄, p ≠ q → {b | R b p ∧ R b q}.ncard ≤ 2) :
    let M := {b | 3 ≤ {p ∈ (P : Set α) | R b p}.ncard}
    M.Finite ∧ 3 * M.ncard ≤ P.card * (P.card - 1) := by
  have hf : ∀ ⦃p q : α⦄, p ≠ q → {b ∈ (Set.univ : Set β) | R b p ∧ R b q}.Finite := by
    simpa using hfin
  simpa [richObjectsIn] using And.intro (richObjectsIn_finite P Set.univ R (k := 3) (by decide) hf)
    (three_mul_richObjectsIn_ncard_le P Set.univ R hf (by simpa using hcard))

end Erdos104
