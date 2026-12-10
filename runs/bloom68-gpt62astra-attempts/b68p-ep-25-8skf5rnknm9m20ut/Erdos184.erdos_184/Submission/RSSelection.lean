import Submission.Interfaces

/-! A maximal capacitated edge set and its incident-edge counts. -/
namespace EG184.RS
open Finset

/-- A row indexed by the unordered pair itself. -/
def fiber (g : ℕ → ℕ) (q : Sym2 ℕ) (B : Edges) : Edges :=
  B.filter fun e => Sym2.map g e = q

/-- Incident edges, rather than neighbors; this makes insertion and deletion
bounds independent of the choice of an ambient vertex set. -/
def inc (B : Edges) (x : ℕ) : Edges := B.filter fun e => x ∈ e.toFinset

theorem sum_inc_le (S : Finset ℕ) (B : Edges) :
    (∑ x ∈ S, (inc B x).card) ≤ 2 * B.card := calc
  _ = ∑ e ∈ B, (S.filter fun x => x ∈ e.toFinset).card :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun x (e : Sym2 ℕ) => x ∈ e.toFinset)
  _ ≤ ∑ _e ∈ B, 2 := by
    apply sum_le_sum
    intro e _
    have h : (S.filter fun x => x ∈ e.toFinset) ⊆ e.toFinset := fun x hx => (mem_filter.mp hx).2
    exact (card_le_card h).trans (by rw [Sym2.card_toFinset]; split <;> decide)
  _ = _ := by simp [mul_comm]

theorem nbr_le_inc (V : Finset ℕ) (B : Edges) (x : ℕ) :
    (nbr V B x).card ≤ (inc B x).card := by
  apply card_le_card_of_injOn (fun y => s(x,y))
  · intro y hy
    exact mem_filter.mpr ⟨(mem_nbr.mp hy).2, by simp⟩
  · intro y _ z _ h; exact Sym2.congr_right.mp h

/-- Choose a largest feasible subset of `U`. Any missing edge either hits a
saturated vertex or belongs to a full row. -/
theorem select (U : Edges) (g : ℕ → ℕ) (L C : ℕ) :
    ∃ B ⊆ U, (∀ x, (inc B x).card ≤ L) ∧ (∀ q, (fiber g q B).card ≤ C) ∧
      ∀ e ∈ U, (∀ x ∈ e.toFinset, (inc B x).card < L) →
        (fiber g (Sym2.map g e) B).card < C → e ∈ B := by
  classical
  let P (B : Edges) := (∀ x, (inc B x).card ≤ L) ∧ (∀ q, (fiber g q B).card ≤ C)
  let H := U.powerset.filter P
  have hne : H.Nonempty := ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by
    simp [P, inc, fiber]⟩⟩
  obtain ⟨B, hB, hmax⟩ := H.exists_max_image card hne
  obtain ⟨hBU', hd, hr⟩ := mem_filter.mp hB
  have hBU := mem_powerset.mp hBU'
  refine ⟨B, hBU, hd, hr, ?_⟩
  intro e he hend hrow
  by_contra hn
  have hp : P (insert e B) := by
    constructor
    · intro x
      rw [inc, filter_insert]
      split_ifs with hx
      · exact (card_insert_le ..).trans (hend x hx)
      · exact hd x
    · intro q
      rw [fiber, filter_insert]
      split_ifs with hq
      · subst q; exact (card_insert_le ..).trans hrow
      · exact hr q
  have hh : insert e B ∈ H := mem_filter.mpr
    ⟨mem_powerset.mpr (insert_subset he hBU), hp⟩
  have hc := hmax _ hh
  rw [card_insert_of_notMem hn] at hc
  omega

/-- Removing vertices from an edge set costs at most their total row incidence. -/
theorem residual {X A : Finset ℕ} {g : ℕ → ℕ} {q : Sym2 ℕ} {E B : Edges}
    (hB : B ⊆ ind X E) :
    (fiber g q B).card ≤ (fiber g q (ind (X \ A) B)).card + ∑ x ∈ A, (inc (fiber g q B) x).card := by
  let D := fiber g q B
  let R := fiber g q (ind (X \ A) B)
  have hcov : D ⊆ R ∪ A.biUnion (inc D) := by
    intro e he
    obtain ⟨heB, heq⟩ := mem_filter.mp he
    by_cases h : e.toFinset ⊆ X \ A
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨heB, h⟩, heq⟩)
    · obtain ⟨x, hx, hout⟩ := not_subset.mp h
      have hxX := (mem_filter.mp (hB heB)).2 hx
      have hxA : x ∈ A := by by_contra hh; exact hout (mem_sdiff.mpr ⟨hxX, hh⟩)
      exact mem_union_right _ (mem_biUnion.mpr ⟨x, hxA, mem_filter.mpr ⟨he, hx⟩⟩)
  exact (card_le_card hcov).trans ((card_union_le ..).trans (Nat.add_le_add_left card_biUnion_le _))

/-- A demand row contained in the selected row can be charged to its ends in `A`. -/
theorem demand {A : Finset ℕ} {g : ℕ → ℕ} {q : Sym2 ℕ} {E B : Edges}
    (hsub : fiber g q (ind A E) ⊆ fiber g q B) :
    (fiber g q (ind A E)).card ≤ ∑ x ∈ A, (inc (fiber g q B) x).card := by
  apply (card_le_card (t := A.biUnion (inc (fiber g q B))) ?_).trans card_biUnion_le
  intro e he
  have hx : e.out.1 ∈ e.toFinset := Sym2.mem_toFinset.mpr (Sym2.out_fst_mem _)
  exact mem_biUnion.mpr ⟨e.out.1, (mem_filter.mp (mem_filter.mp he).1).2 hx,
    mem_filter.mpr ⟨hsub he, hx⟩⟩

end EG184.RS
