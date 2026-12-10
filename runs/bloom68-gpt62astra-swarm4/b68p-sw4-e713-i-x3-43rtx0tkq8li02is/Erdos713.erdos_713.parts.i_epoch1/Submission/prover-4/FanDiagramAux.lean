import Submission.FanDefs
import Submission.MooreDirections

/-! # Fresh ordinary quotient stars for the auxiliary fan columns

For six prescribed good rows, choose one new column and six distinct joins,
all outside a used set. The bound is uniform up to 22 used labels, so this
can be applied twice, first after the 15 labels of the split `H0`.
-/

namespace Erdos713.Fan

open Finset SimpleGraph

/-- Row labels in the point ordering `u,v,w,A,B,C,D` of `Geom.H0`. -/
def hRow : Row → Fin 7
  | .u => 0 | .v => 1 | .a => 3 | .b => 4 | .c => 5 | .d => 6

theorem hRow_injective : Function.Injective hRow := by decide

/-- Count an unordered row pair just once. -/
private def rowPairs : Finset (Row × Row) := univ.filter fun p => hRow p.1 < hRow p.2

private theorem card_pairs : rowPairs.card = 15 := by decide
private theorem card_row : Fintype.card Row = 6 := by decide

variable {I : Type*} [Fintype I] [DecidableEq I] (Q : SimpleGraph I) [DecidableRel Q.Adj]

/-- Only distinct partners with *no* witness need to be charged. -/
def unjoined (p : I) : Finset I := univ.filter fun v => v ≠ p ∧ Moore.codeg Q p v = 0

theorem unjoined_subset_misses (p : I) : unjoined Q p ⊆ Moore.misses Q p := by
  intro v hv
  obtain ⟨hne, hz⟩ := (mem_filter.mp hv).2
  exact mem_filter.mpr ⟨mem_univ _, hne, by omega⟩

/-- `none` is the new column and `some r` is its join with row `r`.
The injection and freshness cover the seven labels together. -/
structure AuxStar (P : Row → I) (used : Finset I) where
  lab : Option Row ↪ I
  fresh (x) : lab x ∉ used
  row_adj (r) : Q.Adj (P r) (lab (some r))
  aux_adj (r) : Q.Adj (lab none) (lab (some r))

private theorem card_union_family {α β : Type*} [DecidableEq β]
    (s : Finset α) (f : α → Finset β) (b : ℕ) (hb : ∀ a ∈ s, (f a).card ≤ b) :
    (s.biUnion f).card ≤ s.card * b := calc
  _ ≤ ∑ a ∈ s, (f a).card := card_biUnion_le
  _ ≤ ∑ _ ∈ s, b := sum_le_sum hb
  _ = _ := by simp

/-- Even on the second pass, all four exclusion sets together cost less than `n/5`. -/
private theorem budget {n k : ℕ} (hk : 10000 ≤ k) (hn : k ^ 2 ≤ 2 * n) :
    5 * (22 + 22 * (2*k) + 6 * (n/1000) + 15 * ((k/1000) * (2*k))) < n := by
  nlinarith only [hk, hn, Nat.div_mul_le_self n 1000,
    Nat.mul_le_mul_right k hk, Nat.mul_le_mul_right k (Nat.div_mul_le_self k 1000)]

/-- Avoid the used labels and their neighbors, the unjoined partners of the six
rows, and every neighbor of a common witness of two different rows. Thus any
choice of joins for the surviving new column works, without any doubling of `I`. -/
theorem exists_aux_star (P : Row → I) (used : Finset I) {k : ℕ}
    (hk : 10000 ≤ k) (hn : k ^ 2 ≤ 2 * Fintype.card I) (hd : ∀ x, Q.degree x ≤ 2*k)
    (hm : ∀ r, (unjoined Q (P r)).card ≤ Fintype.card I / 1000)
    (hc : ∀ r s, r ≠ s → Moore.codeg Q (P r) (P s) ≤ k / 1000)
    (hP : ∀ r, P r ∈ used) (hu : used.card ≤ 22) : Nonempty (AuxStar Q P used) := by
  let nb (s : Finset I) := s.biUnion fun x => Q.neighborFinset x
  have hnb (s : Finset I) : (nb s).card ≤ s.card * (2*k) :=
    card_union_family _ _ _ fun x _ => hd x
  let missed := univ.biUnion fun r => unjoined Q (P r)
  have hm' : missed.card ≤ 6 * (Fintype.card I / 1000) := by
    simpa only [card_univ, card_row] using
      card_union_family (univ : Finset Row) _ _ (fun r _ => hm r)
  let sharedN (p : Row × Row) := nb (Moore.common Q (P p.1) (P p.2))
  let clashes := rowPairs.biUnion sharedN
  have hc' : clashes.card ≤ 15 * ((k/1000) * (2*k)) := by
    rw [← card_pairs]
    apply card_union_family
    intro p hp
    have hlt : hRow p.1 < hRow p.2 := (mem_filter.mp hp).2
    exact (hnb _).trans (Nat.mul_le_mul_right _ (hc _ _ (fun he => hlt.ne (congrArg hRow he))))
  let bad := used ∪ nb used ∪ missed ∪ clashes
  have hb : bad.card < Fintype.card I := by
    have h₁ := card_union_le used (nb used)
    have h₂ := card_union_le (used ∪ nb used) missed
    have h₃ := card_union_le (used ∪ nb used ∪ missed) clashes
    have hn' := (hnb used).trans (Nat.mul_le_mul_right _ hu)
    change (used ∪ nb used ∪ missed ∪ clashes).card < Fintype.card I
    have := budget hk hn
    omega
  obtain ⟨z, hz⟩ : ∃ z, z ∉ bad := by
    by_contra! h
    exact (bad.card_lt_iff_ne_univ.mp hb) (eq_univ_iff_forall.mpr h)
  have hz' : z ∉ used ∧ z ∉ nb used ∧ z ∉ missed ∧ z ∉ clashes := by
    simpa only [bad, mem_union, not_or, and_assoc] using hz
  have joins (r : Row) : ∃ x, Q.Adj (P r) x ∧ Q.Adj z x := by
    have hne : z ≠ P r := fun he => hz'.1 (he ▸ hP r)
    have hpos : 0 < Moore.codeg Q (P r) z := by
      by_contra! h
      exact hz'.2.2.1 <| mem_biUnion.mpr ⟨r, mem_univ _,
        mem_filter.mpr ⟨mem_univ _, hne, Nat.le_zero.mp h⟩⟩
    obtain ⟨x, hx⟩ := card_pos.mp hpos
    exact ⟨x, (Moore.mem_common Q).mp hx⟩
  choose j hj using joins
  have clash {r s : Row} (hlt : hRow r < hRow s) (he : j r = j s) : False := by
    have hpair : (r,s) ∈ rowPairs := mem_filter.mpr ⟨mem_univ _, hlt⟩
    have hcom : j r ∈ Moore.common Q (P r) (P s) :=
      (Moore.mem_common Q).mpr ⟨(hj r).1, he ▸ (hj s).1⟩
    exact hz'.2.2.2 <| mem_biUnion.mpr ⟨(r,s), hpair, mem_biUnion.mpr
      ⟨j r, hcom, (Q.mem_neighborFinset _ _).mpr (hj r).2.symm⟩⟩
  have jin : Function.Injective j := by
    intro r s he
    obtain h | h | h := lt_trichotomy (hRow r) (hRow s)
    · exact (clash h he).elim
    · exact hRow_injective h
    · exact (clash h he.symm).elim
  let lab : Option Row → I | none => z | some r => j r
  have lin : Function.Injective lab := by
    rintro (_ | r) (_ | s) he
    · rfl
    · exact ((hj s).2.ne he).elim
    · exact ((hj r).2.ne he.symm).elim
    · exact congrArg some (jin he)
  refine ⟨⟨⟨lab,lin⟩, ?_, fun r => (hj r).1, fun r => (hj r).2⟩⟩
  rintro (_ | r)
  · exact hz'.1
  · intro hused
    exact hz'.2.1 <| mem_biUnion.mpr
      ⟨j r, hused, (Q.mem_neighborFinset _ _).mpr (hj r).2.symm⟩

end Erdos713.Fan
