import Submission.EG.PathPartitionBuild

/-!
# Partitioning the edges of a finite simple graph into paths

`EG.exists_path_partition` is the finite-family statement in the `EG.Defs` list
encoding. There are at most `S.card` nontrivial paths and at most two ends at
any vertex. Only edges, not vertices, must be disjoint between different paths.

The proof builds a path family with one or two end occurrences at each vertex,
using singletons as temporary paths with two ends. A forest can be built by
adding leaves. Otherwise delete a cycle, apply induction, and put its edges
back using arm reversals at successive pivots. Finally discard the singletons.
The pivot operation is the no-passing-neighbour case of the edge-addition
method (cf. Botler and Sambinelli, *Towards Gallai's path decomposition
conjecture*, arXiv:1911.04546, section on technical lemmas); we prove it here.
-/
namespace EG.PathPartition

private theorem card_ends {S : Finset ℕ} {P : Family} (hp : Sound S P) :
    (ends P).card = 2 * P.card := by
  induction P using Multiset.induction with
  | empty => simp [ends]
  | cons l P ih =>
    obtain ⟨hl,hP⟩ := sound_cons.mp hp
    have ht : (tips l).card = 2 := by
      simp [tips, List.head?_eq_some_head hl.1, List.getLast?_eq_some_getLast hl.1]
    change ((l ::ₘ P).bind tips).card = _
    rw [Multiset.cons_bind, Multiset.card_add, ht, ← show ends P = P.bind tips from rfl, ih hP,
      Multiset.card_cons]; omega

private theorem count_outside {S : Finset ℕ} {P : Family} (hp : Sound S P) {x : ℕ}
    (hx : x ∉ S) : (ends P).count x = 0 := by
  apply Multiset.count_eq_zero.mpr
  intro h; obtain ⟨l, hl, hxl⟩ := Multiset.mem_bind.mp h
  exact hx ((hp l hl).2.2 x (mem_of_mem_tips hxl))

private theorem card_le_vertices {S : Finset ℕ} {P : Family} (hp : Sound S P)
    (hb : Balanced S (ends P)) : P.card ≤ S.card := by
  have h : ends P ≤ S.val + S.val := by
    apply Multiset.le_iff_count.mpr; intro x
    by_cases hx : x ∈ S
    · rw [Multiset.count_add, Multiset.count_eq_one_of_mem S.nodup hx]; exact (hb x hx).2
    · rw [count_outside hp hx]; exact Nat.zero_le _
  have hc := Multiset.card_le_card h
  rw [card_ends hp, Multiset.card_add] at hc
  change 2 * P.card ≤ S.card + S.card at hc; omega

private theorem tip_filter_le (P : Family) (x : ℕ) :
    (P.filter (fun l => l.head? = some x ∨ l.getLast? = some x)).card ≤ (ends P).count x := by
  induction P using Multiset.induction with
  | empty => simp [ends]
  | cons l P ih =>
    by_cases h : l.head? = some x ∨ l.getLast? = some x
    · have := Multiset.count_pos.mpr (mem_tips.mpr h)
      simp only [ends, Multiset.cons_bind, Multiset.count_add, Multiset.filter_cons_of_pos (p := fun k : List ℕ => k.head? = some x ∨ k.getLast? = some x) P h,
        Multiset.card_cons] at ih ⊢; omega
    · simp only [ends, Multiset.cons_bind, Multiset.count_add, Multiset.filter_cons_of_neg (p := fun k : List ℕ => k.head? = some x ∨ k.getLast? = some x) P h] at ih ⊢
      omega

private theorem length_of_edge {l : List ℕ} {e : Sym2 ℕ} (h : e ∈ links l) : 2 ≤ l.length := by
  cases l with
  | nil => simp at h
  | cons x l => cases l <;> simp_all

private theorem mem_links {l : List ℕ} {e : Sym2 ℕ} : e ∈ links l ↔ e ∈ pathEdges l :=
  Multiset.mem_toFinset.symm

end EG.PathPartition

namespace EG
open PathPartition

/-- Every simple edge set on `S` partitions into at most `S.card` nonempty-edge
simple paths, with at most two path ends at each vertex. -/
theorem exists_path_partition {E : Edges ℕ} {S : Finset ℕ} (hOn : On E S) :
    ∃ D : Finset (List ℕ),
      (∀ l ∈ D, l.Nodup ∧ 2 ≤ l.length ∧ l.toFinset ⊆ S) ∧
      D.biUnion pathEdges = E ∧ (D : Set (List ℕ)).PairwiseDisjoint pathEdges ∧
      D.card ≤ S.card ∧ ∀ x : ℕ,
        (D.filter (fun l => l.head? = some x ∨ l.getLast? = some x)).card ≤ 2 := by
  obtain ⟨P, hp, he, hb⟩ := balanced_partition hOn
  let D := P.toFinset.filter fun l => 2 ≤ l.length
  have hm {l : List ℕ} : l ∈ D ↔ l ∈ P ∧ 2 ≤ l.length := by simp [D]
  have hsub : D ⊆ P.toFinset := Finset.filter_subset ..
  refine ⟨D, ?_, ?_, ?_, ?_, ?_⟩
  · intro l hl; obtain ⟨hP,hlen⟩ := hm.mp hl
    exact ⟨(hp l hP).2.1, hlen, fun x hx => (hp l hP).2.2 x (List.mem_toFinset.mp hx)⟩
  · ext e; rw [Finset.mem_biUnion]; constructor
    · rintro ⟨l,hl,he'⟩
      exact (he ▸ Multiset.mem_bind.mpr ⟨l, (hm.mp hl).1, mem_links.mpr he'⟩ : e ∈ E.val)
    · intro he'; have : e ∈ used P := he ▸ he'
      obtain ⟨l,hl,h⟩ := Multiset.mem_bind.mp this
      exact ⟨l, hm.mpr ⟨hl, length_of_edge h⟩, mem_links.mp h⟩
  · intro l hl m hm' hne
    have nd : (used P).Nodup := he ▸ E.nodup
    have hd : Disjoint (links l) (links m) :=
      (Multiset.nodup_bind.mp nd).2.forall (hm.mp hl).1 (hm.mp hm').1 hne
    exact Finset.disjoint_left.mpr fun _ h₁ h₂ =>
      Multiset.disjoint_left.mp hd (mem_links.mpr h₁) (mem_links.mpr h₂)
  · exact (Finset.card_le_card hsub).trans (P.toFinset_card_le.trans (card_le_vertices hp hb))
  · intro x
    let f := fun l : List ℕ => l.head? = some x ∨ l.getLast? = some x
    have h : (D.filter f).card ≤ (P.filter f).card := by
      apply (Finset.card_le_card (Finset.filter_subset_filter f hsub)).trans
      rw [← Multiset.toFinset_filter]; exact Multiset.toFinset_card_le _
    apply (h.trans (tip_filter_le P x)).trans
    by_cases hx : x ∈ S
    · exact (hb x hx).2
    · simp [count_outside hp hx]

end EG
