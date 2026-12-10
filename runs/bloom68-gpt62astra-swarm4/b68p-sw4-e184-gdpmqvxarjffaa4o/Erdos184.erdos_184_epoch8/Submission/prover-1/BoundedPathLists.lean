import Submission.Kernel
import Submission.LovaszPaths

/-!
# Bounded-endpoint path lists on a finite vertex set

`EG.exists_boundedPathLists` applies the Lovász path-word decomposition on the
subtype of vertices in `S`. Pushing the words back along the subtype embedding
preserves both the edge multiset and all endpoint multiplicities. In particular,
no finiteness assumption is made on the ambient vertex type.
-/

namespace EG
open Multiset SimpleGraph LovaszPaths

variable {V W : Type*}

/-- The first and last entries, with multiplicity (no entries for the empty list). -/
def pathEnds (p : List V) : List V := p.head?.toList ++ p.getLast?.toList

/-- How many endpoint occurrences in the family are at `v`. -/
noncomputable def endpointLoad (P : List (List V)) (v : V) : ℕ := by
  classical exact (↑(P.flatMap pathEnds) : Multiset V).count v

private lemma links_map_wordEdges (f : V → W) (p : List V) :
    (↑(links (p.map f)) : Multiset (Sym2 W)) = (wordEdges p).map (Sym2.map f) := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    cases p with
    | nil => rfl
    | cons b p =>
      change s(f a, f b) ::ₘ (links ((b :: p).map f) : Multiset _) =
        ({s(a, b)} + wordEdges (b :: p)).map (Sym2.map f)
      rw [ih, map_add, map_singleton, Sym2.map_mk, singleton_add]

private lemma ends_map_wordEnds (f : V → W) (p : List V) :
    (↑(pathEnds (p.map f)) : Multiset W) = (wordEnds p).map f := by
  simp [pathEnds, wordEnds, Option.toList_map, Multiset.coe_add]

/-- Turn the multiset of words into a list and map each word. A wordwise
transport identity then gives the identity for the flattened family. -/
private lemma flatMap_transport {α β γ δ : Type*} (D : Multiset α) (f : α → β)
    (g : β → List γ) (h : α → Multiset δ) (k : δ → γ)
    (hk : ∀ a, (↑(g (f a)) : Multiset γ) = (h a).map k) :
    (↑((D.toList.map f).flatMap g) : Multiset γ) = (D.bind h).map k := by
  rw [← coe_bind, ← map_coe, coe_toList, bind_map, map_bind]
  exact bind_congr fun a _ ↦ hk a

private lemma two_ends_per_word (D : Multiset (List V)) (hD : ∀ p ∈ D, Good p) :
    (D.bind wordEnds).card = 2 * D.card := by
  induction D using Multiset.induction_on with
  | empty => simp
  | cons p D ih =>
    have hg := hD p (mem_cons_self ..)
    have hn : p ≠ [] := by rintro rfl; simp [Good] at hg
    simp only [cons_bind, card_add, ih (fun q hq ↦ hD q (mem_cons_of_mem hq)), card_cons]
    simp [wordEnds, List.head?_eq_some_head hn, List.getLast?_eq_some_getLast hn]; omega

open scoped Classical in
private lemma bounded_words [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ D : Multiset (List V), (∀ p ∈ D, Good p) ∧ D.bind wordEdges = G.edgeFinset.val ∧
      D.card ≤ Fintype.card V ∧ ∀ v, (D.bind wordEnds).count v ≤ 2 := by
  classical
  let b (v : V) := if G.degree v = 0 then 0 else if Odd (G.degree v) then 1 else 2
  obtain ⟨D, hg, he, hb⟩ := prescribed_path_words G b
    (fun v ↦ by simp only [b, Nat.odd_iff]; split_ifs <;> omega)
    (fun v ↦ by simp only [b, Nat.odd_iff, Nat.even_iff]; split_ifs <;> omega)
    (fun v hv ↦ by simp only [b]; split_ifs <;> omega)
  have hb' (v : V) : (D.bind wordEnds).count v ≤ 2 := by rw [hb v]; dsimp [b]; split_ifs <;> omega
  refine ⟨D, hg, he, ?_, hb'⟩
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun v _ ↦ hb' v)
  rw [sum_count_eq_card (by simp), two_ends_per_word D hg] at hs
  simp at hs
  omega

/-- A loopless edge finset supported on `S` partitions into at most `S.card`
nontrivial simple paths in `S`, with at most two ends at any ambient vertex.
The edge equation is multiset equality, not just equality of supports. -/
theorem exists_boundedPathLists {S : Finset V} {E : Finset (Sym2 V)} (h : On S E) :
    ∃ P : List (List V), (∀ p ∈ P, p.Nodup ∧ 2 ≤ p.length ∧ ∀ v ∈ p, v ∈ S) ∧
      (↑(P.flatMap links) : Multiset (Sym2 V)) = E.val ∧
      P.length ≤ S.card ∧ ∀ v, endpointLoad P v ≤ 2 := by
  classical
  let f : S ↪ V := Function.Embedding.subtype (· ∈ S)
  let G : SimpleGraph S :=
    { Adj := fun x y ↦ s(f x, f y) ∈ E
      symm.symm x y hxy := by rwa [Sym2.eq_swap (a := f y) (b := f x)]
      loopless.irrefl x hx := (h _ hx).1 (Sym2.mk_isDiag_iff.mpr rfl) }
  have hm (e : Sym2 S) : e ∈ G.edgeFinset ↔ f.sym2Map e ∈ E := by
    rw [mem_edgeFinset]; exact Sym2.ind (fun _ _ ↦ Iff.rfl) e
  have hmap : G.edgeFinset.map f.sym2Map = E := by
    ext e; rw [Finset.mem_map]
    constructor
    · rintro ⟨d, hd, rfl⟩; exact (hm d).1 hd
    · intro he
      let d : Sym2 S := e.attachWith (h e he).2
      have hd : f.sym2Map d = e := Sym2.attachWith_map_subtypeVal _
      exact ⟨d, (hm d).2 (hd ▸ he), hd⟩
  obtain ⟨D, hg, he, hlen, hb⟩ := bounded_words G
  let P := D.toList.map (List.map f)
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    have hgq := hg q (mem_toList.mp hq)
    refine ⟨hgq.1.map f.injective, by simpa using hgq.2, ?_⟩
    intro v hv
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hv
    exact z.property
  · calc
      _ = (D.bind wordEdges).map (Sym2.map f) := flatMap_transport D _ _ _ _ (links_map_wordEdges f)
      _ = E.val := by rw [he]; exact congrArg Finset.val hmap
  · simpa [P] using hlen
  · intro v
    change (↑(P.flatMap pathEnds) : Multiset V).count v ≤ 2
    rw [show (↑(P.flatMap pathEnds) : Multiset V) = (D.bind wordEnds).map f from
      flatMap_transport D _ _ _ _ (ends_map_wordEnds f)]
    by_cases hv : v ∈ S
    · let z : S := ⟨v, hv⟩
      change ((D.bind wordEnds).map f).count (f z) ≤ 2
      rw [@count_map_eq_count' _ _ (Classical.typeDecidableEq _) _ f _ f.injective]
      exact hb z
    · have hn : v ∉ (D.bind wordEnds).map f := by
        rintro hmem
        obtain ⟨z, _, rfl⟩ := Multiset.mem_map.mp hmem
        exact hv z.property
      simp [count_eq_zero.mpr hn]

end EG
