import Submission.BoundaryPair

/-! # Indexing the selected pairs and their two members -/
namespace Erdos184.Boundary
variable {ι : Type*}

@[simp] lemma length_ends (l : List (ι×ι)) : (ends l).length = 2*l.length := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, Nat.mul_succ]

private lemma getEnds (l : List (ι×ι)) {i : ℕ} (hi : i < l.length) (b : Bool) :
    (ends l)[2*i + (if b then 0 else 1)]'(by rw [length_ends]; cases b <;> simp_all <;> omega) =
    (if b then l[i].1 else l[i].2) := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    cases i with
    | zero => cases b <;> rfl
    | succ i =>
      have hi' : i < l.length := by simpa using hi
      have hh := ih hi'
      simpa only [show 2 * (i+1) + (if b then 0 else 1) = (2*i + (if b then 0 else 1))+2 by omega,
        ends_cons, List.getElem_cons_succ] using hh

namespace Pairing
variable {s : Finset ι} {ok : ι → ι → Prop} (P : Pairing s ok)

/-- The `true` selector gives the first path and the `false` selector the second. -/
def item (z : Fin P.pairs.length × Bool) : ι :=
  if z.2 then P.pairs[z.1.val].1 else P.pairs[z.1.val].2

lemma item_injective : Function.Injective P.item := by
  rintro ⟨⟨i,hi⟩,a⟩ ⟨⟨j,hj⟩,b⟩ h
  simp only [item] at h
  rw [← getEnds _ hi a, ← getEnds _ hj b] at h
  have hij := P.nodup.of_append_left.getElem_inj_iff.mp h
  cases a <;> cases b <;> simp_all <;> omega

@[simp] lemma item_mem (z : Fin P.pairs.length × Bool) : P.item z ∈ s := by
  rcases z with ⟨i,b⟩
  cases b
  · exact P.mem_right (List.getElem_mem _)
  · exact P.mem_left (List.getElem_mem _)

lemma valid_at (i : Fin P.pairs.length) : ok P.pairs[i.val].1 P.pairs[i.val].2 :=
  P.valid _ (List.getElem_mem _)

lemma rest_or_item {x : ι} (hx : x ∈ s) : x ∈ P.rest ∨ ∃ z, P.item z = x := by
  obtain hends|hrest := List.mem_append.mp ((P.cover x).mpr hx)
  · right
    obtain ⟨p,hp,he⟩ := List.mem_flatMap.mp (show x ∈ P.pairs.flatMap (fun p ↦ [p.1, p.2]) from hends)
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hp
    simp at he
    rcases he with rfl|rfl
    · exact ⟨(⟨i,hi⟩,true), rfl⟩
    · exact ⟨(⟨i,hi⟩,false), rfl⟩
  · exact Or.inl (Finset.mem_toList.mp hrest)

lemma twice_length_le : 2 * P.pairs.length ≤ s.card := by
  let f (z : Fin P.pairs.length × Bool) : ↥s := ⟨P.item z, P.item_mem z⟩
  have hf : Function.Injective f := fun i j h ↦ P.item_injective (congrArg Subtype.val h)
  simpa [Fintype.card_prod, Nat.mul_comm] using Fintype.card_le_of_injective f hf

end Pairing
end Erdos184.Boundary