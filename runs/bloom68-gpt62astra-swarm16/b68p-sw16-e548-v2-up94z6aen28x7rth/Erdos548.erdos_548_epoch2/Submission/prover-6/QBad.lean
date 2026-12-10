import Submission.QEncode
import Submission.QRoot
import Submission.QWord

/-! ## Failed arrangements are determined by a word of distinct host labels

The word is decoded in parent-before-child order. Each block consists of skipped
non-neighbors followed by the image of the current child, which *is* a neighbor.
-/

namespace Queue548
noncomputable section
open SimpleGraph
open scoped Classical
universe u v
variable {A : Type u} {V : Type v}

private theorem block_eq (P : V → Prop) {u₁ u₂ z₁ z₂ : List V} {x₁ x₂ : V}
    (h₁ : ∀ v ∈ u₁, ¬P v) (h₂ : ∀ v ∈ u₂, ¬P v) (hx₁ : P x₁) (hx₂ : P x₂)
    (h : u₁ ++ x₁ :: z₁ = u₂ ++ x₂ :: z₂) : u₁ = u₂ ∧ x₁ = x₂ ∧ z₁ = z₂ := by
  induction u₁ generalizing u₂ with
  | nil =>
    cases u₂ with
    | nil => exact ⟨rfl, List.cons.inj h⟩
    | cons a t =>
      obtain ⟨hx,_⟩ := List.cons.inj h
      exact (h₂ a List.mem_cons_self (hx ▸ hx₁)).elim
  | cons a u ih =>
    cases u₂ with
    | nil =>
      obtain ⟨hx,_⟩ := List.cons.inj h
      exact (h₁ a List.mem_cons_self (hx ▸ hx₂)).elim
    | cons b v =>
      obtain ⟨hab,ht⟩ := List.cons.inj h
      obtain ⟨huv,hxz⟩ := ih (fun y hy => h₁ y (List.mem_cons_of_mem _ hy))
        (fun y hy => h₂ y (List.mem_cons_of_mem _ hy)) ht
      exact ⟨hab ▸ huv ▸ rfl, hxz⟩

variable [Fintype A] [Fintype V] {T : SimpleGraph A} {G : SimpleGraph V} {r : A}

theorem Rooting.badWord_injective (R : Rooting T r) :
    Function.Injective (fun s : {s : Arr T G // Bad r s} => R.makeWord s.val) := by
  rintro ⟨s, hs⟩ ⟨t, ht⟩ hst
  have heads := List.cons.inj (congrArg Subtype.val hst)
  change s.f r = t.f r ∧ _ at heads
  let tail (s : Arr T G) (i : ℕ) :=
    ((R.kids.drop i).flatMap (fun z => R.skipAt s z ++ [s.f z])) ++ s.Z
  have decodes (i : ℕ) (hi : i ≤ R.kids.length) : tail s i = tail t i ∧
      ∀ z, z ≠ r → R.kids.idxOf z < i → s.f z = t.f z ∧ R.skipAt s z = R.skipAt t z := by
    induction i with
    | zero => exact ⟨(by simpa [tail] using heads.2), fun z _ hz => by omega⟩
    | succ i ih =>
      have hik : i < R.kids.length := hi
      let x := R.kids[i]
      have xn : x ≠ r := (R.mem_kids x).1 (List.getElem_mem hik)
      have idx : R.kids.idxOf x = i := R.nodup.idxOf_getElem i hik
      obtain ⟨hword, before⟩ := ih hik.le
      have hdad : s.f (R.dad x) = t.f (R.dad x) := by
        rcases R.earlier x xn with hd | hd
        · simpa only [hd] using heads.1
        · by_cases h : R.dad x = r
          · simpa only [h] using heads.1
          · exact (before _ h (hd.trans_eq idx)).1
      have hcons (a : Arr T G) : tail a i = R.skipAt a x ++ (a.f x :: tail a (i+1)) := by
        unfold tail; rw [List.drop_eq_getElem_cons hik]
        simp only [x, List.flatMap_cons, List.append_assoc, List.cons_append, List.nil_append]
      rw [hcons s, hcons t] at hword
      obtain ⟨hskip,himage,hnext⟩ := block_eq (G.Adj (s.f (R.dad x)))
        (R.notAdj_skipAt s hs x) (hdad ▸ R.notAdj_skipAt t ht x)
        (s.f.toHom.map_rel' (R.edge x xn)) (hdad ▸ t.f.toHom.map_rel' (R.edge x xn)) hword
      refine ⟨hnext, fun z hz hj => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt|heq
      · exact before _ hz hlt
      · have hzi : R.kids.idxOf z < R.kids.length := heq ▸ hik
        have eqzx : z = x := (List.getElem_idxOf hzi).symm.trans (by simp [x,heq])
        exact eqzx ▸ ⟨himage,hskip⟩
  obtain ⟨hend, hall⟩ := decodes R.kids.length le_rfl
  have hk (z : A) (hz : z ≠ r) := hall z hz (List.idxOf_lt_length_iff.mpr ((R.mem_kids z).2 hz))
  apply Subtype.ext
  apply R.arr_ext
  · intro z
    by_cases hz : z = r
    · simpa only [hz] using heads.1
    · exact (hk z hz).1
  · exact fun z hz => (hk z hz).2
  · simpa [tail] using hend

theorem bad_le (ht : T.IsTree) (r : A) (h2 : 2 ≤ Fintype.card A) :
    Nat.card {s : Arr T G // Bad r s} ≤ Nat.factorial (Fintype.card V) := by
  let R := (rooting_exists ht r h2).some
  rw [← card_word V]
  exact Nat.card_le_card_of_injective _ (R.badWord_injective (G := G))

end
end Queue548
