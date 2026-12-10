import FormalConjecturesUtil

/-! # Finite choice of disjoint footprints with a common exclusion set -/
namespace Erdos713.BoolNet
open Finset
open scoped Classical

/-- A uniform bound on the footprint of a finite family. -/
theorem wiring_card_biUnion {I V : Type*} (ids : Finset I) (f : I → Finset V)
    {d : ℕ} (hf : ∀ i ∈ ids, (f i).card ≤ d) : (ids.biUnion f).card ≤ ids.card * d := by
  calc
    _ ≤ ∑ i ∈ ids, (f i).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ ids, d := Finset.sum_le_sum hf
    _ = _ := by simp

/-- Choose an element of `cand` not in the already reserved set `S`. -/
theorem wiring_choose_not_mem {V : Type*} (cand S : Finset V) (h : S.card < cand.card) :
    ∃ x ∈ cand, x ∉ S := by
  by_contra! hn
  exact h.not_ge (Finset.card_le_card hn)

/-- Greedy finite packing. Each request may choose an object with a specified
footprint disjoint from a forbidden set. This gives simultaneous choices
outside the initial forbidden set, with pairwise disjoint footprints. -/
theorem choose_disjoint_footprints {I V : Type*} [Fintype I] {X : I → Type*}
    (S : Finset V) (d : ℕ) (foot : (i : I) → X i → Finset V)
    (Good : (i : I) → X i → Prop)
    (hd : ∀ i x, (foot i x).card ≤ d)
    (havail : ∀ i (U : Finset V), U.card ≤ S.card + Fintype.card I * d →
      ∃ x, Good i x ∧ Disjoint (foot i x) U) :
    ∃ f : ∀ i, X i, (∀ i, Good i (f i)) ∧ (∀ i, Disjoint (foot i (f i)) S) ∧
      Pairwise (fun i j => Disjoint (foot i (f i)) (foot j (f j))) := by
  classical
  let go (ids : Finset I) := ∃ f : ∀ i, X i,
      (∀ i ∈ ids, Good i (f i)) ∧ (∀ i ∈ ids, Disjoint (foot i (f i)) S) ∧
      ∀ i ∈ ids, ∀ j ∈ ids, i ≠ j → Disjoint (foot i (f i)) (foot j (f j))
  have rec' (ids : Finset I) : go ids := by
    induction ids using Finset.induction_on with
    | empty =>
      refine ⟨fun i => Classical.choose (havail i ∅ (by simp)), ?_⟩
      simp
    | @insert i ids hi ih =>
      obtain ⟨f,fg,fs,fp⟩ := ih
      let U := S ∪ ids.biUnion (fun j => foot j (f j))
      have hUb : U.card ≤ S.card + Fintype.card I * d := calc
        _ ≤ S.card + (ids.biUnion (fun j => foot j (f j))).card := Finset.card_union_le ..
        _ ≤ S.card + ids.card * d := Nat.add_le_add_left (wiring_card_biUnion ids _
          (fun j _ => hd j (f j))) _
        _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ (Finset.card_le_univ ids)) _
      obtain ⟨x,hg,hxu⟩ := havail i U hUb
      obtain ⟨hxs,hx⟩ := Finset.disjoint_union_right.mp hxu
      have hxf := (Finset.disjoint_biUnion_right _ _ _).mp hx
      refine ⟨Function.update f i x, ?_, ?_, ?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · simpa using hg
        · simpa [Function.update_of_ne (show j ≠ i by aesop)] using fg j hj
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · simpa using hxs
        · simpa [Function.update_of_ne (show j ≠ i by aesop)] using fs j hj
      · intro j hj k hk hjk
        rcases Finset.mem_insert.mp hj with rfl | hj
        · have hk' := Finset.mem_of_mem_insert_of_ne hk hjk.symm
          simpa [Function.update_of_ne hjk.symm] using hxf k hk'
        rcases Finset.mem_insert.mp hk with rfl | hk
        · simpa [Function.update_of_ne hjk] using (hxf j (Finset.mem_of_mem_insert_of_ne hj hjk)).symm
        · have hj' : j ≠ i := by aesop
          have hk' : k ≠ i := by aesop
          simpa [Function.update_of_ne hj', Function.update_of_ne hk'] using fp j hj k hk hjk
  obtain ⟨f,fg,fs,fp⟩ := rec' Finset.univ
  exact ⟨f, fun j => fg j (by simp), fun j => fs j (by simp),
    fun {i j} hij => fp i (by simp) j (by simp) hij⟩

/-- Append simultaneously chosen injections to a given labelled embedding. -/
theorem graft_footprints {A I B V : Type*} [Fintype A] [Fintype I] [Fintype B]
    {X : I → Type*} (a : A ↪ V) (enc : ∀ i, X i → (B ↪ V))
    (Good : ∀ i, X i → Prop)
    (avail : ∀ i (U : Finset V), U.card ≤ Fintype.card A + Fintype.card I * Fintype.card B →
      ∃ x, Good i x ∧ ∀ b, enc i x b ∉ U) :
    ∃ (f : ∀ i, X i) (e : (A ⊕ I × B) ↪ V), (∀ i, Good i (f i)) ∧
      (∀ z, e (.inl z) = a z) ∧ ∀ i b, e (.inr (i,b)) = enc i (f i) b := by
  classical
  let S := Finset.univ.map a
  let foot (i : I) (x : X i) := Finset.univ.map (enc i x)
  obtain ⟨f,hf,hs,hh⟩ := choose_disjoint_footprints S (Fintype.card B) foot Good
    (by simp [foot]) (by
      intro i U hU
      obtain ⟨x,hg,hx⟩ := avail i U (by simpa [S] using hU)
      refine ⟨x,hg,Finset.disjoint_left.mpr ?_⟩
      intro v hv
      obtain ⟨b,_,rfl⟩ := Finset.mem_map.mp hv
      exact hx b)
  let e : A ⊕ I × B → V := Sum.elim a (fun (i,b) => enc i (f i) b)
  have he : Function.Injective e := by
    apply Sum.elim_injective.mpr
    refine ⟨a.injective, ?_, ?_⟩
    · rintro ⟨i,b⟩ ⟨j,c⟩ h
      by_cases hij : i=j
      · subst j
        exact congrArg (fun x => (i,x)) ((enc i (f i)).injective h)
      · exfalso
        apply Finset.disjoint_left.mp (hh hij)
        · exact Finset.mem_map.mpr ⟨b,Finset.mem_univ _,rfl⟩
        · exact Finset.mem_map.mpr ⟨c,Finset.mem_univ _,h.symm⟩
    · rintro z ⟨i,b⟩ hz
      apply Finset.disjoint_left.mp (hs i)
      · exact Finset.mem_map.mpr ⟨b,Finset.mem_univ _,rfl⟩
      · exact Finset.mem_map.mpr ⟨z,Finset.mem_univ _,hz⟩
  exact ⟨f,⟨e,he⟩,hf,fun _ => rfl,fun _ _ => rfl⟩

end Erdos713.BoolNet
