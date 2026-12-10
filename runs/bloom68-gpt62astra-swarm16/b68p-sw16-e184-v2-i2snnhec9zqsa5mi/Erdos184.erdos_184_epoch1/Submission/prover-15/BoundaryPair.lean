import FormalConjecturesUtil

/-! # Matching paths with equal tags and disjoint vertex supports -/

namespace Erdos184.Boundary

variable {ι τ V : Type*}

def ends (t : List (ι × ι)) : List ι := t.flatMap fun p => [p.1, p.2]

@[simp] lemma ends_nil : ends ([] : List (ι × ι)) = [] := rfl
@[simp] lemma ends_cons (p : ι × ι) (t : List (ι × ι)) :
    ends (p :: t) = p.1 :: p.2 :: ends t := rfl

structure Pairing (s : Finset ι) (ok : ι → ι → Prop) where
  pairs : List (ι × ι)
  rest : Finset ι
  nodup : (ends pairs ++ rest.toList).Nodup
  cover : ∀ a, a ∈ ends pairs ++ rest.toList ↔ a ∈ s
  valid : ∀ p ∈ pairs, ok p.1 p.2
  maximal : ∀ a ∈ rest, ∀ b ∈ rest, a ≠ b → ¬ ok a b

lemma pairing_exists (s : Finset ι) (ok : ι → ι → Prop) : Nonempty (Pairing s ok) := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hasPair : ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ok a b
    · obtain ⟨a, ha, b, hb, hab, hok⟩ := hasPair
      let s' := (s.erase a).erase b
      have lt : s' ⊂ s := Finset.ssubset_of_subset_of_ssubset (Finset.erase_subset _ _) (Finset.erase_ssubset ha)
      obtain ⟨P⟩ := ih s' lt
      have ca : a ∉ ends P.pairs ++ P.rest.toList := fun h => by simpa [s'] using (P.cover _).mp h
      have cb : b ∉ ends P.pairs ++ P.rest.toList := fun h => by simpa [s'] using (P.cover _).mp h
      refine ⟨⟨(a,b)::P.pairs, P.rest, ?_, ?_, ?_, P.maximal⟩⟩
      · simpa [hab,ca,cb,P.nodup] using (show a ≠ b ∧ a ∉ ends P.pairs ++ P.rest.toList ∧
            b ∉ ends P.pairs ++ P.rest.toList ∧ (ends P.pairs ++ P.rest.toList).Nodup from
            ⟨hab,ca,cb,P.nodup⟩)
      · intro x
        simp only [ends_cons, List.cons_append, List.mem_cons, P.cover]
        by_cases h₁ : x = a <;> by_cases h₂ : x = b <;> simp_all [s', Finset.mem_erase]
      · intro p hp
        rcases List.mem_cons.mp hp with rfl|hp
        · exact hok
        · exact P.valid _ hp
    · refine ⟨⟨[],s, by simpa using s.nodup_toList, by simp, by simp, ?_⟩⟩
      exact fun a ha b hb h ne => hasPair ⟨a,ha,b,hb,h,ne⟩

open scoped Classical

lemma Pairing.rest_subset {s : Finset ι} {ok : ι → ι → Prop} (P : Pairing s ok) :
    P.rest ⊆ s := by
  intro a ha
  exact (P.cover a).mp <| List.mem_append_right _ (Finset.mem_toList.mpr ha)

lemma Pairing.mem_left {s : Finset ι} {ok : ι → ι → Prop} (P : Pairing s ok) {p : ι × ι}
    (hp : p ∈ P.pairs) : p.1 ∈ s :=
  (P.cover _).mp <| List.mem_append_left _ (List.mem_flatMap.mpr ⟨p,hp,by simp⟩)

lemma Pairing.mem_right {s : Finset ι} {ok : ι → ι → Prop} (P : Pairing s ok) {p : ι × ι}
    (hp : p ∈ P.pairs) : p.2 ∈ s :=
  (P.cover _).mp <| List.mem_append_left _ (List.mem_flatMap.mpr ⟨p,hp,by simp⟩)

theorem rest_card_le (s : Finset ι) (tag : ι → τ) (supp : ι → Finset V) (K D : ℕ)
    (nonemptySupp : ∀ a ∈ s, (supp a).Nonempty) (small : ∀ a ∈ s, (supp a).card ≤ K)
    (load : ∀ v, (s.filter (fun a => v ∈ supp a)).card ≤ D)
    (P : Pairing s fun a b => tag a = tag b ∧ Disjoint (supp a) (supp b)) :
    P.rest.card ≤ (s.image tag).card * K * D := by
  classical
  have fiber (c : τ) (hc : c ∈ P.rest.image tag) : (P.rest.filter (fun a => tag a = c)).card ≤ K * D := by
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hc
    have hsub : P.rest.filter (fun b => tag b = tag a) ⊆ (supp a).biUnion (fun v => s.filter (fun b => v ∈ supp b)) := by
      intro b hb
      obtain ⟨hb,he⟩ := Finset.mem_filter.mp hb
      have overlap : ¬Disjoint (supp a) (supp b) := by
        by_cases h : a = b
        · subst b
          simpa using (nonemptySupp a (P.rest_subset ha)).ne_empty
        · exact fun hd => P.maximal a ha b hb h ⟨he.symm,hd⟩
      obtain ⟨v,hv,hv'⟩ := Finset.not_disjoint_iff.mp overlap
      exact Finset.mem_biUnion.mpr ⟨v,hv,Finset.mem_filter.mpr ⟨P.rest_subset hb,hv'⟩⟩
    calc
      _ ≤ _ := Finset.card_le_card hsub
      _ ≤ ∑ v ∈ supp a, (s.filter (fun b => v ∈ supp b)).card := Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ supp a, D := Finset.sum_le_sum fun v _ => load v
      _ = (supp a).card * D := by simp
      _ ≤ _ := Nat.mul_le_mul_right D (small a (P.rest_subset ha))
  calc
    P.rest.card = ∑ c ∈ P.rest.image tag, (P.rest.filter (fun a => tag a = c)).card := by
      rw [← Finset.card_eq_sum_card_image]
    _ ≤ ∑ _c ∈ P.rest.image tag, K * D := Finset.sum_le_sum fiber
    _ = (P.rest.image tag).card * K * D := by simp [Nat.mul_assoc]
    _ ≤ (s.image tag).card * K * D := Nat.mul_le_mul_right D <| Nat.mul_le_mul_right K <|
      Finset.card_le_card (Finset.image_subset_image P.rest_subset)

end Erdos184.Boundary
