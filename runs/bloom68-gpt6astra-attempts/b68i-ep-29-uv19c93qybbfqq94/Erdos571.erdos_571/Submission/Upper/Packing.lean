import Submission.Upper.FiniteCounting

/-!
# Bounded-conflict greedy packing

Finite maximality and covering give the exact bounded-degree packing bound.
The specializations supply internally disjoint path bundles and the final
auxiliary-edge packing (distinct branch pairs plus disjoint interiors).
-/

namespace Erdos571.Upper

open Finset Function

/-- A symmetric conflict relation of degree at most `D` has a conflict-free
subfamily of size at least `|s|/D`. Reflexivity is required only on `s`. -/
theorem bounded_conflict_packing {A : Type*} [DecidableEq A]
    (s : Finset A) (E : A → A → Prop) [DecidableRel E]
    (hsymm : ∀ ⦃a b⦄, E a b → E b a) (hrefl : ∀ a ∈ s, E a a) (D : ℕ)
    (hD : ∀ a ∈ s, (s.filter (E a)).card ≤ D) :
    ∃ t : Finset A, t ⊆ s ∧ (t : Set A).Pairwise (fun a b => ¬ E a b) ∧ s.card ≤ D * t.card := by
  classical
  let choices : Finset (Finset A) := s.powerset.filter (fun (t : Finset A) => (t : Set A).Pairwise (fun a b => ¬ E a b))
  have hc : choices.Nonempty := ⟨∅, by simp [choices]⟩
  obtain ⟨t, ht, hmax⟩ := choices.exists_max_image Finset.card hc
  have hts : t ⊆ s := mem_powerset.mp (mem_filter.mp ht).1
  have hind : (t : Set A).Pairwise (fun a b => ¬ E a b) := (mem_filter.mp ht).2
  have hcover : ∀ a ∈ s, ∃ b ∈ t, E b a := by
    intro a ha
    by_contra hn
    push Not at hn
    have hat : a ∉ t := fun h => hn a h (hrefl a ha)
    have hi : ((insert a t : Finset A) : Set A).Pairwise (fun x y => ¬ E x y) := by
      intro x hx y hy hxy
      rcases mem_insert.mp hx with rfl | hxt
      · rcases mem_insert.mp hy with rfl | hyt
        · exact (hxy rfl).elim
        · exact fun h => hn y hyt (hsymm h)
      · rcases mem_insert.mp hy with rfl | hyt
        · exact hn x hxt
        · exact hind hxt hyt hxy
    have hmem : insert a t ∈ choices := by
      refine mem_filter.mpr ⟨mem_powerset.mpr ?_, hi⟩
      exact insert_subset ha hts
    have hh := hmax (insert a t) hmem
    rw [card_insert_of_notMem hat] at hh
    omega
  refine ⟨t, hts, hind, ?_⟩
  calc
    s.card ≤ (t.biUnion (fun b => s.filter (E b))).card := by
      apply card_le_card
      intro a ha
      obtain ⟨b, hb, hba⟩ := hcover a ha
      exact mem_biUnion.mpr ⟨b, hb, mem_filter.mpr ⟨ha, hba⟩⟩
    _ ≤ ∑ b ∈ t, (s.filter (E b)).card := card_biUnion_le
    _ ≤ ∑ _b ∈ t, D := sum_le_sum fun b hb => hD b (hts hb)
    _ = D * t.card := by simp [mul_comm]

/-- Collision with a fixed support is covered by its individual vertices. -/
theorem card_support_conflicts_le {A V : Type*} [DecidableEq A] [DecidableEq V]
    (s : Finset A) (support : A → Finset V) (a : A) (M : ℕ)
    (hM : ∀ v ∈ support a, (s.filter (fun b => v ∈ support b)).card ≤ M) :
    (s.filter (fun b => ¬ Disjoint (support a) (support b))).card ≤ (support a).card * M := by
  classical
  calc
    _ ≤ ((support a).biUnion (fun v => s.filter (fun b => v ∈ support b))).card := by
      apply card_le_card
      intro b hb
      obtain ⟨v, hva, hvb⟩ := not_disjoint_iff.mp (mem_filter.mp hb).2
      exact mem_biUnion.mpr ⟨v, hva, mem_filter.mpr ⟨(mem_filter.mp hb).1, hvb⟩⟩
    _ ≤ ∑ v ∈ support a, (s.filter (fun b => v ∈ support b)).card := card_biUnion_le
    _ ≤ ∑ _v ∈ support a, M := sum_le_sum hM
    _ = _ := by simp

/-- Bounded support size and vertex multiplicity produce pairwise disjoint
supports. No assumption of distinct endpoints or graph structure is needed. -/
theorem bounded_support_packing {A V : Type*} [DecidableEq A] [DecidableEq V]
    (s : Finset A) (support : A → Finset V) (r M : ℕ)
    (hnonempty : ∀ a ∈ s, (support a).Nonempty)
    (hr : ∀ a ∈ s, (support a).card ≤ r)
    (hM : ∀ v, (s.filter (fun a => v ∈ support a)).card ≤ M) :
    ∃ t : Finset A, t ⊆ s ∧ (t : Set A).Pairwise (fun a b => Disjoint (support a) (support b)) ∧
      s.card ≤ (r * M) * t.card := by
  classical
  obtain ⟨t, hts, hind, hcard⟩ := bounded_conflict_packing s
    (fun a b => ¬ Disjoint (support a) (support b))
    (fun _ _ h hn => h hn.symm)
    (fun a ha => by simpa using (hnonempty a ha).ne_empty)
    (r * M) (fun a ha =>
      (card_support_conflicts_le s support a M (fun v _ => hM v)).trans
        (Nat.mul_le_mul_right _ (hr a ha)))
  refine ⟨t, hts, ?_, hcard⟩
  intro a ha b hb hab
  exact not_not.mp (hind ha hb hab)

/-- Distinct keys and disjoint supports can be enforced simultaneously. This
is the finite greedy matching step for the auxiliary graph: keys are branch
pairs, while supports are middle interiors. -/
theorem keyed_support_packing {A V K : Type*}
    [DecidableEq A] [DecidableEq V] [DecidableEq K]
    (s : Finset A) (key : A → K) (support : A → Finset V) (C r M : ℕ)
    (hC : ∀ a ∈ s, (s.filter (fun b => key b = key a)).card ≤ C)
    (hr : ∀ a ∈ s, (support a).card ≤ r)
    (hM : ∀ v, (s.filter (fun a => v ∈ support a)).card ≤ M) :
    ∃ t : Finset A, t ⊆ s ∧
      (t : Set A).Pairwise (fun a b => key a ≠ key b ∧ Disjoint (support a) (support b)) ∧
      s.card ≤ (C + r * M) * t.card := by
  classical
  let E : A → A → Prop := fun a b => key b = key a ∨ ¬ Disjoint (support a) (support b)
  have hsym : ∀ ⦃a b⦄, E a b → E b a := by
    intro a b hab
    rcases hab with h | h
    · exact Or.inl h.symm
    · exact Or.inr (fun h' => h h'.symm)
  have hbound (a : A) (ha : a ∈ s) : (s.filter (E a)).card ≤ C + r * M := by
    calc
      _ ≤ (s.filter (fun b => key b = key a)).card +
          (s.filter (fun b => ¬ Disjoint (support a) (support b))).card := by
        rw [show s.filter (E a) = (s.filter (fun b => key b = key a)) ∪
          (s.filter (fun b => ¬ Disjoint (support a) (support b))) by
            ext b; simp [E, and_or_left]]
        exact card_union_le _ _
      _ ≤ C + (support a).card * M :=
        add_le_add (hC a ha) (card_support_conflicts_le s support a M (fun v _ => hM v))
      _ ≤ C + r * M := Nat.add_le_add_left (Nat.mul_le_mul_right _ (hr a ha)) _
  obtain ⟨t, hts, hind, hcard⟩ := bounded_conflict_packing s E hsym
    (fun _ _ => Or.inl rfl) (C + r * M) hbound
  refine ⟨t, hts, ?_, hcard⟩
  intro a ha b hb hab
  have hn := hind ha hb hab
  exact ⟨fun h => hn (Or.inl h.symm), not_not.mp (fun h => hn (Or.inr h))⟩

/-- A disjoint bundle larger than a forbidden set has a member whose support
avoids that set. Each forbidden vertex can block at most one bundle member. -/
theorem exists_avoiding_of_disjoint {A V : Type*} [DecidableEq A] [DecidableEq V]
    (s : Finset A) (support : A → Finset V) (Z : Finset V)
    (hdisj : (s : Set A).Pairwise (fun a b => Disjoint (support a) (support b)))
    (hcard : Z.card < s.card) :
    ∃ a ∈ s, Disjoint (support a) Z := by
  classical
  by_contra hn
  push Not at hn
  have hx (a : s) : ∃ v, v ∈ support a.val ∧ v ∈ Z := not_disjoint_iff.mp (hn a.val a.property)
  choose f hf using hx
  let g : s → Z := fun a => ⟨f a, (hf a).2⟩
  have hg : Injective g := by
    intro a b hab
    apply Subtype.ext
    by_contra hne
    have hd := hdisj a.property b.property hne
    have he : f a = f b := congrArg (fun z : Z => z.val) hab
    exact (Finset.disjoint_left.mp hd) (hf a).1 (he ▸ (hf b).1)
  have hc := Fintype.card_le_of_injective g hg
  simp only [Fintype.card_coe] at hc
  omega

end Erdos571.Upper
