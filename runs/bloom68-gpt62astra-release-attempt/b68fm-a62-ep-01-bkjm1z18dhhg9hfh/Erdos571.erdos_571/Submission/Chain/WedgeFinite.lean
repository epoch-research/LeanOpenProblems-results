import Submission.Chain.Contract

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Finite reservation, double counting, and simultaneous thinning. The thinning
loss depends on densities and output arity, never on a codegree threshold. -/
namespace SC.Wedge
open Finset
open scoped Classical
noncomputable section

lemma transpose_count {α β : Type*} (U : Finset α) (V : Finset β) (p : α → β → Prop) :
    (∑ x ∈ U, (V.filter (p x)).card) = ∑ y ∈ V, (U.filter (p · y)).card := by
  classical
  simp only [card_filter]; rw [sum_comm]

lemma sum_max {α : Type*} (U : Finset α) (hn : U.Nonempty) (w : α → ℕ) :
    ∃ x ∈ U, (∑ i ∈ U, w i) ≤ U.card * w x := by
  obtain ⟨x,hx,hm⟩ := exists_max_image U w hn
  exact ⟨x,hx,by simpa using sum_le_sum hm⟩

/-- Make a whole family of distinct choices while respecting a previously
reserved set. Only a bounded-forbidden-set choice principle is required. -/
lemma reserve {ι : Type*} [Fintype ι] (bad : Finset ℕ) (ok : ι → ℕ → Prop)
    (pick : ∀ i (Q : Finset ℕ), Q.card < bad.card + Fintype.card ι → ∃ x : ℕ, x ∉ Q ∧ ok i x) :
    ∃ f : ι ↪ ℕ, ∀ i, f i ∉ bad ∧ ok i (f i) := by
  classical
  have aux (U : Finset ι) : ∃ f : ι → ℕ, Set.InjOn f ↑U ∧ ∀ i ∈ U, f i ∉ bad ∧ ok i (f i) := by
    induction U using Finset.induction_on with
    | empty => exact ⟨fun _ ↦ 0, by simp, by simp⟩
    | @insert i U hi ih =>
      obtain ⟨f,hf,hok⟩ := ih
      have hU := card_le_univ (insert i U); rw [card_insert_of_notMem hi] at hU
      have hQ := card_union_le bad (U.image f)
      have hI : (U.image f).card ≤ U.card := card_image_le
      obtain ⟨x,hx,hxi⟩ := pick i (bad ∪ U.image f) (by omega)
      simp only [mem_union, not_or] at hx
      have hup (j) (hj : j ∈ U) : Function.update f i x j = f j := Function.update_of_ne (by aesop) ..
      refine ⟨Function.update f i x, ?_, ?_⟩
      · rw [coe_insert,Set.injOn_insert hi]
        constructor
        · intro a ha b hb eq
          exact hf ha hb (by simpa only [hup _ ha,hup _ hb] using eq)
        · rintro ⟨j,hj,eq⟩
          exact hx.2 (mem_image.mpr ⟨_,hj,by simpa only [hup _ hj,Function.update_self] using eq⟩)
      · intro j hj
        rcases mem_insert.mp hj with rfl|hj
        · simpa using And.intro hx.1 hxi
        · simpa only [hup _ hj] using hok j hj
  obtain ⟨f,hf,ho⟩ := aux univ
  exact ⟨⟨f,fun _ _ eq ↦ hf (mem_univ _) (mem_univ _) eq⟩,fun i ↦ ho i (mem_univ _)⟩

lemma fresh_of_card {S Q : Finset ℕ} (h : Q.card < S.card) : ∃ x ∈ S, x ∉ Q := by
  by_contra! hn
  exact h.not_ge (card_le_card hn)

/-- Pigeonhole over membership signatures. `R` many large menus in a pool
of size `K*d` have `q` members whose intersection is still linear in `d`. -/
theorem thin (K L q : ℕ) : ∃ R L' : ℕ, ∀ {d : ℕ}, 0 < d → ∀ (X : Finset ℕ)
    (s : Fin R → Finset ℕ), X.card ≤ K*d → (∀ i, s i ⊆ X) → (∀ i, d ≤ L*(s i).card) →
    ∃ f : Fin q ↪ Fin R, ∃ S ⊆ X, d ≤ L'*S.card ∧ ∀ j, S ⊆ s (f j) := by
  classical
  let R := L*K*q + 1
  let A := Fintype.card (Finset (Fin R))
  refine ⟨R,L*R*A,?_⟩
  intro d hd X s hX hsub hdeg
  let sig (x : ℕ) := univ.filter fun i : Fin R ↦ x ∈ s i
  let G := X.filter fun x ↦ q ≤ (sig x).card
  have ht : (∑ i, (s i).card) = ∑ x ∈ X, (sig x).card := by
    convert transpose_count (univ : Finset (Fin R)) X (fun i x ↦ x ∈ s i) using 2 with i
    · congr 1; ext x; simp only [mem_filter]; exact ⟨fun h ↦ ⟨hsub i h,h⟩,And.right⟩
    · congr 1; ext; simp [sig]
  have hl : R*d ≤ L*(∑ x ∈ X, (sig x).card) := by
    simpa [← ht, mul_sum] using sum_le_sum (s := univ) (fun i _ ↦ hdeg i)
  have hu : (∑ x ∈ X, (sig x).card) ≤ X.card*q + G.card*R := by
    calc
      _ ≤ ∑ x ∈ X, (q + if q ≤ (sig x).card then R else 0) := by
        apply sum_le_sum; intro x _; split_ifs with h
        · have hx := card_le_univ (sig x); simp at hx; omega
        · omega
      _ = _ := by simp [sum_add_distrib,← sum_filter,G]
  have hG : d ≤ L*R*G.card := by
    have he := (Nat.mul_le_mul_left L hu).trans (Nat.mul_le_mul_left L (Nat.add_le_add_right (Nat.mul_le_mul_right q hX) _))
    change (L*K*q+1)*d ≤ _ at hl; rw [Nat.succ_mul] at hl
    nlinarith only [hl, he]
  obtain ⟨p,_,hp⟩ := sum_max (univ : Finset (Finset (Fin R))) (univ_nonempty)
    (fun p ↦ (G.filter fun x ↦ sig x = p).card)
  rw [← card_eq_sum_card_fiberwise (s := G) (f := sig) (t := univ) (fun _ _ ↦ mem_univ _)] at hp
  let S := G.filter fun x ↦ sig x = p
  have hS : d ≤ L*R*A*S.card := by
    simpa [A,S,mul_assoc] using hG.trans (Nat.mul_le_mul_left (L*R) hp)
  have hspos : S.Nonempty := card_pos.mp (by by_contra! h; rw [Nat.le_zero.mp h,mul_zero] at hS; omega)
  obtain ⟨x,hx⟩ := hspos
  obtain ⟨hx,he⟩ := mem_filter.mp hx
  have hn : q ≤ p.card := he ▸ (mem_filter.mp hx).2
  let f : Fin q ↪ Fin R := ((Fin.castLEEmb hn).trans p.equivFin.symm.toEmbedding).trans (Function.Embedding.subtype _)
  refine ⟨f,S,(filter_subset ..).trans (filter_subset ..),hS,?_⟩
  intro j y hy
  have hj : f j ∈ p := (p.equivFin.symm (Fin.castLEEmb hn j)).prop
  rw [← (mem_filter.mp hy).2] at hj
  exact (mem_filter.mp hj).2

end
end SC.Wedge
