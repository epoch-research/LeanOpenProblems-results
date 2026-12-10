import Submission.Proof713.AliasMixAPI

/-! Finite sampling by deferred decisions. An unconstrained vertex costs `D²`, a
neighbor costs `D`, and a vertex joining two already specified roles costs at
most two after deleting the heavy wedges. No probabilistic independence of
conditional choices is needed. -/
open SimpleGraph Finset Function
namespace Erdos713.AliasLow
open Erdos713.Seq

section
variable {R V : Type*} [DecidableEq R] [Fintype V]

def Thin (adj : R → Finset R) (G : SimpleGraph V) (f : R → V) : Prop :=
  ∀ v, ∀ p ∈ adj v, ∀ q ∈ adj v, p ≠ q → cd G (f p) (f q) ≤ 2

def price (thin : Bool) (adj : R → Finset R) (s : Finset R) (v : R) : ℕ :=
  if v ∈ s then 0 else if thin ∧ 2 ≤ (s ∩ adj v).card then 0 else
  if (s ∩ adj v).Nonempty then 1 else 2

def work (thin : Bool) (adj : R → Finset R) (s : Finset R) : List R → ℕ
  | [] => 0
  | v :: vs => price thin adj s v + work thin adj (insert v s) vs

open scoped Classical in
private lemma step_bound (thin : Bool) (adj : R → Finset R) (G : SimpleGraph V) (D : ℕ)
    (hn : Fintype.card V ≤ D^2) (hd : ∀ v, (nbr G v).card ≤ D)
    (E : Finset (R → V)) (s : Finset R) (v : R)
    (hE : ∀ f ∈ E, Fits adj G f ∧ (thin = true → Thin adj G f))
    (hs : ∀ f ∈ E, ∀ g ∈ E, ∀ p ∈ s, f p = g p) :
    (E.image (fun f => f v)).card ≤ 2 * D^(price thin adj s v) := by
  classical
  obtain rfl|⟨f,hf⟩ := E.eq_empty_or_nonempty
  · simp
  by_cases hv : v ∈ s
  · have h : E.image (fun g => g v) ⊆ {f v} := image_subset_iff.mpr fun g hg =>
      mem_singleton.mpr (hs g hg f hf v hv)
    simpa [price, hv] using (card_le_card h).trans (by simp : ({f v} : Finset V).card ≤ 2)
  by_cases h₂ : thin ∧ 2 ≤ (s ∩ adj v).card
  · obtain ⟨p,hp,q,hq,hpq⟩ := one_lt_card.mp h₂.2
    obtain ⟨hps,hpa⟩ := mem_inter.mp hp; obtain ⟨hqs,hqa⟩ := mem_inter.mp hq
    have h : E.image (fun g => g v) ⊆ common G (f p) (f q) := by
      apply image_subset_iff.mpr; intro g hg
      rw [←hs g hg f hf p hps, ←hs g hg f hf q hqs]; exact mem_common.mpr
        ⟨(hE g hg).1 _ _ hpa,(hE g hg).1 _ _ hqa⟩
    simpa [price,hv,h₂] using (card_le_card h).trans ((hE f hf).2 h₂.1 v p hpa q hqa hpq)
  by_cases h₁ : (s ∩ adj v).Nonempty
  · have h₁' := h₁; obtain ⟨p,hp⟩ := h₁'; obtain ⟨hps,hpa⟩ := mem_inter.mp hp
    have h : E.image (fun g => g v) ⊆ nbr G (f p) := image_subset_iff.mpr fun g hg => by
      rw [←hs g hg f hf p hps]; exact mem_nbr.mpr ((hE g hg).1 _ _ hpa)
    simpa [price,hv,h₂,h₁] using (card_le_card h).trans ((hd _).trans (by omega : D ≤ 2*D))
  simpa [price,hv,h₂,h₁] using (card_le_univ (E.image (fun g => g v))).trans
    (hn.trans (by omega : D^2 ≤ 2*D^2))

/-- Bound a fiber in which the roles in `s` have been pinned. -/
theorem sampling_fiber (thin : Bool) (adj : R → Finset R) (G : SimpleGraph V) (D : ℕ)
    (hn : Fintype.card V ≤ D^2) (hd : ∀ v, (nbr G v).card ≤ D)
    (order : List R) (s : Finset R) (E : Finset (R → V))
    (hc : ∀ v, v ∈ s ∨ v ∈ order)
    (hE : ∀ f ∈ E, Fits adj G f ∧ (thin = true → Thin adj G f))
    (hs : ∀ f ∈ E, ∀ g ∈ E, ∀ p ∈ s, f p = g p) :
    E.card ≤ 2^order.length * D^(work thin adj s order) := by
  classical
  induction order generalizing E s with
  | nil =>
    simp only [List.length_nil, work, pow_zero, mul_one]; apply card_le_one.mpr
    intro f hf g hg; ext v; exact hs f hf g hg _ ((hc v).resolve_right (by simp))
  | cons v vs ih =>
    let F := fun f : R → V => f v
    let m := 2^vs.length * D^(work thin adj (insert v s) vs)
    have hh (a : V) : (E.filter fun f => F f = a).card ≤ m := by
      apply ih
      · intro p; rcases hc p with hp|hp
        · exact Or.inl (mem_insert_of_mem hp)
        · rcases List.mem_cons.mp hp with rfl|h
          · exact Or.inl (mem_insert_self ..)
          · exact Or.inr h
      · intro f hf; exact hE f (mem_filter.mp hf).1
      · intro f hf g hg p hp; rcases mem_insert.mp hp with rfl|hp
        · exact (mem_filter.mp hf).2.trans (mem_filter.mp hg).2.symm
        · exact hs f (mem_filter.mp hf).1 g (mem_filter.mp hg).1 _ hp
    have b := card_le_mul_card_image (f := F) E m (fun a _ => hh a)
    have c := step_bound thin adj G D hn hd E s v hE hs
    calc E.card ≤ m * (E.image F).card := b
         _ ≤ m * (2 * D^(price thin adj s v)) := Nat.mul_le_mul_left _ c
         _ = _ := by simp [m, work, pow_add, pow_succ]; ring

/-- Uniformly count a union of at most `|ι|` exceptional tests, with any overlaps. -/
theorem count_tests {α ι : Type*} [Fintype ι] (E : Finset α) (P : ι → α → Prop) (M : ℕ)
    [∀ i, DecidablePred (P i)] [DecidablePred (fun a => ∃ i, P i a)]
    (h : ∀ i, (E.filter (P i)).card ≤ M) :
    (E.filter fun a => ∃ i, P i a).card ≤ Fintype.card ι * M := by
  classical
  have incl : (E.filter fun a => ∃ i, P i a) ⊆ univ.biUnion (fun i => E.filter (P i)) := by
    intro a ha; obtain ⟨he,i,hi⟩ := mem_filter.mp ha
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨he,hi⟩⟩
  exact (card_le_card incl).trans ((card_biUnion_le).trans (by
    simpa using sum_le_sum (s := univ) (fun i _ => h i)))

end
end Erdos713.AliasLow
