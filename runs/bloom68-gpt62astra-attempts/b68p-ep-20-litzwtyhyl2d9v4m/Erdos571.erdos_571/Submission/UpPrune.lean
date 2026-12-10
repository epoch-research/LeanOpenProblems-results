import Submission.UpHeavySpec

/-! Peeling sparse endpoint-pair and suffix fibers, with a loss charged once per label. -/
namespace E571.Up
noncomputable section
open Finset Function SimpleGraph
open scoped Classical

private theorem shrink_label {α β : Type*} [DecidableEq β] (s : Finset α) (f : α → β) {a : α} (ha : a ∈ s) :
    ((s \ fib s f (f a)).image f).card < (s.image f).card := by
  apply card_lt_card; apply ssubset_iff_subset_ne.mpr; refine ⟨image_subset_image sdiff_subset,?_⟩
  intro eq; have hh := mem_image_of_mem f ha; rw [← eq] at hh
  obtain ⟨b,hb,hf⟩ := mem_image.mp hh; exact (mem_sdiff.mp hb).2 (mem_fib.mpr ⟨(mem_sdiff.mp hb).1,hf⟩)

theorem peel {α β γ : Type*} [DecidableEq β] [DecidableEq γ] (s : Finset α) (f : α → β) (g : α → γ) (D : ℕ) :
    ∃ t ⊆ s, s.card ≤ t.card + D*((s.image f).card + (s.image g).card) ∧
      ∀ p ∈ t, D < (fib t f (f p)).card ∧ D < (fib t g (g p)).card := by
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | h n ih =>
    by_cases ok : ∀ p ∈ s, D < (fib s f (f p)).card ∧ D < (fib s g (g p)).card
    · exact ⟨s,Subset.rfl,by omega,ok⟩
    push_neg at ok; obtain ⟨p,hp,hp'⟩ := ok
    have step (u : Finset _) (hu : u ⊆ s) (hu' : u.card < n) (hloss : n ≤ u.card+D)
        (hl : (u.image f).card+(u.image g).card+1 ≤ (s.image f).card+(s.image g).card) :
        ∃ t ⊆ s, n ≤ t.card + D*((s.image f).card + (s.image g).card) ∧
          ∀ p ∈ t, D < (fib t f (f p)).card ∧ D < (fib t g (g p)).card := by
      obtain ⟨t,ht,hsz,hsep⟩ := ih _ hu' (s := u) rfl
      have hh := Nat.mul_le_mul_left D hl; rw [Nat.mul_add,Nat.mul_one] at hh
      exact ⟨t,ht.trans hu,by omega,hsep⟩
    by_cases hf : D < (fib s f (f p)).card
    · have hg := hp' hf
      have hsize := card_sdiff_add_card_eq_card (s := fib s g (g p)) (t := s) (fun _ hp => (mem_fib.mp hp).1)
      have hpos := card_pos.mpr (show (fib s g (g p)).Nonempty from ⟨p,mem_fib.mpr ⟨hp,rfl⟩⟩)
      apply step (s \ fib s g (g p)) sdiff_subset (by omega) (by omega)
      have := shrink_label s g hp; have := card_le_card (image_subset_image (f := f) (sdiff_subset (s := s) (t := fib s g (g p)))); omega
    · have hsize := card_sdiff_add_card_eq_card (s := fib s f (f p)) (t := s) (fun _ hp => (mem_fib.mp hp).1)
      have hpos := card_pos.mpr (show (fib s f (f p)).Nonempty from ⟨p,mem_fib.mpr ⟨hp,rfl⟩⟩)
      apply step (s \ fib s f (f p)) sdiff_subset (by omega) (by omega)
      have := shrink_label s f hp; have := card_le_card (image_subset_image (f := g) (sdiff_subset (s := s) (t := fib s f (f p)))); omega

abbrev tail {V : Type} {j : ℕ} := @seg V j 1 (j-1)

theorem prune_paths {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {d K B D M j : ℕ} (hj : 1 ≤ j) (hd : 4*B*D*K^(j-1) ≤ d) (hM : 4*D ≤ M) (hdeg : ∀ v, G.degree v ≤ K*d)
    (s : Finset (Word V j)) (hw : ∀ p ∈ s, Arc G p) (hden : Fintype.card V*d^j ≤ B*s.card)
    (hrich : ∀ p ∈ s, M < (fib s ends (ends p)).card) :
    ∃ t ⊆ s, Fintype.card V*d^j ≤ (2*B)*t.card ∧
      ∀ p ∈ t, D < (fib t ends (ends p)).card ∧ D < (fib t tail (tail p)).card := by
  obtain ⟨t,ht,hcnt,hcore⟩ := peel s ends tail D
  have hp : (s.image ends).card*(4*D) ≤ s.card := fibers_ge (fun xy hxy => by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hxy; exact hM.trans (hrich p hp).le)
  have htail : (s.image tail).card ≤ Fintype.card V*(K*d)^(j-1) := arc_count hdeg _ (by
    intro p hp; obtain ⟨q,hq,rfl⟩ := mem_image.mp hp; exact (hw q hq).seg (by omega))
  have ht' : 4*B*D*(s.image tail).card ≤ Fintype.card V*d^j := calc
    _ ≤ 4*B*D*(Fintype.card V*(K*d)^(j-1)) := Nat.mul_le_mul_left _ htail
    _ = Fintype.card V * d^(j-1) * (4*B*D*K^(j-1)) := by rw [mul_pow]; ring
    _ ≤ Fintype.card V*d^(j-1)*d := Nat.mul_le_mul_left _ hd
    _ = _ := by rw [mul_assoc,← pow_succ,show j-1+1=j by omega]
  have hp' := Nat.mul_le_mul_left B hp
  have hl := Nat.mul_le_mul_left B hcnt
  have h1 : 4*(B*(D*(s.image ends).card)) ≤ B*s.card := by calc
    _ = B*((s.image ends).card*(4*D)) := by ring
    _ ≤ _ := hp'
  have h2 : 4*(B*(D*(s.image tail).card)) ≤ B*s.card := by simpa [mul_assoc] using ht'.trans hden
  have h3 : B*s.card ≤ B*t.card+B*(D*(s.image ends).card)+B*(D*(s.image tail).card) := by simpa [mul_add,add_assoc] using hl
  refine ⟨t,ht,hden.trans ?_,hcore⟩; rw [mul_assoc]; omega

end
end E571.Up
