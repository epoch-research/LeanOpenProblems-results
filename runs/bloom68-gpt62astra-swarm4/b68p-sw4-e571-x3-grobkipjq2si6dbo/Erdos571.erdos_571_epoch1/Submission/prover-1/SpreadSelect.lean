import Submission.HeavyAPI
/-! Finite selection tools for counting a color-respecting, conflict-free layer of witnesses. -/
namespace Erdos571.Spread
open Finset Function
open scoped Classical
/-- A fixed color assignment realizes a constant fraction of the injections. -/
theorem choose_role_colors {J W : Type} [Fintype W] [Fintype J] [Nonempty J]
    (P : Finset (J → W)) (hi : ∀ p ∈ P, Injective p) :
    ∃ c : W → J, P.card ≤ (Fintype.card J)^(Fintype.card J) *
      (P.filter fun p ↦ ∀ i, c (p i) = i).card := by
  classical
  let good (p : J → W) (c : W → J) := ∀ i, c (p i) = i
  let assignments := Fintype.card (W → J)
  let cost := Fintype.card (J → J)
  let Q (c : W → J) := P.filter fun p ↦ good p c
  have bound (p : J → W) (hp : p ∈ P) : assignments ≤ (univ.filter (good p)).card * cost := by
    let rep (c : W → J) (w : W) := if h : ∃ i, p i = w then h.choose else c w
    have hr (c : W → J) : good p (rep c) := by
      intro i; dsimp [rep]; rw [dif_pos (show ∃ j, p j = p i from ⟨i,rfl⟩)]
      exact hi p hp (Classical.choose_spec (show ∃ j, p j = p i from ⟨i,rfl⟩))
    let enc (c : W → J) : (W → J) × (J → J) := (rep c,c ∘ p)
    have he : Injective enc := by
      intro c c' he; have hf := congrArg Prod.fst he; have hs := congrArg Prod.snd he
      funext w; by_cases hw : ∃ i, p i = w
      · obtain ⟨i,rfl⟩ := hw; exact congrFun hs i
      · simpa [enc,rep,hw] using congrFun hf w
    have hcard := card_le_card_of_injOn (s := univ) (t := univ.filter (good p) ×ˢ univ) enc
      (fun c _ ↦ mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,hr c⟩,mem_univ _⟩) he.injOn
    simpa [assignments,cost] using hcard
  obtain ⟨c,_,hc⟩ := univ.exists_max_image (fun c : W → J ↦ (Q c).card) univ_nonempty
  refine ⟨c, ?_⟩
  have exchange : ∑ p ∈ P, (univ.filter (good p)).card = ∑ c', (Q c').card := by
    simp only [Q,card_filter]; rw [sum_comm]
  have hh : assignments * P.card ≤ assignments * (cost * (Q c).card) := calc
    _ = ∑ _ ∈ P, assignments := by simp [mul_comm]
    _ ≤ ∑ p ∈ P, (univ.filter (good p)).card * cost := sum_le_sum bound
    _ = (∑ c', (Q c').card) * cost := by rw [← sum_mul,exchange]
    _ ≤ (assignments * (Q c).card) * cost := by
      apply Nat.mul_le_mul_right; simpa [assignments] using (sum_le_card_nsmul (univ : Finset (W → J)) (fun c' ↦ (Q c').card) _ hc)
    _ = _ := by ring
  have ha : 0 < assignments := Fintype.card_pos
  simpa [cost, Q, good] using Nat.le_of_mul_le_mul_left hh ha

/-- A largest fiber, in the denominator-free form including empty fibers. -/
theorem max_fiber {α β : Type} [Fintype β] [Nonempty β] (s : Finset α) (f : α → β) :
    ∃ b, s.card ≤ Fintype.card β * (s.filter fun a ↦ f a = b).card := by
  classical
  obtain ⟨b,_,hb⟩ := univ.exists_max_image (fun b ↦ (s.filter fun a ↦ f a = b).card) univ_nonempty
  refine ⟨b, ?_⟩
  simpa [mul_comm] using (card_le_mul_card_image_of_maps_to (fun a (_ : a ∈ s) ↦ mem_univ (f a)) _ hb)

/-- Greedy packing with bounded symmetric conflict neighborhoods (including the vertex itself). -/
theorem thin_conflicts {α : Type} (P : Finset α) (R : α → α → Prop) (M : ℕ)
    (hself : ∀ p, R p p) (hsym : ∀ p q, R p q → R q p)
    (hdeg : ∀ p ∈ P, (P.filter (R p)).card ≤ M) :
    ∃ T ⊆ P, (∀ p ∈ T, ∀ q ∈ T, R p q → p = q) ∧ P.card ≤ M * T.card := by
  classical
  let nice (T : Finset α) := ∀ p ∈ T, ∀ q ∈ T, R p q → p = q
  let F := P.powerset.filter nice
  have hF : F.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [nice]⟩⟩
  obtain ⟨T,hT,hmax⟩ := F.exists_max_image card hF
  rcases mem_filter.mp hT with ⟨ht,hn⟩
  have hsub := mem_powerset.mp ht
  refine ⟨T,hsub,hn,?_⟩
  have cov : P ⊆ T.biUnion (fun p ↦ P.filter (R p)) := by
    intro a ha; by_contra! notin
    have hnone : ∀ x ∈ T, ¬ R x a := fun x hx hr ↦ notin (mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨ha,hr⟩⟩)
    have haT : a ∉ T := fun h ↦ hnone _ h (hself a)
    have hi : insert a T ∈ F := by
      apply mem_filter.mpr ⟨mem_powerset.mpr (insert_subset ha hsub),?_⟩
      intro x hx y hy hxy; rcases mem_insert.mp hx with h₁|hx <;> rcases mem_insert.mp hy with h₂|hy
      · exact h₁.trans h₂.symm
      · subst x; exact (hnone _ hy (hsym _ _ hxy)).elim
      · subst y; exact (hnone _ hx hxy).elim
      · exact hn x hx y hy hxy
    have := hmax _ hi; rw [card_insert_of_notMem haT] at this; omega
  exact (card_le_card cov).trans ((card_biUnion_le_card_mul T _ M fun p hp ↦ hdeg _ (hsub hp)).trans (Nat.mul_comm ..).le)
end Erdos571.Spread
