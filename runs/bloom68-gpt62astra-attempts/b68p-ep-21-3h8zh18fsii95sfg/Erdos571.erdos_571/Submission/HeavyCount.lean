import Submission.Words
/-! Finite counting tools for extracting a rich subfamily of paths. -/
namespace TurEx.Hvy
open Finset
open scoped Classical
variable {α β γ : Type}

noncomputable abbrev fib (S : Finset α) (f : α → β) (b : β) := S.filter (fun a ↦ f a = b)

@[simp] theorem mem_fib {S : Finset α} {f : α → β} {b : β} {a : α} :
    a ∈ fib S f b ↔ a ∈ S ∧ f a = b := Finset.mem_filter

theorem upper {S : Finset α} {T : Finset β} (f : α → β) (h : ∀ a ∈ S, f a ∈ T)
    {c : ℕ} (hc : ∀ b ∈ T, (fib S f b).card ≤ c) : S.card ≤ T.card * c := by
  classical
  calc S.card = ∑ b ∈ T, (fib S f b).card := card_eq_sum_card_fiberwise h
       _ ≤ ∑ _ ∈ T, c := sum_le_sum hc
       _ = _ := by simp

theorem lower {S : Finset α} {T : Finset β} (f : α → β) {c : ℕ}
    (hc : ∀ b ∈ T, c ≤ (fib S f b).card) : T.card*c ≤ S.card := by
  classical
  calc T.card * c = ∑ _ ∈ T, c := by simp
       _ ≤ ∑ b ∈ T, (fib S f b).card := sum_le_sum hc
       _ = _ := sum_card_fiberwise_eq_card_filter S T f
       _ ≤ _ := card_filter_le ..

theorem maxFib {S : Finset α} {T : Finset β} (f : α → β) (hT : T.Nonempty)
    (h : ∀ a ∈ S, f a ∈ T) : ∃ b ∈ T, S.card ≤ T.card*(fib S f b).card := by
  classical
  obtain ⟨b,hb,hm⟩ := T.exists_max_image (fun b ↦ (fib S f b).card) hT
  exact ⟨b,hb,upper f h hm⟩

theorem unionCount {S : Finset α} {T : Finset β} (f : β → Finset α)
    (hs : ∀ a ∈ S, ∃ b ∈ T, a ∈ f b) {c : ℕ} (hc : ∀ b ∈ T, (f b).card ≤ c) :
    S.card ≤ T.card*c := by
  classical
  calc S.card ≤ (T.biUnion f).card := card_le_card fun a ha ↦ mem_biUnion.mpr (hs a ha)
       _ ≤ _ := card_biUnion_le
       _ ≤ ∑ _ ∈ T, c := sum_le_sum hc
       _ = _ := by simp

/-- Prune two partitions at once by minimizing the cost of deletions plus the
number of surviving classes (with their respective weights). -/
theorem prune (A : Finset α) (f : α → β) (g : α → γ) (a b : ℕ) :
    ∃ S ⊆ A, A.card ≤ S.card + a*(A.image f).card + b*(A.image g).card ∧
      (∀ p ∈ S, a ≤ (fib S f (f p)).card) ∧ (∀ p ∈ S, b ≤ (fib S g (g p)).card) := by
  classical
  let cost (s : Finset α) := (A \ s).card + a*(s.image f).card + b*(s.image g).card
  obtain ⟨S,hS,hmin⟩ := A.powerset.exists_min_image cost ⟨A, mem_powerset.mpr Subset.rfl⟩
  replace hS := mem_powerset.mp hS
  have aux {δ : Type} (u : α → δ) (p : α) (hp : p ∈ S) :
      (((S \ fib S u (u p)).image u).card + 1) ≤ (S.image u).card := by
    have sub : (S \ fib S u (u p)).image u ⊆ (S.image u).erase (u p) := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      simp only [mem_sdiff, mem_filter, not_and] at hx
      exact mem_erase.mpr ⟨hx.2 hx.1, mem_image_of_mem _ hx.1⟩
    have := card_le_card sub
    have := card_erase_add_one (mem_image_of_mem u hp)
    omega
  have del (t : Finset α) (ht : t ⊆ S) : (A \ (S \ t)).card = (A \ S).card + t.card := by
    have h₁ := card_sdiff_add_card_eq_card (sdiff_subset.trans hS : S \ t ⊆ A)
    have h₂ := card_sdiff_add_card_eq_card ht
    have h₃ := card_sdiff_add_card_eq_card hS
    omega
  refine ⟨S,hS,?_,?_,?_⟩
  · have h := hmin A (mem_powerset.mpr (Subset.rfl))
    simp [cost] at h
    have := card_sdiff_add_card_eq_card hS
    omega
  · intro p hp
    let t := fib S f (f p)
    have h := hmin (S \ t) (mem_powerset.mpr (sdiff_subset.trans hS))
    dsimp only [cost] at h
    rw [del t (filter_subset ..)] at h
    have h₁ := Nat.mul_le_mul_left a (aux f p hp)
    rw [Nat.mul_add, Nat.mul_one] at h₁
    have h₂ := Nat.mul_le_mul_left b (card_le_card (image_subset_image (f := g) (sdiff_subset : S \ t ⊆ S)))
    change a*((S \ t).image f).card + a ≤ _ at h₁
    change a ≤ t.card
    omega
  · intro p hp
    let t := fib S g (g p)
    have h := hmin (S \ t) (mem_powerset.mpr (sdiff_subset.trans hS))
    dsimp only [cost] at h
    rw [del t (filter_subset ..)] at h
    have h₁ := Nat.mul_le_mul_left b (aux g p hp)
    rw [Nat.mul_add, Nat.mul_one] at h₁
    have h₂ := Nat.mul_le_mul_left a (card_le_card (image_subset_image (f := f) (sdiff_subset : S \ t ⊆ S)))
    change b*((S \ t).image g).card + b ≤ _ at h₁
    change b ≤ t.card
    omega

/-- Transpose an incidence relation: if each column meets a positive fraction
of the row scale `d`, many rows meet at least `r` columns. -/
theorem transpose (X : Finset α) (Y : Finset β) (rel : α → β → Prop) {d c K r : ℕ}
    (hX : X.card ≤ K*d) (hY : 0 < Y.card) (hsize : 2*c*K*r ≤ Y.card)
    (hd : ∀ y ∈ Y, d ≤ c*(X.filter (fun x ↦ rel x y)).card) :
    d ≤ 2*c*(X.filter (fun x ↦ r ≤ (Y.filter (rel x)).card)).card := by
  classical
  let good := X.filter (fun x ↦ r ≤ (Y.filter (rel x)).card)
  let bad := X \ good
  have hg : good ⊆ X := filter_subset ..
  have he : X = good ∪ bad := by ext x; simp [bad,good]; tauto
  have hsum : ∑ y ∈ Y, (X.filter (fun x ↦ rel x y)).card = ∑ x ∈ X, (Y.filter (rel x)).card :=
    (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow rel).symm
  have count : Y.card*d ≤ c*(good.card*Y.card + X.card*r) := calc
    _ = ∑ _ ∈ Y, d := by simp
    _ ≤ ∑ y ∈ Y, c*(X.filter (fun x ↦ rel x y)).card := sum_le_sum hd
    _ = c*(∑ x ∈ X, (Y.filter (rel x)).card) := by rw [← mul_sum, hsum]
    _ ≤ _ := by
      apply Nat.mul_le_mul_left
      conv_lhs => rw [he, sum_union (Finset.disjoint_left.mpr fun x hx hb ↦ (mem_sdiff.mp hb).2 hx)]
      apply Nat.add_le_add
      · simpa using (sum_le_sum (s := good) (fun x _ ↦ card_filter_le Y (rel x)))
      · calc _ ≤ ∑ _ ∈ bad, r := sum_le_sum fun x hx ↦ by
               have hx := mem_sdiff.mp hx; simp [good,hx.1] at hx; omega
             _ = bad.card*r := by simp
             _ ≤ _ := Nat.mul_le_mul_right r (card_le_card (sdiff_subset : bad ⊆ X))
  have hsmall : 2*c*(X.card*r) ≤ Y.card*d := calc
    _ ≤ 2*c*(K*d*r) := by gcongr
    _ = (2*c*K*r)*d := by ring
    _ ≤ _ := by gcongr
  apply Nat.le_of_mul_le_mul_right (c := Y.card) _ hY
  change d*Y.card ≤ (2*c*good.card)*Y.card
  nlinarith only [count,hsmall]

end TurEx.Hvy
