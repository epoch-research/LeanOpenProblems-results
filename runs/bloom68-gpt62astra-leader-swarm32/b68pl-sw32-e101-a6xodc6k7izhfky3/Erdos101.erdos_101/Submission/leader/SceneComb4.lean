import Submission.ST4

/-! Counting tools for the spatial direction-graph estimate. -/
open Finset
open scoped Classical BigOperators
noncomputable section
namespace Scene4

variable {α β γ : Type*}

/-- Counting with an exceptional locus: contributions bounded by `k` generally and `t` off `A`. -/
theorem sum_bound (S A : Finset α) (hA : A ⊆ S) (f : α → ℕ) {k t : ℕ}
    (hf : ∀ a ∈ S, f a ≤ k) (hs : ∀ a ∈ S, a ∉ A → f a ≤ t) :
    ∑ a ∈ S, f a ≤ k*A.card + t*S.card := by
  classical
  rw [← sum_sdiff hA]
  have h₁ : ∑ a ∈ S \ A, f a ≤ t * S.card := calc
    _ ≤ ∑ _a ∈ S \ A, t := sum_le_sum fun a ha ↦ hs a (mem_sdiff.mp ha).1 (mem_sdiff.mp ha).2
    _ ≤ t * S.card := by simpa [Nat.mul_comm] using
      Nat.mul_le_mul_right t (card_le_card (sdiff_subset : S \ A ⊆ S))
  have h₂ : ∑ a ∈ A, f a ≤ k * A.card := calc
    _ ≤ ∑ _a ∈ A, k := sum_le_sum fun a ha ↦ hf a (hA ha)
    _ = _ := by simp [Nat.mul_comm]
  omega

/-- An exact count of length-two walks in a bipartite relation. -/
theorem common_sum (X : Finset α) (Y : Finset β) (R : α → β → Prop) :
    ∑ yz ∈ Y ×ˢ Y, (X.filter fun x ↦ R x yz.1 ∧ R x yz.2).card =
      ∑ x ∈ X, (Y.filter (R x)).card ^ 2 := by
  simp_rw [card_filter, sum_comm (s := Y ×ˢ Y) (t := X), ← card_filter]
  apply sum_congr rfl; intro x hx
  rw [filter_product,card_product,pow_two]

theorem slice_card (X : Finset α) (Y : Finset β) (R : α → β → Prop) :
    ((X ×ˢ Y).filter fun xy ↦ R xy.1 xy.2).card = ∑ x ∈ X, (Y.filter (R x)).card := by
  simp only [card_filter,sum_product]

def fiber {α β : Type*} (S : Finset α) (f : α → β) (b : β) := S.filter fun a ↦ f a = b

theorem fiber_sum (S : Finset α) (T : Finset β) (f : α → β) (hf : ∀ a ∈ S, f a ∈ T) :
    ∑ b ∈ T, (fiber S f b).card = S.card := by
  classical
  exact (sum_card_fiberwise_eq_card_filter S T f).trans (congrArg Finset.card (filter_eq_self.mpr hf))

/-- Dense relations contain many distinct column-pairs with many common neighbours. -/
theorem many_common {n K : ℕ} (hn : 4*K^2 ≤ n) (hk : 0 < K)
    (X : Finset α) (Y : Finset β) (R : α → β → Prop)
    (hx : X.card ≤ n) (hy : Y.card ≤ n)
    (hd : n^2 ≤ K * ((X ×ˢ Y).filter fun xy ↦ R xy.1 xy.2).card) :
    n^2 ≤ (4*K^2) * ((Y ×ˢ Y).filter fun yz ↦ yz.1 ≠ yz.2 ∧
      n ≤ 2*K^2 * (X.filter fun x ↦ R x yz.1 ∧ R x yz.2).card).card := by
  classical
  let w (y : β × β) := (X.filter fun x ↦ R x y.1 ∧ R x y.2).card
  let A := (Y ×ˢ Y).filter fun yz ↦ yz.1 ≠ yz.2 ∧ n ≤ 2*K^2*w yz
  let D := (Y ×ˢ Y).filter fun yz ↦ yz.1 = yz.2
  have hD : D.card ≤ n := (card_le_card_of_injOn Prod.fst
    (show Set.MapsTo (Prod.fst : β × β → β) (D : Set _) (Y : Set _) from fun yz hyz ↦ (mem_product.mp (mem_filter.mp hyz).1).1)
    (by intro a ha b hb hh; exact Prod.ext hh ((mem_filter.mp ha).2.symm.trans (hh.trans (mem_filter.mp hb).2)))).trans hy
  have hsub : A ∪ D ⊆ Y ×ˢ Y := union_subset (filter_subset ..) (filter_subset ..)
  have hbound := sum_bound (Y ×ˢ Y) (A ∪ D) hsub (fun y ↦ 2*K^2*w y) (k:=2*K^2*n) (t:=n)
    (fun y _ ↦ Nat.mul_le_mul_left _ ((card_filter_le ..).trans hx)) (by
      intro y hy hmem; by_contra! h
      by_cases he : y.1=y.2
      · exact hmem (mem_union_right _ (mem_filter.mpr ⟨hy,he⟩))
      · exact hmem (mem_union_left _ (mem_filter.mpr ⟨hy,he,h.le⟩)))
  have hbound' : 2*K^2 * ∑ y ∈ Y×ˢY, w y ≤
      (2*K^2*n)*(A.card+n) + n*n^2 := calc
    _ = _ := mul_sum ..
    _ ≤ _ := hbound
    _ ≤ _ := add_le_add (Nat.mul_le_mul_left _ ((card_union_le ..).trans (Nat.add_le_add_left hD _)))
      (Nat.mul_le_mul_left _ (by rw [card_product,pow_two]; exact Nat.mul_le_mul hy hy))
  rw [slice_card] at hd
  have hwalk : n^4 ≤ K^2 * n * ∑ y ∈ Y×ˢY, w y := calc
    _ = (n^2)^2 := by ring
    _ ≤ (K * ∑ x ∈ X, (Y.filter (R x)).card)^2 := Nat.pow_le_pow_left hd 2
    _ = K^2 * (∑ x ∈ X, (Y.filter (R x)).card)^2 := by ring
    _ ≤ K^2 * (X.card * ∑ x ∈ X, (Y.filter (R x)).card^2) := Nat.mul_le_mul_left _ sq_sum_le_card_mul_sum_sq
    _ ≤ _ := by rw [mul_assoc,show (∑ y ∈ Y×ˢY,w y)=_ from common_sum X Y R]; gcongr
  have hnpos : 0 < n := by nlinarith [sq_pos_of_pos hk]
  change n^2 ≤ (4*K^2) * A.card
  have haux : 2*n^4 ≤ (2*K^2*n*(A.card+n)+n*n^2)*n := by
    calc
      _ ≤ 2*(K^2*n*∑ y ∈ Y×ˢY, w y) := by omega
      _ = (2*K^2*(∑ y ∈ Y×ˢY, w y))*n := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hbound'
  by_contra! hs
  have hx' := Nat.mul_lt_mul_of_pos_right hs (show 0 < n^2 by positivity)
  have hy' := Nat.mul_le_mul_right (n^3) hn
  nlinarith

/-- Many rich fibres when the domain is quadratic, range linear, and fibres at most linear. -/
theorem many_fibers {n K B D : ℕ} (hn : 0 < n) (hB : 0 < B) (hK : 0 < K)
    (S : Finset α) (T : Finset β) (f : α → β) (hf : ∀ a ∈ S, f a ∈ T)
    (hs : n^2 ≤ K*S.card) (ht : T.card ≤ B*n)
    (hw : ∀ b ∈ T, (fiber S f b).card ≤ D*n) :
    n ≤ (2*K*D) * (T.filter fun b ↦ n ≤ (2*K*B)*(fiber S f b).card).card := by
  let A := T.filter fun b ↦ n ≤ (2*K*B)*(fiber S f b).card
  change n ≤ 2*K*D*A.card
  have h := sum_bound T A (filter_subset ..) (fun b ↦ 2*K*B*(fiber S f b).card)
    (k:=2*K*B*(D*n)) (t:=n) (fun b hb ↦ Nat.mul_le_mul_left _ (hw b hb)) (by
      intro b hb h; exact le_of_not_ge (fun hh ↦ h (mem_filter.mpr ⟨hb,hh⟩)))
  rw [←mul_sum,fiber_sum S T f hf] at h
  have haux := Nat.mul_le_mul_left (2*B) hs
  have haux' := Nat.mul_le_mul_left n ht
  by_contra! hsmall
  have hcon := Nat.mul_lt_mul_of_pos_right hsmall (show 0<B*n by positivity)
  nlinarith

end Scene4
