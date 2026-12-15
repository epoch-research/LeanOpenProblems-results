import Submission.Bose

/-!
# Counting shifted sums of pairs

For sets with unique three-term sums, the values `c + d - b` with `b ∉ {c,d}`
determine `b` and the unordered pair `{c,d}`. This also bounds the collision
count of the pair-sum map thickened by an interval of length `H`.
-/

open Finset Filter

namespace Erdos241

variable {A : Finset ℕ}

theorem UniqueSums.mixed (hu : UniqueSums A 3) {b c d b' c' d' : ℕ}
    (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (hb' : b' ∈ A) (hc' : c' ∈ A) (hd' : d' ∈ A)
    (hbc : b ≠ c) (hbd : b ≠ d) (he : c + d + b' = c' + d' + b) :
    b = b' ∧ ((c = c' ∧ d = d') ∨ (c = d' ∧ d = c')) := by
  have h : ({c, d, b'} : Multiset ℕ) = {c', d', b} := by
    apply hu <;> simp [hb, hc, hd, hb', hc', hd']; omega
  have hx : b ∈ ({c, d, b'} : Multiset ℕ) := by rw [h]; simp
  simp at hx
  have hbb' : b = b' := by omega
  subst b'
  have hy : c ∈ ({c', d', b} : Multiset ℕ) := by rw [← h]; simp
  simp at hy
  omega

namespace Shifts

private lemma collision_lower {α : Type*} (f : α → ℕ) (s : Finset α) (t : Finset ℕ)
    (hf : ∀ x ∈ s, f x ∈ t) :
    #s ^ 2 ≤ #t * #{p ∈ s ×ˢ s | f p.1 = f p.2} := by
  let S := {p ∈ s ×ˢ s | f p.1 = f p.2}
  have h : #S = ∑ y ∈ t, #{x ∈ s | f x = y} ^ 2 := by
    refine (card_eq_sum_card_fiberwise (f := fun p ↦ f p.1) (t := t)
      (s := S) fun p hp ↦ hf _ (mem_product.mp (mem_filter.mp hp).1).1).trans ?_
    apply sum_congr rfl
    intro y _
    rw [sq, ← card_product]
    congr 1
    ext ⟨a,b⟩
    simp only [S, mem_filter, mem_product]
    grind
  change _ ≤ #t * #S
  rw [h]
  conv_lhs => rw [card_eq_sum_card_fiberwise hf]
  exact sq_sum_le_card_mul_sum_sq

abbrev Triple := ℕ × ℕ × ℕ

def value : Triple → ℕ := fun (a,b,i) ↦ a + b + i

def box (A : Finset ℕ) (H : ℕ) := A ×ˢ A ×ˢ range H

def collisions (A : Finset ℕ) (H : ℕ) :=
  {p ∈ box A H ×ˢ box A H | value p.1 = value p.2}

private lemma mem_collisions {H a b c d i j : ℕ} :
    ((a,b,i),(c,d,j)) ∈ collisions A H ↔
      (a ∈ A ∧ b ∈ A ∧ i < H) ∧ (c ∈ A ∧ d ∈ A ∧ j < H) ∧ a+b+i = c+d+j := by
  rw [collisions, mem_filter]
  simp [box, value, and_assoc]

/-- For a nondegenerate coincidence, store only `a,i,j` and one bit for the
ordering of `c,d`. When `b` cancels, store `a,b,i` and the remaining term instead. -/
private def encode : Triple × Triple → Bool × (Triple ⊕ (ℕ × Triple)) :=
  fun ((a,b,i),(c,d,j)) ↦ (decide (c ≤ d), if b = c ∨ b = d then
    Sum.inr (c + d - b, a, b, i) else Sum.inl (a, i, j))

private lemma encode_inj {H : ℕ} (hu : UniqueSums A 3) :
    Set.InjOn encode (collisions A H) := by
  rintro ⟨⟨a,b,i⟩,c,d,j⟩ h ⟨⟨a',b',i'⟩,c',d',j'⟩ h' he
  obtain ⟨⟨ha,hb,hi⟩,⟨hc,hd,hj⟩,hv⟩ := mem_collisions.mp h
  obtain ⟨⟨ha',hb',hi'⟩,⟨hc',hd',hj'⟩,hv'⟩ := mem_collisions.mp h'
  simp only [encode, Prod.mk.injEq, decide_eq_decide] at he
  obtain ⟨hord, he⟩ := he
  split_ifs at he with h₁ h₂ h₂ <;> simp at he
  · simp only [Prod.mk.injEq]; omega
  · have hu' := hu.mixed hb hc hd hb' hc' hd' (by omega) (by omega) (by omega)
    simp only [Prod.mk.injEq]; omega

lemma collision_upper (hu : UniqueSums A 3) (H : ℕ) :
    #(collisions A H) ≤ 2 * (#A * H ^ 2 + #A ^ 3 * H) := by
  let t := (univ : Finset Bool) ×ˢ
    (A ×ˢ range H ×ˢ range H).disjSum (A ×ˢ box A H)
  have h : #(collisions A H) ≤ #t := by
    refine card_le_card_of_injOn encode ?_ (encode_inj hu)
    rintro ⟨⟨a,b,i⟩,c,d,j⟩ hp
    obtain ⟨⟨ha,hb,hi⟩,⟨hc,hd,hj⟩,_⟩ := mem_collisions.mp hp
    simp only [t, encode, SetLike.mem_coe, mem_product, mem_univ, true_and]
    split_ifs with he
    · have hcd : c + d - b ∈ A := by
        rcases he with rfl | rfl <;> simp [hc, hd]
      simp [box, hcd, ha, hb, hi]
    · simp [ha, hi, hj]
  convert h using 1
  simp [t, box]
  ring

/-- A window of `H` shifts of every ordered pair sum. -/
theorem window {N H : ℕ} (hs : A ⊆ Icc 1 N) (hu : UniqueSums A 3) :
    #A ^ 3 * H ≤ 2 * (2 * N + H) * (H + #A ^ 2) := by
  by_cases hm : #A = 0
  · simp [hm]
  by_cases hH : H = 0
  · simp [hH]
  have h₁ : #(box A H) ^ 2 ≤ (2*N+H) * #(collisions A H) := by
    rw [← card_range (2*N+H)]
    apply collision_lower value
    rintro ⟨a,b,i⟩ hx
    simp only [box, mem_product, mem_range] at hx
    apply mem_range.mpr
    change a+b+i < 2*N+H
    have := mem_Icc.mp (hs hx.1)
    have := mem_Icc.mp (hs hx.2.1)
    omega
  have h₂ := h₁.trans (Nat.mul_le_mul_left _ (collision_upper hu _))
  simp only [box, card_product, card_range] at h₂
  apply Nat.le_of_mul_le_mul_left (c := #A * H) _ (by positivity)
  convert! h₂ using 1 <;> ring

end Shifts
end Erdos241
