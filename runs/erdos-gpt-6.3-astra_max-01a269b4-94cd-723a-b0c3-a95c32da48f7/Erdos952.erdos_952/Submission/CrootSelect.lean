import Submission.Finite

/-! Selecting many translations of a good tuple and iterating the resulting almost periods. -/
noncomputable section
namespace Moat.Croot
open Finset
open scoped BigOperators Pointwise

private theorem tuple_loss {b : ℕ} (hb : 100 ≤ b) :
    E b ^ (b^13) * 2 ≤ E (↑(b^20:ℕ)) := by
  rw [E_pow, E_mul_two, E_le]
  have h : b * b^13 + 1 ≤ b^20 := by
    rw [← pow_succ']
    exact Nat.pow_lt_pow_right (by omega) (by decide)
  exact_mod_cast h

/-- A common translated tuple has many good preimages. -/
theorem select {b : ℕ} (hb : 100 ≤ b) (A : Finset GaussianInt) (ha : A.Nonempty)
    (hd : ((A+A).card:ℝ) ≤ E b * A.card)
    (G : Finset (Fin (b^13) → GaussianInt))
    (hG : G ⊆ Fintype.piFinset (fun _ : Fin (b^13) ↦ A))
    (hg : (Fintype.piFinset (fun _ : Fin (b^13) ↦ A)).card ≤ 2*G.card) :
    ∃ T ⊆ A, (A.card:ℝ) ≤ E (↑(b^20:ℕ))*T.card ∧ ∃ q : Fin (b^13) → GaussianInt,
       ∀ y ∈ T, (fun i ↦ q i - y) ∈ G := by
  let C := Fintype.piFinset (fun _ : Fin (b^13) ↦ A+A)
  have hC : C.Nonempty := (ha.add ha).piFinset_const
  have hsize : (C.card:ℝ) ≤ E (↑(b^20:ℕ)) * G.card := by
    rw [Fintype.card_piFinset_const] at hg
    have hg' : (A.card:ℝ) ^ (b^13) ≤ 2 * G.card := by exact_mod_cast hg
    unfold C
    rw [Fintype.card_piFinset_const, Nat.cast_pow]
    refine (pow_le_pow_left₀ (by positivity) hd _).trans ?_
    rw [mul_pow]
    refine (mul_le_mul_of_nonneg_left hg' (by positivity)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (tuple_loss hb) (Nat.cast_nonneg _)
  -- Count pairs (y,p) by their common translated tuple q.
  let shift (z : GaussianInt × (Fin (b^13) → GaussianInt)) (i : Fin (b^13)) := z.2 i + z.1
  have hmap (z) (hz : z ∈ A ×ˢ G) : shift z ∈ C := by
    obtain ⟨hy, hp⟩ := mem_product.mp hz
    exact Fintype.mem_piFinset.mpr fun i ↦ add_mem_add (Fintype.mem_piFinset.mp (hG hp) i) hy
  have hbound : C.card • ((A.card:ℝ) / E (↑(b^20:ℕ))) ≤ ((A ×ˢ G).card:ℝ) := by
    rw [card_product, Nat.cast_mul, nsmul_eq_mul, ← mul_div_assoc, mul_comm (C.card:ℝ),
      mul_div_assoc]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀' (E_pos _)).mpr hsize) (Nat.cast_nonneg _)
  obtain ⟨q, _, hq⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to hmap hC hbound
  let F := (A ×ˢ G).filter fun z ↦ shift z = q
  -- On this fiber y recovers the good tuple p, so projection preserves size.
  have recover (z) (hz : z ∈ F) : (fun i ↦ q i - z.1) = z.2 := by
    rw [← (mem_filter.mp hz).2]
    funext i
    exact add_sub_cancel_right _ _
  have hcard : (F.image Prod.fst).card = F.card := by
    apply card_image_of_injOn
    intro z hz w hw he
    exact Prod.ext he (by rw [← recover z hz, ← recover w hw, he])
  refine ⟨F.image Prod.fst, ?_, ?_, q, ?_⟩
  · exact image_subset_iff.mpr fun z hz ↦ (mem_product.mp (mem_filter.mp hz).1).1
  · rw [hcard]
    exact (div_le_iff₀' (E_pos _)).mp hq
  intro y hy
  obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
  rw [recover z hz]
  exact (mem_product.mp (mem_filter.mp hz).1).2

/-- Telescope errors on translates. -/
theorem telescope {t : ℕ} (ht : 0 < t) (A : Finset GaussianInt) (ha : A.Nonempty)
    (f : GaussianInt → ℝ) (hf1 : ∀ x ∈ A, f x = 1) (hf2 : ∀ x, 0 < f x → x ∈ (A+A)-A)
    (D : Finset GaussianInt)
    (hp : ∀ y ∈ D, ∃ B : Finset GaussianInt, 2*t*B.card ≤ A.card ∧
      ∀ x ∉ B, |f x - f (x+y)| ≤ (1:ℝ)/(2*(t:ℝ))) :
    t • D ⊆ (A+A)-(A+A) := by
  have iter (u : ℕ) (y : GaussianInt) (hy : y ∈ u • D) :
      ∃ B : Finset GaussianInt, 2*t*B.card ≤ u*A.card ∧
        ∀ x ∉ B, |f x - f (x+y)| ≤ (u:ℝ)/(2*(t:ℝ)) := by
    induction u generalizing y with
    | zero =>
      rw [zero_nsmul, mem_zero] at hy
      subst y
      exact ⟨∅, by simp, by simp⟩
    | succ u ih =>
      rw [succ_nsmul] at hy
      obtain ⟨z, hz, d, hd, rfl⟩ := mem_add.mp hy
      obtain ⟨B, hB, h₁⟩ := ih z hz
      obtain ⟨C, hC, h₂⟩ := hp d hd
      -- The last step tests the point x+z, so shift its exceptions back by z.
      let C' := C.image fun a ↦ a - z
      refine ⟨B ∪ C', ?_, ?_⟩
      · have hC' : C'.card ≤ C.card := card_image_le
        calc
          _ ≤ 2*t*(B.card+C.card) :=
            Nat.mul_le_mul_left _ ((card_union_le B C').trans (Nat.add_le_add_left hC' _))
          _ = 2*t*B.card + 2*t*C.card := Nat.mul_add _ _ _
          _ ≤ u*A.card + A.card := Nat.add_le_add hB hC
          _ = _ := (Nat.succ_mul _ _).symm
      intro x hx
      have hxB : x ∉ B := fun h ↦ hx (mem_union_left _ h)
      have hxC : x + z ∉ C := fun h ↦ hx (mem_union_right _
        (mem_image.mpr ⟨x+z, h, add_sub_cancel_right _ _⟩))
      rw [← add_assoc, Nat.cast_succ, add_div]
      exact (abs_sub_le _ (f (x+z)) _).trans (add_le_add (h₁ _ hxB) (h₂ _ hxC))
  intro y hy
  obtain ⟨B, hB, herr⟩ := iter t y hy
  have hlt : B.card < A.card := by
    rw [mul_comm 2, mul_assoc] at hB
    have := Nat.le_of_mul_le_mul_left hB ht
    have := card_pos.mpr ha
    omega
  obtain ⟨x, hx, hxB⟩ := exists_mem_notMem_of_card_lt_card hlt
  have hsmall : (t:ℝ)/(2*(t:ℝ)) < 1 :=
    (div_lt_one (by positivity)).mpr (lt_mul_of_one_lt_left (by positivity) one_lt_two)
  have hpos := (le_abs_self _).trans_lt ((herr x hxB).trans_lt hsmall)
  rw [hf1 x hx, sub_lt_self_iff] at hpos
  obtain ⟨s, hs, a, ha', he⟩ := mem_sub.mp (hf2 _ hpos)
  refine mem_sub.mpr ⟨s, hs, a+x, add_mem_add ha' hx, ?_⟩
  rw [← sub_sub, he, add_sub_cancel_left]

end Moat.Croot
