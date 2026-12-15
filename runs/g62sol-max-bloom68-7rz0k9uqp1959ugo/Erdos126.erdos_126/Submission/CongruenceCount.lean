import FormalConjecturesUtil

/-!
# Counting congruence levels on ordered pairs

On the full product, an involution of the keys cannot increase the number of
matching ordered pairs. On the off-diagonal it can increase that number by at
most the size of the diagonal, and this error is incurred once per level.
-/

namespace Erdos126

open Finset
open scoped BigOperators

private theorem sum_key_pairs_le {α β : Type*} [DecidableEq β]
    (B : Finset α) (τ : β → β) (c : α → β) (hτ : Function.Involutive τ) :
    (∑ z ∈ B ×ˢ B, if c z.1 = τ (c z.2) then (1 : ℝ) else 0) ≤
      ∑ z ∈ B ×ˢ B, if c z.1 = c z.2 then (1 : ℝ) else 0 := by
  let S := B.image c ∪ (B.image c).image τ
  let n (t : β) : ℝ := (B.filter (fun x => c x = t)).card
  have hc : ∀ x ∈ B, c x ∈ S := fun x hx => mem_union_left _ (mem_image_of_mem c hx)
  -- Group pairs by the key of their second entry.
  have hcount (d : β → β) :
      (∑ z ∈ B ×ˢ B, if c z.1 = d (c z.2) then (1 : ℝ) else 0) =
        ∑ t ∈ S, n t * n (d t) := by
    rw [sum_product_right]
    simp_rw [sum_boole]
    change (∑ y ∈ B, n (d (c y))) = _
    rw [← sum_fiberwise_of_maps_to' hc (fun t => n (d t))]
    simp only [sum_const, nsmul_eq_mul, n]
  have hττ : τ ∘ τ = id := funext hτ
  have hS : S.image τ = S := by
    dsimp only [S]
    rw [image_union, image_image (s := B.image c) (f := τ), hττ, image_id, union_comm]
  have hperm : (∑ t ∈ S, n (τ t) ^ 2) = ∑ t ∈ S, n t ^ 2 := by
    calc
      _ = ∑ t ∈ S.image τ, n t ^ 2 := (sum_image hτ.injective.injOn).symm
      _ = _ := by rw [hS]
  have hbound : (∑ t ∈ S, 2 * (n t * n (τ t))) ≤
      ∑ t ∈ S, (n t ^ 2 + n (τ t) ^ 2) :=
    sum_le_sum fun t _ => by nlinarith only [sq_nonneg (n t - n (τ t))]
  rw [← mul_sum, sum_add_distrib, hperm] at hbound
  have hsame := hcount id
  simp only [id_eq, ← pow_two] at hsame
  rw [hcount τ, hsame]
  linarith only [hbound]

private theorem sum_offDiag_key_pairs_le {α β : Type*} [DecidableEq α] [DecidableEq β]
    (B : Finset α) (τ : β → β) (c : α → β) (hτ : Function.Involutive τ) :
    (∑ z ∈ B.offDiag, if c z.1 = τ (c z.2) then (1 : ℝ) else 0) ≤
      (∑ z ∈ B.offDiag, if c z.1 = c z.2 then (1 : ℝ) else 0) + B.card := by
  calc
    _ ≤ ∑ z ∈ B ×ˢ B, if c z.1 = τ (c z.2) then (1 : ℝ) else 0 := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro z hz
        obtain ⟨h₁, h₂, _⟩ := mem_offDiag.mp hz
        exact mem_product.mpr ⟨h₁, h₂⟩
      · intro z _ _
        split <;> positivity
    _ ≤ ∑ z ∈ B ×ˢ B, if c z.1 = c z.2 then (1 : ℝ) else 0 := sum_key_pairs_le B τ c hτ
    _ = _ := by
      rw [← diag_union_offDiag, sum_union (disjoint_diag_offDiag B), add_comm,
        Finset.diag, sum_map]
      simp [Function.diag]

private theorem sum_threshold_eq {m K : ℕ} (hm : m ≤ K) :
    (∑ k ∈ Icc 1 K, if k ≤ m then (1 : ℝ) else 0) = (m : ℝ) := by
  have hf : (Icc 1 K).filter (fun k => k ≤ m) = Icc 1 m := by
    ext k
    simp only [mem_filter, mem_Icc]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans hm⟩, h.2⟩⟩
  rw [sum_boole, hf]
  simp

/-- If at each positive level `v` tests matching keys after an involution and `w` tests
equal keys, the total off-diagonal weight of `v` is at most that of `w` plus `B.card * K`. -/
theorem offDiag_sum_le_of_involutions {α : Type*} [DecidableEq α]
    (B : Finset α) (v w : α × α → ℕ) (K : ℕ)
    (hv : ∀ z ∈ B.offDiag, v z ≤ K) (hw : ∀ z ∈ B.offDiag, w z ≤ K)
    (hkey : ∀ k : ℕ, 1 ≤ k → k ≤ K → ∃ (β : Type) (τ : β → β) (c : α → β),
      Function.Involutive τ ∧ (∀ z ∈ B.offDiag,
        (k ≤ v z ↔ c z.1 = τ (c z.2)) ∧ (k ≤ w z ↔ c z.1 = c z.2))) :
    ∑ z ∈ B.offDiag, (v z : ℝ) ≤ ∑ z ∈ B.offDiag, (w z : ℝ) + (B.card : ℝ) * K := by
  let level (f : α × α → ℕ) (k : ℕ) : ℝ :=
    ∑ z ∈ B.offDiag, if k ≤ f z then 1 else 0
  have hsplit (f : α × α → ℕ) (hf : ∀ z ∈ B.offDiag, f z ≤ K) :
      ∑ z ∈ B.offDiag, (f z : ℝ) = ∑ k ∈ Icc 1 K, level f k := by
    dsimp [level]
    rw [sum_comm]
    exact sum_congr rfl fun z hz => (sum_threshold_eq (hf z hz)).symm
  have hlevel (k : ℕ) (hk : k ∈ Icc 1 K) : level v k ≤ level w k + B.card := by
    obtain ⟨β, τ, c, hτ, h⟩ := hkey k (mem_Icc.mp hk).1 (mem_Icc.mp hk).2
    classical
    have hvk : level v k = ∑ z ∈ B.offDiag, if c z.1 = τ (c z.2) then (1 : ℝ) else 0 :=
      sum_congr rfl fun z hz => if_congr (h z hz).1 rfl rfl
    have hwk : level w k = ∑ z ∈ B.offDiag, if c z.1 = c z.2 then (1 : ℝ) else 0 :=
      sum_congr rfl fun z hz => if_congr (h z hz).2 rfl rfl
    rw [hvk, hwk]
    exact sum_offDiag_key_pairs_le B τ c hτ
  rw [hsplit v hv, hsplit w hw]
  calc
    _ ≤ ∑ k ∈ Icc 1 K, (level w k + (B.card : ℝ)) := sum_le_sum hlevel
    _ = _ := by simp [sum_add_distrib, mul_comm]

end Erdos126
