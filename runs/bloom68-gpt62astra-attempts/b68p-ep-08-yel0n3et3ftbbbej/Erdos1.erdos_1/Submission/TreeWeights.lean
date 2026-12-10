import Submission.TreeCode

/-! # Realizing the tree code by weighted subsets -/

namespace Erdos1Code

/-- A vertex is either the root or a vertex of one of the two subtrees. -/
private abbrev Index : ℕ → Type
  | 0 => Unit
  | h + 1 => Unit ⊕ (Index h ⊕ Index h)

private def indexFin : (h : ℕ) → Index h ≃ Fin (dim h)
  | 0 => finOneEquiv.symm
  | h + 1 =>
    let children := ((indexFin h).sumCongr (indexFin h)).trans finSumFinEquiv
    (finOneEquiv.symm.sumCongr children).trans
      (finSumFinEquiv.trans (finCongr (Nat.add_assoc 1 (dim h) (dim h)).symm))

private def leafCode : Finset Unit ≃ Bool where
  toFun S := decide (() ∈ S)
  invFun b := if b then {()} else ∅
  left_inv S := by
    by_cases hs : () ∈ S <;> ext x <;> cases x <;> simp [hs]
  right_inv b := by cases b <;> decide

private theorem bit_leafCode (S : Finset Unit) : bit (leafCode S) = (S.card : ℤ) := by
  obtain ⟨b, rfl⟩ := leafCode.symm.surjective S
  cases b <;> decide

/-- Splitting a subset at each fork gives its word of membership bits. -/
private def encode : (h : ℕ) → Finset (Index h) ≃ Word h
  | 0 => leafCode
  | h + 1 => Finset.sumEquiv.toEquiv.trans <|
      leafCode.prodCongr (Finset.sumEquiv.toEquiv.trans ((encode h).prodCongr (encode h)))

private def nodeWeight : (h : ℕ) → Index h → ℤ
  | 0, _ => 1
  | h + 1, .inl _ => Q (h + 1)
  | h + 1, .inr (.inl i) => 2 * (B h - Q h) * nodeWeight h i
  | h + 1, .inr (.inr i) => 2 * B h * nodeWeight h i

private theorem nodeWeight_bounds (h : ℕ) (i : Index h) :
    0 < nodeWeight h i ∧ nodeWeight h i ≤ B h := by
  induction h with
  | zero => norm_num [nodeWeight, B]
  | succ h ih =>
    have hB := B_pos h
    have hd := sub_pos.mpr (Q_lt_B h)
    rcases i with _ | (i | i)
    · exact ⟨Q_pos _, (Q_lt_B _).le⟩
    · obtain ⟨hi, hib⟩ := ih i
      change 0 < 2 * (B h - Q h) * nodeWeight h i ∧
        2 * (B h - Q h) * nodeWeight h i ≤ 2 * B h * B h
      exact ⟨mul_pos (by positivity) hi,
        mul_le_mul (by linarith [Q_pos h]) hib hi.le (by positivity)⟩
    · obtain ⟨hi, hib⟩ := ih i
      change 0 < 2 * B h * nodeWeight h i ∧
        2 * B h * nodeWeight h i ≤ 2 * B h * B h
      exact ⟨mul_pos (by positivity) hi, mul_le_mul_of_nonneg_left hib (by positivity)⟩

private theorem raw_encode (h : ℕ) (S : Finset (Index h)) :
    raw h (encode h S) = ∑ i ∈ S, nodeWeight h i := by
  induction h with
  | zero =>
    change bit (leafCode S) = ∑ _i ∈ S, (1 : ℤ)
    simp [bit_leafCode]
  | succ h ih =>
    change Q (h+1) * bit (leafCode S.toLeft) +
      2 * (B h - Q h) * raw h (encode h S.toRight.toLeft) +
      2 * B h * raw h (encode h S.toRight.toRight) = _
    rw [Finset.sum_sum_eq_sum_toLeft_add_sum_toRight S,
      Finset.sum_sum_eq_sum_toLeft_add_sum_toRight S.toRight]
    simp only [bit_leafCode, ih, nodeWeight, Finset.sum_const, nsmul_eq_mul,
      Finset.mul_sum, add_assoc, mul_comm (Q (h+1)) (S.toLeft.card : ℤ)]

private theorem count_encode (h : ℕ) (S : Finset (Index h)) :
    count h (encode h S) = (S.card : ℤ) := by
  induction h with
  | zero => exact bit_leafCode S
  | succ h ih =>
    change bit (leafCode S.toLeft) + count h (encode h S.toRight.toLeft) +
      count h (encode h S.toRight.toRight) = _
    rw [bit_leafCode, ih, ih, add_assoc, ← Nat.cast_add, Finset.card_toLeft_add_card_toRight,
      ← Nat.cast_add, Finset.card_toLeft_add_card_toRight]

theorem tree_realize (h : ℕ) :
    ∃ (w : Fin (dim h) → ℤ) (E : Finset (Fin (dim h)) → Word h),
      (∀ i, 0 < w i ∧ w i ≤ B h) ∧ Function.Injective E ∧
      (∀ S, raw h (E S) = ∑ i ∈ S, w i) ∧
      (∀ S, count h (E S) = (S.card : ℤ)) := by
  let e : Fin (dim h) ↪ Index h := (indexFin h).symm.toEmbedding
  refine ⟨fun i => nodeWeight h (e i), fun S => encode h (S.map e),
    fun i => nodeWeight_bounds h (e i), (encode h).injective.comp (Finset.map_injective e), ?_, ?_⟩
  · intro S
    rw [raw_encode, Finset.sum_map]
  · intro S
    rw [count_encode, Finset.card_map]

end Erdos1Code
