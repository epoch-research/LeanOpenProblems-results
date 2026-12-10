import FormalConjecturesUtil

/-!
# Block coordinates on a cyclic finite index

The index `encode i j` has value `i.val * l + j.val`.  The equivalence `decode`
identifies rotation on `Fin (n * l)` with incrementing the offset, carrying to
rotation on `Fin n` at the last offset.  The indexing equivalence is total,
including when `n = 0` or `l = 0`; only the carry operation needs `0 < l`.
-/

namespace CycleBlockIndex

variable {n l : ℕ}

/-- Encode a block and an offset, with the offset varying fastest. -/
def encode (i : Fin n) (j : Fin l) : Fin (n * l) :=
  finProdFinEquiv (i, j)

/-- The block containing an index. -/
def decodeBlock (z : Fin (n * l)) : Fin n := z.divNat

/-- The offset of an index inside its block. -/
def decodeOffset (z : Fin (n * l)) : Fin l := z.modNat

/-- The quotient/remainder equivalence, with no positivity assumptions. -/
def decode : Fin (n * l) ≃ Fin n × Fin l := finProdFinEquiv.symm

@[simp] theorem encode_val (i : Fin n) (j : Fin l) :
    (encode i j).val = i.val * l + j.val := by
  simp [encode, Nat.add_comm, Nat.mul_comm]

@[simp] theorem decodeBlock_val (z : Fin (n * l)) :
    (decodeBlock z).val = z.val / l := rfl

@[simp] theorem decodeOffset_val (z : Fin (n * l)) :
    (decodeOffset z).val = z.val % l := rfl

@[simp] theorem decode_apply (z : Fin (n * l)) :
    decode z = (decodeBlock z, decodeOffset z) := rfl

@[simp] theorem decode_symm_apply (p : Fin n × Fin l) :
    decode.symm p = encode p.1 p.2 := rfl

@[simp] theorem decode_encode (i : Fin n) (j : Fin l) :
    decode (encode i j) = (i, j) :=
  finProdFinEquiv.symm_apply_apply (i, j)

@[simp] theorem decodeBlock_encode (i : Fin n) (j : Fin l) :
    decodeBlock (encode i j) = i :=
  congrArg Prod.fst (decode_encode i j)

@[simp] theorem decodeOffset_encode (i : Fin n) (j : Fin l) :
    decodeOffset (encode i j) = j :=
  congrArg Prod.snd (decode_encode i j)

@[simp] theorem encode_decode (z : Fin (n * l)) :
    encode (decodeBlock z) (decodeOffset z) = z :=
  finProdFinEquiv.apply_symm_apply z

theorem decode_injective : Function.Injective (decode (n := n) (l := l)) :=
  decode.injective

theorem decode_ext {z w : Fin (n * l)}
    (hi : decodeBlock z = decodeBlock w) (hj : decodeOffset z = decodeOffset w) : z = w :=
  decode_injective (Prod.ext hi hj)

theorem encode_injective :
    Function.Injective (fun p : Fin n × Fin l ↦ encode p.1 p.2) :=
  finProdFinEquiv.injective

@[simp] theorem encode_inj {i i' : Fin n} {j j' : Fin l} :
    encode i j = encode i' j' ↔ i = i' ∧ j = j' := by
  change finProdFinEquiv (i, j) = finProdFinEquiv (i', j') ↔ _
  rw [finProdFinEquiv.injective.eq_iff, Prod.mk.injEq]

private theorem rotate_val {m : ℕ} (z : Fin m) :
    (finRotate m z).val = (z.val + 1) % m := by
  let := z.neZero
  simp only [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]

/-- A successor inside one block does not change its block coordinate. -/
theorem rotate_encode_of_lt (i : Fin n) (j : Fin l) (h : j.val + 1 < l) :
    finRotate (n * l) (encode i j) = encode i ⟨j.val + 1, h⟩ := by
  apply Fin.ext
  rw [rotate_val, encode_val, encode_val]
  have hi : i.val * l + l ≤ n * l := by
    simpa [Nat.add_mul] using Nat.mul_le_mul_right l i.isLt
  have hlt : i.val * l + j.val + 1 < n * l := by omega
  rw [Nat.mod_eq_of_lt hlt]
  rfl

/-- Advancing from a last offset carries to the next block, cyclically. -/
theorem rotate_encode_of_last (hl : 0 < l) (i : Fin n) (j : Fin l)
    (h : j.val + 1 = l) :
    finRotate (n * l) (encode i j) = encode (finRotate n i) ⟨0, hl⟩ := by
  apply Fin.ext
  rw [rotate_val, encode_val, encode_val, rotate_val]
  simp only [Nat.add_zero]
  calc
    (i.val * l + j.val + 1) % (n * l) = ((i.val + 1) * l) % (n * l) := by
      congr 1
      rw [Nat.add_assoc, h, Nat.add_mul, Nat.one_mul]
    _ = ((i.val + 1) % n) * l := Nat.mul_mod_mul_right _ _ _

/-- Increment the offset, rotating the block when the offset wraps to zero. -/
def blockNext (hl : 0 < l) (p : Fin n × Fin l) : Fin n × Fin l :=
  if h : p.2.val + 1 < l then (p.1, ⟨p.2.val + 1, h⟩)
  else (finRotate n p.1, ⟨0, hl⟩)

@[simp] theorem blockNext_of_lt (hl : 0 < l) (i : Fin n) (j : Fin l)
    (h : j.val + 1 < l) :
    blockNext hl (i, j) = (i, ⟨j.val + 1, h⟩) := by
  simp [blockNext, h]

@[simp] theorem blockNext_of_last (hl : 0 < l) (i : Fin n) (j : Fin l)
    (h : j.val + 1 = l) :
    blockNext hl (i, j) = (finRotate n i, ⟨0, hl⟩) := by
  simp [blockNext, h]

/-- Encoding intertwines the block successor and rotation of the full index. -/
theorem encode_blockNext (hl : 0 < l) (p : Fin n × Fin l) :
    encode (blockNext hl p).1 (blockNext hl p).2 =
      finRotate (n * l) (encode p.1 p.2) := by
  rcases p with ⟨i, j⟩
  by_cases h : j.val + 1 < l
  · rw [blockNext_of_lt hl i j h]
    exact (rotate_encode_of_lt i j h).symm
  · have hj : j.val + 1 = l := by omega
    rw [blockNext_of_last hl i j hj]
    exact (rotate_encode_of_last hl i j hj).symm

/-- Decoding conjugates cyclic rotation to `blockNext`. -/
theorem decode_rotate (hl : 0 < l) (z : Fin (n * l)) :
    decode (finRotate (n * l) z) = blockNext hl (decode z) := by
  apply encode_injective
  simpa using (encode_blockNext hl (decode z)).symm

@[simp] theorem blockNext_fst (hl : 0 < l) (p : Fin n × Fin l) :
    (blockNext hl p).1 = if p.2.val + 1 < l then p.1 else finRotate n p.1 := by
  unfold blockNext
  split <;> rfl

@[simp] theorem blockNext_snd (hl : 0 < l) (p : Fin n × Fin l) :
    (blockNext hl p).2 = finRotate l p.2 := by
  apply Fin.ext
  rw [rotate_val]
  by_cases h : p.2.val + 1 < l
  · simp only [blockNext, dif_pos h]
    exact (Nat.mod_eq_of_lt h).symm
  · have hj : p.2.val + 1 = l := by omega
    simp [blockNext, hj]

/-- A nondependent form using the last-offset predicate. -/
theorem blockNext_eq (hl : 0 < l) (p : Fin n × Fin l) :
    blockNext hl p =
      (if p.2.val = l - 1 then finRotate n p.1 else p.1, finRotate l p.2) := by
  apply Prod.ext
  · rw [blockNext_fst]
    by_cases h : p.2.val + 1 < l
    · have hj : p.2.val ≠ l - 1 := by omega
      simp only [if_pos h, if_neg hj]
    · have hj : p.2.val = l - 1 := by omega
      simp only [if_neg h, if_pos hj]
  · exact blockNext_snd hl p

/-- The complete successor formula in quotient/remainder coordinates. -/
theorem decode_rotate_eq (hl : 0 < l) (z : Fin (n * l)) :
    decode (finRotate (n * l) z) =
      (if (decodeOffset z).val = l - 1 then finRotate n (decodeBlock z)
        else decodeBlock z,
       finRotate l (decodeOffset z)) := by
  rw [decode_rotate hl, blockNext_eq]
  rfl

/-- Interior-offset form of the successor formula. -/
theorem decode_rotate_of_lt (z : Fin (n * l))
    (h : (decodeOffset z).val + 1 < l) :
    decode (finRotate (n * l) z) =
      (decodeBlock z, ⟨(decodeOffset z).val + 1, h⟩) := by
  rw [decode_rotate (decodeOffset z).pos, decode_apply,
    blockNext_of_lt _ _ _ h]

/-- Last-offset form of the successor formula. -/
theorem decode_rotate_of_last (hl : 0 < l) (z : Fin (n * l))
    (h : (decodeOffset z).val + 1 = l) :
    decode (finRotate (n * l) z) = (finRotate n (decodeBlock z), ⟨0, hl⟩) := by
  rw [decode_rotate hl, decode_apply, blockNext_of_last _ _ _ h]

@[simp] theorem decodeBlock_rotate (hl : 0 < l) (z : Fin (n * l)) :
    decodeBlock (finRotate (n * l) z) =
      if (decodeOffset z).val + 1 < l then decodeBlock z else finRotate n (decodeBlock z) := by
  simpa only [decode_apply, blockNext_fst] using congrArg Prod.fst (decode_rotate hl z)

@[simp] theorem decodeOffset_rotate (hl : 0 < l) (z : Fin (n * l)) :
    decodeOffset (finRotate (n * l) z) = finRotate l (decodeOffset z) := by
  simpa only [decode_apply, blockNext_snd] using congrArg Prod.snd (decode_rotate hl z)

theorem decodeBlock_rotate_of_lt (z : Fin (n * l))
    (h : (decodeOffset z).val + 1 < l) :
    decodeBlock (finRotate (n * l) z) = decodeBlock z :=
  congrArg Prod.fst (decode_rotate_of_lt z h)

theorem decodeOffset_rotate_of_lt (z : Fin (n * l))
    (h : (decodeOffset z).val + 1 < l) :
    decodeOffset (finRotate (n * l) z) = ⟨(decodeOffset z).val + 1, h⟩ :=
  congrArg Prod.snd (decode_rotate_of_lt z h)

theorem decodeBlock_rotate_of_last (z : Fin (n * l))
    (h : (decodeOffset z).val + 1 = l) :
    decodeBlock (finRotate (n * l) z) = finRotate n (decodeBlock z) :=
  congrArg Prod.fst (decode_rotate_of_last (decodeOffset z).pos z h)

theorem decodeOffset_rotate_of_last (hl : 0 < l) (z : Fin (n * l))
    (h : (decodeOffset z).val + 1 = l) :
    decodeOffset (finRotate (n * l) z) = ⟨0, hl⟩ :=
  congrArg Prod.snd (decode_rotate_of_last hl z h)

/-- Relabel the range of any function of consecutive cyclic indices.

For edge pairs take `f p q := (v p, v q)`; unordered edges work the same way.
-/
theorem range_rotate_eq {α : Type*} (hl : 0 < l)
    (f : (Fin n × Fin l) → (Fin n × Fin l) → α) :
    Set.range (fun z : Fin (n * l) ↦ f (decode z) (decode (finRotate (n * l) z))) =
      Set.range (fun p : Fin n × Fin l ↦ f p (blockNext hl p)) := by
  simp_rw [decode_rotate hl]
  exact decode.surjective.range_comp (fun p ↦ f p (blockNext hl p))

end CycleBlockIndex
