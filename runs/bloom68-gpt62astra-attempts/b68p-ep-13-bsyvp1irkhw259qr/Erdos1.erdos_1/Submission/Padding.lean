import Submission.CodeDefs

/-! # Padding a modular checksum with binary digits -/

namespace Erdos1Switch

private def binary {n : ℕ} (P : Finset (Fin n)) : ℕ := ∑ j ∈ P, 2 ^ (j : ℕ)

private theorem binary_lt {n : ℕ} (P : Finset (Fin n)) : binary P < 2 ^ n := by
  have h (k : ℕ) (hk : k ∈ P.map Fin.valEmbedding) : k < n := by
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hk
    exact j.isLt
  simpa [binary] using Nat.geomSum_lt (le_refl 2) h

private theorem binary_injective {n : ℕ} : Function.Injective (binary (n := n)) := by
  intro P Q h
  apply Finset.map_injective Fin.valEmbedding
  apply Finset.geomSum_injective (le_refl 2)
  simpa [binary] using h

private def padDigit {ι : Type} [Fintype ι] (q : ℕ) (w : ι → ℕ) :
    ι ⊕ Fin (Fintype.card ι) → ℕ :=
  Sum.elim (fun i => 2 * 2 ^ Fintype.card ι * q + w i % q) (fun j => q * 2 ^ (j : ℕ))

private theorem value_padDigit_injective {ι : Type} [Fintype ι] (q : ℕ) (hq : 0 < q)
    (w : ι → ℕ) (hinj : ∀ S T : Finset ι, S.card = T.card →
      Nat.ModEq q (value w S) (value w T) → S = T) :
    (value (padDigit q w)).Injective := by
  let n := Fintype.card ι
  let B := 2 ^ n
  let W := 2 * B * q
  let reps (S : Finset ι) := ∑ i ∈ S, w i % q
  let low (S : Finset ι) (P : Finset (Fin n)) := reps S + q * binary P
  have hW : 0 < W := by dsimp [W, B]; positivity
  have hreps (S : Finset ι) : reps S ≤ B * q := calc
    reps S ≤ S.card * q := by
      simpa [reps] using S.sum_le_card_nsmul (fun i => w i % q) q
        (fun i _ => (Nat.mod_lt (w i) hq).le)
    _ ≤ B * q := Nat.mul_le_mul_right q (S.card_le_univ.trans n.lt_two_pow_self.le)
  have hlow (S : Finset ι) (P : Finset (Fin n)) : low S P < W := calc
    low S P < B * q + q * B := add_lt_add_of_le_of_lt (hreps S)
      (Nat.mul_lt_mul_of_pos_left (binary_lt P) hq)
    _ = W := by dsimp only [W]; ring
  have hval (S : Finset ι) (P : Finset (Fin n)) :
      value (padDigit q w) (S.disjSum P) = W * S.card + low S P := by
    change (S.disjSum P).sum (Sum.elim (fun i => W + w i % q)
      (fun j : Fin n => q * 2 ^ (j : ℕ))) = _
    simp [Finset.sum_add_distrib, low, reps, binary, Finset.mul_sum, add_assoc,
      Nat.mul_comm W S.card]
  have splitSet (U : Finset (ι ⊕ Fin n)) : ∃ S P, U = Finset.disjSum S P :=
    ⟨U.toLeft, U.toRight, Finset.toLeft_disjSum_toRight.symm⟩
  intro U V h
  obtain ⟨S, P, rfl⟩ := splitSet U
  obtain ⟨T, Q, rfl⟩ := splitSet V
  rw [hval, hval] at h
  -- Division by the tag recovers the cardinality without a carry from the low part.
  have hcard : S.card = T.card := by
    simpa only [Nat.mul_add_div hW, Nat.div_eq_of_lt (hlow S P), Nat.div_eq_of_lt (hlow T Q),
      add_zero] using congrArg (· / W) h
  rw [hcard] at h
  have hrem := Nat.add_left_cancel h
  -- Reduction modulo q recovers the checksum of the original subset.
  have hmod : Nat.ModEq q (reps S) (reps T) := by
    simpa only [Nat.ModEq, low, Nat.add_mul_mod_self_left] using congrArg (· % q) hrem
  have hrepMod (R : Finset ι) : Nat.ModEq q (reps R) (value w R) :=
    Nat.ModEq.sum (fun i _ => Nat.mod_modEq (w i) q)
  have hST := hinj S T hcard ((hrepMod S).symm.trans (hmod.trans (hrepMod T)))
  subst T
  have hb : q * binary P = q * binary Q := Nat.add_left_cancel hrem
  rw [binary_injective (Nat.eq_of_mul_eq_mul_left hq hb)]

/-- Pad an equal-cardinality modular checksum into a set with distinct integer subset sums. -/
theorem pad {ι : Type} [Fintype ι] (q : ℕ) (hq : 0 < q) (w : ι → ℕ)
    (hinj : ∀ S T : Finset ι, S.card = T.card → Nat.ModEq q (value w S) (value w T) → S = T) :
    ∃ A : Finset ℕ, A.card = Fintype.card ι + Fintype.card ι ∧
      A ⊆ Finset.Icc 1 (3 * q * 2 ^ Fintype.card ι) ∧
      (fun (⟨S, _⟩ : A.powerset) => S.sum id).Injective := by
  classical
  let n := Fintype.card ι
  let B := 2 ^ n
  have hsums := value_padDigit_injective q hq w hinj
  -- Singleton sums show that collecting the digits in a finset loses no indices.
  let e : (ι ⊕ Fin n) ↪ ℕ := ⟨padDigit q w, by
    intro a b hab
    apply Finset.singleton_inj.mp
    apply hsums
    simpa [value] using hab⟩
  refine ⟨Finset.univ.map e, by simp [n], ?_, ?_⟩
  · intro x hx
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx
    apply Finset.mem_Icc.mpr
    have hB : 0 < B := pow_pos (by decide : 0 < 2) _
    cases a with
    | inl i =>
      change 0 < 2 * B * q + w i % q ∧ 2 * B * q + w i % q ≤ 3 * q * B
      refine ⟨by positivity, ?_⟩
      calc
        2 * B * q + w i % q ≤ 2 * B * q + q * B :=
          Nat.add_le_add_left ((Nat.mod_lt _ hq).le.trans (Nat.le_mul_of_pos_right q hB)) _
        _ = 3 * q * B := by ring
    | inr j =>
      change 0 < q * 2 ^ (j : ℕ) ∧ q * 2 ^ (j : ℕ) ≤ 3 * q * B
      refine ⟨by positivity, ?_⟩
      calc
        q * 2 ^ (j : ℕ) ≤ q * B :=
          Nat.mul_le_mul_left q (Nat.pow_le_pow_right (by decide) j.isLt.le)
        _ ≤ 3 * q * B := by rw [Nat.mul_assoc]; omega
  · rintro ⟨S, hS⟩ ⟨T, hT⟩ h
    obtain ⟨U, _, rfl⟩ := Finset.subset_map_iff.mp (Finset.mem_powerset.mp hS)
    obtain ⟨V, _, rfl⟩ := Finset.subset_map_iff.mp (Finset.mem_powerset.mp hT)
    apply Subtype.ext
    apply congrArg (Finset.map e)
    apply hsums
    change U.sum e = V.sum e
    simpa only [Finset.sum_map, id_eq] using h

end Erdos1Switch
