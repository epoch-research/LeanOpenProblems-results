import Submission.Model

/-! Base cells and predecessor signatures for induction on the number of edges. -/

namespace E571
open Finset Function

/-- A star with one root (the center) and one private vertex for each edge. -/
private def starCell (a : ℕ) : Cell where
  R := Unit
  U := Fin a
  E := Fin a
  l := fun _ ↦ .inl ()
  r := Sum.inr
  col := Sum.elim (fun _ ↦ false) (fun _ ↦ true)
  cl := fun _ ↦ rfl
  cr := fun _ ↦ rfl
  inj := fun _ _ h ↦ Sum.inr.inj (congrArg Prod.snd h)
  privateEnd := fun e ↦ Or.inr ⟨e, rfl⟩

private theorem starPow_rigid (a t : ℕ) : ((starCell a).pow t).Rigid := by
  intro c hc
  have leaf (e : Fin t × Fin a) : c (.inr e) = !c (.inl ()) :=
    Bool.eq_not_of_ne (hc e).symm
  cases h : c (.inl ()) with
  | false =>
    left
    funext v
    rcases v with u | e
    · cases u; exact h
    · change c (.inr e) = true
      simpa only [h, Bool.not_false] using leaf e
  | true =>
    right
    funext v
    rcases v with u | e
    · cases u; exact h
    · change c (.inr e) = false
      simpa only [h, Bool.not_true] using leaf e

private theorem starPow_forces (a t : ℕ) (ha : 0 < a) (ht : 0 < t) :
    Forces ((starCell a).pow t) 0 := by
  refine ⟨((t * a : ℕ) : ℝ), by exact_mod_cast Nat.mul_pos ht ha, ?_⟩
  intro V _ G _ hG
  classical
  have hedges : t * a * Fintype.card V < G.edgeFinset.card := by
    simp only [add_zero, Real.rpow_one] at hG
    exact_mod_cast hG
  -- The degree sum forces a center with enough distinct neighbors for all copies.
  have hsum : (∑ _ : V, t * a) < ∑ v : V, G.degree v := by
    rw [sum_const, card_univ, nsmul_eq_mul, Nat.cast_id, G.sum_degrees_eq_twice_card_edges,
      Nat.mul_comm (Fintype.card V)]
    omega
  obtain ⟨v, _, hv⟩ := exists_lt_of_sum_lt hsum
  have hcard : Fintype.card (Fin t × Fin a) ≤ Fintype.card (G.neighborSet v) := by
    simpa only [Fintype.card_prod, Fintype.card_fin, G.card_neighborSet_eq_degree] using hv.le
  obtain ⟨leaves⟩ := Embedding.nonempty_of_card_le hcard
  have adj (e : Fin t × Fin a) : G.Adj v (leaves e) := (leaves e).property
  refine ⟨⟨Sum.elim (fun _ : Unit ↦ v) (fun e ↦ (leaves e).val), ?_⟩, ?_⟩
  · exact (injective_of_subsingleton (fun _ : Unit ↦ v)).sumElim
      (Subtype.val_injective.comp leaves.injective) (fun _ e ↦ (adj e).ne)
  · intro e
    exact adj e

theorem baseCell (a : ℕ) (ha : 0 < a) :
    ∃ F : Cell, Fintype.card F.U = a ∧ Fintype.card F.E = a ∧
      (∀ t, 0 < t → (F.pow t).Rigid) ∧ (∀ t, 0 < t → Forces (F.pow t) 0) :=
  ⟨starCell a, Fintype.card_fin a, Fintype.card_fin a, fun t _ ↦ starPow_rigid a t,
    fun t ht ↦ starPow_forces a t ha ht⟩

theorem prevSignature (A B : ℕ) (hA : 0 < A) (hAB : A < B) :
    ∃ a b k : ℕ, 0 < a ∧ a ≤ b ∧ b < B ∧ A = a + k * b ∧ B = (k + 1) * b + a := by
  let p := B - A
  have hp : 0 < p := Nat.sub_pos_of_lt hAB
  have hpB : p < B := by dsimp [p]; omega
  -- Divide B - 1 rather than B so that the remainder for B lies in [1, p].
  let q := (B - 1) / p
  let a := (B - 1) % p + 1
  have hq : 0 < q := Nat.div_pos (by omega) hp
  have ha : a ≤ p := Nat.succ_le_of_lt (Nat.mod_lt (B - 1) hp)
  have hB : B = q * p + a := by
    have h := Nat.mod_add_div (B - 1) p
    rw [Nat.mul_comm p] at h
    dsimp only [q, a]
    omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  rw [hk] at hB
  refine ⟨a, p, k, Nat.succ_pos _, ha, hpB, ?_, hB⟩
  have : B = A + p := by dsimp [p]; omega
  rw [Nat.succ_mul] at hB
  omega

end E571
