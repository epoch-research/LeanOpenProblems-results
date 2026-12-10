import Submission.Proof.PrivateIndices27

/-!
# A common least-cell table for finite private rows

A tested modulus `q` sees the physical coordinate `p * t`, so its digit must
be chosen *after* pooling the weighted rows. The owner's test sees only `t`
and can be priced separately on each row. Neither estimate uses coprimality.
-/

namespace Erdos970.Research.CommonTable27

open Finset Brun.Edge.Buffer.Joint.PrivateIndices27

variable {ι α : Type*}

/-- The part of a finite row whose signed coordinate lies in one residue class. -/
def cell (s : Finset α) (coord : α → ℤ) (q : ℕ) (b : ℤ) : Finset α :=
  s.filter fun t => Int.ModEq q (coord t) b

/-- The mass charged by a *single* digit `b` across all rows. -/
noncomputable def pooledMass (P : Finset ι) (S : ι → Finset α) (w : ι → ℝ)
    (coord : ι → α → ℤ) (q : ℕ) (b : ℤ) : ℝ :=
  ∑ p ∈ P, w p * (cell (S p) (coord p) q b).card

private theorem sum_card_cell (s : Finset α) (coord : α → ℤ) {q : ℕ} (hq : 0 < q) :
    ∑ b ∈ Ico 0 (q : ℤ), (cell s coord q b).card = s.card := by
  have hq' := Int.natCast_pos.mpr hq
  have hmap : (s : Set α).MapsTo (fun t => coord t % (q : ℤ)) (Ico 0 (q : ℤ) : Finset ℤ) :=
    fun t _ => mem_Ico.mpr ⟨Int.emod_nonneg _ hq'.ne', Int.emod_lt_of_pos _ hq'⟩
  rw [card_eq_sum_card_fiberwise hmap]
  refine sum_congr rfl fun b hb => ?_
  simp only [cell, Int.ModEq, Int.emod_eq_of_lt (mem_Ico.mp hb).1 (mem_Ico.mp hb).2]

/-- A normalized digit minimizes the pooled occupancy and costs at most one
`q`-th of the total mass. The partition identity itself allows signed weights. -/
theorem exists_least_cell (P : Finset ι) (S : ι → Finset α) (w : ι → ℝ)
    (coord : ι → α → ℤ) {q : ℕ} (hq : 0 < q) :
    ∃ b ∈ Ico 0 (q : ℤ),
      (∀ c ∈ Ico 0 (q : ℤ), pooledMass P S w coord q b ≤ pooledMass P S w coord q c) ∧
      pooledMass P S w coord q b ≤ (∑ p ∈ P, w p * (S p).card) / q := by
  let B := Ico 0 (q : ℤ)
  let mass := pooledMass P S w coord q
  have hB : B.Nonempty := ⟨0, mem_Ico.mpr ⟨le_rfl, Int.natCast_pos.mpr hq⟩⟩
  obtain ⟨b, hb, hmin⟩ := B.exists_min_image mass hB
  refine ⟨b, hb, hmin, (le_div_iff₀ (Nat.cast_pos.mpr hq : (0 : ℝ) < q)).mpr ?_⟩
  calc
    mass b * (q : ℝ) = B.card • mass b := by simp [B, Int.card_Ico, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ c ∈ B, mass c := B.card_nsmul_le_sum mass (mass b) hmin
    _ = _ := by
      simp only [mass, pooledMass]
      rw [sum_comm]
      refine sum_congr rfl fun p _ => ?_
      rw [← mul_sum, ← Nat.cast_sum, sum_card_cell _ _ hq]

/-- Each lost index is charged at least once, even when the tests overlap. -/
private theorem loss_le_cells (x n : ℕ) (a : ℤ) (p : ℕ) (Q : Finset ℕ) (v d : ℕ → ℤ) :
    ((indices x n a p).card : ℝ) - (keptIndices x n a Q v d p).card ≤
      (∑ q ∈ Q, ((cell (indices x n a p) (fun t => (p : ℤ) * t) q (v q)).card : ℝ)) +
        (cell (indices x n a p) id p (d p)).card := by
  let S := indices x n a p
  let K := keptIndices x n a Q v d p
  let C (q : ℕ) := cell S (fun t => (p : ℤ) * t) q (v q)
  let D := cell S id p (d p)
  have hsub : S \ K ⊆ Q.biUnion C ∪ D := by
    intro t ht
    obtain ⟨ht, hnot⟩ := mem_sdiff.mp ht
    by_cases hd : Int.ModEq p t (d p)
    · exact mem_union_right _ (mem_filter.mpr ⟨ht, hd⟩)
    · by_contra hout
      exact hnot (mem_keptIndices.mpr ⟨ht, fun q hq h => hout (mem_union_left _
        (mem_biUnion.mpr ⟨q, hq, mem_filter.mpr ⟨ht, h⟩⟩)), hd⟩)
  have hcard : (S \ K).card ≤ (∑ q ∈ Q, (C q).card) + D.card :=
    (card_le_card hsub).trans ((card_union_le ..).trans (add_le_add card_biUnion_le le_rfl))
  apply sub_le_iff_le_add.mpr
  exact_mod_cast (card_le_card_sdiff_add_card (s := S) (t := K)).trans (add_le_add hcard le_rfl)

/-- One table `v` on the physical coordinates, and one digit `d p` per owner,
with losses priced on the original private rows. The sets may overlap or be empty. -/
theorem exists_common_table (P Q : Finset ℕ) (hP : ∀ p ∈ P, 0 < p) (hQ : ∀ q ∈ Q, 0 < q)
    (w : ℕ → ℝ) (hw : ∀ p ∈ P, 0 ≤ w p) (x n : ℕ) (a : ℤ) :
    ∃ v d : ℕ → ℤ,
      (∑ p ∈ P, w p * (((indices x n a p).card : ℝ) - (keptIndices x n a Q v d p).card)) ≤
        (∑ q ∈ Q, (q : ℝ)⁻¹) * (∑ p ∈ P, w p * (indices x n a p).card) +
          ∑ p ∈ P, w p * (indices x n a p).card / p := by
  classical
  let S := indices x n a
  let phys (p : ℕ) (t : ℤ) := (p : ℤ) * t
  let M := ∑ p ∈ P, w p * (S p).card
  choose! v hv using fun q hq => exists_least_cell P S w phys (hQ q hq)
  choose! d hd using fun p hp =>
    exists_least_cell ({p} : Finset ℕ) S (fun _ => 1) (fun _ => id) (hP p hp)
  have hcommon : (∑ q ∈ Q, pooledMass P S w phys q (v q)) ≤ (∑ q ∈ Q, (q : ℝ)⁻¹) * M := by
    rw [sum_mul]
    exact sum_le_sum fun q hq => by simpa only [div_eq_inv_mul] using (hv q hq).2.2
  have howner (p : ℕ) (hp : p ∈ P) :
      ((cell (S p) id p (d p)).card : ℝ) ≤ (S p).card / (p : ℝ) := by
    simpa only [pooledMass, sum_singleton, one_mul] using (hd p hp).2.2
  let C (p q : ℕ) : ℝ := (cell (S p) (phys p) q (v q)).card
  have hrow (p : ℕ) (hp : p ∈ P) :
      w p * (((S p).card : ℝ) - (keptIndices x n a Q v d p).card) ≤
        (∑ q ∈ Q, w p * C p q) + w p * (S p).card / p := by
    calc
      _ ≤ w p * ((∑ q ∈ Q, C p q) + (S p).card / (p : ℝ)) :=
        mul_le_mul_of_nonneg_left
          ((loss_le_cells x n a p Q v d).trans (add_le_add le_rfl (howner p hp))) (hw p hp)
      _ = _ := by rw [mul_add, mul_sum, mul_div_assoc]
  refine ⟨v, d, (sum_le_sum hrow).trans ?_⟩
  rw [sum_add_distrib, sum_comm]
  exact add_le_add hcommon le_rfl


end Erdos970.Research.CommonTable27
