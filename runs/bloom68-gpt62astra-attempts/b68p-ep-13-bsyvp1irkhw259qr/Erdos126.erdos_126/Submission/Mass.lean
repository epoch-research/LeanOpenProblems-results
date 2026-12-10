import Submission.Base
/-! # A logarithmic upper bound for the mass of one prime -/

namespace Erdos126

/-- Group ordered pairs by the residue of the first entry. -/
private theorem card_residue_pairs {q : ℕ} [NeZero q] (B : Finset ℕ)
    (f : ZMod q → ZMod q) :
    ((B ×ˢ B).filter (fun z => (z.2 : ZMod q) = f z.1)).card =
      ∑ r : ZMod q, (B.filter (fun x : ℕ => (x : ZMod q) = r)).card *
        (B.filter (fun y : ℕ => (y : ZMod q) = f r)).card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := fun z : ℕ × ℕ => (z.1 : ZMod q))
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  apply Finset.sum_congr rfl
  intro r _
  rw [← Finset.card_product]
  apply congrArg Finset.card
  ext ⟨x, y⟩
  simp only [Finset.mem_filter, Finset.mem_product]
  constructor
  · rintro ⟨⟨⟨hx, hy⟩, he⟩, rfl⟩
    exact ⟨⟨hx, rfl⟩, hy, he⟩
  · rintro ⟨⟨hx, rfl⟩, hy, he⟩
    exact ⟨⟨⟨hx, hy⟩, he⟩, rfl⟩

/-- Negation permutes the residues, so pairing opposite fibers gives no more
pairs than pairing each fiber with itself. -/
private theorem neg_correlation_le {q : ℕ} [NeZero q] (c : ZMod q → ℕ) :
    (∑ r, c r * c (-r)) ≤ ∑ r, c r * c r := by
  have hneg : (∑ r : ZMod q, c (-r) ^ 2) = ∑ r : ZMod q, c r ^ 2 :=
    Equiv.sum_comp (Equiv.neg (ZMod q)) (fun r => c r ^ 2)
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset (ZMod q)))
    (fun r _ => two_mul_le_add_sq (c r) (c (-r)))
  simp only [mul_assoc, ← Finset.mul_sum, Finset.sum_add_distrib, hneg] at h
  simp only [sq] at h
  omega

private theorem full_pair_bound {q : ℕ} [NeZero q] (B : Finset ℕ) :
    ((B ×ˢ B).filter (fun z => q ∣ z.1 + z.2)).card ≤
      ((B ×ˢ B).filter (fun z => q ∣ Nat.dist z.1 z.2)).card := by
  classical
  have hs (x y : ℕ) : q ∣ x + y ↔ (y : ZMod q) = -(x : ZMod q) := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, eq_neg_iff_add_eq_zero, add_comm]
  have hd (x y : ℕ) : q ∣ Nat.dist x y ↔ (y : ZMod q) = (x : ZMod q) := by
    rw [← ZMod.natCast_eq_zero_iff]
    rcases le_total x y with h | h
    · rw [Nat.dist_eq_sub_of_le h, Nat.cast_sub h, sub_eq_zero]
    · rw [Nat.dist_eq_sub_of_le_right h, Nat.cast_sub h, sub_eq_zero, eq_comm]
  simp only [hs, hd]
  rw [card_residue_pairs B (fun r : ZMod q => -r), card_residue_pairs B (fun r : ZMod q => r)]
  exact neg_correlation_le (fun r : ZMod q => (B.filter (fun x : ℕ => (x : ZMod q) = r)).card)

/-- On removing the diagonal, at most `B.card` difference pairs are lost. -/
private theorem offDiag_pair_bound {q : ℕ} [NeZero q] (B : Finset ℕ) :
    (B.offDiag.filter (fun z => q ∣ z.1 + z.2)).card ≤
      (B.offDiag.filter (fun z => q ∣ Nat.dist z.1 z.2)).card + B.card := by
  classical
  let D (z : ℕ × ℕ) := q ∣ Nat.dist z.1 z.2
  have hsub : B.offDiag ⊆ B ×ˢ B := by
    rw [← Finset.diag_union_offDiag]
    exact Finset.subset_union_right
  calc
    _ ≤ ((B ×ˢ B).filter (fun z => q ∣ z.1 + z.2)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ hsub)
    _ ≤ ((B ×ˢ B).filter D).card := full_pair_bound B
    _ ≤ (B.diag.filter D).card + (B.offDiag.filter D).card := by
      rw [← Finset.diag_union_offDiag, Finset.filter_union]
      exact Finset.card_union_le ..
    _ ≤ _ := by
      have h : (B.diag.filter D).card ≤ B.card :=
        (Finset.card_filter_le ..).trans_eq (Finset.diag_card B)
      exact (Nat.add_le_add_right h _).trans_eq (Nat.add_comm ..)

/-- Count valuations in layers, using the same finite range for every value of `f`. -/
private theorem factorization_layers {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    {p U : ℕ} (hp : p.Prime) (hf : ∀ z ∈ s, 0 < f z ∧ f z ≤ U) :
    (∑ z ∈ s, (f z).factorization p) =
      ∑ j ∈ Finset.Ico 1 (Nat.log p U + 1), (s.filter (fun z => p ^ j ∣ f z)).card := by
  classical
  let J := Finset.Ico 1 (Nat.log p U + 1)
  calc
    _ = ∑ z ∈ s, (J.filter (fun j => p ^ j ∣ f z)).card := by
      refine Finset.sum_congr rfl fun z hz => ?_
      exact Nat.factorization_eq_card_pow_dvd_of_lt hp (hf z hz).1
        ((hf z hz).2.trans_lt (Nat.lt_pow_succ_log_self hp.one_lt U))
    _ = _ := by
      simp only [J, Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [Finset.sum_comm]

/-- The logarithmic mass of each prime is bounded linearly in the number of entries. -/
theorem mass_upper {B : Finset ℕ} {p H : ℕ} (hp : p.Prime) (hH : 2 ≤ H)
    (hpos : ∀ x ∈ B, 0 < x) (hle : ∀ x ∈ B, x ≤ H) :
    mass B p ≤ (B.card : ℝ) * Real.log (2 * (H : ℝ)) := by
  classical
  let L := Nat.log p (2 * H)
  let J := Finset.Ico 1 (L + 1)
  let S (z : ℕ × ℕ) := z.1 + z.2
  let D (z : ℕ × ℕ) := Nat.dist z.1 z.2
  have hS (z) (hz : z ∈ B.offDiag) : 0 < S z ∧ S z ≤ 2 * H := by
    obtain ⟨hx, hy, _⟩ := Finset.mem_offDiag.mp hz
    refine ⟨Nat.add_pos_left (hpos _ hx) _, ?_⟩
    simpa only [S, two_mul] using Nat.add_le_add (hle _ hx) (hle _ hy)
  have hD (z) (hz : z ∈ B.offDiag) : 0 < D z ∧ D z ≤ 2 * H := by
    obtain ⟨hx, hy, hxy⟩ := Finset.mem_offDiag.mp hz
    refine ⟨Nat.dist_pos_of_ne hxy, ?_⟩
    have hx' := hle _ hx
    have hy' := hle _ hy
    dsimp [D, Nat.dist]
    omega
  have hcount : (∑ z ∈ B.offDiag, (S z).factorization p) ≤
      (∑ z ∈ B.offDiag, (D z).factorization p) + L * B.card := by
    rw [factorization_layers B.offDiag S hp hS, factorization_layers B.offDiag D hp hD]
    calc
      _ ≤ ∑ j ∈ J, ((B.offDiag.filter (fun z => p ^ j ∣ D z)).card + B.card) := by
        apply Finset.sum_le_sum
        intro j _
        let : NeZero (p ^ j) := ⟨pow_ne_zero j hp.ne_zero⟩
        exact offDiag_pair_bound B
      _ = _ := by simp [J, L, Finset.sum_add_distrib]
  have hreal : (∑ z ∈ B.offDiag, ((S z).factorization p : ℝ)) ≤
      (∑ z ∈ B.offDiag, ((D z).factorization p : ℝ)) + (L : ℝ) * B.card := by
    exact_mod_cast hcount
  have hlog : (L : ℝ) * Real.log (p : ℝ) ≤ Real.log (2 * (H : ℝ)) := by
    rw [← Real.log_pow]
    apply Real.log_le_log (pow_pos (by exact_mod_cast hp.pos) _)
    exact_mod_cast Nat.pow_log_le_self p (x := 2 * H) (by omega)
  calc
    mass B p = ((∑ z ∈ B.offDiag, ((S z).factorization p : ℝ)) -
        ∑ z ∈ B.offDiag, ((D z).factorization p : ℝ)) * Real.log (p : ℝ) := by
      rw [mass, ← Finset.sum_mul, Finset.sum_sub_distrib]
    _ ≤ ((L : ℝ) * B.card) * Real.log (p : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith only [hreal])
        (Real.log_nonneg (by exact_mod_cast hp.one_lt.le))
    _ = (B.card : ℝ) * ((L : ℝ) * Real.log (p : ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)

end Erdos126
