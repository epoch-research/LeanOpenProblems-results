import Submission.Defs

/-!
# Composition of local distinct-subset-sum gadgets

The modulus of each block divides the multiplier on every other block. Reducing a relation
modulo that modulus isolates the block, whose possible local differences then give a relation
on the original weights.
-/

namespace DSS

/-- Replacing each weight of a free family by a local gadget preserves freeness if the
moduli are pairwise coprime and each modulus is coprime to its own original weight. -/
theorem composeFree {n : ℕ} (w : Fin n → ℤ) (hw : Free w) (h : Fin n → ℕ)
    (c : (j : Fin n) → Fin (h j + 1) → ℤ) (hc : ∀ j, Local (h j) (c j))
    (hq : Pairwise (fun i j : Fin n => (2 ^ h i + 1 : ℕ).Coprime (2 ^ h j + 1)))
    (hrel : ∀ i, (2 ^ h i + 1 : ℕ).Coprime (w i).natAbs) :
    Free (fun p : (Σ j : Fin n, Fin (h j + 1)) =>
      w p.1 * (∏ k ∈ Finset.univ.erase p.1, ((2 : ℤ) ^ h k + 1)) * c p.1 p.2) := by
  classical
  intro z hz H
  let q (j : Fin n) : ℤ := 2 ^ h j + 1
  let P (j : Fin n) := ∏ k ∈ Finset.univ.erase j, q k
  let d (j : Fin n) := ∑ i : Fin (h j + 1), z ⟨j, i⟩ * c j i
  let T (j : Fin n) := w j * P j * d j
  have ht : ∑ j, T j = 0 := by
    rw [Fintype.sum_sigma] at H
    calc
      ∑ j, T j = ∑ j, ∑ i : Fin (h j + 1), z ⟨j, i⟩ * (w j * P j * c j i) := by
        apply Finset.sum_congr rfl
        intro j _
        dsimp only [T, d]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = 0 := H
  have qcast (j : Fin n) : q j = ((2 ^ h j + 1 : ℕ) : ℤ) := by simp [q]
  have hcop (j : Fin n) : IsCoprime (q j) (w j * P j) := by
    apply IsCoprime.mul_right
    · rw [qcast, Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
      exact hrel j
    · apply IsCoprime.prod_right
      intro k hk
      rw [qcast j, qcast k]
      exact (hq (Finset.ne_of_mem_erase hk).symm).isCoprime
  -- Modulo q j all terms except the j-th vanish; its multiplier is coprime to q j.
  have hdvd (j : Fin n) : q j ∣ d j := by
    apply (hcop j).dvd_of_dvd_mul_left
    change q j ∣ T j
    have hrest : q j ∣ ∑ k ∈ Finset.univ.erase j, T k := by
      apply Finset.dvd_sum
      intro k hk
      have hP : q j ∣ P k := Finset.dvd_prod_of_mem q
        (Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hk).symm, Finset.mem_univ _⟩)
      exact (hP.mul_left (w k)).mul_right (d k)
    have hj := (Finset.add_sum_erase Finset.univ T (Finset.mem_univ j)).trans ht
    rw [eq_neg_of_add_eq_zero_left hj]
    exact hrest.neg_right
  -- Store the sign of each local difference together with the zero-case certificate.
  have localSign (j : Fin n) : ∃ s : ℤ, (-1 ≤ s ∧ s ≤ 1) ∧ d j = s * q j ∧
      (s = 0 → ∀ i, z ⟨j, i⟩ = 0) := by
    have hl := (hc j).2 (fun i => z ⟨j, i⟩) (fun i => hz ⟨j, i⟩) (hdvd j)
    change (∀ i, z ⟨j, i⟩ = 0) ∨ d j = q j ∨ d j = -q j at hl
    rcases hl with h0 | hp | hm
    · exact ⟨0, by decide, by simp [d, h0], fun _ => h0⟩
    · exact ⟨1, by decide, by simpa using hp, by simp⟩
    · exact ⟨-1, by decide, by simpa using hm, by simp⟩
  choose s hs hd hs0 using localSign
  let M := ∏ j, q j
  have hM : M ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ =>
    (show 0 < q j by dsimp [q]; positivity).ne'
  have hP (j : Fin n) : P j * q j = M :=
    Finset.prod_erase_mul Finset.univ q (Finset.mem_univ j)
  have hold : (∑ j, s j * w j) * M = 0 := by
    rw [Finset.sum_mul, ← ht]
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [T]
    rw [hd j, ← hP j]
    ring
  have hsz := hw s hs ((mul_eq_zero.mp hold).resolve_right hM)
  intro p
  exact hs0 p.1 (hsz p.1) p.2

end DSS
