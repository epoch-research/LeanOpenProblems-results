import Submission.Height
import Submission.LocalEnergy
import Submission.LogSupport
import Submission.Mirror

/-!
# Bounding the number of points

The neighbors paying a substantial weight at a fixed prime all have large
mutual energy at that prime. The energy that can compensate this across all
other primes grows only linearly in the number of neighbors.
-/

namespace Erdos126Aux

private lemma energy_upper (C S : Finset ℕ) {Q p : ℕ} (hp : p ∈ S)
    (hs : ∀ q ∈ S, Nat.Prime q) (hQ : 0 < Q) (hc : ∀ x ∈ C, 0 < x)
    (hcQ : ∀ x ∈ C, ∀ y ∈ C, primSum x y ≤ Q)
    (hsupp : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → (x+y).primeFactors ⊆ S) :
    (∑ xy ∈ C.offDiag, energy p xy.1 xy.2) ≤ (S.card : ℝ) * (C.card * Real.log Q) := by
  let E (q : ℕ) := ∑ xy ∈ C.offDiag, energy q xy.1 xy.2
  have hsum : ∑ q ∈ S, E q ≤ 0 := by
    dsimp only [E]
    rw [Finset.sum_comm]
    apply Finset.sum_nonpos
    intro xy hxy
    obtain ⟨hx, hy, hne⟩ := Finset.mem_offDiag.mp hxy
    exact total_energy_nonpos S (hc _ hx) (hc _ hy) hne (hsupp _ hx _ hy hne)
  have hnonneg (q : ℕ) (hq : q ∈ S) : 0 ≤ E q + C.card * Real.log Q := by
    have h := local_energy C q Q (hs q hq) hQ hc hcQ
    dsimp only [E]
    linarith only [h]
  have he := Finset.single_le_sum hnonneg hp
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at he
  change E p ≤ _
  have hnn : 0 ≤ (C.card : ℝ) * Real.log Q :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  linarith only [he, hsum, hnn]

/-- Bound a single heavy neighborhood, using ordered pairs in the neighborhood. -/
private theorem heavy_card (C S : Finset ℕ) {Q p a : ℕ} (hp : p ∈ S)
    (hs : ∀ q ∈ S, Nat.Prime q) (ha : 0 < a) (hQ : 16 ≤ Q) (hc : ∀ x ∈ C, 0 < x)
    (hcQ : ∀ x ∈ C, ∀ y ∈ C, primSum x y ≤ Q)
    (hsupp : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → (x+y).primeFactors ⊆ S)
    (hw : ∀ z ∈ C, Real.log Q ≤ 4 * (S.card : ℝ) * weight p a z) :
    C.card ≤ 4 * S.card^2 + 1 := by
  have hlog : 0 < Real.log (Q : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < Q by omega))
  have h4 : 0 ≤ 4 * (S.card : ℝ) := by positivity
  have hwp (x : ℕ) (hx : x ∈ C) : 0 < weight p a x :=
    pos_of_mul_pos_right (hlog.trans_le (hw x hx)) h4
  have hpair (xy : ℕ × ℕ) (hxy : xy ∈ C.offDiag) :
      Real.log Q ≤ 4 * (S.card : ℝ) * energy p xy.1 xy.2 := by
    obtain ⟨hx, hy, hne⟩ := Finset.mem_offDiag.mp hxy
    have h := mirror_energy (hs p hp) ha (hc _ hx) (hc _ hy) hne (hwp _ hx) (hwp _ hy)
    apply le_trans _ (mul_le_mul_of_nonneg_left h h4)
    rcases le_total (weight p a xy.1) (weight p a xy.2) with hle | hle
    · simpa only [min_eq_left hle] using hw _ hx
    · simpa only [min_eq_right hle] using hw _ hy
  have hL : (C.offDiag.card : ℝ) * Real.log Q ≤ (4 * (S.card : ℝ)^2 * C.card) * Real.log Q := calc
    _ ≤ 4 * (S.card : ℝ) * (∑ xy ∈ C.offDiag, energy p xy.1 xy.2) := by
      simpa only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] using Finset.sum_le_sum hpair
    _ ≤ 4 * (S.card : ℝ) * (S.card * (C.card * Real.log Q)) :=
      mul_le_mul_of_nonneg_left (energy_upper C S hp hs (by omega) hc hcQ hsupp) h4
    _ = _ := by ring
  have hcount : C.offDiag.card ≤ 4 * S.card^2 * C.card := by
    exact_mod_cast le_of_mul_le_mul_right hL hlog
  rw [Finset.offDiag_card] at hcount
  rcases Nat.eq_zero_or_pos C.card with hzero | hpos
  · omega
  · apply Nat.le_of_mul_le_mul_right (c := C.card) _ hpos
    rw [Nat.succ_mul]
    omega

/-- The cubic bound for a positive set with all its off-diagonal sums supported on `S`. -/
private theorem positive_card_bound (A S : Finset ℕ) (ha : ∀ x ∈ A, 0 < x)
    (hs : ∀ p ∈ S, Nat.Prime p)
    (hsupp : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → (x+y).primeFactors ⊆ S) :
    A.card ≤ 256 ∨ A.card ≤ 2 * (S.card * (4 * S.card^2 + 1)) := by
  classical
  obtain hsmall | ⟨Q, a, X, hQ, hA, hX, hhalf, hmax, hfar⟩ := height_choice A ha
  · exact Or.inl hsmall
  right
  let ball (p : ℕ) := X.filter fun z => Real.log (Q : ℝ) ≤ 4 * (S.card : ℝ) * weight p a z
  have hsub (p : ℕ) : ball p ⊆ A := (Finset.filter_subset _ X).trans hX
  have hbound (p : ℕ) (hp : p ∈ S) : (ball p).card ≤ 4 * S.card^2 + 1 :=
    heavy_card (ball p) S hp hs (ha a hA) hQ (fun x hx => ha x (hsub p hx))
      (fun x hx y hy => hmax x (hsub p hx) y (hsub p hy))
      (fun x hx y hy => hsupp x (hsub p hx) y (hsub p hy)) (fun _ hz => (Finset.mem_filter.mp hz).2)
  have hcover : X ⊆ S.biUnion ball := by
    intro z hz
    obtain ⟨hne, hlarge⟩ := hfar z hz
    obtain ⟨p, hp, hheavy⟩ := exists_heavy S (ha a hA) (ha z (hX hz)) hQ hlarge
      (hsupp a hA z (hX hz) hne.symm)
    exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr ⟨hz, hheavy⟩⟩
  have hXcard : X.card ≤ S.card * (4 * S.card^2 + 1) := calc
    _ ≤ (S.biUnion ball).card := Finset.card_le_card hcover
    _ ≤ ∑ p ∈ S, (ball p).card := Finset.card_biUnion_le
    _ ≤ _ := by simpa [nsmul_eq_mul] using S.sum_le_card_nsmul _ _ hbound
  exact hhalf.trans (Nat.mul_le_mul_left _ hXcard)

/-- The prime support in the problem. -/
def sumSupport (A : Finset ℕ) : Finset ℕ :=
  (∏ xy ∈ A.offDiag, (xy.1 + xy.2)).primeFactors

/-- The size of any set is bounded polynomially in the size of its prime support. -/
theorem card_bound (A : Finset ℕ) : A.card ≤ 257 * ((sumSupport A).card + 1)^3 := by
  let S := sumSupport A
  have hprod : (∏ xy ∈ A.offDiag, (xy.1 + xy.2)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro xy hxy
    have hne := (Finset.mem_offDiag.mp hxy).2.2
    omega
  have hsupp (x : ℕ) (hx : x ∈ A) (y : ℕ) (hy : y ∈ A) (hne : x ≠ y) :
      (x+y).primeFactors ⊆ S :=
    Nat.primeFactors_mono (Finset.dvd_prod_of_mem (fun xy : ℕ × ℕ => xy.1 + xy.2)
      (show (x,y) ∈ A.offDiag from Finset.mem_offDiag.mpr ⟨hx, hy, hne⟩)) hprod
  have h := positive_card_bound (A.erase 0) S (fun x hx => Nat.pos_of_ne_zero (Finset.mem_erase.mp hx).1)
    (fun _ hp => Nat.prime_of_mem_primeFactors hp)
    (fun x hx y hy => hsupp x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy))
  have hsize : A.card ≤ (A.erase 0).card + 1 := by
    by_cases h : 0 ∈ A
    · exact (Finset.card_erase_add_one h).ge
    · rw [Finset.erase_eq_of_notMem h]; omega
  change A.card ≤ 257 * (S.card + 1)^3
  rcases h with h | h
  · have hone : 1 ≤ (S.card + 1)^3 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    omega
  · nlinarith

end Erdos126Aux
