import Submission.R970.GraphPolyDefs15

/-!
# Two interval estimates for raw site-cylinder polynomials

On an admissible `h`-fibre we compare to the common-right-hand-side model.
In the unrestricted `k`-interval we first hold that right-hand side fixed,
compare to the uniform word, and only then average. In both switches a single
atom costs at most one, even if it makes conflicting requests at a prime.
-/

noncomputable section
namespace Erdos970.GraphPoly
open Finset Erdos970.GraphSlope
open scoped Erdos970.GraphSlope

/-! ## Complete periods as integer intervals -/

private theorem sum_cast_period {m : ℕ} [NeZero m] (f : ZMod m → ℝ) :
    (∑ h ∈ Ico (0 : ℤ) (m : ℤ), f (h : ZMod m)) = ∑ r : ZMod m, f r := by
  refine sum_nbij' (fun h : ℤ => (h : ZMod m)) (fun r : ZMod m => (r.val : ℤ))
    (fun _ _ => mem_univ _) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro r _
    exact mem_Ico.mpr ⟨Int.natCast_nonneg _, by exact_mod_cast r.val_lt⟩
  · intro h hh
    exact (ZMod.val_intCast h).trans (Int.emod_eq_of_lt (mem_Ico.mp hh).1 (mem_Ico.mp hh).2)
  · intro r _
    simp

/-- A joint observable on `synWord` has exactly the `modelWord` sum on a
complete integer period. The local inverse at zero is the synthetic one. -/
theorem sum_synWord_period {S : Finset Nat.Primes} {a b k : ℤ}
    (hab : IsCoprime a b) (hk : IsCoprime k b) (c : Labels) (f : Word S → ℝ) :
    (∑ h ∈ Ico (0 : ℤ) (period S : ℤ), f (synWord S a b k h c)) =
      ∑ z : Word S, f (modelWord S a b k c z) := by
  let g (ξ : Word S) := f (fun p => siteBin (p : ℕ) b (ξ p) k)
  have H := sum_rhs_eq_common S hab hk (fun p => c p.val) g
  rw [← sum_cast_period] at H
  simp only [g, crt_int] at H
  exact H

private def fixedWord (S : Finset Nat.Primes) (b : ℤ) (ξ : Labels) (k : ℤ) : Word S :=
  fun p => siteBin (p : ℕ) b (ξ p.val) k

private theorem sum_fixedWord_period {S : Finset Nat.Primes} (b : ℤ) (ξ : Labels)
    (f : Word S → ℝ) :
    (∑ k ∈ Ico (0 : ℤ) (period S : ℤ), f (fixedWord S b ξ k)) =
      ∑ z : Word S, f z := by
  have H := sum_siteBins S b (fun p => ξ p.val) f
  rw [← sum_cast_period] at H
  simp only [crt_int] at H
  exact H

/-! ## The first switch on a single atom -/

/-- This is an equivalence of synthetic tests, so it needs no regularity
assumption on the slope. Multiple sites at a prime are simultaneous demands. -/
theorem requests_synWord_iff {S : Finset Nat.Primes} (J : Sites) (a b k h : ℤ) (c : Labels) :
    requests S J (synWord S a b k h c) ↔ Holds S a b k c (siteDemands b k J) h := by
  constructor
  · intro H p hp x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    exact ((hit_iff_siteBin b _ _ _).mpr (H ⟨p,hp⟩ j hj)).symm
  · intro H p j hj
    exact (hit_iff_siteBin b _ _ _).mp (H p.val p.property _ (mem_image_of_mem _ hj)).symm

private theorem sum_atom_eq_count {α : Type*} {S : Finset Nat.Primes} {J : Sites}
    {w : α → Word S} {P : α → Prop} [DecidablePred P] (s : Finset α)
    (h : ∀ x, requests S J (w x) ↔ P x) :
    (∑ x ∈ s, atom S J (w x)) = ((s.filter P).card : ℝ) := by
  classical
  simp only [atom, h, sum_boole]

/-- Exact conditional mean of a site atom, including incompatible and
vacuous atoms. -/
theorem mean_atom_modelWord {S : Finset Nat.Primes} {a b k : ℤ} (hab : IsCoprime a b)
    (hk : IsCoprime k b) (c : Labels) (J : Sites) :
    mean S (fun z => atom S J (modelWord S a b k c z)) =
      binDensity S a b c (siteDemands b k J) := by
  rw [mean, ← sum_synWord_period hab hk c (atom S J),
    sum_atom_eq_count _ (fun h => requests_synWord_iff J a b k h c)]
  apply (div_eq_iff (Nat.cast_ne_zero.mpr (NeZero.ne (period S)))).mpr
  simpa only [zero_add, mul_comm] using
    holds_complete_period (S := S) hab hk c (siteDemands b k J) 0

private theorem fibreAtomError {S : Finset Nat.Primes} {R : ℝ} {a b k : ℤ}
    (hab : IsCoprime a b) (hk : IsCoprime k b) (c : Labels) (J : Sites) :
    |(∑ h ∈ fibre R a b k, atom S J (synWord S a b k h c)) -
      ((fibre R a b k).card : ℝ) * mean S (fun z => atom S J (modelWord S a b k c z))| ≤ 1 := by
  rw [sum_atom_eq_count _ (fun h => requests_synWord_iff J a b k h c),
    mean_atom_modelWord hab hk]
  exact (fibre_discrepancy hab hk c (siteDemands b k J)).le

/-! ## The second switch on a single atom, before averaging the right-hand side -/

private theorem requests_fixedWord_iff {S : Finset Nat.Primes} (J : Sites) (b : ℤ)
    (ξ : Labels) (k : ℤ) :
    requests S J (fixedWord S b ξ k) ↔ FixedHolds S b ξ J k := by
  constructor
  · intro H p hp j hj
    exact (hit_iff_siteBin b _ _ _).mpr (H ⟨p,hp⟩ j hj)
  · intro H p j hj
    exact (hit_iff_siteBin b _ _ _).mp (H p.val p.property j hj)

/-- The strict discrepancy is exact on an interval of length divisible by
the bin modulus: the count and its predicted value are then both integers. -/
private theorem bin_complete {m M : ℕ} [NeZero m] (hd : m ∣ M) (r : ZMod m) :
    (((Ico (0 : ℤ) (M : ℤ)).filter (fun k : ℤ => (k : ZMod m) = r)).card : ℝ) =
      (M : ℝ) / m := by
  let C := ((Ico (0 : ℤ) (M : ℤ)).filter (fun k : ℤ => (k : ZMod m) = r)).card
  have hR : |(C : ℝ) - ((M / m : ℕ) : ℝ)| < 1 := by
    simpa only [C, Int.cast_natCast, Int.cast_zero, sub_zero, Nat.cast_div_charZero hd] using
      bin_discrepancy r (Int.natCast_nonneg M)
  have hZ : |(C : ℤ) - ((M / m : ℕ) : ℤ)| < 1 := by exact_mod_cast hR
  rw [← Nat.cast_div_charZero hd]
  exact_mod_cast sub_eq_zero.mp (Int.abs_lt_one_iff.mp hZ)

private theorem error_of_singleBin_or_empty {m M : ℕ} [NeZero m] [NeZero M] (hd : m ∣ M)
    (P : ℤ → Prop) [DecidablePred P]
    (hP : (∃ r : ZMod m, ∀ k : ℤ, P k ↔ (k : ZMod m) = r) ∨ (∀ k, ¬P k))
    {u v : ℤ} (huv : u ≤ v) :
    |(((Ico u v).filter P).card : ℝ) - ((Ico u v).card : ℝ) *
      ((((Ico (0 : ℤ) (M : ℤ)).filter P).card : ℝ) / M)| ≤ 1 := by
  rcases hP with ⟨r,hr⟩ | hnone
  · have hf (s : Finset ℤ) := filter_congr (s := s) (fun k _ => hr k)
    have hlen : ((Ico u v).card : ℝ) = (v : ℝ) - u := by exact_mod_cast Int.card_Ico_of_le u v huv
    rw [hf, hf, bin_complete hd r, div_right_comm, div_self (Nat.cast_ne_zero.mpr (NeZero.ne M)),
      one_div, ← div_eq_mul_inv, hlen]
    exact (bin_discrepancy r huv).le
  · have hf (s : Finset ℤ) : s.filter P = ∅ := filter_false_of_mem (fun k _ => hnone k)
    simp [hf]

private theorem fixedAtomError {S : Finset Nat.Primes} (J : Sites) (b : ℤ) (ξ : Labels)
    {u v : ℤ} (huv : u ≤ v) :
    |(∑ k ∈ Ico u v, atom S J (fixedWord S b ξ k)) -
      ((Ico u v).card : ℝ) * mean S (atom S J)| ≤ 1 := by
  classical
  have hcount (s : Finset ℤ) := sum_atom_eq_count s (fun k => requests_fixedWord_iff (S := S) J b ξ k)
  rw [mean, ← sum_fixedWord_period b ξ (atom S J), hcount, hcount]
  have hd : period (tested S J) ∣ period S := by
    simp only [period_eq]
    exact prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)
  apply error_of_singleBin_or_empty hd _ _ huv
  by_cases hc : FixedCompatible S J
  · exact Or.inl (fixed_single_bin b ξ hc)
  · exact Or.inr (fun _ h => hc (fixedCompatible_of_holds h))

/-! ## Linearity and the two polynomial errors -/

private theorem sum_raw_eval {α : Type*} {S : Finset Nat.Primes} (F : Raw S) (s : Finset α)
    (w : α → Word S) :
    (∑ t ∈ s, F.eval (w t)) = ∑ i : F.idx, F.coeff i * ∑ t ∈ s, atom S (F.loc i) (w t) := by
  simp only [Raw.eval, mul_sum]
  rw [sum_comm]

private theorem mean_raw_eval {S : Finset Nat.Primes} (F : Raw S) (w : Word S → Word S) :
    mean S (fun z => F.eval (w z)) =
      ∑ i : F.idx, F.coeff i * mean S (fun z => atom S (F.loc i) (w z)) := by
  simp only [mean, sum_raw_eval, sum_div, mul_div_assoc]

private theorem raw_error_of_atoms {α : Type*} {S : Finset Nat.Primes} (F : Raw S)
    (s : Finset α) (w : α → Word S) (w' : Word S → Word S)
    (H : ∀ J : Sites, |(∑ t ∈ s, atom S J (w t)) -
      (s.card : ℝ) * mean S (fun z => atom S J (w' z))| ≤ 1) :
    |(∑ t ∈ s, F.eval (w t)) - (s.card : ℝ) * mean S (fun z => F.eval (w' z))| ≤ F.cost := by
  rw [sum_raw_eval, mean_raw_eval, mul_sum, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  rw [mul_left_comm (s.card : ℝ) (F.coeff i), ← mul_sub, abs_mul]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (H (F.loc i)) (abs_nonneg (F.coeff i))

/-- Error on the whole finite `h`-fibre, relative to the common RHS mean. -/
theorem fibreError {S} (F : Raw S) {R : ℝ} {a b k : ℤ} (hab : IsCoprime a b)
    (hk : IsCoprime k b) (c : Labels) :
    |(∑ h ∈ fibre R a b k, F.eval (synWord S a b k h c)) -
      ((fibre R a b k).card : ℝ) * conditionalMean F a b k c| ≤ F.cost :=
  raw_error_of_atoms F _ _ _ (fibreAtomError hab hk c)

private theorem mean_error {S : Finset Nat.Primes} (g : Word S → ℝ) (x C : ℝ)
    (H : ∀ z, |g z - x| ≤ C) : |mean S g - x| ≤ C := by
  have hp : (0 : ℝ) < period S := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))
  have he : mean S g - x = (∑ z : Word S, (g z - x)) / (period S : ℝ) := by
    simp only [mean, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, card_word, sub_div,
      mul_div_cancel_left₀ _ hp.ne']
  rw [he, abs_div, abs_of_pos hp]
  apply (div_le_iff₀ hp).mpr
  calc
    _ ≤ ∑ z : Word S, |g z - x| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _z : Word S, C := sum_le_sum fun z _ => H z
    _ = C * period S := by rw [sum_const, card_univ, card_word, nsmul_eq_mul, mul_comm]

/-- Second switch on an unrestricted half-open integer interval. No
coprimality hypothesis on its indices, or on `a,b`, is needed. -/
theorem secondError {S} (F : Raw S) (a b : ℤ) (c : Labels) (u v : ℤ) (huv : u ≤ v) :
    |(∑ k ∈ Ico u v, conditionalMean F a b k c) -
      ((Ico u v).card : ℝ) * mean S F.eval| ≤ F.cost := by
  classical
  have hswap : (∑ k ∈ Ico u v, conditionalMean F a b k c) =
      mean S (fun z => ∑ k ∈ Ico u v, F.eval (modelWord S a b k c z)) := by
    unfold conditionalMean mean
    rw [← sum_div, sum_comm]
  rw [hswap]
  apply mean_error
  intro z
  let ξ : Labels := fun p => if hp : p ∈ S then common (p : ℕ) a b (c p) (z ⟨p,hp⟩) else 0
  have H := raw_error_of_atoms F (Ico u v) (fixedWord S b ξ) id (fun J => fixedAtomError J b ξ huv)
  have hw (k : ℤ) : fixedWord S b ξ k = modelWord S a b k c z := by
    funext p
    simp only [fixedWord, ξ, dif_pos p.property, modelWord]
  simp_rw [hw] at H
  exact H

end Erdos970.GraphPoly
