import Submission.Cover24
import Submission.Bucket6
import Submission.Bucket31
import Submission.Valdiff
import Submission.LocalExcess
import Submission.Height1
import Submission.Range11
import Submission.Energy21

/-!
# The cubic bound for a set whose pair sums have restricted prime support

The energy of a pair at a prime is the difference between the logarithmic
contributions of the prime to its difference and its sum.  Every pair has
nonpositive total energy on the prime support of the sums.  On the other
hand a joint high valuation with the same diameter endpoint gives positive
energy inside a bucket.  Summing over a bucket bounds its cardinality.
-/

namespace Erdos126

private noncomputable abbrev kernel6 (z : ℕ × ℕ) (p : ℕ) : ℝ :=
  (((Nat.dist z.1 z.2).factorization p : ℝ) - (z.1+z.2).factorization p) * Real.log p

private noncomputable abbrev opposite6 (p a b : ℕ) : ℝ :=
  (((a+b).factorization p - (2*a).factorization p : ℕ) : ℝ) * Real.log p

/-- Use the shortest prime-power window covering the sums on the given set.
Its logarithmic size is at most three times the projective diameter. -/
private theorem diameter_energy6 {B : Finset ℕ} {D : ℝ} {p : ℕ}
    (hp : p.Prime) (hD : Real.log 2 ≤ D)
    (hpos : ∀ x ∈ B, 0 < x) (hdiam : ∀ x ∈ B, ∀ y ∈ B, height1 x y ≤ D) :
    -(B.card:ℝ) * (3*D) ≤ ∑ z ∈ B.offDiag, kernel6 z p := by
  have hDpos : 0 < D := (Real.log_pos (by norm_num : (1:ℝ)<2)).trans_le hD
  by_cases hB : B.offDiag.Nonempty
  · obtain ⟨⟨a,b⟩, hab, hhi⟩ := Finset.exists_max_image B.offDiag
      (fun z : ℕ × ℕ => (z.1 + z.2).factorization p) hB
    obtain ⟨ha,hb,_⟩ := Finset.mem_offDiag.mp hab
    obtain ⟨x,hx,hlo⟩ := Finset.exists_min_image B (fun x => x.factorization p) ⟨a,ha⟩
    have h := energy_window21 B p (x.factorization p) ((a+b).factorization p) hp
      (fun i hi => (hp.pow_dvd_iff_le_factorization (hpos i hi).ne').mpr (hlo _ hi)) hhi
    have hq := ordRange11 hp (hpos _ ha) (hpos _ hb) (hpos _ hx)
    change _ ≤ Real.log 2 + height1 a b + height1 a x at hq
    have hg : (((a+b).factorization p - x.factorization p : ℕ):ℝ) * Real.log p ≤ 3*D := by
      linarith only [hq,hD,hdiam _ ha _ hb,hdiam _ ha _ hx]
    unfold kernel6
    rw [← Finset.sum_mul]
    have h' := mul_le_mul_of_nonneg_right h (Real.log_natCast_nonneg p)
    rw [mul_assoc] at h'
    exact le_trans (mul_le_mul_of_nonpos_left hg (neg_nonpos.mpr (Nat.cast_nonneg _))) h'
  · rw [Finset.not_nonempty_iff_eq_empty.mp hB, Finset.sum_empty]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (by positivity)

/-- A set whose off-diagonal sums only involve `s` primes has cardinality `O((s+1)^3)`. -/
theorem positive_poly6 (A S : Finset ℕ) (hpos : ∀ x ∈ A, 0 < x)
    (hprime : ∀ p ∈ S, p.Prime)
    (hs : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (a+b).primeFactors ⊆ S) :
    A.card ≤ 26 * (S.card+1)^3 := by
  classical
  by_cases hsiz : 2 ≤ A.card
  swap
  · have h1 : 1 ≤ (S.card+1)^3 := Nat.pow_pos (Nat.succ_pos _)
    omega
  obtain ⟨u,hu,v,hv,hlog,hd,hfar⟩ := height1_anchors hpos hsiz
  let D := height1 u v
  have hD : 0 < D := (Real.log_pos (by norm_num : (1:ℝ)<2)).trans_le hlog
  let P := ({u,v} : Finset ℕ)
  have hPS : P ⊆ A := Finset.insert_subset hu (Finset.singleton_subset_iff.mpr hv)
  let T := D / (4 * ((S.card : ℝ)+1))
  have hT : 0 < T := by dsimp [T]; positivity
  have hTD : D = T * (4 * ((S.card:ℝ)+1)) := by
    dsimp [T]; field_simp
  have hcov (b) (hb : b ∈ A) : ∃ a ∈ P, ∃ p ∈ S, T ≤ opposite6 p a b := by
    obtain ⟨a,ha,hab,haway⟩ := hfar b hb
    refine ⟨a,ha,?_⟩
    have ha' := hpos _ (hPS ha)
    have hh : height1 a b ≤ Real.log (((a+b:ℕ):ℝ) / a.gcd b) := by
      apply Real.log_le_log
      · have hg := Nat.gcd_pos_of_pos_left b ha'
        have hm : 0 < max a b := ha'.trans_le (le_max_left _ _)
        positivity
      · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
        exact_mod_cast (show max a b ≤ a+b by omega)
    have hex := sum_excess_height15 ha' (hpos _ hb) hab (hs a (hPS ha) b hb hab)
    change _ ≤ 2 * ∑ p ∈ S, opposite6 p a b at hex
    by_contra! hn
    have hall : (∑ p ∈ S, opposite6 p a b) ≤ ∑ _p ∈ S, T := Finset.sum_le_sum fun p hp => (hn p hp).le
    simp only [Finset.sum_const, nsmul_eq_mul] at hall
    change D ≤ 2 * height1 a b at haway
    linarith only [haway, hh, hex, hall, hTD, hT]
  have hcell (a) (ha : a ∈ P) (p) (hp : p ∈ S) (B) (hB : B ⊆ A)
      (hw : ∀ b ∈ B, T ≤ opposite6 p a b) : (B.card:ℝ)*T ≤ T + S.card * (3*D) := by
    apply aggregate_bucket6 kernel6 hp (by positivity) hT.le
    · intro ⟨b,c⟩ hbc
      obtain ⟨hb,hc,hn⟩ := Finset.mem_offDiag.mp hbc
      exact valdiff_le (hpos _ (hB hb)) (hpos _ (hB hc)) hn (hs _ (hB hb) _ (hB hc) hn)
    · intro ⟨b,c⟩ hbc
      obtain ⟨hb,hc,hn⟩ := Finset.mem_offDiag.mp hbc
      exact opp_trans31 (hprime _ hp) (hpos _ (hPS ha)) (hpos _ (hB hb)) hn hT (hw _ hb) (hw _ hc)
    · intro q hq _
      exact diameter_energy6 (hprime _ hq) hlog (fun b hb => hpos b (hB hb))
        (fun b hb c hc => hd _ (hB hb) _ (hB hc))
  have hcount := raw_star_cover24 (E := ∅) (w := opposite6) hT.le (fun b hb _ => hcov b hb) hcell
  simp only [Finset.card_empty, Nat.cast_zero, zero_mul, zero_add] at hcount
  have hP : (P.card:ℝ) ≤ 2 := by
    exact_mod_cast (show P.card ≤ 2 by dsimp [P]; exact Finset.card_le_two)
  have hupper : (A.card:ℝ)*T ≤ (2 : ℝ) * (S.card:ℝ) * (T+(S.card:ℝ)*(3*D)) :=
    hcount.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hP (Nat.cast_nonneg _))
      (add_nonneg hT.le (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) hD.le))))
  rw [hTD] at hupper
  have hn : (A.card:ℝ) ≤ (2 : ℝ) * (S.card : ℝ) * (1+(S.card:ℝ)*(12*((S.card:ℝ)+1))) := by
    apply (mul_le_mul_iff_of_pos_right hT).mp
    calc
      _ ≤ _ := hupper
      _ = _ := by ring
  exact_mod_cast (show (A.card:ℝ) ≤ 26 * ((S.card:ℝ)+1)^3 by nlinarith [Nat.cast_nonneg (α:=ℝ) S.card, sq_nonneg (S.card:ℝ)])

end Erdos126
