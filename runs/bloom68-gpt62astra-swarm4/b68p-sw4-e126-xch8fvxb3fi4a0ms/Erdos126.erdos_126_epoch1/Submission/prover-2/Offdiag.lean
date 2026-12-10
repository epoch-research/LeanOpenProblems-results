import Submission.Witness
import Submission.Cover

/-! # Sign of the energy off the diagonal -/

namespace Erdos126

private lemma neg_count {L j : ℕ} : (∑ i ∈ Finset.range L, if i<j then (1:ℝ) else 0) = (min L j:ℕ) := by
  have h : (Finset.range L).filter (fun i => i<j) = Finset.range (min L j) := by
    ext i
    simp
  rw [Finset.sum_boole,h,Finset.card_range]

private lemma neg_comm (p L a b : ℕ) : kernel p L a b = kernel p L b a := by
  apply Finset.sum_congr rfl
  intro i _
  by_cases he : a.factorization p = b.factorization p
  · rw [level, level, if_pos he, if_pos he.symm, he, Nat.add_comm a b]
    have heZ : a ≡ b [MOD p^(b.factorization p + (i+1))] ↔
        b ≡ a [MOD p^(b.factorization p + (i+1))] := ⟨Nat.ModEq.symm,Nat.ModEq.symm⟩
    simp only [heZ]
  · rw [level, level, if_neg he, if_neg (Ne.symm he)]

private lemma neg_kernel_le {p a b D : ℕ} (hp : p.Prime) (ha : 0<a) (hab : a<b)
    (hD : ht a b ≤ D) : kernel p (Nat.log p D) a b ≤
      (((b-a)/(a.gcd b)).factorization p : ℝ) - ((ht a b).factorization p : ℝ) := by
  let d := ((b-a)/(a.gcd b)).factorization p
  let c := (ht a b).factorization p
  let v := min (a.factorization p) (b.factorization p)
  let L := Nat.log p D
  have hb : 0 < b := by omega
  have htn : ht a b ≠ 0 := by
    have h := ht_mul_gcd a b
    intro he; rw [he, Nat.zero_mul] at h; omega
  have hdb := Nat.div_mul_cancel (Nat.dvd_sub (Nat.gcd_dvd_right a b) (Nat.gcd_dvd_left a b))
  have hd0 : (b-a)/a.gcd b ≠ 0 := by intro he; rw [he, Nat.zero_mul] at hdb; omega
  have hg : a.gcd b ≠ 0 := (Nat.gcd_pos_of_pos_left _ ha).ne'
  have hf (t n : ℕ) (ht0 : t≠0) (ht : t * a.gcd b=n) : v+t.factorization p = n.factorization p := by
    have h := congrArg (fun z : ℕ => z.factorization p) ht
    simp only [Nat.factorization_mul ht0 hg, Nat.factorization_gcd ha.ne' hb.ne', Finsupp.add_apply,Finsupp.inf_apply] at h
    exact (Nat.add_comm ..).trans h
  have hsub : v + d = (b-a).factorization p := hf _ _ hd0 hdb
  have hadd : v + c = (a+b).factorization p := hf _ _ htn (ht_mul_gcd _ _)
  have hcl : c ≤ L := Nat.le_log_of_pow_le hp.one_lt <|
    (Nat.le_of_dvd (Nat.pos_of_ne_zero htn) ((hp.pow_dvd_iff_le_factorization htn).mpr le_rfl)).trans hD
  change kernel p L a b ≤ (d:ℝ)-(c:ℝ)
  by_cases he : a.factorization p = b.factorization p
  · have hv : a.factorization p = v := (min_eq_left he.le).symm
    have hmod (i : ℕ) : a ≡ b [MOD p ^ (a.factorization p + (i+1))] ↔ i < d := by
      rw [Nat.modEq_iff_dvd' hab.le,hp.pow_dvd_iff_le_factorization (show b-a ≠ 0 by omega)]
      omega
    have hdvd (i : ℕ) : p^(a.factorization p + (i+1)) ∣ a+b ↔ i < c := by
      rw [hp.pow_dvd_iff_le_factorization (show a+b ≠ 0 by omega)]
      omega
    unfold kernel
    simp_rw [level,if_pos he,hmod,hdvd]
    rw [Finset.sum_sub_distrib, neg_count,neg_count,min_eq_right hcl]
    exact sub_le_sub_right (by exact_mod_cast min_le_right L d) _
  · have hc : c=0 := by
      by_contra h
      exact he (sameVal_of_near hp ha.ne' hb.ne' (show 0<c by omega)
        (by simpa only [add_comm a b] using hadd.le))
    simp [kernel,level,he,hc]

private lemma neg_sum_le_log {S : Finset ℕ} {n : ℕ} (hn : n≠0) :
  (∑ p ∈ S, (n.factorization p : ℝ) * Real.log p) ≤ Real.log n := by
  rw [log_of_factors_subset (S := S ∪ n.primeFactors) hn Finset.subset_union_right]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun p _ _ =>
    mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)

private theorem kernel_neg_ord {S : Finset ℕ} {D a b : ℕ} (hS : ∀ p ∈ S, p.Prime)
    (ha : 0 < a) (hab : a<b) (hsm : (a+b).primeFactors ⊆ S) (hD : ht a b ≤ D) :
    ∑ p ∈ S, kernel p (Nat.log p D) a b * Real.log p ≤ 0 := by
  let u := (b-a)/(a.gcd b)
  have hd := Nat.div_mul_cancel (Nat.dvd_sub (Nat.gcd_dvd_right a b) (Nat.gcd_dvd_left a b))
  have hu : 0<u := Nat.pos_of_ne_zero (fun h => by
    change u*(a.gcd b)=b-a at hd
    rw [h, Nat.zero_mul] at hd; omega)
  have htZ : 0 < ht a b := by by_contra! h; have := ht_mul_gcd a b; rw [show ht a b=0 by omega,Nat.zero_mul] at this; omega
  have hsm' : (ht a b).primeFactors ⊆ S := (Nat.primeFactors_mono (Dvd.intro _ (ht_mul_gcd a b)) (by omega)).trans hsm
  have hcmp : u ≤ ht a b := Nat.div_le_div_right (show b-a ≤ a+b by omega)
  calc
    _ ≤ ∑ p ∈ S, (((u.factorization p : ℝ) - ((ht a b).factorization p : ℝ)) * Real.log p) :=
        Finset.sum_le_sum (fun p h => mul_le_mul_of_nonneg_right (neg_kernel_le (hS _ h) ha hab hD) (Real.log_natCast_nonneg _))
    _ = (∑ p ∈ S, (u.factorization p : ℝ)*Real.log p)-Real.log (ht a b) := by
        rw [log_of_factors_subset htZ.ne' hsm', ← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intros; ring
    _ ≤ Real.log u - Real.log (ht a b) := sub_le_sub_right (neg_sum_le_log hu.ne') _
    _ ≤ 0 := sub_nonpos.mpr (Real.log_le_log (by exact_mod_cast hu) (by exact_mod_cast hcmp))

/-- Off-diagonal signed energy is nonpositive, uniformly at the reduced diameter cutoff. -/
theorem anchored_kernel_neg {S : Finset ℕ} {D a b : ℕ} (hS : ∀ p ∈ S, p.Prime)
    (ha : 0<a) (hb : 0<b) (hab : a≠b) (hsm : (a+b).primeFactors ⊆ S) (hD : ht a b ≤ D) :
    ∑ p ∈ S, kernel p (Nat.log p D) a b * Real.log p ≤ 0 := by
  rcases lt_or_gt_of_ne hab with h|h
  · exact kernel_neg_ord hS ha h hsm hD
  · have h' := kernel_neg_ord (D:= D) (S:= S) hS hb h
      (by simpa only [Nat.add_comm b a] using hsm)
      (by simpa only [ht,Nat.add_comm b a,Nat.gcd_comm b a] using hD)
    simpa only [neg_comm _ _ a b] using h'

end Erdos126
