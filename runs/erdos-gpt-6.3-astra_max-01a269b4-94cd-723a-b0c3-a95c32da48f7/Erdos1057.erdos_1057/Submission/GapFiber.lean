import Submission.GapMoment

/-! # Fiber estimates for pairs of nearby products -/

namespace Erdos1057.Dispersion
open Finset
noncomputable section

variable {ι : Type*} {S : Finset ι} {r : ι → NPair}

def fiber (S : Finset ι) (r : ι → NPair) (p : NPair) := S.filter (fun i => r i = p)

lemma mem_fiber {i : ι} {p : NPair} : i ∈ fiber S r p ↔ i ∈ S ∧ r i = p := mem_filter

/-- Given any encoding bound for the fibers, one may insert arbitrary
weights bounded by powers of the height. -/
theorem fiber_bound {X H k l : ℕ} {C R : ℝ} (hc : 0 ≤ C) (hR : 0 ≤ R) (hH : H ≤ X)
    (S : Finset ι) (r : ι → NPair) (f : ι → ℝ)
    (hr : ∀ i ∈ S, close X H (r i))
    (hcard : ∀ p ∈ S.image r, ((fiber S r p).card : ℝ) ≤ R * (p.1.gcd p.2 * height p^l))
    (hf : ∀ i ∈ S, f i ≤ C * height (r i)^k) :
    ∑ i ∈ S, f i ≤ R * C * pairCost X H (l+k) := by
  refine gap_moment (mul_nonneg hR hc) hH _ r _ hr fun p hp => ?_
  have hp0 : 0 ≤ height p := (tau_nonneg _).trans (height_fst _)
  calc
    _ ≤ ∑ _i ∈ fiber S r p, C * height p ^ k := by
      refine sum_le_sum fun i h => ?_
      obtain ⟨hi,he⟩ := mem_fiber.mp h
      rw [← he]; exact hf i hi
    _ ≤ R * (p.1.gcd p.2 * height p ^ l) * (C * height p ^ k) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hcard p hp) (by positivity)
    _ = _ := by rw [pow_add]; ring

def pair (a b : ℤ) : NPair := (a.natAbs,b.natAbs)

lemma pair_gap {a b : ℤ} (ha : 0 < a) (hb : 0 < b) : gap (pair a b) = (a-b).natAbs := by
  simp only [pair,gap,Nat.dist]
  omega

lemma close_of_bounds {X H : ℕ} {a b : ℤ} (ha : 0 < a) (hb : 0 < b)
    (hax : a ≤ X) (hbx : b ≤ X) (hd : a-b ≠ 0) (hd' : |a-b| ≤ (H:ℤ)) :
    close X H (pair a b) := by
  unfold close
  rw [pair_gap ha hb]
  simp only [pair,mem_Ioc]
  rw [abs_le] at hd'
  omega

lemma pair_eq {a b : ℤ} (ha : 0 < a) (hb : 0 < b) {p : NPair} (h : pair a b = p) :
    a = p.1 ∧ b = p.2 := by
  subst p
  simp only [pair]; omega

/-- A congruence on the residue coordinate at a fixed determinant
leaves at most `gcd(u,v)` possible residues. -/
def residueCode (p : NPair) (a : ℤ) : ℕ :=
  (a * (p.1.gcd p.2 : ℤ) / |(p.1:ℤ)-p.2|).toNat

lemma residueCode_lt {p : NPair} {a : ℤ} (ha : 0 ≤ a) (ha' : a < |(p.1:ℤ)-p.2|)
    (hu : 0 < p.1) : residueCode p a < p.1.gcd p.2 := by
  have hg := Nat.gcd_pos_of_pos_left p.2 hu
  have h : a * (p.1.gcd p.2 : ℤ) / |(p.1:ℤ)-p.2| < p.1.gcd p.2 := by
    rw [Int.ediv_lt_iff_lt_mul (ha.trans_lt ha'),mul_comm (p.1.gcd p.2:ℤ)]
    exact mul_lt_mul_of_pos_right ha' (by positivity)
  unfold residueCode; omega

lemma residueCode_inj {p : NPair} {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : (p.1:ℤ)-p.2 ≠ 0) (hd : (p.1:ℤ)-p.2 ∣ (a-b)*p.2)
    (hu : 0 < p.1) (he : residueCode p a = residueCode p b) : a = b := by
  let f := (p.1:ℤ)-p.2
  let g := (p.1.gcd p.2:ℤ)
  have hf0 : 0 < |f| := abs_pos.mpr hf
  have hg : 0 < g := by unfold g; exact_mod_cast Nat.gcd_pos_of_pos_left p.2 hu
  have hd' : f ∣ (a-b)*p.1 := by
    rw [show (a-b)*p.1 = (a-b)*p.2 + (a-b)*f from by unfold f; ring]
    exact dvd_add hd (dvd_mul_left ..)
  have hdiv : |f| ∣ a*g - b*g := by
    rw [abs_dvd,← sub_mul]
    unfold g
    rw [Nat.gcd_eq_gcd_ab,mul_add,← mul_assoc,← mul_assoc (a-b)]
    exact dvd_add (dvd_mul_of_dvd_left hd' _) (dvd_mul_of_dvd_left hd _)
  have heq : a*g/|f| = b*g/|f| := by
    change (a*g/|f|).toNat = (b*g/|f|).toNat at he
    have h₁ := Int.ediv_nonneg (mul_nonneg ha hg.le) hf0.le
    have h₂ := Int.ediv_nonneg (mul_nonneg hb hg.le) hf0.le
    omega
  have hmod : a*g % |f| = b*g % |f| := (Int.modEq_iff_dvd.mpr hdiv).symm
  apply mul_right_cancel₀ hg.ne'
  exact (Int.emod_add_mul_ediv _ |f|).symm.trans (by rw [hmod,heq,Int.emod_add_mul_ediv])

end
end Erdos1057.Dispersion
