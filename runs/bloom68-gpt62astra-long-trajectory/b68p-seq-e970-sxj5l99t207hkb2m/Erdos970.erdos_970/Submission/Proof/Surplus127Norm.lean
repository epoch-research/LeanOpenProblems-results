import Submission.Proof.Surplus127Divisors

/-! Absolute costs of the *specified* flat coefficients; no unspecified
majorizing coefficient sequence. -/
namespace Erdos970.Research.Surplus127
open Finset Supply126 Brun Brun.Sharp
noncomputable section

def columnCost (j : ℕ) : ℝ := ∑ d ∈ j.divisors, |single j d|

theorem columnCost_eq {j : ℕ} (sf : Squarefree j) : columnCost j = wt j.primeFactors * ∏ p ∈ j.primeFactors, (1+(p:ℝ)) := by
  rw [columnCost,divisor_sum sf,← weight_support sf,prod_one_add,mul_sum]; apply sum_congr rfl; intro A _
  rw [abs_single,denom,Nat.cast_prod]; ring

theorem columnCost_mul {f B : ℕ} (sf : Squarefree (f*B)) : columnCost (f*B) = columnCost f * columnCost B := by
  obtain ⟨cp,hf,hB⟩ := Nat.squarefree_mul_iff.mp sf
  simp only [columnCost_eq sf,columnCost_eq hf,columnCost_eq hB,wt,cp.primeFactors_mul,prod_union cp.disjoint_primeFactors]; ring

theorem ordinary_of_mem {U j : ℕ} (h : j ∈ ordinary U) : Squarefree j ∧ j ≤ U := ⟨(mem_filter.mp h).2,(mem_Ioc.mp (mem_filter.mp h).1).2⟩
theorem mem_ordinary' {U j : ℕ} (sf : Squarefree j) (h : j ≤ U) : j ∈ ordinary U := mem_filter.mpr ⟨mem_Ioc.mpr ⟨sf.ne_zero.bot_lt,h⟩,sf⟩

theorem cost_le {J : Finset ℕ} {U : ℕ} (sub : J ⊆ ordinary U) : ∑ j ∈ J, columnCost j ≤ 8*(U:ℝ) := by
  let f (A : Finset ℕ) := wt A * ∏ p ∈ A, (1+(p:ℝ))
  have sf {j} (hj : j ∈ J) := (ordinary_of_mem (sub hj)).1
  have inc : J.image Nat.primeFactors ⊆ family (Nat.primesLE U) U := by
    rintro A h; obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    exact mem_family.mpr ⟨fun p hp => Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primeFactors hp).trans (ordinary_of_mem (sub hj)).2,Nat.prime_of_mem_primeFactors hp⟩,
      by simpa only [denom,Nat.prod_primeFactors_of_squarefree (sf hj)] using (ordinary_of_mem (sub hj)).2⟩
  calc _ = ∑ A ∈ J.image Nat.primeFactors, f A := by
             rw [sum_image]; exacts [sum_congr rfl fun j hj => columnCost_eq (sf hj), fun j hj l hl eq =>
               (Nat.prod_primeFactors_of_squarefree (sf hj)).symm.trans ((congrArg denom eq).trans (Nat.prod_primeFactors_of_squarefree (sf hl)))]
       _ ≤ cost (Nat.primesLE U) U := by
             apply sum_le_sum_of_subset_of_nonneg inc; intro A hA _
             exact mul_nonneg (wt_pos (fun _ hp => Nat.prime_of_mem_primesLE ((mem_family.mp hA).1 hp))).le (prod_nonneg fun _ _ => by positivity)
       _ ≤ _ := Sharp.cost_le (fun _ => Nat.prime_of_mem_primesLE) _

theorem flat_l1 (J U : Finset ℕ) (sf : ∀ j ∈ J, Squarefree j) : ∑ d ∈ U, |flat J d| ≤ ∑ j ∈ J, columnCost j := calc
  _ ≤ ∑ d ∈ U, ∑ j ∈ J with d ∣ j, |single j d| := sum_le_sum fun _ _ => abs_sum_le_sum_abs ..
  _ = ∑ j ∈ J, ∑ d ∈ U with d ∣ j, |single j d| := by simp_rw [sum_filter]; rw [sum_comm]
  _ ≤ _ := sum_le_sum fun j hj => sum_le_sum_of_subset_of_nonneg (fun _ hd => Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2,(sf j hj).ne_zero⟩) fun _ _ _ => abs_nonneg _

/-- No Mertens bound is required for d/φ(d): the elementary subset expansion
is a subsum of the very same squarefree mass. -/
theorem ratio_le_mass {d U : ℕ} (sf : Squarefree d) (hle : d ≤ U) : (d:ℝ)/d.totient ≤ phiMass (ordinary U) := by
  have all (A : Finset ℕ) (hA : A ∈ d.primeFactors.powerset) : (denom A).primeFactors = A :=
    Nat.primeFactors_prod fun _ hp => Nat.prime_of_mem_primeFactors (mem_powerset.mp hA hp)
  calc _ = (∏ p ∈ d.primeFactors, (1+((p:ℝ)-1)⁻¹)) := by
             rw [div_eq_mul_inv,weight_support sf,wt,← Nat.prod_primeFactors_of_squarefree sf] -- restore the original support
             rw [Nat.primeFactors_prod_primeFactors,Nat.cast_prod,← prod_mul_distrib]
             apply prod_congr rfl; intro p hp
             have h : (1:ℝ)<p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
             field_simp [(sub_pos.mpr h).ne']; ring
       _ = ∑ e ∈ d.divisors, (e.totient:ℝ)⁻¹ := by
             rw [divisor_sum sf,prod_one_add]; apply sum_congr rfl; intro A hA
             have hd : denom A ∣ d := by rw [← Nat.prod_primeFactors_of_squarefree sf]; exact prod_dvd_prod_of_subset A _ id (mem_powerset.mp hA)
             rw [weight_support (sf.squarefree_of_dvd hd),all A hA]; rfl
       _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun e he => mem_ordinary' (sf.squarefree_of_dvd (Nat.dvd_of_mem_divisors he)) ((Nat.le_of_dvd sf.ne_zero.bot_lt (Nat.dvd_of_mem_divisors he)).trans hle)) fun _ _ _ => by positivity

theorem flat_bound {J : Finset ℕ} {U : ℕ} (sub : J ⊆ ordinary U) (d : ℕ) : |flat J d| ≤ (phiMass (ordinary U))^2 := by
  let B := J.filter (d ∣ ·)
  by_cases hB : B.Nonempty
  · obtain ⟨z,hz⟩ := hB
    have sf {j} (hj : j ∈ B) := (ordinary_of_mem (sub (mem_filter.mp hj).1)).1
    have rebuild {j} (hj : j ∈ B) : d * (j/d) = j := Nat.mul_div_cancel' (mem_filter.mp hj).2
    have sf' {j} (hj : j ∈ B) : Squarefree (d*(j/d)) := by rw [rebuild hj]; exact sf hj
    have hd := (Nat.squarefree_mul_iff.mp (sf' hz)).2.1
    have hdU := (Nat.le_of_dvd (sf hz).ne_zero.bot_lt (mem_filter.mp hz).2).trans (ordinary_of_mem (sub (mem_filter.mp hz).1)).2
    let rat := (d:ℝ)/d.totient
    have val {j} (hj : j ∈ B) : |single j d| = rat * ((j/d).totient:ℝ)⁻¹ := by
      have he : j.totient = d.totient * (j/d).totient := (congrArg Nat.totient (rebuild hj).symm).trans (Nat.totient_mul (Nat.squarefree_mul_iff.mp (sf' hj)).1)
      rw [abs_single,he,Nat.cast_mul]; dsimp [rat]; ring
    have sub' : B.image (·/d) ⊆ ordinary U := by
      intro v hv; obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
      exact mem_ordinary' (Nat.squarefree_mul_iff.mp (sf' hj)).2.2 ((Nat.div_le_self ..).trans (ordinary_of_mem (sub (mem_filter.mp hj).1)).2)
    calc _ ≤ ∑ j ∈ B, |single j d| := abs_sum_le_sum_abs ..
         _ = rat * phiMass (B.image (·/d)) := by
           rw [phiMass,sum_image (fun j hj l hl he => (rebuild hj).symm.trans ((congrArg (d*·) he).trans (rebuild hl))),mul_sum]
           exact sum_congr rfl fun _ hj => val hj
         _ ≤ phiMass (ordinary U) * phiMass (ordinary U) :=
           mul_le_mul (ratio_le_mass hd hdU) (sum_le_sum_of_subset_of_nonneg sub' fun _ _ _ => inv_nonneg.mpr (Nat.cast_nonneg _)) (sum_nonneg fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _)) (sum_nonneg fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))
         _ = _ := (sq _).symm
  · have h : J.filter (d ∣ ·) = ∅ := not_nonempty_iff_eq_empty.mp hB
    simpa only [flat,h,sum_empty,abs_zero] using sq_nonneg (phiMass (ordinary U))

end
end Erdos970.Research.Surplus127
