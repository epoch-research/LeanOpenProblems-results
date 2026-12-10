import Submission.QuotientMass

/-! Transfer of the ordered first moment of multiply covered pairs. The estimate
uses averages over disjoint source blocks, not a pointwise codegree bound. -/
namespace E713.Quotient
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {X I : Type*} [Fintype X] [Fintype I] {G : SimpleGraph X}

def tailFn (G : SimpleGraph X) (t : ℕ) (x y : X) : ℝ :=
  if x ≠ y ∧ t ≤ co G x y then (co G x y : ℝ) else 0
private theorem tailFn_nn (t) (x y : X) : 0 ≤ tailFn G t x y := by unfold tailFn; split <;> positivity
private theorem mass_tail (G : SimpleGraph X) (t) : mass univ univ (tailFn G t) = tail G t := by simp [mass,tailFn,tail,Nat.cast_ite]

def both (G : SimpleGraph X) (D : Finset X) (x y : X) := ∑ z ∈ D, entry G x z * entry G y z

theorem both_all (x y : X) : both G univ x y = (co G x y : ℝ) := by
  calc both G univ x y = ∑ z, if z ∈ nb G x ∩ nb G y then (1:ℝ) else 0 := by
         apply sum_congr rfl; intro z _; by_cases hx : G.Adj x z <;> by_cases hy : G.Adj y z <;> simp [entry,nb,hx,hy]
       _ = _ := by rw [sum_boole]; simp only [filter_mem_eq_inter,univ_inter,co]

private theorem two_dense (A B D : Finset X) (ha : Dense G A D) (hb : Dense G B D) :
    0.99*(A.card:ℝ)*B.card*D.card ≤ mass A B (both G D) := by
  have h : (A.card:ℝ)*B.card*D.card - B.card*miss G A D - A.card*miss G B D ≤ mass A B (both G D) := calc
    _ = mass A B (fun x y => ∑ z ∈ D, (1 - (1-entry G x z) - (1-entry G y z))) := by
          simp_rw [sum_sub_distrib]; simp only [sum_const,nsmul_eq_mul,mul_one]
          rw [mass_sub,mass_sub,mass_const,mass_fst,mass_snd]; simp only [miss,mass,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one]
    _ ≤ _ := by apply mass_mono; intro x _ y _; apply sum_le_sum; intro z _; unfold entry; split_ifs <;> norm_num
  unfold Dense at ha hb
  have h1 := mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α := ℝ) B.card)
  have h2 := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) A.card)
  nlinarith only [h,h1,h2,show (0:ℝ) ≤ A.card*(B.card:ℝ)*D.card by positivity]

private theorem disjoint_contribution (C : I → Finset X) (dis : ∀ i j, i ≠ j → Disjoint (C i) (C j))
    (A B : Finset X) (q : Finset I) : ∑ c ∈ q, mass A B (both G (C c)) ≤ mass A B (fun x y => (co G x y : ℝ)) := by
  rw [sum_mass]; apply mass_mono; intro x _ y _; rw [← both_all]; unfold both
  rw [← sum_biUnion (t := C) (fun i _ j _ ne => dis i j ne)]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => mul_nonneg (entry_nonneg ..) (entry_nonneg ..)

/-- A finite tail-transfer inequality. Its deliberately weakened coefficient is
already sufficient even for an input tail measured in units of `n²`, rather than `r n²`. -/
theorem transfer (C : I → Finset X) (dis : ∀ i j, i ≠ j → Disjoint (C i) (C j)) {R : ℝ} (hR : 4 ≤ R)
    (lo : ∀ i, 0.99*R ≤ (C i).card) (t : ℕ) (ht : (t : ℝ) ≤ 1.1*R) :
    R^2/4 * (tail (blockGraph G C) 2 : ℝ) ≤ tail G t := by
  let B := blockGraph G C
  have block (i j : I) : R^2/4 * tailFn B 2 i j ≤ mass (C i) (C j) (tailFn G t) := by
    unfold tailFn; split_ifs with hij
    · let q := nb B i ∩ nb B j
      have q2 : (2:ℝ) ≤ q.card := by exact_mod_cast hij.2
      have each (c) (hc : c ∈ q) : 0.98*R*(C i).card*(C j).card ≤ mass (C i) (C j) (both G (C c)) := by
        obtain ⟨hi,hj⟩ := mem_inter.mp hc
        have hi' : B.Adj i c := (mem_filter.mp hi).2
        have hj' : B.Adj j c := (mem_filter.mp hj).2
        have e := two_dense _ _ _ hi'.2 hj'.2
        have z := mul_le_mul_of_nonneg_left (lo c) (show 0 ≤ 0.99*((C i).card:ℝ)*(C j).card by positivity)
        have r0 : 0 ≤ R := by linarith
        nlinarith only [z,e,show 0 ≤ R*((C i).card:ℝ)*(C j).card by positivity]
      have low := (sum_le_sum each).trans (disjoint_contribution (G := G) C dis _ _ q)
      simp only [sum_const,nsmul_eq_mul] at low
      have ub : mass (C i) (C j) (fun x y => (co G x y : ℝ)) ≤ mass (C i) (C j) (tailFn G t) + (C i).card*(C j).card*(t:ℝ) := by
        rw [← mass_const,← mass_add]; apply mass_mono; intro x hx y hy
        have hn : x ≠ y := fun he => disjoint_left.mp (dis _ _ hij.1) hx (he ▸ hy)
        unfold tailFn; split_ifs with hh
        · exact le_add_of_nonneg_right (Nat.cast_nonneg _)
        · have ht' : co G x y < t := lt_of_not_ge fun h => hh ⟨hn,h⟩; simpa using (Nat.cast_le (α := ℝ)).mpr ht'.le
      have pay : (q.card : ℝ) + t ≤ 0.98*R*q.card := by
        nlinarith only [ht,mul_nonneg (sub_nonneg.mpr q2) (show 0 ≤ 0.55*R by linarith),
          mul_nonneg (show 0 ≤ 0.43*R-1 by linarith) (Nat.cast_nonneg (α := ℝ) q.card)]
      have paid := mul_le_mul_of_nonneg_right pay (show 0 ≤ ((C i).card:ℝ)*(C j).card by positivity)
      have area : R/2*(R/2) ≤ (C i).card*((C j).card : ℝ) := mul_le_mul (by linarith [lo i]) (by linarith [lo j]) (by linarith) (by positivity)
      have area' := mul_le_mul_of_nonneg_right area (Nat.cast_nonneg (α := ℝ) q.card)
      change R^2/4*(q.card:ℝ) ≤ mass (C i) (C j) (tailFn G t)
      nlinarith only [paid,low,ub,area']
    · rw [mul_zero]; exact mass_nonneg _ _ (tailFn_nn _)
  calc _ = mass univ univ (fun i j => R^2/4 * tailFn B 2 i j) := by rw [mass_lmul,mass_tail]
       _ ≤ ∑ i, ∑ j, mass (C i) (C j) (tailFn G t) := sum_le_sum fun i _ => sum_le_sum fun j _ => block i j
       _ = _ := blocks_cover C dis _
       _ ≤ _ := (mass_subset _ _ (tailFn_nn _)).trans_eq (mass_tail ..)

end
end E713.Quotient
