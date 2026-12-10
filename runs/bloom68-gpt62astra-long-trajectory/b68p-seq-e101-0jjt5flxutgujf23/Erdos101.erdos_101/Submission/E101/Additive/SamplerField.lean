import Submission.E101.Additive.SamplerCount

/-! # Bounded expansion in the *output* coefficient field

Clear the denominators of a fixed finite list in the power basis once.
The sum of bounded integer multiples then has `O(L^d)` possible values.
The constants concern only the prescribed displacements, not input names.
-/
noncomputable section
open Finset Module IntermediateField
open scoped Classical Pointwise IntermediateField
namespace E101.Terminal.Sampler

abbrev Coeff (t : ℝ) := Subfield.closure ({t} : Set ℝ)

private theorem repr_coeff {t a : ℝ} (alg : IsIntegral ℚ t) (ha : a ∈ Coeff t) :
    ∃ f : Fin (minpoly ℚ t).natDegree → ℚ, ∑ r, (f r : ℝ)*t^r.val = a := by
  let K := ℚ⟮t⟯
  have sub : Coeff t ≤ K.toSubfield := Subfield.closure_le.mpr (Set.singleton_subset_iff.mpr (mem_adjoin_simple_self ℚ t))
  let x : K := ⟨a,sub ha⟩
  let pb := IntermediateField.adjoin.powerBasis alg
  refine ⟨pb.basis.repr x,?_⟩
  have eqn := congrArg (fun z : K => z.val) (pb.basis.sum_repr x)
  simp only [IntermediateField.coe_sum,pb.basis_eq_pow,Rat.smul_def] at eqn
  exact eqn

private theorem clear_den {ι : Type*} [Fintype ι] (a : ι → ℚ) :
    ∃ Q : ℕ, 0 < Q ∧ ∃ w : ι → ℤ, ∀ i, (Q : ℝ)*(a i : ℝ) = w i := by
  let Q := ∏ i, (a i).den
  have q0 : 0 < Q := prod_pos fun i _ => Nat.pos_of_ne_zero (a i).den_nz
  have dvd (i) : (a i).den ∣ Q := dvd_prod_of_mem _ (mem_univ i)
  choose m hm using dvd
  refine ⟨Q,q0,fun i => (m i : ℤ)*(a i).num,fun i => ?_⟩
  have e : ((a i : ℚ) : ℝ) * ((a i).den : ℝ) = ((a i).num : ℝ) := by exact_mod_cast Rat.mul_den_eq_num (a i)
  rw [hm i]; push_cast; rw [←e]; ring

/-- A finite list of coefficients in `Q(t)` generates only `O(L^d)` sums
with each digit in `[0,L)`, even for nonintegral coefficients. -/
theorem finite_forms {ι : Type*} [Fintype ι] {t : ℝ} (alg : IsIntegral ℚ t) (z : ι → ℝ)
    (hz : ∀ i, z i ∈ Coeff t) : ∃ C : ℕ, 0 < C ∧ ∀ L : ℕ, 0 < L → ∃ S : Finset ℝ,
      S.card ≤ C*L^(minpoly ℚ t).natDegree ∧ ∀ b : ι → Fin L, ∑ i, (b i).val*z i ∈ S := by
  let d := (minpoly ℚ t).natDegree
  choose f repr using fun i => repr_coeff alg (hz i)
  obtain ⟨Q,q0,w,hw⟩ := clear_den (fun p : ι × Fin d => f p.1 p.2)
  let M := ∑ j : Fin d, ∑ i : ι, (w (i,j)).natAbs
  refine ⟨(2*M+1)^d,by positivity,?_⟩
  intro L hL
  let J := Icc (-(M*L : ℕ) : ℤ) (M*L : ℕ)
  let read (a : Fin d → ℤ) : ℝ := (∑ j, (a j : ℝ)*t^j.val)/Q
  refine ⟨(cube J d).image read,?_ ,?_⟩
  · have jc : J.card ≤ (2*M+1)*L := by
      dsimp only [J]; rw [Int.card_Icc,add_mul,one_mul,Nat.mul_assoc]; omega
    exact card_image_le.trans (by rw [card_cube,←mul_pow]; exact Nat.pow_le_pow_left jc d)
  intro b
  let a j := ∑ i : ι, ((b i).val : ℤ)*w (i,j)
  have bounded (j : Fin d) : |a j| ≤ (M*L : ℕ) := by
    have hj : ∑ i, (w (i,j)).natAbs ≤ M := single_le_sum (f := fun j => ∑ i, (w (i,j)).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ j)
    have hj' : ∑ i, |w (i,j)| ≤ (M : ℤ) := by exact_mod_cast (by simpa only [Int.natCast_natAbs] using (show (∑ i, ((w (i,j)).natAbs : ℤ)) ≤ M by exact_mod_cast hj) : _)
    calc |a j| ≤ ∑ i, |((b i).val : ℤ)*w (i,j)| := abs_sum_le_sum_abs ..
         _ ≤ ∑ i, (L : ℤ)*|w (i,j)| := sum_le_sum fun i _ => by
           rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ ((b i).val : ℤ))]; gcongr; exact_mod_cast (b i).isLt.le
         _ ≤ _ := by rw [←mul_sum,Nat.cast_mul,mul_comm (M : ℤ)]; gcongr
  apply mem_image.mpr ⟨a,mem_cube.mpr (fun j => mem_Icc.mpr (abs_le.mp (bounded j))),?_⟩
  apply (div_eq_iff (by exact_mod_cast q0.ne' : (Q : ℝ) ≠ 0)).mpr
  dsimp only [a]; push_cast
  calc _ = ∑ i, ∑ j : Fin d, ((b i).val : ℝ)*(w (i,j) : ℝ)*t^j.val := by simp_rw [sum_mul]; rw [sum_comm]
       _ = ∑ i, ((b i).val : ℝ) * z i * Q := by
         apply sum_congr rfl; intro i _; rw [←repr i,mul_sum,sum_mul]
         exact sum_congr rfl fun j _ => by rw [←hw (i,j)]; ring
       _ = _ := (sum_mul ..).symm

/-- Uniform bound for the offset lists used by a prescribed scalar triangle. -/
theorem offset_coordinate {t : ℝ} (alg : IsIntegral ℚ t) {u v : ℝ} (hu : u ∈ Coeff t) (hv : v ∈ Coeff t) :
    ∃ C : ℕ, 0 < C ∧ ∀ L : ℕ, 0 < L → let B := powerBox t (minpoly ℚ t).natDegree L
    ∃ S : Finset ℝ, S.card ≤ C*B.card ∧ ∀ a ∈ B, ∀ x ∈ B, ∀ y ∈ B, a-x*u-y*v ∈ S := by
  let d := (minpoly ℚ t).natDegree
  let z (p : Fin 3 × Fin d) : ℝ := ![1,-u,-v] p.1 * t^p.2.val
  have hz (p) : z p ∈ Coeff t := by
    apply Subfield.mul_mem _ _ ((Coeff t).pow_mem (Subfield.subset_closure (by simp)) _)
    obtain ⟨j,r⟩ := p; fin_cases j
    · exact (Coeff t).one_mem
    · exact (Coeff t).neg_mem hu
    · exact (Coeff t).neg_mem hv
  obtain ⟨C,hC,bound⟩ := finite_forms alg z hz
  refine ⟨C,hC,fun L hL => ?_⟩
  obtain ⟨S,sc,inside⟩ := bound L hL
  refine ⟨S,(powerBox_card t L).symm ▸ sc,?_⟩
  intro a ha x hx y hy
  obtain ⟨i,_,rfl⟩ := mem_image.mp ha; obtain ⟨j,_,rfl⟩ := mem_image.mp hx; obtain ⟨k,_,rfl⟩ := mem_image.mp hy
  have h := inside fun p => (![i,j,k] p.1) p.2
  convert h using 1
  rw [Fintype.sum_prod_type]; simp [Fin.sum_univ_succ,z,digit,Finset.sum_mul,←mul_assoc,mul_right_comm,sub_eq_add_neg,add_assoc]
  rfl

end E101.Terminal.Sampler
