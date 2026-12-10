import Mathlib

/-! # All multiplicities of the physical head, including the prime two -/
namespace Erdos970.Research.Affine128
open Finset Real
noncomputable section

def V (E : Finset ℕ) (m : ℕ) : ℝ := ∏ p ∈ E, if p ∣ m then 1 else 1-((p:ℝ)-1)⁻¹

theorem V_nonneg {E : Finset ℕ} (pr : ∀ p∈E,p.Prime) (m : ℕ) : 0≤V E m := by
  apply prod_nonneg; intro p hp; split_ifs
  · norm_num
  · apply sub_nonneg.mpr (inv_le_one_of_one_le₀ ?_); have h : (2:ℝ)≤p := by exact_mod_cast (pr p hp).two_le
    linarith

theorem V_eq_prod (E : Finset ℕ) (m : ℕ) : V E m = ∏ p ∈ E.filter (fun p => ¬ p∣m), (1-((p:ℝ)-1)⁻¹) := by
  simp [V,prod_filter]

private def localW (p k : ℕ) : ℝ := if k=0 then 1-((p:ℝ)-1)⁻¹ else (p:ℝ)⁻¹^k

private theorem local_pos {p : ℕ} (hp : p.Prime) (k : ℕ) : 0≤localW p k := by
  unfold localW; split_ifs
  · apply sub_nonneg.mpr (inv_le_one_of_one_le₀ ?_); have h : (2:ℝ)≤p := by exact_mod_cast hp.two_le
    linarith
  · positivity

private theorem local_sum {p : ℕ} (hp : p.Prime) : HasSum (localW p) 1 := by
  have pp : 1<(p:ℝ) := by exact_mod_cast hp.one_lt
  have pos := zero_lt_one.trans pp
  have g := hasSum_geometric_of_lt_one (inv_nonneg.mpr pos.le) (inv_lt_one_of_one_lt₀ pp)
  have shift := g.mul_right (p:ℝ)⁻¹
  rw [← hasSum_nat_add_iff' 1]; simp only [sum_range_one,localW,ite_true,Nat.add_one_ne_zero,if_false,pow_succ]
  convert shift using 1 <;> try rfl
  field_simp; ring

private theorem split_V {E : Finset ℕ} {p : ℕ} (hp : p.Prime) (no : p∉E) (pr : ∀ q∈E,q.Prime)
    (k : ℕ) (m : Nat.factoredNumbers E) : V (insert p E) (p^k*m) / ((p^k*m:ℕ):ℝ) = localW p k * (V E m / (m:ℕ)) := by
  have hm := m.property.1
  have free : ¬ p∣m.val := fun h => no (Nat.primeFactors_subset_of_mem_factoredNumbers m.property (hp.mem_primeFactors h hm))
  have rest : (∏ q∈E, if q∣p^k*m.val then (1:ℝ) else 1-((q:ℝ)-1)⁻¹) = V E m := by
    apply prod_congr rfl; intro q hq
    have hh := pr q hq
    have f : ¬ q∣p^k := fun h => no (((Nat.prime_dvd_prime_iff_eq hh hp).mp (hh.dvd_of_dvd_pow h)) ▸ hq)
    simp only [hh.dvd_mul,f,false_or]
  rw [V,prod_insert no,rest]; cases k with
  | zero => simp [localW,free]; ring
  | succ k =>
    have h : p∣p^(k+1)*m.val := (dvd_pow_self p (by omega : k+1≠0)).trans (dvd_mul_right ..)
    simp only [h,if_pos,one_mul,Nat.cast_mul,Nat.cast_pow,localW,Nat.succ_ne_zero,if_false,div_eq_mul_inv,mul_inv,inv_pow]; ring

/-- Normalized Euler identity over the actual integers, not just a formal
product of local weights. Positive exponents of 2 are included without dividing by `V E 1`. -/
theorem euler_m (E : Finset ℕ) (pr : ∀ p∈E,p.Prime) :
    HasSum (fun m : Nat.factoredNumbers E => V E m / (m.val:ℝ)) 1 := by
  induction E using Finset.induction_on with
  | empty =>
    rw [Nat.factoredNumbers_empty]
    have eqn : (fun m : ({1}:Set ℕ) => V ∅ m / (m.val:ℝ)) = fun _ => 1 := by
      funext m; have h : m.val=1 := m.property; simp [V,h]
    rw [eqn]; simp
  | @insert p E no ih =>
    have hp := pr p (mem_insert_self ..)
    have hE (q) (hq : q∈E) := pr q (mem_insert_of_mem hq)
    have h1 := local_sum hp; have h2 := ih hE
    rw [← (Nat.equivProdNatFactoredNumbers hp no).hasSum_iff,Function.comp_def]
    simp only [Nat.equivProdNatFactoredNumbers_apply',split_V hp no hE]
    simpa only [mul_one] using h1.mul h2 (h1.summable.mul_of_nonneg h2.summable (local_pos hp)
      (fun m => div_nonneg (V_nonneg hE _) (Nat.cast_nonneg _)))

/-- Formula (13), as an equality of real numbers over all positive E-factored m. -/
theorem tsum_V_div (E : Finset ℕ) (pr : ∀ p∈E,p.Prime) :
    ∑' m : Nat.factoredNumbers E, V E m/(m.val:ℝ) = 1 := (euler_m E pr).tsum_eq

theorem euler_budget {E M : Finset ℕ} (pr : ∀ p∈E,p.Prime) (supp : ∀ m∈M,m∈Nat.factoredNumbers E) :
    ∑ m∈M, V E m/(m:ℝ) ≤ 1 := by
  rw [← sum_subtype_of_mem (fun m : ℕ => V E m/(m:ℝ)) supp]
  exact sum_le_hasSum _ (fun m _ => div_nonneg (V_nonneg pr _) (Nat.cast_nonneg _)) (euler_m E pr)

end
end Erdos970.Research.Affine128
