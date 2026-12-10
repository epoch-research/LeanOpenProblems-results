import Submission.Proof.MixedMinorHeightLaw
import Submission.Proof.MixedMinorUltra

/-! # The relatively algebraically closed subfield of height `O(M)`

Neither `M` nor the heights of the rectangles have to be positive.
-/
namespace MixedMinor.Ultra
noncomputable section
open Filter
variable {F : ℕ → Type*} [∀ n, Field (F n)] (h : ∀ n, HeightLaw (F n)) (M : ℕ → ℕ)

def Small (x : Seq F) := ∃ C : ℕ, ∀ᶠ n in U, (h n).H (x n) ≤ C * M n

private theorem small_op (op : ∀ n, F n → F n → F n)
    (ho : ∀ n x y, (h n).H (op n x y) ≤ (h n).H x + (h n).H y) {x y : Seq F}
    (hx : Small h M x) (hy : Small h M y) : Small h M (fun n ↦ op n (x n) (y n)) := by
  obtain ⟨a,ha⟩ := hx; obtain ⟨b,hb⟩ := hy; refine ⟨a+b,?_⟩
  filter_upwards [ha,hb] with n hn hn'
  rw [add_mul]; exact (ho n ..).trans (add_le_add hn hn')

def bounded : Subfield (Limit F) where
  carrier := {z | ∃ x : Seq F, Small h M x ∧ val F x = z}
  zero_mem' := ⟨0,⟨0,Eventually.of_forall fun n ↦ by change (h n).H 0 ≤ _; simp [(h n).zero]⟩,map_zero _⟩
  one_mem' := ⟨1,⟨0,Eventually.of_forall fun n ↦ by change (h n).H 1 ≤ _; simp [(h n).one]⟩,map_one _⟩
  add_mem' := by
    rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨x+y,small_op h M (fun _ ↦ (·+·)) (fun n ↦ (h n).add) hx hy,map_add ..⟩
  mul_mem' := by
    rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨x*y,small_op h M (fun _ ↦ (·*·)) (fun n ↦ (h n).mul) hx hy,map_mul ..⟩
  neg_mem' := by
    rintro _ ⟨x,⟨C,hC⟩,rfl⟩
    exact ⟨-x,⟨C,hC.mono fun n hn ↦ (h n).neg (x n) ▸ hn⟩,map_neg ..⟩
  inv_mem' := by
    rintro _ ⟨x,⟨C,hC⟩,rfl⟩
    exact ⟨x⁻¹,⟨C,hC.mono fun n hn ↦ (h n).inv (x n) ▸ hn⟩,val_inv ..⟩

theorem mem_bounded (x : Seq F) : val F x ∈ bounded h M ↔ Small h M x := by
  constructor
  · rintro ⟨y,⟨C,hC⟩,hy⟩; refine ⟨C,?_⟩
    filter_upwards [hC,(eq_iff F _ _).mp hy] with n hn he; simpa only [← he] using hn
  · exact fun hx ↦ ⟨x,hx,rfl⟩

/-- Finite monic equations transfer along the quotient, including all of
 their lower coefficients and their simultaneous bounds. -/
theorem small_of_algebraic (x : Seq F) (hx : IsAlgebraic (bounded h M) (val F x)) : Small h M x := by
  classical
  obtain ⟨p,hmon,he⟩ := isAlgebraic_iff_isIntegral.mp hx
  let d := p.natDegree
  let c (j : Fin d) : bounded h M := -p.coeff j.val
  have heq : val F x ^ d = ∑ j : Fin d, (c j : Limit F) * val F x ^ j.val := by
    change Polynomial.aeval (val F x) p = 0 at he
    rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, hmon.coeff_natDegree,one_smul] at he
    rw [← Fin.sum_univ_eq_sum_range] at he
    change (val F x)^p.natDegree = ∑ j : Fin p.natDegree, ((-p.coeff j.val : bounded h M) : Limit F) * _
    simp only [NegMemClass.coe_neg,neg_mul,Finset.sum_neg_distrib]
    simpa only [Algebra.smul_def,Subfield.algebraMap_ofSubfield,Subfield.subtype_apply] using eq_neg_of_add_eq_zero_right he
  have reps (j : Fin d) : ∃ (y : Seq F) (C : ℕ), (∀ᶠ n in U, (h n).H (y n) ≤ C*M n) ∧ val F y = c j := by
    obtain ⟨y,⟨C,hC⟩,hy⟩ := (c j).property; exact ⟨y,C,hC,hy⟩
  choose y C hC hy using reps
  have he' : val F (x^d) = val F (∑ j : Fin d, y j * x^j.val) := by simpa only [map_sum,map_mul,map_pow,hy] using heq
  refine ⟨∑ j, C j,?_⟩
  filter_upwards [(eq_iff F _ _).mp he',eventually_all.mpr hC] with n hn hb
  rw [Finset.sum_apply] at hn
  refine ((h n).root (x n) (fun j ↦ y j n) hn).trans ?_
  rw [Finset.sum_mul]; exact Finset.sum_le_sum fun j _ ↦ hb j

end
end MixedMinor.Ultra
