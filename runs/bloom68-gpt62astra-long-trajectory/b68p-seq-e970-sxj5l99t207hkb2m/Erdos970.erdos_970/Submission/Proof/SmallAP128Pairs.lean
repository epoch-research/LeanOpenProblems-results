import Submission.Proof.SmallAP128Projection

/-! Exact multiplicative-character projection and uniform error for two independent
ordinary prime-factor bands. The class tested is the class of the product, so
there is ONE orthogonality sum, not a double sum of classwise errors. -/
namespace Erdos970.Research.SmallAP128
open Real Finset DirichletCharacter
open scoped Classical
noncomputable section

def pairMass {q : ℕ} (a : ZMod q) (S T : Finset ℕ) : ℝ :=
  ∑ p∈S, ∑ t∈T, if (p:ZMod q)*(t:ZMod q)=a then logWeight p * logWeight t else 0

theorem pair_projection {q : ℕ} [NeZero q] (S T : Finset ℕ) {a : ZMod q} (ha : IsUnit a) :
    (q.totient:ℂ)*(pairMass a S T:ℂ) = ∑ χ : DirichletCharacter ℂ q,χ a⁻¹*transform χ S*transform χ T := by
  let f := fun χ : DirichletCharacter ℂ q => χ a⁻¹*transform χ S*transform χ T
  change _=∑ χ,f χ
  simp only [f,transform,Complex.real_smul,mul_sum,sum_mul]; rw [sum_comm]
  simp only [pairMass,Complex.ofReal_sum,mul_sum]
  rw [Finset.sum_comm (s:=S) (t:=T)]
  refine sum_congr rfl fun t _ => ?_; rw [sum_comm]; refine sum_congr rfl fun p _ => ?_
  have tform (χ : DirichletCharacter ℂ q) : χ a⁻¹*((logWeight p:ℂ)*χ p)*((logWeight t:ℂ)*χ t) = ((logWeight p*logWeight t:ℝ):ℂ)*(χ a⁻¹*χ ((p:ZMod q)*t)) := by push_cast; rw [map_mul]; ring
  simp_rw [tform,←mul_sum,sum_char_inv_mul_char_eq ℂ ha]; by_cases h : (p:ZMod q)*(t:ZMod q)=a
  · simp [h,mul_comm]
  · simp [h,Ne.symm h]

/-- Weighted census of actual ordered pairs in a single product class. For two
fixed positive-width exponent bands the principal mass has size `(log N)^2`.
The ordinary-mode relative bill is small up to `q=(log N)^(2-η)`. -/
theorem AP_pair_window {Q q l u j k : ℕ} [NeZero q] (sz : q≤Q) (ql : q≤l) (qj : q≤j) (lu : l≤u) (jk : j≤k) {a : ZMod q} (ha : IsUnit a) :
    let S := primeBand l u; let T := primeBand j k
    ‖(q.totient:ℂ)*(pairMass a S T:ℂ)-((mass S*mass T:ℝ):ℂ) -
      ∑ χ∈weakChars Q q, χ a⁻¹*transform χ S*transform χ T‖ ≤ q.totient*(2*windowBill Q)^2 := by
  let S := primeBand l u; let T := primeBand j k
  let f := fun χ : DirichletCharacter ℂ q => χ a⁻¹*transform χ S*transform χ T
  have eqn : (q.totient:ℂ)*(pairMass a S T:ℂ)=∑ χ,f χ := pair_projection S T ha
  have au : IsUnit a⁻¹ := isUnit_of_dvd_one ⟨a,(ZMod.inv_mul_of_unit a ha).symm⟩
  have fp : f 1=((mass S*mass T:ℝ):ℂ) := by simp [f,MulChar.one_apply au,principal_transform S (fun _ hp => primeBand_units ql hp),principal_transform T (fun _ hp => primeBand_units qj hp)]
  dsimp only; rw [eqn,←fp]; apply project_rest (Q:=Q) f (sq_nonneg _)
  intro χ nt ne; change ‖_ * transform χ T‖≤_; simp only [norm_mul,sq]
  exact mul_le_mul ((mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans (band_transform_cap sz lu χ nt ne)) (band_transform_cap sz jk χ nt ne) (norm_nonneg _) (by dsimp [windowBill,windowScale]; positivity [powerCost_nonneg])

end
end Erdos970.Research.SmallAP128
