import Submission.Proof.Short127Mean
import Submission.Proof.Short127CRT

/-! # Masked pair correlations at any positive modulus, including one -/
namespace Erdos970.Research.Short127
open Finset ArithmeticFunction ClassSmooth126
open scoped Classical ComplexConjugate
noncomputable section

/-- The reduction kernel counts actual lifts, and is at most `D/s`. -/
private theorem lifts {s D : ℕ} [NeZero s] [NeZero D] (dv : s ∣ D) :
    let f := ZMod.unitsMap dv
    let M := Fintype.card f.ker
    M ≤ D/s ∧ ∀ g : (ZMod s)ˣ → ℂ, (∑ u : (ZMod D)ˣ, g (f u)) = (M:ℂ)*∑ v, g v := by
  let f := ZMod.unitsMap dv
  let M := Fintype.card f.ker
  have fiber (v : (ZMod s)ˣ) : (univ.filter fun u => f u=v).card = M := by
    rw [← Fintype.card_subtype]; apply Fintype.card_congr; exact MonoidHom.fiberEquivKerOfSurjective (ZMod.unitsMap_surjective dv) v
  have val (u : (ZMod D)ˣ) : (f u : ZMod s) = ((u:ZMod D).val:ZMod s) :=
    (ZMod.unitsMap_val dv u).trans (ZMod.natCast_val _).symm
  change M ≤ _ ∧ ∀ g : (ZMod s)ˣ → ℂ, (∑ u, g (f u)) = (M:ℂ)*∑ v, g v
  constructor
  · rw [← fiber 1]
    calc _ ≤ ((range D).filter (· ≡ 1 [MOD s])).card := by
            apply card_le_card_of_injOn (fun u : (ZMod D)ˣ => (u:ZMod D).val)
            · intro u hu; refine mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _), (ZMod.natCast_eq_natCast_iff ..).mp ?_⟩
              rw [← val,(mem_filter.mp hu).2]; simp
            · intro a _ b _ e; exact Units.ext (by simpa using congrArg ((↑) : ℕ → ZMod D) e)
         _ = D/s := by rw [← Nat.count_eq_card_filter_range,Nat.count_modEq_card D (NeZero.pos s),Nat.mod_eq_zero_of_dvd dv]; simp
  · intro g; rw [← sum_fiberwise' univ f g,mul_sum]; apply sum_congr rfl; intro v _; simp only [sum_const,nsmul_eq_mul,fiber]

/-- Precise lifted complete sum at a frequency `a=g*b`, `D=g*s`, `b` a unit
at `s`. This is the Ramanujan sum, not the absolute-value sum on a sparse cohort. -/
theorem reduced_sum {D g s b : ℕ} [NeZero D] [NeZero s] (eqn : D=g*s) (cp : b.Coprime s) :
    let dv : s ∣ D := eqn ▸ dvd_mul_left ..
    (∑ u : (ZMod D)ˣ, ZMod.stdAddChar (((g*b:ℕ):ZMod D)*(u:ZMod D))) =
      (Fintype.card (ZMod.unitsMap dv).ker:ℂ) * (moebius s:ℂ) := by
  have dv : s ∣ D := eqn ▸ dvd_mul_left ..
  have gp : 0<g := Nat.pos_of_dvd_of_pos (eqn ▸ dvd_mul_right ..) (NeZero.pos D)
  let f := ZMod.unitsMap dv
  have e (u : (ZMod D)ˣ) : ZMod.stdAddChar (((g*b:ℕ):ZMod D)*(u:ZMod D)) = ZMod.stdAddChar ((b:ZMod s)*(f u:ZMod s)) := by
    rw [show (f u:ZMod s)=((u:ZMod D).val:ZMod s) from (ZMod.unitsMap_val dv u).trans (ZMod.natCast_val _).symm]
    generalize ht : (u:ZMod D).val = t
    have hu : (u:ZMod D)=(t:ZMod D) := ht ▸ (ZMod.natCast_zmod_val _).symm
    rw [hu,← Nat.cast_mul,← Nat.cast_mul]; have ch (n : ℕ) [NeZero n] (a : ℕ) : ZMod.stdAddChar (a:ZMod n) = wave ((a:ℝ)/n) := by simpa using char_int (s:=n) (a:ℤ)
    rw [ch,ch]; congr 1; rw [eqn]; push_cast; field_simp
  simp_rw [e]; apply ((lifts dv).2 (fun v => ZMod.stdAddChar ((b:ZMod s)*(v:ZMod s)))).trans; congr 1
  rw [← primitive_mean_sum]; exact Equiv.sum_comp (Equiv.mulLeft (ZMod.unitOfCoprime b cp)) (fun u => ZMod.stdAddChar (u:ZMod s))

def periodMean {D : ℕ} [NeZero D] (a : ZMod D) : ℂ := (∑ x : ZMod D, maskChar a x)/D

def order (D a : ℕ) := D/D.gcd a

theorem periodMean_mul_unit {D : ℕ} [NeZero D] (a : ZMod D) (u : (ZMod D)ˣ) :
    periodMean (a*(u:ZMod D)) = periodMean a := by
  have iden (b : ZMod D) : periodMean b = (∑ v : (ZMod D)ˣ, ZMod.stdAddChar (b*(v:ZMod D)))/D := by
    unfold periodMean maskChar; rw [masked_sum]; congr 1; simp only [ZMod.inv_coe_unit]
    exact Equiv.sum_comp (Equiv.inv _) (fun v : (ZMod D)ˣ => ZMod.stdAddChar (b*(v:ZMod D)))
  rw [iden,iden]; congr 1; simp only [mul_assoc]; exact
    Equiv.sum_comp (Equiv.mulLeft u) (fun v : (ZMod D)ˣ => ZMod.stdAddChar (a*(v:ZMod D)))

theorem mean_bound {D a : ℕ} [NeZero D] : ‖periodMean (a:ZMod D)‖ ≤ 1/(order D a:ℝ) := by
  let g := D.gcd a; let s := order D a; let b := a/g
  have gp : 0<g := Nat.gcd_pos_of_pos_left _ (NeZero.pos D)
  have ds : D=g*s := (Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)).symm
  have ab : a=g*b := (Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)).symm
  have sp : 0<s := Nat.div_gcd_pos_of_pos_left _ (NeZero.pos D)
  let : NeZero s := ⟨sp.ne'⟩
  have dv : s ∣ D := ds ▸ dvd_mul_left ..
  have de : (D:ℝ)=g*s := by exact_mod_cast ds
  have c := reduced_sum (b:=b) ds (Nat.coprime_div_gcd_div_gcd gp).symm
  have inner : (∑ x : ZMod D, maskChar (a:ZMod D) x) = (Fintype.card (ZMod.unitsMap dv).ker:ℂ)*(moebius s:ℂ) := by
    unfold maskChar; rw [masked_sum,ab]; simp only [ZMod.inv_coe_unit]; exact (Equiv.sum_comp (Equiv.inv _) (fun v : (ZMod D)ˣ => ZMod.stdAddChar (((g*b:ℕ):ZMod D)*(v:ZMod D)))).trans c
  have M := (lifts dv).1
  have mg : Fintype.card (ZMod.unitsMap dv).ker ≤ g := M.trans_eq (by rw [ds,Nat.mul_div_cancel _ sp])
  unfold periodMean; rw [inner,norm_div,norm_mul,Complex.norm_natCast,Complex.norm_natCast,div_le_div_iff₀ (Nat.cast_pos.mpr (NeZero.pos D)) (Nat.cast_pos.mpr sp)]
  have mm : ‖(moebius s:ℂ)‖ ≤ 1 := by rcases moebius_eq_or s with e|e|e <;> simp [e]
  change _ * (s:ℝ) ≤ 1*D; rw [one_mul,de]; gcongr; exact (mul_le_of_le_one_right (Nat.cast_nonneg _) mm).trans (Nat.cast_le.mpr mg)

/-- Use the natural distance, so both triangular halves and the diagonal use
one modulus. Difference of modular inverses introduces only a *unit* factor. -/
theorem pair_mean {D k j : ℕ} [NeZero D] (c : ZMod D) (hc : IsUnit c) (ck : k.Coprime D) (cj : j.Coprime D) :
    ‖periodMean (c*(k:ZMod D)⁻¹-c*(j:ZMod D)⁻¹)‖ ≤ 1/(order D (k.dist j):ℝ) := by
  let u := ZMod.unitOfCoprime k ck; let v := ZMod.unitOfCoprime j cj
  have repr : c*(k:ZMod D)⁻¹-c*(j:ZMod D)⁻¹ = ((j:ZMod D)-(k:ZMod D))*(hc.unit*u⁻¹*v⁻¹ : (ZMod D)ˣ) := by
    change c*(u:ZMod D)⁻¹-c*(v:ZMod D)⁻¹ = ((v:ZMod D)-(u:ZMod D))*_
    simp only [Units.val_mul,IsUnit.unit_spec,← ZMod.inv_coe_unit];
    linear_combination -c*(u:ZMod D)⁻¹*((v:ZMod D).mul_inv_of_unit v.isUnit) + c*(v:ZMod D)⁻¹*((u:ZMod D).mul_inv_of_unit u.isUnit)
  rw [repr,periodMean_mul_unit]; rcases le_total k j with le|le
  · rw [Nat.dist_eq_sub_of_le le,← Nat.cast_sub le]; exact mean_bound
  · have he : (j:ZMod D)-k = ((k-j:ℕ):ZMod D)*(-1:(ZMod D)ˣ) := by rw [Nat.cast_sub le]; simp
    rw [he,periodMean_mul_unit,Nat.dist_eq_sub_of_le_right le]; exact mean_bound

end
end Erdos970.Research.Short127
