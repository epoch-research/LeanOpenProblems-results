import Submission.Proof.HamPartitionPoly

/-! Ordinary equal-weight finite-set sandwiches read from the weighted theorem.
The underlying label type itself need not be finite. -/
namespace HamPartition
open MvPolynomial
open scoped Classical
noncomputable section

/-- For a finite family of finite sets, an actual nonzero member of `S`
cuts each *strict* side to at most `floor(card/2)`. -/
theorem finite_sets_bisection {I G : Type*} [Fintype G] {d : ℕ} (x : I → V d) (s : G → Finset I)
    (S : Submodule ℝ (Poly d)) [FiniteDimensional ℝ S] (hs : Fintype.card G < Module.finrank ℝ S) :
    ∃ p ∈ S, p ≠ 0 ∧ ∀ j,
      ((s j).filter (fun i => 0 < eval (x i) p)).card ≤ (s j).card / 2 ∧
      ((s j).filter (fun i => eval (x i) p < 0)).card ≤ (s j).card / 2 := by
  let U := Finset.univ.biUnion s
  let w (j : G) (a : U) : ℝ := if a.val ∈ s j then 1 else 0
  have total (j : G) (g : I → ℝ) :
      (∑ a : U, if a.val ∈ s j then g a.val else 0) = ∑ i ∈ s j, g i := by
    rw [← Finset.sum_subtype U (fun _ => Iff.rfl) (fun i => if i ∈ s j then g i else 0), Finset.sum_ite_mem]
    rw [Finset.inter_eq_right.mpr (show s j ⊆ U from fun i hi => Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hi⟩)]
  obtain ⟨p,hp,hn,h⟩ := polynomial_bisection S (fun a : U => x a.val) w (fun j a => by simp [w]; split <;> norm_num) hs
  have count (j : G) (c : I → Prop)
      (hh : 2*(∑ a : U, if c a.val then w j a else 0) ≤ ∑ a : U, w j a) :
      ((s j).filter c).card ≤ (s j).card / 2 := by
    have e (a : U) : (if c a.val then w j a else 0) = (if a.val ∈ s j then (if c a.val then 1 else 0) else 0) := by
      by_cases h1 : c a.val <;> by_cases h2 : a.val ∈ s j <;> simp [w,h1,h2]
    simp only [e,w] at hh
    rw [total j (fun a => if c a then 1 else 0), total j (fun _ => 1), Finset.sum_boole] at hh
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hh
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    rw [Nat.mul_comm]; exact_mod_cast hh
  exact ⟨p,hp,hn,fun j => ⟨count j _ (h j).1,count j _ (h j).2⟩⟩

end
end HamPartition
