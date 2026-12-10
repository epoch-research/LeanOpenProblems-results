import FormalConjecturesUtil

/-! .                                                                  

                                                                              
                                                                                  
                                                                             
                                                                               
                                                                   
-/

namespace Erdos1083.ClosedNegative22
open Set
variable {V ι : Type*} [AddCommGroup V] [Module ℝ V]

private theorem seg_cont (Q : QuadraticForm ℝ V) (a b : V) :
    Continuous (fun t : ℝ => Q ((1-t) • a + t • b)) := by
  simp only [QuadraticMap.map_add, QuadraticMap.map_smul, ← QuadraticMap.polarBilin_apply_apply,
    map_smul, LinearMap.smul_apply, smul_eq_mul]
  fun_prop

/-- .                                                                                   -/
theorem nonpos_of_no_null (Q : QuadraticForm ℝ V) (h : V →ₗ[ℝ] ℝ) (L : ι → V →ₗ[ℝ] ℝ)
    {a : V} (ha : h a=1) (hLa : ∀ i, 0<L i a) (hQa : Q a<0)
    (hn : ¬ ∃ p, h p=1 ∧ (∀ i, 0<L i p) ∧ Q p=0) :
    ∀ b, 0≤h b → (∀ i, 0≤L i b) → Q b≤0 := by
  intro b hb hLb
  by_contra! hp
  let f (t : ℝ) := (1-t) • a + t • b
  have h0 : 0 ∈ Ioo (Q (f 0)) (Q (f 1)) := by simpa [f] using And.intro hQa hp
  obtain ⟨t,ht,htQ⟩ := intermediate_value_Ioo (zero_le_one' ℝ) (seg_cont Q a b).continuousOn h0
  have hlt : 0 < 1-t := sub_pos.mpr ht.2
  have pos (g : V →ₗ[ℝ] ℝ) (hx : 0<g a) (hy : 0≤g b) : 0<g (f t) := by
    dsimp only [f]; rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    exact add_pos_of_pos_of_nonneg (mul_pos hlt hx) (mul_nonneg ht.1.le hy)
  have h1 : 0<h (f t) := pos h (by rw [ha]; norm_num) hb
  apply hn
  refine ⟨(h (f t))⁻¹ • (f t), ?_, ?_, ?_⟩
  · rw [map_smul,smul_eq_mul,inv_mul_cancel₀ h1.ne']
  · intro i; rw [map_smul,smul_eq_mul]; exact mul_pos (inv_pos.mpr h1) (pos (L i) (hLa i) (hLb i))
  · change Q (f t) = 0 at htQ
    rw [QuadraticMap.map_smul, htQ, smul_zero]

end Erdos1083.ClosedNegative22
