import Submission.Proof.Work.QuadricCore

/-! .                                                                 

                                                                                      
                                                                                         
                                                                                 

                                                                                        
                                                                                           
                                                                                      
-/

noncomputable section

namespace Erdos1083.WittGrade

open QuadricCore LinearMap Module QuadraticMap

section Algebra

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
variable {B : LinearMap.BilinForm K V}

/-- .                                                                             
                                                        -/
theorem exists_anisotropic_normal (H : Pair B) (hs : B.IsSymm) (hnd : B.Nondegenerate)
    (hd : 3 ≤ finrank K V) : ∃ z : V, B H.e z = 0 ∧ B H.f z = 0 ∧ B z z ≠ 0 := by
  let N := (B H.e).ker ⊓ (B H.f).ker
  by_contra! h
  have hnull : TotallyNull B N := totallyNull_of_nulls hs (fun x hx => h x hx.1 hx.2)
  have hbot : N = ⊥ := by
    apply N.eq_bot_iff.mpr
    intro x hx
    apply hnd.1 x
    intro y
    have hxy := hnull x hx (H.normal y) ⟨H.e_normal y, H.f_normal hs y⟩
    have he : B x H.e = 0 := (hs.eq ..).trans hx.1
    have hf : B x H.f = 0 := (hs.eq ..).trans hx.2
    simpa [Pair.normal, he, hf] using hxy
  have hinj : Function.Injective ((B H.e).prod (B H.f)) :=
    LinearMap.ker_eq_bot.mp ((LinearMap.ker_prod ..).trans hbot)
  have hdim := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_prod, Module.finrank_self] at hdim
  omega

open Polynomial in
/-- .                                                                            
                                                                                  
                             -/
theorem exists_good_covectors (G : Good B) (hs : B.IsSymm) {ι : Type*} [Finite ι]
    (L : ι → Dual K V) (hL : ∀ i, L i ≠ 0) : ∃ G' : Good B, ∀ i, L i G'.e ≠ 0 := by
  classical
  let := Fintype.ofFinite ι
  let J : Option ι → Dual K V := Option.elim' (B G.e) L
  have hJ : ∀ j, J j ≠ 0 := by
    rintro (_ | i)
    · intro h
      have := DFunLike.congr_fun h G.f
      change B G.e G.f = 0 at this
      simp [G.ef] at this
    · exact hL i
  obtain ⟨r, hr⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (fun j => (J j).ker) (fun j h => hJ j (LinearMap.ker_eq_top.mp h))
  have her : B G.e r ≠ 0 := hr none
  have hLr (i : ι) : L i r ≠ 0 := hr (some i)
  let P (i : ι) : K[X] :=
    C (B G.z G.z * L i G.e) * X^2 +
      C (2 * B r G.z * L i G.e - 2 * B G.e r * L i G.z) * X +
      C (B r r * L i G.e - 2 * B G.e r * L i r)
  have heval (i : ι) (t : K) : (P i).eval t = L i (ray B G.e (r + t • G.z)) := by
    simp only [P, eval_add, eval_mul, eval_C, eval_pow, eval_X]
    simp only [ray, map_sub, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, G.ez, hs.eq G.z r]
    ring
  have hnz (i : ι) : P i ≠ 0 := by
    intro h
    by_cases he : L i G.e = 0
    · have h₀ := congrArg (fun p : K[X] => p.eval 0) h
      simp [P, he, her, hLr i] at h₀
    · have h₂ := congrArg (fun p : K[X] => p.coeff 2) h
      simp only [P, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C, coeff_zero] at h₂
      simp [G.zz, he] at h₂
  have hprod : (∏ i, P i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hnz i
  obtain ⟨t, ht⟩ : ∃ t : K, (∏ i, P i).eval t ≠ 0 := by
    by_contra! h
    exact hprod (Polynomial.funext fun t => (h t).trans eval_zero.symm)
  rw [eval_prod, Finset.prod_ne_zero_iff] at ht
  let w := ray B G.e (r + t • G.z)
  have hwe : B w G.e ≠ 0 := by
    rw [hs.eq w G.e, ray_pair G.ee]
    simp [G.ez, her]
  let H : Pair B := ⟨w, (B w G.e)⁻¹ • G.e, ray_null hs G.ee _, by simp [G.ee], by simp [hwe]⟩
  have hfz : B H.f G.z = 0 := by simp [H, G.ez]
  refine ⟨⟨H, H.normal G.z, H.e_normal _, H.f_normal hs _, ?_⟩, ?_⟩
  · simpa only [H.norm_normal hs, hfz, mul_zero, sub_zero] using G.zz
  · intro i
    exact (heval i t) ▸ ht i (Finset.mem_univ i)

end Algebra

section Real

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

private theorem exists_positive (Q : QuadraticForm ℝ V) (hp : 1 ≤ sigPos Q) : ∃ a, 0 < Q a := by
  by_contra! h
  have hdim := QuadraticForm.sigPos_add_finrank_le_of_nonpos (Q := Q) (V := ⊤) (fun x _ => h x)
  rw [finrank_top] at hdim
  omega

/-- .                                                                                   
                                                                                   -/
theorem pair_of_signature (Q : QuadraticForm ℝ V) (hp : 1 ≤ sigPos Q) (hn : 1 ≤ sigNeg Q) :
    Nonempty (Pair (associated Q)) := by
  let B : LinearMap.BilinForm ℝ V := associated Q
  have hs : B.IsSymm := ⟨QuadraticMap.associated_isSymm ℝ Q⟩
  obtain ⟨a, ha⟩ := exists_positive Q hp
  obtain ⟨b, hb⟩ := exists_positive (-Q) (by simpa using hn)
  have hpos : 0 < B a a := (associated_eq_self_apply ℝ Q a).symm ▸ ha
  have hneg : B b b < 0 := by simpa [B, associated_eq_self_apply] using hb
  have hd : 0 ≤ discrim (B a a) (2 * B a b) (B b b) := by
    unfold discrim
    exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg.le).trans
      (sq_nonneg _))
  obtain ⟨t, ht⟩ := exists_quadratic_eq_zero hpos.ne' ⟨_, (Real.mul_self_sqrt hd).symm⟩
  let v := t • a + b
  have hv : B v v = 0 := by
    simp only [v, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hs.eq b a]
    linear_combination ht
  have hva : B v a ≠ 0 := by
    intro h
    have hta : t * B a a + B a b = 0 := by simpa [v, hs.eq b a] using h
    have heq : B b b = B a a * (t * t) := by linear_combination ht - 2 * t * hta
    exact hneg.not_ge (heq ▸ mul_nonneg hpos.le (mul_self_nonneg t))
  apply (nulls_eq_radical_or_pair B hs).resolve_left
  intro hc
  have hk : v ∈ (B.ker : Set V) := hc ▸ (show v ∈ cone B from hv)
  exact hva (DFunLike.congr_fun (LinearMap.mem_ker.mp hk) a)

variable {B : LinearMap.BilinForm ℝ V} {ι : Type*} [Finite ι]

/-- .                                                                                  
                                                                                -/
theorem exists_good (Q : QuadraticForm ℝ V) (hB : B = associated Q) (hnd : B.Nondegenerate)
    (hp : 1 ≤ sigPos Q) (hn : 1 ≤ sigNeg Q) (hd : 3 ≤ finrank ℝ V)
    (x : ι → V) (hx : ∀ i, x i ≠ 0) : ∃ G : Good B, ∀ i, B G.e (x i) ≠ 0 := by
  have hs : B.IsSymm := hB ▸ ⟨QuadraticMap.associated_isSymm ℝ Q⟩
  obtain ⟨H⟩ : Nonempty (Pair B) := hB ▸ pair_of_signature Q hp hn
  obtain ⟨z, hez, hfz, hzz⟩ := exists_anisotropic_normal H hs hnd hd
  let G : Good B := ⟨H, z, hez, hfz, hzz⟩
  obtain ⟨G', hG'⟩ := exists_good_covectors G hs (fun i => B (x i))
    (fun i h => hx i (LinearMap.separatingLeft_iff_linear_nontrivial.mp hnd.1 (x i) h))
  exact ⟨G', fun i => (hs.eq (x i) G'.e) ▸ hG' i⟩

/-- .                                                                                
                                                                                            -/
theorem exists_pair (Q : QuadraticForm ℝ V) (hB : B = associated Q) (hnd : B.Nondegenerate)
    (hp : 1 ≤ sigPos Q) (hn : 1 ≤ sigNeg Q) (hd : 3 ≤ finrank ℝ V)
    (x : ι → V) (hx : ∀ i, x i ≠ 0) : ∃ H : Pair B, ∀ i, B H.e (x i) ≠ 0 := by
  obtain ⟨G, hG⟩ := exists_good Q hB hnd hp hn hd x hx
  exact ⟨G.toPair, hG⟩

/-- .                                                                               
                                               -/
theorem exists_good_of_full_signature (Q : QuadraticForm ℝ V)
    (hfull : sigPos Q + sigNeg Q = finrank ℝ V) (hp : 1 ≤ sigPos Q) (hn : 1 ≤ sigNeg Q)
    (hd : 3 ≤ finrank ℝ V) (x : ι → V) (hx : ∀ i, x i ≠ 0) :
    ∃ G : Good (associated Q), ∀ i, associated Q G.e (x i) ≠ 0 := by
  have hdim := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := Q)
  have hrad : finrank ℝ Q.radical = 0 := by omega
  apply exists_good Q rfl _ hp hn hd x hx
  exact nondegenerate_associated_iff.mpr (nondegenerate_iff_radical_eq_bot.mpr
    (Submodule.finrank_eq_zero.mp hrad))

end Real

end Erdos1083.WittGrade
