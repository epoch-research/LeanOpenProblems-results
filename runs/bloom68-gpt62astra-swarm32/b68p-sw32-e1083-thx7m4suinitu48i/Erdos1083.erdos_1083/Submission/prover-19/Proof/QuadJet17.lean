import Submission.Proof.FlatDivisor17
import Submission.Proof.QuadSec17

/-! .                                                          

                                                                         
                                                                           
                                                                        
                                                                             
                                                                 
-/
noncomputable section
namespace Erdos1083.QuadJet17
open Module LinearMap Submodule MvPolynomial FlatDivisor QuadSec17
open scoped Polynomial
variable {K σ : Type*} [Field K]
section Jets
variable [Fintype σ] [Infinite K] [NeZero (2 : K)]

/-- .                                                                          
                                       -/
theorem exists_jet (B : LinearMap.BilinForm K (σ → K)) (hs : B.IsSymm) (L : Submodule K (σ → K))
    (hC : SectionCondition (B.restrict L)) (p : MvPolynomial σ K)
    (hvan : ∀ y ∈ L, B y y = 0 → eval y p = 0) (x : σ → K) (hx : x ∈ L) (hxx : B x x = 0) :
    ∃ c : K, (∀ v ∈ L, grad p x v = 2 * B x v * c) ∧ ∀ v ∈ L, B x v = 0 →
      (along x v p).coeff 2 = B v v * c := by
  let E := (Module.finBasis K L).equivFun
  let A := L.subtype.comp E.symm.toLinearMap
  let Q := (B.restrict L).compl₁₂ E.symm.toLinearMap E.symm.toLinearMap
  have hxs (w : L) : A (E w) = w.val := congrArg Subtype.val (E.symm_apply_apply w)
  have hQ : SectionCondition Q := hC.comap_equiv E.symm
  have hqa (w z) : Q w z = B (A w) (A z) := rfl
  obtain ⟨j, hj⟩ := (hQ.dvd_iff ⟨fun w z ↦ hs.eq (A w) (A z)⟩ (pull A p)).mpr (fun w hw ↦ by
    rw [eval_pull]; exact hvan _ (E.symm w).property hw)
  let a := E ⟨x,hx⟩
  have heq (v : L) : along x v.val p =
      (Polynomial.C (2 * B x v.val) * Polynomial.X + Polynomial.C (B v.val v.val) * Polynomial.X^2) *
        along a (E v) j := Polynomial.funext fun t ↦ by
    have h := congrArg (eval (a + t • E v)) hj
    simp only [a, eval_pull, map_mul, eval_quadPoly, hqa, map_add, map_smul, hxs,
      LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hxx, hs.eq v.val x] at h
    rw [eval_along, h]
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_pow, eval_along, a]; ring
  refine ⟨eval a j, fun v hv ↦ ?_, fun v hv h ↦ ?_⟩
  · rw [← derivative_along, heq ⟨v,hv⟩]
    simp [Polynomial.derivative_mul, eval_along]
  · rw [heq ⟨v,hv⟩, h]
    simp only [mul_zero, Polynomial.C_0, zero_mul, zero_add, mul_assoc, Polynomial.coeff_C_mul]
    rw [show 2 = 0 + 2 by decide, Polynomial.coeff_X_pow_mul, Polynomial.coeff_zero_eq_eval_zero,
      eval_along, zero_smul, add_zero]

end Jets

section Geometry
variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- .                                                                          
                                                                    -/
theorem finrank_inf_ker_add_one (L : Submodule K V) (l : Dual K V) :
    finrank K L ≤ finrank K (L ⊓ l.ker : Submodule K V) + 1 := by
  let p := l.domRestrict L
  have he : p.ker = (L ⊓ l.ker).submoduleOf L := by ext x; change l x.val = 0 ↔ x.val ∈ L ∧ l x.val = 0; simp
  have hd := p.finrank_range_add_finrank_ker
  rw [he, (Submodule.submoduleOfEquivOfLe (inf_le_left : L ⊓ l.ker ≤ L)).finrank_eq] at hd
  have := Submodule.finrank_le p.range
  rw [finrank_self] at this
  omega

/-- .                                                                      
                                                              -/
theorem cross_rank {m : ℕ} (U V' T : Submodule K V) (l : Dual K V) (hu : finrank K U = m)
    (hv : finrank K V' = m) (ht : finrank K T ≤ m)
    (hut : U ⊓ l.ker ≤ T) (hvt : V' ⊓ l.ker ≤ T) :
    m-2 ≤ finrank K (U ⊓ V' : Submodule K V) := by
  have hd := finrank_sup_add_finrank_inf_eq (U ⊓ l.ker) (V' ⊓ l.ker)
  have hsmall := (Submodule.finrank_mono (sup_le hut hvt)).trans ht
  have hh := Submodule.finrank_mono (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left) :
    (U ⊓ l.ker) ⊓ (V' ⊓ l.ker) ≤ U ⊓ V')
  have h₁ := finrank_inf_ker_add_one U l
  have h₂ := finrank_inf_ker_add_one V' l
  omega

end Geometry
section Classes
variable {ι : Type*} [Fintype σ] [Infinite K] [NeZero (2 : K)]

/-- .                                                                        
                                                                             
                                                                              
                                                                               
            -/
theorem exists_classes (B : LinearMap.BilinForm K (σ → K)) (hs : B.IsSymm)
    (S : Set (MvPolynomial σ K)) (x : σ → K) (hxx : B x x = 0) (L : ι → Submodule K (σ → K))
    (hC : ∀ i, SectionCondition (B.restrict (L i))) (hx : ∀ i, x ∈ L i)
    (hvan : ∀ i, ∀ y ∈ L i, B y y = 0 → ∀ p ∈ S, eval y p = 0)
    {m : ℕ} (hd : ∀ i, finrank K (L i) = m) (ht : finrank K (tangent S x) ≤ m) :
    ∃ c : ι → (S → K),
      (∀ a, ∃ W : Submodule K (σ → K), finrank K W ≤ m+1 ∧ ∀ i, c i = a → L i ≤ W) ∧
      ∀ i j, c i ≠ c j → m-2 ≤ finrank K (L i ⊓ L j : Submodule K (σ → K)) ∧
        ∀ v ∈ L i ⊓ L j, B v v = 0 := by
  classical
  choose c h₁ h₂ using fun (i : ι) (p : S) ↦ exists_jet B hs (L i) (hC i) p.val
    (fun y hy hyy ↦ hvan i y hy hyy p.val p.property) x (hx i) hxx
  let g := LinearMap.pi fun p : S ↦ grad p.val x
  have hker : g.ker = tangent S x := LinearMap.ker_pi _
  have hH i : L i ⊓ (B x).ker ≤ tangent S x := by
    intro v hv
    rw [← hker, LinearMap.mem_ker]; funext p
    simp [g, h₁ _ _ _ hv.1, (show B x v = 0 from hv.2)]
  refine ⟨c, fun a ↦ ?_, fun i j hij ↦ ⟨cross_rank (L i) (L j) _ (B x) (hd i) (hd j) ht (hH i) (hH j),?_⟩⟩
  · let W := (g - (B x).smulRight ((2:K) • a)).ker
    refine ⟨W, (finrank_inf_ker_add_one W (B x)).trans (Nat.add_le_add_right ((finrank_mono ?_).trans ht) 1), ?_⟩
    · intro v hv
      rw [← hker, LinearMap.mem_ker]
      have h : g v - B x v • (2:K) • a = 0 := hv.1
      simpa [show B x v = 0 from hv.2] using h
    · rintro i rfl v hv
      change g v - B x v • (2:K) • c i = 0
      apply sub_eq_zero.mpr; funext p
      change grad p.val x v = B x v * (2 * c i p)
      rw [h₁ i p v hv]; ring
  · intro v hv
    have hz : B x v = 0 := by
      by_contra h
      apply hij; funext p
      exact mul_left_cancel₀ (mul_ne_zero (NeZero.ne 2) h)
        ((h₁ i p v hv.1).symm.trans (h₁ j p v hv.2))
    by_contra h
    apply hij; funext p
    exact mul_left_cancel₀ h ((h₂ i p v hv.1 hz).symm.trans (h₂ j p v hv.2 hz))

end Classes
end Erdos1083.QuadJet17
