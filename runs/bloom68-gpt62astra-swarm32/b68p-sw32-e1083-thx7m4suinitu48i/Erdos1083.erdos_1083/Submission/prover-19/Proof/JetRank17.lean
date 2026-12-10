import Submission.Proof.JetEndpoint17

/-! .                                                       -/
noncomputable section
namespace Erdos1083.QuadJet17
open Module Submodule LinearMap MvPolynomial FlatDivisor QuadSec17 TopQuad17
open scoped Classical

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- .                                                                        
                                                              -/
theorem rank_le_twice_codim (B : LinearMap.BilinForm K V) (hs : B.IsSymm) (J : Submodule K V)
    (h : ∀ v ∈ J, B v v = 0) : finrank K B.range ≤ 2*(finrank K V - finrank K J) := by
  have hle : J ≤ B.orthogonal J := by
    intro y hy x hx
    have hxy := h _ (J.add_mem hx hy)
    simp only [map_add, LinearMap.add_apply, h x hx, h y hy, hs.eq y x] at hxy
    linear_combination hxy / 2
  have H := BilinForm.finrank_add_finrank_orthogonal' (B := B) J
  have H₁ := Submodule.finrank_mono hle
  have H₂ := Submodule.finrank_mono (inf_le_right : J ⊓ B.ker ≤ B.ker)
  have H₃ := B.finrank_range_add_finrank_ker
  omega

/-- .                                                                                  -/
theorem cross_forces_rank_le_four (B : LinearMap.BilinForm K V) (hs : B.IsSymm) {m : ℕ}
    {P Q : Submodule K V} (hd : finrank K P = m) (hr : m-2 ≤ finrank K (P ⊓ Q : Submodule K V))
    (hq : ∀ x ∈ P ⊓ Q, B x x = 0) : finrank K (B.restrict P).range ≤ 4 := by
  let J := (P ⊓ Q).submoduleOf P
  have h := rank_le_twice_codim (B.restrict P) ⟨fun x y ↦ hs.eq x.val y.val⟩ J (fun x hx ↦ hq x hx)
  have he : finrank K J = finrank K (P ⊓ Q : Submodule K V) := (submoduleOfEquivOfLe inf_le_left).finrank_eq
  omega

variable {σ : Type*} [Fintype σ]

/-- .                                                                                    
                                                                                        
                                                                                           -/
theorem packages_of_rank_five (B : LinearMap.BilinForm ℝ (σ → ℝ)) (hs : B.IsSymm)
    (S : Set (MvPolynomial σ ℝ)) {D E m : ℕ} (deg : ∀ p ∈ S, p.totalDegree ≤ D)
    (cert : ProjectionCertificate (m+1) E {z | ∀ p ∈ S, eval z p = 0}) :
    ∃ Z : Finset (Submodule ℝ (σ → ℝ)), Z.card ≤ bound (Fintype.card σ) E ∧
      (∀ W ∈ Z, finrank ℝ W = m+1 ∧ ∀ z ∈ W, B z z = 0 → ∀ p ∈ S, eval z p = 0) ∧
      ∀ (x : σ → ℝ) (T : Finset (Submodule ℝ (σ → ℝ))), B x x = 0 → finrank ℝ (tangent S x) ≤ m →
        (∀ L ∈ T, x ∈ L ∧ finrank ℝ L = m ∧ 5 ≤ finrank ℝ (B.restrict L).range ∧
         (∃ z ∈ L, 0 < B z z) ∧ (∃ z ∈ L, B z z < 0)) →
        (∀ L ∈ T, ∀ y ∈ L, B y y = 0 → ∀ p ∈ S, eval y p = 0) →
        (∀ L ∈ T, ∀ W ∈ Z, ¬L ≤ W) → T.card ≤ max D 1 := by
  obtain ⟨Z,hZ,hinfo,hf⟩ := residual_classes m D E S deg B hs cert
  refine ⟨Z,hZ,hinfo, ?_⟩
  intro x T hxx ht hg hz hp
  obtain ⟨c,hcap,hcross⟩ := hf T x Subtype.val Subtype.val_injective (fun i ↦ (hg i.val i.property).1)
    hxx ht (fun i ↦ (hg i.val i.property).2.1) (fun i ↦ (by decide : 3 ≤ 5).trans (hg i.val i.property).2.2.1)
    (fun i ↦ (hg i.val i.property).2.2.2.1) (fun i ↦ (hg i.val i.property).2.2.2.2)
    (fun i ↦ hz _ i.property) (fun i ↦ hp _ i.property)
  obtain he | ⟨i,hi⟩ := T.eq_empty_or_nonempty
  · simp [he]
  let k : T := ⟨i,hi⟩
  have hall (j : T) : c j = c k := by
    by_contra h
    have h4 := cross_forces_rank_le_four B hs (hg j.val j.property).2.1 (hcross j k h).1 (hcross j k h).2
    have := (hg j.val j.property).2.2.1
    omega
  simpa [hall] using hcap (c k)

end Erdos1083.QuadJet17
