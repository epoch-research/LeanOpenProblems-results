import Submission.Proof.QuadJet17

/-! .                                                                        -/

namespace Erdos1083.QuadJet17
open Module Submodule LinearMap

variable {K V ι κ : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- .                                                    -/
lemma polar_sup_eq (B : LinearMap.BilinForm K V) (P Q : Submodule K V) :
    B.orthogonal (P ⊔ Q) = B.orthogonal P ⊓ B.orthogonal Q := by
  apply le_antisymm (le_inf (BilinForm.orthogonal_le le_sup_left) (BilinForm.orthogonal_le le_sup_right))
  rintro z ⟨hp,hq⟩ w hw
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hw
  change B (x+y) z = 0
  simp [hp x hx, hq y hy]

private theorem common_three (B : LinearMap.BilinForm K V) (U : ι → Submodule K V) (c : ι → κ)
    (hp : ∀ i j, c i ≠ c j → B.orthogonal (U i ⊔ U j) = U i ⊔ U j) (i j k : ι)
    (hij : c i ≠ c j) (hik : c i ≠ c k) (hjk : c j ≠ c k) :
    ∀ u, U u ≤ U i ⊔ U j := by
  have pair (a b : ι) (h : c a ≠ c b) : U b ≤ B.orthogonal (U a) :=
    calc U b ≤ U a ⊔ U b := le_sup_right
         _ = B.orthogonal (U a ⊔ U b) := (hp a b h).symm
         _ ≤ B.orthogonal (U a) := BilinForm.orthogonal_le le_sup_left
  have cover (a b t : ι) (hab : c a ≠ c b) (hat : c a ≠ c t) (hbt : c b ≠ c t) : U t ≤ U a ⊔ U b := by
    rw [← hp a b hab, polar_sup_eq]
    exact le_inf (pair _ _ hat) (pair _ _ hbt)
  have hk := cover i j k hij hik hjk
  have he₁ : U i ⊔ U k ≤ U i ⊔ U j := sup_le le_sup_left hk
  have he₂ : U j ⊔ U k ≤ U i ⊔ U j := sup_le le_sup_right hk
  intro u
  by_cases hi : c i = c u
  · exact (cover j k u hjk (hi ▸ hij.symm) (hi ▸ hik.symm)).trans he₂
  by_cases hj : c j = c u
  · exact (cover i k u hik hi (hj ▸ hjk.symm)).trans he₁
  exact cover i j u hij hi hj

/-- .                                                                              
                                                              -/
theorem row_clique {A : Submodule K V} (B : LinearMap.BilinForm K V)
    (U : ι → Submodule K V) (c : ι → κ)
    (hp : ∀ i j, c i ≠ c j → B.orthogonal (U i ⊔ U j) = U i ⊔ U j)
    (hA : ∀ i, A ≤ B.orthogonal (U i)) (i j k : ι)
    (hij : c i ≠ c j) (hik : c i ≠ c k) (hjk : c j ≠ c k) :
    B.orthogonal (U i ⊔ U j) = U i ⊔ U j ∧ A ≤ U i ⊔ U j ∧ ∀ u, U u ≤ U i ⊔ U j := by
  refine ⟨hp i j hij, ?_, common_three B U c hp i j k hij hik hjk⟩
  rw [← hp i j hij, polar_sup_eq]
  exact le_inf (hA i) (hA j)

/-- .                                                                                 
                                                                         -/
theorem lift_cross [CharZero K] [FiniteDimensional K V] (B : LinearMap.BilinForm K V) (hs : B.IsSymm)
    (hn : B.Nondegenerate) {d e m : ℕ} (hN : finrank K V = 2*d+2)
    (hm : m-2 + e ≥ d+1) (hmpos : 2 < m)
    (U J : Submodule K V) (dimsec : finrank K J = finrank K (B.orthogonal U) - e)
    (formsec : finrank K (B.restrict J).range =
      min (finrank K (B.restrict (B.orthogonal U)).range) (finrank K J))
    (hbig : m-2 ≤ finrank K J) (hnull : ∀ v ∈ J, B v v = 0) :
    finrank K U = d+1 ∧ B.orthogonal U = U := by
  have hsym {x y : V} (hx : x ∈ J) (hy : y ∈ J) : B x y = 0 := by
    have hh := hnull _ (J.add_mem hx hy)
    simp only [map_add, LinearMap.add_apply, hnull _ hx, hnull _ hy, hs.eq y x] at hh
    linear_combination hh/2
  have h0 : B.restrict J = 0 := by ext x y; exact hsym x.property y.property
  have hJ0 : finrank K (B.restrict J).range = 0 := by simp [h0]
  have hOp : finrank K (B.restrict (B.orthogonal U)).range = 0 := by omega
  have heq : B.restrict (B.orthogonal U) = 0 := range_eq_bot.mp (Submodule.finrank_eq_zero.mp hOp)
  have hOO := BilinForm.orthogonal_orthogonal hn hs.isRefl U
  have hle : B.orthogonal U ≤ U := by
    conv_rhs => rw [← hOO]
    intro y hy x hx
    exact (LinearMap.congr_fun (LinearMap.congr_fun heq ⟨x,hx⟩) ⟨y,hy⟩ : B x y = 0)
  have hbal := BilinForm.finrank_orthogonal hn U
  have hsmall := Submodule.finrank_mono hle
  have hu := Submodule.finrank_le U
  have : finrank K U = d+1 := by omega
  exact ⟨this, Submodule.eq_of_le_of_finrank_le hle (by omega)⟩

end Erdos1083.QuadJet17
