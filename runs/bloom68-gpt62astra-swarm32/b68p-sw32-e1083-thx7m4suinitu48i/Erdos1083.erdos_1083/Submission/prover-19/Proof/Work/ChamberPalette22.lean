import Submission.Proof.Work.ClosedNegative22
import Submission.Proof.Work.ConePalette

/-! .                                               

                                                                                     
                                                                                          
                                                                                        
                                                              
-/

namespace Erdos1083.ChamberPalette22

open Module

variable {V E F ι : Type*} [AddCommGroup V] [Module ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [Fintype ι]
  (I : V ≃ₗ[ℝ] E × F) (Q : QuadraticForm ℝ V)
  (hQ : ∀ x, Q x = ‖(I x).1‖ ^ 2 - ‖(I x).2‖ ^ 2)
  (hdim : finrank ℝ E ≤ finrank ℝ F) (h : V →ₗ[ℝ] ℝ) (L : ι → V →ₗ[ℝ] ℝ)
  {a : V} (ha : h a = 1) (hLa : ∀ i, 0 < L i a) (hQa : Q a < 0)
  (hn : ¬ ∃ p, h p = 1 ∧ (∀ i, 0 < L i p) ∧ Q p = 0)

include hQ hdim ha hLa hQa hn

/-- .                                                                          
                                                            -/
theorem exists_plane_list :
    ∃ Ls : Finset (Option ι) → Submodule ℝ F,
      (∀ J, finrank ℝ (Ls J) = finrank ℝ E) ∧
      ∀ w, 0 ≤ h w → (∀ i, 0 ≤ L i w) →
        ∃ J, ‖(I w).1‖ ≤ ‖(Ls J).orthogonalProjectionOnto (I w).2‖ := by
  let row (k : Option ι) := (k.elim h L).comp I.symm.toLinearMap
  let f (k : Option ι) := (row k).comp (LinearMap.inl ℝ E F)
  let g (k : Option ι) := (row k).comp (LinearMap.inr ℝ E F)
  have split (k : Option ι) (u : E) (v : F) :
      f k u + g k v = k.elim h L (I.symm (u, v)) := by
    change row k (u, 0) + row k (0, v) = row k (u, v)
    rw [← map_add]
    simp
  have weak (u : E) (v : F) :
      (∀ k, 0 ≤ f k u + g k v) ↔
        0 ≤ h (I.symm (u, v)) ∧ ∀ i, 0 ≤ L i (I.symm (u, v)) := by
    simp only [split, Option.forall, Option.elim_none, Option.elim_some]
  have hneg (u : E) (v : F) (huv : ∀ k, 0 ≤ f k u + g k v) : ‖u‖ ≤ ‖v‖ := by
    obtain ⟨hg, hw⟩ := (weak u v).mp huv
    have hle := ClosedNegative22.nonpos_of_no_null Q h L ha hLa hQa hn _ hg hw
    rw [hQ, I.apply_symm_apply] at hle
    exact (sq_le_sq₀ (norm_nonneg u) (norm_nonneg v)).mp (sub_nonpos.mp hle)
  obtain ⟨Ls, hr, cover⟩ := ConePalette.exists_plane_list f g hdim hneg
  refine ⟨Ls, hr, fun w hw hLw => cover _ _ ((weak _ _).mpr ?_)⟩
  simpa only [Prod.mk.eta, I.symm_apply_apply] using And.intro hw hLw

open scoped Classical in
/-- .                                                                                  
                                                                                      
                                -/
theorem finite_partition {X : Type*} (S : Finset X) (w : X → V)
    (hS : ∀ x ∈ S, 0 ≤ h (w x) ∧ ∀ i, 0 ≤ L i (w x)) :
    ∃ (Ls : Finset (Option ι) → Submodule ℝ F) (keys : Finset (Finset (Option ι)))
      (part : Finset (Option ι) → Finset X),
      (∀ J, finrank ℝ (Ls J) = finrank ℝ E) ∧
      keys.card ≤ 2 ^ (Fintype.card ι + 1) ∧ keys.biUnion part = S ∧
      (keys : Set _).PairwiseDisjoint part ∧ (∀ J, J ∈ keys ↔ (part J).Nonempty) ∧
      ∀ J x, x ∈ part J → ‖(I (w x)).1‖ ≤ ‖(Ls J).orthogonalProjectionOnto (I (w x)).2‖ := by
  obtain ⟨Ls, hr, cover⟩ := exists_plane_list I Q hQ hdim h L ha hLa hQa hn
  choose! mark hmark using fun x (hx : x ∈ S) => cover (w x) (hS x hx).1 (hS x hx).2
  let part (J : Finset (Option ι)) := S.filter fun x => mark x = J
  refine ⟨Ls, S.image mark, part, hr, ?_, Finset.image_biUnion_filter_eq S mark, ?_, ?_, ?_⟩
  · simpa only [Fintype.card_finset, Fintype.card_option] using (S.image mark).card_le_univ
  · intro J _ K _ hJK
    exact Finset.disjoint_filter.mpr fun x _ hx hy => hJK (hx.symm.trans hy)
  · intro J
    simp [part, Finset.Nonempty, Finset.mem_image]
  · intro J x hx
    obtain ⟨hxS, heq⟩ := Finset.mem_filter.mp hx
    rw [← heq]
    exact hmark x hxS

end Erdos1083.ChamberPalette22
