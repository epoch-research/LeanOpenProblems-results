import FormalConjecturesUtil

/-!
.                                                   

                                                                            
                                                                            
                                                                           
                                         
-/

open Module

namespace Erdos1083.ProjCore

variable {K V W ι : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- .                                                                           
                                                                                 -/
theorem exists_common_lift_of_injOn (T : V →ₗ[K] W) (U : ι → Submodule K V) (a : ι)
    (C : Submodule K W) {f : ℕ} (hC : finrank K C = f) (himg : ∀ i, C ≤ (U i).map T)
    (hinj : ∀ i, Set.InjOn T ↑(U i ⊔ U a)) :
    ∃ C0 : Submodule K V, finrank K C0 = f ∧ (∀ i, C0 ≤ U i) ∧ C0.map T = C := by
  let C0 := U a ⊓ C.comap T
  have hmap : C0.map T = C :=
    Submodule.map_inf_eq_map_inf_comap.symm.trans (inf_eq_right.mpr (himg a))
  have hall (i : ι) : C0 ≤ U i := by
    intro x hx
    obtain ⟨y, hy, he⟩ := himg i (show T x ∈ C from hx.2)
    have hyx : y = x := hinj i (Submodule.mem_sup_left hy) (Submodule.mem_sup_right hx.1) he
    exact hyx ▸ hy
  have hTa : Set.InjOn T (U a) := by simpa only [sup_idem] using hinj a
  have hT0 : Function.Injective (T.domRestrict C0) := fun x y h ↦
    Subtype.ext (hTa x.property.1 y.property.1 h)
  refine ⟨C0, ?_, hall, hmap⟩
  calc
    finrank K C0 = finrank K (T.domRestrict C0).range := (LinearMap.finrank_range_of_inj hT0).symm
    _ = f := by rw [LinearMap.range_domRestrict, hmap, hC]

variable [FiniteDimensional K V]

/-- .                                                                      
                                                                -/
theorem finrank_map_sup_le (T : V →ₗ[K] W) {A B : Submodule K V} {C : Submodule K W}
    {f : ℕ} (hA : finrank K A ≤ f + 1) (hB : finrank K B ≤ f + 1) (hC : finrank K C = f)
    (hCA : C ≤ A.map T) (hCB : C ≤ B.map T) :
    finrank K ((A ⊔ B).map T) ≤ f + 2 := by
  rw [Submodule.map_sup]
  have ha := (Submodule.finrank_map_le T A).trans hA
  have hb := (Submodule.finrank_map_le T B).trans hB
  have hi := Submodule.finrank_mono (le_inf hCA hCB)
  have hs := Submodule.finrank_sup_add_finrank_inf_eq (A.map T) (B.map T)
  omega

/-- .                                                                       
                                                                            
                    -/
theorem exists_common_lift_of_minrank (T : V →ₗ[K] W) (U : ι → Submodule K V) (a : ι)
    (C : Submodule K W) {f m : ℕ} (hm : f + 3 ≤ m) (hU : ∀ i, finrank K (U i) = f + 1)
    (hC : finrank K C = f) (himg : ∀ i, C ≤ (U i).map T)
    (hgen : ∀ i, finrank K ((U i ⊔ U a).map T) = min (finrank K ↥(U i ⊔ U a)) m) :
    ∃ C0 : Submodule K V, finrank K C0 = f ∧ (∀ i, C0 ≤ U i) ∧ C0.map T = C := by
  apply exists_common_lift_of_injOn T U a C hC himg
  intro i
  have hb := finrank_map_sup_le T (hU i).le (hU a).le hC (himg i) (himg a)
  apply LinearMap.disjoint_ker_iff_injOn.mp
  apply Submodule.disjoint_ker_of_finrank_le T
  have hr := hgen i
  omega

/-- .                                                                       
                                               -/
theorem exists_common_lift_of_pairwise_minrank [Nonempty ι] (T : V →ₗ[K] W)
    (U : ι → Submodule K V) (C : Submodule K W) {f m : ℕ} (hm : f + 3 ≤ m)
    (hU : ∀ i, finrank K (U i) = f + 1) (hC : finrank K C = f) (himg : ∀ i, C ≤ (U i).map T)
    (hgen : ∀ i j, finrank K ((U i ⊔ U j).map T) = min (finrank K ↥(U i ⊔ U j)) m) :
    ∃ C0 : Submodule K V, finrank K C0 = f ∧ (∀ i, C0 ≤ U i) ∧ C0.map T = C := by
  obtain ⟨a⟩ := ‹Nonempty ι›
  exact exists_common_lift_of_minrank T U a C hm hU hC himg (fun i ↦ hgen i a)

#print axioms exists_common_lift_of_injOn
#print axioms finrank_map_sup_le
#print axioms exists_common_lift_of_minrank
#print axioms exists_common_lift_of_pairwise_minrank

end Erdos1083.ProjCore
