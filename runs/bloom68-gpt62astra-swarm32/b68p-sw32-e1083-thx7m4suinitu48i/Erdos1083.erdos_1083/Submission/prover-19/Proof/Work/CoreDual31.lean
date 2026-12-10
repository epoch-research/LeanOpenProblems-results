import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
.                                              

                                                                                      
                                                                                     
                                                                                       
                                                 
-/

namespace Erdos1083.CoreDual31

open Module

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E]

/-- .                                                                 -/
abbrev LH (L H : Submodule K E) : Submodule K H := L.comap H.subtype

/-- .                                                                     -/
abbrev W (L H : Submodule K E) := H ⧸ LH L H

/-- .                                                                             -/
def restrictDescend (L H : Submodule K E) : L.dualAnnihilator →ₗ[K] Dual K (W L H) :=
  (LH L H).dualCopairing.comp <|
    (H.dualRestrict.domRestrict L.dualAnnihilator).codRestrict (LH L H).dualAnnihilator
      fun q => (Submodule.mem_dualAnnihilator _).2 fun x hx =>
        (Submodule.mem_dualAnnihilator _).1 q.property x hx

/-- .                                                                       -/
@[simp] theorem restrictDescend_mkQ (L H : Submodule K E) (q : L.dualAnnihilator) (x : H) :
    restrictDescend L H q ((LH L H).mkQ x) = q (x : E) := rfl

variable {L H : Submodule K E}

/-- .                                                                                 
                                                                       -/
theorem restrictDescend_surjective (hLH : L ≤ H) : Function.Surjective (restrictDescend L H) := by
  intro p
  obtain ⟨q, hq⟩ := Subspace.dualRestrict_surjective (W := H) (p.comp (LH L H).mkQ)
  have hev (x : H) : q (x : E) = p ((LH L H).mkQ x) := LinearMap.congr_fun hq x
  have hqL : q ∈ L.dualAnnihilator := by
    refine (Submodule.mem_dualAnnihilator q).2 fun x hx => ?_
    let y : H := ⟨x, hLH hx⟩
    have hy : (LH L H).mkQ y = 0 := (Submodule.Quotient.mk_eq_zero _).2 hx
    exact (hev y).trans (by rw [hy, map_zero])
  exact ⟨⟨q, hqL⟩, (LH L H).quot_hom_ext _ _ hev⟩

/-- .                                                                                -/
theorem ker_restrictDescend (L H : Submodule K E) :
    (restrictDescend L H).ker = H.dualAnnihilator.comap L.dualAnnihilator.subtype := by
  ext q
  rw [LinearMap.mem_ker, Submodule.mem_comap, Submodule.mem_dualAnnihilator]
  constructor
  · intro h x hx
    exact LinearMap.congr_fun h ((LH L H).mkQ ⟨x, hx⟩)
  · intro h
    exact (LH L H).quot_hom_ext _ _ fun x => h x x.property

/-- .                                                                                  -/
theorem map_ker_restrictDescend (hLH : L ≤ H) :
    (restrictDescend L H).ker.map L.dualAnnihilator.subtype = H.dualAnnihilator := by
  rw [ker_restrictDescend, Submodule.map_comap_subtype,
    inf_of_le_right (Submodule.dualAnnihilator_anti hLH)]

/-- .                                                                                 -/
theorem finrank_ker_restrictDescend [FiniteDimensional K E] (hLH : L ≤ H) :
    finrank K (restrictDescend L H).ker = finrank K E - finrank K H := by
  rw [← Submodule.finrank_map_subtype_eq, map_ker_restrictDescend hLH]
  have := Subspace.finrank_add_finrank_dualAnnihilator_eq H
  omega

variable {U : Submodule K (Dual K E)} {V D : Submodule K E}

/-- .                                                                         -/
abbrev redSource (L : Submodule K E) (U : Submodule K (Dual K E)) : Submodule K L.dualAnnihilator :=
  U.comap L.dualAnnihilator.subtype

/-- .                                                                     -/
def redImage (L H : Submodule K E) (U : Submodule K (Dual K E)) : Submodule K (Dual K (W L H)) :=
  (redSource L U).map (restrictDescend L H)

/-- .                                                                                  
                                                                        -/
def blueImage (L H V : Submodule K E) : Submodule K (W L H) :=
  (V.comap H.subtype).map (LH L H).mkQ

/-- .                                                                 -/
def redMap (H : Submodule K E) (hU : U ≤ L.dualAnnihilator) : U →ₗ[K] Dual K (W L H) :=
  (restrictDescend L H).comp (Submodule.inclusion hU)

/-- .                                                                  -/
def blueMap (L : Submodule K E) (hV : V ≤ H) : V →ₗ[K] W L H :=
  (LH L H).mkQ.comp (Submodule.inclusion hV)

@[simp] theorem range_redMap (H : Submodule K E) (hU : U ≤ L.dualAnnihilator) :
    (redMap H hU).range = redImage L H U := by
  rw [redMap, LinearMap.range_comp, Submodule.range_inclusion]; rfl

@[simp] theorem range_blueMap (L : Submodule K E) (hV : V ≤ H) :
    (blueMap L hV).range = blueImage L H V := by
  rw [blueMap, LinearMap.range_comp, Submodule.range_inclusion]; rfl

@[simp] theorem redMap_blueMap (hU : U ≤ L.dualAnnihilator) (hV : V ≤ H) (q : U) (x : V) :
    redMap H hU q (blueMap L hV x) = (q : Dual K E) (x : E) := rfl

/-- .                                                                              
                                                                                 -/
theorem blueImage_le_blueImage_iff {V₁ V₂ : Submodule K E} (h₁ : V₁ ≤ H) (h₂ : L ≤ V₂) :
    blueImage L H V₁ ≤ blueImage L H V₂ ↔ V₁ ≤ V₂ := by
  rw [blueImage, blueImage, Submodule.map_le_iff_le_comap, Submodule.comap_map_mkQ,
    sup_of_le_right (Submodule.comap_mono h₂)]
  exact ⟨fun h x hx => h (show (⟨x, h₁ hx⟩ : H) ∈ V₁.comap H.subtype from hx), Submodule.comap_mono⟩

/-- .                                                                                   -/
theorem restrictDescend_mem_ann_blueImage_iff (hV : V ≤ H) (q : L.dualAnnihilator) :
    restrictDescend L H q ∈ (blueImage L H V).dualAnnihilator ↔ (q : Dual K E) ∈ V.dualAnnihilator := by
  rw [← range_blueMap L hV, Submodule.mem_dualAnnihilator, Submodule.mem_dualAnnihilator]
  constructor
  · intro h x hx
    exact h _ (LinearMap.mem_range_self (blueMap L hV) ⟨x, hx⟩)
  · rintro h _ ⟨x, rfl⟩
    exact h x x.property

/-- .                                                                              
                                                                    -/
theorem flag_iff (hU : U ≤ L.dualAnnihilator) (hV : V ≤ H) :
    U ≤ V.dualAnnihilator ↔ redImage L H U ≤ (blueImage L H V).dualAnnihilator := by
  constructor
  · rintro h _ ⟨q, hq, rfl⟩
    exact (restrictDescend_mem_ann_blueImage_iff hV q).2 (h hq)
  · intro h q hq
    let q' : L.dualAnnihilator := ⟨q, hU hq⟩
    exact (restrictDescend_mem_ann_blueImage_iff hV q').1 (h ⟨q', hq, rfl⟩)

/-- .                                                                              
                                                                                                 -/
theorem exists_nonzero_on_blueImage (hD : D ≤ H) (q : L.dualAnnihilator)
    (h : ∃ x ∈ D, q x ≠ 0) : ∃ y ∈ blueImage L H D, restrictDescend L H q y ≠ 0 := by
  obtain ⟨x, hx, hqx⟩ := h
  let x' : H := ⟨x, hD hx⟩
  exact ⟨(LH L H).mkQ x', ⟨x', hx, rfl⟩, hqx⟩

/-- .                                                                            
                                                                                  -/
theorem exists_nonzero_pair_iff (hU : U ≤ L.dualAnnihilator) (hD : D ≤ H) :
    (∃ q ∈ U, ∃ x ∈ D, q x ≠ 0) ↔
      ∃ p ∈ redImage L H U, ∃ y ∈ blueImage L H D, p y ≠ 0 := by
  rw [← range_redMap H hU, ← range_blueMap L hD]
  constructor
  · rintro ⟨q, hq, x, hx, h⟩
    exact ⟨_, ⟨⟨q, hq⟩, rfl⟩, _, ⟨⟨x, hx⟩, rfl⟩, h⟩
  · rintro ⟨_, ⟨q, rfl⟩, _, ⟨x, rfl⟩, h⟩
    exact ⟨q, q.property, x, x.property, h⟩

/-- .                                                                                    
                                                                     -/
def redLift (L H : Submodule K E) (F : Submodule K (Dual K (W L H))) : Submodule K (Dual K E) :=
  (F.comap (restrictDescend L H)).map L.dualAnnihilator.subtype

/-- .                                                            -/
theorem mem_redLift_iff (F : Submodule K (Dual K (W L H))) (q : Dual K E) :
    q ∈ redLift L H F ↔ ∃ hq : q ∈ L.dualAnnihilator, restrictDescend L H ⟨q, hq⟩ ∈ F := by
  constructor
  · rintro ⟨⟨q, hq⟩, hF, rfl⟩
    exact ⟨hq, hF⟩
  · rintro ⟨hq, hF⟩
    exact ⟨⟨q, hq⟩, hF, rfl⟩

/-- .                                                                          -/
theorem le_redLift_iff (hU : U ≤ L.dualAnnihilator) (F : Submodule K (Dual K (W L H))) :
    U ≤ redLift L H F ↔ redImage L H U ≤ F := by
  rw [redImage, Submodule.map_le_iff_le_comap,
    ← Submodule.map_le_map_iff_of_injective L.dualAnnihilator.injective_subtype,
    redSource, Submodule.map_comap_subtype, inf_of_le_right hU]
  rfl

/-- .                                                                  -/
theorem redImage_redLift (hLH : L ≤ H) (F : Submodule K (Dual K (W L H))) :
    redImage L H (redLift L H F) = F := by
  rw [redImage, redSource, redLift, Submodule.comap_map_eq_of_injective L.dualAnnihilator.injective_subtype,
    Submodule.map_comap_eq_of_surjective (restrictDescend_surjective hLH)]

/-- .                                                                                  
                                                                   -/
theorem finrank_map_add_finrank_inf_ker {A B : Type*} [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] (f : A →ₗ[K] B) (S : Submodule K A) [FiniteDimensional K S] :
    finrank K (S.map f) + finrank K (S ⊓ f.ker : Submodule K A) = finrank K S := by
  rw [← Submodule.map_comap_subtype S f.ker, Submodule.finrank_map_subtype_eq,
    ← LinearMap.ker_domRestrict, ← LinearMap.range_domRestrict]
  exact LinearMap.finrank_range_add_finrank_ker _

section FiniteDimensional

variable [FiniteDimensional K E]

theorem finrank_W (hLH : L ≤ H) : finrank K (W L H) = finrank K H - finrank K L := by
  change finrank K (H ⧸ L.comap H.subtype) = _
  rw [Submodule.finrank_quotient, (Submodule.comapSubtypeEquivOfLe hLH).finrank_eq]

/-- .                                                                            
                         -/
theorem finrank_redImage (hU : U ≤ L.dualAnnihilator) :
    finrank K (redImage L H U) = finrank K U -
      finrank K (redSource L U ⊓ (restrictDescend L H).ker : Submodule K L.dualAnnihilator) := by
  have h := finrank_map_add_finrank_inf_ker (K := K) (A := L.dualAnnihilator) (B := Dual K (W L H))
    (restrictDescend L H) (redSource L U)
  rw [(Submodule.comapSubtypeEquivOfLe hU).finrank_eq] at h
  exact Nat.eq_sub_of_add_eq h

/-- .                                                                             -/
theorem finrank_redImage_ambient (hU : U ≤ L.dualAnnihilator) :
    finrank K (redImage L H U) = finrank K U - finrank K (U ⊓ H.dualAnnihilator : Submodule K (Dual K E)) := by
  rw [finrank_redImage hU, ker_restrictDescend, redSource, ← Submodule.comap_inf,
    (Submodule.comapSubtypeEquivOfLe (inf_le_left.trans hU)).finrank_eq]

/-- .                                                                           -/
theorem finrank_blueImage (hLV : L ≤ V) (hV : V ≤ H) :
    finrank K (blueImage L H V) = finrank K V - finrank K L := by
  have h := finrank_map_add_finrank_inf_ker (LH L H).mkQ (V.comap H.subtype)
  rw [Submodule.ker_mkQ, inf_of_le_right (Submodule.comap_mono hLV),
    (Submodule.comapSubtypeEquivOfLe hV).finrank_eq,
    (Submodule.comapSubtypeEquivOfLe (hLV.trans hV)).finrank_eq] at h
  exact Nat.eq_sub_of_add_eq h

/-- .                                                                             
                                                                              -/
theorem finrank_redLift (hLH : L ≤ H) (F : Submodule K (Dual K (W L H))) :
    finrank K (redLift L H F) = finrank K F + (finrank K E - finrank K H) := by
  have h := finrank_map_add_finrank_inf_ker (K := K) (A := L.dualAnnihilator) (B := Dual K (W L H))
    (restrictDescend L H) (F.comap (restrictDescend L H))
  rw [Submodule.map_comap_eq_of_surjective (restrictDescend_surjective hLH),
    inf_of_le_right (LinearMap.ker_le_comap _), finrank_ker_restrictDescend hLH] at h
  exact (Submodule.finrank_map_subtype_eq L.dualAnnihilator _).trans h.symm

/-- .                                                                                
                                                                                  -/
theorem codim_orthogonal (B : LinearMap.BilinForm K E) (L : Submodule K E) :
    finrank K E - finrank K (B.orthogonal L) = finrank K L - finrank K (L ⊓ B.ker : Submodule K E) := by
  have := LinearMap.BilinForm.finrank_add_finrank_orthogonal' (B := B) L
  omega

/-- .                                                                               -/
theorem finrank_ker_restrictDescend_orthogonal (B : LinearMap.BilinForm K E) (hL : L ≤ B.orthogonal L) :
    finrank K (restrictDescend L (B.orthogonal L)).ker =
      finrank K L - finrank K (L ⊓ B.ker : Submodule K E) :=
  (finrank_ker_restrictDescend hL).trans (codim_orthogonal B L)

end FiniteDimensional

end Erdos1083.CoreDual31
