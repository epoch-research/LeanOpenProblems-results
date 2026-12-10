import Submission.Proof.Work.PolarClaims5
import Submission.Proof.Work.CorePairing21
import Submission.Proof.Work.CoreSignature
import Submission.Proof.Work.CoreDual31

/-! .                                                        

                                                                                 
                                                                                        
                                                                                          
-/
noncomputable section
namespace Erdos1083.CoreSetup31

open Module (finrank)
open QuadraticMap PolarClaims5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable (Q : QuadraticForm ℝ E) (L : Space E)

abbrev H := CorePairing21.Y (associated Q) L
abbrev W := CorePairing21.E1 (associated Q) L
abbrev C (hL : L ≤ H Q L) := CorePairing21.form (associated Q) L ⟨QuadraticMap.associated_isSymm ℝ Q⟩ hL
abbrev quotQ (hL : L ≤ H Q L) : QuadraticForm ℝ (W Q L) := (C Q L hL).toQuadraticMap

theorem C_isSymm (hL : L ≤ H Q L) : (C Q L hL).IsSymm :=
  CorePairing21.form_isSymm ⟨QuadraticMap.associated_isSymm ℝ Q⟩ hL

@[simp] theorem associated_quotQ (hL : L ≤ H Q L) : associated (quotQ Q L hL) = C Q L hL :=
  associated_left_inverse ℝ (C_isSymm Q L hL).eq

theorem C_project_project (hL : L ≤ H Q L) (x y : H Q L) :
    C Q L hL (CorePairing21.project (associated Q) L x) (CorePairing21.project (associated Q) L y) =
      associated Q x y := CorePairing21.form_project_project _ hL x y

/-- .                                                                                    
                                                                     -/
theorem quotQ_eq_lift (hL : L ≤ H Q L) : quotQ Q L hL =
    (LinearMap.BilinForm.restrict (associated Q) (H Q L)).toQuadraticMap.lift (CorePairing21.Lsub (associated Q) L)
      (CoreSignature.submoduleOf_le_radical (associated Q) L ⟨QuadraticMap.associated_isSymm ℝ Q⟩) := by
  ext z
  obtain ⟨x, rfl⟩ := CorePairing21.project_surjective (associated Q) L z
  rfl

section Split
variable [FiniteDimensional ℝ E] {d k : ℕ}

/-- .                                                    -/
theorem ker_associated_eq_bot (hN : finrank ℝ E = 2*d+2) (hp : sigPos Q = d+1) (hn : sigNeg Q = d+1) :
    (associated Q).ker = ⊥ := by
  have h := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := Q)
  rw [hp, hn, radical_eq_ker_associated, hN] at h
  exact Submodule.finrank_eq_zero.mp (by omega)

/-- .                                                                         -/
theorem split_quotient (hL : L ≤ H Q L) (hN : finrank ℝ E = 2*d+2)
    (hp : sigPos Q = d+1) (hn : sigNeg Q = d+1) (hr : finrank ℝ L = k) (hk : k ≤ d) :
    finrank ℝ (W Q L) = 2*(d-k)+2 ∧ sigPos (quotQ Q L hL) = d-k+1 ∧ sigNeg (quotQ Q L hL) = d-k+1 := by
  have hker := ker_associated_eq_bot Q hN hp hn
  have hW := CorePairing21.finrank_E1 hL
  rw [CorePairing21.ell, hker, inf_bot_eq, finrank_bot, Nat.sub_zero, hr, hN] at hW
  obtain ⟨h₁, h₂, _⟩ := CoreSignature.inertia_null_quotient (associated Q) L ⟨QuadraticMap.associated_isSymm ℝ Q⟩
    (fun v hv ↦ hL hv v hv)
  rw [← quotQ_eq_lift Q L hL, toQuadraticMap_associated, hker, inf_bot_eq, finrank_bot, hr, hp] at h₁
  rw [← quotQ_eq_lift Q L hL, toQuadraticMap_associated, hker, inf_bot_eq, finrank_bot, hr, hn] at h₂
  exact ⟨hW.trans (by omega), by omega, by omega⟩
end Split

/-- .                                                                                   -/
def push (U : Space E) : Space (W Q L) :=
  (U.submoduleOf (H Q L)).map (CorePairing21.project (associated Q) L)

/-- .                                                                             -/
def lift (F : Space (W Q L)) : Space E :=
  (CorePairing21.pullback (associated Q) L F).map (H Q L).subtype

variable {U V : Space E}

theorem project_mem_push {x : H Q L} (hx : (x : E) ∈ U) :
    CorePairing21.project (associated Q) L x ∈ push Q L U := ⟨x, hx, rfl⟩

theorem lift_le_H (F : Space (W Q L)) : lift Q L F ≤ H Q L := by
  rintro _ ⟨x, _, rfl⟩; exact x.property

theorem core_le_lift (hL : L ≤ H Q L) (F : Space (W Q L)) : L ≤ lift Q L F := by
  intro x hx
  exact ⟨⟨x, hL hx⟩, CorePairing21.Lsub_le_pullback (associated Q) L F hx, rfl⟩

/-- .                                                                                
                                                                        -/
theorem push_le_iff (hU : U ≤ H Q L) (F : Space (W Q L)) :
    push Q L U ≤ F ↔ U ≤ lift Q L F := by
  rw [push, Submodule.map_le_iff_le_comap, ← Submodule.map_le_map_iff_of_injective (H Q L).injective_subtype,
    Submodule.submoduleOf, Submodule.map_comap_subtype, inf_of_le_right hU]
  rfl

@[simp] theorem push_lift (F : Space (W Q L)) : push Q L (lift Q L F) = F := by
  rw [push, lift, Submodule.submoduleOf, Submodule.comap_map_eq_of_injective (H Q L).injective_subtype,
    CorePairing21.pullback, Submodule.map_comap_eq_of_surjective (CorePairing21.project_surjective _ _)]

theorem lift_push (hLU : L ≤ U) (hU : U ≤ H Q L) : lift Q L (push Q L U) = U := by
  have hi : CorePairing21.Lsub (associated Q) L ≤ U.submoduleOf (H Q L) := Submodule.comap_mono hLU
  rw [lift, push, CorePairing21.pullback_map_project (associated Q) L hi,
    Submodule.submoduleOf, Submodule.map_comap_subtype, inf_of_le_right hU]

/-- .                                                          -/
theorem push_le_push_iff (hU : U ≤ H Q L) (hLV : L ≤ V) : push Q L U ≤ push Q L V ↔ U ≤ V :=
  CoreDual31.blueImage_le_blueImage_iff hU hLV

/-- .                                                                             
                                            -/
theorem push_injOn : Set.InjOn (push Q L) (Set.Icc L (H Q L)) := by
  intro U hU V hV h
  exact (lift_push Q L hU.1 hU.2).symm.trans ((congrArg (lift Q L) h).trans (lift_push Q L hV.1 hV.2))

/-- .                                                                                      -/
theorem perp_iff_push (hL : L ≤ H Q L) (hU : U ≤ H Q L) (hV : V ≤ H Q L) :
    Perp (associated Q) U V ↔ Perp (C Q L hL) (push Q L U) (push Q L V) := by
  rw [perp_iff, perp_iff]
  constructor
  · rintro h _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact (C_project_project Q L hL x y).trans (h x hx y hy)
  · intro h x hx y hy
    let x' : H Q L := ⟨x, hU hx⟩
    let y' : H Q L := ⟨y, hV hy⟩
    exact (C_project_project Q L hL x' y').symm.trans
      (h _ (project_mem_push Q L (x := x') hx) _ (project_mem_push Q L (x := y') hy))

section Ranks
variable [FiniteDimensional ℝ E]

theorem finrank_lift (hL : L ≤ H Q L) (F : Space (W Q L)) :
    finrank ℝ (lift Q L F) = finrank ℝ F + finrank ℝ L := by
  rw [lift, Submodule.finrank_map_subtype_eq, CorePairing21.finrank_pullback hL]

/-- .                                                                             
                                                                    -/
theorem finrank_push_add (hU : U ≤ H Q L) :
    finrank ℝ (push Q L U) + finrank ℝ (U ⊓ L : Space E) = finrank ℝ U := by
  have h := CoreDual31.finrank_map_add_finrank_inf_ker
    (CorePairing21.project (associated Q) L) (U.submoduleOf (H Q L))
  rw [CorePairing21.ker_project, show U.submoduleOf (H Q L) ⊓ CorePairing21.Lsub (associated Q) L =
    (U ⊓ L).submoduleOf (H Q L) from (Submodule.comap_inf U L (H Q L).subtype).symm,
    (Submodule.submoduleOfEquivOfLe (inf_le_left.trans hU : U ⊓ L ≤ H Q L)).finrank_eq,
    (Submodule.submoduleOfEquivOfLe hU).finrank_eq] at h
  exact h

/-- .                                                                             -/
theorem maxNull_lift_iff {d k : ℕ} (hL : L ≤ H Q L) (hr : finrank ℝ L = k) (hk : k ≤ d)
    (F : Space (W Q L)) : MaxNull (associated Q) d (lift Q L F) ↔ MaxNull (C Q L hL) (d-k) F := by
  rw [MaxNull, MaxNull, finrank_lift Q L hL, hr, perp_iff_push Q L hL (lift_le_H Q L F) (lift_le_H Q L F), push_lift]
  have dims (n : ℕ) : n+k = d+1 ↔ n = d-k+1 := by omega
  exact and_congr_left' (dims (finrank ℝ F))

end Ranks

section Labels
open Classical

/-- .                                                                            
                                                                                    -/
theorem image_inside (X : Finset (Space E)) (hX : ∀ U ∈ X, U ≤ H Q L) (F : Space (W Q L)) :
    (inside X (lift Q L F)).image (push Q L) = inside (X.image (push Q L)) F := by
  ext T
  simp only [Finset.mem_image, mem_inside]
  constructor
  · rintro ⟨U, ⟨hUX, hl⟩, rfl⟩
    exact ⟨⟨U, hUX, rfl⟩, (push_le_iff Q L (hX U hUX) F).2 hl⟩
  · rintro ⟨⟨U, hUX, rfl⟩, hp⟩
    exact ⟨U, ⟨hUX, (push_le_iff Q L (hX U hUX) F).1 hp⟩, rfl⟩

/-- .                                                                                   -/
theorem card_image_push (Y : Finset (Space E)) (hY : ∀ V ∈ Y, L ≤ V ∧ V ≤ H Q L) :
    (Y.image (push Q L)).card = Y.card :=
  Finset.card_image_of_injOn ((push_injOn Q L).mono fun V hV ↦ hY V hV)

/-- .                                                                                 
                                                                                 -/
theorem image_flags (hL : L ≤ H Q L) (X Y : Finset (Space E))
    (hX : ∀ U ∈ X, U ≤ H Q L) (hY : ∀ V ∈ Y, V ≤ H Q L) :
    (flags (Perp (associated Q)) X Y).image (Prod.map (push Q L) (push Q L)) =
      flags (Perp (C Q L hL)) (X.image (push Q L)) (Y.image (push Q L)) := by
  ext ⟨S, T⟩
  simp only [Finset.mem_image, mem_flags]
  constructor
  · rintro ⟨⟨U, V⟩, ⟨hU, hV, hp⟩, he⟩
    cases he
    exact ⟨⟨U, hU, rfl⟩, ⟨V, hV, rfl⟩, (perp_iff_push Q L hL (hX U hU) (hY V hV)).1 hp⟩
  · rintro ⟨⟨U, hU, rfl⟩, ⟨V, hV, rfl⟩, hp⟩
    exact ⟨(U, V), ⟨hU, hV, (perp_iff_push Q L hL (hX U hU) (hY V hV)).2 hp⟩, rfl⟩

end Labels
end Erdos1083.CoreSetup31
