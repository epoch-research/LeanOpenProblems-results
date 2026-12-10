import Submission.Palette9
import Submission.GadgetFill22
import Submission.RerouteFill16
import Submission.RichInterface10

/-! # Completion of a collared-diamond scaffold from rich anchor menus

A sparse set of anchor choices at each center is sampled independently. The paired
post centers may share persistent labels, split evenly between them. After pruning
these and the scaffold, all remaining labels of the chosen pages can be filled afresh.
-/
namespace Erdos713.MenuCompletion
open Finset SimpleGraph Collar Reroute RichInterface
open scoped Classical
variable {P L I A : Type*} [Fintype P] [Fintype L] [Fintype I] [Fintype A]
local notation "C" => Ctr P L I

/-- Root menus with a uniform diffuse-occurrence bound suffice to realize the entire
collared gadget. No concentration bound on hard labels is needed beyond their support
and the light-end cardinality of the paired menus. -/
theorem copy_of_diffuse_options [Nontrivial (Ctr P L I)]
    (G : SimpleGraph A) (X : I → P) (Y : I → L) (core : C⊕I → A)
    (hc : Function.Injective core)
    (leg : ∀ e h, G.Adj (core (.inl (.point (X e)))) (core (.inl (.post e h))))
    (split : ∀ e h, G.Adj (core (.inl (.post e h))) (core (.inr e)))
    (endWire : ∀ e, G.Adj (core (.inr e)) (core (.inl (.line (Y e)))))
    (p : C → C) (hp : Function.Involutive p) (support : A → Finset A) (r T k s d q : ℕ)
    (ht : ∀ x w, x≠w → T < (cn G x w).card → w∈support x)
    (hsep : ∀ i j, i≠j → j≠p i → Disjoint (support (core (.inl i))) (support (core (.inl j))))
    (opts : C → Type*) [∀ i, Fintype (opts i)]
    (raw : ∀ i, opts i → Raw A r) (view : ∀ i, opts i → Bool)
    (size : ∀ i, d ≤ Fintype.card (opts i))
    (rootEq : ∀ i a, (raw i a).root (view i a) = core (.inl i))
    (legal : ∀ i a, (raw i a).Legal G) (sep : ∀ i a, (raw i a).Separated)
    (hload : ∀ i w, (univ.filter (fun a:opts i ↦ w∈diffuse G T (raw i a) (view i a))).card ≤ s)
    (hfew : ∀ i, p i≠i → ∀ a, (marked G T (raw i a) (view i a)).card ≤ 2*q)
    (hsmall : Fintype.card C^2*s*(2*r+1+Fintype.card (C⊕I)) < d)
    (hroom : k+q+Fintype.card (C⊕I)+Fintype.card C ≤ r)
    (hfill : fillBound P L I k ≤ T) : gadget X Y k ⊑ G := by
  classical
  let anc (i:C) (a:opts i) := (raw i a).root (!(view i a))
  let B : Finset A := univ.image core
  have hB : B.card = Fintype.card (C⊕I) := (card_image_of_injective _ hc).trans card_univ
  obtain ⟨a,f,ai,ao,avoid,joint⟩ := Palette.choose_frames p hp (fun i ↦ support (core (.inl i))) B anc
    (fun i a ↦ diffuse G T (raw i a) (view i a)) (fun i a ↦ rigid G T (raw i a) (view i a))
    r q k d s (2*r+1) (fun i a j ↦ frame G T (raw i a) j) size hload
    (fun i a ↦ card_diffuse_union_rigid_le ..) (by rwa [hB])
    (fun i a ↦ anchor_mem_diffuse ..)
    (by intro i a w hw; obtain ⟨hx,hn⟩ := rigid_subset G T (raw i a) hw (sep i a); exact ht _ _ ((rootEq i a) ▸ hx) ((rootEq i a) ▸ hn))
    hsep (fun i a h ↦ (card_rigid_le ..).trans (hfew i (Ne.symm h) a))
    (fun i a j ↦ frame_subset ..) (fun i a j j' hj ↦ frames_disjoint G T (raw i a) (sep i a) hj) (by rwa [hB])
  let S (i:C × Fin k) := frame G T (raw i.1 (a i.1)) (f i.1 i.2)
  refine copy_of_frames X Y core (fun i ↦ anc i (a i)) hc ai ?_ ?_ leg split endWire S ?_ ?_ ?_ ?_
  · intro u i h; exact ao i (mem_image.mpr ⟨u,mem_univ _,h⟩)
  · intro i; simpa only [anc,rootEq] using (legal i (a i)).1 (view i (a i))
  · intro i; dsimp [S,frame]; exact card_image_le.trans ((card_le_univ _).trans_eq Fintype.card_bool)
  · rintro ⟨i,j⟩ ⟨i',j'⟩ h; exact joint i i' j j' (by by_contra! eq; exact h (Prod.ext eq.1 eq.2))
  · rintro ⟨i,j⟩; exact avoid i j
  · rintro ⟨i,j⟩
    apply fillable_of_paths hfill
    simpa only [S,anc,rootEq] using restore_frame G T (raw i (a i)) (legal i (a i)) (view i (a i)) (f i j)

/-- Menus carrying a bound on the reuse of the physical edge token are sufficient:
`count_diffuse_options` bounds every fixed vertex's soft occurrence multiplicity by `T+L₀`. -/
theorem copy_of_menus [Nontrivial (Ctr P L I)] (G : SimpleGraph A)
    (X : I → P) (Y : I → L) (core : C⊕I → A) (hc : Function.Injective core)
    (leg : ∀ e h, G.Adj (core (.inl (.point (X e)))) (core (.inl (.post e h))))
    (split : ∀ e h, G.Adj (core (.inl (.post e h))) (core (.inr e)))
    (endWire : ∀ e, G.Adj (core (.inr e)) (core (.inl (.line (Y e)))))
    (p : C → C) (hp : Function.Involutive p) (support : A → Finset A) (r T k L₀ d q : ℕ)
    (ht : ∀ x w, x≠w → T < (cn G x w).card → w∈support x)
    (hsep : ∀ i j, i≠j → j≠p i → Disjoint (support (core (.inl i))) (support (core (.inl j))))
    (M : ∀i, Menu G r T L₀ d (core (.inl i)) (p i ≠ i))
    (hsmall : Fintype.card C^2*(L₀+T)*(2*r+1+Fintype.card (C⊕I)) < d)
    (hceil : r/2 ≤ 2*q)
    (hroom : k+q+Fintype.card (C⊕I)+Fintype.card C ≤ r)
    (hfill : fillBound P L I k ≤ T) : gadget X Y k ⊑ G := by
  classical
  apply copy_of_diffuse_options G X Y core hc leg split endWire p hp support r T k (L₀+T) d q ht hsep
    (fun i ↦ ((M i).anchors : Set A)) (fun i ↦ (M i).raw) (fun i ↦ (M i).view)
    (fun i ↦ by simpa using (M i).size) (fun i ↦ (M i).root_eq) (fun i ↦ (M i).legal)
    (fun i ↦ (M i).sep) _ (fun i hi a ↦ ((M i).few hi a).trans hceil) hsmall hroom hfill
  intro i w
  apply count_diffuse_options G T _ _ _ L₀ (M i).root_eq _ (M i).legal (M i).load
  intro a b he; exact Subtype.ext (((M i).anc_eq a).symm.trans (he.trans ((M i).anc_eq b)))

end Erdos713.MenuCompletion
