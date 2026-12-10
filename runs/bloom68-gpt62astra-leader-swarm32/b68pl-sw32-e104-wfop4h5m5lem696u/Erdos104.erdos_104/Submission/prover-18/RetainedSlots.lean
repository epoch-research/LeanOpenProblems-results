import Submission.CurveDiagram
import Submission.MarkedPocket

/-! # Keeping the original slot order and ordinary center labels through the pencil -/

noncomputable section
namespace Erdos104.CurveDiagram
open Finset MarkedPocket HeightFrame
open scoped ComplexConjugate

variable {F V R E : Type*} [Field F] [DecidableEq V] {T : Finset (Finset V)}

/-- Turn an original separately labeled center roster, with its original endpoint
ordering, into the enumerations used by the high-chord diagram. -/
def slotsOfEquiv (ρ : E ≃ T) (f : E→Fin 3→V) (hf : ∀e, Function.Injective (f e))
    (hrow : ∀e, (ρ e).val=slots f e) : Slots T := fun t ↦ by
  let g : Fin 3→t.val := fun k ↦ ⟨f (ρ.symm t) k,by
    rw [←ρ.apply_symm_apply t,hrow]; exact mem_slots.mpr ⟨k,by simp⟩⟩
  refine Equiv.ofBijective g ⟨fun a b h ↦ hf _ (congrArg Subtype.val h),?_⟩
  rintro ⟨j,hj⟩
  have hr := hrow (ρ.symm t)
  rw [ρ.apply_symm_apply] at hr; rw [hr] at hj
  obtain ⟨k,hk⟩ := mem_slots.mp hj
  exact ⟨k,Subtype.ext hk⟩

lemma slotsOfEquiv_eq (ρ : E ≃ T) (f : E→Fin 3→V) (hf : ∀e, Function.Injective (f e))
    (hr : ∀e, (ρ e).val=slots f e) (e : E) (k) :
    ((slotsOfEquiv ρ f hf hr (ρ e) k).val : V) = f e k := by
  change f (ρ.symm (ρ e)) k=f e k
  rw [ρ.symm_apply_apply]

variable {idx : R→Fin 3→V} {H U₀ n d} (A : Selection (slots idx) H U₀ n d)

def nativeSlots (hj : ∀ e∈H, Function.Injective (idx e)) : Slots A.T :=
  slotsOfEquiv A.rho A.localSlot (fun e _ _ hk ↦ hj e.val (A.centers e.2) (congrArg Subtype.val hk)) A.rho_slots

lemma nativeSlots_eq (hj : ∀e∈H, Function.Injective (idx e)) (e : A.O) (k) :
    (((nativeSlots A hj (A.rho e) k).val : A.U) : V) = idx e.val k :=
  congrArg Subtype.val (slotsOfEquiv_eq A.rho A.localSlot _ A.rho_slots e k)

/-- The field-site array and the ordinary evaluation may still use the old center
labels; identify them only at the end. The same chart ring certifies all four arrays. -/
def Ordinary.of_records {V R F : Type*} [Field F] {x : V→Pt F} {T : Finset (Finset V)} {q : Finset V→Pt F}
    (ρ : R ≃ T) (S : Subring F) (ev : S →+* ℂ) (p : V→ℂ) (c : R→ℂ) (hp : Function.Injective p) (hc : Function.Injective c)
    (hz : ∀i, ∃ t:S, (t:F)=(x i).1 ∧ ev t=p i) (hw : ∀i, ∃ t:S, (t:F)=(x i).2 ∧ ev t=conj (p i))
    (hZ : ∀e, ∃ t:S, (t:F)=(q (ρ e).val).1 ∧ ev t=c e) (hW : ∀e, ∃ t:S, (t:F)=(q (ρ e).val).2 ∧ ev t=conj (c e)) :
    Ordinary x T q := by
  let el : RationalSnapshot.Snapshot F ℂ := ⟨S,ev⟩
  have help (z : F) (b : ℂ) (h : ∃t:S,(t:F)=z ∧ ev t=b) : el.Supports z b := by
    obtain ⟨t,rfl,ht⟩ := h; exact ⟨t.2,ht⟩
  refine ⟨el,p,c ∘ ρ.symm,hp,hc.comp ρ.symm.injective,fun i ↦ help _ _ (hz i),fun i ↦ help _ _ (hw i),?_,?_⟩
  · intro e; exact help _ _ (by simpa only [Function.comp_apply,ρ.apply_symm_apply] using hZ (ρ.symm e))
  · intro e; exact help _ _ (by simpa only [Function.comp_apply,ρ.apply_symm_apply] using hW (ρ.symm e))

end Erdos104.CurveDiagram
