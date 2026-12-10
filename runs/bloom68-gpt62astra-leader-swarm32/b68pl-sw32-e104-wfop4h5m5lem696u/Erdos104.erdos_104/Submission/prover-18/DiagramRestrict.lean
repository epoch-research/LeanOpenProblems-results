import Submission.SortedFront

/-! Genuine subdiagrams with selected common slot order, without any TC assumptions. -/
noncomputable section
namespace Erdos104.GaugeLayer.Diagram
open Finset
attribute [local instance] Classical.decEq Classical.propDecidable
variable {F I E Γ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ] (D : Diagram F I E)

def restrictTo (S : Finset I) (B : Finset E) (h : ∀ e ∈ B, ∀ a, D.site e a ∈ S) (σ : Equiv.Perm (Fin 3)) :
    Diagram F S B := {
  z := fun i => D.z i.val, w := fun i => D.w i.val
  z_inj := D.z_inj.comp Subtype.val_injective, w_inj := D.w_inj.comp Subtype.val_injective
  Z := fun e => D.Z e.val, W := fun e => D.W e.val
  site e a := ⟨D.site e.val (σ a), h e.val e.prop _⟩
  site_inj e a b he := σ.injective (D.site_inj e.val (congrArg Subtype.val he))
  inc e a := D.inc e.val (σ a) }

variable (S : Finset I) (B : Finset E) (h : ∀ e ∈ B, ∀ a, D.site e a ∈ S) (σ : Equiv.Perm (Fin 3))

def Ordinary.restrictTo (o : D.Ordinary) : (D.restrictTo S B h σ).Ordinary where
  p := fun i => o.p i.val
  q := fun e => o.q e.val
  p_inj := o.p_inj.comp Subtype.val_injective
  q_inj := o.q_inj.comp Subtype.val_injective
  hit e a := o.hit e.val (σ a)

theorem restrict_color (f : I → Fin 3) (hp : ∀ e ∈ B, D.ProperColor f e) :
    ∀ e, (D.restrictTo S B h σ).ProperColor (fun i => σ.symm (f i.val)) e := by
  intro e a; change σ.symm (f (D.site e.val (σ a))) = a
  rw [hp e.val e.prop (σ a),σ.symm_apply_apply]

theorem restrict_cap [Fintype E] {K : ℕ} (hc : D.PairCap K) : (D.restrictTo S B h σ).PairCap K := by
  intro a b hab i j
  let P (e:E) := D.site e (σ a) = i.val ∧ D.site e (σ b) = j.val
  have he (e:B) : χ ((D.restrictTo S B h σ).site e a = i ∧ (D.restrictTo S B h σ).site e b = j) = χ (P e.val) := by
    congr 1; apply propext; simp only [restrictTo,P,Subtype.ext_iff]
  simp_rw [he]; rw [sum_coe_sort B (fun e => χ (P e))]
  exact (sum_le_sum_of_subset (subset_univ _)).trans (hc _ _ (σ.injective.ne hab) i j)

/-- Use as an actual `Equiv.Perm` so site injections and role colors are correctly
transported, including combined nontrivial exchanges and three-cycles. -/
def orderPerm (a b c : Fin 3) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : Equiv.Perm (Fin 3) := by
  let f : Fin 3 → Fin 3 := ![a,b,c]
  apply Equiv.ofBijective f
  apply Finite.injective_iff_bijective.mp
  intro i j
  fin_cases i <;> fin_cases j <;> simp_all [f,Ne.symm]

lemma orderPerm_apply (a b c:Fin 3) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    (orderPerm a b c ab ac bc 0,orderPerm a b c ab ac bc 1,orderPerm a b c ab ac bc 2) = (a,b,c) := rfl

end Erdos104.GaugeLayer.Diagram
