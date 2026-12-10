import Submission.GaugeDiagram
import Submission.PairedFront

/-! # Three proper split sites determine one bilinear relation up to scaling -/
namespace Erdos104.ThreeForms
open Finset PairedFront GaugeLayer
variable {F : Type*} [Field F]

lemma quad_smul (t : F) (c : Fin 4 → F) (x y : F) : quad (t • c) x y = t*quad c x y := by
  simp only [quad,Pi.smul_apply,smul_eq_mul]; ring

private def eval (x y : Fin 3 → F) : (Fin 4 → F) →ₗ[F] (Fin 3 → F) where
  toFun c i := quad c (x i) (y i)
  map_add' c d := by ext i; simp only [quad,Pi.add_apply]; ring
  map_smul' t c := by ext i; exact quad_smul t c (x i) (y i)

private def prodForm (s t : F) : Fin 4 → F := ![1,-t,-s,s*t]
private lemma quad_prod (s t x y : F) : quad (prodForm s t) x y = (x-s)*(y-t) := by
  simp [prodForm,quad]; ring

/-- The two unused rows can be killed in different coordinates, while the indicated
one gets an arbitrary prescribed nonzero or zero evaluation. -/
private lemma onto (x y : Fin 3 → F) (hx : Function.Injective x) (hy : Function.Injective y) :
    Function.Surjective (eval x y) := by
  classical
  have jn : ∀i : Fin 3, i ≠ i+1 := by decide
  have kn : ∀i : Fin 3, i ≠ i+2 := by decide
  have exhaust : ∀i z : Fin 3, z=i ∨ z=i+1 ∨ z=i+2 := by decide
  let N (i : Fin 3) := (x i - x (i+1))*(y i-y (i+2))
  have hn (i) : N i ≠ 0 := mul_ne_zero (sub_ne_zero.mpr (hx.ne (jn i))) (sub_ne_zero.mpr (hy.ne (kn i)))
  let A (i : Fin 3) (t : F) := (t / N i) • prodForm (x (i+1)) (y (i+2))
  have calcA (i : Fin 3) (t : F) : eval x y (A i t) = Pi.single i t := by
    funext k
    change quad ((t / N i) • _) (x k) (y k) = _
    rw [quad_smul,quad_prod,Pi.single_apply]
    rcases exhaust i k with h|h|h <;> subst k
    · rw [if_pos rfl]; change (t/N i)*N i=t; exact div_mul_cancel₀ t (hn i)
    · simp [(jn i).symm]
    · simp [(kn i).symm]
  intro f
  refine ⟨∑ i, A i (f i),?_⟩
  rw [map_sum]; simp_rw [calcA]
  funext i
  rw [Finset.sum_apply,Finset.sum_pi_single]; simp

/-- Any relation on three proper sites is proportional to a given nonzero one.
No reality or circle hypothesis is needed, only distinctness in both projections. -/
theorem proportional (x y : Fin 3 → F) (hx : Function.Injective x) (hy : Function.Injective y)
    (c d : Fin 4 → F) (hc : c≠0) (Hc : ∀i, quad c (x i) (y i)=0) (Hd : ∀i, quad d (x i) (y i)=0) :
    ∃ t : F, t • c = d := by
  let L := eval x y
  have hr : L.range = ⊤ := LinearMap.range_eq_top.mpr (onto x y hx hy)
  have hh := L.finrank_range_add_finrank_ker
  rw [hr,finrank_top,Module.finrank_pi,Module.finrank_pi] at hh
  simp only [Fintype.card_fin] at hh
  let C : L.ker := ⟨c,LinearMap.mem_ker.mpr (funext Hc)⟩
  let B : L.ker := ⟨d,LinearMap.mem_ker.mpr (funext Hd)⟩
  have hC : C ≠ 0 := fun e ↦ hc (congrArg Subtype.val e)
  obtain ⟨t,ht⟩ := (finrank_eq_one_iff_of_nonzero' (K:=F) C hC).mp (by omega) B
  exact ⟨t,congrArg Subtype.val ht⟩

variable {I E : Type*} (D : Diagram F I E)
/-- The normalized relation of the unit hyperbola centered at an actual marked center. -/
def unitForm (e : E) : Fin 4 → F := ![1,-D.W e,-D.Z e,D.Z e*D.W e-1]

lemma unit_ne (e : E) : unitForm D e ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)

lemma unit_inc (e : E) (i : Fin 3) : quad (unitForm D e) (D.z (D.site e i)) (D.w (D.site e i))=0 := by
  simp only [quad,unitForm,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
  linear_combination D.inc e i

/-- If two original proper triples have a common bilinear support then their centers agree. -/
theorem same_center (c : Fin 4 → F) (hc : c≠0) {e f : E}
    (he : ∀i, quad c (D.z (D.site e i)) (D.w (D.site e i))=0)
    (hf : ∀i, quad c (D.z (D.site f i)) (D.w (D.site f i))=0) :
    (D.Z e, D.W e) = (D.Z f,D.W f) := by
  have prop (e' : E) (hs : ∀i, quad c (D.z (D.site e' i)) (D.w (D.site e' i))=0) :=
    proportional (D.z ∘ D.site e') (D.w ∘ D.site e') (D.z_inj.comp (D.site_inj e')) (D.w_inj.comp (D.site_inj e'))
      (unitForm D e') c (unit_ne D e') (unit_inc D e') hs
  obtain ⟨r,hr⟩ := prop e he
  obtain ⟨s,hs⟩ := prop f hf
  have hne : r ≠ 0 := by rintro rfl; exact hc (by simpa using hr.symm)
  have hrs := hr.trans hs.symm
  have h0 : r*1=s*1 := congrFun hrs 0
  have hr' : r=s := by simpa using h0
  subst s
  have hZ : r*(-D.Z e) = r*(-D.Z f) := congrFun hrs 2
  have hW : r*(-D.W e) = r*(-D.W f) := congrFun hrs 1
  exact Prod.ext (neg_inj.mp (mul_left_cancel₀ hne hZ)) (neg_inj.mp (mul_left_cancel₀ hne hW))

end Erdos104.ThreeForms
