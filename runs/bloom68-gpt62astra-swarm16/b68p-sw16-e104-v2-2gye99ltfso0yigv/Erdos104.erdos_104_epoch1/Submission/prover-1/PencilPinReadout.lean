import Submission.PencilFunctionField
import Submission.SimultaneousSupport

/-! Small consumer adapters for the flat f286/f308 release. `splitSite` is a *single*
Gaussian element. The pair used as a pin in split coordinates consists of it and its conjugate. -/

open Erdos104.Gaussian
open scoped Erdos104.Gaussian

namespace Erdos104.Pencil.CommonLine
variable {k U : Type*} [Field k] [Field U] [LinearOrder U] [IsStrictOrderedRing U] [Algebra k U]
  {F : IntermediateField k U} (p : CommonLine F)

/-- The split pair supplied to a function-field pin theorem for an actual Cartesian point. -/
def site (a : F × F) : p.K × p.K := (p.splitSite a, bar p.L (p.splitSite a))

@[simp] theorem first_splitSite (a : F × F) : p.first (p.splitSite a) =
    (⟨(a.1 : U), (a.2 : U)⟩ : G U) := rfl

@[simp] theorem first_bar (z : p.K) : p.first (bar p.L z) = bar U (p.first z) :=
  complexify_bar (p.L.val.restrictScalars p.B).toRingHom z

@[simp] theorem first_site_fst (a : F × F) : p.first (p.site a).1 =
    (⟨(a.1 : U), (a.2 : U)⟩ : G U) := rfl

@[simp] theorem first_site_snd (a : F × F) : p.first (p.site a).2 =
    bar U (⟨(a.1 : U), (a.2 : U)⟩ : G U) := p.first_bar (p.splitSite a)

omit [LinearOrder U] [IsStrictOrderedRing U] in
/-- Both projections remain injective on a pool such as `CapturedReal.RawTower.pin`. -/
theorem pin_projections {ι : Type*} (pins : ι ↪ F × F) :
    Function.Injective (Prod.fst ∘ p.site ∘ pins) ∧
    Function.Injective (Prod.snd ∘ p.site ∘ pins) :=
  ⟨p.splitSite_injective.comp pins.injective,
    ((bar p.L).injective.comp p.splitSite_injective).comp pins.injective⟩

end Erdos104.Pencil.CommonLine

namespace Erdos104.SupportAvoid
open StarSupport
variable {T V E : Type*} [Field T] [LinearOrder T] [IsStrictOrderedRing T]
  [Fintype V] [Fintype E] {s : E → Fin 3 → V} {d m : ℕ}

/-- Apply `card_hits` without changing the caller's site/edge types (e.g. two Finset subtypes). -/
theorem card_hits_fintype (h : OneRole T d (Fintype.card V) m) (a : Drawing T V E s)
    (j : Fin 3) (q : Cartesian.P (G T)) (hq : q ≠ 0) (hd : q.totalDegree ≤ d) :
    (hits a j q).card ≤ m := by
  classical
  let v := Fintype.equivFin V
  let e := Fintype.equivFin E
  let slots := fun i j ↦ v (s (e.symm i) j)
  let b : Drawing T _ _ slots := {
    site := a.site ∘ v.symm
    center := a.center ∘ e.symm
    injSite := a.injSite.comp v.symm.injective
    injCenter := a.injCenter.comp e.symm.injective
    diffSlots i := v.injective.comp (a.diffSlots (e.symm i))
    unit i l := by simpa [slots] using a.unit (e.symm i) l }
  refine (Finset.card_le_card_of_injOn e ?_ e.injective.injOn).trans (card_hits h b j q hq hd)
  intro i hi
  apply (mem_hits ..).mpr
  simpa [affix, b, slots] using (mem_hits ..).mp hi

open Classical in
/-- The same fixed polynomial, with its supported slot allowed to depend on the actual edge. -/
theorem card_any_hits_fintype (h : OneRole T d (Fintype.card V) m) (a : Drawing T V E s)
    (q : Cartesian.P (G T)) (hq : q ≠ 0) (hd : q.totalDegree ≤ d) :
    (Finset.univ.biUnion (fun j : Fin 3 ↦ hits a j q)).card ≤ 3 * m := by
  calc
    _ ≤ ∑ j : Fin 3, (hits a j q).card := Finset.card_biUnion_le
    _ ≤ ∑ _ : Fin 3, m := Finset.sum_le_sum (fun j _ ↦ card_hits_fintype h a j q hq hd)
    _ = _ := by simp

end Erdos104.SupportAvoid

namespace Erdos104.Pencil.CommonLine
open StarSupport SupportAvoid MvPolynomial
variable {k U : Type*} [Field k] [Field U] [LinearOrder U] [IsStrictOrderedRing U] [Algebra k U]
  {F : IntermediateField k U} (p : CommonLine F)

open Classical in
/-- Bound actual centers whose *first* snapshot hits a fixed nonzero split polynomial in
at least one of its three slots. The drawing itself has coordinates in the captured field `F`,
not `U`; the OneRole cap is in `U` (use `oneRole_germ u h` for `U` a real ultrapower). -/
theorem card_first_hits {V E : Type*} [Fintype V] [Fintype E] {s : E → Fin 3 → V} {d m : ℕ}
    (h : OneRole U d (Fintype.card V) m) (a : Drawing F V E s) (q : Cartesian.P (G U))
    (hq : q ≠ 0) (hd : q.totalDegree ≤ d) :
    (Finset.univ.filter fun e ↦ ∃ j, let z := p.site (a.site (s e j));
      eval ![p.first z.1, p.first z.2] q = 0).card ≤ 3 * m := by
  let b : Drawing U V E s := {
    site i := ((a.site i).1.val, (a.site i).2.val)
    center i := ((a.center i).1.val, (a.center i).2.val)
    injSite _ _ h := a.injSite (Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h)))
    injCenter _ _ h := a.injCenter (Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h)))
    diffSlots := a.diffSlots
    unit i j := congrArg Subtype.val (a.unit i j) }
  refine (Finset.card_le_card ?_).trans (card_any_hits_fintype h b q hq hd)
  intro e he
  obtain ⟨j,hj⟩ := (Finset.mem_filter.mp he).2
  exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, (mem_hits ..).mpr hj⟩

end Erdos104.Pencil.CommonLine
