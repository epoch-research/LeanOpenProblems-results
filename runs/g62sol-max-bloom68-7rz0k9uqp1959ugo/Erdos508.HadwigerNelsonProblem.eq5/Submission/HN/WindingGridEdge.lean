import Submission.HN.WindingLift
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.Topology

/-!
# Rectangular path cochains

One may harmlessly assign values even to grid edges that run through the bad set.
To make subdivision exact, extend the horizontal and vertical cochains separately:
on each connected interval of a line in the domain choose a real lift, and use its
integer potential (relative to the section); outside the domain use zero potential.
The choice is immaterial on good edges, where the difference is the actual path turn.
Only uncanceled edges will be used in interpreting a boundary chain.
-/

open Set Topology
open scoped unitInterval

namespace HN.Winding

noncomputable section

variable {X : Type*} [TopologicalSpace X]

/-- Lifting a null homotopy gives a real logarithm, without any local connectedness
assumptions on the source. -/
theorem exists_real_lift_of_nullhomotopic {f : C(X, Torus)} (h : f.Nullhomotopic) :
    ∃ L : C(X, ℝ), quotient.comp L = f := by
  obtain ⟨y, ⟨H⟩⟩ := h
  have h₀ (x : X) : H.symm.toContinuousMap (0,x) = quotient (representative y) :=
    (H.symm.apply_zero x).trans (quotient_representative y).symm
  let M := covering_quotient.liftHomotopy H.symm.toContinuousMap (.const X (representative y)) h₀
  refine ⟨M.comp ((ContinuousMap.const X (1 : I)).prodMk (ContinuousMap.id X)), ?_⟩
  ext x
  exact (congr_fun (covering_quotient.liftHomotopy_lifts _ _ h₀) (1,x)).trans (H.symm.apply_one x)

/-- The integer potential of a point equipped with a chosen real lift of its image. -/
def pointPotential (r : ℝ) : ℤ := ⌊r - representative (quotient r)⌋

theorem cast_pointPotential (r : ℝ) : (pointPotential r : ℝ) = r - representative (quotient r) := by
  obtain ⟨n, hn⟩ := exists_int_of_quotient_eq_zero (r := r - representative (quotient r)) (by simp)
  rw [pointPotential, ← hn, Int.floor_intCast]

theorem turn_eq_potential_sub {γ : C(I, Torus)} {L : C(I, ℝ)}
    (hL : ∀ t, quotient (L t) = γ t) : turn γ = pointPotential (L 1) - pointPotential (L 0) := by
  apply Int.cast_injective (α := ℝ)
  rw [Int.cast_sub, cast_pointPotential, cast_pointPotential, hL, hL, cast_turn, increment_eq_sub_of_lift hL]
  abel

abbrev Plane := ℝ × ℝ

def horizontal (y : ℝ) : C(ℝ, Plane) := ⟨fun x ↦ (x,y), by fun_prop⟩

def vertical (x : ℝ) : C(ℝ, Plane) := ⟨fun y ↦ (x,y), by fun_prop⟩

@[simp] theorem horizontal_apply (y x : ℝ) : horizontal y x = (x,y) := rfl
@[simp] theorem vertical_apply (x y : ℝ) : vertical x y = (x,y) := rfl

/-- The interval path from `a` to `b`, inside an arbitrary set containing that interval. -/
def intervalPath {D : Set ℝ} (a b : ℝ) (h : uIcc a b ⊆ D) : C(I, D) where
  toFun t := ⟨AffineMap.lineMap a b (t : ℝ), h (by
    rw [← segment_eq_uIcc]
    exact lineMap_mem_segment ℝ a b t.2)⟩
  continuous_toFun := (AffineMap.lineMap_continuous.comp continuous_subtype_val).subtype_mk _

@[simp] theorem intervalPath_zero_val {D : Set ℝ} {a b : ℝ} (h : uIcc a b ⊆ D) :
    (intervalPath a b h 0).val = a := AffineMap.lineMap_apply_zero a b

@[simp] theorem intervalPath_one_val {D : Set ℝ} {a b : ℝ} (h : uIcc a b ⊆ D) :
    (intervalPath a b h 1).val = b := AffineMap.lineMap_apply_one a b

private def onLine {U : Set Plane} (f : C(U, Torus)) (line : C(ℝ, Plane)) : C(line ⁻¹' U, Torus) :=
  f.comp ⟨fun x ↦ ⟨line x, x.2⟩, (line.continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- The parametrization of a line segment lying entirely in a domain. -/
def linePath {U : Set Plane} (line : C(ℝ, Plane)) {a b : ℝ} (h : uIcc a b ⊆ line ⁻¹' U) : C(I, U) :=
  (⟨fun x ↦ ⟨line x, x.2⟩, (line.continuous.comp continuous_subtype_val).subtype_mk _⟩ :
    C(line ⁻¹' U, U)).comp (intervalPath a b h)

@[simp] theorem linePath_zero_val {U : Set Plane} {line : C(ℝ, Plane)} {a b : ℝ}
    (h : uIcc a b ⊆ line ⁻¹' U) : (linePath line h 0).val = line a := by
  change line ((intervalPath a b h 0).val) = line a
  rw [intervalPath_zero_val]

@[simp] theorem linePath_one_val {U : Set Plane} {line : C(ℝ, Plane)} {a b : ℝ}
    (h : uIcc a b ⊆ line ⁻¹' U) : (linePath line h 1).val = line b := by
  change line ((intervalPath a b h 1).val) = line b
  rw [intervalPath_one_val]

/-- A good oriented line segment, mapped to the circle. -/
def lineImage {U : Set Plane} (f : C(U, Torus)) (line : C(ℝ, Plane)) {a b : ℝ}
    (h : uIcc a b ⊆ line ⁻¹' U) : C(I, Torus) :=
  (onLine f line).comp (intervalPath a b h)

theorem lineImage_eq_comp {U : Set Plane} (f : C(U,Torus)) (line : C(ℝ,Plane)) {a b : ℝ}
    (h : uIcc a b ⊆ line ⁻¹' U) : lineImage f line h = f.comp (linePath line h) := rfl

/-- An endpoint track under a homotopy. -/
def trace {f g : C(X,Torus)} (H : f.Homotopy g) (x : X) : C(I,Torus) :=
  H.toContinuousMap.comp ((ContinuousMap.id I).prodMk (ContinuousMap.const I x))

theorem turn_comp_difference {f g : C(X,Torus)} (H : f.Homotopy g) (γ : C(I,X)) :
    turn (g.comp γ) - turn (f.comp γ) = turn (trace H (γ 1)) - turn (trace H (γ 0)) := by
  let H' := (H.compContinuousMap γ).toContinuousMap
  have h : turn (row H' 1) - turn (row H' 0) = turn (col H' 1) - turn (col H' 0) := turn_square H'
  have h₀ : row H' 0 = f.comp γ := ContinuousMap.ext (fun t ↦ H.apply_zero (γ t))
  have h₁ : row H' 1 = g.comp γ := ContinuousMap.ext (fun t ↦ H.apply_one (γ t))
  rw [h₀,h₁] at h
  exact h


private def componentMap {D : Set ℝ} (g : C(D, Torus)) (C₀ : Set ℝ) (h₀ : C₀ ⊆ D) : C(C₀, Torus) :=
  g.comp ⟨fun x ↦ ⟨x, h₀ x.2⟩, continuous_subtype_val.subtype_mk _⟩

private theorem exists_lift_interval {D : Set ℝ} (g : C(D, Torus)) (C₀ : Set ℝ) (h₀ : C₀ ⊆ D)
    (hc : IsPreconnected C₀) (hn : C₀.Nonempty) :
    ∃ L : C(C₀, ℝ), quotient.comp L = componentMap g C₀ h₀ := by
  let : ContractibleSpace C₀ := (hc.convex).contractibleSpace hn
  apply exists_real_lift_of_nullhomotopic
  simpa using (id_nullhomotopic C₀).comp_right (componentMap g C₀ h₀)

private def lineLift {D : Set ℝ} (g : C(D, Torus)) (C₀ : Set ℝ) (h₀ : C₀ ⊆ D)
    (hc : IsPreconnected C₀) (hn : C₀.Nonempty) : C(C₀, ℝ) :=
  (exists_lift_interval g C₀ h₀ hc hn).choose

private theorem quotient_lineLift {D : Set ℝ} (g : C(D, Torus)) (C₀ : Set ℝ) (h₀ : C₀ ⊆ D)
    (hc : IsPreconnected C₀) (hn : C₀.Nonempty) (x : C₀) :
    quotient (lineLift g C₀ h₀ hc hn x) = g ⟨x, h₀ x.2⟩ :=
  congrArg (fun f : C(C₀,Torus) ↦ f x) (exists_lift_interval g C₀ h₀ hc hn).choose_spec

private def componentPotential {D : Set ℝ} (g : C(D, Torus)) (x : ℝ) : ℤ := by
  classical
  exact if h : x ∈ D then
    pointPotential (lineLift g (connectedComponentIn D x) (connectedComponentIn_subset _ _)
      isPreconnected_connectedComponentIn ⟨x, mem_connectedComponentIn h⟩ ⟨x, mem_connectedComponentIn h⟩)
    else 0

private theorem componentPotential_eq {D C₀ : Set ℝ} (g : C(D, Torus)) {x : ℝ}
    (h : x ∈ D) (hC : connectedComponentIn D x = C₀) (h₀ : C₀ ⊆ D)
    (hc : IsPreconnected C₀) (hx : x ∈ C₀) :
    componentPotential g x = pointPotential (lineLift g C₀ h₀ hc ⟨x,hx⟩ ⟨x,hx⟩) := by
  subst C₀
  rw [componentPotential, dif_pos h]

private theorem turn_on_interval {D : Set ℝ} (g : C(D, Torus)) {a b : ℝ}
    (h : uIcc a b ⊆ D) : turn (g.comp (intervalPath a b h)) =
      componentPotential g b - componentPotential g a := by
  have ha : a ∈ D := h left_mem_uIcc
  have hb : b ∈ D := h right_mem_uIcc
  let C₀ := connectedComponentIn D a
  have h₀ : C₀ ⊆ D := connectedComponentIn_subset _ _
  have hc : IsPreconnected C₀ := isPreconnected_connectedComponentIn
  have hseg : uIcc a b ⊆ C₀ := (isPreconnected_Icc).subset_connectedComponentIn left_mem_uIcc h
  have hCa : a ∈ C₀ := hseg left_mem_uIcc
  have hCb : b ∈ C₀ := hseg right_mem_uIcc
  let L := lineLift g C₀ h₀ hc ⟨a,hCa⟩
  have hl (t : I) : quotient ((L.comp (intervalPath a b hseg)) t) = (g.comp (intervalPath a b h)) t :=
    quotient_lineLift g C₀ h₀ hc _ _
  rw [turn_eq_potential_sub hl,
    componentPotential_eq g ha rfl h₀ hc hCa,
    componentPotential_eq g hb (connectedComponentIn_eq hCb).symm h₀ hc hCb]
  congr 2 <;> apply congrArg L <;> apply Subtype.ext <;> simp

/-- Any assignment of integer vertex values along horizontal and vertical lines.
The two potentials need not coincide: the only required values are the differences
on good segments. -/
structure RectCochain where
  horizontalPotential : ℝ → ℝ → ℤ
  verticalPotential : ℝ → ℝ → ℤ

def RectCochain.h (d : RectCochain) (y a b : ℝ) : ℤ := d.horizontalPotential y b - d.horizontalPotential y a

def RectCochain.v (d : RectCochain) (x a b : ℝ) : ℤ := d.verticalPotential x b - d.verticalPotential x a

/-- Counterclockwise evaluation, right and top using opposite signs. -/
def RectCochain.rect (d : RectCochain) (a b c e : ℝ) : ℤ :=
  d.h c a b + d.v b c e - d.h e a b - d.v a c e

theorem RectCochain.rect_split_x (d : RectCochain) (a m b c e : ℝ) :
    d.rect a b c e = d.rect a m c e + d.rect m b c e := by
  unfold RectCochain.rect RectCochain.h RectCochain.v
  abel

theorem RectCochain.rect_split_y (d : RectCochain) (a b c m e : ℝ) :
    d.rect a b c e = d.rect a b c m + d.rect a b m e := by
  unfold RectCochain.rect RectCochain.h RectCochain.v
  abel

/-- Subtract a vertex coboundary from both line directions. -/
def RectCochain.subVertex (d : RectCochain) (u : Plane → ℤ) : RectCochain :=
  ⟨fun y x ↦ d.horizontalPotential y x - u (x,y), fun x y ↦ d.verticalPotential x y - u (x,y)⟩

theorem RectCochain.subVertex_rect (d : RectCochain) (u : Plane → ℤ) (a b c e : ℝ) :
    (d.subVertex u).rect a b c e = d.rect a b c e := by
  simp only [RectCochain.rect, RectCochain.h, RectCochain.v, RectCochain.subVertex]
  abel

/-- Extend the actual path-turn cochain on good edges. -/
def rectCochain {U : Set Plane} (f : C(U, Torus)) : RectCochain :=
  ⟨fun y ↦ componentPotential (onLine f (horizontal y)),
    fun x ↦ componentPotential (onLine f (vertical x))⟩

theorem rectCochain_h {U : Set Plane} (f : C(U, Torus)) {y a b : ℝ}
    (h : uIcc a b ⊆ horizontal y ⁻¹' U) : (rectCochain f).h y a b = turn (lineImage f (horizontal y) h) :=
  (turn_on_interval (onLine f (horizontal y)) h).symm

theorem rectCochain_v {U : Set Plane} (f : C(U, Torus)) {x a b : ℝ}
    (h : uIcc a b ⊆ vertical x ⁻¹' U) : (rectCochain f).v x a b = turn (lineImage f (vertical x) h) :=
  (turn_on_interval (onLine f (vertical x)) h).symm

/-- A rectangle missing the bad set contributes zero to the boundary evaluation. -/
theorem rectCochain_rect_zero {U : Set Plane} (f : C(U, Torus)) {a b c e : ℝ}
    (h : uIcc a b ×ˢ uIcc c e ⊆ U) : (rectCochain f).rect a b c e = 0 := by
  let H : C(I × I, Torus) := f.comp ⟨fun st ↦ ⟨((intervalPath a b Subset.rfl st.1).val,
    (intervalPath c e Subset.rfl st.2).val), h ⟨(intervalPath a b Subset.rfl st.1).2,
      (intervalPath c e Subset.rfl st.2).2⟩⟩, by fun_prop⟩
  have hv₀ : uIcc c e ⊆ vertical a ⁻¹' U := fun y hy ↦ h ⟨left_mem_uIcc,hy⟩
  have hv₁ : uIcc c e ⊆ vertical b ⁻¹' U := fun y hy ↦ h ⟨right_mem_uIcc,hy⟩
  have hh₀ : uIcc a b ⊆ horizontal c ⁻¹' U := fun x hx ↦ h ⟨hx,left_mem_uIcc⟩
  have hh₁ : uIcc a b ⊆ horizontal e ⁻¹' U := fun x hx ↦ h ⟨hx,right_mem_uIcc⟩
  have hbottom : row H 0 = lineImage f (vertical a) hv₀ := by
    ext t
    apply congrArg f
    apply Subtype.ext
    change ((intervalPath a b Subset.rfl 0).val, (intervalPath c e Subset.rfl t).val) =
      (a, (intervalPath c e hv₀ t).val)
    rw [intervalPath_zero_val]
    rfl
  have htop : row H 1 = lineImage f (vertical b) hv₁ := by
    ext t
    apply congrArg f
    apply Subtype.ext
    change ((intervalPath a b Subset.rfl 1).val, (intervalPath c e Subset.rfl t).val) =
      (b, (intervalPath c e hv₁ t).val)
    rw [intervalPath_one_val]
    rfl
  have hleft : col H 0 = lineImage f (horizontal c) hh₀ := by
    ext t
    apply congrArg f
    apply Subtype.ext
    change ((intervalPath a b Subset.rfl t).val, (intervalPath c e Subset.rfl 0).val) =
      ((intervalPath a b hh₀ t).val, c)
    rw [intervalPath_zero_val]
    rfl
  have hright : col H 1 = lineImage f (horizontal e) hh₁ := by
    ext t
    apply congrArg f
    apply Subtype.ext
    change ((intervalPath a b Subset.rfl t).val, (intervalPath c e Subset.rfl 1).val) =
      ((intervalPath a b hh₁ t).val, e)
    rw [intervalPath_one_val]
    rfl
  have he := turn_square H
  rw [hbottom, htop, hleft, hright, ← rectCochain_v f hv₀, ← rectCochain_v f hv₁,
    ← rectCochain_h f hh₀, ← rectCochain_h f hh₁] at he
  unfold RectCochain.rect
  omega

end
end HN.Winding
