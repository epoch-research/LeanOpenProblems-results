import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Winding from the covering `ℝ → ℝ/ℤ`

The increment of an open path is real. Subtracting the change of endpoint representatives
makes it an integer cochain (`turn`); on a loop it is the winding, independent of the section.
The cochain is useful when a grid boundary has no preferred first vertex or parametrization.
-/

open Set Function Topology
open scoped unitInterval

namespace HN.Winding

noncomputable section

abbrev Torus := UnitAddCircle

/-- The covering projection of period one. -/
def quotient : C(ℝ, Torus) := ⟨(↑), AddCircle.continuous_mk' 1⟩

theorem covering_quotient : IsCoveringMap quotient := AddCircle.isCoveringMap_coe 1

theorem quotient_apply (r : ℝ) : quotient r = (r : Torus) := rfl

@[simp] theorem quotient_add (r s : ℝ) : quotient (r + s) = quotient r + quotient s :=
  AddCircle.coe_add 1 r s

@[simp] theorem quotient_sub (r s : ℝ) : quotient (r - s) = quotient r - quotient s :=
  AddCircle.coe_sub 1 r s

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- Representatives are used algebraically, never as a continuous section. -/
def representative (z : Torus) : ℝ := AddCircle.equivIco (1 : ℝ) 0 z

@[simp] theorem quotient_representative (z : Torus) : quotient (representative z) = z :=
  AddCircle.coe_equivIco

/-- The canonical choice of a lift of an interval map. -/
def lift (γ : C(I, Torus)) : C(I, ℝ) :=
  covering_quotient.liftPath γ (representative (γ 0)) (quotient_representative _).symm

@[simp] theorem quotient_lift (γ : C(I, Torus)) (t : I) : quotient (lift γ t) = γ t :=
  congr_fun (covering_quotient.liftPath_lifts γ _ _) t

@[simp] theorem lift_zero (γ : C(I, Torus)) : lift γ 0 = representative (γ 0) :=
  covering_quotient.liftPath_zero γ _ _

/-- Endpoint displacement of a lifted path. It does not depend on the start lift. -/
def increment (γ : C(I, Torus)) : ℝ := lift γ 1 - lift γ 0

theorem increment_eq_sub_of_lift {γ : C(I, Torus)} {L : C(I, ℝ)}
    (hL : ∀ t, quotient (L t) = γ t) : increment γ = L 1 - L 0 := by
  let D : C(I, ℝ) := ⟨fun t ↦ L t + (representative (γ 0) - L 0), by fun_prop⟩
  have hD : D = lift γ :=
    (covering_quotient.eq_liftPath_iff' (quotient_representative (γ 0)).symm).2 ⟨by
      funext t
      change quotient (L t + (representative (γ 0) - L 0)) = γ t
      rw [quotient_add, quotient_sub, hL, hL, quotient_representative, sub_self, add_zero], by
      change L 0 + (representative (γ 0) - L 0) = representative (γ 0)
      abel⟩
  rw [increment, ← hD]
  change L 1 + _ - (L 0 + _) = L 1 - L 0
  abel

@[simp] theorem increment_quotient_comp (L : C(I, ℝ)) :
    increment (quotient.comp L) = L 1 - L 0 := increment_eq_sub_of_lift fun _ ↦ rfl

@[simp] theorem quotient_increment (γ : C(I, Torus)) :
    quotient (increment γ) = γ 1 - γ 0 := by
  simp only [increment, quotient_sub, quotient_lift]

theorem exists_int_of_quotient_eq_zero {r : ℝ} (h : quotient r = 0) : ∃ n : ℤ, (n : ℝ) = r := by
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp h
  exact ⟨n, by simpa [zsmul_eq_mul] using hn⟩

/-- Integer increment relative to the chosen endpoint representatives. -/
def turn (γ : C(I, Torus)) : ℤ := ⌊increment γ + representative (γ 0) - representative (γ 1)⌋

theorem cast_turn (γ : C(I, Torus)) :
    (turn γ : ℝ) = increment γ + representative (γ 0) - representative (γ 1) := by
  have h : quotient (increment γ + representative (γ 0) - representative (γ 1)) = 0 := by
    simp only [quotient_sub, quotient_add, quotient_increment, quotient_representative]
    abel
  obtain ⟨n, hn⟩ := exists_int_of_quotient_eq_zero h
  rw [turn, ← hn, Int.floor_intCast]

@[simp] theorem increment_const (z : Torus) : increment (.const I z) = 0 := by
  rw [increment_eq_sub_of_lift (γ := .const I z) (L := .const I (representative z))
    (fun _ ↦ quotient_representative z)]
  simp

@[simp] theorem turn_const (z : Torus) : turn (.const I z) = 0 := by simp [turn]

theorem increment_trans {x y z : Torus} (γ : Path x y) (δ : Path y z) :
    increment (γ.trans δ).toContinuousMap = increment γ.toContinuousMap + increment δ.toContinuousMap := by
  let L := lift γ.toContinuousMap
  let M := covering_quotient.liftPath δ.toContinuousMap (L 1)
    (by rw [show quotient (L 1) = γ 1 from quotient_lift _ _]; simp)
  have hM (t : I) : quotient (M t) = δ t := congr_fun (covering_quotient.liftPath_lifts ..) t
  have hM₀ : M 0 = L 1 := covering_quotient.liftPath_zero ..
  let L' : Path (representative x) (L 1) := ⟨L, by simp [L], rfl⟩
  let M' : Path (L 1) (M 1) := ⟨M, hM₀, rfl⟩
  have htrans := increment_eq_sub_of_lift (γ := (γ.trans δ).toContinuousMap)
    (L := (L'.trans M').toContinuousMap) (fun t ↦ by
      simp only [Path.coe_toContinuousMap, Path.trans_apply]
      split_ifs
      · exact quotient_lift γ.toContinuousMap _
      · exact hM _)
  rw [htrans, increment_eq_sub_of_lift (γ := δ.toContinuousMap) (L := M) hM]
  change _ = (L 1 - L 0) + (M 1 - M 0)
  simp only [Path.coe_toContinuousMap, Path.target, Path.source, hM₀]
  rw [show L 0 = representative x by simp [L]]
  abel

theorem turn_trans {x y z : Torus} (γ : Path x y) (δ : Path y z) :
    turn (γ.trans δ).toContinuousMap = turn γ.toContinuousMap + turn δ.toContinuousMap := by
  apply Int.cast_injective (α := ℝ)
  simp only [Int.cast_add, cast_turn, increment_trans, Path.coe_toContinuousMap, Path.source, Path.target]
  abel

theorem increment_symm {x y : Torus} (γ : Path x y) :
    increment γ.symm.toContinuousMap = -increment γ.toContinuousMap := by
  let L := lift γ.toContinuousMap
  let γ' : Path (L 0) (L 1) := ⟨L, rfl, rfl⟩
  have h (t : I) : quotient (γ'.symm t) = γ.symm t := quotient_lift γ.toContinuousMap _
  rw [increment_eq_sub_of_lift (L := γ'.symm.toContinuousMap) h]
  simp only [Path.coe_toContinuousMap, Path.source, Path.target]
  change L 0 - L 1 = -(L 1 - L 0)
  abel

theorem turn_symm {x y : Torus} (γ : Path x y) :
    turn γ.symm.toContinuousMap = -turn γ.toContinuousMap := by
  apply Int.cast_injective (α := ℝ)
  simp only [Int.cast_neg, cast_turn, increment_symm, Path.coe_toContinuousMap, Path.source, Path.target]
  abel

/-- Winding in the positive orientation of `ℝ/ℤ`, for a loop with any basepoint. -/
def winding {x : Torus} (γ : Path x x) : ℤ := turn γ.toContinuousMap

@[simp] theorem cast_winding {x : Torus} (γ : Path x x) :
    (winding γ : ℝ) = increment γ.toContinuousMap := by simp [winding, cast_turn]

@[simp] theorem winding_refl (x : Torus) : winding (Path.refl x) = 0 := turn_const x

theorem winding_trans {x : Torus} (γ δ : Path x x) :
    winding (γ.trans δ) = winding γ + winding δ := turn_trans γ δ

theorem winding_symm {x : Torus} (γ : Path x x) : winding γ.symm = -winding γ := turn_symm γ

/-- View the two families of slices of an interval square as interval maps. -/
def row {Y : Type*} [TopologicalSpace Y] (H : C(I × I, Y)) (s : I) : C(I, Y) :=
  H.comp ((ContinuousMap.const I s).prodMk (ContinuousMap.id I))

def col {Y : Type*} [TopologicalSpace Y] (H : C(I × I, Y)) (t : I) : C(I, Y) :=
  H.comp ((ContinuousMap.id I).prodMk (ContinuousMap.const I t))

@[simp] theorem row_apply {Y : Type*} [TopologicalSpace Y] (H : C(I × I, Y)) (s t : I) :
    row H s t = H (s, t) := rfl

@[simp] theorem col_apply {Y : Type*} [TopologicalSpace Y] (H : C(I × I, Y)) (s t : I) :
    col H t s = H (s, t) := rfl

/-- The boundary cochain of a parameter square telescopes in one real lift. -/
theorem increment_square (H : C(I × I, Torus)) :
    increment (row H 1) - increment (row H 0) = increment (col H 1) - increment (col H 0) := by
  let L := covering_quotient.liftHomotopy H (lift (row H 0))
    (fun t ↦ (quotient_lift (row H 0) t).symm)
  have hL (p : I × I) : quotient (L p) = H p := congr_fun (covering_quotient.liftHomotopy_lifts ..) p
  rw [increment_eq_sub_of_lift (γ := row H 1) (L := row L 1) (fun t ↦ hL (1,t)),
    increment_eq_sub_of_lift (γ := row H 0) (L := row L 0) (fun t ↦ hL (0,t)),
    increment_eq_sub_of_lift (γ := col H 1) (L := col L 1) (fun t ↦ hL (t,1)),
    increment_eq_sub_of_lift (γ := col H 0) (L := col L 0) (fun t ↦ hL (t,0))]
  simp only [row_apply, col_apply]
  abel

theorem turn_square (H : C(I × I, Torus)) :
    turn (row H 1) - turn (row H 0) = turn (col H 1) - turn (col H 0) := by
  apply Int.cast_injective (α := ℝ)
  simp only [Int.cast_sub, cast_turn, row_apply, col_apply]
  have h := increment_square H
  linarith only [h]

/-- Winding is invariant in a homotopy through loops, even with a moving basepoint. -/
theorem winding_eq_of_homotopy {x y : Torus} {γ : Path x x} {δ : Path y y}
    (H : γ.toContinuousMap.Homotopy δ.toContinuousMap) (h : ∀ s, H (s,0) = H (s,1)) :
    winding γ = winding δ := by
  have hr₀ : row H.toContinuousMap 0 = γ.toContinuousMap := ContinuousMap.ext (H.apply_zero)
  have hr₁ : row H.toContinuousMap 1 = δ.toContinuousMap := ContinuousMap.ext (H.apply_one)
  have hc : col H.toContinuousMap 0 = col H.toContinuousMap 1 := ContinuousMap.ext h
  have hs := turn_square H.toContinuousMap
  rw [hr₀, hr₁, hc, sub_self, sub_eq_zero] at hs
  exact hs.symm

variable {X : Type*} [TopologicalSpace X]

/-- A free homotopy of maps preserves the winding on every domain loop. -/
theorem winding_map_eq_of_homotopic {f g : C(X, Torus)} (h : f.Homotopic g) {x : X} (γ : Path x x) :
    winding (γ.map f.continuous) = winding (γ.map g.continuous) := by
  obtain ⟨H⟩ := h
  apply winding_eq_of_homotopy (H.compContinuousMap γ.toContinuousMap)
  intro t
  change H (t, γ 0) = H (t, γ 1)
  rw [γ.source, γ.target]

theorem winding_map_zero_of_nullhomotopic {f : C(X, Torus)} (hf : f.Nullhomotopic) {x : X}
    (γ : Path x x) : winding (γ.map f.continuous) = 0 := by
  obtain ⟨y, hy⟩ := hf
  have h := winding_map_eq_of_homotopic hy γ
  have he : (γ.map (ContinuousMap.const X y).continuous).toContinuousMap = .const I y := by
    ext t; rfl
  unfold winding at h ⊢
  rw [he, turn_const] at h
  exact h

/-- If a continuous logarithm exists, every loop has zero winding. -/
theorem winding_map_zero_of_lift {f : C(X, Torus)} (L : C(X, ℝ)) (h : quotient.comp L = f)
    {x : X} (γ : Path x x) : winding (γ.map f.continuous) = 0 := by
  apply Int.cast_injective (α := ℝ)
  rw [Int.cast_zero, cast_winding,
    increment_eq_sub_of_lift (γ := (γ.map f.continuous).toContinuousMap) (L := L.comp γ.toContinuousMap) (fun t ↦ congrArg (fun g : C(X,Torus) ↦ g (γ t)) h)]
  simp

/-- The lifting criterion stated with winding rather than fundamental groups. It suffices
that loops at a single basepoint have zero winding. -/
theorem exists_real_lift_at [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    (f : C(X, Torus)) (x : X) (r : ℝ) (hr : quotient r = f x)
    (hz : ∀ γ : Path x x, winding (γ.map f.continuous) = 0) :
    ∃! L : C(X, ℝ), L x = r ∧ quotient.comp L = f := by
  have h := covering_quotient.isLocalHomeomorph.existsUnique_continuousMap_lifts f x r hr
    (fun γ hγ ↦ by
      obtain ⟨L, hL, h₀⟩ := covering_quotient.exists_path_lifts (f.comp γ) r (by simp [hγ, hr])
      exact ⟨L, h₀, hL⟩)
    (fun γ δ L M hγ hδ hL hM hLf hMf hend ↦ by
      let α : Path x (γ 1) := ⟨γ, hγ, rfl⟩
      let β : Path x (γ 1) := ⟨δ, hδ, hend.symm⟩
      have hh : increment ((α.trans β.symm).map f.continuous).toContinuousMap = 0 := by
        rw [← cast_winding, hz, Int.cast_zero]
      rw [Path.map_trans, ← Path.map_symm, increment_trans, increment_symm] at hh
      change increment (f.comp γ) + -increment (f.comp δ) = 0 at hh
      rw [increment_eq_sub_of_lift (L := L) (congr_fun hLf),
        increment_eq_sub_of_lift (L := M) (congr_fun hMf), hL, hM] at hh
      linarith only [hh])
  simpa only [← ContinuousMap.coe_comp, DFunLike.coe_fn_eq] using h

theorem exists_real_lift [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    (f : C(X, Torus)) (hz : ∀ (x : X) (γ : Path x x), winding (γ.map f.continuous) = 0) :
    ∃ L : C(X, ℝ), quotient.comp L = f := by
  let x : X := Classical.choice inferInstance
  obtain ⟨L, hL, _⟩ := exists_real_lift_at f x _ (quotient_representative (f x)) (hz x)
  exact ⟨L, hL.2⟩

end
end HN.Winding
