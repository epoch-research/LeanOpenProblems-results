import Submission.DensificationRooted

/-!
# Rooted powers commute with universal-vertex densification

The reduced power has the same vertices as the full densification of the
old power, up to a canonical relabeling.  Its edges are only a subset:
root-root edges have deliberately been deleted.  This is the correct
monotonicity direction for transferring an upper bound.
-/

open Finset SimpleGraph
open scoped Classical
open E571RootedPower

namespace E571Densification

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- Relabel the rooted power of the reduced extension as the densification
of the rooted power.  The new universal vertices are shared roots. -/
noncomputable def powerForward (U : Finset W) (t p : ℕ) :
    E571RootedPower.Vertex (oldSet U t) p → Vertex (E571RootedPower.Vertex U p) t
  | .inl ⟨.inl w, hw⟩ => .inl (.inl ⟨w, by simpa using hw⟩)
  | .inl ⟨.inr (b,i), _⟩ => .inr (b,i)
  | .inr (j, ⟨.inl w, hw⟩) => .inl (.inr (j, ⟨w, by simpa using hw⟩))
  | .inr (_, ⟨.inr (b,i), hw⟩) => False.elim ((mem_oldSet_new U t b i) hw)

/-- Inverse relabeling. -/
noncomputable def powerBackward (U : Finset W) (t p : ℕ) :
    Vertex (E571RootedPower.Vertex U p) t → E571RootedPower.Vertex (oldSet U t) p
  | .inl (.inl ⟨w, hw⟩) => .inl ⟨.inl w, by simpa using hw⟩
  | .inl (.inr (j, ⟨w, hw⟩)) => .inr (j, ⟨.inl w, by simpa using hw⟩)
  | .inr (b,i) => .inl ⟨.inr (b,i), mem_oldSet_new U t b i⟩

@[simp] theorem powerBackward_forward (U : Finset W) (t p : ℕ)
    (x : E571RootedPower.Vertex (oldSet U t) p) :
    powerBackward U t p (powerForward U t p x) = x := by
  cases x with
  | inl x =>
    rcases x with ⟨x,hx⟩
    cases x with
    | inl w => rfl
    | inr z => cases z; rfl
  | inr x =>
    rcases x with ⟨i,⟨x,hx⟩⟩
    cases x with
    | inl w => rfl
    | inr z =>
      rcases z with ⟨b,j⟩
      exact False.elim ((mem_oldSet_new U t b j) hx)

@[simp] theorem powerForward_backward (U : Finset W) (t p : ℕ)
    (x : Vertex (E571RootedPower.Vertex U p) t) :
    powerForward U t p (powerBackward U t p x) = x := by
  cases x with
  | inl x =>
    cases x with
    | inl x => rcases x with ⟨w,hw⟩; rfl
    | inr x => rcases x with ⟨i,⟨w,hw⟩⟩; rfl
  | inr x => cases x; rfl

/-- Vertex-level commutation of densification and rooted powering. -/
noncomputable def powerVertexEquiv (U : Finset W) (t p : ℕ) :
    E571RootedPower.Vertex (oldSet U t) p ≃ Vertex (E571RootedPower.Vertex U p) t where
  toFun := powerForward U t p
  invFun := powerBackward U t p
  left_inv := powerBackward_forward U t p
  right_inv := powerForward_backward U t p

@[simp] theorem powerForward_copy_old (U : Finset W) (t p : ℕ) (i : Fin p) (w : W) :
    powerForward U t p (vertexCopy (oldSet U t) p i (.inl w)) =
      .inl (vertexCopy U p i w) := by
  by_cases hw : w ∈ U
  · rw [vertexCopy_nonroot (oldSet U t) p i (.inl w) (by simpa using hw),
      vertexCopy_nonroot U p i w hw]
    rfl
  · rw [vertexCopy_root (oldSet U t) p i (.inl w) (by simpa using hw),
      vertexCopy_root U p i w hw]
    rfl

@[simp] theorem powerForward_copy_new (U : Finset W) (t p : ℕ) (i : Fin p)
    (b : Bool) (j : Fin t) :
    powerForward U t p (vertexCopy (oldSet U t) p i (.inr (b,j))) = .inr (b,j) := by
  rw [vertexCopy_root (oldSet U t) p i (.inr (b,j)) (mem_oldSet_new U t b j)]
  rfl

end E571Densification

namespace E571Densification

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- Colour a powered vertex by the colour of the old vertex that it folds to. -/
def poweredSide (c : W → Bool) (U : Finset W) (p : ℕ) :
    E571RootedPower.Vertex U p → Bool := fun x => c (E571RootedPower.fold U p x)

/-- This really is a proper colouring of the old rooted power. -/
theorem poweredSide_proper (F : SimpleGraph W) (c : W → Bool) (U : Finset W) (p : ℕ)
    (hc : ∀ ⦃x y⦄, F.Adj x y → c x ≠ c y) :
    ∀ ⦃x y⦄, (E571RootedPower.graph F U p).Adj x y →
      poweredSide c U p x ≠ poweredSide c U p y := by
  rintro x y ⟨i, a, b, hab, rfl, rfl⟩
  simpa only [poweredSide, fold_vertexCopy] using hc hab

/-- The reduced powered graph embeds in the full densification of the old
power.  This includes `p=0` and `t=0`; no balance is needed. -/
noncomputable def reducedPowerCopy (F : SimpleGraph W) (c : W → Bool) (U : Finset W)
    (t p : ℕ) :
    (E571RootedPower.graph (reduced F c U t) (oldSet U t) p).Copy
      (graph (E571RootedPower.graph F U p) (poweredSide c U p) t) := by
  refine ⟨⟨powerVertexEquiv U t p, ?_⟩, (powerVertexEquiv U t p).injective⟩
  rintro x y ⟨i, a, b, hab, rfl, rfl⟩
  change (graph (E571RootedPower.graph F U p) (poweredSide c U p) t).Adj
    (powerForward U t p (vertexCopy (oldSet U t) p i a))
    (powerForward U t p (vertexCopy (oldSet U t) p i b))
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      rw [powerForward_copy_old, powerForward_copy_old, adj_old_old]
      exact ⟨i, a, b, ((reduced_adj_old_old F c U t a b).mp hab).1, rfl, rfl⟩
    | inr b =>
      rcases b with ⟨color,j⟩
      rw [powerForward_copy_old, powerForward_copy_new, adj_old_new]
      simpa only [poweredSide, fold_vertexCopy] using
        ((reduced_adj_old_new F c U t a color j).mp hab).1
  | inr a =>
    rcases a with ⟨color,i'⟩
    cases b with
    | inl b =>
      rw [powerForward_copy_new, powerForward_copy_old, adj_new_old]
      simpa only [poweredSide, fold_vertexCopy] using
        ((reduced_adj_new_old F c U t color i' b).mp hab).1
    | inr b =>
      rcases b with ⟨color',j⟩
      exact ((reduced_adj_new_new F c U t color color' i' j) hab).elim

/-- Extremal numbers are monotone in the correct direction: a graph
contained in a forbidden graph has no larger extremal number. -/
theorem reducedPower_extremal_le (F : SimpleGraph W) (c : W → Bool) (U : Finset W)
    (t p n : ℕ) :
    SimpleGraph.extremalNumber n (E571RootedPower.graph (reduced F c U t) (oldSet U t) p) ≤
      SimpleGraph.extremalNumber n (graph (E571RootedPower.graph F U p) (poweredSide c U p) t) :=
  (show (E571RootedPower.graph (reduced F c U t) (oldSet U t) p).IsContained
      (graph (E571RootedPower.graph F U p) (poweredSide c U p) t) from
        ⟨reducedPowerCopy F c U t p⟩).extremalNumber_le

/-- A positive disjoint rooted power of a connected graph is connected when
at least one vertex is actually a root. -/
theorem power_connected (F : SimpleGraph W) (U : Finset W) (p : ℕ)
    (hconn : F.Connected) (hp : 0 < p) (hroot : ∃ w, w ∉ U) :
    (E571RootedPower.graph F U p).Connected := by
  obtain ⟨r, hr⟩ := hroot
  let anchor : E571RootedPower.Vertex U p := .inl ⟨r, hr⟩
  have hreach (x : E571RootedPower.Vertex U p) :
      (E571RootedPower.graph F U p).Reachable x anchor := by
    obtain ⟨i, w, rfl⟩ := vertexCopy_covers U p hp x
    have h := (hconn w r).map (canonicalCopy F U p i).toHom
    change (E571RootedPower.graph F U p).Reachable (vertexCopy U p i w)
      (vertexCopy U p i r) at h
    rw [vertexCopy_root U p i r hr] at h
    exact h
  letI : Nonempty (E571RootedPower.Vertex U p) := ⟨anchor⟩
  exact ⟨fun x y => (hreach x).trans (hreach y).symm⟩

end E571Densification

namespace E571Densification

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- Enlarge the set of copies in a rooted power, fixing the shared roots. -/
def enlargePowerVertex (U : Finset W) {p q : ℕ} (hpq : p ≤ q) :
    E571RootedPower.Vertex U p → E571RootedPower.Vertex U q
  | .inl r => .inl r
  | .inr (i,w) => .inr (Fin.castLE hpq i, w)

theorem enlargePowerVertex_injective (U : Finset W) {p q : ℕ} (hpq : p ≤ q) :
    Function.Injective (enlargePowerVertex U hpq) := by
  intro x y h
  cases x with
  | inl x =>
    cases y with
    | inl y => simpa [enlargePowerVertex] using h
    | inr y => simp [enlargePowerVertex] at h
  | inr x =>
    cases y with
    | inl y => simp [enlargePowerVertex] at h
    | inr y =>
      rcases x with ⟨i, x⟩
      rcases y with ⟨j, y⟩
      simp only [enlargePowerVertex, Sum.inr.injEq, Prod.mk.injEq] at h
      exact congrArg Sum.inr (Prod.ext (Fin.castLE_injective hpq h.1) h.2)

@[simp] theorem enlargePowerVertex_copy (U : Finset W) {p q : ℕ} (hpq : p ≤ q)
    (i : Fin p) (w : W) :
    enlargePowerVertex U hpq (vertexCopy U p i w) = vertexCopy U q (Fin.castLE hpq i) w := by
  by_cases hw : w ∈ U
  · rw [vertexCopy_nonroot U p i w hw, vertexCopy_nonroot U q _ w hw]
    rfl
  · rw [vertexCopy_root U p i w hw, vertexCopy_root U q _ w hw]
    rfl

/-- A rooted power embeds non-inducedly into every larger rooted power. -/
noncomputable def enlargePowerCopy (F : SimpleGraph W) (U : Finset W) {p q : ℕ} (hpq : p ≤ q) :
    (E571RootedPower.graph F U p).Copy (E571RootedPower.graph F U q) :=
  ⟨⟨enlargePowerVertex U hpq, by
    rintro x y ⟨i, a, b, hab, rfl, rfl⟩
    rw [enlargePowerVertex_copy, enlargePowerVertex_copy]
    exact ⟨Fin.castLE hpq i, a, b, hab, rfl, rfl⟩⟩,
    enlargePowerVertex_injective U hpq⟩

/-- Rooted-power extremal numbers increase with the number of copies. -/
theorem power_extremal_mono (F : SimpleGraph W) (U : Finset W) {p q : ℕ} (hpq : p ≤ q)
    (n : ℕ) :
    SimpleGraph.extremalNumber n (E571RootedPower.graph F U p) ≤
      SimpleGraph.extremalNumber n (E571RootedPower.graph F U q) :=
  (show (E571RootedPower.graph F U p).IsContained (E571RootedPower.graph F U q) from
    ⟨enlargePowerCopy F U hpq⟩).extremalNumber_le

/-- A powered-graph upper bound transfers to the reduced densified power.
Here the root hypothesis ensures the old power is connected; no lower bound
is assumed or claimed. -/
theorem reducedPower_upper
    (F : SimpleGraph W) (c : W → Bool) (U : Finset W) (t p : ℕ)
    (hconn : F.Connected) (hc : ∀ ⦃x y⦄, F.Adj x y → c x ≠ c y)
    (hp : 0 < p) (hroot : ∃ w, w ∉ U) (α : ℝ) (hα : 0 ≤ α) (hα₁ : α ≤ 1)
    (hO : (fun n : ℕ => (SimpleGraph.extremalNumber n (E571RootedPower.graph F U p) : ℝ))
      =O[Filter.atTop] (fun n : ℕ => (n : ℝ)^(2-α))) :
    (fun n : ℕ => (SimpleGraph.extremalNumber n
      (E571RootedPower.graph (reduced F c U t) (oldSet U t) p) : ℝ))
      =O[Filter.atTop] (fun n : ℕ => (n : ℝ)^(2-α/(1+t*α))) := by
  have hbig := extremalNumber_isBigO_t (E571RootedPower.graph F U p) (poweredSide c U p)
    (power_connected F U p hconn hp hroot) (poweredSide_proper F c U p hc)
    α hα hα₁ hO t
  have hmono : (fun n : ℕ => (SimpleGraph.extremalNumber n
      (E571RootedPower.graph (reduced F c U t) (oldSet U t) p) : ℝ))
      =O[Filter.atTop] (fun n : ℕ => (SimpleGraph.extremalNumber n
        (graph (E571RootedPower.graph F U p) (poweredSide c U p) t) : ℝ)) := by
    apply Asymptotics.IsBigO.of_bound 1
    filter_upwards [] with n
    have hle : (SimpleGraph.extremalNumber n
        (E571RootedPower.graph (reduced F c U t) (oldSet U t) p) : ℝ) ≤
        SimpleGraph.extremalNumber n
          (graph (E571RootedPower.graph F U p) (poweredSide c U p) t) := by
      exact_mod_cast reducedPower_extremal_le F c U t p n
    have h₁ : (0 : ℝ) ≤ SimpleGraph.extremalNumber n
        (E571RootedPower.graph (reduced F c U t) (oldSet U t) p) := Nat.cast_nonneg _
    have h₂ : (0 : ℝ) ≤ SimpleGraph.extremalNumber n
        (graph (E571RootedPower.graph F U p) (poweredSide c U p) t) := Nat.cast_nonneg _
    simpa only [Real.norm_eq_abs, abs_of_nonneg h₁, abs_of_nonneg h₂, one_mul] using hle
  exact hmono.trans hbig

end E571Densification

namespace E571Densification

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- Rational form of the upper estimate for the root-reduced powered graph. -/
theorem reducedPower_upper_rational
    (F : SimpleGraph W) (c : W → Bool) (U : Finset W) (t p a b : ℕ)
    (hconn : F.Connected) (hc : ∀ ⦃x y⦄, F.Adj x y → c x ≠ c y)
    (hp : 0 < p) (hroot : ∃ w, w ∉ U) (ha : 0 < a) (hab : a ≤ b)
    (hO : (fun n : ℕ => (SimpleGraph.extremalNumber n (E571RootedPower.graph F U p) : ℝ))
      =O[Filter.atTop] (fun n : ℕ => (n : ℝ)^(2-(a : ℝ)/b))) :
    (fun n : ℕ => (SimpleGraph.extremalNumber n
      (E571RootedPower.graph (reduced F c U t) (oldSet U t) p) : ℝ))
      =O[Filter.atTop] (fun n : ℕ => (n : ℝ)^(2-(a : ℝ)/(b+t*a))) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have habR : (a : ℝ) ≤ b := by exact_mod_cast hab
  have hα : 0 ≤ (a : ℝ)/b := div_nonneg (Nat.cast_nonneg _) (le_of_lt hbR)
  have hα₁ : (a : ℝ)/b ≤ 1 := (div_le_one hbR).mpr habR
  have h := reducedPower_upper F c U t p hconn hc hp hroot ((a : ℝ)/b) hα hα₁ hO
  have heq : ((a : ℝ)/b)/(1+(t : ℝ)*((a : ℝ)/b)) =
      (a : ℝ)/(b+t*a) := by
    have hden : (0 : ℝ) < b+(t : ℝ)*a := by positivity
    field_simp
  simpa only [heq] using h

end E571Densification
