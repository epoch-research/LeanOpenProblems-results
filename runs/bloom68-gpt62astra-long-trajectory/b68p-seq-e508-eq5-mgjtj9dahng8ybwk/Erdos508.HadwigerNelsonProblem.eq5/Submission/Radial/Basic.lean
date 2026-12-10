import FormalConjecturesUtil

/-! # Discrete isometric translation actions and interval tests

No continuity of an action in its translation parameter is part of `Action`.
The scalar functions tested by `Length` need not be measurable.
-/

namespace Erdos508.Radial

universe u v

/-- A representation by real linear isometries of an additive group regarded as discrete. -/
structure Action (G : Type u) [AddGroup G] (H : Type v) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] where
  op : G → H ≃ₗᵢ[ℝ] H
  op_zero (h : H) : op 0 h = h
  op_add (x y : G) (h : H) : op (x+y) h = op x (op y h)

attribute [simp] Action.op_zero

variable {G H : Type*} [AddGroup G] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

lemma Action.inner_op (T : Action G H) (x y : G) (h k : H) :
    inner ℝ (T.op x h) (T.op y k) = inner ℝ h (T.op (-x+y) k) := by
  have e : T.op x (T.op (-x+y) k) = T.op y k := by
    rw [← T.op_add, add_neg_cancel_left]
  rw [← e, (T.op x).inner_map_map]

/-- Norm-continuity is with respect to the specified (nondiscrete) spatial topology. -/
def IsCVec [TopologicalSpace G] (T : Action G H) (h : H) := Continuous (fun x => T.op x h)

def IsSVec [TopologicalSpace G] (T : Action G H) (h : H) : Prop :=
  ∀ v, IsCVec T v → inner ℝ h v = 0

/-- A bound uniform over all arguments, with no measurability condition. -/
def UB {A E : Type*} [Norm E] (f : A → E) : Prop := ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C

/-- Bounded in values, and zero outside a bounded interval. -/
def Test {E : Type*} [Norm E] [Zero E] (f : ℝ → E) : Prop :=
  UB f ∧ ∃ L : ℝ, ∀ x, L ≤ |x| → f x = 0

/-- Half-open interval cutoff. -/
noncomputable def cut {E : Type*} [Zero E] (a b : ℝ) (f : ℝ → E) (x : ℝ) : E :=
  if a ≤ x ∧ x < b then f x else 0

/-- Positive translation-invariant extension of interval length for bounded tests. -/
structure Length where
  mass : (ℝ → ℝ) → ℝ
  mass_add {f g : ℝ → ℝ} (hf : Test f) (hg : Test g) :
    mass (fun x => f x + g x) = mass f + mass g
  mass_mul (c : ℝ) {f : ℝ → ℝ} (hf : Test f) :
    mass (fun x => c * f x) = c * mass f
  mass_mono {f g : ℝ → ℝ} (hf : Test f) (hg : Test g) (hle : ∀ x, f x ≤ g x) : mass f ≤ mass g
  mass_shift (z : ℝ) {f : ℝ → ℝ} (hf : Test f) : mass (fun x => f (x+z)) = mass f
  mass_interval (a b : ℝ) : mass (cut a b (fun _ => (1:ℝ))) = max (b-a) 0

noncomputable def Length.box (M : Length) (a b : ℝ) (f : ℝ → ℝ) := M.mass (cut a b f)

end Erdos508.Radial
