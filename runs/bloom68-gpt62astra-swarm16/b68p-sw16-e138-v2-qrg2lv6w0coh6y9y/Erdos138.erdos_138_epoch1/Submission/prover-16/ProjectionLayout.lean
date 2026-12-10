import Submission.ActualAP
import Submission.GridProfile
import Submission.RowQuadratic
import Submission.ProtectionTypes

/-! # Concrete table layout for ordinary progressions in a radix grid

The label and both table keys depend on the underlying integer, not on a choice
of progression containing it. Every noninjective word admits a *single* positive
energy for all its visited rows. The quadratic parameter in each row ranges from
zero to the row cardinality minus one, and the radius is the actual integer
representative of the finite key.
-/

namespace Erdos138.ProjectionLayout
open Finset
noncomputable section

/-- Number bounding the squared norm of the `D` least radix-`p` digits. -/
abbrev height (p D : ℕ) : ℕ := D * p^2

/-- The concrete hash word of an actual positive-gap, in-range progression. -/
abbrev lab (p D k : ℕ) (a : ActualAP (p^D) k) : Fin k → ZMod p :=
  GridHash.word p D k a.start a.gap

/-- The integer radius regarded as a finite table key. A nonzero radix is sufficient here. -/
abbrev radKey (p D : ℕ) [NeZero p] (x : ℕ) : Fin (height p D + 1) :=
  GridProfile.radFin (Nat.pos_of_neZero p) (D := D) le_rfl x

/-- Pull the ground radius back to the indexing times of an actual progression. -/
abbrev rad (p D k : ℕ) [NeZero p] (a : ActualAP (p^D) k) (t : Fin k) : Fin (height p D + 1) :=
  radKey p D (a.point t)

@[simp] theorem radKey_cast (p D : ℕ) [NeZero p] (x : ℕ) :
    ((radKey p D x).val : ℤ) = Radial.radius p D x := GridProfile.radFin_cast ..

@[simp] theorem rad_cast (p D k : ℕ) [NeZero p] (a : ActualAP (p^D) k) (t : Fin k) :
    ((rad p D k a t).val : ℤ) = Radial.radius p D (a.point t) := radKey_cast ..

/-- Same five fields as `RowProtect.layout ell (lab p D k) (rad p D k)`;
no local probability or protection theorem is needed to define this layout. -/
abbrev layout (p D k : ℕ) [NeZero p] (ell : ZMod p → ℕ) :
    Protection.Layout (ActualAP (p^D) k) (ZMod p) k where
  HKey z := ZMod (ell z)
  JKey _ := Fin (height p D + 1)
  lab := lab p D k
  hk a t := (rad p D k a t).val
  jk := rad p D k

/-- Nonemptiness in the parameter range needed for nontrivial progressions. -/
theorem actualAP_nonempty {N k : ℕ} (hk : 2 ≤ k) (hN : k ≤ N) : Nonempty (ActualAP N k) :=
  ⟨ActualAP.ofNat hk 0 1 Nat.zero_lt_one (by rw [zero_add, mul_one]; omega)⟩

/-- The exact local profile expected by the deterministic row argument. -/
abbrev RowProfile {p D k : ℕ} [NeZero p] (a : ActualAP (p^D) k) (z : ZMod p) (E : ℕ) : Prop :=
  let R := univ.filter (fun t : Fin k => lab p D k a t = z)
  ∃ T B : ℤ, ∃ e : Fin R.card ≃ ↥R, ∀ j,
    ((rad p D k a (e j).val).val : ℤ) = T+B*(j.val:ℤ)+(E:ℤ)*(j.val:ℤ)^2

/-- In the very same common stride, all rows are contiguous and the radial polynomial
has the same leading coefficient. The bound here is sharper than `9 D p² k²`. -/
theorem collided_rows {p D k : ℕ} [Fact p.Prime] (hk : 3 ≤ k) (hkp : k < p)
    (hsep : 10 * D * k^2 * (k^3)^D < p) (a : ActualAP (p^D) k)
    (hn : ¬ Function.Injective (lab p D k a)) :
    ∃ E q : ℕ, 0 < E ∧ E ≤ D*(k*p)^2 ∧ 0 < q ∧ Sample.Intervals (lab p D k a) q ∧
      ∀ s : Fin k, ∃ B : ℤ, ∀ (t : Fin k) (j : ℤ),
        (t.val:ℤ) = s.val + (q:ℤ)*j → lab p D k a t = lab p D k a s →
        ((rad p D k a t).val : ℤ) = ((rad p D k a s).val : ℤ) + B*j + (E:ℤ)*j^2 := by
  obtain ⟨E,q,hE,hE',hq,hrows,hlaw⟩ := GridProfile.factor hk hkp hsep a.gap_pos a.bound hn
  refine ⟨E,q,hE,hE',hq,hrows,fun s => ?_⟩
  obtain ⟨B,hB⟩ := hlaw s
  exact ⟨B,fun t j ht he => by simpa only [rad_cast] using hB t j he ht⟩

/-- All visited rows, even singletons, are parametrized by *all* consecutive local
indices. The shared energy is chosen before the row. -/
theorem collided_profile_sharp {p D k : ℕ} [Fact p.Prime] (hk : 3 ≤ k) (hkp : k < p)
    (hsep : 10 * D * k^2 * (k^3)^D < p) (a : ActualAP (p^D) k)
    (hn : ¬ Function.Injective (lab p D k a)) :
    ∃ E : ℕ, 0 < E ∧ E ≤ D*(k*p)^2 ∧ ∀ z ∈ univ.image (lab p D k a), RowProfile a z E := by
  obtain ⟨E,q,hE,hE',hq,hrows,hlaw⟩ := collided_rows hk hkp hsep a hn
  exact ⟨E,hE,hE',RowParam.quadratic_profile (lab p D k a) (fun t => ((rad p D k a t).val : ℤ))
    E hq hrows hlaw⟩

/-- Profile with the energy bound used in the variable-dimensional construction. -/
theorem collided_profile {p D k : ℕ} [Fact p.Prime] (hk : 3 ≤ k) (hkp : k < p)
    (hsep : 10 * D * k^2 * (k^3)^D < p) (a : ActualAP (p^D) k)
    (hn : ¬ Function.Injective (lab p D k a)) :
    ∃ E : ℕ, 0 < E ∧ E ≤ 9*D*p^2*k^2 ∧ ∀ z ∈ univ.image (lab p D k a), RowProfile a z E := by
  obtain ⟨E,hE,hE',hr⟩ := collided_profile_sharp hk hkp hsep a hn
  refine ⟨E,hE,hE'.trans ?_,hr⟩
  calc D*(k*p)^2 = D*p^2*k^2 := by ring
       _ ≤ 9*(D*p^2*k^2) := Nat.le_mul_of_pos_left _ (by decide)
       _ = 9*D*p^2*k^2 := by ring

/-- The ground color; it is defined on every natural number and ignores digits above `D`. -/
def color {p D k L M : ℕ} [NeZero p] (ell : ZMod p → ℕ) (base : ZMod p → Bool)
    (w : ∀ z, (layout p D k ell).Row L M z) (x : ℕ) : Bool :=
  let z := GridHash.label p D k x
  let r := radKey p D x
  xor (xor (base z) (Protection.Layout.bit ((w z).1 (r.val : ZMod (ell z)))))
    (Protection.Layout.bit ((w z).2 r))

@[simp] theorem color_point {p D k L M : ℕ} [NeZero p] (ell : ZMod p → ℕ)
    (base : ZMod p → Bool) (w : ∀ z, (layout p D k ell).Row L M z)
    (a : ActualAP (p^D) k) (t : Fin k) :
    color ell base w (a.point t) = (layout p D k ell).col base w a t := rfl

/-- Remove all layout indexing from the conclusion of `Protection.exists_avoiding`.
No particular choice of good tables or numerical parameters is assumed. -/
theorem avoiding_on_ground {p D k L M : ℕ} [NeZero p] (hk : 2 ≤ k) (ell : ZMod p → ℕ)
    (base : ZMod p → Bool) (w : ∀ z, (layout p D k ell).Row L M z)
    (hw : ∀ a b, ¬∀ t, (layout p D k ell).col base w a t = b) :
    ∀ a d : ℕ, 0 < d → a + (k-1)*d < p^D →
      ¬∃ b : Bool, ∀ t : Fin k, color ell base w (a+t.val*d) = b :=
  ActualAP.map_avoid hk (color ell base w) hw

end
end Erdos138.ProjectionLayout
