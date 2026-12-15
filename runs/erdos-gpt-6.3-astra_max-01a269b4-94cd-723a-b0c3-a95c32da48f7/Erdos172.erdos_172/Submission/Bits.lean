import Submission.Grid

/-!
# Bit parameters for the array induction

The factors we use are affine on a cube. We only require that after an
affine substitution on its bits we can extend to a degree-one polynomial.
-/

namespace Erdos172.Cube

abbrev Word (B : Type) := B → Bool

def val (b : Bool) : ℤ := if b then 1 else 0

def Linear (f : Finset ℕ → ℤ) : Prop :=
  ∃ P : (ℕ → ℤ) → ℤ, Pack.Deg 1 P ∧ ∀ v, f v = P (Pack.bits v)

def Flat {B : Type} (f : Word B → ℕ) : Prop :=
  ∀ a : Finset ℕ → Word B, (∀ i, Linear (fun v ↦ val (a v i))) →
    Linear (fun v ↦ (f (a v) : ℤ))

def Agree {B : Type} (l : B → ℕ) (i : ℕ) (a b : Word B) : Prop :=
  ∀ x, l x ≤ i → a x = b x

lemma Linear.const (c : ℤ) : Linear (fun _ ↦ c) :=
  ⟨_,(Pack.Deg.const c).mono (by decide : 0 ≤ 1),fun _ ↦ rfl⟩

lemma Linear.add {f g : Finset ℕ → ℤ} (hf : Linear f) (hg : Linear g) :
    Linear (fun v ↦ f v + g v) := by
  obtain ⟨P,hP,he⟩ := hf
  obtain ⟨Q,hQ,he'⟩ := hg
  exact ⟨_, hP.add hQ, fun v ↦ congrArg₂ (· + ·) (he v) (he' v)⟩

lemma Linear.smul (c : ℤ) {f : Finset ℕ → ℤ} (hf : Linear f) :
    Linear (fun v ↦ c * f v) := by
  obtain ⟨P,hP,he⟩ := hf
  exact ⟨_, (Pack.Deg.const c).mul hP, fun v ↦ congrArg (c * ·) (he v)⟩

lemma Flat.scale_add {B : Type} {f : Word B → ℕ} (hf : Flat f) (a d : ℕ) :
    Flat (fun v ↦ a + d * f v) := by
  intro x hx
  simp only [Nat.cast_add, Nat.cast_mul]
  exact (Linear.const _).add ((hf x hx).smul _)

end Erdos172.Cube
