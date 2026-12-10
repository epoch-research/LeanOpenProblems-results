import Submission.E571.Count
import Mathlib.Analysis.MeanInequalities

/-! A counting rectangle with an arbitrary common pin. The first power repeats
columns conditioned on a row; the second repeats rows conditioned on the
whole column list. No density lower bound at an individual pin is needed. -/
noncomputable section
open Function Finset
open scoped Classical BigOperators
namespace Erdos571.Upper.SocketRectangle

/-- Finite Jensen inequality in fiber-cardinality form, including empty fibers. -/
theorem fiber_power {B : Type*} [Finite B] (Y : B → Type*) [∀ b, Finite (Y b)]
    {q : ℕ} (hq : 1 ≤ q) :
    Nat.card (Sigma Y) ^ q ≤ Nat.card B ^ (q-1) * Nat.card ((b : B) × (Fin q → Y b)) := by
  let _ := Fintype.ofFinite B
  have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg univ (f := fun b => (Nat.card (Y b) : ℝ))
    (show (1 : ℝ) ≤ q by exact_mod_cast hq) (fun _ _ => Nat.cast_nonneg _)
  rw [← Nat.cast_one, ← Nat.cast_sub hq] at h
  simp only [Real.rpow_natCast, card_univ] at h
  simp only [Nat.card_sigma, Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card (α := B)]
  exact_mod_cast h

variable {V : Type*} (R C : V → Type*) (P : (v : V) → R v → C v → Prop)

abbrev Pair := (r : Sigma R) × {c : C r.1 // P r.1 r.2 c}
abbrev Star (m : ℕ) := (c : (v : V) × (Fin m → C v)) × {r : R c.1 // ∀ j, P c.1 r (c.2 j)}
abbrev Box (s m : ℕ) := (c : (v : V) × (Fin m → C v)) × (Fin s → {r : R c.1 // ∀ j, P c.1 r (c.2 j)})

private def transpose (m : ℕ) :
    ((r : Sigma R) × (Fin m → {c : C r.1 // P r.1 r.2 c})) ≃ Star R C P m where
  toFun := fun ⟨⟨v,r⟩,c⟩ => ⟨⟨v,fun j => (c j).val⟩,⟨r,fun j => (c j).prop⟩⟩
  invFun := fun ⟨⟨v,c⟩,r⟩ => ⟨⟨v,r.val⟩,fun j => ⟨c j,r.prop j⟩⟩
  left_inv := fun ⟨⟨_,_⟩,_⟩ => rfl
  right_inv := fun ⟨⟨_,_⟩,_⟩ => rfl

variable [Finite V] [∀ v, Finite (R v)] [∀ v, Finite (C v)]

theorem columns {m : ℕ} (hm : 1 ≤ m) : Nat.card (Pair R C P)^m ≤
    Nat.card (Sigma R)^(m-1) * Nat.card (Star R C P m) := by
  rw [← Nat.card_congr (transpose R C P m)]
  exact fiber_power _ hm

theorem rows {s m : ℕ} (hs : 1 ≤ s) : Nat.card (Star R C P m)^s ≤
    Nat.card ((v : V) × (Fin m → C v))^(s-1) * Nat.card (Box R C P s m) := fiber_power _ hs

private theorem bound {V : Type*} [Finite V] {n : ℕ} (hn : Nat.card V ≤ n) (Y : V → Type*) [∀ v, Finite (Y v)] (a : ℕ) (hy : ∀ v, Nat.card (Y v) ≤ a) : Nat.card (Sigma Y) ≤ n*a := by
  let _ := Fintype.ofFinite V
  calc
    _ = ∑ v, Nat.card (Y v) := Nat.card_sigma
    _ ≤ ∑ _ : V, a := sum_le_sum fun v _ => hy v
    _ = Nat.card V * a := by simp [Nat.card_eq_fintype_card]
    _ ≤ _ := Nat.mul_le_mul_right _ hn

/-- The rectangular moment. Uniform row/column bounds need only be upper bounds. -/
theorem rectangle {s m n r c : ℕ} (hs : 1 ≤ s) (hm : 1 ≤ m) (hn : Nat.card V ≤ n)
    (hr : ∀ v, Nat.card (R v) ≤ r) (hc : ∀ v, Nat.card (C v) ≤ c) :
    Nat.card (Pair R C P)^(m*s) ≤
      ((n*r)^(m-1))^s * (n*c^m)^(s-1) * Nat.card (Box R C P s m) := by
  have h₁ := (columns R C P hm).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (bound hn R r hr) _))
  have hd : Nat.card ((v : V) × (Fin m → C v)) ≤ n*c^m := bound hn _ _ fun v => by
    rw [Nat.card_fun,Nat.card_fin]; exact Nat.pow_le_pow_left (hc v) m
  have h₂ := (rows R C P (m := m) hs).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hd _))
  rw [pow_mul]
  calc
    _ ≤ _ := Nat.pow_le_pow_left h₁ s
    _ = ((n*r)^(m-1))^s * Nat.card (Star R C P m)^s := mul_pow ..
    _ ≤ _ := (Nat.mul_le_mul_left _ h₂).trans_eq (mul_assoc ..).symm

end Erdos571.Upper.SocketRectangle
