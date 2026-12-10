import Mathlib
set_option autoImplicit false
namespace Erdos104.ScalarPacketPower
open Function
def OnPoly (H : MvPolynomial (Fin 3) ℂ) (a b c : ℂ) : Prop :=
  MvPolynomial.eval ![c,b,a] H = 0
structure Rectangle (t k : ℕ) (P : ℂ → ℂ → ℂ → Prop) where
  b : Fin t → Fin (k+1) → ℂ
  c : Fin t → Fin (k+1) → ℂ
  r : Fin t → Fin t → ℂ
  b_packet : ∀ i, Injective (b i)
  c_packet : ∀ j, Injective (c j)
  b_separate : ∀ i i' s s', b i s = b i' s' → i = i'
  c_separate : ∀ j j' s s', c j s = c j' s' → j = j'
  r_col : ∀ j x, Nat.card {i : Fin t // r i j = x} ≤ 2
  r_row : ∀ i x, Nat.card {j : Fin t // r i j = x} ≤ 2
  onRel : ∀ i j s, P (r i j) (b i s) (c j s)
variable {M : Type*} {T U : Finset M} {a b c : M → ℝ} {k t : ℕ} {P : ℂ → ℂ → ℂ → Prop}
theorem Rectangle.b_column (R : Rectangle t k P) (s : Fin (k+1)) : Injective fun i => R.b i s :=
  fun i i' h => R.b_separate i i' s s h
theorem Rectangle.c_column (R : Rectangle t k P) (s : Fin (k+1)) : Injective fun j => R.c j s :=
  fun j j' h => R.c_separate j j' s s h
structure Realization (T : Finset M) (a b c : M → ℝ) (R : Rectangle t k P) where
  mark : Fin t → Fin t → Fin (k+1) → M
  mem : ∀ i j s, mark i j s ∈ T
  injective : ∀ i j, Injective (mark i j)
  readA : ∀ i j s, (a (mark i j s) : ℂ) = R.r i j
  readB : ∀ i j s, (b (mark i j s) : ℂ) = R.b i s
  readC : ∀ i j s, (c (mark i j s) : ℂ) = R.c j s
def Realization.mono {R : Rectangle t k P} (W : Realization U a b c R) (hU : U ⊆ T) :
    Realization T a b c R :=
  ⟨W.mark, fun i j s => hU (W.mem i j s), W.injective, W.readA, W.readB, W.readC⟩
end Erdos104.ScalarPacketPower
