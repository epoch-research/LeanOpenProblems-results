import Submission.Proof.Tail5Standalone
import Submission.Proof.Work13.Cofactor

/-!
# The upper-tail estimate at the physical square-root sieve root

A signed interval is controlled by a fixed, genuine cover `P`. Its small-prime
completion excludes the class `-A` at *every* prime below the cutoff whether
or not the prime was active. This only reduces the set of surviving offsets.
The upper-tail lemma then applies, without charging the completion to `P.card`.
-/

set_option autoImplicit false

namespace RootTail7
open Finset Filter Real

/-- The completed pool; when `w = ⌈√X⌉₊` this is exactly `p < √X` (strict). -/
def pool (w : ℕ) : Finset ℕ := (Finset.range w).filter Nat.Prime

/-- Survivors expressed in physical offsets, not in a fictitious CRT model. -/
def survivors (A : ℤ) (X w : ℕ) : Finset ℕ :=
  (Icc 1 X).filter (fun n => ∀ p ∈ pool w, ¬ (p : ℤ) ∣ A + n)

@[simp] theorem mem_pool {w p : ℕ} : p ∈ pool w ↔ p < w ∧ p.Prime := by simp [pool]

@[simp] theorem mem_survivors {A : ℤ} {X w n : ℕ} : n ∈ survivors A X w ↔
    n ∈ Icc 1 X ∧ ∀ p ∈ pool w, ¬ (p : ℤ) ∣ A + n := by simp [survivors]

lemma survivors_eq_row_one (A : ℤ) (X w : ℕ) : survivors A X w =
    (Cof13.row A X 1).filter (fun n : ℕ => ∀ p ∈ pool w, ¬ (p : ℤ) ∣ A + n) := by
  simp [survivors, Cof13.row]

/-- Natural representative of the actual forbidden label in the offset interval. -/
def label (A : ℤ) (p : ℕ) : ℕ := ((-A : ℤ) : ZMod p).val

theorem hit_iff_modEq (A : ℤ) {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (p : ℤ) ∣ A+n ↔ n ≡ label A p [MOD p] := by
  let : NeZero p := ⟨hp.ne_zero⟩
  rw [Cof13.root_dvd_word, ← ZMod.natCast_eq_natCast_iff, label, ZMod.natCast_zmod_val]

/-- Offsets in an integer interval `(A,A+X]`. No nonnegativity of `A` is used. -/
theorem cover_iff (A : ℤ) (X : ℕ) (P : Finset ℕ) :
    (∀ z ∈ Ioc A (A + (X : ℤ)), ∃ p ∈ P, (p:ℤ) ∣ z) ↔
    ∀ n ∈ Icc 1 X, ∃ p ∈ P, (p:ℤ) ∣ A+n := by
  constructor
  · intro h n hn
    obtain ⟨hl,hu⟩ := mem_Icc.mp hn
    exact h _ (mem_Ioc.mpr (by omega))
  · intro h z hz
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hz
    let n := (z-A).toNat
    have heq : A + (n : ℤ) = z := by dsimp [n]; omega
    rw [← heq]
    exact h n (mem_Icc.mpr (by dsimp [n]; omega))

/-- Covering an offset that survived the complete small prime set must use a large
prime. In particular only actual labels of `P` enter the count of large rows. -/
theorem covered_survivor {A : ℤ} {X w n : ℕ} {P : Finset ℕ}
    (hw : ⌈Real.sqrt X⌉₊ ≤ w) (hP : ∀ p ∈ P, p.Prime) (hn : n ∈ survivors A X w)
    (hcov : ∃ p ∈ P, (p : ℤ) ∣ A + n) :
    ∃ p ∈ P, Real.sqrt X ≤ (p : ℝ) ∧ n ≡ label A p [MOD p] := by
  obtain ⟨p,hp,hhit⟩ := hcov
  have hp' := hP p hp
  refine ⟨p,hp,?_,(hit_iff_modEq A hp' n).mp hhit⟩
  by_contra! hsmall
  exact (mem_survivors.mp hn).2 p (mem_pool.mpr ⟨(Nat.lt_ceil.mpr hsmall).trans_le hw,hp'⟩) hhit

/-- `holes` allows an actual partially covered interval. It is added only once,
not once per prime, including when the cutoff exceeds `√X`. -/
theorem upper_excluding (C₀ : ℝ) (hc₀ : 0 < C₀) :
    ∃ C > (0 : ℝ), ∀ᶠ X : ℕ in atTop, ∀ (A : ℤ) (P holes : Finset ℕ) (w : ℕ),
    ⌈Real.sqrt X⌉₊ ≤ w → (∀ p ∈ P, p.Prime) → (P.card : ℝ) ≤ C₀ * Real.sqrt X →
    (∀ n ∈ Icc 1 X, n ∉ holes → ∃ p ∈ P, (p : ℤ) ∣ A+n) →
    ((survivors A X w).card : ℝ) ≤ C * X * log (log X) / (log X)^2 + holes.card := by
  obtain ⟨C,hC,h⟩ := Erdos970.Tail5.upper_tail C₀ hc₀
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with X hX
  intro A P holes w hw hP hcard hcover
  let V := survivors A X w \ holes
  have hsub {i} (hi : i ∈ V) := mem_sdiff.mp hi
  have hu := hX V P (label A) (fun i hi => (mem_survivors.mp (hsub hi).1).1) (by
    intro p hp hsmall
    refine ⟨label A p, fun i hi heq => ?_⟩
    have hp' : p ∈ pool w := mem_pool.mpr ⟨(Nat.lt_ceil.mpr hsmall).trans_le hw,hp⟩
    exact (mem_survivors.mp (hsub hi).1).2 p hp' ((hit_iff_modEq A hp i).mpr heq))
    hcard hP (by
      intro i hi
      obtain ⟨hs,hn⟩ := hsub hi
      exact covered_survivor hw hP hs (hcover i (mem_survivors.mp hs).1 hn))
  have hb : (survivors A X w).card ≤ V.card + holes.card := card_le_card_sdiff_add_card
  have hb' : ((survivors A X w).card : ℝ) ≤ (V.card : ℝ) + holes.card := by exact_mod_cast hb
  linarith

/-- The exact complete signed-cover bound, as used in the global root budget. -/
theorem upper_root (C₀ : ℝ) (hc₀ : 0 < C₀) : ∃ C > (0 : ℝ), ∀ᶠ X : ℕ in atTop,
    ∀ (A : ℤ) (P : Finset ℕ), (∀ p ∈ P, p.Prime) → (P.card : ℝ) ≤ C₀ * Real.sqrt X →
    (∀ z ∈ Ioc A (A + (X : ℤ)), ∃ p ∈ P, (p : ℤ) ∣ z) →
    ((survivors A X ⌈Real.sqrt X⌉₊).card : ℝ) ≤ C * X * log (log X) / (log X)^2 := by
  obtain ⟨C,hC,h⟩ := upper_excluding C₀ hc₀
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with X hX
  intro A P hP hcard hcov
  simpa only [card_empty, Nat.cast_zero, add_zero] using
    hX A P ∅ _ le_rfl hP hcard (fun n hn _ => (cover_iff A X P).mp hcov n hn)

/-- The smooth nonnegative root count is at most the natural interval root count
whenever the pointwise weight is at most one. -/
theorem upper_weighted {A : ℤ} {X w : ℕ} (weight : ℕ → ℝ)
    (hweight : ∀ n ∈ Icc 1 X, weight n ≤ 1) :
    ∑ n ∈ survivors A X w, weight n ≤ ((survivors A X w).card : ℝ) := by
  calc
    _ ≤ ∑ n ∈ survivors A X w, (1 : ℝ) := by
      exact sum_le_sum (fun n hn => hweight n (mem_survivors.mp hn).1)
    _ = _ := by simp

end RootTail7
