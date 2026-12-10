import Mathlib.Data.Nat.ModEq
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic

/-! Arithmetic components of the exact common-frequency argument, independent of Submission.
The first main result describes the annihilator of the actual signed residue triangle, with one
and only one branch in `Fin Q`. The second proves integral saturation of the Pythagorean plane.
These are not formalizations of the Fourier estimates or of an answer to Erdős #773. -/
namespace Erdos773.FlatTailCRT

/-- A single packet index solves all three (overlapping) congruences. -/
def Branch (a b c k₁ k₂ k₃ j : ℕ) : Prop :=
  j ≡ k₁ [MOD b*c] ∧ j ≡ k₂ [MOD a*c] ∧ j ≡ k₃ [MOD a*b]

/-- Pairwise consistency on the shared factors is sufficient, without independent alias choices. -/
theorem unique_branch {a b c : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a.Coprime b) (hac : a.Coprime c)
    {k₁ k₂ k₃ : ℕ} (h₁₂ : k₁ ≡ k₂ [MOD c]) (h₁₃ : k₁ ≡ k₃ [MOD b])
    (h₂₃ : k₂ ≡ k₃ [MOD a]) :
    ∃! j : Fin (a*(b*c)), Branch a b c k₁ k₂ k₃ j := by
  have cop := hab.mul_right hac
  let J := Nat.chineseRemainder cop k₂ k₁
  have JA : (J : ℕ) ≡ k₂ [MOD a] := J.property.1
  have JBC : (J : ℕ) ≡ k₁ [MOD b*c] := J.property.2
  have JAC := (Nat.modEq_and_modEq_iff_modEq_mul hac).mp
    ⟨JA, (JBC.of_mul_left _).trans h₁₂⟩
  have JAB := (Nat.modEq_and_modEq_iff_modEq_mul hab).mp
    ⟨JA.trans h₂₃, (JBC.of_mul_right _).trans h₁₃⟩
  let j : Fin (a*(b*c)) := ⟨J, Nat.chineseRemainder_lt_mul cop _ _ ha (mul_ne_zero hb hc)⟩
  refine ⟨j, ⟨JBC, JAC, JAB⟩, ?_⟩
  intro y hy
  apply Fin.ext
  apply Nat.ModEq.eq_of_lt_of_lt _ y.isLt j.isLt
  apply (Nat.modEq_and_modEq_iff_modEq_mul cop).mp
  exact ⟨(hy.2.1.of_mul_right _).trans JA.symm, hy.1.trans JBC.symm⟩

/-- Integer form of triviality of a character on the signed CRT triangle. Both sides are
well-defined on the three residue variables modulo `(bc,ac,ab)` respectively. -/
def Annihilates (a b c k₁ k₂ k₃ : ℕ) : Prop :=
  ∀ x y z : ℤ, (a:ℤ)*b*c ∣ a*x + b*y - c*z →
    (a:ℤ)*b*c ∣ (a:ℤ)*k₁*x + (b:ℤ)*k₂*y - (c:ℤ)*k₃*z

/-- The entire annihilator is precisely the image of the one common alias parameter,
proved by three integral test points on the actual triangle. -/
theorem annihilates_iff_unique_branch {a b c : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a.Coprime b) (hac : a.Coprime c) (k₁ k₂ k₃ : ℕ) :
    Annihilates a b c k₁ k₂ k₃ ↔ ∃! j : Fin (a*(b*c)), Branch a b c k₁ k₂ k₃ j := by
  have ha' : (a:ℤ) ≠ 0 := by exact_mod_cast ha
  have hb' : (b:ℤ) ≠ 0 := by exact_mod_cast hb
  have hc' : (c:ℤ) ≠ 0 := by exact_mod_cast hc
  constructor
  · intro H
    apply unique_branch ha hb hc hab hac <;> rw [Nat.modEq_iff_dvd]
    · apply Int.dvd_of_mul_dvd_mul_left (mul_ne_zero ha' hb')
      have d := H (-b) a 0 (by convert! dvd_zero ((a:ℤ)*b*c) using 1; ring)
      convert! d using 1; ring
    · apply Int.dvd_of_mul_dvd_mul_left (mul_ne_zero ha' hc')
      have d := H (-c) 0 (-a) (by convert! dvd_zero ((a:ℤ)*b*c) using 1; ring)
      convert! d using 1 <;> ring
    · apply Int.dvd_of_mul_dvd_mul_left (mul_ne_zero hb' hc')
      have d := H 0 (-c) (-b) (by convert! dvd_zero ((a:ℤ)*b*c) using 1; ring)
      convert! d using 1 <;> ring
  · rintro ⟨j,hj,_⟩ x y z ⟨w,hw⟩
    obtain ⟨t₁,ht₁⟩ := hj.1.dvd
    obtain ⟨t₂,ht₂⟩ := hj.2.1.dvd
    obtain ⟨t₃,ht₃⟩ := hj.2.2.dvd
    push_cast at ht₁ ht₂ ht₃
    use (j.val:ℤ)*w + t₁*x + t₂*y - t₃*z
    linear_combination (a:ℤ)*x*ht₁ + (b:ℤ)*y*ht₂ - (c:ℤ)*z*ht₃ + (j.val:ℤ)*hw

/-- Every genuine integer point of the primitive odd-norm triad plane has exactly one
integer preimage, without any tacit extra congruence. -/
theorem plane_unique_lift {m n x y z : ℤ} (hcop : IsCoprime m n) (ho : Odd (m^2+n^2))
    (hplane : (m^2-n^2)*x + (2*m*n)*y = (m^2+n^2)*z) :
    ∃! w : ℤ × ℤ, m*w.1+n*w.2=x ∧ n*w.1-m*w.2=y ∧ m*w.1-n*w.2=z := by
  obtain ⟨o,ho⟩ := ho
  have hq : m^2+n^2 ≠ 0 := by omega
  have hc₂ : IsCoprime (m^2+n^2) 2 := ⟨1,-o,by omega⟩
  obtain ⟨r,b,hr⟩ := hcop.symm.mul_left hcop.symm
  have hcm : IsCoprime (m^2+n^2) m := ⟨r,b-r*m,by linear_combination hr⟩
  obtain ⟨t,ht⟩ : m^2+n^2 ∣ m*x+n*y := (hc₂.mul_right hcm).dvd_of_dvd_mul_left
    ⟨z+x,by linear_combination hplane⟩
  obtain ⟨h,hh⟩ : m^2+n^2 ∣ n*x-m*y := hcm.dvd_of_dvd_mul_left
    ⟨n*t-y,by linear_combination n*ht⟩
  refine ⟨(t,h), ⟨?_, ?_, ?_⟩, ?_⟩
  · apply mul_left_cancel₀ hq; dsimp; linear_combination -m*ht - n*hh
  · apply mul_left_cancel₀ hq; dsimp; linear_combination -n*ht + m*hh
  · apply mul_left_cancel₀ hq; dsimp; linear_combination -m*ht + n*hh + hplane
  · rintro ⟨t',h'⟩ ⟨hx,hy,_⟩
    dsimp at hx hy
    apply Prod.ext <;> apply mul_left_cancel₀ hq <;> dsimp
    · linear_combination m*hx + n*hy + ht
    · linear_combination n*hx - m*hy + hh

#print axioms unique_branch
#print axioms annihilates_iff_unique_branch
#print axioms plane_unique_lift
end Erdos773.FlatTailCRT
