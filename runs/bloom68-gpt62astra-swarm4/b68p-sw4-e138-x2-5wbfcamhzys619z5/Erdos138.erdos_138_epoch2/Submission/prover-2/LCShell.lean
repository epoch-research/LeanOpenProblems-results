import Submission.LCShellClock
import Submission.LCShellTrace
import Submission.LCWords

/-! # LogCut shell dictionary on weak paths

The integer-energy tag has uniform multiplicity at most two (`shellTag_read`).
On a weak path whose rational clocks use a single affine chart (`ShellChart`),
the energy word has only `(D*H²+1)^3` possibilities, for coordinate moduli at
most `H`. The fine toral grid contributes a polynomial in the path length.
-/

namespace LogCut

open Finset

/-- All fine box words for affine torus paths, including those wrapping many times. -/
theorem shellFineDictionary (k D : ℕ) :
    ∃ S : Finset (Fin k → Fin D → ℤ), S.card ≤ (128*(4*k+1)*(k+1))^(14*D) ∧
      ∀ x y : Fin D → ℝ, (fun t : Fin k => fun j => bin (4*k) (x j+(t.val : ℝ)*y j)) ∈ S := by
  obtain ⟨s,hs,hw⟩ := binDictionary (4*k) k
  obtain ⟨S,hS,hW⟩ := zipDictionary (fun _ : Fin D => s)
  refine ⟨S,?_,fun x y => hW _ fun j => hw (x j) (y j)⟩
  calc S.card ≤ ∏ _j : Fin D, s.card := hS
       _ = s.card^D := by simp
       _ ≤ ((128*(4*k+1)*(k+1))^14)^D := Nat.pow_le_pow_left hs D
       _ = _ := by rw [pow_mul]

theorem shellTag_energy_bound {k D M n H : ℕ} (P : Fin D → ℕ) (hP : ∀ j, 0 < P j)
    (hH : ∀ j, P j ≤ H) : (shellTag k M P n).2 ≤ D*H^2 := by
  calc (∑ j, (shellResidue M P n j)^2) ≤ ∑ _j : Fin D, H^2 := sum_le_sum fun j _ =>
         Nat.pow_le_pow_left ((Nat.mod_lt _ (hP j)).le.trans (hH j)) _
       _ = D*H^2 := by simp

/-- A no-cross path makes the integer energy an exact (not rounded) quadratic. -/
theorem shellTag_energy_quadratic {k D M a d : ℕ} (P : Fin D → ℕ) (hP : ∀ j, 0 < P j)
    (hchart : ShellChart (fun t : Fin k => shellClock M P (a+t.val*d))) :
    ∃ A B C : ℝ, ∀ t : Fin k, ((shellTag k M P (a+t.val*d)).2 : ℝ) = A+(t.val : ℝ)*B+(t.val : ℝ)^2*C := by
  obtain ⟨x,y,hxy⟩ := hchart
  let X (j : Fin D) := (P j : ℝ)*x j
  let Y (j : Fin D) := (P j : ℝ)*y j
  obtain ⟨A,B,C,h⟩ := shellScore_quadratic X Y
  refine ⟨A,B,C,?_⟩
  intro t
  have hc (j : Fin D) : (shellResidue M P (a+t.val*d) j : ℝ) = X j + (t.val : ℝ)*Y j := by
    rw [shellResidue_real M P _ j (hP j),hxy]
    dsimp only [X,Y]; ring
  simpa only [shellTag,Nat.cast_sum,Nat.cast_pow,hc,shellScore] using h (t.val : ℝ)

/-- The entire shell tag word from any weak (one-chart) rational AP, uniformly
in its start, step, clock multiplier, and the moduli `P j ≤ H`. -/
theorem shellDictionary (k D H : ℕ) :
    ∃ S : Finset (Fin k → (Fin D → ℤ) × ℕ),
      S.card ≤ (128*(4*k+1)*(k+1))^(14*D)*(D*H^2+1)^3 ∧
      ∀ (M : ℕ) (P : Fin D → ℕ) (a d : ℕ), (∀ j, 0 < P j) → (∀ j, P j ≤ H) →
        ShellChart (fun t : Fin k => shellClock M P (a+t.val*d)) →
        (fun t : Fin k => shellTag k M P (a+t.val*d)) ∈ S := by
  obtain ⟨X,hX,hx⟩ := shellFineDictionary k D
  obtain ⟨Y,hY,hy⟩ := shellNatQuadraticDictionary k (D*H^2)
  obtain ⟨S,hS,hs⟩ := shellPairDictionary X Y
  refine ⟨S,hS.trans (Nat.mul_le_mul hX hY),?_⟩
  intro M P a d hP hH hchart
  let F (t : Fin k) (j : Fin D) := bin (4*k) (shellClock M P (a+t.val*d) j)
  have hf : F ∈ X := by
    simp only [F, shellClock_AP]
    exact hx (shellClock M P a) (shellClock M P d)
  exact hs F hf _ (hy _ (fun t => shellTag_energy_bound (k := k) (M := M) (n := a+t.val*d) P hP hH) (shellTag_energy_quadratic P hP hchart))

/-- Rounded real shell: all no-cross words are covered, even when the clocks are
not defined rationally. In particular the power of `R` in the bound is only six. -/
theorem shellRealDictionary (k D R : ℕ) :
    ∃ S : Finset (Fin k → (Fin D → ℤ) × ℤ),
      S.card ≤ (128*(4*k+1)*(k+1))^(14*D)*(4*(k*(2*(D*R^2)+1)+1)^3) ∧
      ∀ z : Fin k → Fin D → ℝ, ShellChart z → (fun t => shellRealTag k R (z t)) ∈ S := by
  obtain ⟨X,hX,hx⟩ := shellFineDictionary k D
  obtain ⟨Y,hY,hy⟩ := chartShellDictionary k D R
  obtain ⟨S,hS,hs⟩ := shellPairDictionary X Y
  refine ⟨S,hS.trans (Nat.mul_le_mul hX hY),?_⟩
  intro z hchart
  obtain ⟨x,y,h⟩ := hchart
  have hbound (t : Fin k) (j : Fin D) : |x j+(t.val : ℝ)*y j| ≤ 1 := by
    rw [← h, abs_of_nonneg (Int.fract_nonneg _)]
    exact (Int.fract_lt_one _).le
  have hf (t : Fin k) (j : Fin D) : bin (4*k) (x j+(t.val : ℝ)*y j) = bin (4*k) (z t j) := by
    rw [← h]; simp only [bin, fr, Int.fract_fract]
  have hmem := hs _ (hx x y) _ (hy x y hbound)
  simp_rw [hf] at hmem
  simpa only [← h, shellRealTag] using hmem

/-- Explicit separable envelope for the fine-bin factor. -/
theorem shellFine_bound (k D : ℕ) :
    (128*(4*k+1)*(k+1))^(14*D) ≤ 512^(14*D)*(k+1)^(28*D) := by
  have h : 128*(4*k+1)*(k+1) ≤ 512*(k+1)^2 := by ring_nf; omega
  have h' := Nat.pow_le_pow_left h (14*D)
  rwa [mul_pow 512 ((k+1)^2), ← pow_mul, show 2*(14*D) = 28*D by ring] at h'

/-- For fixed dimension, the integer dictionary has a polynomial cost in the length
and a factor `H^6` independent of dimension. -/
theorem shellDictionary_bound (k D H : ℕ) (hH : 0 < H) :
    (128*(4*k+1)*(k+1))^(14*D)*(D*H^2+1)^3 ≤
      (512^(14*D)*(D+1)^3)*(k+1)^(28*D)*H^6 := by
  have hh : 1 ≤ H^2 := pow_pos hH _
  have he : D*H^2+1 ≤ (D+1)*H^2 := by rw [add_mul, one_mul]; omega
  calc _ ≤ (512^(14*D)*(k+1)^(28*D))*(((D+1)*H^2)^3) := Nat.mul_le_mul (shellFine_bound k D) (Nat.pow_le_pow_left he _)
       _ = _ := by ring

/-- The analogous polynomial envelope for the original real shell. -/
theorem shellRealDictionary_bound (k D R : ℕ) (hR : 0 < R) :
    (128*(4*k+1)*(k+1))^(14*D)*(4*(k*(2*(D*R^2)+1)+1)^3) ≤
      (512^(14*D)*4*(2*D+2)^3)*(k+1)^(28*D+3)*R^6 := by
  have hr : 1 ≤ R^2 := pow_pos hR _
  have ha : 2*(D*R^2)+1 ≤ (2*D+1)*R^2 := by rw [add_mul, one_mul, mul_assoc]; omega
  have hb : k*(2*(D*R^2)+1)+1 ≤ (k+1)*((2*D+2)*R^2) := by
    have ht := Nat.mul_le_mul_left k ha
    have hc : 1 ≤ (2*D+1)*R^2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    calc k*(2*(D*R^2)+1)+1 ≤ (k+1)*((2*D+1)*R^2) := by rw [add_mul, one_mul]; omega
         _ ≤ _ := by gcongr; omega
  calc _ ≤ (512^(14*D)*(k+1)^(28*D))*(4*((k+1)*((2*D+2)*R^2))^3) :=
         Nat.mul_le_mul (shellFine_bound k D) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb _))
       _ = _ := by rw [pow_add]; ring

end LogCut
