import Submission.LCShellGeometry

/-! # Integer-energy shell tags for residue clocks

No primality or coprimality assumption enters the shell proof. It only needs
injectivity of the residue *tuple* along the particular progression.
-/

namespace LogCut

open Finset

/-- Integer representative of the scaled clock. -/
def shellResidue {D : ℕ} (M : ℕ) (P : Fin D → ℕ) (n : ℕ) (j : Fin D) : ℕ := M*n % P j

/-- Raw (not reduced) rational clock. Its fractional part is the specified lift. -/
noncomputable def shellClock {D : ℕ} (M : ℕ) (P : Fin D → ℕ) (n : ℕ) (j : Fin D) : ℝ :=
  ((M*n : ℕ) : ℝ) / (P j : ℝ)

/-- One global key for a site, independent of the progression in which it occurs. -/
noncomputable def shellTag {D : ℕ} (k M : ℕ) (P : Fin D → ℕ) (n : ℕ) : (Fin D → ℤ) × ℕ :=
  (fun j => bin (4*k) (shellClock M P n j), ∑ j, (shellResidue M P n j)^2)

/-- Computable integer-only implementation of the same shell key. -/
def shellNatTag {D : ℕ} (k M : ℕ) (P : Fin D → ℕ) (n : ℕ) : (Fin D → ℤ) × ℕ :=
  (fun j => ((4*k*shellResidue M P n j / P j : ℕ) : ℤ), ∑ j, (shellResidue M P n j)^2)

theorem shellClock_fr {D : ℕ} (M : ℕ) (P : Fin D → ℕ) (n : ℕ) (j : Fin D) :
    fr (shellClock M P n j) = (shellResidue M P n j : ℝ) / (P j : ℝ) :=
  Int.fract_div_natCast_eq_div_natCast_mod

theorem shellTag_eq_nat {D : ℕ} (k M : ℕ) (P : Fin D → ℕ) (n : ℕ) :
    shellTag k M P n = shellNatTag k M P n := by
  refine Prod.ext ?_ ?_
  swap
  · rfl
  funext j
  change ⌊((4*k : ℕ) : ℝ)*fr (shellClock M P n j)⌋ = _
  rw [shellClock_fr, ←mul_div_assoc, ←Nat.cast_mul, Int.floor_div_natCast, Int.floor_natCast]
  exact (Int.natCast_ediv _ _).symm

/-- Integer affine lifts are sufficient for the public weak-path chart predicate. -/
theorem shellChart_of_integer {k D M : ℕ} (P : Fin D → ℕ) (n : Fin k → ℕ)
    (h : ∃ A B : Fin D → ℤ, ∀ t j, (shellResidue M P (n t) j : ℤ) = A j+(t.val : ℤ)*B j) :
    ShellChart (fun t => shellClock M P (n t)) := by
  obtain ⟨A,B,h⟩ := h
  refine ⟨fun j => (A j : ℝ)/(P j : ℝ),fun j => (B j : ℝ)/(P j : ℝ),?_⟩
  intro t j
  have hh : (shellResidue M P (n t) j : ℝ) = (A j : ℝ)+(t.val : ℝ)*(B j : ℝ) := by exact_mod_cast h t j
  rw [shellClock_fr,hh]; ring

theorem shellResidue_real {D : ℕ} (M : ℕ) (P : Fin D → ℕ) (n : ℕ) (j : Fin D) (hp : 0 < P j) :
    (shellResidue M P n j : ℝ) = (P j : ℝ) * fr (shellClock M P n j) := by
  rw [shellClock_fr]; field_simp [show (P j : ℝ) ≠ 0 by exact_mod_cast hp.ne']

theorem shellClock_AP {k D : ℕ} (M : ℕ) (P : Fin D → ℕ) (a d : ℕ) (t : Fin k) (j : Fin D) :
    shellClock M P (a+t.val*d) j = shellClock M P a j + (t.val : ℝ)*shellClock M P d j := by
  simp only [shellClock, Nat.cast_mul, Nat.cast_add]; ring

theorem shellTag_read {k D M a d : ℕ} (P : Fin D → ℕ) (hP : ∀ j, 0 < P j)
    (hinj : Function.Injective (fun t : Fin k => shellResidue M P (a+t.val*d)))
    (q : (Fin D → ℤ) × ℕ) :
    (univ.filter (fun t : Fin k => shellTag k M P (a+t.val*d) = q)).card ≤ 2 := by
  classical
  let n (t : Fin k) : ℕ := a+t.val*d
  let w (t : Fin k) (j : Fin D) : ℝ := shellResidue M P (n t) j
  have hw (t : Fin k) : shellScore (w t) = ((shellTag k M P (n t)).2 : ℝ) := by
    simp only [shellTag, shellScore, w, Nat.cast_sum, Nat.cast_pow]
  have hf (t s : Fin k) (h : shellTag k M P (n t) = shellTag k M P (n s)) (c : Fin D) :
      bin (4*k) (shellClock M P a c + (t.val : ℝ)*shellClock M P d c) =
        bin (4*k) (shellClock M P a c + (s.val : ℝ)*shellClock M P d c) := by
    rw [← shellClock_AP, ← shellClock_AP]
    exact congrArg (fun q : (Fin D → ℤ) × ℕ => q.1 c) h
  apply shellCard_le_two
  intro i hi j hj t ht hij hjt
  have hi' : shellTag k M P (n i) = q := (mem_filter.mp hi).2
  have hj' : shellTag k M P (n j) = q := (mem_filter.mp hj).2
  have ht' : shellTag k M P (n t) = q := (mem_filter.mp ht).2
  have hcol (c : Fin D) : ((t.val : ℝ)-j.val)*(w j c-w i c) = ((j.val : ℝ)-i.val)*(w t c-w j c) := by
    have he := shell_fine_interpolate (shellClock M P a c) (shellClock M P d c) hij hjt
      (hf i j (hi'.trans hj'.symm) c) (hf t j (ht'.trans hj'.symm) c)
    simp only [← shellClock_AP] at he
    dsimp only [w,n]
    simp only [shellResidue_real M P _ c (hP c)]
    linear_combination (P c : ℝ) * he
  have hne : w i ≠ w j := by
    intro he
    apply hij.ne
    apply hinj
    funext c
    change shellResidue M P (n i) c = shellResidue M P (n j) c
    exact Nat.cast_injective (R := ℝ) (congrFun he c)
  apply shellScore_no_triple (u := w i) (v := w j) (w := w t) _ _ hcol hne
  · rw [hw,hw,hi',hj']
  · rw [hw,hw,ht',hj']
  · apply sub_pos.mpr; exact_mod_cast (show j.val < t.val from hjt)
  · apply sub_nonneg.mpr; exact_mod_cast (show i.val ≤ j.val from hij.le)

end LogCut
