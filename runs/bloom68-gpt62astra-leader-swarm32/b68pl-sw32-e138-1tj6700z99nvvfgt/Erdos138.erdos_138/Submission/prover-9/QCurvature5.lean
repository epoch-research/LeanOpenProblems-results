import Submission.QDefs
import Submission.CurvaturePartial20

/-! # A common positive integer curvature on all occupied quantized rows -/

open scoped BigOperators

namespace Erdos138.Q

private theorem bin_eq_lab {U S : ℕ} (hU : 0 < U) (hS : 0 < S) (x : ℕ) :
    Curve.bin S U x = (S*x/U)%S := by
  have hbound : S*(x%U)/U<S := by
    apply (Nat.div_lt_iff_lt_mul hU).2
    exact Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ hU) hS
  rw [← Nat.mod_add_div x U, Nat.mul_add, ← Nat.mul_left_comm U S (x/U), Nat.add_mul_div_left _ _ hU,
      Nat.add_mul_mod_self_left]
  simp [Curve.bin, Nat.mod_eq_of_lt hbound]

private theorem word_of_labeq {B m S x y : ℕ} (hB : 0 < B) (hS : 0 < S)
    (h : lab B m S x hS = lab B m S y hS) : Curve.word S B m x = Curve.word S B m y := by
  funext i
  have hi := congrArg Fin.val (congrFun h i)
  change Curve.bin _ _ _ = Curve.bin _ _ _
  rw [bin_eq_lab (pow_pos hB _) hS, bin_eq_lab (pow_pos hB _) hS]
  exact hi

theorem energy_lt_RBound (B m x : ℕ) (hB : 0 < B) : energy B m x < RBound B m := by
  have hle : ∀ i : Fin m, (digit B x i.val)^2 ≤ B^2 := by
    intro i; exact Nat.pow_le_pow_left (Nat.le_of_lt (Nat.mod_lt _ hB)) _
  have := Finset.sum_le_sum (s:=Finset.univ) (fun (i : Fin m) _ => hle i)
  simpa [energy, RBound, Nat.lt_succ_iff] using this

/-- All row restrictions of the quadratic energy have the same nonzero curvature,
after scaling by an integer less than `k`. -/
theorem exists_energy_curve {B m S k a d N : ℕ} (hB : 1 < B) (hm : 0 < m) (hk : 1 < k)
    (hs : 0 < S) (hSk : 2*k ≤ S) (hN : N ≤ B^m) (hf : Feasible N k a d) :
    ∃ h C : ℕ, 0 < h ∧ h < k ∧ 0 < C ∧ C ≤ m*B^2 ∧ ∀ w : Row m S, ∃ A D : ℤ,
      ∀ t : Fin k, lab B m S (a+t.val*d) hs = w →
        (h:ℤ)^2 * (energy B m (a+t.val*d):ℤ) = A + D*(t.val:ℤ) + (C:ℤ)*(t.val:ℤ)^2 := by
  classical
  let X (t:Fin k) : ℕ := a+t.val*d
  let W (t:Fin k) := lab B m S (X t) hs
  let e (t:Fin k) (i:Fin m) : ℤ := (digit B (X t) i.val : ℕ)
  have hB' : 0 < B := by omega
  have hX (t:Fin k) : X t < B^m := by
    have ht : t.val ≤ k-1 := by have := t.isLt; omega
    exact (lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right d ht) a) hf.2.2.2).trans_le hN
  have he (t:Fin k) : (energy B m (X t):ℤ) = ∑ i : Fin m, (e t i)^2 := by simp [energy, e]
  by_cases rep : ∃ r s : Fin k, r < s ∧ W s = W r
  · obtain ⟨r,s,hrs,hw⟩ := rep
    let v (i:Fin m) : ℤ := e s i - e r i
    let h := s.val - r.val
    let C0 : ℤ := ∑ i : Fin m, (v i)^2
    have hh : (h:ℤ) = (s.val:ℤ) - (r.val:ℤ) := by exact Int.ofNat_sub hrs.le
    have hsec (t u:Fin k) (hwu:W t = W u) (i:Fin m) :
        (h:ℤ) * (e t i - e u i) = ((t.val:ℤ) - (u.val:ℤ))*v i := by
      rw [hh]
      exact Curve.digit_secants hB' hSk r s t u (word_of_labeq hB' hs hw) (word_of_labeq hB' hs hwu) i
    have hCpos : 0 < C0 := by
      have hne : X s ≠ X r := by
        dsimp [X]; exact ne_of_gt (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hrs hf.2.2.1) _)
      obtain ⟨i, hi⟩ := Curve.digits_distinguish hB' (hX s) (hX r) hne
      have hvi : v i ≠ 0 := sub_ne_zero.mpr hi
      exact Finset.sum_pos' (fun j _ => sq_nonneg (v j)) ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hvi⟩
    have hCbound : C0 ≤ (m:ℤ)*(B:ℤ)^2 := by
      have he_lt (t:Fin k) (i:Fin m) : e t i < (B:ℤ) := by
        change (↑((X t)/B^i.val % B):ℤ)<(B:ℤ)
        exact_mod_cast Nat.mod_lt ((X t)/B^i.val) hB'
      have he_nn (t:Fin k) (i:Fin m) : 0 ≤ e t i := Int.natCast_nonneg _
      have hv_sq (i:Fin m) : (v i)^2 ≤ (B:ℤ)^2 := by
        apply sq_le_sq' <;> dsimp [v] <;> linarith [he_lt r i, he_lt s i, he_nn r i, he_nn s i]
      simpa [C0] using Finset.sum_le_sum (s:=Finset.univ) (fun (i:Fin m) _ => hv_sq i)
    refine ⟨h, C0.toNat, ?_, ?_, by omega, ?_, ?_⟩
    · dsimp [h]; omega
    · dsimp [h]; have := s.isLt; omega
    · exact_mod_cast (show (C0.toNat:ℤ) ≤ (m:ℤ)*(B:ℤ)^2 by omega)
    intro w
    by_cases hrow : ∃ u : Fin k, W u = w
    · obtain ⟨u, hwu⟩ := hrow
      let b (i:Fin m) := (h:ℤ)*e u i - (u.val:ℤ)*v i
      refine ⟨∑ i, (b i)^2, ∑ i, 2*(b i)*(v i),?_⟩
      intro t hwt
      have hc (i:Fin m) : (h:ℤ) * e t i = b i + (t.val:ℤ)*v i := by
        dsimp [b]; linear_combination hsec t u (hwt.trans hwu.symm) i
      change (h:ℤ)^2*(energy B m (X t):ℤ) = _
      rw [he, Int.toNat_of_nonneg hCpos.le]
      dsimp only [C0]
      rw [Finset.mul_sum,Finset.sum_mul,Finset.sum_mul,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _
      rw [←mul_pow, hc i]; ring
    · exact ⟨0,0,fun t ht => False.elim (hrow ⟨t,ht⟩)⟩
  · refine ⟨1,1,by decide,hk,by decide,Nat.one_le_iff_ne_zero.mpr (by positivity),?_⟩
    intro w
    by_cases hrow : ∃ u : Fin k, W u = w
    · obtain ⟨u, hwu⟩ := hrow
      refine ⟨(energy B m (X u):ℤ) - (u.val:ℤ)^2, 0, ?_⟩
      intro t hwt
      have htu : t = u := by
        rcases lt_trichotomy t u with h|h|h
        · exact False.elim (rep ⟨t,u,h,hwu.trans hwt.symm⟩)
        · exact h
        · exact False.elim (rep ⟨u,t,h,hwt.trans hwu.symm⟩)
      subst t
      dsimp [X]; ring
    · exact ⟨0,0,fun t ht => False.elim (hrow ⟨t,ht⟩)⟩

end Erdos138.Q
