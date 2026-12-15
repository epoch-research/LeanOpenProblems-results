import Submission.Test

/-! # Boundary degree test

The two right-hand quadrants together with the left half-plane form the
three sectors for a Sperner-type parity test. A flag with nonzero test
must be in a bounded part of the patch. The outer boundary always gives
an odd test, even after moving all points by a bounded distance.
-/

namespace Erdos508.Parity
open Finset
noncomputable section

namespace Sector

def hi (x : ℂ) := bit (0 ≤ x.re ∧ 0 ≤ x.im)
def lo (x : ℂ) := bit (0 ≤ x.re ∧ x.im < 0)
def cut (x y : ℂ) := hi x * lo y + hi y * lo x

def flag (x y z : ℂ) := cut x y + cut y z + cut z x

lemma symm (x y : ℂ) : cut x y = cut y x := add_comm _ _
lemma diag (x : ℂ) : cut x x = 0 := F.add_eq_zero _

variable {p x y z : ℂ}

lemma re_abs (d : dist p x ≤ 10) : |p.re - x.re| ≤ 10 := by
  rw [dist_eq_norm] at d
  exact le_trans (Complex.abs_re_le_norm (p-x)) d

lemma im_abs (d : dist p x ≤ 10) : |p.im - x.im| ≤ 10 := by
  rw [dist_eq_norm] at d
  exact le_trans (Complex.abs_im_le_norm (p-x)) d

lemma right (h : 0 ≤ x.re) (g : 0 ≤ y.re) : cut x y = lo x + lo y ∧ cut x y = hi x + hi y := by
  rcases lt_or_ge x.im 0 with a|a <;> rcases lt_or_ge y.im 0 with b|b <;>
    simp [cut,hi,lo,h,g,a,b,not_lt.mpr,not_le.mpr,F.add_eq_zero]

lemma left (h : x.re < 0) (g : y.re < 0) : cut x y = lo x + lo y ∧ cut x y = hi x + hi y := by
  simp [cut,hi,lo,not_le.mpr h,not_le.mpr g]

lemma potential (d : 25 ≤ ‖p‖) (a : dist p x ≤ 10) (b : dist p y ≤ 10) :
    (0 ≤ p.im → cut x y = lo x + lo y) ∧ (p.im ≤ 0 → cut x y = hi x + hi y) := by
  by_cases hr : 11 ≤ p.re
  · have c := abs_le.mp (re_abs a)
    have e := abs_le.mp (re_abs b)
    exact ⟨fun _ => (right (by linarith) (by linarith)).1,
      fun _ => (right (by linarith) (by linarith)).2⟩
  by_cases hl : p.re ≤ -11
  · have c := abs_le.mp (re_abs a)
    have e := abs_le.mp (re_abs b)
    exact ⟨fun _ => (left (by linarith) (by linarith)).1,
      fun _ => (left (by linarith) (by linarith)).2⟩
  have w : 14 ≤ |p.im| := by
    have : |p.re| < 11 := abs_lt.mpr (by constructor <;> linarith)
    linarith [Complex.norm_le_abs_re_add_abs_im p]
  have c := abs_le.mp (im_abs a)
  have e := abs_le.mp (im_abs b)
  constructor
  · intro h
    rw [abs_of_nonneg h] at w
    simp [cut,lo,show ¬x.im < 0 by linarith,show ¬y.im < 0 by linarith]
  · intro h
    rw [abs_of_nonpos h] at w
    simp [cut,hi,show ¬0 ≤ x.im by linarith,show ¬0 ≤ y.im by linarith]

lemma telescope (a b c : F) : a + b + (b + c) = a + c := by
  rw [← add_assoc, add_assoc a, F.add_eq_zero,add_zero]

lemma small (a : dist p x ≤ 10) (b : dist p y ≤ 10) (c : dist p z ≤ 10)
    (h : flag x y z ≠ 0) : ‖p‖ ≤ 25 := by
  by_contra! d
  apply h
  rcases le_total 0 p.im with e|e
  · rw [flag,(potential d.le a b).1 e,(potential d.le b c).1 e,(potential d.le c a).1 e,
      telescope,add_comm (lo z),F.add_eq_zero]
  · rw [flag,(potential d.le a b).2 e,(potential d.le b c).2 e,(potential d.le c a).2 e,
      telescope,add_comm (hi z),F.add_eq_zero]

def broken (v : ℂ → ℂ) (w : ℂ → ℂ → ℂ) (x y : ℂ) : F :=
  cut (v x) (w x y) + cut (w x y) (v y)

lemma broken_symm (v : ℂ → ℂ) (w : ℂ → ℂ → ℂ) (hs : ∀ x y, w x y = w y x) (x y : ℂ) :
    broken v w x y = broken v w y x := by
  rw [broken,broken,hs x y,symm (v x),symm _ (v y),add_comm]

lemma broken_diag (v : ℂ → ℂ) (w : ℂ → ℂ → ℂ) (x : ℂ) : broken v w x x = 0 := by
  rw [broken,symm,F.add_eq_zero]

lemma sum_path (m n : ℕ) (a b : ℕ → F) (h : ∀ k, m ≤ k → k < m+n → b k = a k + a (k+1)) :
    ∑ k ∈ range n, b (m+k) = a m + a (m+n) := by
  induction n with
  | zero => simp [F.add_eq_zero]
  | succ n ih =>
    rw [sum_range_succ,ih (fun k hk h' => h k hk (by omega)), h _ (by omega) (by omega),telescope,Nat.add_assoc]

end Sector

namespace Patch
open Sector
variable {δ R : ℝ} {T : Type} [Fintype T] (P : Patch δ R T)

lemma rim_im (n : ℕ) : (P.rim n).im = R * (P.u n).im := by
  rw [Mesh.rim,Complex.smul_im,smul_eq_mul]

theorem odd_boundary (v : ℂ → ℂ) (w : ℂ → ℂ → ℂ)
    (hs : ∀ x y, w x y = w y x) (hv : ∀ x, dist x (v x) ≤ 4)
    (hw : ∀ x y, dist x y ≤ δ → dist x (w x y) ≤ 4) :
    ∑ t, (P.tri t).bd (broken v w) = 1 := by
  let b (k : ℕ) := broken v w (P.rim k) (P.rim (k+1))
  have dm (k : ℕ) : dist (P.rim k) (P.rim (k+1)) ≤ δ := P.rimstep k
  have d (k : ℕ) : 25 ≤ ‖P.rim k‖ := by rw [P.rim_norm]; linarith [P.large]
  have a (k : ℕ) := potential (d k) (le_trans (hv _) (by norm_num))
    (le_trans (hw _ _ (dm k)) (by norm_num))
  have e (k : ℕ) := potential (d k) (le_trans (hw _ _ (dm k)) (by norm_num))
    (show dist (P.rim k) (v (P.rim (k+1))) ≤ 10 by
      linarith [dist_triangle (P.rim k) (P.rim (k+1)) (v (P.rim (k+1))),dm k,
        hv (P.rim (k+1)),P.small])
  have up (k : ℕ) (_ : 0 ≤ k) (hk : k < 0+3*P.m) :
      b k = lo (v (P.rim k)) + lo (v (P.rim (k+1))) := by
    have z : 0 ≤ (P.rim k).im := by
      rw [P.rim_im]; exact mul_nonneg (by linarith [P.large]) (P.upper k (by omega))
    unfold b
    rw [broken, (a k).1 z,(e k).1 z,telescope]
  have dn (k : ℕ) (j : 3*P.m ≤ k) (hk : k < 3*P.m+3*P.m) :
      b k = hi (v (P.rim k)) + hi (v (P.rim (k+1))) := by
    have z : (P.rim k).im ≤ 0 := by
      rw [P.rim_im]; exact mul_nonpos_of_nonneg_of_nonpos (by linarith [P.large]) (P.lower k j (by omega))
    unfold b
    rw [broken, (a k).2 z,(e k).2 z,telescope]
  have ul := sum_path 0 (3*P.m) (fun k => lo (v (P.rim k))) b up
  simp only [zero_add] at ul
  have dl := sum_path (3*P.m) (3*P.m) (fun k => hi (v (P.rim k))) b dn
  have m := show 3*P.m + 3*P.m = 6*P.m by omega
  rw [m] at dl
  have y := P.periodic 0
  rw [zero_add] at y
  have rr : P.rim (6*P.m) = P.rim 0 := by rw [Mesh.rim,Mesh.rim,y]
  rw [rr] at dl
  rw [P.stokes _ (broken_symm v w hs) (broken_diag v w)]
  change ∑ k ∈ range (6*P.m), b k = 1
  rw [← m,sum_range_add,ul,dl]
  have r : 0 ≤ (v (P.rim 0)).re := by
    have h := abs_le.mp (re_abs (le_trans (hv (P.rim 0)) (by norm_num)))
    have a : (P.rim 0).re = R := by simp [Mesh.rim,P.first]
    linarith [P.large]
  have l : (v (P.rim (3*P.m))).re < 0 := by
    have h := abs_le.mp (re_abs (le_trans (hv (P.rim (3*P.m))) (by norm_num)))
    have a : (P.rim (3*P.m)).re = -R := by simp [Mesh.rim,P.mid]
    linarith [P.large]
  rcases lt_or_ge (v (P.rim 0)).im 0 with h|h
  · simp [lo,hi,r,not_le.mpr l,h,not_le.mpr h]
  · simp [lo,hi,r,not_le.mpr l,h,not_lt.mpr h]

end Patch
end
end Erdos508.Parity
