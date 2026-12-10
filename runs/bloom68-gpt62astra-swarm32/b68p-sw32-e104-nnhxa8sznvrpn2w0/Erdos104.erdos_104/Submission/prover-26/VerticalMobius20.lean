import Mathlib

/-! # Words in the fixed-abscissa scalar pencil

A word is oriented: `s` takes `y` to the common `x`, and `t` takes `x` to `z`.
The degree-two graph equation involves no division. Comparing its constant
and leading cross-coefficients distinguishes even the sign of `t-s`.
-/

noncomputable section
namespace Erdos104.VerticalLine20

/-- One scalar incidence, with no choice of square roots. -/
abbrev Rel (x y s : ℝ) : Prop := (x+s)*(y+s) = 4*s

/-- A general denominator-cleared fractional linear graph. -/
def Bilin (a b c d y z : ℝ) : Prop := (c*y+d)*z = a*y+b

/-- The graph of the word `(s,t)`; away from its pole it gives `z = f_t (f_s y)`. -/
def Graph (s t y z : ℝ) : Prop :=
  Bilin (t*(4-(t-s))) (-(t*s*(t-s))) (t-s) (s*(4+(t-s))) y z

theorem graph_of_rel {x y z s t : ℝ} (h : Rel x y s) (h' : Rel x z t) : Graph s t y z := by
  unfold Rel at h h'
  have hd : (t-s)*y+s*(4+(t-s)) = (y+s)*(x+t) := by linear_combination -h
  have he : ((t-s)*y+s*(4+(t-s)))*(z+t) = (y+s)*(4*t) := by
    rw [hd, mul_assoc, h']
  unfold Graph Bilin
  linear_combination he

private lemma bilin_snd_unique {a b c d y z z' : ℝ} (hn : a*d-b*c ≠ 0)
    (h : Bilin a b c d y z) (h' : Bilin a b c d y z') : z = z' := by
  unfold Bilin at h h'
  apply mul_left_cancel₀ (b := z) (c := z') (a := c*y+d) _ (h.trans h'.symm)
  intro he
  apply hn
  linear_combination (a-c*z)*he + c*h

theorem graph_snd_unique {s t y z z' : ℝ} (hs : 0 < s) (ht : 0 < t)
    (h : Graph s t y z) (h' : Graph s t y z') : z = z' := by
  apply bilin_snd_unique _ h h'
  have he : t*(4-(t-s))*(s*(4+(t-s))) - (-(t*s*(t-s)))*(t-s) = 16*s*t := by ring
  rw [he]; positivity

/-- Distinct points on this graph have distinct first coordinates. -/
lemma graph_fst_ne {s t : ℝ} (hs : 0 < s) (ht : 0 < t) {p q : ℝ × ℝ}
    (hp : Graph s t p.1 p.2) (hq : Graph s t q.1 q.2) (hne : p ≠ q) : p.1 ≠ q.1 := by
  intro he; apply hne; apply Prod.ext he
  rw [← he] at hq
  exact graph_snd_unique hs ht hp hq

private lemma quad_three {a b c p q r : ℝ} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hp : a*p^2+b*p+c=0) (hq : a*q^2+b*q+c=0) (hr : a*r^2+b*r+c=0) : a = 0 ∧ c = 0 := by
  have ha : a*((p-q)*(p-r)*(q-r))=0 := by linear_combination (q-r)*hp - (p-r)*hq + (p-q)*hr
  have hn := mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hpq) (sub_ne_zero.mpr hpr))
    (sub_ne_zero.mpr hqr)
  obtain rfl := (mul_eq_zero.mp ha).resolve_right hn
  have hb : b*(p-q)=0 := by linear_combination hp - hq
  obtain rfl := (mul_eq_zero.mp hb).resolve_right (sub_ne_zero.mpr hpq)
  simpa using hp

private lemma cross_coeffs {a b c d A B C D : ℝ} {p q r : ℝ × ℝ}
    (hpq : p.1 ≠ q.1) (hpr : p.1 ≠ r.1) (hqr : q.1 ≠ r.1)
    (hp : Bilin a b c d p.1 p.2) (hq : Bilin a b c d q.1 q.2) (hr : Bilin a b c d r.1 r.2)
    (hP : Bilin A B C D p.1 p.2) (hQ : Bilin A B C D q.1 q.2) (hR : Bilin A B C D r.1 r.2) :
    a*C = A*c ∧ b*D = B*d := by
  have hh (y z : ℝ) (h : Bilin a b c d y z) (H : Bilin A B C D y z) :
      (a*C-A*c)*y^2 + (a*D+b*C-A*d-B*c)*y + (b*D-B*d) = 0 := by
    unfold Bilin at h H
    linear_combination (c*y+d)*H - (C*y+D)*h
  have ⟨ha, hb⟩ := quad_three hpq hpr hqr (hh _ _ hp hP) (hh _ _ hq hQ) (hh _ _ hr hR)
  exact ⟨sub_eq_zero.mp ha, sub_eq_zero.mp hb⟩

private lemma recover {s t S T d e : ℝ} (hs : 0 < s) (ht : 0 < t) (hS : 0 < S) (hT : 0 < T)
    (hd : d ≠ 0) (hd4 : d < 4) (he4 : e < 4)
    (ha : t*(4-d)*e = T*(4-e)*d) (hb : -(t*s*d)*(S*(4+e)) = -(T*S*e)*(s*(4+d))) :
    d = e ∧ t = T := by
  have hb' : t*d*(4+e) = T*e*(4+d) := by
    apply mul_left_cancel₀ (mul_ne_zero hs.ne' hS.ne')
    linear_combination -hb
  have heq : t*(e^2-d^2) = 0 := by
    linear_combination (e*(4+d)/16)*ha - (d*(4-e)/16)*hb'
  have hed := sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left ht.ne'))
  rcases hed with rfl | hed
  · refine ⟨rfl, mul_right_cancel₀ (mul_ne_zero (sub_pos.mpr hd4).ne' hd) ?_⟩
    linear_combination ha
  · subst e
    have h : (t*(4-d)+T*(4- -d))*d=0 := by linear_combination -ha
    have hn : 0 < t*(4-d)+T*(4- -d) := add_pos (mul_pos ht (sub_pos.mpr hd4))
      (mul_pos hT (sub_pos.mpr he4))
    exact (mul_ne_zero hn.ne' hd h).elim

/-- Three distinct (finite, unmarked) graph points determine the entire ordered
word in this pencil. The second word need not a priori be off-diagonal. -/
theorem word_eq_of_three {s t S T : ℝ} (hs : 0 < s ∧ s < 4) (ht : 0 < t ∧ t < 4)
    (hS : 0 < S ∧ S < 4) (hT : 0 < T ∧ T < 4) (hne : s ≠ t)
    {p q r : ℝ × ℝ} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hp : Graph s t p.1 p.2) (hq : Graph s t q.1 q.2) (hr : Graph s t r.1 r.2)
    (hP : Graph S T p.1 p.2) (hQ : Graph S T q.1 q.2) (hR : Graph S T r.1 r.2) :
    (s,t) = (S,T) := by
  have ⟨ha,hb⟩ := cross_coeffs (graph_fst_ne hs.1 ht.1 hp hq hpq)
    (graph_fst_ne hs.1 ht.1 hp hr hpr) (graph_fst_ne hs.1 ht.1 hq hr hqr) hp hq hr hP hQ hR
  have ⟨h₁,h₂⟩ := recover hs.1 ht.1 hS.1 hT.1 (sub_ne_zero.mpr hne.symm)
    (by linarith [ht.2, hs.1]) (by linarith [hT.2,hS.1]) ha hb
  exact Prod.ext (by linarith) h₂

open MvPolynomial

/-- Polynomial support in the *scalar output* coordinates `(y,z)`. -/
def wordPoly (s t : ℝ) : MvPolynomial (Fin 2) ℝ :=
  (C (t-s)*X 0+C (s*(4+(t-s))))*X 1 - (C (t*(4-(t-s)))*X 0+C (-(t*s*(t-s))))

lemma eval_wordPoly_iff (s t y z : ℝ) : eval ![y,z] (wordPoly s t) = 0 ↔ Graph s t y z := by
  simp [wordPoly, Graph, Bilin, sub_eq_zero]

lemma wordPoly_ne_zero {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : s ≠ t) : wordPoly s t ≠ 0 := by
  intro he
  have h := (eval_wordPoly_iff s t 0 0).mp (by simp [he])
  have hn := mul_ne_zero (mul_ne_zero ht.ne' hs.ne') (sub_ne_zero.mpr hst.symm)
  simp [Graph, Bilin, hn] at h

lemma totalDegree_wordPoly_le (s t : ℝ) : (wordPoly s t).totalDegree ≤ 2 := by
  unfold wordPoly
  repeat' first | grw [totalDegree_sub] | grw [totalDegree_add] | grw [totalDegree_mul]
  simp only [totalDegree_X, totalDegree_C]; decide

end Erdos104.VerticalLine20
