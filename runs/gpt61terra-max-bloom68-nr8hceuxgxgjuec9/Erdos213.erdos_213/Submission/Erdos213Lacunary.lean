import Mathlib

/-!
# Lacunary distance classes: local metric lemmas

The arguments here require only the ordinary triangle inequalities.  A
`Lacunary` set has any two unequal positive lengths in a ratio of at least
2.  Powers of two in a fixed positive scale give an example.
-/
namespace Erdos213Lacunary

/-- Two lengths are equal or their ratio is at least two. -/
def Separated (x y : ℝ) : Prop := x = y ∨ 2*x ≤ y ∨ 2*y ≤ x

lemma separated_symm {x y : ℝ} (h : Separated x y) : Separated y x := by
  rcases h with h | h | h
  · exact Or.inl h.symm
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)

lemma two_power_separated (t : ℝ) (ht : 0 < t) (k l : ℕ) :
    Separated (t*(2 : ℝ)^k) (t*(2 : ℝ)^l) := by
  rcases lt_trichotomy k l with h | h | h
  · right; left
    have hp : (2 : ℝ)^(k+1) ≤ (2 : ℝ)^l :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    rw [pow_succ] at hp
    have hh := mul_le_mul_of_nonneg_left hp (le_of_lt ht)
    nlinarith
  · left; rw [h]
  · right; right
    have hp : (2 : ℝ)^(l+1) ≤ (2 : ℝ)^k :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    rw [pow_succ] at hp
    have hh := mul_le_mul_of_nonneg_left hp (le_of_lt ht)
    nlinarith

/-- The maximum of a strictly nondegenerate triangle with pairwise
lacunary positive sides occurs at least twice. -/
lemma maximum_shared {x y z : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hxz : x ≤ z) (hyz : y ≤ z) (hxsep : Separated x z) (hysep : Separated y z)
    (htri : z < x+y) : x=z ∨ y=z := by
  by_contra hn
  push Not at hn
  have hx2 : 2*x ≤ z := by
    rcases hxsep with he | he | he
    · exact (hn.1 he).elim
    · exact he
    · linarith
  have hy2 : 2*y ≤ z := by
    rcases hysep with he | he | he
    · exact (hn.2 he).elim
    · exact he
    · linarith
  linarith

/-- Every nondegenerate triangle with positive 2-lacunary sides is
isosceles with its unequal side no longer than the equal sides. -/
theorem lacunary_triangle_shape (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : Separated a b) (hac : Separated a c) (hbc : Separated b c)
    (hta : a < b+c) (htb : b < a+c) (htc : c < a+b) :
    (a=b ∧ c≤a) ∨ (a=c ∧ b≤a) ∨ (b=c ∧ a≤b) := by
  rcases le_total a b with hab' | hba'
  · rcases le_total b c with hbc' | hcb'
    · have hh := maximum_shared ha hb (le_trans hab' hbc') hbc' hac hbc htc
      rcases hh with he | he
      · exact Or.inr (Or.inl ⟨he,by linarith⟩)
      · exact Or.inr (Or.inr ⟨he,hab'⟩)
    · have hh := maximum_shared ha hc hab' hcb' hab (separated_symm hbc) htb
      rcases hh with he | he
      · exact Or.inl ⟨he,by linarith⟩
      · exact Or.inr (Or.inr ⟨he.symm,hab'⟩)
  · rcases le_total a c with hac' | hca'
    · have hh := maximum_shared hb ha (le_trans hba' hac') hac' hbc hac (by linarith)
      rcases hh with he | he
      · exact Or.inr (Or.inr ⟨he,by linarith⟩)
      · exact Or.inr (Or.inl ⟨he, hba'⟩)
    · have hh := maximum_shared hb hc hba' hca' (separated_symm hab)
        (separated_symm hac) hta
      rcases hh with he | he
      · exact Or.inl ⟨he.symm,hca'⟩
      · exact Or.inr (Or.inl ⟨he.symm,hba'⟩)

lemma separated_ordered_shape {base long : ℝ} (hb : 0 < base) (hbl : base ≤ long)
    (hsep : Separated base long) : long = base ∨ 2*base ≤ long := by
  rcases hsep with he | he | he
  · exact Or.inl he.symm
  · exact Or.inr he
  · linarith

/-- On a triangle with a long doubled side, an outside point whose two
base distances are unequal and lacunary is farther from the apex than the
short base length. -/
lemma apex_gt_base {a L r s z : ℝ}
    (hlong : 2*a ≤ L) (hne : r ≠ s) (hsep : Separated r s)
    (hrs : r < s+a) (hsr : s < r+a)
    (hLr : L < r+z) (hLs : L < s+z) : a < z := by
  rcases hsep with he | he | he
  · exact (hne he).elim
  · linarith
  · linarith

/-- If two unequal lacunary legs are both larger than `a`, their third
side is larger than `a`. -/
lemma base_gt_of_lacunary_legs {a b r s : ℝ}
    (har : a < r) (has : a < s) (hne : r ≠ s) (hsep : Separated r s)
    (hrs : r < s+b) (hsr : s < r+b) : a < b := by
  rcases hsep with he | he | he
  · exact (hne he).elim
  · linarith
  · linarith

/-- Three mutually distinct lacunary distances cannot be the distances
from a point to all three vertices of an equilateral triangle. -/
lemma three_lacunary_legs_not_equilateral {a x y z : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hsep1 : Separated x y) (hsep2 : Separated x z) (hsep3 : Separated y z)
    (h1 : x < y+a) (h2 : y < x+a) (h3 : a < x+y)
    (h4 : x < z+a) (h5 : z < x+a) (h6 : a < x+z)
    (h7 : y < z+a) (h8 : z < y+a) (h9 : a < y+z) : False := by
  rcases hsep1 with he | he | he
  · exact hxy he
  all_goals rcases hsep2 with hf | hf | hf
  all_goals try exact hxz hf
  all_goals rcases hsep3 with hg | hg | hg
  all_goals try exact hyz hg
  all_goals linarith

/-- A non-isosceles pair of lacunary legs whose third side is `delta`
has a maximum strictly greater than `2 delta / 3`. -/
lemma large_max_of_unequal {delta r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hne : r ≠ s) (hsep : Separated r s) (htri : delta < r+s) :
    2*delta < 3*max r s := by
  rcases hsep with he | he | he
  · exact (hne he).elim
  · have hm : max r s = s := max_eq_right (by linarith)
    rw [hm]; linarith
  · have hm : max r s = r := max_eq_left (by linarith)
    rw [hm]; linarith

/-- Circle-cover arithmetic.  Choose the smallest maximum `w` over the
non-isosceles common neighbours of a fixed pair.  Every such neighbour has
one of its two distances equal to `w`. -/
lemma smallest_max_covers {delta w r s : ℝ}
    (hw : 2*delta < 3*w) (hr : 0 < r) (hs : 0 < s)
    (hne : r ≠ s) (hsep : Separated r s)
    (hwr : Separated w r) (hws : Separated w s)
    (hmin : w ≤ max r s)
    (hrs : r < s+delta) (hsr : s < r+delta) : r = w ∨ s = w := by
  rcases le_total r s with h | h
  · have hm : max r s = s := max_eq_right h
    rw [hm] at hmin
    rcases hws with hsw | hsw | hsw
    · exact Or.inr hsw.symm
    · rcases hsep with he | he | he
      · exact (hne he).elim
      · rcases hwr with hwr | hwr | hwr
        · exact Or.inl hwr.symm
        · linarith
        · linarith
      · linarith
    · linarith
  · have hm : max r s = r := max_eq_left h
    rw [hm] at hmin
    rcases hwr with hrw | hrw | hrw
    · exact Or.inl hrw.symm
    · rcases hsep with he | he | he
      · exact (hne he).elim
      · linarith
      · rcases hws with hws | hws | hws
        · exact Or.inr hws.symm
        · linarith
        · linarith
    · linarith

#print axioms two_power_separated
#print axioms apex_gt_base
#print axioms three_lacunary_legs_not_equilateral
#print axioms smallest_max_covers
end Erdos213Lacunary
