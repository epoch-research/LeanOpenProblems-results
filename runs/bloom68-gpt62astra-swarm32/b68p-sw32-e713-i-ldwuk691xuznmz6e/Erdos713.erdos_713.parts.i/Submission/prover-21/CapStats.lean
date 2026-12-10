import FormalConjecturesUtil

/-!
# Finite moment stability at a pair-codegree cap

For a symmetric incidence relation on a finite set, an ordered codegree cap and an
almost saturating edge count simultaneously control the deficit of all the codegrees
and the variance of the vertex degrees. The cap error is only a first-moment tail.
-/

open Fintype Finset
open scoped Classical

noncomputable section

namespace Erdos713.CapStats

variable {V : Type*} [Fintype V] (N : V → Finset V)

def codeg (x y : V) : ℕ := #(N x ∩ N y)

def flags : ℕ := ∑ x, #(N x)

def tail (h : ℕ) : ℕ :=
  ∑ x, ∑ y, if x ≠ y ∧ h < codeg N x y then codeg N x y else 0

def deficit (t : ℕ) : ℕ := ∑ x, ∑ y, (t - codeg N x y)

lemma flags_le_sq : flags N ≤ card V ^ 2 := by
  rw [pow_two]
  calc
    ∑ x, #(N x) ≤ ∑ _x : V, card V := sum_le_sum fun x _ => card_le_univ _
    _ = _ := by simp

lemma wedge_sum (hs : ∀ x y, x ∈ N y ↔ y ∈ N x) :
    (∑ x, ∑ y, codeg N x y) = ∑ z, (#(N z))^2 := by
  classical
  have hrow (x : V) : ∑ z : V, (if z ∈ N x then 1 else 0 : ℕ) = #(N x) := by
    simp only [← card_filter]
    congr 1
    ext z; simp
  have hterm (x y : V) : codeg N x y = ∑ z : V,
      (if z ∈ N x then 1 else 0 : ℕ) * (if z ∈ N y then 1 else 0 : ℕ) := by
    change #(N x ∩ N y) = _
    calc
      _ = ∑ z : V, (if z ∈ N x ∩ N y then 1 else 0 : ℕ) := by
        rw [← card_filter]; congr 1; ext z; simp
      _ = _ := by
        apply Finset.sum_congr rfl
        intro z _
        by_cases hx : z ∈ N x <;> simp [hx]
  simp_rw [hterm]
  calc
    _ = ∑ z : V, ∑ x : V, ∑ y : V,
        (if z ∈ N x then 1 else 0 : ℕ) * (if z ∈ N y then 1 else 0 : ℕ) := by
      conv_lhs => arg 2; intro x; rw [sum_comm]
      rw [sum_comm]
    _ = ∑ z, (#(N z))^2 := by
      apply Finset.sum_congr rfl
      intro z _
      simp_rw [← mul_sum, ← sum_mul, hs z, hrow]
      exact (pow_two _).symm

lemma mass_cap (h t : ℕ) (ht : t ≤ h) :
    deficit N t + ∑ x, ∑ y, codeg N x y ≤ h * card V ^ 2 + tail N h + flags N := by
  have hh (x y : V) : t - codeg N x y + codeg N x y ≤ h +
      (if x ≠ y ∧ h < codeg N x y then codeg N x y else 0) +
      (if x = y then #(N x) else 0) := by
    by_cases he : x = y
    · subst y
      simp [codeg]
      omega
    simp only [ne_eq, he, not_false_eq_true, true_and, if_false, add_zero]
    split <;> omega
  calc
    _ = ∑ x : V, ∑ y : V, (t - codeg N x y + codeg N x y) := by simp [deficit, sum_add_distrib]
    _ ≤ ∑ x : V, ∑ y : V, (h +
        (if x ≠ y ∧ h < codeg N x y then codeg N x y else 0) +
        (if x = y then #(N x) else 0)) := sum_le_sum fun x _ ↦ sum_le_sum fun y _ ↦ hh x y
    _ = _ := by simp [sum_add_distrib, tail, flags, pow_two]; ring

lemma defect_variance (hs : ∀ x y, x ∈ N y ↔ y ∈ N x) (h t : ℕ) (ht : t ≤ h)
    (d : ℝ) (hd : d^2 = (t:ℝ)*card V) :
    (deficit N t : ℝ) + (∑ y : V, ((#(N y):ℝ)-d)^2) ≤
      ((h:ℝ) - t)*(card V:ℝ)^2 + (tail N h:ℝ) + (flags N:ℝ) +
      2*d*((card V:ℝ)*d-(flags N:ℝ)) := by
  have hc := mass_cap N h t ht
  rw [wedge_sum N hs] at hc
  have hc' : (deficit N t:ℝ) + ∑ y : V, (#(N y):ℝ)^2 ≤
      (h:ℝ)*(card V:ℝ)^2 + (tail N h:ℝ) + (flags N:ℝ) := by exact_mod_cast hc
  have hsum : (∑ y : V, ((#(N y):ℝ) - d)^2) =
      (∑ y : V, (#(N y):ℝ)^2) - 2*d*(flags N:ℝ) + (card V:ℝ)*d^2 := by
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, flags, Nat.cast_sum,
      ← mul_sum, ← sum_mul, sum_const, card_univ, nsmul_eq_mul]
    ring
  rw [hsum]
  nlinarith [congrArg (fun u : ℝ => u * card V) hd]

/-- Real-valued version of the total positive codegree deficit. -/
lemma deficit_eq (t : ℕ) : (deficit N t : ℝ) =
    ∑ x, ∑ y, max ((t:ℝ) - codeg N x y) 0 := by
  simp only [deficit, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  by_cases ht : codeg N x y ≤ t
  · rw [Nat.cast_sub ht, max_eq_left]
    exact sub_nonneg.mpr (by exact_mod_cast ht)
  · rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero, max_eq_right]
    exact sub_nonpos.mpr (by exact_mod_cast (le_of_not_ge ht))

/-- Quantitative bounded tail + near-saturation stability.  The constants are absolute
and do not depend on a maximum degree. A small first-moment tail, small relative slack
`(h-t)/t`, and an edge-count lower bound suffice. -/
theorem statistics (hs : ∀ x y, x ∈ N y ↔ y ∈ N x) (h t : ℕ) (ht : t ≤ h)
    {d ε : ℝ} (hd : d^2 = (t:ℝ)*card V) (hdpos : 0 < d)
    (hgap : (h:ℝ)-t ≤ ε*t)
    (hdiag : (flags N:ℝ) ≤ ε*t*(card V:ℝ)^2)
    (htail : (tail N h:ℝ) ≤ ε*t*(card V:ℝ)^2)
    (he : (1-ε)*(card V:ℝ)*d ≤ (flags N:ℝ)) :
    (∑ y, (#(N y):ℝ)^2) ≤ (1+3*ε)*(t:ℝ)*(card V:ℝ)^2 ∧
    (deficit N t : ℝ) ≤ 5*ε*(t:ℝ)*(card V:ℝ)^2 ∧
    (∑ y, |(#(N y):ℝ)/d-1|)^2 ≤ 5*ε*(card V:ℝ)^2 := by
  have hc := mass_cap N h t ht
  rw [wedge_sum N hs] at hc
  have hc' : (deficit N t:ℝ) + ∑ y : V, (#(N y):ℝ)^2 ≤
      (h:ℝ)*(card V:ℝ)^2 + (tail N h:ℝ) + (flags N:ℝ) := by exact_mod_cast hc
  have hD : (0:ℝ) ≤ deficit N t := by positivity
  have hS : 0 ≤ (∑ y, ((#(N y):ℝ)-d)^2) := by positivity
  have hg := mul_le_mul_of_nonneg_right hgap (sq_nonneg (card V:ℝ))
  have hV := defect_variance N hs h t ht d hd
  have hbound : (deficit N t : ℝ) + (∑ y, ((#(N y):ℝ)-d)^2) ≤ 5*ε*(t:ℝ)*(card V:ℝ)^2 := by
    apply hV.trans
    have hed := mul_le_mul_of_nonneg_right he hdpos.le
    have hident (k : ℝ) : k * (card V : ℝ) * d ^ 2 = k * t * (card V : ℝ)^2 := by
      rw [hd]; ring
    nlinarith only [hg, htail, hdiag, hed, hident ε]
  refine ⟨by nlinarith only [hc', hg, htail, hdiag, hD], by linarith, ?_⟩
  have hCS := sum_mul_sq_le_sq_mul_sq univ
    (fun y : V ↦ |(#(N y):ℝ)/d-1|) (fun _ : V ↦ (1:ℝ))
  simp only [mul_one, sq_abs, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one] at hCS
  have hdiv : (∑ y, ((#(N y):ℝ)/d-1)^2) = (∑ y, ((#(N y):ℝ)-d)^2)/d^2 := by
    rw [sum_div]
    apply Finset.sum_congr rfl
    intro y _
    field_simp
  have hT : (∑ y, ((#(N y):ℝ)-d)^2)/d^2 ≤ 5*ε*card V := by
    apply (div_le_iff₀ (sq_pos_of_pos hdpos)).mpr
    rw [hd]
    nlinarith only [hD, hbound]
  rw [hdiv] at hCS
  calc
    _ ≤ _ := hCS
    _ ≤ (5*ε*card V)*(card V:ℝ) := mul_le_mul_of_nonneg_right hT (by positivity)
    _ = _ := by ring

/-- Convenient form using a freely prescribed positive error `δ` for the normalized
first degree moment.  We use the trivial `flags ≤ n²` only to dispose of the diagonal
as `t → ∞`. -/
theorem near_moments (hs : ∀ x y, x ∈ N y ↔ y ∈ N x) (h t : ℕ) (ht : t ≤ h)
    {d ε δ : ℝ} (hd : d^2 = (t:ℝ)*card V) (hdpos : 0 < d)
    (hε : 1 ≤ ε*t) (hgap : (h:ℝ)-t ≤ ε*t)
    (htail : (tail N h:ℝ) ≤ ε*t*(card V:ℝ)^2)
    (he : (1-ε)*(card V:ℝ)*d ≤ (flags N:ℝ)) (hδ : 0 ≤ δ) (herr : 5*ε ≤ δ^2) :
    (∑ y, (#(N y):ℝ)^2) ≤ (1+3*ε)*(t:ℝ)*(card V:ℝ)^2 ∧
    (∑ x, ∑ y, max ((t:ℝ)-codeg N x y) 0) ≤ 5*ε*(t:ℝ)*(card V:ℝ)^2 ∧
    (∑ y, |(#(N y):ℝ)/d-1|) ≤ δ*card V := by
  have hflag : (flags N:ℝ) ≤ (card V:ℝ)^2 := by exact_mod_cast flags_le_sq N
  have hdiag : (flags N:ℝ) ≤ ε*t*(card V:ℝ)^2 := by
    apply hflag.trans
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hε (sq_nonneg (card V:ℝ))
  obtain ⟨h1,h2,h3⟩ := statistics N hs h t ht hd hdpos hgap hdiag htail he
  rw [deficit_eq] at h2
  refine ⟨h1,h2,?_⟩
  have hh := mul_le_mul_of_nonneg_right herr (sq_nonneg (card V:ℝ))
  nlinarith only [h3, hh, mul_nonneg hδ (by positivity : (0:ℝ) ≤ card V)]

end Erdos713.CapStats

#print axioms Erdos713.CapStats.near_moments
