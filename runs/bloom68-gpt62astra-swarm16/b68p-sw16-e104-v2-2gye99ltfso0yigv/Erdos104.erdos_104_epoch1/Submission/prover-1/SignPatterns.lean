import Submission.SignCritical
import Submission.PowerCount

/-! Polynomial sign patterns in any finite number of real variables.
We count all ternary sign vectors, including their zero entries. -/

noncomputable section
open Finset MvPolynomial
open scoped BigOperators
namespace SignPatterns

variable {σ τ α : Type*} [Fintype σ] [Fintype τ] [Fintype α]

/-- The strict sign bound, for an indexed list of sample representatives. -/
theorem strict_card_le (P : τ → MvPolynomial σ ℝ) (x : α → σ → ℝ)
    (hnz : ∀ u j, eval (x u) (P j) ≠ 0)
    (hsep : ∀ u v, u ≠ v → ∃ j, eval (x u) (P j) * eval (x v) (P j) < 0) :
    Fintype.card α ≤ (2*((∑ j, (P j).totalDegree) + Fintype.card σ)+3) ^ Fintype.card σ := by
  obtain ⟨z, g, hinj, hd, he⟩ := SignCritical.exists_critical P x hnz hsep
  exact PowerCount.card_le_of_leading_powers z hinj _ g hd he

private lemma exists_gap {ι : Type*} [Finite ι] (f : ι → ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i, f i ≠ 0 → ε < |f i| := by
  classical
  let s := insert 1 ((fun t : ℝ => |t|) '' (Set.range f \ {0}))
  have hs : s.Finite := ((((Set.finite_range f).sdiff (t := {0})).image _).insert 1)
  have hne : s.Nonempty := ⟨1, Set.mem_insert _ _⟩
  obtain ⟨ε, hε, hg⟩ := (Set.finite_singleton (0 : ℝ)).exists_between (Set.singleton_nonempty _) hs hne (by
    rintro a (rfl : a = 0) b hb
    obtain rfl | ⟨t, ht, rfl⟩ := Set.mem_insert_iff.mp hb
    · norm_num
    · exact abs_pos.mpr ht.2)
  exact ⟨ε, hε 0 rfl, fun i hi => hg _ (Set.mem_insert_of_mem _ ⟨_, ⟨Set.mem_range_self i, hi⟩,rfl⟩)⟩

private lemma offset_signs (a b ε : ℝ) (hε : 0 < ε)
    (ha : a ≠ 0 → ε < |a|) (hb : b ≠ 0 → ε < |b|)
    (h : SignType.sign a ≠ SignType.sign b) :
    (a-ε)*(b-ε)<0 ∨ (a+ε)*(b+ε)<0 := by
  rw [mul_neg_iff, mul_neg_iff]
  grind only [sign_apply, abs_of_neg, abs_of_pos] 

/-- Counting general sign vectors. Signs at zeros cost just a doubling of the sum of degrees,
by replacing every test by two small translates simultaneously over the finite sample. -/
theorem card_le (P : τ → MvPolynomial σ ℝ) (x : α → σ → ℝ)
    (hsep : Function.Injective fun u j => SignType.sign (eval (x u) (P j))) :
    Fintype.card α ≤ (2*(2*(∑ j, (P j).totalDegree) + Fintype.card σ)+3) ^ Fintype.card σ := by
  obtain ⟨ε, he, hb⟩ := exists_gap fun ij : α × τ => eval (x ij.1) (P ij.2)
  let Q : (Bool × τ) → MvPolynomial σ ℝ := fun j => if j.1 then P j.2 - C ε else P j.2 + C ε
  have hv (u : α) (i : τ) (b : Bool) : eval (x u) (Q (b,i)) =
      if b then eval (x u) (P i)-ε else eval (x u) (P i)+ε := by cases b <;> simp [Q]
  have hnz (u : α) : ∀ ij, eval (x u) (Q ij) ≠ 0 := by
    rintro ⟨b,j⟩
    rw [hv]
    have ht := hb (u,j)
    change (eval (x u) (P j) ≠ 0 → ε < |eval (x u) (P j)|) at ht
    rcases lt_trichotomy (eval (x u) (P j)) 0 with h | h | h
    · specialize ht h.ne; rw [abs_of_neg h] at ht; cases b <;> simp <;> linarith
    · cases b <;> simp [h, he.ne']
    · specialize ht h.ne'; rw [abs_of_pos h] at ht; cases b <;> simp <;> linarith
  have hsep' (u v : α) (h : u ≠ v) : ∃ j, eval (x u) (Q j) * eval (x v) (Q j) < 0 := by
    obtain ⟨j,hj⟩ : ∃ j, SignType.sign (eval (x u) (P j)) ≠ SignType.sign (eval (x v) (P j)) := by
      by_contra! hbad; exact h (hsep (funext hbad))
    obtain hm | hp := offset_signs _ _ _ he (hb (u,j)) (hb (v,j)) hj
    · exact ⟨(true,j), by simpa only [hv, if_true] using hm⟩
    · exact ⟨(false,j), by simpa [hv] using hp⟩
  have hd : (∑ j, (Q j).totalDegree) ≤ 2 * ∑ j, (P j).totalDegree := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool, two_mul]
    refine add_le_add (sum_le_sum fun j _ => ?_) (sum_le_sum fun j _ => ?_)
    · exact totalDegree_sub_C_le _ _
    · exact (totalDegree_add _ _).trans (by simp)
  exact (strict_card_le Q x hnz hsep').trans (Nat.pow_le_pow_left (by omega) _)

/-- The number of sign patterns realized on an arbitrary finite set of points. -/
theorem card_image_le (P : τ → MvPolynomial σ ℝ) (V : Finset (σ → ℝ)) :
    (V.image fun z j => SignType.sign (eval z (P j))).card ≤
    (2*(2*(∑ j, (P j).totalDegree) + Fintype.card σ)+3) ^ Fintype.card σ := by
  classical
  let f (z : σ → ℝ) (j : τ) := SignType.sign (eval z (P j))
  have h (u : V.image f) : ∃ a : σ → ℝ, f a = u.val := by
    obtain ⟨a, -, ha⟩ := mem_image.mp u.property
    exact ⟨a, ha⟩
  have hsep : Function.Injective fun (u : V.image f) => f (h u).choose := by
    intro u v h'; exact Subtype.ext (((h u).choose_spec.symm.trans h').trans (h v).choose_spec)
  simpa only [Fintype.card_coe] using! (card_le P (fun u => (h u).choose) hsep)

end SignPatterns
#print axioms SignPatterns.card_image_le
