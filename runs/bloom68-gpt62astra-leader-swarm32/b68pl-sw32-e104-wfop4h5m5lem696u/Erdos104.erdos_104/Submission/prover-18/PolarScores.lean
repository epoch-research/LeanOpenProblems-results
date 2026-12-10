import FormalConjecturesUtil

/-! # Scalar score charts at a polar residue window

Homographies of the form `η - 1/(ζ-x)`, lines, constants, and parabolas
are realized by uniform polynomial pairs.  Number-of-crossings bounds also
apply to totalized inversions, including poles of the two *off-mark* scores.
-/

open Finset Polynomial
attribute [local instance] Classical.propDecidable
noncomputable section

namespace Erdos104.PolarScores

/-- A polynomial of degree at most two, or the residual score of a finite site
in a normalized mixed-spoke chart. -/
inductive Record (k : Type*)
  | poly (constant linear quadratic : k)
  | mob (pole shift : k)
  deriving DecidableEq

variable {k : Type*} [Field k]

namespace Record

def value (r : Record k) (x : k) : k := match r with
  | poly a b c => a + b*x + c*x^2
  | mob s t => t - (s-x)⁻¹

def num (r : Record k) : k[X] := match r with
  | poly a b c => C a + C b*X + C c*X^2
  | mob s t => C t*(X-C s)+1

def den (r : Record k) : k[X] := match r with
  | poly _ _ _ => 1
  | mob s _ => X-C s

def ok (r : Record k) (x : k) : Prop := match r with
  | poly _ _ _ => True
  | mob s _ => s≠x

theorem den_ne (r : Record k) : den r ≠ 0 := by cases r <;> simp [den,X_sub_C_ne_zero]

theorem is_ok (r : Record k) (x:k) : ok r x ↔ (den r).eval x ≠ 0 := by
  cases r <;> simp [den,ok,sub_ne_zero,ne_comm]

theorem rat_value {r : Record k} {x : k} (hr : ok r x) :
    (num r).eval x / (den r).eval x = value r x := by
  cases r with
  | poly a b c => simp [num,den,value]
  | mob s t =>
    change s≠x at hr
    simp only [num,den,value,eval_add,eval_mul,eval_X,eval_one,eval_C,eval_sub]
    field_simp [sub_ne_zero.mpr hr, sub_ne_zero.mpr hr.symm] ; ring

theorem den_degree (r : Record k) : (den r).natDegree ≤ 1 := by
  cases r <;> simp [den]

theorem num_degree (r : Record k) : (num r).natDegree ≤ 2 := by
  cases r with
  | poly a b c =>
    apply (natDegree_add_le ..).trans; apply max_le
    · apply (natDegree_add_le ..).trans; apply max_le
      · simp
      · exact natDegree_mul_le.trans (by simp)
    · exact natDegree_mul_le.trans (by simp)
  | mob s t =>
    apply (natDegree_add_le ..).trans; apply max_le
    · exact natDegree_mul_le.trans (by simp)
    · simp

/-- The chosen records have no redundant parameters as rational functions. -/
theorem cross_eq_iff (r t : Record k) : num r * den t = num t * den r ↔ r = t := by
  constructor
  · intro h
    cases r with
    | poly a b c => cases t with
      | poly d e f =>
        simp only [num,den,mul_one] at h
        have hh (n : ℕ) := congrArg (fun P : k[X] => P.coeff n) h
        have h0 := hh 0; have h1 := hh 1; have h2 := hh 2
        simp [coeff_add,coeff_C] at h0 h1 h2
        exact h0 ▸ h1 ▸ h2 ▸ rfl
      | mob u v =>
        have h' := congrArg (fun P : k[X] => P.eval u) h
        simp [num,den] at h'
    | mob u v => cases t with
      | poly a b c =>
        have h' := congrArg (fun P : k[X] => P.eval u) h
        simp [num,den] at h'
      | mob s y =>
        have h' := congrArg (fun P : k[X] => P.eval u) h
        simp [num,den] at h'
        have hs : u=s := sub_eq_zero.mp h'
        subst s
        apply congrArg _
        have he := mul_right_cancel₀ (X_sub_C_ne_zero u) h
        simp [num,X_sub_C_ne_zero] at he
        exact he
  · rintro rfl; rfl

theorem differ (r t : Record k) (h : r≠t) : num r * den t ≠ num t * den r :=
  mt (cross_eq_iff ..).mp h

/-- At most 5 readings coincide for unequal records, even at poles. Includes
arbitrary large coefficients and arbitrary fields. -/
theorem crossings {r t : Record k} (h : r≠t) (S : Finset k)
    (hs : ∀x∈S, value r x = value t x) : S.card ≤ 5 := by
  let P := num r *den t - num t*den r
  let Q := den r*den t*P
  have hp : P≠0 := sub_ne_zero.mpr (differ r t h)
  have hq : Q≠0 := mul_ne_zero (mul_ne_zero (den_ne _) (den_ne _)) hp
  have bound : S.card ≤ Q.natDegree := by
    apply card_le_degree_of_subset_roots
    intro x hx; apply (mem_roots hq).mpr
    change Q.eval x=0
    dsimp [Q,P]; simp only [eval_mul,eval_sub]
    by_cases hr : (den r).eval x=0
    · simp [hr]
    by_cases ht : (den t).eval x=0
    · simp [ht]
    apply mul_eq_zero.mpr; right; apply sub_eq_zero.mpr
    apply (div_eq_div_iff hr ht).mp
    rw [rat_value ((is_ok r x).mpr hr), rat_value ((is_ok t x).mpr ht)]
    exact hs _ hx
  have hdP : P.natDegree≤3 := (natDegree_sub_le ..).trans (max_le
    (natDegree_mul_le.trans (Nat.add_le_add (num_degree r) (den_degree t)))
    (natDegree_mul_le.trans (Nat.add_le_add (num_degree t) (den_degree r))))
  exact bound.trans (natDegree_mul_le.trans (Nat.add_le_add
    (natDegree_mul_le.trans (Nat.add_le_add (den_degree r) (den_degree t))) hdP))

end Record

end Erdos104.PolarScores
