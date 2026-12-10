import Submission.LinePoly20
import Submission.LineKummer20

/-! # The radical in the generic first variable of a line word -/

noncomputable section
namespace Erdos104.LineWord20
open Polynomial

abbrev K := RatFunc ℂ

/-- Denominator viewed as a polynomial in the generic first abscissa. -/
def denPoly (c : ℂ) : ℂ[X] := quad (C (c.re : ℂ)) (C ((c.im : ℂ)^2)) X

/-- `branchPoly c = f_c(X) * (denPoly c)^2` inside `ℂ(X)`. -/
def branchPoly (c : ℂ) : ℂ[X] := num (C ((c.im : ℂ)^2)) (denPoly c) * denPoly c

lemma eval_denPoly_self (c : ℂ) : (denPoly c).eval c = 0 := by
  simpa [denPoly, quad] using quad_self c

lemma denPoly_ne_zero {c : ℂ} (hc : c.im ≠ 0) : denPoly c ≠ 0 := by
  intro e
  have h := congrArg (eval (c.re : ℂ)) e
  simp [denPoly, quad, hc] at h

/-- The zero at the *actual* complex hub is simple. Its conjugate is the
other denominator zero; we do not quotient the hubs by conjugation. -/
theorem branchPoly_simple {c : ℂ} (hc : c.im ≠ 0) : rootMultiplicity c (branchPoly c) = 1 := by
  have hv : c - (c.re : ℂ) ≠ 0 := fun h => hc (by simpa using congrArg Complex.im h)
  have hd : ¬ (denPoly c).derivative.IsRoot c := by
    simp only [IsRoot, denPoly, quad, derivative_add, derivative_C, add_zero, derivative_X_sub_C_sq,
      eval_mul, eval_C, eval_sub, eval_X]
    exact mul_ne_zero (by norm_num) hv
  have hn : (denPoly c).IsRoot c := eval_denPoly_self c
  have h₁ := derivative_rootMultiplicity_of_root hn
  rw [rootMultiplicity_eq_zero hd] at h₁
  have h₂ := (rootMultiplicity_pos (denPoly_ne_zero hc)).2 hn
  have h₃ : ¬ (num (C ((c.im : ℂ)^2)) (denPoly c)).IsRoot c := by
    norm_num [IsRoot, num, eval_denPoly_self, hc]
  have h₄ : num (C ((c.im : ℂ)^2)) (denPoly c) ≠ 0 := by
    intro e; apply h₃; rw [e]; simp
  rw [branchPoly, rootMultiplicity_mul (mul_ne_zero h₄ (denPoly_ne_zero hc)),
    rootMultiplicity_eq_zero h₃, zero_add]
  omega

lemma branchPoly_ne_zero {c : ℂ} (hc : c.im ≠ 0) : branchPoly c ≠ 0 := by
  intro e; simpa [e] using branchPoly_simple hc

lemma natDegree_branchPoly_le (c : ℂ) : (branchPoly c).natDegree ≤ 4 := by
  unfold branchPoly denPoly num quad; compute_degree

/-- If `B=0`, the equation reduces to `(4 t A)^2=0`, which is impossible.
Thus no localization away from a second-hub exceptional locus is needed. -/
theorem square_of_elim {E : Type*} [Field E] [CharZero E] {r s t A B : E}
    (hr : r ≠ 0) (ht : t ≠ 0) (hA : A ≠ 0) (h : elim r s t A B = 0) :
    IsSquare (num s A * A) := by
  have hB : B ≠ 0 := by
    rintro rfl
    norm_num [elim, num, ht, hA] at h
  apply (isSquare_iff_exists_sq _).mpr
  refine ⟨(num s A*B - num t B*A + r^2*A*B)/(2*r*B), ?_⟩
  rw [div_pow, eq_div_iff (pow_ne_zero _ (mul_ne_zero (mul_ne_zero (by norm_num) hr) hB))]
  unfold elim at h
  linear_combination -h

section FieldEval
variable (E : Type*) [Field E] [Algebra K E]

/-- Constants and the first variable are embedded along `ℂ → ℂ(X) → E`;
only the second coordinate is supplied by the caller. -/
def fieldEval (y : E) : Plane →+* E :=
  MvPolynomial.eval₂Hom ((algebraMap K E).comp RatFunc.C) ![algebraMap K E RatFunc.X, y]

/-- Every vanishing word with distinct hub abscissas splits the branch
polynomial square class in `E`, including words that merely satisfy `H=0`. -/
theorem component_square {c d : ℂ} {y : E} (hc : c.im ≠ 0) (hd : d.im ≠ 0)
    (hcd : c.re ≠ d.re) (h : fieldEval E y (H c d) = 0) :
    IsSquare (algebraMap K E (algebraMap ℂ[X] K (branchPoly c))) := by
  let : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
  let ι : ℂ →+* E := (algebraMap K E).comp RatFunc.C
  let x := algebraMap K E (RatFunc.X : K)
  let A := quad (ι (c.re : ℂ)) (ι ((c.im : ℂ)^2)) x
  have ha : A = algebraMap K E (algebraMap ℂ[X] K (denPoly c)) := by
    simp [A, x, ι, denPoly, quad]
  have hA : A ≠ 0 := by
    rw [ha, map_ne_zero (algebraMap K E)]
    exact fun he => denPoly_ne_zero hc ((IsFractionRing.injective ℂ[X] K) (he.trans (map_zero _).symm))
  have ht : ι ((d.im : ℂ)^2) ≠ 0 := (map_ne_zero ι).2 (by simpa using hd)
  have hr : ι (d.re : ℂ) - ι (c.re : ℂ) ≠ 0 := by
    rw [← map_sub, map_ne_zero ι]; exact sub_ne_zero.mpr (by exact_mod_cast hcd.symm)
  have e : elim (ι (d.re : ℂ) - ι (c.re : ℂ)) (ι ((c.im : ℂ)^2)) (ι ((d.im : ℂ)^2)) A
      (quad (ι (d.re : ℂ)) (ι ((d.im : ℂ)^2)) y) = 0 := by
    rw [H, map_word] at h
    simpa [fieldEval, word, A, x, ι] using h
  have hs := square_of_elim hr ht hA e
  simpa [branchPoly, num, ι, ha, map_ofNat] using hs

/-- The original rational function, before multiplying by a square. -/
def fRat (c : ℂ) : K :=
  4 * RatFunc.C ((c.im : ℂ)^2) / algebraMap ℂ[X] K (denPoly c) - RatFunc.C ((c.im : ℂ)^2)

/-- A square root of `f_c(X)` itself exists in the same field. -/
theorem isSquare_fRat {c d : ℂ} {y : E} (hc : c.im ≠ 0) (hd : d.im ≠ 0)
    (hcd : c.re ≠ d.re) (h : fieldEval E y (H c d) = 0) :
    IsSquare (algebraMap K E (fRat c)) := by
  let A := algebraMap ℂ[X] K (denPoly c)
  have hA : A ≠ 0 := fun he => denPoly_ne_zero hc
    ((IsFractionRing.injective ℂ[X] K) (he.trans (map_zero _).symm))
  have e : fRat c = algebraMap ℂ[X] K (branchPoly c) / A^2 := by
    simp only [fRat, branchPoly, num, map_mul, map_sub, map_ofNat, RatFunc.algebraMap_C]
    change 4 * _ / A - _ = (4 * _ - _ * A) * A / A^2
    field_simp [hA]
  rw [e, map_div₀, map_pow]
  exact (component_square E hc hd hcd h).div (IsSquare.sq _)

/-- A representative has degree at most four, and every first hub in its
square class is a root of that representative. The number of different
square classes split by `E` is at most its dimension. -/
theorem card_branch_squares [FiniteDimensional K E] (F : Finset ℂ)
    (hn : ∀ c ∈ F, c.im ≠ 0)
    (hs : ∀ c ∈ F, IsSquare (algebraMap K E (algebraMap ℂ[X] K (branchPoly c)))) :
    F.card ≤ 4 * Module.finrank K E := by
  classical
  let r (i : F) := algebraMap ℂ[X] K (branchPoly i)
  have hr (i : F) : r i ≠ 0 := fun h => branchPoly_ne_zero (hn i i.2)
    ((IsFractionRing.injective ℂ[X] K) (h.trans (map_zero _).symm))
  let sr : Setoid F := {
    r := fun i j => IsSquare (r i/r j)
    iseqv := ⟨by simp [hr], fun {_ _} h => by simpa only [inv_div] using h.inv,
      fun {i j k} hij hjk => by simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc, hr] using hij.mul hjk⟩ }
  let Q := Quotient sr
  let : Fintype Q := Fintype.ofFinite _
  let proj : F → Q := Quotient.mk sr
  have hq : Fintype.card Q ≤ Module.finrank K E := by
    apply Kummer.card_nonsquare_ratios_le_finrank (fun j : Q => r j.out)
    · exact fun j => hr _
    · exact fun j => hs _ j.out.2
    · intro i j hij hf
      have e : (Quotient.mk sr i.out : Q) = Quotient.mk sr j.out := Quotient.sound hf
      exact hij (by simpa only [Quotient.out_eq] using e)
  have hfib (q : Q) : ((Finset.univ : Finset F).filter (fun i => proj i = q)).card ≤ 4 := by
    let P := branchPoly (q.out : ℂ)
    have hP : P ≠ 0 := branchPoly_ne_zero (hn q.out q.out.2)
    calc _ ≤ P.roots.toFinset.card := by
           apply Finset.card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
           intro i hi
           change (i : ℂ) ∈ P.roots.toFinset
           rw [Multiset.mem_toFinset, mem_roots hP]
           have eq : (Quotient.mk sr i : Q) = (Quotient.mk sr q.out : Q) :=
             (Finset.mem_filter.mp hi).2.trans (Quotient.out_eq q).symm
           have hh : IsSquare (r i/r q.out) := Quotient.exact eq
           obtain ⟨t, ht⟩ := hh.exists_sq
           apply Kummer.root_of_simple_same_square_class (branchPoly_simple (hn i i.2)) hP (t := t)
           exact ((div_eq_iff (hr _)).mp ht).trans (mul_comm ..)
         _ ≤ _ := P.roots.toFinset_card_le.trans (P.card_roots'.trans (natDegree_branchPoly_le _))
  calc F.card = (Finset.univ : Finset F).card := by simp
       _ ≤ 4 * ((Finset.univ : Finset F).image proj).card :=
         Finset.card_le_mul_card_image _ _ (fun q _ => hfib q)
       _ ≤ 4 * Module.finrank K E := Nat.mul_le_mul_left _ ((Finset.card_le_univ _).trans hq)

/-- Field-format statement: no generic openness or point-count hypothesis. -/
theorem card_firsts_field [FiniteDimensional K E] (F : Finset ℂ) (y : E)
    (hw : ∀ c ∈ F, c.im ≠ 0 ∧ ∃ d : ℂ, d.im ≠ 0 ∧ c.re ≠ d.re ∧ fieldEval E y (H c d) = 0) :
    F.card ≤ 4 * Module.finrank K E := by
  apply card_branch_squares E F (fun c hc => (hw c hc).1)
  intro c hc
  obtain ⟨hn, d, hd, hcd, h⟩ := hw c hc
  exact component_square E hn hd hcd h

end FieldEval
end Erdos104.LineWord20
