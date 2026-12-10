import Submission.Proof.MesoPackChart
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic.ComputeDegree

/-! # The actual circle factor of a contained unit circle

Regard the wall as a polynomial in the horizontal coordinate over `ℝ[y]`.
Divide by the monic circle quadratic. On a nonempty interval of heights its
remainder vanishes at **both** horizontal points, hence specializes to zero.
Thus every coefficient of the remainder vanishes identically. This proof
also applies to families of pairwise disjoint real circles.
-/
namespace MesoPack
noncomputable section
open Finset Polynomial
open scoped Classical

private abbrev LinePoly := MvPolynomial (Fin 1) ℝ
private abbrev splitX := MvPolynomial.finSuccEquiv ℝ 1

private def quadratic (p : ℂ) : LinePoly[X] :=
  (X - C (MvPolynomial.C p.re))^2 + C ((MvPolynomial.X 0 - MvPolynomial.C p.im)^2 - 1)

/-- The monic unit-circle equation, in the physical coordinate frame. -/
def circleFactor (p : ℂ) : PlanePoly := splitX.symm (quadratic p)

private theorem quadratic_monic (p : ℂ) : (quadratic p).Monic := by unfold quadratic; monicity!
private theorem quadratic_deg (p : ℂ) : (quadratic p).natDegree = 2 := by unfold quadratic; compute_degree!

private def atY (y : ℝ) := MvPolynomial.eval (fun _ : Fin 1 => y)

private theorem split_eval (z : ℂ) (W : PlanePoly) :
    ((splitX W).map (atY z.im)).eval z.re = MvPolynomial.eval (coord z) W := by
  rw [show coord z = Fin.cons z.re (fun _ : Fin 1 => z.im) by funext i; fin_cases i <;> rfl]
  exact (MvPolynomial.eval_eq_eval_mv_eval' ..).symm

private theorem quadratic_eval (p z : ℂ) : ((quadratic p).map (atY z.im)).eval z.re =
    (z.re-p.re)^2+(z.im-p.im)^2-1 := by simp [quadratic,atY]; ring

theorem circleFactor_eval (p z : ℂ) : MvPolynomial.eval (coord z) (circleFactor p) =
    (z.re-p.re)^2+(z.im-p.im)^2-1 := by rw [← split_eval,circleFactor,AlgEquiv.apply_symm_apply,quadratic_eval]

/-- Vanishing of the cleared chart numerator certifies divisibility, without
any assumption on the exceptional pole. -/
theorem circleFactor_dvd {p : ℂ} {W : PlanePoly} (h : numerator p W = 0) : circleFactor p ∣ W := by
  let P := splitX W
  let A := quadratic p
  let R := P %ₘ A
  have hn : A ≠ 1 := by
    intro e; have := quadratic_deg p; change A.natDegree = 2 at this; simp [e] at this
  have hr : R.natDegree < 2 := (natDegree_modByMonic_lt P (quadratic_monic p) hn).trans_eq (quadratic_deg p)
  have remZero {y : ℝ} (hy : y ∈ Set.Ioo p.im (p.im+1)) : R.map (atY y) = 0 := by
    have h1 : 0 < y-p.im := sub_pos.mpr hy.1
    have h2 : 0 < 1-(y-p.im) := by linarith [hy.2]
    have hpos : 0 < 1-(y-p.im)^2 := by nlinarith [mul_pos h2 (show 0 < 1+(y-p.im) by linarith)]
    let u := Real.sqrt (1-(y-p.im)^2)
    have hu : 0 < u := Real.sqrt_pos.mpr hpos
    have huu : u^2 = 1-(y-p.im)^2 := Real.sq_sqrt hpos.le
    have vanish (x : ℝ) (hx : (x-p.re)^2+(y-p.im)^2=1) : (R.map (atY y)).eval x = 0 := by
      let z : ℂ := ⟨x,y⟩
      have hi : dist z p = 1 := (dist_one_iff ..).mpr hx
      have hp : z ≠ pole p := fun e => h1.ne' (sub_eq_zero.mpr (congrArg Complex.im e))
      have ev := (numerator_root_iff p W (param p z)).mp (by simp [h])
      rw [chart_param hi hp] at ev
      have ep : (P.map (atY y)).eval x = 0 := (split_eval z W).trans ev
      have ea : (A.map (atY y)).eval x = 0 := (quadratic_eval p z).trans (sub_eq_zero.mpr hx)
      simp only [R,modByMonic_eq_sub_mul_div,Polynomial.map_sub,Polynomial.map_mul,
        eval_sub,eval_mul,ep,ea,zero_mul,sub_zero]
    let S := ({p.re+u,p.re-u} : Finset ℝ)
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ S
    · intro x hx; rcases mem_insert.mp hx with e|e
      · rw [e]; apply vanish; nlinarith only [huu]
      · rw [mem_singleton.mp e]; apply vanish; nlinarith only [huu]
    · have ne : p.re+u ≠ p.re-u := by linarith
      simpa [S,ne] using (natDegree_map_le.trans_lt hr : (R.map (atY y)).natDegree < 2)
  have rem : R=0 := by
    apply Polynomial.ext; intro i
    simp only [coeff_zero]
    apply MvPolynomial.funext_set (fun _ => Set.Ioo p.im (p.im+1))
      (fun _ => Set.Ioo_infinite (by linarith))
    intro z hz
    have hzy : z 0 ∈ Set.Ioo p.im (p.im+1) := hz 0 (Set.mem_univ _)
    have e := congrArg (fun Q : ℝ[X] => Q.coeff i) (remZero hzy)
    rw [coeff_map,coeff_zero] at e
    have ez : z = fun _ => z 0 := funext fun j => congrArg z (Subsingleton.elim j 0)
    rw [map_zero]; change MvPolynomial.eval (fun _ => z 0) (R.coeff i) = 0 at e
    rwa [← ez] at e
  obtain ⟨Q,hQ⟩ := (modByMonic_eq_zero_iff_dvd (quadratic_monic p)).mp rem
  refine ⟨splitX.symm Q, splitX.injective ?_⟩
  simpa only [map_mul,circleFactor,AlgEquiv.apply_symm_apply] using hQ

/-- In particular, the omitted pole cannot be an isolated nonzero of the wall
on an otherwise contained circle. -/
theorem numerator_zero_iff (p : ℂ) (W : PlanePoly) : numerator p W = 0 ↔
    ∀ z : ℂ, dist z p = 1 → MvPolynomial.eval (coord z) W = 0 := by
  constructor
  · intro h z hz; obtain ⟨Q,rfl⟩ := circleFactor_dvd h
    simp [map_mul,circleFactor_eval, (dist_one_iff ..).mp hz]
  · intro h; apply Polynomial.funext; intro t
    simpa only [IsRoot.def, eval_zero] using (numerator_root_iff ..).mpr (h _ (chart_dist p t))

private theorem one_factor {p : ℂ} {A Q : PlanePoly} (h : numerator p (A*Q) = 0) :
    numerator p A = 0 ∨ numerator p Q = 0 := by
  apply mul_eq_zero.mp
  apply Polynomial.funext; intro t
  have e := (numerator_zero_iff ..).mp h _ (chart_dist p t)
  rw [map_mul] at e
  rcases mul_eq_zero.mp e with ha|hq
  · rw [eval_mul,show (numerator p A).eval t = 0 from (numerator_root_iff ..).mpr ha,zero_mul,eval_zero]
  · rw [eval_mul,show (numerator p Q).eval t = 0 from (numerator_root_iff ..).mpr hq,mul_zero,eval_zero]

private theorem distinct_factors {p q : ℂ} (hn : p ≠ q) : numerator q (circleFactor p) ≠ 0 := by
  intro h
  have hh (t : ℝ) := (numerator_zero_iff ..).mp h _ (chart_dist q t)
  have a := hh 0; have b := hh 1; have c := hh (-1)
  norm_num [circleFactor_eval,chart] at a b c
  apply hn; apply Complex.ext <;> nlinarith only [a,b,c]

/-- Each removed circle consumes two degrees in the horizontal variable.
The other circle restrictions still vanish after cancelling this factor. -/
theorem contained_twice_card (S : Finset ℂ) (W : PlanePoly) (hW : W ≠ 0)
    (h : ∀ p ∈ S, numerator p W = 0) : 2*S.card ≤ W.degreeOf 0 := by
  induction S using Finset.induction_on generalizing W with
  | empty => simp
  | @insert p S hp ih =>
    obtain ⟨Q,rfl⟩ := circleFactor_dvd (h p (mem_insert_self ..))
    have hQ : Q ≠ 0 := right_ne_zero_of_mul hW
    have sub := ih Q hQ fun q hq => (one_factor (h q (mem_insert_of_mem hq))).resolve_left
      (distinct_factors (fun he => hp (he ▸ hq)))
    rw [card_insert_of_notMem hp,← MvPolynomial.natDegree_finSuccEquiv, map_mul,
      natDegree_mul (by simp [circleFactor,(quadratic_monic p).ne_zero])
        (by simpa only [ne_eq,EmbeddingLike.map_eq_zero_iff] using hQ),
      circleFactor,AlgEquiv.apply_symm_apply,quadratic_deg,MvPolynomial.natDegree_finSuccEquiv]
    omega

end
end MesoPack
