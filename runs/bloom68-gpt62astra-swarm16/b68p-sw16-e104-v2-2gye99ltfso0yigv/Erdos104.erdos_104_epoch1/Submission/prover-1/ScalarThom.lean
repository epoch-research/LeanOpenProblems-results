import Submission.ScalarJet
import Submission.ConnectedOrder
noncomputable section
namespace Erdos104.ScalarThom
open ScalarJet Set Function MvPolynomial
attribute [local instance low] Classical.propDecidable
open scoped Polynomial
theorem sign_on_interval {u v : ℝ} (huv : u ≤ v) (D : ℕ) (p : ℝ[X]) (hd : p.natDegree ≤ D)
    (endpoints : ∀ k ≤ D, SignType.sign ((Polynomial.derivative^[k] p).eval u) =
      SignType.sign ((Polynomial.derivative^[k] p).eval v)) :
    ∀ t ∈ Icc u v, SignType.sign (p.eval t) = SignType.sign (p.eval u) := by
  induction D generalizing p with
  | zero => have hc := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hd); intro t _; rw [hc]; simp
  | succ K ih =>
    have next := ih p.derivative ((Polynomial.natDegree_derivative_le p).trans (by omega))
      (fun k hk => endpoints (k+1) (by omega))
    have ends := endpoints 0 (Nat.zero_le _)
    change SignType.sign (p.eval u) = SignType.sign (p.eval v) at ends
    have hu : u ∈ Icc u v := left_mem_Icc.mpr huv
    have hv : v ∈ Icc u v := right_mem_Icc.mpr huv
    intro t ht
    rcases le_total 0 (p.derivative.eval u) with he | he
    · have hm := monotoneOn_of_deriv_nonneg (convex_Icc u v) p.continuous.continuousOn p.differentiable.differentiableOn
        (fun x hx => by rw [p.deriv, ← sign_nonneg_iff, next x (interior_subset hx), sign_nonneg_iff]; exact he)
      exact le_antisymm ((SignType.sign.monotone (hm ht hv ht.2)).trans ends.symm.le) (SignType.sign.monotone (hm hu ht ht.1))
    · have hm := antitoneOn_of_deriv_nonpos (convex_Icc u v) p.continuous.continuousOn p.differentiable.differentiableOn
        (fun x hx => by rw [p.deriv, ← sign_nonpos_iff, next x (interior_subset hx), sign_nonpos_iff]; exact he)
      exact le_antisymm (SignType.sign.monotone (hm hu ht ht.1)) (ends.le.trans (SignType.sign.monotone (hm ht hv ht.2)))
theorem root_unique (p : ℝ[X]) (hp : p ≠ 0) {D : ℕ} (hd : p.natDegree ≤ D) {u v : ℝ}
    (hu : p.eval u = 0) (words : ∀ k ≤ D, SignType.sign ((Polynomial.derivative^[k] p).eval u) =
      SignType.sign ((Polynomial.derivative^[k] p).eval v)) : u = v := by
  have inc {a b : ℝ} (hab : a < b) (ha : p.eval a = 0) (hw : ∀ k ≤ D,
      SignType.sign ((Polynomial.derivative^[k] p).eval a) = SignType.sign ((Polynomial.derivative^[k] p).eval b)) : False := by
    apply hp; apply p.eq_zero_of_infinite_isRoot; apply (Icc_infinite hab).mono; intro x hx
    change p.eval x = 0
    simpa only [ha, sign_zero, sign_eq_zero_iff] using sign_on_interval hab.le D p hd hw x hx
  rcases lt_trichotomy u v with h | h | h
  · exact (inc h hu words).elim
  · exact h
  · have hh := words 0 (Nat.zero_le _); change SignType.sign (p.eval u) = SignType.sign (p.eval v) at hh
    rw [hu,sign_zero] at hh
    exact (inc h (sign_eq_zero_iff.mp hh.symm) (fun k hk => (words k hk).symm)).elim
abbrev Tests (D : ℕ) := Axis × Fin (D+1)
def polys (G : Poly) (D : ℕ) (j : Tests D) := jet G j.1 j.2.val
def word (G : Poly) (D : ℕ) (x : Plane) (j : Tests D) := SignType.sign (eval x (polys G D j))
def locus (G : Poly) (D : ℕ) (v : Plane) : Set Plane := {x | word G D x = word G D v}
theorem injOn_locus (G : Poly) (D : ℕ) (hd : G.totalDegree ≤ D) {v : Plane}
    (hv : eval v G = 0) (nontriv : ∀ j, line v j G ≠ 0) (i : Axis) :
    InjOn (fun x : Plane => x i) (locus G D v) := by
  intro x hx y hy hxy
  let j : Axis := if i=0 then 1 else 0
  have hij : i ≠ j := by fin_cases i <;> decide
  have same {z : Plane} (hz : z ∈ locus G D v) (k : ℕ) (hk : k ≤ D) :
      SignType.sign (eval z (jet G j k)) = SignType.sign (eval v (jet G j k)) :=
    congrFun hz (j,⟨k,Nat.lt_succ_of_le hk⟩)
  obtain ⟨m,hm,_,hreg⟩ := exists_regular_jet (nontriv j) hv
  let p := line x j G
  have nx : p ≠ 0 := by
    intro zero
    apply hreg; rw [← jet_succ, ← sign_eq_zero_iff,← same hx (m+1) (by omega), ← line_here x j,line_jet]
    simp only [show line x j G = 0 from zero, Polynomial.iterate_derivative_zero, Polynomial.eval_zero,sign_zero]
  have upd : update x j (y j) = y := by
    funext l
    by_cases h : l=j
    · subst l; simp
    · have two : ∀ l i j : Fin 2, i ≠ j → l ≠ j → l = i := by decide
      have he : l=i := two l i j hij h
      subst l; rwa [update_of_ne hij]
  have atY (k : ℕ) : (Polynomial.derivative^[k] p).eval (y j) = eval y (jet G j k) := by
    change (Polynomial.derivative^[k] (line x j G)).eval _ = _
    rw [← line_jet,line_eval,upd]
  have atX (k : ℕ) : (Polynomial.derivative^[k] p).eval (x j) = eval x (jet G j k) := by
    rw [← line_here x j,line_jet]
  have zz : p.eval (x j) = 0 := by
    rw [← sign_eq_zero_iff, line_here x j G, ← jet_zero G j, same hx 0 (Nat.zero_le _)]; simp only [jet_zero,hv,sign_zero]
  have hjj : x j = y j := root_unique p nx ((natDegree_line ..).trans hd) zz (fun k hk => by rw [atX,atY,same hx k hk,same hy k hk])
  have he' := update_eq_self j x; rw [hjj,upd] at he'; exact he'.symm
end Erdos104.ScalarThom
