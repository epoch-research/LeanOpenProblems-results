import Submission.Difference
import Submission.Project
import Submission.Square

/-! # Polynomial differencing for stationary families

Affine substitutions give continuous coefficient vectors. For the orthogonal
remainder, we induct on degree; the off-diagonal terms in the energy of a sum
of small translates then vanish by the induction hypothesis.
-/

namespace Erdos508.Average.Stationary
open Filter Topology Polynomial Finset
open scoped RealInnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {V : ℝ → H} (h : Stationary V) {M : Mean ℝ} (hm : Nice M)

include h hm

lemma orthogonal_shifts (q : ℝ → ℝ)
    (e : ∀ x y : ℝ, x ≠ y → M (fun t => ⟪V (q (t+x)),V (q (t+y))⟫) = 0)
    (w : H) : M (fun t => ⟪V (q t),w⟫) = 0 := by
  by_contra hd
  let d := M (fun t => ⟪V (q t),w⟫)
  let B := ‖V 0‖ ^ 2
  let v := ((B+2)/d) • w
  let A (x : ℝ) := M (fun t => ⟪V (q (t+x)),v⟫)
  have a : A 0 = B+2 := by
    unfold A v
    simp_rw [add_zero,real_inner_smul_right]
    rw [M.scale _ ((h.bnd w).comp q)]
    exact div_mul_cancel₀ _ hd
  have ac : Continuous A := hm _ ((h.bnd v).comp q)
  obtain ⟨δ,hδ,u⟩ := Metric.eventually_nhds_iff.mp ((ac.tendsto 0).eventually
    (lt_mem_nhds (show B+1 < A 0 from by rw [a]; linarith)))
  let r := Set.Infinite.natEmbedding _ (Set.Ioo_infinite hδ)
  obtain ⟨n,hn⟩ := exists_nat_gt (‖v‖^2)
  let x (i : Fin n) := (r i.val).val
  have lt (i : Fin n) : B+1 ≤ A (x i) := by
    have ⟨l,b⟩ := (r i.val).property
    exact le_of_lt (u (y := x i) (by rw [Real.dist_eq,sub_zero,abs_of_pos l]; exact b))
  let Y (i : Fin n) (t : ℝ) := V (q (t+x i))
  have dxy (i j) : M (fun t => ⟪Y i t,Y j t⟫) = if i = j then B else 0 := by
    split_ifs with he
    · subst j
      simp_rw [Y,real_inner_self_eq_norm_sq,h.norm_eq,M.const]
      rfl
    · apply e
      intro h'
      exact he (Fin.ext (r.injective (Subtype.ext h')))
  have b := M.energy_lower Y v (B := ‖V 0‖) (fun i t => (h.norm_eq _).le)
  have b' : (∑ _ : Fin n, (B+1)) ≤ ∑ i : Fin n, A (x i) := sum_le_sum fun i _ => lt i
  simp_rw [dxy] at b
  simp only [sum_ite_eq,mem_univ,if_true,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at b b'
  change 2 * (∑ i, A (x i)) ≤ _ at b
  have hb : 0 ≤ n * B := mul_nonneg (Nat.cast_nonneg n) (sq_nonneg _)
  linarith

theorem differencing
    (ha : ∀ a : ℝ, a ≠ 0 → ∀ b (u : H), M (fun t => ⟪V (a*t+b),u⟫) = 0)
    (p : ℝ[X]) (hp : 0 < p.natDegree) (w : H) :
    M (fun t => ⟪V (eval t p),w⟫) = 0 := by
  induction n : p.natDegree using Nat.strong_induction_on generalizing p w with
  | h n ih =>
  rcases eq_or_lt_of_le (show 1 ≤ p.natDegree from hp) with e|e
  · obtain ⟨a,b,ne,ep⟩ := affine_of_degree_one (p := p) (by omega)
    simp_rw [ep]
    exact ha a ne b w
  · apply h.orthogonal_shifts hm (fun t => eval t p)
    intro x y hxy
    let r := taylor x p - taylor y p
    have er : r.natDegree = p.natDegree-1 := degree_difference (by omega) hxy
    apply Eq.trans _ (ih r.natDegree (by omega) r (by omega) (V 0) rfl)
    apply M.cong
    intro t
    unfold r
    rw [eval_sub,taylor_eval,taylor_eval]
    simpa only [sub_add_cancel,zero_add] using
      (h (eval (t+x) p - eval (t+y) p) 0 (eval (t+y) p))

omit hm in
/-- A single continuous coefficient agrees in mean after *every* nonconstant
polynomial substitution, with respect to all translation-continuous means. -/
theorem coefficient [CompleteSpace H] (w : H) :
    ∃ f : ℝ → ℝ, Continuous f ∧ Bnd f ∧ ∀ M : Mean ℝ, Nice M → ∀ p : ℝ[X],
      0 < p.natDegree → M (fun t => ⟪V (eval t p),w⟫) = M (fun t => f (eval t p)) := by
  let : IsClosed (vectors V : Set H) := h.closed
  let : CompleteSpace (vectors V) := IsClosed.completeSpace_coe
  let z := (vectors V).starProjection w
  refine ⟨fun t => ⟪V t,z⟫,h.cont w,h.bnd z,?_⟩
  intro M hm p hp
  have a := h.stationary_residual.differencing hm (fun _ ha b => h.residual_affine hm ha b) p hp w
  unfold residual at a
  simp_rw [inner_sub_left,Submodule.inner_starProjection_left_eq_right] at a
  rw [M.sub ((h.bnd w).comp (fun t => eval t p)) ((h.bnd z).comp _)] at a
  exact sub_eq_zero.mp a

end Erdos508.Average.Stationary
