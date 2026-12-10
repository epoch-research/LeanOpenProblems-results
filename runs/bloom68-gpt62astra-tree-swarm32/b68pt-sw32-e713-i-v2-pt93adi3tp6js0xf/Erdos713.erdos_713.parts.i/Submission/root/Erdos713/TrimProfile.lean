import Submission.Erdos713.StabRegularize

/-! Removing all edges at a chosen set of vertices, and keeping a four-walk entourage. -/

set_option linter.unusedSectionVars false

open Finset SimpleGraph

namespace Lac713.Stability

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Keep the induced graph on `S` without changing the ambient vertex type. -/
def trimTo (G : SimpleGraph V) (S : Finset V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ x ∈ S ∧ y ∈ S
  symm := ⟨by intro x y h; exact ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨by intro x h; exact G.loopless.irrefl x h.1⟩

instance (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : DecidableRel (trimTo G S).Adj :=
  fun x y => inferInstanceAs (Decidable (G.Adj x y ∧ x ∈ S ∧ y ∈ S))

lemma trimTo_le (G : SimpleGraph V) (S : Finset V) : trimTo G S ≤ G :=
  fun _ _ h => h.1

lemma degree_le_of_graph_le {H G : SimpleGraph V} [DecidableRel H.Adj] [DecidableRel G.Adj]
    (h : H ≤ G) (v : V) : H.degree v ≤ G.degree v := by
  rw [← H.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
  exact Finset.card_le_card fun x => by simpa using h (v := v) (w := x)

lemma trimTo_degree_zero (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) {x : V}
    (hx : x ∉ S) : (trimTo G S).degree x = 0 := by
  rw [← (trimTo G S).card_neighborFinset_eq_degree, Finset.card_eq_zero]
  refine Finset.eq_empty_iff_forall_notMem.mpr fun y hy => ?_
  exact hx (((trimTo G S).mem_neighborFinset x y).mp hy).2.1

noncomputable def adjInd (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) : ℝ :=
  if G.Adj x y then 1 else 0

lemma adjInd_symm (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) : adjInd G x y = adjInd G y x := by
  simp [adjInd, adj_comm]

lemma degree_real_eq_rowSum (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    (G.degree x : ℝ) = ∑ y, adjInd G x y := by
  simp [adjInd, ← SimpleGraph.neighborFinset_eq_filter]

lemma degree_sum_trimTo_cost (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    (∑ x, (G.degree x : ℝ)) ≤ ∑ x, ((trimTo G S).degree x : ℝ) + 2 * ∑ x ∈ Sᶜ, (G.degree x : ℝ) := by
  have hpoint (x y : V) : adjInd G x y ≤ adjInd (trimTo G S) x y +
      (if x ∈ Sᶜ then adjInd G x y else 0) + (if y ∈ Sᶜ then adjInd G x y else 0) := by
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> by_cases h : G.Adj x y <;>
      simp [adjInd, trimTo, hx, hy, h]
  have H := Finset.sum_le_sum (s := Finset.univ) fun x _ =>
    Finset.sum_le_sum (s := Finset.univ) fun y _ => hpoint x y
  simp_rw [Finset.sum_add_distrib] at H
  have hrow : (∑ x, ∑ y, if x ∈ Sᶜ then adjInd G x y else 0) = ∑ x ∈ Sᶜ, (G.degree x : ℝ) := by
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, ← degree_real_eq_rowSum, ← Finset.sum_filter]
    congr 1
    ext x; simp
  have hcol : (∑ x, ∑ y, if y ∈ Sᶜ then adjInd G x y else 0) = ∑ x ∈ Sᶜ, (G.degree x : ℝ) := by
    rw [Finset.sum_comm]; simpa only [adjInd_symm G] using hrow
  rw [hrow, hcol] at H
  simp_rw [← degree_real_eq_rowSum] at H
  linarith

/-- High root-degree deletion preserves an entourage profile and almost all ordered edges. -/
lemma regularized_profile {G : SimpleGraph V} [DecidableRel G.Adj] {L : ℕ}
    (P : Profile G L) (a t ε θ : ℝ) (ha : 0 < a) (ht : 0 < t)
    (hscale : Fintype.card V*t = a^4) (hε : 0 ≤ ε) (hε' : ε ≤ 1)
    (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (hbook : ∀ y x, G.Adj y x → (P.tube y x).card + ((P.tube x y).card : ℝ) ≤ 2*((1+ε)*t))
    (hbad : badMass G P.clean ≤ ε*Fintype.card V*a^3)
    (hden : (1-ε)*Fintype.card V*a^2 ≤ degSum G) :
    ∃ H : SimpleGraph V, ∃ _ : DecidableRel H.Adj, ∃ P' : Profile H L, H ≤ G ∧
      (∀ y, (H.degree y:ℝ) ≤ ((1+θ)*a)^2) ∧
      (1-ε-40*ε/θ^2)*Fintype.card V*a^2 ≤ degSum H ∧
      badMass H P'.clean ≤ ε*Fintype.card V*a^3 ∧
      ∀ y x, H.Adj y x → (P'.tube y x).card + ((P'.tube x y).card:ℝ) ≤ 2*((1+ε)*t) := by
  classical
  let n : ℝ := Fintype.card V
  let S := univ.filter (fun y : V => Real.sqrt (G.degree y:ℝ) ≤ (1+θ)*a)
  let H := trimTo G S
  letI : DecidableRel H.Adj := inferInstanceAs (DecidableRel (trimTo G S).Adj)
  have hHG : H ≤ G := trimTo_le _ _
  let P' := P.restrict hHG
  refine ⟨H, inferInstanceAs (DecidableRel H.Adj), P', hHG, ?_, ?_,
    (badMass_mono hHG P.clean).trans hbad, P.restrict_budget hHG hbook⟩
  · intro y
    by_cases hy : y ∈ S
    · have hroot : Real.sqrt (G.degree y:ℝ) ≤ (1+θ)*a := (Finset.mem_filter.mp hy).2
      calc (H.degree y:ℝ) ≤ G.degree y := by exact_mod_cast degree_le_of_graph_le hHG y
           _ = Real.sqrt (G.degree y)^2 := (Real.sq_sqrt (by positivity)).symm
           _ ≤ _ := sq_le_sq' (by linarith only [Real.sqrt_nonneg (G.degree y), hroot]) hroot
    · change ((trimTo G S).degree y:ℝ) ≤ _
      rw [trimTo_degree_zero _ _ hy, Nat.cast_zero]; positivity
  · have hgap := degreeGap_le P a t ε ha ht hscale hε hε' (total_tube_le P hbook) hbad hden
    have hhi := high_degree_mass (G := G) a θ ha hθ hθ'
    have hS : Sᶜ = univ.filter (fun y : V => (1+θ)*a < Real.sqrt (G.degree y:ℝ)) := by
      ext y; simp [S]
    rw [← hS] at hhi
    let tail := ∑ x ∈ Sᶜ, (G.degree x:ℝ)
    have htail : tail ≤ 20*ε*n*a^2 / θ^2 := by
      apply (le_div_iff₀ (sq_pos_of_pos hθ)).mpr
      apply le_of_mul_le_mul_left (a := a) _ ha
      change a*θ^2*tail ≤ 4*degreeGap G a at hhi
      change degreeGap G a ≤ _*n*a^3 at hgap
      nlinarith only [hgap, hhi]
    have hcost := degree_sum_trimTo_cost G S
    change degSum G ≤ degSum H + 2*tail at hcost
    change (1-ε)*n*a^2 ≤ degSum G at hden
    change (1-ε-40*ε/θ^2)*n*a^2 ≤ degSum H
    rw [show (1-ε-40*ε/θ^2)*n*a^2 = (1-ε)*n*a^2-2*(20*ε*n*a^2/θ^2) by ring]
    linarith only [hden, hcost, htail]

end Lac713.Stability
