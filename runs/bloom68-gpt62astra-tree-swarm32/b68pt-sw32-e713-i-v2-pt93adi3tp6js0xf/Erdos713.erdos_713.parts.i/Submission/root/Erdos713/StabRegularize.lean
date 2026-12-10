import Submission.Erdos713.WalkBudget

/-! Weighted book estimate and a one-sided degree trim in a near-extremal host. -/
open Finset SimpleGraph
open scoped BigOperators
namespace Lac713.Stability
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {L : ℕ}

private lemma root_inv_le_one (d : ℕ) : (Real.sqrt (d : ℝ))⁻¹ ≤ 1 := by
  cases d with
  | zero => simp
  | succ d =>
    apply (inv_le_one₀ (Real.sqrt_pos.mpr (by positivity))).mpr
    exact Real.sqrt_one ▸ Real.sqrt_le_sqrt (show (1 : ℝ) ≤ ((d+1 : ℕ) : ℝ) by norm_cast; omega)

private lemma root_inv_sq_budget (d : ℕ) : (d : ℝ) * (Real.sqrt (d:ℝ))⁻¹^2 ≤ 1 := by
  by_cases hd : d = 0
  · simp [hd]
  · rw [inv_pow, Real.sq_sqrt (by positivity), mul_inv_cancel₀ (by exact_mod_cast hd)]

private lemma root_inv_mult (d : ℕ) :
    (d : ℝ) * ((d : ℝ) * (Real.sqrt (d : ℝ))⁻¹) = d * Real.sqrt (d : ℝ) := by
  by_cases hd : d = 0
  · simp [hd]
  · have hp : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero hd)
    congr 1
    rw [← div_eq_mul_inv, div_eq_iff hp.ne']
    exact Real.mul_self_sqrt (by positivity) |>.symm

/-- An unweighted bound on directed-edge tubes controls the degree $3/2$-moment.
The additive error is the number (not the squared codegree mass) of dirty two-walks. -/
lemma weighted_book (P : Profile G L) (k B : ℝ) (hk : 0 ≤ k)
    (hbook : (∑ y, ∑ x ∈ G.neighborFinset y, ((P.tube y x).card : ℝ)) ≤ B) :
    2*k*(∑ y, (G.degree y : ℝ)*Real.sqrt (G.degree y)) ≤
      (Fintype.card V : ℝ)^2*k^2 + B + 2*k*badMass G P.clean := by
  classical
  let u (y : V) := (Real.sqrt (G.degree y : ℝ))⁻¹
  have hp (x z : V) :
      2*k*(∑ y ∈ cn G x z, u y) ≤ k^2 + ∑ y ∈ cn G x z, ((P.tube y x).card : ℝ)*(u y)^2 +
        2*k*(if P.clean x z then 0 else ((cn G x z).card : ℝ)) := by
    by_cases h : P.clean x z
    · simp only [h, ↓reduceIte, mul_zero, add_zero]
      have hc := sq_sum_le_card_mul_sum_sq (s := cn G x z) (f := u)
      have hc' : ((cn G x z).card : ℝ) * ∑ y ∈ cn G x z, (u y)^2 ≤
          ∑ y ∈ cn G x z, ((P.tube y x).card : ℝ)*(u y)^2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun y hy => mul_le_mul_of_nonneg_right
          (by exact_mod_cast Finset.card_le_card (P.capture _ _ h _ hy)) (sq_nonneg _)
      nlinarith only [hc, hc', sq_nonneg ((∑ y ∈ cn G x z, u y)-k)]
    · simp only [h, ↓reduceIte]
      have hu : (∑ y ∈ cn G x z, u y) ≤ ((cn G x z).card : ℝ) := by
        simpa only [sum_const, nsmul_eq_mul, mul_one] using (Finset.sum_le_sum (s := cn G x z)
          fun y _ => root_inv_le_one (G.degree y))
      have hz : (0 : ℝ) ≤ ∑ y ∈ cn G x z, ((P.tube y x).card : ℝ)*(u y)^2 := by positivity
      linarith only [sq_nonneg k, hz, mul_le_mul_of_nonneg_left hu (show 0 ≤ 2*k by positivity)]
  have hsum := Finset.sum_le_sum (s := (univ : Finset V)) fun x _ =>
    Finset.sum_le_sum (s := (univ : Finset V)) fun z _ => hp x z
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at hsum
  have hleft : (∑ x, ∑ z, ∑ y ∈ cn G x z, u y) = ∑ y, (G.degree y : ℝ)*Real.sqrt (G.degree y) := by
    rw [cn_swap (f := fun _ y _ => u y)]; simp [u, root_inv_mult]
  have hright : (∑ x, ∑ z, ∑ y ∈ cn G x z, ((P.tube y x).card : ℝ)*(u y)^2) ≤ B := by
    rw [cn_swap (f := fun x y _ => ((P.tube y x).card : ℝ)*(u y)^2)]
    apply le_trans _ hbook
    apply Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun x hx => ?_
    simp only [sum_const, card_neighborFinset_eq_degree, nsmul_eq_mul]
    have h := root_inv_sq_budget (G.degree y)
    calc _ = ((P.tube y x).card : ℝ)*((G.degree y : ℝ)*(u y)^2) := by ring
         _ ≤ ((P.tube y x).card : ℝ)*1 := mul_le_mul_of_nonneg_left h (by positivity)
         _ = _ := mul_one _
  rw [hleft] at hsum
  change _ ≤ _ + _ + 2*k*badMass G P.clean at hsum
  nlinarith only [hright, hsum]

/-- Degree irregularity as the remainder in the tangent bound for $x^{3/2}$. -/
noncomputable def degreeGap (G : SimpleGraph V) [DecidableRel G.Adj] (a : ℝ) : ℝ :=
  ∑ y, (Real.sqrt (G.degree y:ℝ)-a)^2 * (2*Real.sqrt (G.degree y:ℝ)+a)

lemma degreeGap_eq (a : ℝ) : degreeGap G a =
    2*(∑ y, (G.degree y : ℝ)*Real.sqrt (G.degree y))-3*a*degSum G + (Fintype.card V : ℝ)*a^3 := by
  simp only [degreeGap, degSum, Finset.mul_sum]
  rw [← Finset.sum_sub_distrib, ← nsmul_eq_mul (Fintype.card V) (a^3), ← Finset.card_univ,
    ← Finset.sum_const (a^3), ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro y hy
  nlinarith only [Real.sq_sqrt (x := (G.degree y : ℝ)) (by positivity),
    congrArg (fun r : ℝ => r*a) (Real.sq_sqrt (x := (G.degree y : ℝ)) (by positivity)),
    congrArg (fun r : ℝ => r*Real.sqrt (G.degree y)) (Real.sq_sqrt (x := (G.degree y : ℝ)) (by positivity))]

/-- Book control of the root-degree tangent; unbounded degrees are allowed. -/
lemma weighted_linear (P : Profile G L) (a t ε : ℝ) (ha : 0 < a) (ht : 0 < t)
    (hscale : Fintype.card V*t = a^4)
    (hbook : (∑ y, ∑ x ∈ G.neighborFinset y, ((P.tube y x).card : ℝ)) ≤ (1+ε)*t*degSum G) :
    2*(∑ y, (G.degree y:ℝ)*Real.sqrt (G.degree y)) ≤ (Fintype.card V:ℝ)*a^3 +
      (1+ε)*a*degSum G + 2*badMass G P.clean := by
  let n : ℝ := Fintype.card V
  let S := degSum G
  let U := ∑ y, (G.degree y:ℝ)*Real.sqrt (G.degree y)
  have hk := weighted_book P (t/a) _ (div_nonneg ht.le ha.le) hbook
  change 2*(t/a)*U ≤ n^2*(t/a)^2 + (1+ε)*t*S + 2*(t/a)*badMass G P.clean at hk
  change n*t = a^4 at hscale
  have hscale' : n^2*(t/a)^2 = (t/a)*(n*a^3) := by
    field_simp
    linear_combination n*hscale
  rw [hscale'] at hk
  have hu : 2*U ≤ n*a^3+(1+ε)*a*S+2*badMass G P.clean := by
    apply le_of_mul_le_mul_left (a := (t/a)) _ (div_pos ht ha)
    field_simp at hk ⊢
    linarith
  exact hu

/-- A dirty-mass estimate relative to the edge count can be made absolute: the book
bound already forces the ordered edge count to be at most twice the target. -/
lemma degSum_le_double (P : Profile G L) (a t ε : ℝ) (ha : 0 < a) (ht : 0 < t)
    (hscale : Fintype.card V*t = a^4) (he : ε ≤ 1/3)
    (hbook : (∑ y, ∑ x ∈ G.neighborFinset y, ((P.tube y x).card : ℝ)) ≤ (1+ε)*t*degSum G)
    (hbad : badMass G P.clean ≤ ε*a*degSum G) : degSum G ≤ 2*(Fintype.card V:ℝ)*a^2 := by
  have h := weighted_linear P a t ε ha ht hscale hbook
  have hgp : 0 ≤ degreeGap G a := by unfold degreeGap; positivity
  rw [degreeGap_eq] at hgp
  have hS : 0≤degSum G := by unfold degSum; positivity
  have he' := mul_le_mul_of_nonneg_right (show 3*ε ≤ 1 by linarith only [he]) (mul_nonneg ha.le hS)
  apply le_of_mul_le_mul_left (a := a) _ ha
  linarith only [h, hgp, hbad, he']

/-- Finite stability of the weighted book bound, before any maximum degree trimming.
We parameterize $D=\sqrt{tn}$ as `a^2`, so `n*t=a^4`. -/
lemma degreeGap_le (P : Profile G L) (a t ε : ℝ) (ha : 0 < a) (ht : 0 < t)
    (hscale : Fintype.card V*t = a^4) (hε : 0 ≤ ε) (hε' : ε ≤ 1)
    (hbook : (∑ y, ∑ x ∈ G.neighborFinset y, ((P.tube y x).card : ℝ)) ≤ (1+ε)*t*degSum G)
    (hbad : badMass G P.clean ≤ ε*Fintype.card V*a^3)
    (hden : (1-ε)*Fintype.card V*a^2 ≤ degSum G) :
    degreeGap G a ≤ 5*ε*(Fintype.card V)*a^3 := by
  let n : ℝ := Fintype.card V
  let S := degSum G
  let U := ∑ y, (G.degree y:ℝ)*Real.sqrt (G.degree y)
  have hu := weighted_linear P a t ε ha ht hscale hbook
  change 2*U ≤ n*a^3+(1+ε)*a*S+2*badMass G P.clean at hu
  change badMass G P.clean ≤ ε*n*a^3 at hbad
  change (1-ε)*n*a^2 ≤ S at hden
  have hneg := mul_le_mul_of_nonneg_left hden (mul_nonneg (by linarith : (0:ℝ) ≤ 2-ε) ha.le)
  have he2 : 0 ≤ ε^2*n*a^3 := by dsimp [n]; positivity
  rw [degreeGap_eq]
  change 2*U-3*a*S+n*a^3 ≤ 5*ε*n*a^3
  linarith only [hu, hbad, hneg, he2]

/-- Trimming the large square-root-degree tail costs little degree mass. -/
lemma high_degree_mass (a θ : ℝ) (ha : 0 < a) (hθ : 0 < θ) (hθ' : θ ≤ 1) :
    a*θ^2*(∑ y : V with (1+θ)*a < Real.sqrt (G.degree y:ℝ), (G.degree y : ℝ)) ≤
      4*degreeGap G a := by
  classical
  unfold degreeGap
  rw [Finset.mul_sum, Finset.mul_sum]
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset
    (fun y : V => (1+θ)*a < Real.sqrt (G.degree y:ℝ)) univ) (by intros; positivity))
  apply Finset.sum_le_sum
  intro y hy
  obtain ⟨_,hry⟩ := Finset.mem_filter.mp hy
  let r := Real.sqrt (G.degree y:ℝ)
  change (1+θ)*a < r at hry
  have hr : 0 ≤ r-a := by nlinarith only [hry, mul_pos hθ ha]
  have hsmall : θ*r ≤ 2*(r-a) := by nlinarith only [mul_le_mul_of_nonneg_right hθ' hr, hry]
  have hrsq := mul_self_le_mul_self (show 0 ≤ θ*r by dsimp [r]; positivity) hsmall
  have hroot : r^2 = (G.degree y:ℝ) := Real.sq_sqrt (by positivity)
  change a*θ^2*(G.degree y:ℝ) ≤ 4*((r-a)^2*(2*r+a))
  rw [← hroot]
  have hR : 0 ≤ (r-a)^2 * r := by dsimp only [r]; positivity
  nlinarith only [mul_le_mul_of_nonneg_left hrsq ha.le, hR]

end Lac713.Stability
