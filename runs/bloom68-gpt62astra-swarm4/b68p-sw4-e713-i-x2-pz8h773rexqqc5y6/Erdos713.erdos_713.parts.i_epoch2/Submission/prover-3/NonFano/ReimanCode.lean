import Submission.NonFano.ReimanInput

/-! Ordered bad-pair counts and cone mass for a near-extremal Reiman graph. -/

namespace NonFano.Reiman
open Finset SimpleGraph Filter
open scoped Topology
noncomputable section

namespace Code
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

open scoped Classical in
private theorem degree_sum : (∑ u, G.degree u) = 2 * edgeCount G := by
  simpa only [edgeCount, Nat.card_eq_fintype_card, edgeFinset_card] using
    G.sum_degrees_eq_twice_card_edges

open scoped Classical in
/-- Double-count ordered two-step walks, including walks with equal endpoints. -/
theorem sum_codegree : (∑ x, ∑ y, CB.codegree G x y) = ∑ u, G.degree u ^ 2 := by
  let e : ((x : V) × (y : V) × G.commonNeighbors x y) ≃
      ((u : V) × (G.neighborSet u × G.neighborSet u)) :=
    { toFun := fun ⟨x,y,u⟩ => ⟨u,⟨x,u.2.1.symm⟩,⟨y,u.2.2.symm⟩⟩
      invFun := fun ⟨u,x,y⟩ => ⟨x,y,⟨u,x.2.symm,y.2.symm⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simpa only [Fintype.card_sigma, Fintype.card_prod, card_neighborSet_eq_degree,
    CB.codegree, pow_two] using Fintype.card_congr e

private theorem W_eq_sum : CB.W G = ∑ x, ∑ y,
    if CB.codegree G x y ≠ 1 then CB.codegree G x y else 0 := by
  rw [CB.W, CB.badPairs, sum_filter, Fintype.sum_prod_type]

/-- Each nonzero bad off-diagonal entry costs at most twice its excess above one.
On the diagonal we bound by the degree sum without charging any off-diagonal excess. -/
theorem W_le : CB.W G ≤ 2 * extra G + 2 * edgeCount G := by
  classical
  have off (k : ℕ) : (if k ≠ 1 then k else 0) ≤ 2 * (k - 1) := by
    by_cases h : k = 1 <;> simp [h]
    omega
  have hp (x y : V) : (if CB.codegree G x y ≠ 1 then CB.codegree G x y else 0) ≤
      2 * (if x=y then 0 else Nat.card (G.commonNeighbors x y) - 1) +
        (if y=x then G.degree x else 0) := by
    by_cases he : x=y
    · subst y; simp only [if_true, CB.codegree_self, mul_zero, zero_add]
      split <;> omega
    · simp only [if_neg he, if_neg (Ne.symm he), add_zero, Nat.card_eq_fintype_card, CB.codegree]
      exact off _
  rw [W_eq_sum]
  calc
    _ ≤ _ := sum_le_sum fun x _ => sum_le_sum fun y _ => hp x y
    _ = _ := by
      simp only [sum_add_distrib, ← mul_sum, extra]
      simp [degree_sum]

open scoped Classical in
/-- Good entries each have weight one, so the total codegree recovers the
number of bad entries (even those of weight zero) from their total weight. -/
theorem balance : CB.Ecount G + (∑ u, G.degree u ^ 2) = Fintype.card V ^ 2 + CB.W G := by
  have hc : CB.Ecount G = ∑ x, ∑ y, if CB.codegree G x y ≠ 1 then 1 else 0 := by
    rw [CB.Ecount, CB.badPairs, ← Fintype.sum_prod_type (fun p : V × V =>
      if CB.codegree G p.1 p.2 ≠ 1 then 1 else 0)]
    exact (sum_boole (R := ℕ) _ univ).symm
  have hcard : Fintype.card V ^ 2 = ∑ _x : V, ∑ _y : V, 1 := by simp [pow_two]
  rw [hc, ← sum_codegree, hcard, W_eq_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  by_cases h : CB.codegree G x y = 1 <;> simp [h]

/-- Cauchy–Schwarz lower-bounds the total codegree, hence upper-bounds `Ecount`. -/
theorem Ecount_cauchy : (2 * edgeCount G)^2 + Fintype.card V * CB.Ecount G ≤
    Fintype.card V * (Fintype.card V ^ 2 + CB.W G) := by
  classical
  have h : (2 * edgeCount G)^2 ≤ Fintype.card V * ∑ u, G.degree u ^ 2 := by
    simpa [degree_sum] using (sum_mul_sq_le_sq_mul_sq univ (fun _ : V => (1 : ℕ)) (G.degree ·))
  rw [← balance, mul_add, add_comm (Fintype.card V * CB.Ecount G)]
  exact Nat.add_le_add_right h _

/-- The cubic deficit is controlled by the linear degree deficit. In real
arithmetic the pointwise inequality even holds without assuming the degree cap. -/
theorem mass_deficit (d : ℕ) : (Fintype.card V : ℝ) * d^3 - CB.mass G ≤
    3 * (d : ℝ)^2 * ((Fintype.card V : ℝ) * d - 2 * edgeCount G) := by
  classical
  have hp (u : V) : (d : ℝ)^3 - (G.degree u : ℝ)^3 ≤ 3 * (d : ℝ)^2 * (d - G.degree u) := by
    nlinarith only [mul_nonneg (sq_nonneg ((d : ℝ) - G.degree u))
      (show 0 ≤ (G.degree u : ℝ) + 2*d by positivity)]
  have hs : (∑ u, (G.degree u : ℝ)) = 2 * edgeCount G := by exact_mod_cast degree_sum G
  simpa [CB.mass, sum_sub_distrib, ← mul_sum, hs] using
    (sum_le_sum (s := univ) fun u _ => hp u)

end Code

private theorem Ecount_div_le {m : ℕ} (G : SimpleGraph (Fin m)) (hm : 0 < m) :
    (CB.Ecount G : ℝ) / (m : ℝ)^2 ≤ 1 + (CB.W G : ℝ) / (m : ℝ)^2 -
      (2 * (edgeCount G : ℝ) / scale m)^2 := by
  have h : (2 * (edgeCount G : ℝ))^2 + (m : ℝ) * CB.Ecount G ≤
      (m : ℝ) * ((m : ℝ)^2 + CB.W G) := by
    exact_mod_cast (by simpa only [Fintype.card_fin] using Code.Ecount_cauchy G :
      (2 * edgeCount G)^2 + m * CB.Ecount G ≤ m * (m^2 + CB.W G))
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hscale : scale m ^ 2 = (m : ℝ)^3 := by
    rw [scale, mul_pow, Real.sq_sqrt hm'.le]; ring
  rw [div_pow, hscale]
  field_simp
  linarith only [h]

private theorem mass_div_ge {m d : ℕ} (G : SimpleGraph (Fin m)) (hm : 0 < (m : ℝ))
    (hd : 0 < (d : ℝ)) : 3 * (2 * (edgeCount G : ℝ) / ((m : ℝ) * d)) - 2 ≤
      (CB.mass G : ℝ) / ((m : ℝ) * d^3) := by
  have h := Code.mass_deficit G d
  rw [Fintype.card_fin] at h
  calc
    _ = ((m : ℝ) * d^3 - 3 * (d : ℝ)^2 * (m*d - 2 * edgeCount G)) / (m * d^3 : ℝ) := by
      field_simp; ring
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith only [h]) (by positivity)

variable (n : ℕ → ℕ) (R : ∀ t, SimpleGraph (Fin (n t))) (d : ℕ → ℕ)
  (hn : Tendsto n atTop atTop) {F : ∀ t v, Fintype ((R t).neighborSet v)}
  (hcap : ∀ t v, @SimpleGraph.degree _ (R t) v (F t v) ≤ d t)
  (hd : Tendsto (fun t => (d t : ℝ) / Real.sqrt (n t)) atTop (𝓝 1))
  (he : Tendsto (fun t => 2 * (edgeCount (R t) : ℝ) / scale (n t)) atTop (𝓝 1))
  (hx : Tendsto (fun t => (extra (R t) : ℝ) / (n t : ℝ)^2) atTop (𝓝 0))

include hn he in
private theorem tendsto_diagonal :
    Tendsto (fun t => 2 * (edgeCount (R t) : ℝ) / (n t : ℝ)^2) atTop (𝓝 0) := by
  have hs : Tendsto (fun t => (Real.sqrt (n t))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hn))
  have hdiv (m : ℕ) (a : ℝ) : a / scale m * (Real.sqrt m)⁻¹ = a / (m : ℝ)^2 := by
    rw [← div_eq_mul_inv, div_div, scale, mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg m), pow_two]
  simpa only [Pi.mul_def, hdiv, mul_zero] using he.mul hs

include hn he hx in
/-- The total weight of ordered bad pairs is subquadratic. -/
theorem tendsto_W : Tendsto (fun t => (CB.W (R t) : ℝ) / (n t : ℝ)^2) atTop (𝓝 0) := by
  have hu := (hx.const_mul 2).add (tendsto_diagonal n R hn he)
  rw [mul_zero, add_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu (fun t => by positivity)
  intro t
  calc
    _ ≤ (2 * (extra (R t) : ℝ) + 2 * edgeCount (R t)) / (n t : ℝ)^2 :=
      div_le_div_of_nonneg_right (by exact_mod_cast Code.W_le (R t)) (sq_nonneg _)
    _ = _ := by dsimp; ring

include hn he hx in
/-- The number of ordered bad pairs, including the pairs of codegree zero, is subquadratic. -/
theorem tendsto_Ecount : Tendsto (fun t => (CB.Ecount (R t) : ℝ) / (n t : ℝ)^2) atTop (𝓝 0) := by
  have hu := ((tendsto_W n R hn he hx).const_add 1).sub (he.pow 2)
  rw [add_zero, one_pow, sub_self] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (.of_forall fun t => by positivity) ?_
  filter_upwards [hn.eventually_gt_atTop 0] with t ht
  exact Ecount_div_le (R t) ht

include hn hcap hd he in
/-- An asymptotically sharp degree cap and edge sum give asymptotically full cone mass. -/
theorem tendsto_mass :
    Tendsto (fun t => (CB.mass (R t) : ℝ) / ((n t : ℝ) * (d t : ℝ)^3)) atTop (𝓝 1) := by
  have hr : Tendsto (fun t => 2 * (edgeCount (R t) : ℝ) / ((n t : ℝ) * d t)) atTop (𝓝 1) := by
    have h := he.div hd one_ne_zero
    rw [div_one] at h
    refine h.congr' ?_
    filter_upwards [hn.eventually_gt_atTop 0] with t ht
    have hs := Real.sqrt_pos_of_pos (Nat.cast_pos.mpr ht : 0 < (n t : ℝ))
    dsimp only [Pi.div_apply, scale]
    rw [← div_div, div_div_div_cancel_right₀ hs.ne', div_div]
  have hl := (hr.const_mul 3).sub_const 2
  norm_num at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [hn.eventually_gt_atTop 0, hd.eventually_const_lt zero_lt_one] with t ht hdt
    have hm : 0 < (n t : ℝ) := Nat.cast_pos.mpr ht
    exact mass_div_ge (R t) hm ((div_pos_iff_of_pos_right (Real.sqrt_pos_of_pos hm)).1 hdt)
  · refine .of_forall fun t => div_le_one_of_le₀ ?_ (by positivity)
    have h := CB.mass_le (G := R t) (d := d t) (fun v =>
      (congrArg (@SimpleGraph.degree _ (R t) v) (Subsingleton.elim _ _)).le.trans (hcap t v))
    rw [Fintype.card_fin] at h
    exact_mod_cast h

include hn hcap hd he hx in
/-- All three clean-block input limits for a trimmed graph sequence. -/
theorem code_limits :
    Tendsto (fun t => (CB.W (R t) : ℝ) / (n t : ℝ)^2) atTop (𝓝 0) ∧
    Tendsto (fun t => (CB.Ecount (R t) : ℝ) / (n t : ℝ)^2) atTop (𝓝 0) ∧
    Tendsto (fun t => (CB.mass (R t) : ℝ) / ((n t : ℝ) * (d t : ℝ)^3)) atTop (𝓝 1) :=
  ⟨tendsto_W n R hn he hx, tendsto_Ecount n R hn he hx, tendsto_mass n R d hn hcap hd he⟩

end
end NonFano.Reiman
