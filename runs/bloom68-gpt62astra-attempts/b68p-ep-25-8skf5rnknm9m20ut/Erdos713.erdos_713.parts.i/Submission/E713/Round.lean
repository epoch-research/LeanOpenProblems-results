import Submission.E713.RoundInput
import Submission.E713.RoundNeighborhood

/-!
# Finite permutation rounding for the medial-path argument

Import this file for §§3–4. `Steiner.round_medial` takes a *single* count of unsuccessful
quadruples; `Steiner.round_defined` separates holes from disagreements on fully defined
evaluations. Both produce `Steiner.AffineModel`, bundling the common vertex labels, the
finite abelian group and all edit/order bounds. `Steiner.round_fraction` is an integer
relative-error formulation, convenient when applying the results along a sequence.

For §4, `round_coset` works on one nearly reflection-closed set. `neighborhood_order`
uses a family of such rows, witnesses with small original intersections, and one size
window. `Steiner.AffineModel.order_of_neighborhoods` combines its conclusion with §3.
The input of the latter theorem is in the common labels, so graph-counting estimates
are not hidden inside a group-rounding hypothesis.
-/

namespace E713.Round.Steiner
noncomputable section
variable {V : Type*} [Fintype V] (D : Steiner V)

/-- Given a desired inverse error scale `q`, it suffices that the *fraction* of
unsuccessful quadruples is at most `1/(256q)³`. The resulting tolerance is at most
`n/(128q)`. This form requires no real-valued cube root or asymptotic choice of cutoff. -/
theorem round_fraction {q : ℕ} (hq : 0 < q) (hn : 128*q ≤ Fintype.card V)
    (hh : (256*q)^3 * D.medialLoss ≤ (Fintype.card V)^4) :
    Nonempty (D.AffineModel (Fintype.card V / (128*q))) := by
  let n := Fintype.card V
  let t := n / (128*q)
  have h₀ : 0 < 128*q := by omega
  have ht : 0 < t := Nat.div_pos hn h₀
  have h₁ : 128*q*t ≤ n := Nat.mul_div_le _ _
  have h₂ : n ≤ 256*q*t := by
    have h := Nat.lt_mul_div_succ n h₀
    change n < 128*q*(t+1) at h
    nlinarith only [h, Nat.mul_le_mul_left (128*q) ht]
  apply D.round_medial
  · change 100*t < n; nlinarith only [h₁,ht,Nat.mul_le_mul_right t hq]
  · change D.medialLoss ≤ n*t^3
    apply Nat.le_of_mul_le_mul_left (c := (256*q)^3) _ (by positivity)
    apply hh.trans; change n^4 ≤ _
    calc
      n^4 = n*n^3 := by ring
      _ ≤ n*(256*q*t)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₂ _)
      _ = _ := by ring

namespace AffineModel
variable {D} {t : ℕ} (M : D.AffineModel t)

/-- In addition to the `t` omissions on the vertex side, at most `13*t` group labels
are unused on the common domain. -/
theorem unused_labels : loss (fun z => z ∈ M.f '' M.U) ≤ 13*t := by
  have hf : hits M.U ≤ hits (fun z => z ∈ M.f '' M.U) := by
    apply hits_map (fun x => ⟨M.f x.val,x.val,x.property,rfl⟩)
    intro x y he; exact Subtype.ext (M.injective x.property y.property (congrArg Subtype.val he))
  have := hits_add_loss M.U; have := hits_add_loss (fun z => z ∈ M.f '' M.U)
  have := M.omitted; have := M.order_upper; omega

/-- Final quantitative order bounds, conditional only on the neighborhood estimates
*in these labels*. In their absence, §3 does not imply any particular characteristic. -/
theorem order_of_neighborhoods {R : Type*} [Fintype R] [DecidableEq M.K]
    (old : R → Finset M.K) (keep : Set R) (tol : R → ℕ)
    (hrow : ∀ r ∈ keep, 6*tol r < (old r).card ∧ reflectionLoss (old r) M.c ≤ (tol r)^2)
    (hs : 12*neighborhoodBudget old keep tol < (Fintype.card M.K)^2)
    (hc : 2*neighborhoodBudget old keep tol + 3*Fintype.card M.K < (Fintype.card M.K)^2)
    (hw : ∃ r ∈ keep, 2*Nat.card M.K < ((old r).card-tol r)^2 ∧
      ((old r).card+4*tol r)^2 < 4*Nat.card M.K) :
    M.c = 0 ∧ (∀ x : M.K, (3:ℕ) • x = 0) ∧
    loss (fun p : V × V => D.AffineAt M.U M.f 0 p.1 p.2) ≤ 18*t*Fintype.card V ∧
    ∃ i : ℕ, 0 < i ∧ Fintype.card M.K = 3^(2*i-1) ∧
      Fintype.card V ≤ 3^(2*i-1)+t ∧ 3^(2*i-1) ≤ Fintype.card V + 12*t := by
  obtain ⟨h₀,he,i,j,hj,hij⟩ := neighborhood_order old M.c keep tol hrow hs hc hw
  have hc₁ : Fintype.card M.K = 3^(2*i-1) := by rwa [Nat.card_eq_fintype_card, show j = 2*i-1 by omega] at hj
  exact ⟨h₀,he,h₀ ▸ M.table,i,by omega,hc₁,hc₁ ▸ M.order_lower,hc₁ ▸ M.order_upper⟩

end AffineModel
end
end E713.Round.Steiner
