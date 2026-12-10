import Submission.E713.FanConvex

/-! # A finite coercive inequality at the upper coefficient

The supporting quadratic combines the Cauchy and convexity defects. The
integer gap at 5 controls the *wedge-weighted* number of wrong arc budgets,
simultaneously with the full squared-degree error (including isolates).
-/
namespace E713.Fan
open SimpleGraph Finset
open scoped Classical
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private lemma quad {a b c d q : ℝ} (ha : 0 < a) (h : b^2 ≤ 4*a*c) : 0 ≤ a*d^2+b*d*q+c*q^2 := by
  apply nonneg_of_mul_nonneg_right (a := 4*a) _ (by positivity)
  nlinarith only [sq_nonneg (2*a*d+b*q),mul_le_mul_of_nonneg_right h (sq_nonneg q)]

private lemma integer_support (d q : ℝ) (k : ℕ) (hp : 0 < k) (h9 : k ≤ 9) :
    (d-q)^2 + d*(if k = 5 then 0 else d) ≤
      1000 * (d * (5*(d/k) + (q/5)*k) - 3*q*d + q^2) := by
  by_cases hk : k = 5
  · subst k; norm_num; nlinarith only [sq_nonneg (d-q)]
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hp
  have Q := @quad (5000/(k:ℝ)-2) (200*(k:ℝ)-2998) 999 d q (by interval_cases k <;> norm_num) (by interval_cases k <;> norm_num at *)
  rw [if_neg hk]
  field_simp at Q ⊢
  nlinarith only [Q]

noncomputable def variance (q : ℝ) := ∑ x, ((G.degree x : ℝ)-q)^2
noncomputable def wrong (A : Finset V) (L : ℕ) (x a : V) := if T G A L x a = 5 then 0 else G.degree x

/-- Simultaneous degree rigidity and integer slot rigidity at any reference
degree `q`. There is no loss from large degrees or isolated vertices. -/
theorem support_bound {A : Finset V} {L : ℕ} (hf : FreeOn G A 9) (hl : 20 ≤ L) (q : ℝ) :
    variance G q + (arcs G (wrong G A L) : ℕ) ≤
      1000*(5*reach G A L + (q/5)*(arcs G (T G A L) : ℕ) - 3*q*volume G + Fintype.card V*q^2) := by
  let d (x : V) : ℝ := G.degree x
  let t (x a : V) : ℝ := T G A L x a
  let z (x a : V) : ℝ := wrong G A L x a
  have loc (x : V) : (d x-q)^2 + ∑ a ∈ N G x, z x a ≤ 1000*(5*(∑ a ∈ N G x, d x / t x a) +
      (q/5)*(∑ a ∈ N G x, t x a) - 3*q*d x + q^2) := by
    by_cases he : G.degree x = 0
    · have hn : N G x = ∅ := card_eq_zero.mp he
      simp [hn,d,he]; nlinarith only [sq_nonneg q]
    have dp : 0 < d x := Nat.cast_pos.mpr (Nat.pos_of_ne_zero he)
    have iden (a : V) : (if T G A L x a = 5 then (0 : ℝ) else d x) = z x a := by
      dsimp only [z,wrong,d]; split_ifs <;> simp
    have h := sum_le_sum (s := N G x) fun a ha => integer_support (d x) q _ (T_pos G A L x a) (T_le G hf hl ((G.mem_neighborFinset _ _).mp ha))
    simp only [iden,sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_neighborFinset_eq_degree] at h
    apply (mul_le_mul_iff_right₀ dp).mp
    dsimp only [d,t] at *; linarith only [h]
  have h := sum_le_sum (s := univ) (fun x _ => loc x)
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_univ] at h
  simpa only [variance,reach,arcs,Nat.cast_sum,d,t,z,volume,mul_assoc] using h

/-- The number of neighbor choices at `x,a` where the full five-slot witness
identity fails. -/
noncomputable def bad (A : Finset V) (L : ℕ) (x a : V) :=
  if T G A L x a = 5 then (mismatch G A L x a).card else G.degree x
noncomputable def badAt (A : Finset V) (L : ℕ) (x : V) := ∑ a ∈ N G x, bad G A L x a
noncomputable abbrev badTotal (A : Finset V) (L : ℕ) := ∑ x, badAt G A L x

/-- Finite equality estimate. Together with the two upper budgets it controls
both squared degrees and incorrect ordered wedges, and still saves the edges
entirely outside `A`. -/
theorem equality_bound {A : Finset V} {L : ℕ} (hf : FreeOn G A 9) (hl : 20 ≤ L) {q : ℝ} (hq : 0 ≤ q) :
    variance G q + badTotal G A L + q*outsideArcs G A ≤
    1000*(5*((Fintype.card V : ℝ)^2 + 2*((17+16*(L:ℝ))*volume G + outsideWedges G A)) +
      (q/5)*((5+32/(L:ℝ))*volume G) - 3*q*volume G + Fintype.card V*q^2) := by
  let D := arcs G (T G A L)
  let O := outsideArcs G A
  let M := arcs G (fun x a => (mismatch G A L x a).card)
  have budget : (L:ℝ)*((D:ℝ)+4*O) ≤ (5*(L:ℝ)+32)*volume G := by exact_mod_cast budget_bound G hf hl
  have lp : (0:ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have buc : (q/5)*((D:ℝ)+4*O) ≤ (q/5)*((5+32/(L:ℝ))*volume G) := by
    gcongr; apply (mul_le_mul_iff_right₀ lp).mp; field_simp; linarith only [budget]
  have r := reach_bound G hf hl
  have rc : (arcs G (fun x a => ((mismatch G A L x a).card : ℝ))) = (M : ℝ) := by simp only [M,arcs,Nat.cast_sum]
  rw [rc] at r
  have su := support_bound G hf hl q
  have b (x a : V) : bad G A L x a ≤ wrong G A L x a + (mismatch G A L x a).card := by simp only [bad,wrong]; split_ifs <;> omega
  have bn : badTotal G A L ≤ arcs G (wrong G A L) + M := by simpa only [arcs,sum_add_distrib,badTotal,badAt,M] using arcs_mono G (fun x a _ => b x a)
  have br : (badTotal G A L : ℝ) ≤ (arcs G (wrong G A L) : ℕ) + (M : ℝ) := by exact_mod_cast bn
  change variance G q + _ + q*O ≤ _
  have om : 0 ≤ q*(O:ℝ) := by positivity
  have mm : 0 ≤ (M:ℝ) := by positivity
  change variance G q + _ ≤ 1000*(5*reach G A L + (q/5)*D - 3*q*volume G + Fintype.card V*q^2) at su
  linarith only [su,buc,r,br,om,mm]
end E713.Fan
