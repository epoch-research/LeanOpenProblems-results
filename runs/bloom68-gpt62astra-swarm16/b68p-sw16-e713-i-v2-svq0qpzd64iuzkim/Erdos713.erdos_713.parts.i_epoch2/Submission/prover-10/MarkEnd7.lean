import Submission.MarkScale7

/-! Quantifier order for the marked-graph contradiction. The upper half of the argument
needs the three independent geometric and combinatorial certificates stated here. -/
open Filter SimpleGraph
namespace Erdos713.Mark

open scoped Classical in
/-- A forbidden-graph-free quotient in the indicated order and density window. -/
abbrev NearQuotient (d m : ℕ) (γ : ℝ) : Prop :=
  ∃ C : Finset (Fin (d*m^2)), ∃ Q : SimpleGraph C,
    (cycleGraph 4).Free Q ∧ E713.NF.Free Q ∧
    9*m^2 ≤ 10*Fintype.card C ∧ 10*Fintype.card C ≤ 11*m^2 ∧
    (1-γ)*Real.sqrt (Fintype.card C)^3 ≤ 2*(Q.edgeFinset.card:ℝ)

open scoped Classical in
/-- Input from near-optimality stability, quotient rounding and lifting. -/
abbrev RoundAt (P : (d n : ℕ) → SimpleGraph (Fin n) → Prop) (γ ε : ℝ) (d m : ℕ) : Prop :=
  ∀ R : SimpleGraph (Fin (d*m^2)), (MarkNF d).Free R → P d (d*m^2) R →
    (1-ε)*(d:ℝ)^2*(m:ℝ)^3 ≤ 2*R.edgeFinset.card → NearQuotient d m γ

/-- A scale gap for the two base forbidden graphs, plus the uniform upper certificates, rules
out the single-forbidden-graph power law. There are no geometric restrictions on the input
hosts. The size thresholds for `n` and `m` may depend arbitrarily on `d`, which is chosen
only *after* the tolerance `ε` and before `m` tends to infinity. -/
theorem no_power_of_prune_round_gap {P : (d n : ℕ) → SimpleGraph (Fin n) → Prop} {B : ℝ}
    (pr : ∀ᶠ d : ℕ in atTop, PruneAt (P d) d B)
    (rd : ∀ γ : ℝ, 0 < γ → γ < 1 → ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      ∀ᶠ d : ℕ in atTop, ∀ᶠ m : ℕ in atTop, RoundAt P γ ε d m)
    (gap : ∃ γ : ℝ, 0 < γ ∧ γ < 1 ∧ ∀ᶠ k : ℕ in atTop, ∀ d : ℕ,
      ¬NearQuotient d (3*2^k) γ) : ¬Conjecture := by
  intro h
  obtain ⟨γ,hγ,hγ',hg⟩ := gap
  obtain ⟨ε,hε,hε',hr⟩ := rd γ hγ hγ'
  have hb : ∀ᶠ d : ℕ in atTop, 4*B ≤ ε*Real.sqrt d :=
    (Tendsto.const_mul_atTop hε (Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop (R:=ℝ)))).eventually_ge_atTop _
  obtain ⟨d,hd,hB,hpr,hrr⟩ := ((eventually_gt_atTop (0:ℕ)).and (hb.and (pr.and hr))).exists
  have hs := dense_squares h hpr hd hε hε' hB
  have ht : Tendsto (fun k : ℕ ↦ 3*2^k) atTop atTop :=
    Filter.tendsto_atTop_mono (fun k ↦ Nat.le_mul_of_pos_left (2^k) (by decide : 0<3))
      (tendsto_pow_atTop_atTop_of_one_lt (by decide))
  obtain ⟨k,hh,⟨R,hR,hP,hE⟩,hgap⟩ := ((ht.eventually hrr).and ((ht.eventually hs).and hg)).exists
  exact hgap d (hh R hR hP hE)

end Erdos713.Mark

#print axioms Erdos713.Mark.no_power_of_prune_round_gap
