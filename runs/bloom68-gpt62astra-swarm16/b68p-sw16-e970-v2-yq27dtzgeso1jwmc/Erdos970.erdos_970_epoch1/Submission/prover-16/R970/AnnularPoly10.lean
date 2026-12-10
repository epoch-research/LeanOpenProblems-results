import Submission.R970.AnnularCaps10

/-! # Export of the physical marked divisor polynomial and endpoint caller -/
namespace Erdos970.Annulus
open Fundamental Finset Filter Real Topology
noncomputable section

/-- The exact raw divisor polynomial for the rational-graph moment argument. -/
structure MarkPoly (Q : ℝ) (D : ℕ) (η : ℝ) where
  coeff : ℕ → ℝ
  bound : ∀ h, |coeff h| ≤ 1
  support : ∀ h, coeff h ≠ 0 → Squarefree h ∧ h.primeFactors ⊆ inner Q ∪ marks Q ∧ h ≤ D
  point : ∀ H, (∑ h ∈ Icc 1 D, coeff h * allHit H h) ≤ marked (inner Q) (marks Q) H
  main : η/log Q ≤ ∑ h ∈ Icc 1 D, coeff h / h

private theorem lift_eval (S M : Finset ℕ) (h : S ⊆ M) (N : ℕ → ℝ) :
    eval S N = ∑ d ∈ M, FundamentalUnits.coeff S d * N d := by
  rw [FundamentalUnits.eval_eq_coeff]
  exact sum_subset h (fun i _ his => by simp [his])

theorem eventually_polynomial : ∃ η > (0:ℝ), ∃ J : ℕ, ∀ᶠ Q : ℝ in atTop,
    Nonempty (MarkPoly Q (⌊Q⌋₊^J) η) := by
  obtain ⟨η,hη,J,hJ⟩ := eventually_brackets
  refine ⟨η,hη,J,?_⟩
  filter_upwards [hJ] with Q hq
  obtain ⟨B,U,hgain⟩ := hq
  let D := ⌊Q⌋₊^J
  let F := inner Q; let E := marks Q
  let c := fun h => FundamentalUnits.coeff B.lower h - FundamentalUnits.coeff U.upper h
  have hlo (h : ℕ) (hh : h ∈ B.lower) : Squarefree h ∧ h.primeFactors ⊆ F∪E ∧ h ≤ D := by
    obtain ⟨h1,h2,h3⟩ := B.support h (mem_union_left _ hh)
    exact ⟨h1,h2.trans subset_union_left,h3⟩
  have hup (h : ℕ) (hh : h ∈ U.upper) := U.support h (mem_union_right _ hh)
  have hbeg : B.lower ⊆ Icc 1 D := fun h hh => mem_Icc.mpr
    ⟨Nat.pos_of_ne_zero (hlo h hh).1.ne_zero,(hlo h hh).2.2⟩
  have hend : U.upper ⊆ Icc 1 D := fun h hh => mem_Icc.mpr
    ⟨Nat.pos_of_ne_zero (hup h hh).1.ne_zero,(hup h hh).2.2⟩
  have hh (N : ℕ → ℝ) : ∑ h ∈ Icc 1 D, c h * N h = eval B.lower N - eval U.upper N := by
    simp only [c,sub_mul,sum_sub_distrib, ←lift_eval _ _ hbeg, ←lift_eval _ _ hend]
  refine ⟨{coeff:=c,bound:=?_, support:=?_, point:=?_,main:=?_}⟩
  · intro h
    by_cases hl : h ∈ B.lower <;> by_cases hu : h ∈ U.upper <;> simp [c, FundamentalUnits.coeff,hl,hu]
  · intro h hc
    by_cases hl : h ∈ B.lower
    · exact hlo h hl
    · by_cases hu : h ∈ U.upper
      · exact hup h hu
      · simp [c,FundamentalUnits.coeff,hl,hu] at hc
  · intro H; rw [hh,marked_eq_sub]
    exact sub_le_sub (B.pointwise H).1 (U.pointwise H).2
  · have he := hh EulerBridge.recip
    simp only [EulerBridge.recip, mul_one_div] at he
    exact he.symm ▸ hgain.trans (sub_le_sub B.harmonic.1 U.harmonic.2)

/-- In particular an actual list of canonical full residues can supply every
input to `off_column` without re-expressing the bag of hits. -/
theorem discrepancy_of_reps {γ : Type*} {G : Finset γ} {d r : γ → ℕ} {start H : ℕ}
    {b : ℕ → ℕ} {P : Finset ℕ} {D : ℕ} {err : ℝ}
    (R : γ → ℕ → ℕ)
    (hc : ∀ h, Squarefree h → h.primeFactors ⊆ P → h ≤ D → ∀ g ∈ G,
      (d g).Coprime h ∧ R g h ≡ r g [MOD d g] ∧ (∀ p ∈ h.primeFactors, R g h ≡ b p [MOD p]))
    (hE : ∀ h, Squarefree h → h.primeFactors ⊆ P → h ≤ D →
      |(∑ g ∈ G, ((lane start H (d g*h) (R g h)).card:ℝ)) -
        (∑ g ∈ G, (H:ℝ)/(d g*h:ℕ))| ≤ G.card*err) : Discrepancy G start H d r b P D err := by
  intro h hsq hs hD
  have he (g) (hg : g∈G) := hc h hsq hs hD g hg
  have hsum : (∑ g ∈ G, ((joint start H (d g) (r g) b h).card:ℝ)) =
      ∑ g ∈ G, ((lane start H (d g*h) (R g h)).card:ℝ) :=
    sum_congr rfl (fun g hg => by rw [joint_eq_lane start H b hsq (he g hg).1 (he g hg).2.1 (he g hg).2.2])
  rw [hsum]; exact hE h hsq hs hD

/-- Ready-to-use pair of constants/levels on complete columns, together with
both the all-real and artificial shorter-row upper bound. -/
theorem physical_column {γ : Type*} : ∃ J : ℕ, ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ Q : ℝ in atTop,
    (∀ (G : Finset γ) (start H : ℕ) (d r : γ → ℕ) (b : ℕ → ℕ),
      (∀ g ∈ G, Q ≤ (H:ℝ)/d g) →
      Discrepancy G start H d r b (inner Q ∪ marks Q) (⌊Q⌋₊^J) ((Q^J)⁻¹) →
      c*(Q/log Q)*G.card ≤ ((∑ g ∈ G, (markedSites start H (d g) (r g) b (inner Q) (marks Q)).card : ℕ):ℝ)) ∧
    (∀ (start H d r : ℕ) (b : ℕ → ℕ), 0 < d → (H:ℝ)/d ≤ 2*Q → (∀ p ∈ inner Q, d.Coprime p) →
      ((markedSites start H d r b (inner Q) (marks Q)).card:ℝ) ≤ C*(Q/log Q)) := by
  obtain ⟨J,c,hc,hJ⟩ := off_column (γ:=γ)
  obtain ⟨C,hC,hcap⟩ := uniform_cap
  refine ⟨J,c,hc,C,hC,?_⟩
  filter_upwards [hJ,hcap] with Q hQ hQ'
  refine ⟨hQ, ?_⟩
  intro start H d r b hd hr hp
  exact le_trans (Nat.cast_le.mpr (card_le_card (markedSites_sub_sifted ..))) (hQ' start H d r b hd hr hp)

end
end Erdos970.Annulus
