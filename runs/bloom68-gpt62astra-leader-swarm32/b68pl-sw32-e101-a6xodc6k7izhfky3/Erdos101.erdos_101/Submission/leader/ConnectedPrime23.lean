import Submission.NormalBridge23

/-! Alternative standard-lattice entrance for the connected chart: actual genuine weak
subspace position plus any positive upper total intensity, without first selecting a
heavy core or comparing MinRank on different charts. -/
namespace Erdos101.Seed.Ordinal.Web

open Filter Finset Submodule IsDedekindDomain Erdos101.FrequencyPrime23
open WeightedGaugeBridge30 NormalBridge23
open scoped Classical
noncomputable section
variable {E L I K : Type*} [Field K] [Fintype I] [Nonempty I]
variable (W : Web L E) (P : W.Params) (q : L → I → K)
variable (R : Type*) [CommRing R] [IsDedekindDomain R] [Algebra R K] [IsFractionRing R K]

/-- Positive upper density of the total retained mass and true WGP of occurrences
suffice in the connected case. All field covectors are handled simultaneously by
good reduction at a *finite* starting window. -/
theorem connected_cofinite_gap (T : W.Tails P.ε) (hp : PairLinear (fun l e => l ∈ W.rows e))
    (hq : ∀l, q l ≠ 0)
    (hpos : PositiveRank.Positive (fun n : ℕ => (incs W.rows (W.inside ((1+P.η)^n)) Set.univ : ℝ)/((1+P.η)^n)^2))
    (hwgp : ∀ θ > (0:ℝ), ∃ᶠ n : ℕ in atTop, ∀ U : Submodule K (I→K), U ≠ ⊤ →
      (incs W.rows (W.inside ((1+P.η)^n)) (q ⁻¹' (U : Set (I→K))) : ℝ) ≤ θ*((1+P.η)^n)^2)
    (hrare : ∀ θ > (0:ℝ), ∃ X : ℝ, ∀ᶠ v : HeightOneSpectrum R in cofinite, ∀ r ≥ X,
      ∀ u : Normal (I:=I) (v.valuation K),
        ((mixed W.rows (W.inside r) (mask (v.valuation K) q Set.univ u)).card : ℝ) ≤ θ*r^2) :
    ∀ᶠ v : HeightOneSpectrum R in cofinite, Gap (fun n => (n:ℝ)^2)
      (fun n => incs W.rows (W.inside n) Set.univ)
      (fun n u => incs W.rows (W.inside n) (mask (v.valuation K) q Set.univ u)) := by
  let b := P.σ^2/2048
  have hb : 0 < b := by dsimp [b]; positivity [P.σpos]
  let a := 1+P.η
  let Q (n : ℕ) := W.inside (a^n)
  have ha (n : ℕ) : 0 < (a^n)^2 := by dsimp [a]; positivity [P.ηpos]
  have B := W.incidence_barrier P T hp (fun _ : Unit => Set.univ) (fun δ hδ =>
    Eventually.of_forall fun n _ => by simp [mixed]; positivity)
  have floor0 : ∀ᶠ n : ℕ in atTop, b ≤ (incs W.rows (Q n) Set.univ : ℝ)/(a^n)^2 :=
    B.floor_of_positive (h:=()) hpos
  have hden : ∀ᶠ n : ℕ in atTop, b*(a^n)^2 ≤ (incs W.rows (Q n) Set.univ : ℝ) :=
    floor0.mono fun n hn => (le_div_iff₀ (ha n)).mp hn
  refine W.geometric_cofinite_gap (Λ:=HeightOneSpectrum R)
    (ι:=fun v => Normal (I:=I) (v.valuation K)) P T hp Set.univ
    (fun (v:HeightOneSpectrum R) => mask (v.valuation K) q Set.univ) hb hden hrare ?_
  intro ε hε
  apply (hwgp ε hε).mono
  intro n hn
  have hv := SeedReduction20.adic_seed R ((Q n).biUnion W.rows) q
  filter_upwards [hv] with v hvh u
  obtain ⟨h,hh,hits⟩ := exists_hit_normal (v.valuation K) u
  let G := {l | l ∈ (Q n).biUnion W.rows ∧ SeedReduction20.Hit (v.valuation K) h (q l)}
  let U := Submodule.span K (q '' G)
  have small := hn U (hvh h hh)
  apply le_trans _ small
  apply Nat.cast_le.mpr
  apply sum_le_sum
  intro e he
  apply card_le_card
  intro l hl
  obtain ⟨hl,_,hx⟩ := mem_filter.mp hl
  refine mem_filter.mpr ⟨hl,?_⟩
  change q l ∈ Submodule.span K (q '' G)
  refine subset_span ⟨l,?_,rfl⟩
  exact ⟨mem_biUnion.mpr ⟨e,he,hl⟩,(hits (q l) (hq l)).mpr hx⟩

#print axioms connected_cofinite_gap
end
end Erdos101.Seed.Ordinal.Web
