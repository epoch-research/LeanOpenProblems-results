import Submission.Research12.Radius

/-! Quantifier and notation conversions between metric stability for books and
near-quadrangle extremizers. All size thresholds in the second limit can depend
on the clone factor chosen in the first limit. -/

namespace Erdos713.Cluster
open SimpleGraph Finset Filter
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Symmetric-difference form of the neighborhood metric ball. -/
def rawBall (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) (x : V) (R : ℝ) :=
  T.filter fun y ↦ ((symmDiff (G.neighborFinset x) (G.neighborFinset y)).card : ℝ) ≤ R

lemma rawBall_eq (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) (x : V) (R : ℝ) :
    rawBall G T x R = ball G T x R := by
  classical
  ext y
  simp only [rawBall,ball,mem_filter,Clusters.dist_eq]

/-- A usable output of the book stability argument. The inner and outer ball
radii use `r`, not `τ`; the size tolerances and exceptional sets use `τ`. -/
structure BallData (G : SimpleGraph V) [DecidableRel G.Adj] (d m : ℕ) (τ r : ℝ)
    (s t : Finset V) : Prop where
  r_nonneg : 0 ≤ r
  r_le : r ≤ τ
  sub : s ⊆ t
  count : (1-τ)*(Fintype.card V:ℝ) ≤ s.card
  loss : ∑ x ∈ sᶜ, (G.degree x:ℝ) ≤ τ*(Fintype.card V:ℝ)*(d*m)
  deg : ∀ x ∈ t, (1-τ)*((d:ℝ)*m) ≤ G.degree x
  mass : (1-τ) * (Fintype.card V:ℝ) * ((d:ℝ)*m) ≤ 2*(G.edgeFinset.card:ℝ)
  inner : ∀ x ∈ s, (1-τ)*(d:ℝ) ≤ (rawBall G t x (r*((d:ℝ)*m))).card
  outer : ∀ x ∈ s, ((rawBall G t x (2*(r*((d:ℝ)*m)))).card:ℝ) ≤ (1+τ)*d

set_option linter.unusedSectionVars false in
/-- Finite certificate on the pruned host `G` produced from `R`. Edge and
metric statistics all refer to `G` rather than `R`. -/
abbrev HasBallData (d m : ℕ) (τ : ℝ) (R : SimpleGraph (Fin (d*m^2))) : Prop :=
  ∃ G ≤ R, ∃ r s t, BallData G d m τ r s t

/-- One value of `τ` works simultaneously in the two independent limits. The
near-extremum slack `ε` is chosen after `τ`, before the clone factor `d`. -/
abbrev BallStability (P : (d n : ℕ) → SimpleGraph (Fin n) → Prop) : Prop :=
  ∀ τ : ℝ, 0 < τ → τ ≤ 1/100 → ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
    ∀ᶠ d : ℕ in atTop, ∀ᶠ m : ℕ in atTop, ∀ R : SimpleGraph (Fin (d*m^2)),
      P d (d*m^2) R → (1-ε)*(d:ℝ)^2*(m:ℝ)^3 ≤ 2*R.edgeFinset.card → HasBallData d m τ R

/-- After quantitative book stability, all constants needed for both exact
lifts may be fixed independently of `d,m,ε`: `κ=10^12`, `K=200`,
`J=1000(d+1)`. In particular the metric/edge slack in the output does not
require that `d` be chosen before `ε`. -/
theorem eventually_rounded {P : (d n : ℕ) → SimpleGraph (Fin n) → Prop} (hs : BallStability P)
    {γ : ℝ} (hγ : 0 < γ) (hγ' : γ < 1) : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      ∀ᶠ d : ℕ in atTop, 10^6 ≤ d ∧ ∀ᶠ m : ℕ in atTop, ∀ R : SimpleGraph (Fin (d*m^2)),
        P d (d*m^2) R → (1-ε)*(d:ℝ)^2*(m:ℝ)^3 ≤ 2*R.edgeFinset.card →
          ∃ G ≤ R, ∃ C S H, Rounded G d m 200 (1000*(d+1)) (10^12) γ C S H := by
  classical
  let τ := γ / (1600*10^12)
  have ht : 0 < τ := by dsimp [τ]; positivity
  have hτ : τ ≤ 1/100 := by dsimp [τ]; rw [div_le_iff₀ (by norm_num)]; linarith
  have hκ : 1600 * (((10^12:ℕ):ℝ)) * τ ≤ γ := by norm_num [τ]; linarith
  obtain ⟨ε,he,he',hevt⟩ := hs τ ht hτ
  refine ⟨ε,he,he',?_⟩
  filter_upwards [hevt, eventually_ge_atTop (10^6:ℕ)] with d hD hd
  refine ⟨hd,?_⟩
  have hK : ∀ᶠ m : ℕ in atTop, 1+8*(200:ℝ) ≤ τ*m :=
    (Tendsto.const_mul_atTop ht (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop _
  filter_upwards [hD,hK,eventually_ge_atTop (4000:ℕ)] with m hM hK hm₀
  intro R hP hden
  obtain ⟨G,hG,r,s,t,A⟩ := hM R hP hden
  have hj : 2*(1000*(d+1)) ≤ d*m := by nlinarith [Nat.mul_le_mul_left d hm₀]
  have hd0 : 0 < d := by omega
  obtain ⟨C,S,H,h⟩ := round_for_lift_radius G d m 200 (1000*(d+1)) (10^12)
    hd0 (by omega) (by decide) (Fintype.card_fin _) hγ hγ'.le ht hκ hK hj A.sub A.count A.loss
    (by simpa only [mul_assoc] using A.deg) A.mass r A.r_nonneg A.r_le
    (by simpa only [rawBall_eq] using A.inner) (by simpa only [rawBall_eq] using A.outer)
  exact ⟨G,hG,C,S,H,h⟩

end
end Erdos713.Cluster
