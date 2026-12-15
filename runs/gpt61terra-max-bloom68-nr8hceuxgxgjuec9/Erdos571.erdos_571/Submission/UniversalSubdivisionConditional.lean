import Submission.UniversalSubdivisionRealization
import Submission.Linear
import Submission.UniversalSubdivisionPower
import Submission.DensificationPower

/-!
# Conditional assembly of the universal construction

This module constructs the *specific* iterated `Q`-graphs from the analytic
approach and shows that their matching upper estimates would settle the
single-graph statement.  The upper hypothesis is **not** proved here.
-/

open Finset SimpleGraph Filter Asymptotics
open scoped Classical
open E571UniversalOrbitArithmetic
open E571UniversalSubdivision

namespace E571UniversalSubdivisionConditional

/-- The particular graph obtained by iterating the requested steps. -/
noncomputable def built (m : ℕ) (hm : 2 ≤ m) (ks : List ℕ)
    (hks : ∀ k ∈ ks, 1 ≤ k) : Realization (counts m ks).1 (counts m ks).2 := by
  induction ks with
  | nil => exact seedRealization m hm
  | cons k ks ih =>
    have hk : 1 ≤ k := hks k (by simp)
    have htail : ∀ j ∈ ks, 1 ≤ j := by
      intro j hj
      exact hks j (by simp [hj])
    exact extendRealization (ih htail) k hk

/-- A precise sufficient upper-bound statement on the concrete iterates.
This proposition is deliberately stated as a hypothesis, not asserted. -/
def IteratedPowerUpper : Prop :=
  ∀ (m : ℕ) (hm : 2 ≤ m) (ks : List ℕ) (hks : ∀ k ∈ ks, 1 ≤ k) (p : ℕ), 0 < p →
    let R := built m hm ks hks
    (fun n : ℕ => (SimpleGraph.extremalNumber n (E571RootedPower.graph R.F R.U p) : ℝ))
      =O[atTop] (fun n : ℕ => (n : ℝ) ^ (1 + (eval m ks : ℝ)))

/-- The only missing step in this reduction: the sharp upper bound propagates
across one concrete `Q` operation.  This is a proposition, not an asserted
lemma; in particular it is not an axiom. -/
def IteratedStepUpper : Prop :=
  ∀ (m : ℕ) (hm : 2 ≤ m) (ks : List ℕ) (hks : ∀ k ∈ ks, 1 ≤ k)
      (k : ℕ) (hk : 1 ≤ k) (p : ℕ), 0 < p →
    let R := built m hm ks hks
    let S := extendRealization R k hk
    (fun n : ℕ => (extremalNumber n (E571RootedPower.graph R.F R.U p) : ℝ))
        =O[atTop] (fun n : ℕ => (n : ℝ) ^ (1 + (eval m ks : ℝ))) →
    (fun n : ℕ => (extremalNumber n (E571RootedPower.graph S.F S.U p) : ℝ))
        =O[atTop] (fun n : ℕ => (n : ℝ) ^ (1 + (step k (eval m ks) : ℝ)))

/-- All seed upper bounds are the already-checked theta estimates.  Therefore
only the one-step estimate is needed to obtain all iterated upper bounds. -/
theorem power_uppers_of_steps (hstep : IteratedStepUpper) : IteratedPowerUpper := by
  intro m hm ks
  induction ks with
  | nil =>
    intro hks p hp
    have h := E571ThetaFamilySharpUpper.theta_upper_all_p m hm p
    have h' : (fun n : ℕ => (extremalNumber n (E571ThetaFamily.theta m hm p) : ℝ))
        =O[atTop] (fun n : ℕ => (n : ℝ) ^ (1 + 1/(m : ℝ))) := by
      simpa only [E571ThetaFamily.extremalNumber_thetaFin] using h
    change (fun n : ℕ => (extremalNumber n (E571ThetaFamily.theta m hm p) : ℝ))
      =O[atTop] (fun n : ℕ => (n : ℝ) ^ (1 + (eval m [] : ℝ)))
    simpa only [eval, Rat.cast_div, Rat.cast_one, Rat.cast_natCast] using h'
  | cons k ks ih =>
    intro hks p hp
    have hk : 1 ≤ k := hks k (by simp)
    have htail : ∀ j ∈ ks, 1 ≤ j := by
      intro j hj
      exact hks j (by simp [hj])
    have ht := hstep m hm ks htail k hk p hp (ih htail p hp)
    change (fun n : ℕ => (extremalNumber n
      (E571RootedPower.graph (extendRealization (built m hm ks htail) k hk).F
        (extendRealization (built m hm ks htail) k hk).U p) : ℝ))
      =O[atTop] (fun n : ℕ => (n : ℝ) ^ (1 + (step k (eval m ks) : ℝ)))
    exact ht

/-- The analytic two-apex subdivision transfer, stated as a proposition.
It remains to prove this for the construction in `UniversalSubdivision`. -/
def OrdinaryJTransfer : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (A : SimpleGraph V) (c : V → Bool)
      (d : ℕ) (x : ℚ),
    A.Connected → (∀ ⦃u v⦄, A.Adj u v → c u ≠ c v) → 0 < x → x < 1 →
    (fun n : ℕ => (extremalNumber n A : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (1 + (x : ℝ))) →
    (fun n : ℕ => (extremalNumber n (J A c d) : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (1 + (step (d+1) x : ℝ)))

/-- The ordinary transfer implies the concrete `Q` step by actual
subgraph containment, for every positive fixed power. -/
theorem steps_of_ordinaryJ (ht : OrdinaryJTransfer) : IteratedStepUpper := by
  intro m hm ks hks k hk p hp
  dsimp only
  intro hsource
  let R := built m hm ks hks
  let A := E571RootedPower.graph R.F R.U p
  let c := powerSide R.c R.U p
  have hconn : A.Connected := E571Densification.power_connected R.F R.U p R.connected hp R.root
  have hc : ∀ ⦃u v⦄, A.Adj u v → c u ≠ c v := powerSide_proper R.F R.c R.U p R.proper
  have hx := eval_bounds m hm ks hks
  have hj := ht (E571RootedPower.Vertex R.U p) A c (k-1) (eval m ks)
    hconn hc hx.1 hx.2 hsource
  have hstep : k-1+1 = k := Nat.sub_add_cancel hk
  rw [hstep] at hj
  have hmono (n : ℕ) :
      extremalNumber n (E571RootedPower.graph (Q R.F R.c R.U (k-1))
        (QNonroots R.F R.c R.U (k-1)) p) ≤ extremalNumber n (J A c (k-1)) :=
    QPower_extremal_le_JPower R.F R.c R.U (k-1) p n R.rootCover
  have hdom : (fun n : ℕ => (extremalNumber n
      (E571RootedPower.graph (Q R.F R.c R.U (k-1)) (QNonroots R.F R.c R.U (k-1)) p) : ℝ))
      =O[atTop] (fun n : ℕ => (extremalNumber n (J A c (k-1)) : ℝ)) := by
    apply Asymptotics.isBigO_of_le
    intro n
    have h : (extremalNumber n (E571RootedPower.graph (Q R.F R.c R.U (k-1))
        (QNonroots R.F R.c R.U (k-1)) p) : ℝ) ≤ extremalNumber n (J A c (k-1)) := by
      exact_mod_cast hmono n
    simpa [Real.norm_eq_abs] using h
  exact hdom.trans hj

/-- If the matching upper bound is proved for these explicit graphs, the
universal single-graph claim follows using the already-proved lower bound. -/
theorem universal_of_iterated_power_upper (hupper : IteratedPowerUpper) :
    ∀ α : ℚ, 1 ≤ α → α < 2 →
      ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
        Asymptotics.IsTheta atTop
          (fun n : ℕ => (extremalNumber n G : ℝ))
          (fun n : ℕ => (n : ℝ) ^ (α : ℝ)) := by
  intro α hα hα2
  rcases lt_or_eq_of_le hα with hαlt | hαeq
  · have hx0 : 0 < α - 1 := by linarith
    have hx1 : α - 1 < 1 := by linarith
    obtain ⟨m, ks, hm, hks, hcounts, heval⟩ := rational_exact_counts (α-1) hx0 hx1
    let R := built m hm ks hks
    have hbounds := counts_bounds m hm ks hks
    have hb : 0 < (counts m ks).2 := by omega
    have hsize : R.U.card < 2 * (counts m ks).2 := by
      rw [R.nonrootCount]
      omega
    obtain ⟨P, hP, hbound⟩ := E571UniversalOrbitLowerBridge.rpow_lower_all_large
      R.F R.U (counts m ks).2 R.balanced R.edgeCount hb hsize R.nonroot R.no_isolated R.bipartite
    have hq := counts_eval m hm ks hks
    have hr : (1 : ℝ) - ((counts m ks).1 : ℝ) / ((counts m ks).2 : ℝ) = (α - 1 : ℚ) := by
      have hh := congrArg (fun q : ℚ => (q : ℝ)) (hq.symm.trans heval)
      simpa only [Rat.cast_sub, Rat.cast_one, Rat.cast_div, Rat.cast_natCast] using hh
    have hexp : (2 : ℝ) - (R.U.card : ℝ) / ((counts m ks).2 : ℝ) = (α : ℝ) := by
      rw [R.nonrootCount]
      push_cast at hr
      linarith
    have hlower := hbound P le_rfl
    rw [hexp] at hlower
    have hu := hupper m hm ks hks P hP
    have hu' : (fun n : ℕ => (extremalNumber n (E571RootedPower.graph R.F R.U P) : ℝ)) =O[atTop]
        (fun n : ℕ => (n : ℝ) ^ (α : ℝ)) := by
      have he : (1 : ℝ) + (eval m ks : ℝ) = (α : ℝ) := by
        rw [heval]
        push_cast
        ring
      simpa only [he] using hu
    let S := E571RootedPower.graph R.F R.U P
    let q := Fintype.card (E571RootedPower.Vertex R.U P)
    let e : E571RootedPower.Vertex R.U P ≃ Fin q := Fintype.equivFin _
    let G : SimpleGraph (Fin q) := S.map e.toEmbedding
    have hbip : G.IsBipartite := (E571RootedPower.graph_bipartite R.F R.U P R.bipartite).map e.toEmbedding
    have hiso : S ≃g G := SimpleGraph.Iso.map e S
    have hext (n : ℕ) : extremalNumber n S = extremalNumber n G :=
      SimpleGraph.extremalNumber_congr rfl hiso
    change (fun n : ℕ => (extremalNumber n S : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (α : ℝ)) at hu'
    change (fun n : ℕ => (n : ℝ) ^ (α : ℝ)) =O[atTop]
      (fun n : ℕ => (extremalNumber n S : ℝ)) at hlower
    refine ⟨q, G, hbip, ?_⟩
    constructor
    · simpa only [hext] using hu'
    · simpa only [hext] using hlower
  · subst α
    exact LinearWitness.endpoint

/-- The original universal statement is a consequence of the one missing
ordinary `Q` upper-transfer lemma. -/
theorem universal_of_iterated_steps (hstep : IteratedStepUpper) :
    ∀ α : ℚ, 1 ≤ α → α < 2 →
      ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
        Asymptotics.IsTheta atTop
          (fun n : ℕ => (extremalNumber n G : ℝ))
          (fun n : ℕ => (n : ℝ) ^ (α : ℝ)) :=
  universal_of_iterated_power_upper (power_uppers_of_steps hstep)

theorem universal_of_ordinaryJ (ht : OrdinaryJTransfer) :
    ∀ α : ℚ, 1 ≤ α → α < 2 →
      ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
        Asymptotics.IsTheta atTop
          (fun n : ℕ => (extremalNumber n G : ℝ))
          (fun n : ℕ => (n : ℝ) ^ (α : ℝ)) :=
  universal_of_iterated_steps (steps_of_ordinaryJ ht)

#print axioms built
#print axioms steps_of_ordinaryJ
#print axioms universal_of_ordinaryJ
#print axioms power_uppers_of_steps
#print axioms universal_of_iterated_steps
#print axioms universal_of_iterated_power_upper

end E571UniversalSubdivisionConditional
