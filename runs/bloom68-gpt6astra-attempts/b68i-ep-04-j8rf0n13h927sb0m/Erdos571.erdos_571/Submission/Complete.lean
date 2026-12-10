import Submission.RootedConstruction
import Submission.Asymptotics
import Submission.RationalClosure

/-!
# Conditional arithmetic and asymptotic assembly for Erdős problem 571

The two extremal inputs are exposed as propositions `UpperTransfer` and
`RootedLower`. No assertion of either input is made here. All the rational
closure, rooted-family certification, and asymptotic assembly are proved below.
-/

open Filter SimpleGraph Asymptotics

namespace Erdos571Proof

set_option linter.unusedVariables false in
/-- The upper transfer input, including connectedness and the existence of an edge. -/
def UpperTransfer : Prop :=
  ∀ (V : Type) [Fintype V] (J : SimpleGraph V) (c : J.Coloring (Fin 2))
    (hconn : J.Connected) (hedge : ∃ v w, J.Adj v w)
    (x : ℝ), 0 ≤ x → x < 1 → UpperBound J (1 + x) →
    ∀ m : ℕ, 1 ≤ m → UpperBound (Bm J c m) (1 + 1 / ((m : ℝ) + 1 - x))

set_option linter.unusedVariables false in
/-- The rooted lower input is needed for just one positive ordinary rooted power. -/
def RootedLower : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (c : G.Coloring (Fin 2))
    (R : Finset V) (hconn : G.Connected) (hR : R.Nonempty)
    (hI : G.IsIndepSet (R : Set V)) (hbal : RootBalanced G R)
    (ha : 0 < Fintype.card V - R.card)
    (hba : Fintype.card V - R.card ≤ G.edgeSet.ncard),
    ∃ p : ℕ, 0 < p ∧ LowerBound (rootedPower G R p)
      (2 - ((Fintype.card V - R.card : ℕ) : ℝ) / (G.edgeSet.ncard : ℝ))

set_option linter.unusedVariables false in
/-- A certified rooted family retains upper bounds for *every* positive power.
Only the density ratio is recorded; the counts need not be coprime. -/
def RootedCertificate (β : ℝ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (c : G.Coloring (Fin 2))
    (R : Finset V),
    G.Connected ∧ R.Nonempty ∧ G.IsIndepSet (R : Set V) ∧ RootBalanced G R ∧
    0 < Fintype.card V - R.card ∧ Fintype.card V - R.card ≤ G.edgeSet.ncard ∧
    β = 1 - ((Fintype.card V - R.card : ℕ) : ℝ) / (G.edgeSet.ncard : ℝ) ∧
    ∀ p : ℕ, 0 < p → UpperBound (rootedPower G R p) (1 + β)

private abbrev seedGraph : SimpleGraph (Fin 2) := ⊤
private def seedRoots : Finset (Fin 2) := {0}

private def seedColoring : seedGraph.Coloring (Fin 2) :=
  Coloring.mk id (by intro v w h; exact h)

private theorem seed_edgeCount : seedGraph.edgeSet.ncard = 1 := by
  rw [← Set.fintypeCard_eq_ncard, ← edgeFinset_card]
  rw [card_edgeFinset_top_eq_card_choose_two]
  decide

private theorem seed_nonrootCount : Fintype.card (Fin 2) - seedRoots.card = 1 := by
  simp [seedRoots]

private theorem seed_balanced : RootBalanced seedGraph seedRoots := by
  classical
  intro s hs
  have hsub : s ⊆ ({1} : Finset (Fin 2)) := by
    intro v hv
    have hv0 : v ≠ 0 := by
      intro heq
      subst v
      exact Finset.disjoint_left.mp hs hv (by simp [seedRoots])
    fin_cases v <;> simp_all
  rcases Finset.subset_singleton_iff.mp hsub with rfl | rfl
  · simp [incidentEdges]
  · rw [seed_nonrootCount, seed_edgeCount]
    have he : incidentEdges seedGraph {1} = seedGraph.edgeFinset := by
      ext e
      refine Sym2.inductionOn e ?_
      intro v w
      fin_cases v <;> fin_cases w <;> simp [incidentEdges]
    rw [he, edgeFinset_card, Set.fintypeCard_eq_ncard, seed_edgeCount]
    simp

/-- Every power of the one-rooted edge is contained in the corresponding star. -/
private theorem seed_power_isContained (p : ℕ) :
    rootedPower seedGraph seedRoots p ⊑ completeBipartiteGraph (Fin 1) (Fin p) := by
  classical
  let f : PowerVertex seedRoots p → Fin 1 ⊕ Fin p
    | Sum.inl _ => Sum.inl 0
    | Sum.inr (i, _) => Sum.inr i
  refine ⟨{ toHom := { toFun := f, map_rel' := ?_ }, injective' := ?_ }⟩
  · rintro _ _ ⟨i, x, y, rfl, rfl, hxy⟩
    fin_cases x <;> fin_cases y <;>
      simp_all [seedGraph, seedRoots, powerCopy, f, completeBipartiteGraph]
  · rintro (x | ⟨i, x⟩) (y | ⟨j, y⟩) h
    · have hx : x.val = 0 := by simpa [seedRoots] using x.property
      have hy : y.val = 0 := by simpa [seedRoots] using y.property
      exact congrArg Sum.inl (Subtype.ext (hx.trans hy.symm))
    · cases h
    · cases h
    · have hij : i = j := Sum.inr.inj h
      have hx : x.val = 1 := by
        have hn : x.val ≠ 0 := by simpa [seedRoots] using x.property
        omega
      have hy : y.val = 1 := by
        have hn : y.val ≠ 0 := by simpa [seedRoots] using y.property
        omega
      exact congrArg Sum.inr (Prod.ext hij (Subtype.ext (hx.trans hy.symm)))

private theorem seed_certificate : RootedCertificate 0 := by
  classical
  refine ⟨Fin 2, inferInstance, seedGraph, seedColoring, seedRoots,
    connected_top, ?_, ?_, seed_balanced, ?_, ?_, ?_, ?_⟩
  · simp [seedRoots]
  · intro u hu v hv hne
    have hu0 : u = 0 := by simpa [seedRoots] using hu
    have hv0 : v = 0 := by simpa [seedRoots] using hv
    exact False.elim (hne (hu0.trans hv0.symm))
  · rw [seed_nonrootCount]; omega
  · rw [seed_nonrootCount, seed_edgeCount]
  · rw [seed_nonrootCount, seed_edgeCount]; norm_num
  · intro p _
    simpa only [add_zero] using
      UpperBound.of_isContained (seed_power_isContained p) (star_upperBound p)

/-- Certification passes through the rooted two-anchor construction. -/
theorem RootedCertificate.step (hu : UpperTransfer) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hcert : RootedCertificate β)
    (m : ℕ) (hm : 1 ≤ m) : RootedCertificate (1 / ((m : ℝ) + 1 - β)) := by
  classical
  obtain ⟨V, inst, G, c, R, hconn, hR, hI, hbal, ha, hba, hβ, hupper⟩ := hcert
  obtain ⟨hconn', _hbip', hR', hI', hbal', ha', hba'⟩ :=
    Am_rooted_closure (c := c) hconn hR hI hbal ha m
  refine ⟨AmVertex G c R m, inferInstance, Am G c R m, AmColoring G c R m,
    AmRoots G c R m, hconn', hR', hI', hbal', ha', hba', ?_, ?_⟩
  · rw [hβ, Am_nonrootCount, Am_edgeCount G c R hm]
    push_cast [Nat.cast_sub hm]
    apply density_transform
    · exact_mod_cast ha
    · exact_mod_cast lt_of_lt_of_le ha hba
  · intro p hp
    have hedge : ∃ v w, G.Adj v w := by
      apply ne_bot_iff_exists_adj.mp
      intro hbot
      rw [hbot, edgeSet_bot, Set.ncard_empty] at hba
      omega
    obtain ⟨v, w, hvw⟩ := hedge
    have hpedge : ∃ v w, (rootedPower G R p).Adj v w :=
      ⟨powerCopy R ⟨0, hp⟩ v, powerCopy R ⟨0, hp⟩ w,
        ⟨⟨0, hp⟩, v, w, rfl, rfl, hvw⟩⟩
    exact UpperBound.of_isContained (Am_power_isContained (c := c) hI hp m)
      (hu _ (rootedPower G R p) (rootedPowerColoring c R p)
        (rootedPower_connected hconn hR hp) hpedge β hβ0 hβ1 (hupper p hp) m hm)

/-- Every rational increment in `[0,1)` has a finite, connected, balanced rooted
bipartite certificate, including upper bounds for all its positive powers. -/
theorem rational_rooted_certificate (hu : UpperTransfer) (β : ℚ)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) : RootedCertificate (β : ℝ) := by
  apply rational_closure RootedCertificate seed_certificate
    (fun x hx0 hx1 hx m hm => hx.step hu hx0 hx1 m hm) β hβ0 hβ1

/-- Complete arithmetic and asymptotic assembly, conditional only on the two
stated extremal inputs. This does not assert either of those inputs. -/
theorem erdos571_of_inputs (hu : UpperTransfer) (hl : RootedLower) :
    ∀ α : ℚ, 1 ≤ α → α < 2 →
      ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
        IsTheta atTop (fun n : ℕ => (extremalNumber n G : ℝ))
          (fun n : ℕ => (n : ℝ) ^ (α : ℝ)) := by
  intro α hα1 hα2
  by_cases hα : α = 1
  · subst α
    exact exponent_one_witness
  let β : ℚ := α - 1
  have hβ0 : 0 ≤ β := by dsimp [β]; linarith
  have hβ1 : β < 1 := by dsimp [β]; linarith
  have hαeq : 1 + (β : ℝ) = (α : ℝ) := by
    dsimp [β]
    push_cast
    ring
  obtain ⟨V, inst, G, c, R, hconn, hR, hI, hbal, ha, hba, hβ, hupper⟩ :=
    rational_rooted_certificate hu β hβ0 hβ1
  obtain ⟨p, hp, hlower⟩ := hl V G c R hconn hR hI hbal ha hba
  have hexp : 2 - ((Fintype.card V - R.card : ℕ) : ℝ) /
      (G.edgeSet.ncard : ℝ) = (α : ℝ) := by
    rw [← hαeq, hβ]
    ring
  have hu' : UpperBound (rootedPower G R p) (α : ℝ) := by
    simpa only [hαeq] using hupper p hp
  have hl' : LowerBound (rootedPower G R p) (α : ℝ) := by
    simpa only [hexp] using hlower
  exact finite_theta_witness (rootedPower_isBipartite ⟨c⟩ R p)
    (bounds_isTheta hu' hl')

end Erdos571Proof
