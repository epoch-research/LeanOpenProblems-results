import Submission.R970.SlabFamily12
import Submission.R970.F185.Consumer

/-! # The remaining column input on the original f326 tags

This header uses no marked-parent or first-stop theorem. `sites` is the literal
zero-based annular lane with both CRT representatives of the same signed `-a`.
`OnFamily` asks only for certificates and caps on the retained boxes, with the
loss measured in reciprocal mass of the discarded *natural products*.
-/
namespace Erdos970.Joint12
open Filter Finset Real MarkedBox12 Slab12 F185
noncomputable section

/-- All terminals and all ordered words, with no axis restriction. -/
abbrev box (B : Config) (T : Tag) : Box ℕ (List ℕ) :=
  ⟨T.m, B.terms T, grid B.η T.axes, id, List.prod⟩

abbrev shift (z : ℤ) (d : ℕ) := (z : ZMod d).val

/-- Physical column observable. This is definitionally both the f375 markedSites
(at start 0) and p3's laneAnnularAt (as checked in the joint client). -/
def sites (a : ℤ) (H : ℕ) (Q : ℝ) (d : ℕ) : Finset ℕ :=
  let primes (x : ℝ) := ⌊x⌋₊.primesLE
  let F := primes ((2*Q)^(1/3 : ℝ))
  let E := primes (Q^(2/5 : ℝ)) \ primes (Q^(3/8 : ℝ))
  ((Ico 0 (0+H)).filter (fun n => n ≡ shift (-a) d [MOD d])).filter
    (fun n => (∀ p ∈ F, ¬ n ≡ shift (-a) p [MOD p]) ∧ ∃ p ∈ E, n ≡ shift (-a) p [MOD p])

/-- A genuine clean subfamily of this one family. `Cert` carries data (including
`off` and `exc`), so its existence is `Nonempty`, not a Prop-valued flag. -/
def OnFamily (K : Rates) (H : ℕ) (Q : ℝ) (a : ℤ) (B : Config) (S : Finset (List ℕ)) : Prop :=
  ∃ J ⊆ B.tags S,
    harmonic (((B.tags S) \ J).biUnion B.parents) ≤ (1/4 : ℝ) * harmonic (B.family S) ∧
    ∀ T ∈ J, Nonempty ((box B T).Cert K (Q/log Q) (siteCount (sites a H Q))) ∧
      (box B T).Capped K (Q/log Q) (siteCount (sites a H Q))

/-- The single positive coefficient of the *unconditional* phase-blind supply.
The physical estimate need not hold uniformly as this coefficient tends to zero. -/
def familyCoeff : ℝ := Classical.choose familySupplyFor

theorem familyCoeff_pos : 0 < familyCoeff := (Classical.choose_spec familySupplyFor).1

/-- Real `Dims` and `Certified` at the literal positive floor needed in this problem. -/
abbrev HasWords (B : Config) (H : ℕ) (Q : ℝ) :=
  ∃ S : Finset (List ℕ), B.Certified S (Q^(0.8 : ℝ)) (familyCoeff*log Q/(log H)^2)

/-- Light producer-facing proposition. Only one *supplied* `S` per dyad needs
pay; no uniformity in the label, the pre-deletion mass floor, or arbitrary
certified families is imposed. `h.choose` makes this choice before `a`.
The `H` threshold is after `A,s,Cg` and before `j,B,a`.
-/
def ColumnPayoff : Prop :=
  ∃ K : Rates, ∃ᶠ A : ℝ in atTop, ∃ s : ℕ, Odd s ∧ ∃ Cg > (0 : ℝ),
    ∀ᶠ H : ℕ in atTop, ∀ j : ℕ, let Q := (2 : ℝ)^j
      (log H)^A ≤ Q → Q ≤ (log H)^(2*A) →
      ∀ B : Config, Dims B s H Cg Q → ∀ h : HasWords B H Q,
        ∀ a : ℤ, OnFamily K H Q a B h.choose

/-- Introduction rule if the producer works for any actual certified input
of these dimensions and this mass floor (e.g. the f598/dirty-tag API). -/
theorem columnPayoff_of_forall (pay :
    ∃ K : Rates, ∃ᶠ A : ℝ in atTop, ∃ s : ℕ, Odd s ∧ ∃ Cg > (0 : ℝ),
      ∀ᶠ H : ℕ in atTop, ∀ j : ℕ, let Q := (2 : ℝ)^j
        (log H)^A ≤ Q → Q ≤ (log H)^(2*A) →
        ∀ B : Config, Dims B s H Cg Q → ∀ S : Finset (List ℕ),
          B.Certified S (Q^(0.8 : ℝ)) (familyCoeff*log Q/(log H)^2) →
          ∀ a : ℤ, OnFamily K H Q a B S) : ColumnPayoff := by
  obtain ⟨K, many⟩ := pay
  refine ⟨K, many.mono ?_⟩
  rintro A ⟨s, hs, Cg, hg, allH⟩
  refine ⟨s, hs, Cg, hg, allH.mono ?_⟩
  intro H run j Q lo hi B dim h
  exact run j lo hi B dim h.choose h.choose_spec

end
end Erdos970.Joint12
