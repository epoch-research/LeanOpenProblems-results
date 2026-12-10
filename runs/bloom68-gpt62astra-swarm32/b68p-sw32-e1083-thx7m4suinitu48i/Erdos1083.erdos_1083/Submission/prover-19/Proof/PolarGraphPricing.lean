import Submission.Proof.PolarGraphPass
import Submission.Proof.PolarRounded

/-!
# Pricing actual leaves of two polar graph cuts

`RawBounds` is the geometric input for one pass: finite edge and source balance,
per-target distinct **realized** codes, and strict fanout. A `Plan` supplies these
bounds on a first pass and its actual reversed cells. With balance factor two,
pruning at `16 * C * opposite / D^codim` costs at most one eighth of the edge
population per pass. `Plan.coverage` keeps both walls explicitly on the right.

`eventually_priced` chooses scales *before* the graphs. Its leaves are exactly
`keptLeaves`; the lists and edges are finsets, not existential majorants. Neither
wall mass nor the nonemptiness of populations or of retained fibers is assumed.
-/

namespace Polar24.Graph

set_option autoImplicit false
open Finset Filter
open scoped Classical
noncomputable section

universe u v w z t
variable {A : Type u} {B : Type v} {L : Type w} {S : Type z} {T : Type t}

/-- The four finite estimates required of a cut. The degree and fanout are
integral; the crossing constant need not be. -/
structure RawBounds (P : Pass A B L S) (D d codim : ℕ) (C : ℝ) : Prop where
  edge_le : ∀ i ∈ P.U, ((edgeSet P i).card : ℝ) ≤ 2 * P.E.card / (D : ℝ)^d
  source_le : ∀ i ∈ P.U, ((sourceSet P i).card : ℝ) ≤ 2 * P.X.card / (D : ℝ)^d
  codes_le : ∀ y ∈ P.Y, ((realizedCodes P y).card : ℝ) ≤ C * (D : ℝ)^(d-codim)
  fanout_le : P.U.card ≤ D^d

namespace RawBounds
variable {P : Pass A B L S} {D d codim : ℕ} {C : ℝ}

/-- Adapter for cuts whose balance estimates are products of natural numbers. -/
theorem of_mul (hD : 0 < D)
    (he : ∀ i ∈ P.U, D^d * (edgeSet P i).card ≤ 2 * P.E.card)
    (hx : ∀ i ∈ P.U, D^d * (sourceSet P i).card ≤ 2 * P.X.card)
    (hc : ∀ y ∈ P.Y, ((realizedCodes P y).card : ℝ) ≤ C * (D : ℝ)^(d-codim))
    (hf : P.U.card ≤ D^d) : RawBounds P D d codim C := by
  have hd : 0 < (D : ℝ)^d := pow_pos (by exact_mod_cast hD) _
  refine ⟨?_, ?_, hc, hf⟩
  · intro i hi
    apply (le_div_iff₀ hd).mpr
    rw [mul_comm]
    exact_mod_cast he i hi
  · intro i hi
    apply (le_div_iff₀ hd).mpr
    rw [mul_comm]
    exact_mod_cast hx i hi

/-- The crossing **sum** follows by counting the actual realized codes. -/
theorem toCut (Z : RawBounds P D d codim C) :
    (cutData P).Bounds (2 * P.E.card / (D : ℝ)^d) (2 * P.X.card / (D : ℝ)^d)
      (C * (D : ℝ)^(d-codim) * P.Y.card) :=
  cutData_bounds P Z.edge_le Z.source_le Z.codes_le

end RawBounds

/-- The geometric choices for the second passes. Each second graph uses the
original labels of precisely one fiber of `P`; no identification proofs needed. -/
structure TwoGeometry (P : Pass A B L S) (T : Type t) where
  code : S → B → Option T
  strict : S → Finset T
  complete : ∀ i, ∀ y ∈ crossSet P i, ∀ {t}, code i y = some t → t ∈ strict i

variable {P : Pass A B L S}

/-- Loss parameter 8, edge balance 2. Ties are retained. -/
def pruneThreshold (D codim : ℕ) (C : ℝ) (n : ℕ) : ℝ := 16 * C * n / (D : ℝ)^codim

/-- First cells whose crossing populations pass the test. -/
def firstKept (P : Pass A B L S) (D cx : ℕ) (Cx : ℝ) : Finset S :=
  (cutData P).light (pruneThreshold D cx Cx P.Y.card)

@[simp] theorem mem_firstKept {D cx : ℕ} {Cx : ℝ} {i : S} :
    i ∈ firstKept P D cx Cx ↔ i ∈ P.U ∧ ((crossSet P i).card : ℝ) ≤ pruneThreshold D cx Cx P.Y.card :=
  (cutData P).mem_light

namespace TwoGeometry
variable (G : TwoGeometry P T)

/-- The actual reversed subgraph, not just a numerical cut with the same sizes. -/
def second (i : S) : Pass B A L T := reverseCell P i (G.code i) (G.strict i) (G.complete i)

/-- Retained strict-strict leaves. Use the *local* original-source population as
the opposite population of each reversed pass. -/
def leaves (D₁ D₂ cx cy : ℕ) (Cx Cy : ℝ) : Finset (Σ _ : S, T) :=
  keptLeaves (cutData P) (fun i => cutData (G.second i))
    (pruneThreshold D₁ cx Cx P.Y.card) (fun i => pruneThreshold D₂ cy Cy (sourceSet P i).card)

/-- Original-X list, the second crossing list. -/
def Xlist (p : Σ _ : S, T) : Finset A := crossSet (G.second p.1) p.2
/-- Original-Y list, the second source list. -/
def Ylist (p : Σ _ : S, T) : Finset B := sourceSet (G.second p.1) p.2
/-- The finite set of original edge labels, with no reindexing. -/
def Elist (p : Σ _ : S, T) : Finset L := edgeSet (G.second p.1) p.2

/-- Read a retained index: a retained first cell, an index in the
second strict list (which may contain empty cells), and its crossing test. -/
theorem mem_leaves {D₁ D₂ cx cy : ℕ} {Cx Cy : ℝ} {p : Σ _ : S, T} :
    p ∈ G.leaves D₁ D₂ cx cy Cx Cy ↔ p.1 ∈ firstKept P D₁ cx Cx ∧ p.2 ∈ G.strict p.1 ∧
      ((G.Xlist p).card : ℝ) ≤ pruneThreshold D₂ cy Cy (sourceSet P p.1).card :=
  mem_sigma.trans (and_congr_right fun _ => (cutData (G.second p.1)).mem_light)

/-- All three actual inclusions, including the original edge-label inclusion. -/
theorem subsets (p : Σ _ : S, T) : G.Elist p ⊆ P.E ∧ G.Xlist p ⊆ P.X ∧ G.Ylist p ⊆ P.Y :=
  leaf_subsets P p.1 (G.code p.1) (G.strict p.1) (G.complete p.1) p.2

/-- Open a retained edge in the original orientation. -/
theorem openEdge {p : Σ _ : S, T} {e : L} (he : e ∈ G.Elist p) :
    e ∈ P.E ∧ P.src e ∈ G.Xlist p ∧ P.dst e ∈ G.Ylist p :=
  openLeaf P p.1 (G.code p.1) (G.strict p.1) (G.complete p.1) he

end TwoGeometry

/-- At fixed degrees, the raw estimates are needed on exactly the supplied
first graph and its reversed strict cells. No wall estimate is a field. -/
structure Plan (G : TwoGeometry P T) (D₁ D₂ h j cx cy : ℕ) (Cx Cy : ℝ) : Prop where
  firstBounds : RawBounds P D₁ h cx Cx
  secondBounds : ∀ i ∈ P.U, RawBounds (G.second i) D₂ j cy Cy

namespace Plan
variable {G : TwoGeometry P T} {D₁ D₂ h j cx cy : ℕ} {Cx Cy : ℝ}
    (Z : Plan G D₁ D₂ h j cx cy Cx Cy)
include Z

/-- Integral fanout bound on the actual retained sigma-index list. -/
theorem leaves_card_le : (G.leaves D₁ D₂ cx cy Cx Cy).card ≤ D₁^h * D₂^j :=
  keptLeaves_card_le (cutData P) (fun i => cutData (G.second i)) _ _ Z.firstBounds.fanout_le
    (fun i hi => (Z.secondBounds i ((cutData P).mem_light.mp hi).1).fanout_le)

/-- Both discarded edge charges are at most one eighth of the original edge
population. The two coordinate constants cross: original X pays `32*Cy`. -/
theorem budget (hD₁ : 1 ≤ D₁) (hD₂ : 1 ≤ D₂) (hcx : cx ≤ h) (hcy : cy ≤ j)
    (hCx : 0 ≤ Cx) (hCy : 0 ≤ Cy) :
    TwoPassBudget (cutData P) (fun i => cutData (G.second i))
      (pruneThreshold D₁ cx Cx P.Y.card) (fun i => pruneThreshold D₂ cy Cy (sourceSet P i).card)
      P.E.card 8 8 (4 * P.E.card / ((D₁ : ℝ)^h * (D₂ : ℝ)^j))
      (32 * Cy * P.X.card / ((D₁ : ℝ)^h * (D₂ : ℝ)^cy))
      (32 * Cx * P.Y.card / ((D₁ : ℝ)^cx * (D₂ : ℝ)^j)) := by
  have hd₁ : 1 ≤ (D₁ : ℝ) := by exact_mod_cast hD₁
  have hd₂ : 1 ≤ (D₂ : ℝ) := by exact_mod_cast hD₂
  let F := CutFactors.powers D₁ h cx 2 2 Cx hd₁ (by norm_num) (by norm_num) hCx
  let F' := CutFactors.powers D₂ j cy 2 2 Cy hd₂ (by norm_num) (by norm_num) hCy
  have hb := twoPass_budget (cutData P) (fun i => cutData (G.second i)) F F'
    (M := (P.E.card : ℝ)) (x := (P.X.card : ℝ)) (y := (P.Y.card : ℝ)) (K₁ := 8) (K₂ := 8)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by norm_num) (by norm_num) (strictMass_le_card P)
    (by simpa only [F, CutFactors.powers, degree_ratio hd₁ (.inl hcx)] using Z.firstBounds.toCut)
    (fun i hi => by
      simpa only [F', CutFactors.powers, degree_ratio hd₂ (.inl hcy), cutData_edge,
        cutData_source, cutData_crossing, TwoGeometry.second, reverseCell] using
        (Z.secondBounds i ((cutData P).mem_light.mp hi).1).toCut)
  simpa only [F, F', CutFactors.powers, CutFactors.threshold, pruneThreshold, cutData_source,
    show (8 : ℝ)*2 = 16 by norm_num, show (16 : ℝ)*Cy*2 = 32*Cy by ring,
    show (2 : ℝ)*2 = 4 by norm_num, show (2 : ℝ)*8 = 16 by norm_num,
    show (16 : ℝ)*2 = 32 by norm_num] using hb

/-- Three quarters of the edges are covered by the two actual wall terms and
the actual retained leaves. Second walls are charged only at first-light cells. -/
theorem coverage (hD₁ : 1 ≤ D₁) (hD₂ : 1 ≤ D₂) (hcx : cx ≤ h) (hcy : cy ≤ j)
    (hCx : 0 ≤ Cx) (hCy : 0 ≤ Cy) :
    (3/4 : ℝ) * P.E.card ≤ ((wallSet P).card : ℝ) +
      (∑ i ∈ firstKept P D₁ cx Cx, ((wallSet (G.second i)).card : ℝ)) +
      ∑ p ∈ G.leaves D₁ D₂ cx cy Cx Cy, ((G.Elist p).card : ℝ) := by
  let t₁ := pruneThreshold D₁ cx Cx P.Y.card
  let t₂ := fun i => pruneThreshold D₂ cy Cy (sourceSet P i).card
  let Q := fun i => cutData (G.second i)
  have hm := twoPass_mass_split (cutData P) Q P.E.card t₁ t₂
  have wall₂ (i : S) : (cutData P).edge i - (Q i).strictMass = (wallSet (G.second i)).card :=
    card_sub_strictMass (G.second i)
  simp only [wall₂, card_sub_strictMass] at hm
  have hl := (Z.budget hD₁ hD₂ hcx hcy hCx hCy).total_loss_le
  change (cutData P).loss t₁ + secondLoss (cutData P) Q t₁ t₂ ≤ _ at hl
  change ((wallSet P).card : ℝ) + (cutData P).loss t₁ +
    (∑ i ∈ firstKept P D₁ cx Cx, ((wallSet (G.second i)).card : ℝ)) +
    secondLoss (cutData P) Q t₁ t₂ +
    (∑ p ∈ G.leaves D₁ D₂ cx cy Cx Cy, ((G.Elist p).card : ℝ)) = _ at hm
  linarith only [hm, hl]

end Plan

/-- The single envelope used for fanout and both populations; no log loss. -/
def pricingEnvelope (Cx Cy : ℝ) : ℝ := max (32 * Cx) (32 * Cy)

/-- The recurrence price, using *natural* subtraction in the critical exponent. -/
def graphPrice (a b : ℕ) (ε : ℝ) (R : ℕ) : ℝ := (R : ℝ)^(((a+b-1 : ℕ) : ℝ) + ε)

/-- Fixed-degree inputs to rounded pricing, in the original orientation. -/
theorem Plan.envelope_bounds {G : TwoGeometry P T} {D₁ D₂ h j cx cy : ℕ} {Cx Cy : ℝ}
    (Z : Plan G D₁ D₂ h j cx cy Cx Cy) (hD₁ : 1 ≤ D₁) (hD₂ : 1 ≤ D₂)
    (hcx : cx ≤ h) (hcy : cy ≤ j) (hCx : 1 ≤ Cx) (hCy : 1 ≤ Cy) :
    ((G.leaves D₁ D₂ cx cy Cx Cy).card : ℝ) ≤ pricingEnvelope Cx Cy * ((D₁ : ℝ)^h * (D₂ : ℝ)^j) ∧
    (∀ p ∈ G.leaves D₁ D₂ cx cy Cx Cy, ((G.Xlist p).card : ℝ) ≤
      pricingEnvelope Cx Cy * P.X.card / ((D₁ : ℝ)^h * (D₂ : ℝ)^cy)) ∧
    (∀ p ∈ G.leaves D₁ D₂ cx cy Cx Cy, ((G.Ylist p).card : ℝ) ≤
      pricingEnvelope Cx Cy * P.Y.card / ((D₁ : ℝ)^cx * (D₂ : ℝ)^j)) := by
  have hleft : 32*Cx ≤ pricingEnvelope Cx Cy := le_max_left ..
  have hright : 32*Cy ≤ pricingEnvelope Cx Cy := le_max_right ..
  have henv : 1 ≤ pricingEnvelope Cx Cy := (show 1 ≤ 32*Cx by linarith).trans hleft
  have hf : ((G.leaves D₁ D₂ cx cy Cx Cy).card : ℝ) ≤ (D₁ : ℝ)^h * (D₂ : ℝ)^j := by
    exact_mod_cast Z.leaves_card_le
  have hb := Z.budget hD₁ hD₂ hcx hcy (zero_le_one.trans hCx) (zero_le_one.trans hCy)
  refine ⟨hf.trans (le_mul_of_one_le_left (by positivity) henv), ?_, ?_⟩
  · intro p hp
    exact ((hb.leaf_bounds p hp).2.1).trans <| div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hright (Nat.cast_nonneg _)) (by positivity)
  · intro p hp
    exact ((hb.leaf_bounds p hp).2.2).trans <| div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hleft (Nat.cast_nonneg _)) (by positivity)

/-- Pricing certificate for the actual retained leaves, with one common integer
radius. The radius bounds hold even if there are no surviving leaves. -/
structure Priced (G : TwoGeometry P T) (D₁ D₂ cx cy : ℕ) (Cx Cy : ℝ)
    (a b R kid H : ℕ) (ε η : ℝ) : Prop where
  pos : 1 ≤ kid
  smaller : 2 * kid ≤ R
  comparable : R ≤ H * kid
  red : ∀ p ∈ G.leaves D₁ D₂ cx cy Cx Cy, (G.Xlist p).card ≤ kid^a
  blue : ∀ p ∈ G.leaves D₁ D₂ cx cy Cx Cy, (G.Ylist p).card ≤ kid^b
  weight : (∑ _p ∈ G.leaves D₁ D₂ cx cy Cx Cy, graphPrice a b ε kid) ≤ η * graphPrice a b ε R
  coverage : (3/4 : ℝ) * P.E.card ≤ ((wallSet P).card : ℝ) +
    (∑ i ∈ firstKept P D₁ cx Cx, ((wallSet (G.second i)).card : ℝ)) +
    ∑ p ∈ G.leaves D₁ D₂ cx cy Cx Cy, ((G.Elist p).card : ℝ)

/-- Every sufficiently large dyadic base admits a cutoff and comparison factor
uniform in the graph, geometry, and parent radius. The input hypotheses are
only the two lists of raw finite bounds in `Plan` and the two parent sizes. -/
theorem eventually_priced {a b h j cx cy : ℕ} (s : Schedule a b h j cx cy)
    (ha : 0 < a) (hb : 0 < b) (hcx : cx ≤ h) (hcy : cy ≤ j)
    {Cx Cy ε η : ℝ} (hCx : 1 ≤ Cx) (hCy : 1 ≤ Cy) (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ k : ℕ in atTop,
      let D₁ : ℕ := (2^k)^s.u
      let D₂ : ℕ := (2^k)^s.v
      ∃ R₀ H : ℕ, 1 ≤ R₀ ∧ 1 ≤ H ∧ ∀ R ≥ R₀,
        let kid := childRadius (cRat (pricingEnvelope Cx Cy) 0 s.L k) R
        ∀ {A : Type u} {B : Type v} {L : Type w} {S : Type z} {T : Type t} {P : Pass A B L S}
          (G : TwoGeometry P T), Plan G D₁ D₂ h j cx cy Cx Cy → P.X.card ≤ R^a → P.Y.card ≤ R^b →
          Priced G D₁ D₂ cx cy Cx Cy a b R kid H ε η := by
  let K := pricingEnvelope Cx Cy
  filter_upwards [Schedule.eventually_rounded.{max z t} s ha hb K 0 hε hη] with k hk
  obtain ⟨R₀, H, h₀, hH, atRadius⟩ := hk
  refine ⟨R₀, H, h₀, hH, ?_⟩
  intro R hR kid A B L S T P G Z hx hy
  let D₁ : ℕ := (2^k)^s.u
  let D₂ : ℕ := (2^k)^s.v
  have hd₁ : 1 ≤ D₁ := Nat.one_le_pow _ _ Nat.one_le_two_pow
  have hd₂ : 1 ≤ D₂ := Nat.one_le_pow _ _ Nat.one_le_two_pow
  obtain ⟨hpos, hsmall, hcomp, hround⟩ := atRadius R hR
  obtain ⟨hf, hX, hY⟩ := Z.envelope_bounds hd₁ hd₂ hcx hcy hCx hCy
  have hx' : (P.X.card : ℝ) ≤ (R : ℝ)^a := by exact_mod_cast hx
  have hy' : (P.Y.card : ℝ) ≤ (R : ℝ)^b := by exact_mod_cast hy
  obtain ⟨hcaps, hsum⟩ := hround hx' hy' (G.leaves D₁ D₂ cx cy Cx Cy)
    (fun p => ((G.Xlist p).card : ℝ)) (fun p => ((G.Ylist p).card : ℝ))
    (by simpa only [K, D₁, D₂, pow_zero, mul_one, Nat.cast_pow] using hf)
    (by simpa only [K, D₁, D₂, pow_zero, mul_one, Nat.cast_pow] using hX)
    (by simpa only [K, D₁, D₂, pow_zero, mul_one, Nat.cast_pow] using hY)
  exact ⟨hpos, hsmall, hcomp, fun p hp => by exact_mod_cast (hcaps p hp).red,
    fun p hp => by exact_mod_cast (hcaps p hp).blue, hsum,
    Z.coverage hd₁ hd₂ hcx hcy (zero_le_one.trans hCx) (zero_le_one.trans hCy)⟩

end
end Polar24.Graph
