import Submission.UnitFrontierPrefix
import Submission.ReservoirSelection

/-!
# Arbitrarily named ports and root relabeling

The Option-indexed API loses no generality: this module constructs the root
view around any port `p : R`, proves equivalence of the full physical packing
predicates, and exposes a unit-consumption inequality without requiring the
caller to reindex the input. Empty nonroot types remain supported.
-/

noncomputable section
open scoped Classical
attribute [local instance 2000] Erdos571.BlockEntropy.Source.withoutFintype
attribute [local instance 2000] Erdos571.BlockEntropy.Source.assignmentFintype
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace Erdos571.UnitFrontier
open SimpleGraph StationaryTree TreeCut RootedPacking

variable {R R' N W V : Type*}

/-- Root relabeling leaves every nonroot role untouched. -/
def rootRelabel (F : SimpleGraph (R ⊕ N)) (e : R' ≃ R) : SimpleGraph (R' ⊕ N) :=
  F.comap (Equiv.sumCongr e (Equiv.refl N))

def rootRelabelIso (F : SimpleGraph (R ⊕ N)) (e : R' ≃ R) : rootRelabel F e ≃g F where
  toEquiv := Equiv.sumCongr e (Equiv.refl N)
  map_rel_iff' := Iff.rfl

/-- Physical nonroot sets, not just their cardinalities, are preserved. -/
theorem ample_rootRelabel (F : SimpleGraph (R ⊕ N)) (e : R' ≃ R)
    (G : SimpleGraph V) (w : R → V) (q : ℕ) :
    Ample (rootRelabel F e) G (w ∘ e) q ↔ Ample F G w q := by
  constructor
  · intro h
    apply Reservoir.ample_project (rootRelabelIso F e).symm.toCopy e.symm id
      (fun _ => rfl) (fun _ => rfl) (fun r => by simp) h
  · intro h
    exact Reservoir.ample_project (rootRelabelIso F e).toCopy e id
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) h

theorem tail_rootRelabel [Fintype W] [Fintype V]
    (F : SimpleGraph (R ⊕ N)) (e : R' ≃ R)
    (S : SimpleGraph W) (out : R → W) (G : SimpleGraph V) [DecidableRel G.Adj]
    (side : V → Bool) (σ : W → Bool) (q : ℕ) :
    tail (rootRelabel F e) S (out ∘ e) G side σ q = tail F S out G side σ q := by
  apply orientedProb_congr
  intro φ
  exact and_congr Iff.rfl (ample_rootRelabel F e G (φ ∘ out) q)

abbrev portView (F : SimpleGraph (R ⊕ N)) (p : R) := rootRelabel F (Equiv.optionSubtypeNe p)
abbrev portOutput (out : R → W) (p : R) := out ∘ Equiv.optionSubtypeNe p

/-- Convert only the names of the roots; the actual source is unchanged. -/
def leafAt {S : SimpleGraph W} {out : R → W} (p : R)
    (ho : Function.Injective out) (h : W) (hl : Leaf S (out p) h)
    (ha : ∀ r, h ≠ out r) : LeafSource S (portOutput out p) where
  injective := ho.comp (Equiv.optionSubtypeNe p).injective
  anchor := h
  leaf := hl
  avoids r := ha (Equiv.optionSubtypeNe p r)

/-- Literal consumed pattern for an arbitrarily named port. -/
abbrev consumePattern (F : SimpleGraph (R ⊕ N)) (p : R) := unitPattern (portView F p)

/-- The original input's pattern map after consuming p. Its old interiors are
still `some a`, and p becomes the nonroot `none`. -/
def consumeOld (F : SimpleGraph (R ⊕ N)) (p : R) : Copy F (consumePattern F p) :=
  (unitOld (portView F p)).comp (rootRelabelIso F (Equiv.optionSubtypeNe p)).symm.toCopy

theorem consumeOld_port (F : SimpleGraph (R ⊕ N)) (p : R) :
    consumeOld F p (.inl p) = .inr none := by
  change unitOld (portView F p) (.inl ((Equiv.optionSubtypeNe p).symm p)) = _
  rw [Equiv.optionSubtypeNe_symm_self, unitOld_port]

@[simp] theorem consumeOld_nonroot (F : SimpleGraph (R ⊕ N)) (p : R) (a : N) :
    consumeOld F p (.inr a) = .inr (some a) := rfl

/-- General UNIT source-leaf consumption at any named pattern root. -/
theorem unit_source_leaf_at [Fintype R] [Fintype N] [Fintype W] [Fintype V] [Nonempty V]
    (F : SimpleGraph (R ⊕ N)) {S : SimpleGraph W} (hS : S.IsTree)
    (out : R → W) (ho : Function.Injective out) (p : R) (h : W)
    (hl : Leaf S (out p) h) (ha : ∀ r, h ≠ out r)
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {d : ℝ} (hd : 0 < d) (hmin : ∀ z, d ≤ (G.degree z : ℝ))
    (side : V → Bool) (σ : W → Bool) (hside : ProperColor G side) (hσ : ProperColor S σ)
    {u q : ℕ} (hu : 1 ≤ u) (hq : unitThreshold (Fintype.card N) u ≤ q) :
    tail F S out G side σ q ≤
      tail (consumePattern F p) (leafAt p ho h hl ha).source (leafAt p ho h hl ha).output
        G side (σ ∘ (leafAt p ho h hl ha).inclusion) u + (u-1 : ℕ) / (d : ℝ) := by
  rw [← tail_rootRelabel F (Equiv.optionSubtypeNe p) S out G side σ q]
  exact unit_source_leaf (portView F p) hS (leafAt p ho h hl ha) hd hmin side σ hside hσ hu hq

/-- Arbitrarily named source prefix, from the genuine degree-two hypothesis. -/
def prefixAt [Fintype W] {S : SimpleGraph W} {out : R → W} (p : R)
    (ho : Function.Injective out) (h : W) (hl : Leaf S (out p) h)
    (ha : ∀ r, h ≠ out r) (x : W) (hx : ∀ r, x ≠ out r)
    (he : S.Adj h x) (hdeg : S.degree h = 2) : PrefixSource S (portOutput out p) :=
  PrefixSource.ofDegreeTwo (leafAt p ho h hl ha) x
    (fun r => hx (Equiv.optionSubtypeNe p r)) he hdeg

/-- The direct homogeneous rule for an arbitrary named root p. Here
`m=|R|-1`; both h and x must avoid the ENTIRE original output image. -/
theorem homogeneous_prefix_at [Fintype R] [Fintype N] [Fintype W] [Fintype V] [Nonempty V]
    (F : SimpleGraph (R ⊕ N)) {S : SimpleGraph W} (hS : S.IsTree)
    (out : R → W) (ho : Function.Injective out) (p : R) (h : W)
    (hl : Leaf S (out p) h) (ha : ∀ r, h ≠ out r)
    (x : W) (hx : ∀ r, x ≠ out r) (he : S.Adj h x) (hdeg : S.degree h = 2)
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {d : ℝ} (hd : 0 < d) (hmin : ∀ z, d ≤ (G.degree z : ℝ))
    (side : V → Bool) (σ : W → Bool) (hside : ProperColor G side) (hσ : ProperColor S σ)
    {b u q : ℕ} (hb : 1 ≤ b) (hu : 1 ≤ u)
    (hq : fanThreshold b (Fintype.card N) (Fintype.card R - 1) u ≤ q) :
    let P := prefixAt p ho h hl ha x hx he hdeg
    (tail F S out G side σ q)^b ≤
      tail (fanPattern (portView F p) (Fin b)) (P.parentSource b) (P.parentOutput b)
        G side (P.parentColor σ b) u +
          ((Nat.choose (b * (Fintype.card W - 3) + 3) 2 + (u-1) : ℕ) : ℝ) / d := by
  dsimp only
  rw [← tail_rootRelabel F (Equiv.optionSubtypeNe p) S out G side σ q]
  apply homogeneous_prefix G (portView F p) hS (prefixAt p ho h hl ha x hx he hdeg)
    side σ hside hσ hd hmin hb hu
  have heq : Fintype.card (Without p) = Fintype.card R - 1 := by
    have hc := card_without_add_one p
    omega
  simpa only [heq] using hq

end Erdos571.UnitFrontier
