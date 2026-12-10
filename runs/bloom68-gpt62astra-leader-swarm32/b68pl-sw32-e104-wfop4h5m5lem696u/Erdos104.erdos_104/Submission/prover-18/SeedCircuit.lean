import Submission.MaskedSchedule
import Submission.CountedDecoder

/-! # Decoding a native masked tree on its actual seed sites

`G` is the counted mask on the selected `Fin L` row slots, without an
antipodality filter. `mem_G` and `tree_sig` need no counting hypotheses.
`leafMap` records the original 36 (possibly repeated) seed sites and both
split coordinates. Only the input map changes from tree to tree; the
integer polynomials `ThreePairPoly.polysTwo` do not.

`Trees.num` and `Trees.den` rename the templates into actual seed variables.
`tree_identities` is the version for motions: it uses the very same leaf
map and only incidence, over any commutative ring. It asserts no denominator
is nonzero away from the certified ordinary snapshot.
-/

namespace Erdos104.SeedCircuit

noncomputable section
open Seed Seed.MaskedSchedule CountedDecoder ThreePairPoly
open Seed.Triple (Trip layer)
open scoped ComplexConjugate

variable {P E K : Type*} {L : ℕ} [DecidableEq P] {inc : E → Finset P}

/-- The exact mask, on original selected row indices (not on their images). -/
def G (x : P → ℂ) (q s0 : P → Fin L → ℂ) (p : P) : Finset (Trip (Fin L)) :=
  GateCount.gates Finset.univ (GateCircle.choices (q p) (s0 p)) GateCircle.Rel
    (GateCircle.realPt (x p))

/-- Ordinary snapshot inputs on the actual links of `s`. -/
def RowsProper (s : Schedule inc L) (x : P → ℂ) (q s0 : P → Fin L → ℂ) : Prop :=
  ∀ p i, ProperAt (x p) (fun j ↦ x (s.links.left p j)) (fun j ↦ x (s.links.right p j))
    (q p) (s0 p) i

/-- Select this owner's actual three rows, preserving order at both partners. -/
def Lays (s : Schedule inc L) (x : P → ℂ) (q s0 : P → Fin L → ℂ)
    (p : P) (t : Trip (Fin L)) : Layout :=
  selected (x p) (fun i ↦ x (s.links.left p i)) (fun i ↦ x (s.links.right p i))
    (q p) (s0 p) t

abbrev LaysProper (s : Schedule inc L) (x : P → ℂ) (q s0 : P → Fin L → ℂ)
    (p : P) (t : Trip (Fin L)) : Prop :=
  (Lays s x q s0 p t).Proper ∧ (Lays s x q s0 p t).Counted

/-- One-stage consumer: every counted gate on proper rows is usable. -/
theorem mem_G (s : Schedule inc L) {x : P → ℂ} {q s0 : P → Fin L → ℂ}
    (hp : RowsProper s x q s0) {p : P} {t : Trip (Fin L)} (ht : t ∈ G x q s0 p) :
    LaysProper s x q s0 p t :=
  selected_proper (fun i _ ↦ hp p i) ht

/-- The decoder's `false,true` partner bits are the native tree's `0,1`. -/
def side : Bool → Fin 2 | false => 0 | true => 1

theorem lays_site (s : Schedule inc L) (x : P → ℂ) (q s0 : P → Fin L → ℂ)
    (p : P) (t : Trip (Fin L)) (u : Slot) :
    (Lays s x q s0 p t).site u = x (neighbor s.links p t u.1 (side u.2)) := by
  rcases u with ⟨a, b⟩; cases b <;> rfl

/-- One native certificate at each site. -/
abbrev Trees (s : Schedule inc L) (mask : P → Finset (Trip (Fin L))) (S : Finset P) :=
  (p : P) → Tree s.links mask S p

/-- Convert the native two-layer covering conclusion without changing `S` or the mask. -/
def treesOfValid (s : Schedule inc L) {mask : P → Finset (Trip (Fin L))} {S : Finset P}
    (hv : ∀ p, (layer s.links mask (layer s.links mask leaf)).valid S p) : Trees s mask S :=
  fun p ↦ Classical.choice (tree_iff_valid.mpr (hv p))

variable {links : Links P L} {mask : P → Finset (Trip (Fin L))} {S : Finset P} {p : P}

/-- The leaf-wiring of one tree: (root row, partner, child row, partner, coordinate).
Both coordinate bits of a site refer to the same witness `tr.seed … : S`. -/
def leafMap (tr : Tree links mask S p) (j : Leaf) : S × Bool :=
  (tr.seed j.1.1 (side j.1.2) j.2.1 (side j.2.2.1), j.2.2.2)

theorem leaf_card : Fintype.card Leaf = 72 := by simp [Leaf, Slot, Key]

/-- Restrict a split-scalar assignment to the seed coordinates. -/
def atSeeds (x : P × Bool → K) (j : S × Bool) : K := x (j.1.val, j.2)

/-- Pull a valuation on site scalars back along the leaf wiring, forgetting only
membership proofs (not indices; repeated leaves remain repeated). -/
def leafValues (x : P × Bool → K) (ℓ : Leaf → S × Bool) : Leaf → K := atSeeds x ∘ ℓ

/-- Split-coordinate valuation over a general ring, in `z,w` order. -/
def ptCoord (X : P → Pt K) (j : P × Bool) : K := if j.2 then (X j.1).w else (X j.1).z

/-- Ordinary specialization of the two independent split-coordinate variables. -/
def split (x : P → ℂ) : P × Bool → ℂ := ptCoord (pt ∘ x)

/-- Evaluation of an integer template at the actual wired scalars. -/
def intEval [CommRing K] (x : P × Bool → K) (ℓ : Leaf → S × Bool) : DeepPoly →+* K :=
  MvPolynomial.eval₂Hom (Int.castRingHom K) (leafValues x ℓ)

private def kid (tr : Tree links mask S p) (u : Slot) : P :=
  neighbor links p tr.root u.1 (side u.2)

private def peersAt (h : Links P L) (X : P → Pt K) (v : P) (t : Trip (Fin L))
    (a : Fin 3) : Peers K := ⟨X (neighbor h v t a 0), X (neighbor h v t a 1)⟩

private def kidPeers (tr : Tree links mask S p) (X : P → Pt K) (u : Slot) : Fin 3 → Peers K :=
  peersAt links X (kid tr u) (tr.child u.1 (side u.2))

omit [DecidableEq P] in
private theorem fillTwo_leafMap [CommRing K] (tr : Tree links mask S p) (X : P → Pt K) :
    fillTwo (kidPeers tr X) = intEval (ptCoord X) (leafMap tr) := by
  apply congrArg (MvPolynomial.eval₂Hom (Int.castRingHom K))
  funext j
  rcases j with ⟨u, a, b, c⟩
  cases b <;> cases c <;> rfl

/-- One fixed common denominator and the two fixed numerators on exactly 72
scalar inputs, evaluated on this leaf map at this ordinary snapshot. -/
def Sig (x : P → ℂ) (v : P) (ℓ : Leaf → S × Bool) : Prop :=
  let ev := intEval (split x) ℓ
  ev (polysTwo .den) ≠ 0 ∧ x v = ev (polysTwo .z) / ev (polysTwo .den) ∧
    conj (x v) = ev (polysTwo .w) / ev (polysTwo .den)

/-- Pure masked-tree decoder. The proof of admissibility may be supplied
by any consumer; no lower bound on the mask, and no uniqueness of leaf
labels, is used. `Layout.two_layers` checks all seven layouts here. -/
theorem tree_sig_of_lays (s : Schedule inc L) {x : P → ℂ} {q s0 : P → Fin L → ℂ}
    (hg : ∀ v t, t ∈ mask v → LaysProper s x q s0 v t) (tr : Tree s.links mask S p) :
    Sig x p (leafMap tr) := by
  let V (u : Slot) := Lays s x q s0 (kid tr u) (tr.child u.1 (side u.2))
  have hr := hg p tr.root tr.root_mem
  have hc (u : Slot) : (V u).Proper ∧ (V u).Counted :=
    hg _ _ (tr.child_mem u.1 (side u.2))
  have hlink (u : Slot) : (V u).p = (Lays s x q s0 p tr.root).site u :=
    (lays_site s x q s0 p tr.root u).symm
  have out := Layout.two_layers (L := Lays s x q s0 p tr.root) (V := V)
    hr.1 hr.2 hlink (fun u ↦ (hc u).1) (fun u ↦ (hc u).2)
  have e : fillTwo (fun u ↦ (V u).peers) = intEval (split x) (leafMap tr) :=
    fillTwo_leafMap tr (pt ∘ x)
  unfold Sig
  rw [← e]
  exact out

/-- At the current proper snapshot, *every* native tree using the exact counted
mask computes its root from its own `S`-valued leaves. -/
theorem tree_sig (s : Schedule inc L) {x : P → ℂ} {q s0 : P → Fin L → ℂ}
    (hp : RowsProper s x q s0) (tr : Tree s.links (G x q s0) S p) : Sig x p (leafMap tr) :=
  tree_sig_of_lays s (fun _ _ ht ↦ mem_G s hp ht) tr

omit [DecidableEq P] in
/-- Positivity means the *norm* of the scalar denominator is positive at this snapshot. -/
theorem Sig.norm_den_pos {x : P → ℂ} {ℓ : Leaf → S × Bool} (h : Sig x p ℓ) :
    0 < ‖intEval (split x) ℓ (polysTwo .den)‖ := norm_pos_iff.mpr h.1

/-- The same templates over ℂ for a scalar chart consumer: `false` is the
site and `true` its conjugate. There is no per-site polynomial choice. -/
def template_num (b : Bool) : MvPolynomial Leaf ℂ :=
  MvPolynomial.map (Int.castRingHom ℂ) (polysTwo (if b then .w else .z))

def template_den : MvPolynomial Leaf ℂ := MvPolynomial.map (Int.castRingHom ℂ) (polysTwo .den)

omit [DecidableEq P] in
/-- Evaluated scalar form, oriented for the finite-template chart API. -/
theorem Sig.scalar {x : P → ℂ} {ℓ : Leaf → S × Bool} (h : Sig x p ℓ) (b : Bool) :
    let ev := MvPolynomial.eval (leafValues (split x) ℓ)
    ev template_den ≠ 0 ∧ ev (template_num b) / ev template_den = split x (p, b) := by
  simp only [template_num, template_den, MvPolynomial.eval_map]
  cases b
  · exact ⟨h.1, h.2.1.symm⟩
  · exact ⟨h.1, h.2.2.symm⟩

/-- Direct per-frame input for finite-template selection. Works also at seed
sites themselves; a later consumer may override them by literal `X/1`. -/
theorem scalar_witnesses (s : Schedule inc L) {x : P → ℂ} {q s0 : P → Fin L → ℂ}
    (hp : RowsProper s x q s0)
    (hv : ∀ v, (layer s.links (G x q s0) (layer s.links (G x q s0) leaf)).valid S v)
    (j : P × Bool) : ∃ b : Bool, ∃ ℓ : Leaf → S × Bool,
      let ev := MvPolynomial.eval (leafValues (split x) ℓ)
      ev template_den ≠ 0 ∧ ev (template_num b) / ev template_den = split x j := by
  let tr := treesOfValid s hv j.1
  exact ⟨j.2, leafMap tr, (tree_sig s hp tr).scalar j.2⟩

section Motion
variable [CommRing K]

private theorem row_incidences (s : Schedule inc L) (X : P → Pt K) (C : E → Pt K)
    (h : ∀ e v, v ∈ inc e → hit (C e) (X v)) (v : P) (t : Trip (Fin L)) :
    Incidences (peersAt s.links X v t) (fun a ↦ C (s.mark v (MaskedSchedule.slot t a))) (X v) :=
  ⟨fun a ↦ h _ _ (s.left_facts v (MaskedSchedule.slot t a)).2,
   fun a ↦ h _ _ (s.right_facts v (MaskedSchedule.slot t a)).2,
   fun a ↦ h _ _ (s.owner_mem v (MaskedSchedule.slot t a))⟩

/-- Moving split-coordinate identities on the *same* native tree and original
mark incidences, with NO properness or nonzero assumption at the moving point.
In particular this does not divide by a possibly vanishing denominator. -/
theorem tree_identities (s : Schedule inc L) (tr : Tree s.links mask S p)
    (X : P → Pt K) (C : E → Pt K) (h : ∀ e v, v ∈ inc e → hit (C e) (X v)) :
    let ev := intEval (ptCoord X) (leafMap tr)
    ev (polysTwo .z) = (X p).z * ev (polysTwo .den) ∧
      ev (polysTwo .w) = (X p).w * ev (polysTwo .den) := by
  have parent (u : Slot) : X (kid tr u) = child (peersAt s.links X p tr.root) u := by
    rcases u with ⟨a, b⟩; cases b <;> rfl
  have H (u : Slot) : Incidences (kidPeers tr X u)
      (fun a ↦ C (s.mark (kid tr u) (MaskedSchedule.slot (tr.child u.1 (side u.2)) a)))
      (child (peersAt s.links X p tr.root) u) := by
    rw [← parent]
    exact row_incidences s X C h _ _
  have out := depthTwo_identities (row_incidences s X C h p tr.root) H
  rwa [fillTwo_leafMap] at out

end Motion

namespace Trees
variable {s : Schedule inc L}

/-- Site numerator in the actual seed scalar variables. This is just a rename,
not an assertion that it is the seed variable itself at seed sites. -/
def num (ts : Trees s mask S) (j : P × Bool) : MvPolynomial (S × Bool) ℂ :=
  MvPolynomial.rename (leafMap (ts j.1)) (template_num j.2)

/-- Common denominator for both split coordinates of a site. -/
def den (ts : Trees s mask S) (j : P × Bool) : MvPolynomial (S × Bool) ℂ :=
  MvPolynomial.rename (leafMap (ts j.1)) template_den

/-- Chart-array form of the ordinary readout, directly in `S × Bool` variables. -/
theorem read {x : P → ℂ} {q s0 : P → Fin L → ℂ} (ts : Trees s (G x q s0) S)
    (hp : RowsProper s x q s0) (j : P × Bool) :
    let ev := MvPolynomial.eval (atSeeds (S := S) (split x))
    ev (den ts j) ≠ 0 ∧ ev (num ts j) / ev (den ts j) = split x j := by
  simp only [num, den, MvPolynomial.eval_rename]
  exact (tree_sig s hp (ts j.1)).scalar j.2

/-- The renamed charts satisfy their homogeneous coordinate identities on any
incidence motion. Neither a new choice of tree nor a regularity hypothesis on
the moving denominator is involved. -/
theorem identities [CommRing K] (ts : Trees s mask S) (φ : ℂ →+* K)
    (X : P → Pt K) (C : E → Pt K) (h : ∀ e v, v ∈ inc e → hit (C e) (X v))
    (j : P × Bool) :
    let ev := MvPolynomial.eval₂Hom φ (atSeeds (S := S) (ptCoord X))
    ev (num ts j) = ptCoord X j * ev (den ts j) := by
  simp only [num, den, template_num, template_den, MvPolynomial.eval₂Hom_rename,
    MvPolynomial.eval₂Hom_map_hom, (φ.comp (Int.castRingHom ℂ)).eq_intCast']
  obtain ⟨v,b⟩ := j
  have H := tree_identities s (ts v) X C h
  cases b
  · exact H.1
  · exact H.2

end Trees
end
end Erdos104.SeedCircuit
