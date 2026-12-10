import Submission.FoldBuildLedger
import Submission.FoldBuildSlots

/-!
# The child of a dense selection

`DenseSelection.foldBuild` packages a short-cycle residual of the boundary,
its sparse split, and one ordinary folded child. Its real edge inventory sets
aside exactly the internal edges of `P` and separates the exceptional `D`–`X`
payload from the ordinary graph *before* folding. No router edges are used.
-/
namespace EG184
open Finset SimpleGraph

universe u
variable {V : Type u} [Fintype V]
noncomputable section

namespace FoldBuild

/-- Threshold for paid boundary cycles. All arithmetic is in the naturals. -/
abbrev cycleThreshold (n R : ℕ) := n / R^16 + 1

/-- Both the maximum bag order and the size of the single global slot list. -/
abbrev slotCount (n R : ℕ) := n / R^8 + 1

open scoped Classical in
/-- Witnesses from stripping and splitting the boundary. The real ledger and
vertex sets below are functions of these witnesses, not further choices. -/
structure Split (G : SimpleGraph V) (A P : Finset V) (R : ℕ) where
  subset : A ⊆ P
  residual : SimpleGraph V
  residual_le : residual ≤ boundary G A P
  short : NoLongCycles residual (cycleThreshold (Fintype.card V) R)
  c : ℕ
  paid : Packs ((boundary G A P).edgeFinset \ residual.edgeFinset) c
  charge : c * cycleThreshold (Fintype.card V) R ≤ (Fintype.card V)^2 / R^32
  b : ℕ
  bag : Fin b → Finset V
  assigned : Fin b → Finset (Sym2 V)
  pieces : IsPieceSplit residual univ bag assigned
  size : ∀ i, slotCount (Fintype.card V) R ≤ 4 * (bag i).card ∧
    (bag i).card ≤ slotCount (Fintype.card V) R
  count : b ≤ 8 * Fintype.card V / slotCount (Fintype.card V) R
  total_size : (∑ i, (bag i).card) ≤ Fintype.card V +
    8 * Fintype.card V * cycleThreshold (Fintype.card V) R / slotCount (Fintype.card V) R

variable {G : SimpleGraph V} {A P : Finset V} {R : ℕ}
namespace Split
variable (s : Split G A P R)

/-- The actual shared vertices, computed from bag multiplicities. -/
abbrev Z := sharedPieceVertices univ s.bag

open scoped Classical in
/-- Ports: just the private vertices of `A`. -/
abbrev D := A \ s.Z

open scoped Classical in
/-- The exceptional outside shore, not all shared vertices. -/
abbrev X := s.Z \ P

open scoped Classical in
/-- Paid physical edges, all from the boundary. -/
abbrev K := (boundary G A P).edgeFinset \ s.residual.edgeFinset

/-- The exceptional payload is an ambient simple graph with both orientations. -/
abbrev E := s.residual.between s.D s.X

/-- The ordinary payload is also an ambient graph, on the *real* vertices. -/
abbrev J := ordinary G s.residual A P s.D s.X

/-- Vertex type of the child, in the same universe as `V`. -/
abbrev W := Vertex s.D (slotCount (Fintype.card V) R)

@[simp] theorem mem_D {x : V} : x ∈ s.D ↔ x ∈ A ∧ x ∉ s.Z := by classical exact mem_sdiff
@[simp] theorem mem_X {x : V} : x ∈ s.X ↔ x ∈ s.Z ∧ x ∉ P := by classical exact mem_sdiff

/-- Equality with the caller's choice of decidable equality. -/
theorem D_eq [DecidableEq V] : s.D = A \ s.Z := Finset.ext fun _ => s.mem_D.trans mem_sdiff.symm

theorem X_eq [DecidableEq V] : s.X = s.Z \ P := Finset.ext fun _ => s.mem_X.trans mem_sdiff.symm

theorem K_eq [Fintype (boundary G A P).edgeSet] [Fintype s.residual.edgeSet]
    [DecidableEq (Sym2 V)] : s.K = (boundary G A P).edgeFinset \ s.residual.edgeFinset := by
  ext e
  simp only [K, mem_sdiff, mem_edgeFinset]

theorem D_subset : s.D ⊆ A := fun _ hx => (s.mem_D.mp hx).1

theorem D_card : A.card - s.Z.card ≤ s.D.card := by classical exact le_card_sdiff _ _

theorem Z_card : s.Z.card ≤
    8 * Fintype.card V * cycleThreshold (Fintype.card V) R / slotCount (Fintype.card V) R := by
  have h := s.pieces.toIsPieceCover.order_add_shared_le
  rw [card_univ] at h
  exact Nat.le_of_add_le_add_left (h.trans s.total_size)

theorem X_card : s.X.card ≤ s.Z.card := card_le_card (fun _ hx => (s.mem_X.mp hx).1)

/-- All residual edges at a port go outside `P`; the ordinary ones go to
*private* outside vertices. -/
theorem J_at_port {x y : V} (hx : x ∈ s.D) :
    s.J.Adj x y ↔ s.residual.Adj x y ∧ y ∉ s.Z := by
  classical exact ordinary_at_port s.subset s.residual_le hx

theorem J_at_shared {x y : V} (hA : x ∈ A) (hz : x ∈ s.Z) (hs : s.residual.Adj x y) :
    s.J.Adj x y := by classical exact ordinary_at_shared s.subset hA hz hs

theorem untouched_le : untouched G A P ≤ s.J := le_sup_left

theorem E_adj {x y : V} : s.E.Adj x y ↔ s.residual.Adj x y ∧
    (x ∈ s.D ∧ y ∈ s.X ∨ x ∈ s.X ∧ y ∈ s.D) := Iff.rfl

theorem E_bipartite : s.E.IsBipartiteWith s.D s.X :=
  between_isBipartiteWith (Set.disjoint_left.mpr fun _ hd hx => (s.mem_D.mp hd).2 (s.mem_X.mp hx).1)

theorem E_le : s.E ≤ G := between_le.trans (s.residual_le.trans between_le)

theorem J_le : s.J ≤ G := sup_le sdiff_le (sdiff_le.trans (s.residual_le.trans between_le))

theorem residual_degree {x : V} (hx : x ∉ s.Z) [Fintype (s.residual.neighborSet x)] :
    s.residual.degree x ≤ slotCount (Fintype.card V) R :=
  private_degree s.pieces.toIsPieceCover (fun i => (s.size i).2) hx (fun h => h)

/-- The *joint* ordinary and exceptional load is bounded, not merely the load
in each separate job. This uses the private bag of the port. -/
theorem joint_degree {x : V} (hx : x ∈ s.D) [Fintype ((s.J ⊔ s.E).neighborSet x)] :
    (s.J ⊔ s.E).degree x ≤ slotCount (Fintype.card V) R :=
  private_degree (J := s.J ⊔ s.E) s.pieces.toIsPieceCover (fun i => (s.size i).2) (s.mem_D.mp hx).2
    (fun h => h.elim (fun hj => ((s.J_at_port hx).mp hj).1) And.left)

/-- Instance-polymorphic ledger: the parent and payload edge enumerations may
already have been supplied by the recursion. -/
theorem inventory [Fintype G.edgeSet] [Fintype s.J.edgeSet] [Fintype s.E.edgeSet]
    [DecidableEq (Sym2 V)] : Inventory G.edgeFinset (edgesWithin G P) s.J.edgeFinset s.E.edgeFinset s.K := by
  classical
  rw [s.K_eq]
  exact inventory_of_residual s.residual_le s.D s.X

theorem room [Fintype s.W] : Fintype.card s.W = Fintype.card V - s.D.card + slotCount (Fintype.card V) R :=
  card_vertex s.D _

end Split

/-- The split and its actual folding function; `H` below is the simple graph
on which to invoke the child induction hypothesis. -/
structure Child (G : SimpleGraph V) (A P : Finset V) (R : ℕ) extends Split G A P R where
  f : V → toSplit.W
  fold : PieceFold bag toSplit.J toSplit.D (slotCount (Fintype.card V) R) f

namespace Child
variable (L : Child G A P R)

/-- The graph pushforward, not a multigraph or a graph on the parent vertices. -/
abbrev H := L.J.map L.f

theorem model : FoldModel L.J L.D L.f (slotCount (Fintype.card V) R) := L.fold.toFoldModel

theorem child_edges [Fintype L.J.edgeSet] [Fintype L.H.edgeSet] [DecidableEq (Sym2 L.W)] :
    L.H.edgeFinset = L.J.edgeFinset.image (Sym2.map L.f) := L.model.map_edgeFinset

end Child
end FoldBuild

open FoldBuild
variable {G : SimpleGraph V} {A P : Finset V} {R : ℕ}

/-- Construct the child with explicit integer scale tests. Stripping and
separation are both applied to the `A`–`Pᶜ` boundary on all `n` vertices. -/
theorem DenseSelection.exists_foldBuild_of_scales (sel : DenseSelection G A P R)
    (ht : 3 ≤ cycleThreshold (Fintype.card V) R)
    (hm : 8 * cycleThreshold (Fintype.card V) R ≤ slotCount (Fintype.card V) R)
    (hn : slotCount (Fintype.card V) R ≤ Fintype.card V) : Nonempty (Child G A P R) := by
  classical
  let t := cycleThreshold (Fintype.card V) R
  obtain ⟨S, hS, c, paid, charge, short⟩ := exists_strip_long_cycles (FoldBuild.boundary G A P) t
  obtain ⟨b, Q, T, pieces, size, count, _, total⟩ := exists_sparse_piece_split S univ ht short hm
    (by simp only [card_univ]; omega)
  have hc : c * t ≤ (Fintype.card V)^2 / R^32 := calc
    c * t = t * c := Nat.mul_comm ..
    _ ≤ _ := charge
    _ = _ := boundary_card G sel.subset
    _ ≤ _ := sel.boundary
  let s : Split G A P R := {
    subset := sel.subset, residual := S, residual_le := hS, short := short,
    c := c, paid := paid, charge := hc, b := b, bag := Q, assigned := T, pieces := pieces,
    size := size, count := by simpa only [card_univ] using count,
    total_size := by simpa only [card_univ] using total }
  obtain ⟨f, hf⟩ := exists_pieceFold (J := s.J) s.pieces.toIsPieceCover
    (fun i => (s.size i).2) s.D (fun _ hx => (s.mem_D.mp hx).2) (by
      intro x y hx hxy
      obtain ⟨hs, hz⟩ := (s.J_at_port hx).mp hxy
      have ho := residual_outside s.subset s.residual_le (s.D_subset hx) hs
      exact ⟨hs, hz, fun hy => ho (s.subset (s.D_subset hy))⟩)
  exact ⟨⟨s, f, hf⟩⟩

set_option exponentiation.threshold 10000 in
/-- The selector's own scale budget already implies the three sparse split tests.
No asymptotic hypothesis or division with real numbers is needed. -/
theorem DenseSelection.foldBuild_scales (sel : DenseSelection G A P R) :
    3 ≤ cycleThreshold (Fintype.card V) R ∧
    8 * cycleThreshold (Fintype.card V) R ≤ slotCount (Fintype.card V) R ∧
    slotCount (Fintype.card V) R ≤ Fintype.card V := by
  let n := Fintype.card V
  have h64 := sel.scale_ge_64
  have hr : 0 < R := by omega
  have h8 : 16 ≤ R^8 := (by omega : 16 ≤ R).trans (Nat.le_pow (by decide))
  have hden : 2 * R^16 ≤ n := calc
    _ ≤ R * R^16 := Nat.mul_le_mul_right _ (by omega)
    _ = R^17 := (pow_succ' ..).symm
    _ ≤ R^10000 := Nat.pow_le_pow_right hr (by decide : 17 ≤ 10000)
    _ ≤ n := sel.scale_budget
  have hn : 0 < n := (by positivity : 0 < 2 * R^16).trans_le hden
  have hq : 2 ≤ n / R^16 := (Nat.le_div_iff_mul_le (by positivity)).mpr hden
  have hm : n / R^16 * R^8 ≤ n / R^8 := (Nat.le_div_iff_mul_le (by positivity)).mpr <| by
    rw [Nat.mul_assoc, ← pow_add]
    exact Nat.div_mul_le_self ..
  change 3 ≤ n / R^16 + 1 ∧ 8 * (n / R^16 + 1) ≤ n / R^8 + 1 ∧ n / R^8 + 1 ≤ n
  refine ⟨by omega, ?_, Nat.div_lt_self hn (by omega)⟩
  calc
    8 * (n / R^16 + 1) ≤ n / R^16 * 16 := by omega
    _ ≤ n / R^16 * R^8 := Nat.mul_le_mul_left _ h8
    _ ≤ n / R^8 + 1 := hm.trans (Nat.le_succ _)

/-- Every dense selection gives a sparse split and an ordinary folded child. -/
theorem DenseSelection.exists_foldBuild (sel : DenseSelection G A P R) : Nonempty (Child G A P R) :=
  let ⟨ht, hm, hn⟩ := sel.foldBuild_scales
  sel.exists_foldBuild_of_scales ht hm hn

/-- A fixed (classically chosen) realization, including the actual function on
ports. The proof uses no random assignment and makes no assumption on packings
of the child. -/
def DenseSelection.foldBuild (sel : DenseSelection G A P R) : Child G A P R :=
  Classical.choice sel.exists_foldBuild

end
end EG184
