import Submission.CoreLadder
import Submission.ClusterLift
import Submission.KernelLemmas

/-!
# The outer core boundary and the last-spoke quotient

All sets, including the clusters and their representatives, live in the original vertex
type. `Setup` can be made either from `On S E`, or directly in the graph in which the
core ladder was run. `inside` takes **all** edges induced on `D`, including ordinary-looking
edges with both endpoints in `W ∩ D`. Only then are `J` and the boundary formed.

The boundary has two interfaces: actual unoriented edges, and fibers `N y` over `y ∈ Y`.
The latter interface is intended for pairing; this module neither pairs nor routes ears.

## Caller contract

* `let B := ofOn hOn hXD hDS R` (or `ofOnLadder hOn lad` at `R = S.card / z^25`).
  Take `P : Finpartition B.X`. `B.edge_partition` splits the original edge multiset, and
  `B.bedges_val` identifies the *entire* boundary with the sum of the `Y`-indexed fibers.
* Given leaves `F : Finset V`, `port : V → V`, `hF : F ⊆ B.Y`, and
  `hp : ∀ y ∈ F, port y ∈ B.N y`, set `M := B.model P F port hF hp` and
  `q := B.model_packet P F port hF hp`. No edge-to-leaf decoding is required. If the
  input is instead `f ⊆ B.bedges` with at most one edge incident to each `y ∈ B.Y`,
  use `M := B.modelOfSpokes P f` and `B.modelOfSpokes_packet P hf hone`.
* `q.quotient_on` and `q.ground_le_of_parts ht` are the recursion premises (order bound
  for `ht : P.parts.card ≤ t`). Use **full** clusters `K := P.part`, deletion `H := B.H`,
  and, after first-phase uses `U₁`, graph `B.residualGraph U₁`, reservoir `B.reservoir U₁`.
  In particular, `q.C_eq`, `q.full_mem`, `q.load`, `q.leaf_count`, `q.heavy_outside` and
  `B.residual_adj` require no properties of the chosen representatives from the caller.
* `q.glue` takes the pairing identity `paired + F.val.map (fun y => s(y,port y)) = B.bedges.val`,
  actual edge inclusions `U₁ ⊆ B.inside` and `U₂ ⊆ B.reservoir U₁`, and partitions of
  `paired + U₁.val`, `(M.actualEdges ∪ U₂).val`, `(B.reservoir (U₁ ∪ U₂)).val`.
  Its result is a partition of the original `B.E.val`, at the sum of the three budgets.
-/

namespace EG.DenseBoundary

open CoreLadder ClusterLift

universe u
variable {V : Type u} [DecidableEq V]

/-- The ground sets and threshold used at one dense node. No positive-order or finiteness
hypothesis on `V` is needed. The original edge finset is retained in the multiset ledger. -/
structure Setup (G : SimpleGraph V) [DecidableRel G.Adj] where
  S : Finset V
  E : Finset (Sym2 V)
  X : Finset V
  D : Finset V
  R : ℕ
  hE : E = inducedEdges G S
  hXD : X ⊆ D
  hDS : D ⊆ S

/-- Start with an arbitrary finite loopless graph in the kernel's representation. -/
def ofOn {S X D : Finset V} {E : Finset (Sym2 V)} (hOn : On S E)
    (hXD : X ⊆ D) (hDS : D ⊆ S) (R : ℕ) : Setup (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))) :=
  ⟨S, E, X, D, R, (inducedEdges_fromEdgeSet S E hOn).symm, hXD, hDS⟩

/-- Start in the ladder graph itself; e.g. use `R = S.card / z^25`. -/
def ofLadder {G : SimpleGraph V} [DecidableRel G.Adj] {S X D : Finset V} {h k z : ℕ}
    (lad : Ladder G S h k z X D) (R : ℕ) : Setup G :=
  ⟨S, inducedEdges G S, X, D, R, rfl, lad.inner_subset, lad.outer_subset⟩

/-- The usual floor threshold, preserving the given `E` definitionally. -/
def ofOnLadder {S X D : Finset V} {E : Finset (Sym2 V)} {h k z : ℕ} (hOn : On S E)
    (lad : Ladder (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))) S h k z X D) :
    Setup (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))) :=
  ofOn hOn lad.inner_subset lad.outer_subset (S.card / z^25)

private theorem union_val {α : Type*} [DecidableEq α] {A B : Finset α} (h : Disjoint A B) :
    (A ∪ B).val = A.val + B.val := by
  rw [← Finset.disjUnion_eq_union _ _ h, Finset.disjUnion_val]

private theorem val_split {α : Type*} [DecidableEq α] {A B : Finset α} (h : A ⊆ B) :
    B.val = A.val + (B \ A).val := by
  calc
    B.val = (B \ A ∪ A).val := congrArg Finset.val (Finset.sdiff_union_of_subset h).symm
    _ = _ := (union_val Finset.disjoint_sdiff.symm).trans (add_comm ..)

omit [DecidableEq V] in
private theorem induced_mem {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {e : Sym2 V} :
    e ∈ inducedEdges G S ↔ (∀ v ∈ e, v ∈ S) ∧ e ∈ G.edgeSet := by
  simp only [inducedEdges, Finset.mem_filter, Finset.mem_sym2_iff]

omit [DecidableEq V] in
private theorem mk_induced_mem {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {a b : V} :
    s(a,b) ∈ inducedEdges G S ↔ (a ∈ S ∧ b ∈ S) ∧ G.Adj a b := by
  simp only [inducedEdges, Finset.mem_filter, Finset.mk_mem_sym2_iff, SimpleGraph.mem_edgeSet]

/- Disjoint stars across a cut. -/

section Stars
variable (G : SimpleGraph V) [DecidableRel G.Adj]

private def star (A : Finset V) (y : V) : Finset (Sym2 V) :=
  (A.filter (G.Adj y)).image fun x => s(y,x)

private def cross (Y A : Finset V) : Finset (Sym2 V) := Y.biUnion (star G A)

private theorem cross_mem {Y A : Finset V} {e : Sym2 V} :
    e ∈ cross G Y A ↔ ∃ y ∈ Y, ∃ x ∈ A.filter (G.Adj y), s(y,x) = e := by
  simp only [cross, star, Finset.mem_biUnion, Finset.mem_image]

omit [DecidableEq V] in
private theorem star_inj (y : V) : Function.Injective (fun x : V => s(y,x)) :=
  fun _ _ h => Sym2.congr_right.mp h

private theorem star_disj {Y A : Finset V} (h : Disjoint Y A) :
    (Y : Set V).PairwiseDisjoint (star G A) := by
  intro y hy z _ hne
  apply Finset.disjoint_left.mpr
  intro e he he'
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp he
  obtain ⟨w, hw, eq⟩ := Finset.mem_image.mp he'
  rcases Sym2.eq_iff.mp eq with ⟨hz, _⟩ | ⟨_, hw'⟩
  · exact hne hz.symm
  · exact Finset.disjoint_left.mp h hy (hw' ▸ (Finset.mem_filter.mp hw).1)

private theorem cross_val {Y A : Finset V} (h : Disjoint Y A) :
    (cross G Y A).val = ∑ y ∈ Y, (A.filter (G.Adj y)).val.map fun x => s(y,x) := by
  rw [cross, ← Finset.disjiUnion_eq_biUnion _ _ (star_disj G h)]
  change (∑ y ∈ Y, (star G A y).val) = _
  exact Finset.sum_congr rfl fun y _ => Finset.image_val_of_injOn (star_inj y).injOn

private theorem card_cross {Y A : Finset V} (h : Disjoint Y A) :
    (cross G Y A).card = ∑ y ∈ Y, degreeInto G A y := by
  rw [cross, Finset.card_biUnion (star_disj G h)]
  exact Finset.sum_congr rfl fun y _ => Finset.card_image_of_injective _ (star_inj y)

private theorem cross_comm (Y A : Finset V) : cross G Y A = cross G A Y := by
  have sub (U Z : Finset V) : cross G U Z ⊆ cross G Z U := by
    intro e he
    obtain ⟨y, hy, x, hx, rfl⟩ := (cross_mem G).mp he
    obtain ⟨hxZ, ha⟩ := Finset.mem_filter.mp hx
    exact (cross_mem G).mpr ⟨x, hxZ, y, Finset.mem_filter.mpr ⟨hy,ha.symm⟩, Sym2.eq_swap⟩
  exact Finset.Subset.antisymm (sub Y A) (sub A Y)

private theorem incident_cross {Y A : Finset V} (hd : Disjoint Y A) {y : V} (hy : y ∈ Y) :
    ((cross G Y A).filter fun e => y ∈ e) = star G A y := by
  ext e
  constructor
  · intro he
    obtain ⟨hb, hm⟩ := Finset.mem_filter.mp he
    obtain ⟨z, _, x, hx, rfl⟩ := (cross_mem G).mp hb
    rcases Sym2.mem_iff.mp hm with rfl | rfl
    · exact Finset.mem_image_of_mem _ hx
    · exact (Finset.disjoint_left.mp hd hy (Finset.mem_filter.mp hx).1).elim
  · intro he
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp he
    exact Finset.mem_filter.mpr ⟨(cross_mem G).mpr ⟨_,hy,x,hx,rfl⟩, Sym2.mem_mk_left ..⟩

end Stars

namespace Setup

variable {G : SimpleGraph V} [DecidableRel G.Adj] (B : Setup G)

def Y : Finset V := B.S \ B.D
def H : Finset V := B.X.filter fun x => B.R < degreeInto G B.Y x
def A : Finset V := B.X \ B.H
def W : Finset V := B.S \ B.A

def inside : Finset (Sym2 V) := inducedEdges G B.D

def mOut : ℕ := (B.E \ B.inside).card

/-- **Exclude all inside edges** before retaining the ordinary edges on `W`. -/
def J : Finset (Sym2 V) := (B.E \ B.inside).filter (· ∈ B.W.sym2)

/-- Inner neighbors of an outside vertex, with heavy vertices removed. -/
def N (y : V) : Finset V := B.A.filter (G.Adj y)

/-- Unoriented edges, with one endpoint in `Y` and the other in `X \ H`. -/
def bedges : Finset (Sym2 V) := B.Y.biUnion fun y => (B.N y).image fun x => s(y,x)

omit [DecidableEq V] in
theorem X_sub_S : B.X ⊆ B.S := B.hXD.trans B.hDS
theorem H_sub_X : B.H ⊆ B.X := Finset.filter_subset ..
theorem A_sub_X : B.A ⊆ B.X := Finset.sdiff_subset
theorem A_sub_D : B.A ⊆ B.D := B.A_sub_X.trans B.hXD
theorem Y_sub_S : B.Y ⊆ B.S := Finset.sdiff_subset
theorem W_sub_S : B.W ⊆ B.S := Finset.sdiff_subset

theorem disjoint_Y_D : Disjoint B.Y B.D := Finset.disjoint_sdiff.symm
theorem disjoint_Y_A : Disjoint B.Y B.A := B.disjoint_Y_D.mono_right B.A_sub_D
theorem disjoint_W_A : Disjoint B.W B.A := Finset.disjoint_sdiff.symm

theorem H_sub_W : B.H ⊆ B.W := fun _ hx => Finset.mem_sdiff.mpr
  ⟨B.X_sub_S (B.H_sub_X hx), fun ha => (Finset.mem_sdiff.mp ha).2 hx⟩

theorem Y_sub_W : B.Y ⊆ B.W := fun _ hy => Finset.mem_sdiff.mpr
  ⟨B.Y_sub_S hy, Finset.disjoint_left.mp B.disjoint_Y_A hy⟩

theorem W_card : B.W.card = B.S.card - B.X.card + B.H.card := by
  have h₁ := Finset.card_sdiff_add_card_eq_card (B.A_sub_X.trans B.X_sub_S)
  have h₂ := Finset.card_sdiff_add_card_eq_card B.H_sub_X
  have := Finset.card_le_card B.X_sub_S
  change B.W.card + B.A.card = B.S.card at h₁
  change B.A.card + B.H.card = B.X.card at h₂
  omega

omit [DecidableEq V] in
theorem inside_subset : B.inside ⊆ B.E := B.hE ▸ inducedEdges_mono G B.hDS

omit [DecidableEq V] in
theorem E_on : On B.S B.E := by
  rw [B.hE]
  exact fun _ he => ⟨G.not_isDiag_of_mem_edgeSet (induced_mem.mp he).2, (induced_mem.mp he).1⟩

omit [DecidableEq V] in
theorem inside_on : On B.D B.inside := fun _ he =>
  ⟨G.not_isDiag_of_mem_edgeSet (induced_mem.mp he).2, (induced_mem.mp he).1⟩

theorem J_subset : B.J ⊆ B.E \ B.inside := Finset.filter_subset ..

theorem J_on : On B.W B.J := fun _ he =>
  ⟨(B.E_on _ (Finset.mem_sdiff.mp (B.J_subset he)).1).1,
   Finset.mem_sym2_iff.mp (Finset.mem_filter.mp he).2⟩

/-- Equivalent endpoint test using only the excluded light vertices, given support on `S`. -/
theorem mem_J {e : Sym2 V} : e ∈ B.J ↔ e ∈ B.E ∧ e ∉ B.inside ∧ ∀ v ∈ e, v ∉ B.A := by
  constructor
  · intro h
    obtain ⟨he,hi⟩ := Finset.mem_sdiff.mp (B.J_subset h)
    exact ⟨he,hi,fun v hv => (Finset.mem_sdiff.mp ((B.J_on e h).2 v hv)).2⟩
  · rintro ⟨he,hi,h⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨he,hi⟩, Finset.mem_sym2_iff.mpr
      fun v hv => Finset.mem_sdiff.mpr ⟨(B.E_on e he).2 v hv,h v hv⟩⟩

theorem mOut_eq : B.mOut = edgeCount G B.S - edgeCount G B.D := by
  simpa only [mOut, inside, B.hE] using card_edgesOutside G B.hDS

theorem mem_bedges {e : Sym2 V} : e ∈ B.bedges ↔ ∃ y ∈ B.Y, ∃ x ∈ B.N y, s(y,x) = e :=
  cross_mem G

theorem bedges_val : B.bedges.val = ∑ y ∈ B.Y, (B.N y).val.map fun x => s(y,x) :=
  cross_val G B.disjoint_Y_A

theorem bedges_card : B.bedges.card = ∑ y ∈ B.Y, (B.N y).card :=
  card_cross G B.disjoint_Y_A

private theorem outside_edge {x y : V} (hx : x ∈ B.D) (hy : y ∈ B.Y) (ha : G.Adj x y) :
    s(x,y) ∈ B.E \ B.inside := by
  refine Finset.mem_sdiff.mpr ⟨B.hE ▸ mk_induced_mem.mpr ⟨⟨B.hDS hx, B.Y_sub_S hy⟩, ha⟩, ?_⟩
  exact fun hi => (Finset.mem_sdiff.mp hy).2 (mk_induced_mem.mp hi).1.2

theorem bedges_subset : B.bedges ⊆ B.E \ B.inside := by
  intro e he
  obtain ⟨y, hy, x, hx, rfl⟩ := B.mem_bedges.mp he
  obtain ⟨hxA, ha⟩ := Finset.mem_filter.mp hx
  exact Sym2.eq_swap ▸ B.outside_edge (B.A_sub_D hxA) hy ha.symm

theorem bedges_card_le : B.bedges.card ≤ B.mOut := Finset.card_le_card B.bedges_subset

private theorem boundary_of_outside {a b : V} (he : s(a,b) ∈ B.E \ B.inside)
    (hna : s(a,b) ∉ B.W.sym2) : s(a,b) ∈ B.bedges := by
  obtain ⟨hS, hd⟩ := Finset.mem_sdiff.mp he
  rw [B.hE] at hS
  obtain ⟨⟨has, hbs⟩, hab⟩ := mk_induced_mem.mp hS
  by_cases ha : a ∈ B.A
  · have hb : b ∉ B.D := fun hb => hd (mk_induced_mem.mpr ⟨⟨B.A_sub_D ha, hb⟩, hab⟩)
    exact B.mem_bedges.mpr ⟨b, Finset.mem_sdiff.mpr ⟨hbs,hb⟩, a,
      Finset.mem_filter.mpr ⟨ha, hab.symm⟩, Sym2.eq_swap⟩
  · have hb : b ∈ B.A := by
      by_contra hn
      exact hna (Finset.mk_mem_sym2_iff.mpr ⟨Finset.mem_sdiff.mpr ⟨has,ha⟩,
        Finset.mem_sdiff.mpr ⟨hbs,hn⟩⟩)
    have ha' : a ∉ B.D := fun ha' => hd (mk_induced_mem.mpr ⟨⟨ha',B.A_sub_D hb⟩, hab⟩)
    exact B.mem_bedges.mpr ⟨a, Finset.mem_sdiff.mpr ⟨has,ha'⟩, b,
      Finset.mem_filter.mpr ⟨hb, hab⟩, rfl⟩

theorem outside_eq : B.E \ B.inside = B.J ∪ B.bedges := by
  ext e
  constructor
  · intro he
    by_cases hw : e ∈ B.W.sym2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, hw⟩)
    · apply Finset.mem_union_right
      induction e using Sym2.ind with | h a b => exact B.boundary_of_outside he hw
  · exact fun he => (Finset.mem_union.mp he).elim (fun h => B.J_subset h) (fun h => B.bedges_subset h)

theorem disjoint_inside_J : Disjoint B.inside B.J := Finset.disjoint_sdiff.mono_right B.J_subset

theorem disjoint_inside_bedges : Disjoint B.inside B.bedges :=
  Finset.disjoint_sdiff.mono_right B.bedges_subset

theorem disjoint_J_bedges : Disjoint B.J B.bedges := by
  apply Finset.disjoint_left.mpr
  intro e he hb
  obtain ⟨y, _, x, hx, rfl⟩ := B.mem_bedges.mp hb
  exact Finset.disjoint_left.mp B.disjoint_W_A ((B.J_on _ he).2 _ (Sym2.mem_mk_right ..))
    (Finset.mem_filter.mp hx).1

/-- Exact multiset identity: no overlap is hidden by a finset union. -/
theorem edge_partition : B.E.val = B.inside.val + B.J.val + B.bedges.val := by
  rw [val_split B.inside_subset, B.outside_eq, union_val B.disjoint_J_bedges, add_assoc]

theorem outside_card : B.mOut = B.J.card + B.bedges.card := by
  rw [mOut, B.outside_eq, Finset.card_union_of_disjoint B.disjoint_J_bedges]

/-- Each edge charged to a heavy vertex has just one endpoint in `H`: the other is in `Y`.
In fact, all those edges survive in `J`. -/
theorem high_sum_le_J : ∑ x ∈ B.H, degreeInto G B.Y x ≤ B.J.card := by
  have hd := B.disjoint_Y_D.symm.mono_left (B.H_sub_X.trans B.hXD)
  rw [← card_cross G hd]
  apply Finset.card_le_card
  intro e he
  obtain ⟨x, hx, y, hy, rfl⟩ := (cross_mem G).mp he
  obtain ⟨hyY, ha⟩ := Finset.mem_filter.mp hy
  exact Finset.mem_filter.mpr ⟨B.outside_edge (B.hXD (B.H_sub_X hx)) hyY ha,
    Finset.mk_mem_sym2_iff.mpr ⟨B.H_sub_W hx, B.Y_sub_W hyY⟩⟩

theorem high_bound : B.H.card * (B.R+1) ≤ B.mOut := by
  calc
    _ = ∑ _x ∈ B.H, (B.R+1) := by simp
    _ ≤ ∑ x ∈ B.H, degreeInto G B.Y x := Finset.sum_le_sum fun _ hx => (Finset.mem_filter.mp hx).2
    _ ≤ B.J.card := B.high_sum_le_J
    _ ≤ _ := Finset.card_le_card B.J_subset

theorem low_degree {x : V} (hx : x ∈ B.A) : degreeInto G B.Y x ≤ B.R := by
  obtain ⟨hxX, hn⟩ := Finset.mem_sdiff.mp hx
  exact le_of_not_gt fun h => hn (Finset.mem_filter.mpr ⟨hxX,h⟩)

theorem N_card_le (y : V) : (B.N y).card ≤ degreeInto G B.D y := degreeInto_mono G B.A_sub_D y

/-- Bound on the number of fibers using a fixed inner label, including labels not in `A`. -/
theorem fiber_count_le (x : V) : (B.Y.filter (fun y => x ∈ B.N y)).card ≤ B.R := by
  by_cases hx : x ∈ B.A
  · apply (Finset.card_le_card (t := B.Y.filter (G.Adj x)) _).trans (B.low_degree hx)
    intro y hy
    obtain ⟨hyY,hxy⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_filter.mpr ⟨hyY,(Finset.mem_filter.mp hxy).2.symm⟩
  · have hnone : B.Y.filter (fun y => x ∈ B.N y) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun _ _ h => hx (Finset.mem_filter.mp h).1
    simp [hnone]

/-- Actual incident-edge counts (the filters also unfold to `RouteBatch.edgeDegree`). -/
theorem incident_Y {y : V} (hy : y ∈ B.Y) :
    (B.bedges.filter (fun e => y ∈ e)).card = (B.N y).card := by
  change ((cross G B.Y B.A).filter _).card = _
  rw [incident_cross G B.disjoint_Y_A hy]
  exact Finset.card_image_of_injective _ (star_inj y)

theorem incident_Y_le {y : V} (hy : y ∈ B.Y) :
    (B.bedges.filter (fun e => y ∈ e)).card ≤ degreeInto G B.D y := (B.incident_Y hy).trans_le (B.N_card_le y)

theorem incident_A {x : V} (hx : x ∈ B.A) :
    (B.bedges.filter (fun e => x ∈ e)).card = degreeInto G B.Y x := by
  change ((cross G B.Y B.A).filter _).card = _
  rw [cross_comm G, incident_cross G B.disjoint_Y_A.symm hx]
  exact Finset.card_image_of_injective _ (star_inj x)

/-- Each inner vertex (even one in the annulus) occurs in at most `R` boundary edges. -/
theorem incident_D_le {x : V} (hx : x ∈ B.D) : (B.bedges.filter (fun e => x ∈ e)).card ≤ B.R := by
  by_cases hA : x ∈ B.A
  · exact (B.incident_A hA).trans_le (B.low_degree hA)
  · have hn : B.bedges.filter (fun e => x ∈ e) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro e he hm
      obtain ⟨y, hy, a, ha, rfl⟩ := B.mem_bedges.mp he
      rcases Sym2.mem_iff.mp hm with rfl | rfl
      · exact (Finset.mem_sdiff.mp hy).2 hx
      · exact hA (Finset.mem_filter.mp ha).1
    simp [hn]

theorem high_div : B.H.card ≤ B.mOut / (B.R+1) :=
  (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr B.high_bound

theorem high_div_of_pos (hR : 0 < B.R) : B.H.card ≤ B.mOut / B.R :=
  (Nat.le_div_iff_mul_le hR).mpr ((Nat.mul_le_mul_left _ (Nat.le_succ _)).trans B.high_bound)

/-- Directly charge the count and each outside fiber to the ladder scale. -/
theorem ladder_bounds {h k z : ℕ} (lad : Ladder G B.S h k z B.X B.D) :
    z^200 * B.mOut ≤ B.S.card^2 ∧ ∀ y ∈ B.Y, (B.N y).card < B.S.card ⌈/⌉ z^200 :=
  ⟨B.mOut_eq ▸ lad.outside_edges, fun y hy => (B.N_card_le y).trans_lt
    (lad.outside_degree_lt_ceilDiv (B.Y_sub_S hy) (Finset.mem_sdiff.mp hy).2)⟩

/- Removing used boundary edges is the responsibility of the pairing step. The following
construction takes its *last*, unpaired spokes, either by leaf labels or as an edge finset. -/

/-- Inner spoke load, in the exact filter orientation used by the last-spoke router. -/
theorem port_load {F : Finset V} {port : V → V} (hF : F ⊆ B.Y)
    (hp : ∀ y ∈ F, port y ∈ B.N y) (x : V) : (F.filter (fun y => x = port y)).card ≤ B.R := by
  apply (Finset.card_le_card ?_).trans (B.fiber_count_le x)
  intro y hy
  obtain ⟨hyF, rfl⟩ := Finset.mem_filter.mp hy
  exact Finset.mem_filter.mpr ⟨hF hyF, hp y hyF⟩

theorem spokes_subset {F : Finset V} {port : V → V} (hF : F ⊆ B.Y)
    (hp : ∀ y ∈ F, port y ∈ B.N y) : (F.image fun y => s(y,port y)) ⊆ B.bedges := by
  intro e he
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp he
  exact B.mem_bedges.mpr ⟨y,hF hy,port y,hp y hy,rfl⟩

/-- No multiplicities are lost in passing from leaf labels to the spoke edge finset. -/
theorem spokes_val {F : Finset V} {port : V → V} (hF : F ⊆ B.Y)
    (hp : ∀ y ∈ F, port y ∈ B.N y) :
    (F.image (fun y => s(y,port y))).val = F.val.map (fun y => s(y,port y)) := by
  apply Finset.image_val_of_injOn
  intro y hy z hz eq
  rcases Sym2.eq_iff.mp eq with h | h
  · exact h.1
  · have hn := Finset.disjoint_left.mp B.disjoint_Y_A (hF hy)
    exact (hn (h.1 ▸ (Finset.mem_filter.mp (hp z hz)).1)).elim

/-- Convert an exact ear-extractor ledger into the finite complementary edge set; no
individual ear or pair enumeration is needed on this side of the interface. -/
theorem paired_val {F : Finset V} {port : V → V} (hF : F ⊆ B.Y)
    (hp : ∀ y ∈ F, port y ∈ B.N y) {paired : Multiset (Sym2 V)}
    (he : paired + F.val.map (fun y => s(y,port y)) = B.bedges.val) :
    (B.bedges \ F.image (fun y => s(y,port y))).val = paired := by
  rw [← B.spokes_val hF hp] at he
  exact add_left_cancel ((val_split (B.spokes_subset hF hp)).symm.trans (he.symm.trans (add_comm ..)))

/-- A nonempty surviving part has a canonical ambient vertex. The only place the fallback
`x` is used is on empty surviving parts, never at an actual port. -/
noncomputable def repAt (P : Finpartition B.X) (x : V) : V :=
  if h : (P.part x \ B.H).Nonempty then h.choose else x

private theorem part_nonempty (P : Finpartition B.X) {x : V} (hx : x ∈ B.A) :
    (P.part x \ B.H).Nonempty := ⟨x, Finset.mem_sdiff.mpr
      ⟨P.mem_part (B.A_sub_X hx), (Finset.mem_sdiff.mp hx).2⟩⟩

theorem repAt_mem (P : Finpartition B.X) {x : V} (hx : x ∈ B.A) : B.repAt P x ∈ P.part x \ B.H := by
  simpa only [repAt, dif_pos (B.part_nonempty P hx)] using (B.part_nonempty P hx).choose_spec

theorem part_repAt (P : Finpartition B.X) {x : V} (hx : x ∈ B.A) :
    P.part (B.repAt P x) = P.part x :=
  P.part_eq_of_mem (P.part_mem.mpr (B.A_sub_X hx)) (Finset.mem_sdiff.mp (B.repAt_mem P hx)).1

private theorem repAt_same (P : Finpartition B.X) {x z : V} (hx : x ∈ B.A)
    (h : P.part x = P.part z) : B.repAt P x = B.repAt P z := by
  have hn : (P.part z \ B.H).Nonempty := h ▸ B.part_nonempty P hx
  simp only [repAt, h, dif_pos hn]

theorem allowed_subset (P : Finpartition B.X) (r : V) : P.part r \ B.H ⊆ B.A :=
  Finset.sdiff_subset_sdiff (P.part_subset r) (Finset.Subset.refl _)

/-- Exactly the representatives of parts touched by last spokes; a part may be all heavy
or unused and need not be represented. -/
noncomputable def representatives (P : Finpartition B.X) (F : Finset V) (port : V → V) : Finset V :=
  F.image fun y => B.repAt P (port y)

theorem representatives_sub (P : Finpartition B.X) {F : Finset V} {port : V → V}
    (hp : ∀ y ∈ F, port y ∈ B.N y) : B.representatives P F port ⊆ B.A := by
  intro r hr
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hr
  exact B.allowed_subset P _ (B.repAt_mem P (Finset.mem_filter.mp (hp y hy)).1)

theorem representatives_inj (P : Finpartition B.X) {F : Finset V} {port : V → V}
    (hp : ∀ y ∈ F, port y ∈ B.N y) : Set.InjOn P.part (B.representatives P F port) := by
  intro r hr s hs h
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hr
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hs
  have hy' := (Finset.mem_filter.mp (hp y hy)).1
  have hz' := (Finset.mem_filter.mp (hp z hz)).1
  exact B.repAt_same P hy' ((B.part_repAt P hy').symm.trans (h.trans (B.part_repAt P hz')))

theorem representatives_card (P : Finpartition B.X) {F : Finset V} {port : V → V}
    (hp : ∀ y ∈ F, port y ∈ B.N y) : (B.representatives P F port).card ≤ P.parts.card :=
  Finset.card_le_card_of_injOn P.part
    (fun _ hr => P.part_mem.mpr (B.A_sub_X (B.representatives_sub P hp hr))) (B.representatives_inj P hp)

/-- Construct `ClusterLift.Model` directly from leaf labels. There is **no** requirement
to form an edge finset and decode it again. Use `K := P.part` in the last-spoke router. -/
noncomputable def model (P : Finpartition B.X) (F : Finset V) (port : V → V) (hF : F ⊆ B.Y)
    (hp : ∀ y ∈ F, port y ∈ B.N y) : Model V where
  W := B.W
  T := B.representatives P F port
  F := F
  J := B.J
  rep := fun y => B.repAt P (port y)
  port := port
  C := fun r => P.part r \ B.H
  leaves := hF.trans B.Y_sub_W
  separate := B.disjoint_W_A.mono_right (B.representatives_sub P hp)
  reps := fun _ hy => Finset.mem_image_of_mem _ hy
  ports := fun y hy => by
    have hx := (Finset.mem_filter.mp (hp y hy)).1
    rw [B.part_repAt P hx]
    exact Finset.mem_sdiff.mpr ⟨P.mem_part (B.A_sub_X hx), (Finset.mem_sdiff.mp hx).2⟩
  outside := fun r _ => B.disjoint_W_A.mono_right (B.allowed_subset P r)
  clusters := fun _ hr _ hs hne =>
    (P.disjoint (P.part_mem.mpr (B.A_sub_X (B.representatives_sub P hp hr)))
      (P.part_mem.mpr (B.A_sub_X (B.representatives_sub P hp hs)))
      (fun heq => hne (B.representatives_inj P hp hr hs heq))).mono Finset.sdiff_subset Finset.sdiff_subset
  ordinary := fun e he => (B.J_on e he).2

/-- Packet recording the identification of a last-spoke model with its ambient dense
node, deliberately independent of how the last spokes were obtained. -/
structure ModelPacket (P : Finpartition B.X) (F : Finset V) (port : V → V) (M : Model V) : Prop where
  W_eq : M.W = B.W
  J_eq : M.J = B.J
  F_eq : M.F = F
  port_eq : M.port = port
  leaves_Y : F ⊆ B.Y
  ports_N : ∀ y ∈ F, port y ∈ B.N y
  C_eq : ∀ r, M.C r = P.part r \ B.H
  rep_part : ∀ y ∈ F, P.part (M.rep y) = P.part (port y)
  reps_A : M.T ⊆ B.A
  reps_bound : M.T.card ≤ P.parts.card

/-- The model exists also for `F = ∅` or `V` empty: no pointless representative (and
in particular no fresh vertex outside the type) is introduced. -/
theorem model_packet (P : Finpartition B.X) (F : Finset V) (port : V → V) (hF : F ⊆ B.Y)
    (hp : ∀ y ∈ F, port y ∈ B.N y) : B.ModelPacket P F port (B.model P F port hF hp) :=
  ⟨rfl, rfl, rfl, rfl, hF, hp, fun _ => rfl, fun y hy => B.part_repAt P (Finset.mem_filter.mp (hp y hy)).1,
   B.representatives_sub P hp, B.representatives_card P hp⟩

namespace ModelPacket

variable {B} {P : Finpartition B.X} {F : Finset V} {port : V → V} {M : Model V}
variable (q : B.ModelPacket P F port M)
include q

theorem heavy_outside : B.H ⊆ M.W := q.W_eq ▸ B.H_sub_W

theorem full_mem {r : V} (hr : r ∈ M.T) : P.part r ∈ P.parts := P.part_mem.mpr (B.A_sub_X (q.reps_A hr))

theorem representative_mem {r : V} (hr : r ∈ M.T) : r ∈ M.C r := by
  rw [q.C_eq]
  exact Finset.mem_sdiff.mpr ⟨P.mem_part (B.A_sub_X (q.reps_A hr)), (Finset.mem_sdiff.mp (q.reps_A hr)).2⟩

theorem cluster_at_port {y : V} (hy : y ∈ F) : M.C (M.rep y) = P.part (port y) \ B.H := by
  rw [q.C_eq, q.rep_part y hy]

theorem cluster_sub (r : V) : M.C r ⊆ B.A := q.C_eq r ▸ B.allowed_subset P r

/-- Two leaves have the same representative exactly when their ports belong to the same part. -/
theorem rep_eq_iff {y z : V} (hy : y ∈ F) (hz : z ∈ F) :
    M.rep y = M.rep z ↔ P.part (port y) = P.part (port z) := by
  constructor
  · intro h
    rw [← q.rep_part y hy, ← q.rep_part z hz, h]
  · intro h
    by_contra hn
    have hyr := M.reps y (q.F_eq ▸ hy)
    have hzr := M.reps z (q.F_eq ▸ hz)
    have hc : M.C (M.rep y) = M.C (M.rep z) := by rw [q.cluster_at_port hy, q.cluster_at_port hz, h]
    have hm := q.representative_mem hyr
    exact Finset.disjoint_left.mp (M.clusters _ hyr _ hzr hn) hm (hc ▸ hm)

theorem actual_eq : M.actualEdges = B.J ∪ F.image (fun y => s(y,port y)) := by
  rw [Model.actualEdges, q.J_eq, q.F_eq, q.port_eq]

theorem quotient_on : On (M.W ∪ M.T) M.quotientEdges :=
  M.quotientEdges_on (fun e he => (B.J_on e (q.J_eq ▸ he)).1)

theorem load (x : V) : (M.F.filter (fun y => x = M.port y)).card ≤ B.R := by
  rw [q.F_eq, q.port_eq]
  exact B.port_load q.leaves_Y q.ports_N x

theorem leaf_count : M.F.card ≤ B.S.card := q.F_eq ▸ Finset.card_le_card (q.leaves_Y.trans B.Y_sub_S)

theorem ground_subset : M.W ∪ M.T ⊆ B.S :=
  Finset.union_subset (q.W_eq ▸ B.W_sub_S) ((q.reps_A.trans B.A_sub_X).trans B.X_sub_S)

theorem ground_le : (M.W ∪ M.T).card ≤ B.S.card - B.X.card + B.H.card + P.parts.card := by
  rw [Finset.card_union_of_disjoint M.separate, q.W_eq, B.W_card]
  exact Nat.add_le_add_left q.reps_bound _

theorem ground_le_of_parts {t : ℕ} (ht : P.parts.card ≤ t) :
    (M.W ∪ M.T).card ≤ B.S.card - B.X.card + B.H.card + t := q.ground_le.trans (Nat.add_le_add_left ht _)

end ModelPacket

/-- The `Y` endpoints of a family of boundary edges. -/
def leavesOf (f : Finset (Sym2 V)) : Finset V := B.Y.filter fun y => ∃ x ∈ B.N y, s(y,x) ∈ f

/-- Decode one adjacent port. Off the leaves the value `y` itself suffices. -/
noncomputable def portOf (f : Finset (Sym2 V)) (y : V) : V :=
  if h : ∃ x ∈ B.N y, s(y,x) ∈ f then h.choose else y

theorem leavesOf_subset (f : Finset (Sym2 V)) : B.leavesOf f ⊆ B.Y := Finset.filter_subset ..

theorem portOf_spec {f : Finset (Sym2 V)} {y : V} (hy : y ∈ B.leavesOf f) :
    B.portOf f y ∈ B.N y ∧ s(y,B.portOf f y) ∈ f := by
  have h := (Finset.mem_filter.mp hy).2
  simpa only [portOf, dif_pos h] using h.choose_spec

/-- Recover the last-spoke representation from an already pared edge set. The uniqueness
condition is **one edge per `y` in total**, not one per cluster. -/
theorem pared {f : Finset (Sym2 V)} (hf : f ⊆ B.bedges)
    (hone : ∀ y ∈ B.Y, (f.filter (fun e => y ∈ e)).card ≤ 1) :
    B.leavesOf f ⊆ B.Y ∧ (∀ y ∈ B.leavesOf f, B.portOf f y ∈ B.N y) ∧
      f = (B.leavesOf f).image (fun y => s(y,B.portOf f y)) := by
  refine ⟨B.leavesOf_subset f, fun _ hy => (B.portOf_spec hy).1, Finset.ext fun e => ?_⟩
  constructor
  · intro he
    obtain ⟨y,hy,x,hx,rfl⟩ := B.mem_bedges.mp (hf he)
    have hl : y ∈ B.leavesOf f := Finset.mem_filter.mpr ⟨hy,x,hx,he⟩
    exact Finset.mem_image.mpr ⟨y,hl,Finset.card_le_one_iff.mp (hone y hy)
      (Finset.mem_filter.mpr ⟨(B.portOf_spec hl).2,Sym2.mem_mk_left ..⟩)
      (Finset.mem_filter.mpr ⟨he,Sym2.mem_mk_left ..⟩)⟩
  · intro he
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp he
    exact (B.portOf_spec hy).2

/-- Edge-input version of `model`. Correct recovery of `f` is certified by `modelOfSpokes_packet`. -/
noncomputable def modelOfSpokes (P : Finpartition B.X) (f : Finset (Sym2 V)) : Model V :=
  B.model P (B.leavesOf f) (B.portOf f) (B.leavesOf_subset f) (fun _ hy => (B.portOf_spec hy).1)

theorem modelOfSpokes_packet (P : Finpartition B.X) {f : Finset (Sym2 V)} (hf : f ⊆ B.bedges)
    (hone : ∀ y ∈ B.Y, (f.filter (fun e => y ∈ e)).card ≤ 1) :
    B.ModelPacket P (B.leavesOf f) (B.portOf f) (B.modelOfSpokes P f) ∧
      (B.modelOfSpokes P f).actualEdges = B.J ∪ f := by
  have q : B.ModelPacket P (B.leavesOf f) (B.portOf f) (B.modelOfSpokes P f) :=
    B.model_packet _ _ _ _ _
  exact ⟨q, by rw [q.actual_eq, ← (B.pared hf hone).2.2]⟩

/- The internal reservoir may lose an arbitrary set of edges. For the additive partition,
first-phase uses must lie in `inside`, and second-phase uses in the *remaining* reservoir. -/

def reservoir (used : Finset (Sym2 V)) : Finset (Sym2 V) := B.inside \ used

/-- Residual routing/near-dense graph on the same ambient type. -/
abbrev residualGraph (used : Finset (Sym2 V)) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet ((B.reservoir used : Finset _) : Set (Sym2 V))

theorem reservoir_on (used : Finset (Sym2 V)) : On B.D (B.reservoir used) :=
  fun e he => B.inside_on e (Finset.mem_sdiff.mp he).1

theorem reservoir_induced (used : Finset (Sym2 V)) :
    inducedEdges (B.residualGraph used) B.D = B.reservoir used :=
  inducedEdges_fromEdgeSet B.D _ (B.reservoir_on used)

theorem residual_adj {used : Finset (Sym2 V)} {a b : V} :
    (B.residualGraph used).Adj a b ↔ s(a,b) ∈ B.reservoir used :=
  ⟨fun h => h.1, fun he => ⟨he, fun h => (B.reservoir_on used _ he).1 (Sym2.mk_isDiag_iff.mpr h)⟩⟩

theorem residual_adj_on_D {used : Finset (Sym2 V)} {a b : V} (ha : a ∈ B.D) (hb : b ∈ B.D) :
    (B.residualGraph used).Adj a b ↔ G.Adj a b ∧ s(a,b) ∉ used := by
  rw [B.residual_adj, reservoir, Finset.mem_sdiff]
  simp only [inside, mk_induced_mem, ha, hb, true_and]

theorem reservoir_step (U₁ U₂ : Finset (Sym2 V)) : B.reservoir U₁ \ U₂ = B.reservoir (U₁ ∪ U₂) := by
  ext e
  simp only [reservoir, Finset.mem_sdiff, Finset.mem_union]
  tauto

/-- Support for an arbitrary first-phase router whose used edges are graph edges internal
to individual full parts. This implies that every vertex outside `X` loses no such edge. -/
theorem used_subset_X (P : Finpartition B.X) {U : Finset (Sym2 V)}
    (hs : ∀ e ∈ U, e ∈ G.edgeSet ∧ ∃ C ∈ P.parts, ∀ v ∈ e, v ∈ C) : U ⊆ inducedEdges G B.X := by
  intro e he
  obtain ⟨hg,C,hC,hv⟩ := hs e he
  exact induced_mem.mpr ⟨fun v h => P.subset hC (hv v h),hg⟩

/-- On a route in the model, *both* ends of *every* used edge are inner vertices. -/
theorem ModelPacket.used_vertices {B : Setup G} {P : Finpartition B.X} {F : Finset V} {port : V → V} {M : Model V}
    (q : B.ModelPacket P F port M) {reqs : List (Req V)} {mid : Req V → List V}
    (hp : M.Paths reqs mid) {e : Sym2 V} (he : e ∈ M.used reqs mid) : ∀ v ∈ e, v ∈ B.X := by
  obtain ⟨i,_,_,hin⟩ := hp.inside_used he
  exact fun v hv => B.A_sub_X (q.cluster_sub i.r (hin v hv))

/-- Finset version consuming the support information returned by `SpokeRouter.liftAllowed`:
use `hs := fun e he => (support e he).2`. It is false for an *arbitrary* subset of the
reservoir without the cluster-support premise, since `D` may properly contain `X`. -/
theorem ModelPacket.used_subset_X {B : Setup G} {P : Finpartition B.X} {F : Finset V} {port : V → V} {M : Model V}
    (q : B.ModelPacket P F port M) {U used : Finset (Sym2 V)} (hu : U ⊆ B.reservoir used)
    (hs : ∀ e ∈ U, ∃ r ∈ M.T, ∀ v ∈ e, v ∈ M.C r) : U ⊆ inducedEdges G B.X := by
  intro e he
  obtain ⟨r,_,hin⟩ := hs e he
  exact induced_mem.mpr ⟨fun v hv => B.A_sub_X (q.cluster_sub r (hin v hv)),
    (induced_mem.mp (Finset.mem_sdiff.mp (hu he)).1).2⟩

omit [DecidableEq V] in
theorem on_X_of_subset {U : Finset (Sym2 V)} (hu : U ⊆ inducedEdges G B.X) : On B.X U := fun _ he =>
  ⟨G.not_isDiag_of_mem_edgeSet (induced_mem.mp (hu he)).2, (induced_mem.mp (hu he)).1⟩

/-- All first-phase uses and last-spoke uses are paid for by the inside graph exactly once. -/
theorem inside_ledger {U₁ U₂ : Finset (Sym2 V)} (h₁ : U₁ ⊆ B.inside) (h₂ : U₂ ⊆ B.reservoir U₁) :
    B.inside.val = U₁.val + U₂.val + (B.reservoir (U₁ ∪ U₂)).val := by
  calc
    B.inside.val = U₁.val + (B.reservoir U₁).val := val_split h₁
    _ = _ := by rw [val_split h₂, B.reservoir_step, add_assoc]

/-- Finite edge ledger for the full original graph. The three terms are, in order:
paired boundary plus its routes; ordinary edges plus last spokes plus their routes;
all unspent internal edges, *not* a smaller ad hoc subset. -/
theorem final_accounting {f U₁ U₂ : Finset (Sym2 V)} (hf : f ⊆ B.bedges)
    (h₁ : U₁ ⊆ B.inside) (h₂ : U₂ ⊆ B.reservoir U₁) :
    B.E.val = ((B.bedges \ f) ∪ U₁).val + (B.J ∪ f ∪ U₂).val + (B.reservoir (U₁ ∪ U₂)).val := by
  have h₂' : U₂ ⊆ B.inside := h₂.trans Finset.sdiff_subset
  have d₁ : Disjoint (B.bedges \ f) U₁ := B.disjoint_inside_bedges.symm.mono Finset.sdiff_subset h₁
  have d₂ : Disjoint (B.J ∪ f) U₂ := Finset.disjoint_union_left.mpr
    ⟨B.disjoint_inside_J.symm.mono_right h₂', B.disjoint_inside_bedges.symm.mono hf h₂'⟩
  rw [B.edge_partition, B.inside_ledger h₁ h₂, val_split hf, union_val d₁, union_val d₂,
    union_val (B.disjoint_J_bedges.mono_right hf)]
  ac_rfl

/-- No overlap across the three final packets; follows from the multiset identity and
simplicity of the original finset, not from their (possibly overlapping!) vertex sets. -/
theorem final_disjoint {f U₁ U₂ : Finset (Sym2 V)} (hf : f ⊆ B.bedges)
    (h₁ : U₁ ⊆ B.inside) (h₂ : U₂ ⊆ B.reservoir U₁) :
    Disjoint (B.bedges \ f ∪ U₁) (B.J ∪ f ∪ U₂) ∧
    Disjoint (B.bedges \ f ∪ U₁) (B.reservoir (U₁ ∪ U₂)) ∧
    Disjoint (B.J ∪ f ∪ U₂) (B.reservoir (U₁ ∪ U₂)) := by
  have hn := B.E.nodup
  rw [B.final_accounting hf h₁ h₂, Multiset.nodup_add, Multiset.nodup_add, Multiset.disjoint_add_left] at hn
  exact ⟨Finset.disjoint_val.mp hn.1.2.2, Finset.disjoint_val.mp hn.2.2.1, Finset.disjoint_val.mp hn.2.2.2⟩

namespace ModelPacket

variable {B} {P : Finpartition B.X} {F : Finset V} {port : V → V} {M : Model V} (q : B.ModelPacket P F port M)
include q

/-- Direct-label ledger: the pairing result is a **multiset**, as in `EarExtract.edges_partition`.
No separate disjointness proof or choice of representatives is required from that module. -/
theorem accounting {paired : Multiset (Sym2 V)}
    (he : paired + F.val.map (fun y => s(y,port y)) = B.bedges.val)
    {U₁ U₂ : Finset (Sym2 V)} (h₁ : U₁ ⊆ B.inside) (h₂ : U₂ ⊆ B.reservoir U₁) :
    B.E.val = (paired + U₁.val) + (M.actualEdges ∪ U₂).val + (B.reservoir (U₁ ∪ U₂)).val := by
  have h := B.final_accounting (B.spokes_subset q.leaves_Y q.ports_N) h₁ h₂
  rw [union_val (B.disjoint_inside_bedges.symm.mono Finset.sdiff_subset h₁),
    B.paired_val q.leaves_Y q.ports_N he, ← q.actual_eq] at h
  exact h

/-- Plug the two completed routing partitions and a partition of the final reservoir into
the kernel. The last-spoke lift does not incur a second charge for quotient transitions. -/
theorem glue {paired : Multiset (Sym2 V)}
    (he : paired + F.val.map (fun y => s(y,port y)) = B.bedges.val)
    {U₁ U₂ : Finset (Sym2 V)} (h₁ : U₁ ⊆ B.inside) (h₂ : U₂ ⊆ B.reservoir U₁)
    {k₁ k₂ k₃ : ℕ} (p₁ : Part (paired + U₁.val) k₁) (p₂ : Part (M.actualEdges ∪ U₂).val k₂)
    (p₃ : Part (B.reservoir (U₁ ∪ U₂)).val k₃) : Part B.E.val (k₁ + k₂ + k₃) := by
  rw [q.accounting he h₁ h₂]
  exact (p₁.add p₂).add p₃

end ModelPacket
end Setup
end EG.DenseBoundary
