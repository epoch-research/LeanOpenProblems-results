import Submission.Proof.Work.PolarForest32
import Submission.Proof.Work.CanonicalBill
import Submission.Proof.Work.PolarCanonical5
import Submission.Proof.Work.RealCoordRank
import Submission.Proof.Work.RQEUniversal

/-! # Chosen chart masks and finite-witness bills on original polar flags

`Assignment.choose` uses existence only on the selected finite edge set. `root k` is a
sample on a **filter of the original pairs**, not on triples of labels and witnesses.
Its witness map can be many-to-one. Restriction to a wall retains this map.
-/

noncomputable section
namespace Erdos1083.WittCover5
open Finset PolarForest32 PolarClaims5

/- A finite partition by names defined only on actual members. -/
namespace Named
variable {α κ : Type*} (E : Finset α)

open Classical in
/-- A filter with a predicate that need not even be defined off `E`. -/
def keep (p : E → Prop) : Finset α := E.filter fun x ↦ ∃ h : x ∈ E, p ⟨x, h⟩

theorem mem_keep {p : E → Prop} {x : α} : x ∈ keep E p ↔ ∃ h : x ∈ E, p ⟨x, h⟩ := by
  classical
  exact ⟨fun h ↦ (mem_filter.mp h).2, fun ⟨h, hp⟩ ↦ mem_filter.mpr ⟨h, h, hp⟩⟩

def part (name : E → κ) (k : κ) := keep E fun e ↦ name e = k

variable {E} {name : E → κ} {k l : κ} {x : α}

theorem mem_part : x ∈ part E name k ↔ ∃ h : x ∈ E, name ⟨x, h⟩ = k := mem_keep E

theorem part_subset : part E name k ⊆ E := fun _ h ↦ (mem_part.mp h).choose

theorem disjoint (h : k ≠ l) : Disjoint (part E name k) (part E name l) := by
  refine disjoint_left.mpr fun _ hk hl ↦ ?_
  obtain ⟨_, h₁⟩ := mem_part.mp hk
  obtain ⟨_, h₂⟩ := mem_part.mp hl
  exact h (h₁.symm.trans h₂)

theorem union_eq [DecidableEq α] (A : Finset κ) (covered : ∀ e, name e ∈ A) : A.biUnion (part E name) = E := by
  ext x
  constructor
  · intro h
    obtain ⟨_, _, hx⟩ := mem_biUnion.mp h
    exact part_subset hx
  · intro hx
    exact mem_biUnion.mpr ⟨_, covered ⟨x, hx⟩, mem_part.mpr ⟨hx, rfl⟩⟩

theorem sum_card (A : Finset κ) (covered : ∀ e, name e ∈ A) :
    ∑ k ∈ A, (part E name k).card = E.card := by
  classical
  rw [← card_biUnion (fun _ _ _ _ h ↦ disjoint h), union_eq A covered]

/-- Forgetting the name just returns the original member; every member has one tag. -/
def partitionEquiv (E : Finset α) (name : E → κ) : ((k : κ) × ↥(part E name k)) ≃ E where
  toFun p := ⟨p.2.val, part_subset p.2.property⟩
  invFun e := ⟨name e, ⟨e.val, mem_part.mpr ⟨e.property, rfl⟩⟩⟩
  left_inv := by
    rintro ⟨k, x, hx⟩
    obtain ⟨_, rfl⟩ := mem_part.mp hx
    rfl
  right_inv _ := rfl

end Named

variable {a b H : ℕ} {F : Family a b} {i : F.ι}

abbrev Point (H : ℕ) := Fin H → ℝ

/-- Endpoint queries are on **members of the parent colors**. Empty traces are allowed,
including for labels outside a chart domain. `W` is the actual decoded witness locus. -/
structure Chart (F : Family a b) (i : F.ι) (H : ℕ) where
  W : Set (Point H)
  redSite : F.X i → Set (Point H)
  blueSite : F.Y i → Set (Point H)

/-- Read the two original labels; no coordinate map on a Cartesian square is required. -/
def labels {E : Finset (F.Pair i)} (hE : E ⊆ F.flags i) : E ↪ (F.X i × F.Y i) where
  toFun e :=
    let h := mem_product.mp (F.flags_sub i (hE e.property))
    (⟨e.val.1, h.1⟩, ⟨e.val.2, h.2⟩)
  inj' := by
    intro e f h
    exact Subtype.ext (congrArg (fun p ↦ (p.1.val, p.2.val)) h)

abbrev Chart.Hit (c : Chart F i H) (p : F.X i × F.Y i) (w : Point H) : Prop :=
  w ∈ c.W ∧ w ∈ c.redSite p.1 ∧ w ∈ c.blueSite p.2

/-- A single chart with a typed witness on precisely its selected original pairs. -/
structure Sample (c : Chart F i H) where
  E : Finset (F.Pair i)
  eligible : E ⊆ F.flags i
  point : E → Point H
  hit : ∀ e, c.Hit (labels eligible e) (point e)

namespace Sample
variable {c : Chart F i H} (s : Sample c)

open Classical in
/-- The image sample can be smaller than the edge set. It is not the counting measure. -/
def points : Finset (Point H) := s.E.attach.image s.point

theorem point_mem (e : s.E) : s.point e ∈ s.points := by
  classical exact mem_image_of_mem _ (mem_attach _ _)

theorem points_sub : ↑s.points ⊆ c.W := by
  classical
  rintro _ hw
  obtain ⟨e, _, rfl⟩ := mem_image.mp hw
  exact (s.hit e).1

/-- Use this to pass to an arbitrary submask (e.g. a low arm) without reselecting. -/
def restrict (S : Finset (F.Pair i)) (hS : S ⊆ s.E) : Sample c where
  E := S
  eligible := hS.trans s.eligible
  point e := s.point ⟨e.val, hS e.property⟩
  hit e := s.hit ⟨e.val, hS e.property⟩

end Sample

/-- Intersect the decoded wall, not merely a label or a chart index. -/
def Chart.onWall (c : Chart F i H) (V : Set (Point H)) : Chart F i H := {c with W := c.W ∩ V}

/-- Keep just the edges whose *previously chosen* points lie on the new wall. -/
def Sample.onWall {c : Chart F i H} (s : Sample c) (V : Set (Point H)) : Sample (c.onWall V) := by
  let S := Named.keep s.E fun e ↦ s.point e ∈ V
  have h (e : S) := (Named.mem_keep s.E).mp e.property
  exact ⟨S, fun x hx ↦ s.eligible (h ⟨x, hx⟩).choose,
    fun e ↦ s.point ⟨e.val, (h e).choose⟩, fun e ↦
      let he := s.hit ⟨e.val, (h e).choose⟩
      ⟨⟨he.1, (h e).choose_spec⟩, he.2⟩⟩

theorem Sample.mem_onWall {c : Chart F i H} (s : Sample c) (V : Set (Point H)) {x : F.Pair i} :
    x ∈ (s.onWall V).E ↔ ∃ h : x ∈ s.E, s.point ⟨x, h⟩ ∈ V := Named.mem_keep _

theorem Sample.point_onWall {c : Chart F i H} (s : Sample c) (V : Set (Point H)) (e : (s.onWall V).E) :
    (s.onWall V).point e = s.point ⟨e.val, ((s.mem_onWall V).mp e.property).choose⟩ := rfl

section Choose
variable {κ : Type*} {C : κ → Chart F i H} {E : Finset (F.Pair i)} {hE : E ⊆ F.flags i}

/-- One name and one witness per original edge. In particular `κ` need not be inhabited.
If geometry has already made choices, use this constructor rather than choosing again. -/
structure Assignment (C : κ → Chart F i H) (E : Finset (F.Pair i)) (hE : E ⊆ F.flags i) where
  tag : E → κ
  point : E → Point H
  hit : ∀ e, (C (tag e)).Hit (labels hE e) (point e)

namespace Assignment

def choose (exists_hit : ∀ e : E, ∃ k w, (C k).Hit (labels hE e) w) : Assignment C E hE where
  tag e := (exists_hit e).choose
  point e := (exists_hit e).choose_spec.choose
  hit e := (exists_hit e).choose_spec.choose_spec

variable (g : Assignment C E hE)

abbrev mask (k : κ) := Named.part E g.tag k

theorem mem_mask {k : κ} {p : F.Pair i} : p ∈ g.mask k ↔ ∃ h : p ∈ E, g.tag ⟨p, h⟩ = k := Named.mem_part

theorem eligible (k : κ) : g.mask k ⊆ F.flags i := Named.part_subset.trans hE

theorem disjoint {k l : κ} (h : k ≠ l) : Disjoint (g.mask k) (g.mask l) := Named.disjoint h

open Classical in
theorem cover [Fintype κ] : univ.biUnion g.mask = E := Named.union_eq (name := g.tag) _ fun _ ↦ mem_univ _

theorem sum_card [Fintype κ] : ∑ k, (g.mask k).card = E.card := Named.sum_card _ fun _ ↦ mem_univ _

/-- Bijective on original edge identities, *not* injective on witness coordinates. -/
abbrev partition := Named.partitionEquiv E g.tag

def originalEmbedding : ((k : κ) × ↥(g.mask k)) ↪ F.Pair i :=
  g.partition.toEmbedding.trans (Function.Embedding.subtype _)

@[simp] theorem originalEmbedding_apply (k : κ) (e : g.mask k) : g.originalEmbedding ⟨k, e⟩ = e.val := rfl

/-- The exact input for a single-chart witness cut: raw mask, eligibility, typed samples,
and a proof of membership in *both* traces on this chart at the same point. -/
def root (k : κ) : Sample (C k) where
  E := g.mask k
  eligible := g.eligible k
  point e := g.point ⟨e.val, Named.part_subset e.property⟩
  hit e := by
    obtain ⟨h, hk⟩ := g.mem_mask.mp e.property
    have he := g.hit ⟨e.val, h⟩
    rw [hk] at he
    exact he

end Assignment
end Choose

/-- Soundness is only a test on the finite labels at a **common point of this wall**.
There is no assertion about a red at one witness and a blue at another. -/
def Chart.Sound (c : Chart F i H) (Rel : F.Left i → F.Right i → Prop) : Prop :=
  ∀ w ∈ c.W, ∀ (x : F.X i) (y : F.Y i), w ∈ c.redSite x → w ∈ c.blueSite y → Rel x.val y.val

variable {Rel : F.Left i → F.Right i → Prop} {c : Chart F i H}

theorem Chart.Sound.onWall (hc : c.Sound Rel) (V : Set (Point H)) : (c.onWall V).Sound Rel :=
  fun w hw ↦ hc w hw.1

/-- A price for arbitrary selected original flags whose crossed endpoints pass the test.
This callback is invoked separately on each fiber, never on the entire mask by default. -/
def RectangleBill (F : Family a b) (i : F.ι) (Rel : F.Left i → F.Right i → Prop) (cost : ℝ) : Prop :=
  ∀ K : Finset (F.Pair i), K ⊆ F.flags i → (∀ p ∈ K, ∀ q ∈ K, Rel p.1 q.2) → (K.card : ℝ) ≤ cost

namespace Sample
variable (s : Sample c)

/-- A no-witness result for the *decoded current wall* excludes this pair from the mask.
The converse need not hold: the same pair could be eligible on several charts. -/
theorem not_mem_of_no_hit (x : F.X i) (y : F.Y i) (hn : ¬ ∃ w, c.Hit (x, y) w) : (x.val, y.val) ∉ s.E :=
  fun h ↦ hn ⟨_, s.hit ⟨(x.val, y.val), h⟩⟩

abbrev site (e : s.E) : c.W := ⟨s.point e, (s.hit e).1⟩

/-- An actual finite list on `W` suffices; no bound on the unvisited locus is needed. -/
theorem points_le_named (A : Finset c.W) (covers : ∀ e, s.site e ∈ A) : s.points.card ≤ A.card := by
  classical
  calc s.points.card ≤ (A.map (Function.Embedding.subtype _)).card := by
         apply card_le_card
         intro w hw
         obtain ⟨e, _, rfl⟩ := mem_image.mp hw
         exact mem_map.mpr ⟨s.site e, covers e, rfl⟩
       _ = _ := card_map _

theorem points_le_wall (hW : c.W.Finite) : s.points.card ≤ c.W.ncard := by
  rw [Set.ncard_eq_toFinset_card _ hW]
  exact card_le_card fun _ hw ↦ hW.mem_toFinset.mpr (s.points_sub hw)

abbrev fiber (w : Point H) := Named.part s.E s.point w

theorem mem_fiber {p : F.Pair i} {w : Point H} : p ∈ s.fiber w ↔ ∃ h : p ∈ s.E, s.point ⟨p, h⟩ = w :=
  Named.mem_part

theorem fiber_disjoint {u v : Point H} (h : u ≠ v) : Disjoint (s.fiber u) (s.fiber v) := Named.disjoint h

open Classical in
theorem union_fiber : s.points.biUnion s.fiber = s.E := Named.union_eq _ s.point_mem

theorem sum_card_fiber : ∑ w ∈ s.points, (s.fiber w).card = s.E.card := Named.sum_card _ s.point_mem

/-- All crossed pairs in one witness fiber pass the underlying original incidence test,
including crossed pairs not selected into `s.E`. -/
theorem fiber_cross (sound : c.Sound Rel) (w : Point H) : ∀ p ∈ s.fiber w, ∀ q ∈ s.fiber w, Rel p.1 q.2 := by
  intro p hp q hq
  obtain ⟨h, he⟩ := s.mem_fiber.mp hp
  obtain ⟨h', he'⟩ := s.mem_fiber.mp hq
  have h₁ := s.hit ⟨p, h⟩
  have h₂ := s.hit ⟨q, h'⟩
  rw [he] at h₁
  rw [he'] at h₂
  exact sound w h₁.1 _ _ h₁.2.1 h₂.2.2

open Classical in
/-- The full rectangle generated by this fiber, in the original endpoint spaces.
Rectangles for distinct witnesses need not be disjoint; the *fibers* are. -/
def rectangle (w : Point H) : Finset (F.Pair i) := (s.fiber w).image Prod.fst ×ˢ (s.fiber w).image Prod.snd

theorem rectangle_valid (sound : c.Sound Rel) {w : Point H} {p : F.Pair i} (hp : p ∈ s.rectangle w) :
    p.1 ∈ F.X i ∧ p.2 ∈ F.Y i ∧ Rel p.1 p.2 := by
  classical
  obtain ⟨hx, hy⟩ := mem_product.mp hp
  obtain ⟨x, h₁, ex⟩ := mem_image.mp hx
  obtain ⟨y, h₂, ey⟩ := mem_image.mp hy
  rw [← ex, ← ey]
  have labels_mem (z : F.Pair i) (hz : z ∈ s.fiber w) := mem_product.mp (F.flags_sub i (s.eligible (Named.part_subset hz)))
  exact ⟨(labels_mem x h₁).1, (labels_mem y h₂).2, s.fiber_cross sound w x h₁ y h₂⟩

/-- Finite-witness (in particular zero-dimensional) gate. Card bounds on `W` come
from geometry; this lemma only pays the actual distinct chosen witnesses. -/
theorem zero_bill {cost : ℝ} (sound : c.Sound Rel) (bill : RectangleBill F i Rel cost) (hcost : 0 ≤ cost)
    {Z : ℕ} (hZ : s.points.card ≤ Z) : (s.E.card : ℝ) ≤ Z * cost := by
  have sum_eq : (s.E.card : ℝ) = ∑ w ∈ s.points, ((s.fiber w).card : ℝ) := by exact_mod_cast s.sum_card_fiber.symm
  calc (s.E.card : ℝ) = _ := sum_eq
       _ ≤ ∑ _w ∈ s.points, cost := sum_le_sum fun w _ ↦
         bill _ (Named.part_subset.trans s.eligible) (s.fiber_cross sound w)
       _ = s.points.card * cost := by simp [nsmul_eq_mul]
       _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hZ) hcost

end Sample

section Term
open QuadraticMap
variable {P B e f : ℕ} {m : Mode} {ε : ℝ}

/-- The actual compressed rectangle price, in either mode, at the *parent* radius. -/
theorem term_bill (he : e < P) (hf : f < B) (hε : 0 ≤ ε) (i : TermInput RealCanon m P B e f) :
    RectangleBill (termFamily RealCanon m P B e f) i Annihilates (2 * price (P-e) (B-f) i.R ε) := by
  intro S hS cross
  have hc := CanonicalBill.term_rectangle he hf i.R_one ⟨associated_isSymm ℝ i.A.Q⟩ i.hdim i.hX i.hY S
    (hS.trans ((termFamily RealCanon m P B e f).flags_sub i)) cross
  have hR : (1 : ℝ) ≤ i.R := by exact_mod_cast i.R_one
  let k := (P-e)+(B-f)-1
  calc (S.card : ℝ) ≤ 2 * (i.R : ℝ)^k := by exact_mod_cast hc
       _ = 2 * (i.R : ℝ)^(k : ℝ) := by rw [Real.rpow_natCast]
       _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hR (le_add_of_nonneg_right hε)) zero_le_two

variable {i : TermInput RealCanon m P B e f} {c : Chart (termFamily RealCanon m P B e f) i H}

/-- With these original term flags even the complete product generated by a witness
fiber is eligible. We count only the assigned pairs, not this (possibly larger) set. -/
theorem term_rectangle_sub (s : Sample c) (sound : c.Sound Annihilates) (w : Point H) :
    s.rectangle w ⊆ (termFamily RealCanon m P B e f).flags i := fun _ hp ↦ mem_flags.mpr (s.rectangle_valid sound hp)

/-- Use `s.points_le_named A covers` or `s.points_le_wall finite` followed by the
geometric site bound. No format-dependent cardinality theorem is assumed here. -/
theorem term_zero_bill (he : e < P) (hf : f < B) (hε : 0 ≤ ε) (s : Sample c) (sound : c.Sound Annihilates)
    {Z : ℕ} (hZ : s.points.card ≤ Z) : (s.E.card : ℝ) ≤ 2 * Z * price (P-e) (B-f) i.R ε := by
  have hp : 0 ≤ price (P-e) (B-f) i.R ε := Real.rpow_nonneg (Nat.cast_nonneg _) _
  simpa only [mul_left_comm, mul_assoc] using s.zero_bill sound (term_bill he hf hε i) (mul_nonneg zero_le_two hp) hZ

end Term

/-- The uniform root menu. Radius and the direct price are separate parameters of
`roots_of_geometry`; all these constants precede the parent. -/
structure RootLimits where
  slots : ℕ
  count : ℕ
  rank : ℕ
  fmt : ℕ

/-- An atlas on the selected off-sector edges. The chart count, dimension and format
bounds constrain the actual decoded walls, not the number of points in an edge sample. -/
structure RootGeometry (F : Family a b) (q : RootLimits) (i : F.ι) where
  H : ℕ
  slots_le : H ≤ q.slots
  Bits : Type
  [finiteBits : Fintype Bits]
  count_le : Fintype.card Bits ≤ q.count
  chart : Bits → Chart F i H
  ranks : ∀ k, RealRank.dim (chart k).W ≤ q.rank
  formats : ∀ k, RQE.HasFormat (RingHom.id ℝ) (chart k).W q.fmt
  E : Finset (F.Pair i)
  eligible : E ⊆ F.flags i
  assign : Assignment chart E eligible

attribute [instance] RootGeometry.finiteBits

/-- A minimal forest node. Decorated geometry can instead use `RootGeometry.toCharts`
to install the same exact masks in its own strata (with its own rank function). -/
structure Node (F : Family a b) (i : F.ι) where
  H : ℕ
  chart : Chart F i H
  sample : Sample chart
  fmt : ℕ
  format_wall : RQE.HasFormat (RingHom.id ℝ) chart.W fmt

abbrev Node.E (s : Node F i) := s.sample.E

def strata (F : Family a b) : Strata F where
  Node := Node F
  edges s := s.E
  eligible s := s.sample.eligible
  rank s := RealRank.dim s.chart.W
  fmt s := s.fmt

namespace RootGeometry
variable {q : RootLimits} (g : RootGeometry F q i)

def node (k : g.Bits) : Node F i := ⟨g.H, g.chart k, g.assign.root k, q.fmt, g.formats k⟩

@[simp] theorem node_edges (k : g.Bits) : (g.node k).E = g.assign.mask k := rfl

open Classical in
def outside : Finset (F.Pair i) := F.flags i \ g.E

/-- Install the assigned masks in any decorated forest. The outside (e.g. radical)
sector must be paid separately; positive-dimensional cuts are not an input here. -/
def toCharts {G : Strata F} {ε A : ℝ} {h d : ℕ} (make : g.Bits → G.Node i)
    (edges : ∀ k, G.edges (make k) = g.assign.mask k)
    (ranks : ∀ k, G.rank (make k) ≤ h) (fmts : ∀ k, G.fmt (make k) ≤ d)
    (outside_bill : (g.outside.card : ℝ) ≤ A * price a b (F.R i) ε) : Charts G ε h d q.count A i := by
  classical
  let num := Fintype.equivFin g.Bits
  refine ⟨_, fun j ↦ make (num.symm j), g.count_le, fun _ ↦ ranks _, fun _ ↦ fmts _, g.outside, outside_bill, ?_⟩
  intro x hx
  by_cases hE : x ∈ g.E
  · refine Or.inr ⟨num (g.assign.tag ⟨x, hE⟩), ?_⟩
    rw [Equiv.symm_apply_apply, edges]
    exact g.assign.mem_mask.mpr ⟨hE, rfl⟩
  · exact Or.inl (mem_sdiff.mpr ⟨hx, hE⟩)

end RootGeometry

/-- Uniform root adapter to the actual polar forest. It only needs a bill on the exact
complement of the selected mask, never an incidence estimate for one of its roots. -/
theorem roots_of_geometry {ε A : ℝ} (q : RootLimits) (Rmin : ℕ) (hA : 0 ≤ A)
    (geom : ∀ i : F.ι, Rmin ≤ F.R i → ∃ g : RootGeometry F q i,
      (g.outside.card : ℝ) ≤ A * price a b (F.R i) ε) : Roots (strata F) ε := by
  refine ⟨q.rank, q.fmt, q.count, Rmin, A, hA, ?_⟩
  intro i hi
  obtain ⟨g, hg⟩ := geom i hi
  exact ⟨g.toCharts (G := strata F) g.node g.node_edges g.ranks (fun _ ↦ le_rfl) hg⟩

end Erdos1083.WittCover5
