import Submission.Proof.CoreProduct
import Submission.Proof.UnbalancedCycle.Extremal

/-! Physical, globally injective cycles and their actual whole-square chronology.
No geometry-loss bound is assumed in this module. -/
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace SquareCore
open Finset SimpleGraph Balance713
open scoped Classical
universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable
noncomputable section

/-- A physical role partition, not two copies of the carrier. Adjacency uses the
UNION of all positive current triples at this anchor. -/
def link {G : SimpleGraph V} (v : SquareWeight G) (a : V) (R : Finset V) : SimpleGraph V where
  Adj u c := (u ∈ R ∧ c ∉ R ∧ 0 < v.q s(a,c) u) ∨
    (c ∈ R ∧ u ∉ R ∧ 0 < v.q s(a,u) c)
  symm := ⟨by intro u c; exact Or.symm⟩
  loopless := ⟨by intro u h; rcases h with h | h <;> exact h.2.1 h.1⟩

/-- A physical simple C6/C8 through the named incidence. The roots of the
cycle, not all of the role set, must be independent in the frozen B. -/
def CycleThrough {G : SimpleGraph V} (v : SquareWeight G) (B : SimpleGraph V)
    (a c u : V) (n : ℕ) (F : Finset V) : Prop :=
  ∃ R : Finset V, ∃ φ : Copy (cycleGraph n) (link v a R),
    u ∈ R ∧ c ∉ R ∧
    (∃ i j, (cycleGraph n).Adj i j ∧ φ i = u ∧ φ j = c) ∧
    (∀ i, φ i ∉ F) ∧
    (∀ i j, φ i ∈ R → φ j ∈ R → ¬ B.Adj (φ i) (φ j))

/-- One recorded failed anchor, one length and one physical blocker. -/
structure GeoRecord (V : Type u) where
  anchor : V
  partner : V
  root : V
  eight : Bool
  blocker : Finset V

namespace GeoRecord
def length (r : GeoRecord V) : ℕ := if r.eight then 8 else 6
def node (r : GeoRecord V) : Node V := Node.triple (s(r.anchor,r.partner),r.root)
end GeoRecord

def GeometricFailure {G : SimpleGraph V} (v : SquareWeight G) (B : SimpleGraph V)
    (f : ℕ) (r : GeoRecord V) : Prop :=
  0 < v.q s(r.anchor,r.partner) r.root ∧ r.blocker.card ≤ f ∧
  r.anchor ∉ r.blocker ∧ r.partner ∉ r.blocker ∧ r.root ∉ r.blocker ∧
  ¬ CycleThrough v B r.anchor r.partner r.root r.length r.blocker

def Robust {G : SimpleGraph V} (v : SquareWeight G) (B : SimpleGraph V) (f : ℕ) : Prop :=
  ∀ a c u, 0 < v.q s(a,c) u → ∀ eight : Bool, ∀ F : Finset V,
    F.card ≤ f → a ∉ F → c ∉ F → u ∉ F →
    CycleThrough v B a c u (if eight then 8 else 6) F

abbrev Event (V : Type u) := Node V ⊕ GeoRecord V
namespace Event
def node : Event V → Node V
  | .inl i => i
  | .inr r => r.node
end Event

/-- A primitive list fold avoids generating any partial recursion auxiliaries. -/
def nodeKeys (L : List (Event V)) : Finset (Node V) :=
  L.foldr (fun e acc => match e with
    | .inl i => insert i acc
    | .inr _ => acc) ∅

def geoLedger {G : SimpleGraph V} (w : SquareWeight G) (L : List (Event V)) : ℝ :=
  L.foldr (fun e acc => match e with
    | .inl _ => acc
    | .inr r => w.q s(r.anchor,r.partner) r.root + acc) 0

@[simp] theorem nodeKeys_node (i : Node V) (L : List (Event V)) :
    nodeKeys (.inl i :: L) = insert i (nodeKeys L) := by simp only [nodeKeys,List.foldr_cons]
@[simp] theorem nodeKeys_geo (r : GeoRecord V) (L : List (Event V)) :
    nodeKeys (.inr r :: L) = nodeKeys L := by simp only [nodeKeys,List.foldr_cons]
@[simp] theorem geoLedger_node {G : SimpleGraph V} (w : SquareWeight G) (i : Node V) (L : List (Event V)) :
    geoLedger w (.inl i :: L) = geoLedger w L := by simp only [geoLedger,List.foldr_cons]
@[simp] theorem geoLedger_geo {G : SimpleGraph V} (w : SquareWeight G) (r : GeoRecord V) (L : List (Event V)) :
    geoLedger w (.inr r :: L) = w.q s(r.anchor,r.partner) r.root + geoLedger w L := by
  simp only [geoLedger,List.foldr_cons]

variable {G B : SimpleGraph V} (w : SquareWeight G)

/-- Actual interleaved pruning. Both rules cut all incident CURRENT squares. -/
inductive Run (B : SimpleGraph V) (α : ℝ) (f : ℕ) :
    Finset (SquareKey V) → Finset (SquareKey V) → List (Event V) → Prop
  | nil (A) : Run B α f A A []
  | node {A C L} (i) (test : NodeTrigger w α A i)
      (tail : Run B α f (cut (G := G) A i) C L) : Run B α f A C (.inl i :: L)
  | geo {A C L} (r) (test : GeometricFailure (w.restrict A) B f r)
      (tail : Run B α f (cut (G := G) A r.node) C L) : Run B α f A C (.inr r :: L)

namespace Run
variable {w} {α : ℝ} {f : ℕ} {A C : Finset (SquareKey V)} {L : List (Event V)}

theorem subset (h : Run w B α f A C L) : C ⊆ A := by
  induction h with
  | nil => exact Subset.rfl
  | node i _ _ ih => exact ih.trans (cut_subset _ i)
  | geo r _ _ ih => exact ih.trans (cut_subset _ r.node)

theorem zero_start_no_key (h : Run w B α f A C L) {i : Node V}
    (hz : nodeMass (w.restrict A) i = 0) : ∀ e ∈ L, Event.node e ≠ i := by
  induction h with
  | nil => simp
  | @node A C L j test tail ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · change j ≠ i
      intro hh; subst j
      linarith [test.1]
    · exact ih (node_zero_of_subset w (cut_subset A j) hz) e he
  | @geo A C L r test tail ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · change r.node ≠ i
      intro hh
      have hp : 0 < nodeMass (w.restrict A) r.node := by
        simpa only [GeoRecord.node, nodeMass_triple] using test.1
      rw [hh,hz] at hp
      exact (lt_irrefl 0 hp)
    · exact ih (node_zero_of_subset w (cut_subset A r.node) hz) e he

theorem nodeKeys_mem {i : Node V} : i ∈ nodeKeys L → Sum.inl i ∈ L := by
  induction L with
  | nil => simp [nodeKeys]
  | cons e L ih =>
    cases e with
    | inl j => simp only [nodeKeys_node, mem_insert, List.mem_cons]; exact fun h => h.elim (fun h => Or.inl (congrArg Sum.inl h)) (fun h => Or.inr (ih h))
    | inr r => exact fun h => List.mem_cons_of_mem _ (ih h)

/-- Every physical test key is charged at most once, including a geometric
triple followed (or preceded) by a numerical triple test. -/
theorem keys_nodup (h : Run w B α f A C L) : (L.map Event.node).Nodup := by
  induction h with
  | nil => simp
  | @node A C L i test tail ih =>
    simp only [List.map_cons, Event.node, List.nodup_cons]
    refine ⟨?_,ih⟩
    rintro hi
    obtain ⟨e,he,hi⟩ := List.mem_map.mp hi
    exact tail.zero_start_no_key (node_zero_after_cut w A i) e he hi
  | @geo A C L r test tail ih =>
    simp only [List.map_cons, Event.node, List.nodup_cons]
    refine ⟨?_,ih⟩
    rintro hi
    obtain ⟨e,he,hi⟩ := List.mem_map.mp hi
    exact tail.zero_start_no_key (node_zero_after_cut w A r.node) e he hi

/-- Future geometrically charged triples are still current at the earlier
state. Arbitrary intervening whole-square deletions are included in this lemma. -/
theorem charge_current (h : Run w B α f A C L) {r : GeoRecord V}
    (hr : Sum.inr r ∈ L) : 0 < (w.restrict A).q s(r.anchor,r.partner) r.root := by
  induction h with
  | nil => simp at hr
  | @node A C L i test tail ih =>
    have hm : Sum.inr r ∈ L := (List.mem_cons.mp hr).resolve_left (by simp)
    exact (ih hm).trans_le ((w.restrict A).q_mono (mask_weight_mono w (cut_subset A i)) _ _)
  | @geo A C L r' test tail ih =>
    rcases List.mem_cons.mp hr with he | hm
    · cases he; exact test.1
    · exact (ih hm).trans_le ((w.restrict A).q_mono (mask_weight_mono w (cut_subset A r'.node)) _ _)

/-- The single ledger. The geometric term is a DEFINED sum of only the
recorded geometric charges, not all disappearing triples and not a premise. -/
theorem ledger (h : Run w B α f A C L) (hA : A ⊆ squares G) :
    maskMass w A - maskMass w C ≤
      α * ∑ i ∈ nodeKeys L, nodeMass w i + geoLedger w L := by
  induction h with
  | nil => simp [nodeKeys,geoLedger]
  | @node A C L i test tail ih =>
    have ht := ih ((cut_subset A i).trans hA)
    have hi : i ∉ nodeKeys L := by
      intro hm
      exact tail.zero_start_no_key (node_zero_after_cut w A i) (.inl i) (nodeKeys_mem hm) rfl
    rw [nodeKeys_node,geoLedger_node,sum_insert hi]
    have he := mass_cut w A hA i
    nlinarith [test.2]
  | @geo A C L r test tail ih =>
    have ht := ih ((cut_subset A r.node).trans hA)
    have he := mass_cut w A hA r.node
    have hle := w.q_mono (w.restrict_le A) s(r.anchor,r.partner) r.root
    have hn : nodeMass (w.restrict A) r.node = (w.restrict A).q s(r.anchor,r.partner) r.root :=
      nodeMass_triple _ _
    rw [hn] at he
    simp only [nodeKeys_geo,geoLedger_geo]
    linarith

theorem ledger_fourteen (h : Run w B α f A C L) (hA : A ⊆ squares G) (hα : 0 ≤ α) :
    maskMass w A - maskMass w C ≤ 14 * α * w.mass + geoLedger w L := by
  have hb : α * ∑ i ∈ nodeKeys L, nodeMass w i ≤ 14 * α * w.mass := by
    calc
      _ ≤ α * ∑ i : Node V, nodeMass w i := by
        apply mul_le_mul_of_nonneg_left _ hα
        exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => nodeMass_nonneg w i)
      _ = _ := by rw [total_nodeMass]; ring
  linarith [h.ledger hA]
end Run

/-- Termination of genuine geometric/numerical interleaving, without any mass
claim: the terminal pack can be empty until the chronological bill is proved. -/
theorem exists_run (B : SimpleGraph V) (α : ℝ) (f : ℕ)
    (A : Finset (SquareKey V)) (hA : A ⊆ squares G) :
    ∃ C L, Run w B α f A C L ∧ NumericalTerminal w α C ∧ Robust (w.restrict C) B f := by
  classical
  induction hcard : A.card using Nat.strong_induction_on generalizing A with
  | h n ih =>
    by_cases hn : NumericalTerminal w α A
    · by_cases hg : Robust (w.restrict A) B f
      · exact ⟨A,[],Run.nil A,hn,hg⟩
      · obtain ⟨a,c,u,hq,eight,F,hF,ha,hc,hu,hfail⟩ := by
          simpa only [Robust, not_forall, Classical.not_imp] using hg
        let r : GeoRecord V := ⟨a,c,u,eight,F⟩
        have hp : 0 < nodeMass (w.restrict A) r.node := by
          simpa only [GeoRecord.node,nodeMass_triple,r] using hq
        have hlt := cut_strict w A hA r.node hp
        obtain ⟨C,L,run,term,rob⟩ := ih (cut (G := G) A r.node).card (hcard ▸ hlt)
          (cut (G := G) A r.node) ((cut_subset A r.node).trans hA) rfl
        exact ⟨C,.inr r::L,Run.geo r ⟨hq,hF,ha,hc,hu,hfail⟩ run,term,rob⟩
    · obtain ⟨i,hi,hle⟩ : ∃ i, NodeTrigger w α A i := by
        simpa only [NumericalTerminal,NodeTrigger,not_forall,Classical.not_imp,not_lt,exists_prop] using hn
      have hlt := cut_strict w A hA i hi
      obtain ⟨C,L,run,term,rob⟩ := ih (cut (G := G) A i).card (hcard ▸ hlt)
        (cut (G := G) A i) ((cut_subset A i).trans hA) rfl
      exact ⟨C,.inl i::L,Run.node i ⟨hi,hle⟩ run,term,rob⟩

end
end SquareCore
