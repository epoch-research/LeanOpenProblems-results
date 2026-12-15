import Submission.Erdos74InfiniteFour
import Lean.Util.CollectAxioms

/-!
# Kernel-checked small-set certificate for a 22-vertex graph

Seven explicit bipartizing cuts are used in the companion module.  This
certificate proves that every set of at most six vertices completely avoids
at least one cut.  It does not enumerate all `2^22` vertex sets: it branches
on one edge from each cut and prunes as soon as more than six vertices occur.
All seven finite checks are kernel-reduced `decide` proofs.
-/

open SimpleGraph

namespace Research74Girth7Certificate

/-- The unordered endpoint pairs of seven candidate cuts. -/
def cutPairs : Fin 7 → Finset (Fin 22 × Fin 22)
  | 0 => {(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,0)}
  | 1 => {(7,15),(1,2),(1,9),(2,8),(10,16),(18,21),(20,21)}
  | 2 => {(15,21),(17,21),(11,19),(5,6),(5,13),(6,12),(7,20)}
  | 3 => {(8,14),(8,16),(2,10),(3,4),(5,11),(13,19),(13,14)}
  | 4 => {(0,1),(0,8),(1,7),(9,15),(9,17),(11,17),(19,21),(13,14)}
  | 5 => {(8,14),(16,21),(10,18),(4,12),(6,12),(6,0),(6,7),(0,13)}
  | _ => {(15,21),(9,17),(3,4),(3,11),(4,10),(12,18),(20,21)}


def addPair (p : Fin 22 × Fin 22) (S : Finset (Fin 22)) := insert p.1 (insert p.2 S)

def v4 (p0 p1 p2 p3 : Fin 22 × Fin 22) : Finset (Fin 22) :=
  addPair p3 (addPair p2 (addPair p1 (addPair p0 ∅)))


set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma obstruction0 :
 ∀ p1 ∈ cutPairs 1, ∀ p2 ∈ cutPairs 2, ∀ p3 ∈ cutPairs 3,
   (v4 (0,1) p1 p2 p3).card ≤ 6 →
 ∀ p4 ∈ cutPairs 4, (addPair p4 (v4 (0,1) p1 p2 p3)).card ≤ 6 →
 ∀ p5 ∈ cutPairs 5, (addPair p5 (addPair p4 (v4 (0,1) p1 p2 p3))).card ≤ 6 →
 ∀ p6 ∈ cutPairs 6, (addPair p6 (addPair p5 (addPair p4 (v4 (0,1) p1 p2 p3)))).card ≤ 6 →
 False := by
  decide

set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma obstruction1 :
 ∀ p1 ∈ cutPairs 1, ∀ p2 ∈ cutPairs 2, ∀ p3 ∈ cutPairs 3,
   (v4 (1,2) p1 p2 p3).card ≤ 6 →
 ∀ p4 ∈ cutPairs 4, (addPair p4 (v4 (1,2) p1 p2 p3)).card ≤ 6 →
 ∀ p5 ∈ cutPairs 5, (addPair p5 (addPair p4 (v4 (1,2) p1 p2 p3))).card ≤ 6 →
 ∀ p6 ∈ cutPairs 6, (addPair p6 (addPair p5 (addPair p4 (v4 (1,2) p1 p2 p3)))).card ≤ 6 →
 False := by
  decide

set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma obstruction2 :
 ∀ p1 ∈ cutPairs 1, ∀ p2 ∈ cutPairs 2, ∀ p3 ∈ cutPairs 3,
   (v4 (2,3) p1 p2 p3).card ≤ 6 →
 ∀ p4 ∈ cutPairs 4, (addPair p4 (v4 (2,3) p1 p2 p3)).card ≤ 6 →
 ∀ p5 ∈ cutPairs 5, (addPair p5 (addPair p4 (v4 (2,3) p1 p2 p3))).card ≤ 6 →
 ∀ p6 ∈ cutPairs 6, (addPair p6 (addPair p5 (addPair p4 (v4 (2,3) p1 p2 p3)))).card ≤ 6 →
 False := by
  decide

set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma obstruction3 :
 ∀ p1 ∈ cutPairs 1, ∀ p2 ∈ cutPairs 2, ∀ p3 ∈ cutPairs 3,
   (v4 (3,4) p1 p2 p3).card ≤ 6 →
 ∀ p4 ∈ cutPairs 4, (addPair p4 (v4 (3,4) p1 p2 p3)).card ≤ 6 →
 ∀ p5 ∈ cutPairs 5, (addPair p5 (addPair p4 (v4 (3,4) p1 p2 p3))).card ≤ 6 →
 ∀ p6 ∈ cutPairs 6, (addPair p6 (addPair p5 (addPair p4 (v4 (3,4) p1 p2 p3)))).card ≤ 6 →
 False := by
  decide

set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma obstruction4 :
 ∀ p1 ∈ cutPairs 1, ∀ p2 ∈ cutPairs 2, ∀ p3 ∈ cutPairs 3,
   (v4 (4,5) p1 p2 p3).card ≤ 6 →
 ∀ p4 ∈ cutPairs 4, (addPair p4 (v4 (4,5) p1 p2 p3)).card ≤ 6 →
 ∀ p5 ∈ cutPairs 5, (addPair p5 (addPair p4 (v4 (4,5) p1 p2 p3))).card ≤ 6 →
 ∀ p6 ∈ cutPairs 6, (addPair p6 (addPair p5 (addPair p4 (v4 (4,5) p1 p2 p3)))).card ≤ 6 →
 False := by
  decide

set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma obstruction5 :
 ∀ p1 ∈ cutPairs 1, ∀ p2 ∈ cutPairs 2, ∀ p3 ∈ cutPairs 3,
   (v4 (5,6) p1 p2 p3).card ≤ 6 →
 ∀ p4 ∈ cutPairs 4, (addPair p4 (v4 (5,6) p1 p2 p3)).card ≤ 6 →
 ∀ p5 ∈ cutPairs 5, (addPair p5 (addPair p4 (v4 (5,6) p1 p2 p3))).card ≤ 6 →
 ∀ p6 ∈ cutPairs 6, (addPair p6 (addPair p5 (addPair p4 (v4 (5,6) p1 p2 p3)))).card ≤ 6 →
 False := by
  decide

set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma obstruction6 :
 ∀ p1 ∈ cutPairs 1, ∀ p2 ∈ cutPairs 2, ∀ p3 ∈ cutPairs 3,
   (v4 (6,0) p1 p2 p3).card ≤ 6 →
 ∀ p4 ∈ cutPairs 4, (addPair p4 (v4 (6,0) p1 p2 p3)).card ≤ 6 →
 ∀ p5 ∈ cutPairs 5, (addPair p5 (addPair p4 (v4 (6,0) p1 p2 p3))).card ≤ 6 →
 ∀ p6 ∈ cutPairs 6, (addPair p6 (addPair p5 (addPair p4 (v4 (6,0) p1 p2 p3)))).card ≤ 6 →
 False := by
  decide

lemma obstruction :
 ∀ p0 ∈ cutPairs 0, ∀ p1 ∈ cutPairs 1, ∀ p2 ∈ cutPairs 2, ∀ p3 ∈ cutPairs 3,
   (v4 p0 p1 p2 p3).card ≤ 6 →
 ∀ p4 ∈ cutPairs 4, (addPair p4 (v4 p0 p1 p2 p3)).card ≤ 6 →
 ∀ p5 ∈ cutPairs 5, (addPair p5 (addPair p4 (v4 p0 p1 p2 p3))).card ≤ 6 →
 ∀ p6 ∈ cutPairs 6, (addPair p6 (addPair p5 (addPair p4 (v4 p0 p1 p2 p3)))).card ≤ 6 →
 False := by
  intro p0 hp0
  simp only [cutPairs, Finset.mem_insert, Finset.mem_singleton] at hp0
  rcases hp0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact obstruction0
  · exact obstruction1
  · exact obstruction2
  · exact obstruction3
  · exact obstruction4
  · exact obstruction5
  · exact obstruction6


lemma addPair_subset (p : Fin 22 × Fin 22) (T S : Finset (Fin 22))
    (hT : T ⊆ S) (hp : p.1 ∈ S ∧ p.2 ∈ S) : addPair p T ⊆ S := by
  exact Finset.insert_subset hp.1 (Finset.insert_subset hp.2 hT)

lemma safe_cut (S : Finset (Fin 22)) (hS : S.card ≤ 6) :
    ∃ i : Fin 7, ∀ p ∈ cutPairs i, ¬ (p.1 ∈ S ∧ p.2 ∈ S) := by
  classical
  by_contra h
  have hall (i : Fin 7) : ∃ p ∈ cutPairs i, p.1 ∈ S ∧ p.2 ∈ S := by
    by_contra hi
    apply h
    refine ⟨i, ?_⟩
    intro p hp hs
    exact hi ⟨p, hp, hs⟩
  obtain ⟨p0, hp0, h0⟩ := hall 0
  obtain ⟨p1, hp1, h1⟩ := hall 1
  obtain ⟨p2, hp2, h2⟩ := hall 2
  obtain ⟨p3, hp3, h3⟩ := hall 3
  obtain ⟨p4, hp4, h4⟩ := hall 4
  obtain ⟨p5, hp5, h5⟩ := hall 5
  obtain ⟨p6, hp6, h6⟩ := hall 6
  have hset4 : v4 p0 p1 p2 p3 ⊆ S := by
    unfold v4
    apply addPair_subset _ _ _ _ h3
    apply addPair_subset _ _ _ _ h2
    apply addPair_subset _ _ _ _ h1
    apply addPair_subset _ _ _ _ h0
    exact Finset.empty_subset _
  have hset5 : addPair p4 (v4 p0 p1 p2 p3) ⊆ S := addPair_subset _ _ _ hset4 h4
  have hset6 : addPair p5 (addPair p4 (v4 p0 p1 p2 p3)) ⊆ S := addPair_subset _ _ _ hset5 h5
  have hset7 : addPair p6 (addPair p5 (addPair p4 (v4 p0 p1 p2 p3))) ⊆ S := addPair_subset _ _ _ hset6 h6
  exact obstruction p0 hp0 p1 hp1 p2 hp2 p3 hp3 ((Finset.card_le_card hset4).trans hS)
    p4 hp4 ((Finset.card_le_card hset5).trans hS)
    p5 hp5 ((Finset.card_le_card hset6).trans hS)
    p6 hp6 ((Finset.card_le_card hset7).trans hS)

end Research74Girth7Certificate

open Lean Elab Command in
run_cmd do
  let ns : Name := `Research74Girth7Certificate
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let env ← getEnv
  let declarations := env.constants.fold (init := #[]) fun names name _ =>
    if ns.isPrefixOf name then names.push name else names
  if declarations.isEmpty then
    throwError "No declarations found in namespace {ns}"
  for name in declarations do
    let axioms ← collectAxioms name
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError "Declaration {name} depends on disallowed axiom {axiomName}"
  logInfo m!"Axiom audit passed for {declarations.size} declarations; permitted: propext, Classical.choice, Quot.sound."

#print axioms Research74Girth7Certificate.safe_cut
