import Submission.StarWindowMixingKernel
import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Actual physical paths from supported lazy traces

Holdings are removed before constructing a graph walk. Mathlib loop erasure
then returns an actual `G.Path x y`, not a path in a transition graph. Neither
operation introduces an edge or vertex. This module is deterministic and does
not assume mixing or any routing law.
-/

set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical
noncomputable section
namespace StarWindowBridge

variable {V A : Type*} [DecidableEq V] [DecidableEq A]
variable (B : SimpleGraph V)

/-- A trace with `n` transitions has `n+1` recorded bulk vertices. -/
abbrev Trace (V : Type*) (n : ℕ) := Fin (n + 1) → V

/-- Supported lazy transitions are holdings or actual edges. -/
def Legal {n : ℕ} (w : Trace V n) : Prop :=
  ∀ j : Fin n, w j.castSucc = w j.succ ∨ B.Adj (w j.castSucc) (w j.succ)

lemma Legal.tail {n : ℕ} {w : Trace V (n + 1)} (h : Legal B w) :
    Legal B (Fin.tail w) := by
  intro j
  simpa only [Fin.tail, Fin.castSucc_succ] using h j.succ

/-- Erase holdings, keeping both original bulk endpoints. -/
def traceWalk : (n : ℕ) → (w : Trace V n) → Legal B w → B.Walk (w 0) (w (Fin.last n))
  | 0, w, _ => .nil
  | n + 1, w, h =>
    let p := traceWalk n (Fin.tail w) h.tail
    if he : w 0 = w 1 then p.copy he.symm rfl
    else .cons ((h 0).resolve_left he) p

lemma traceWalk_length : ∀ (n : ℕ) (w : Trace V n) (h : Legal B w),
    (traceWalk B n w h).length ≤ n := by
  intro n
  induction n with
  | zero => intro w h; rfl
  | succ n ih =>
    intro w h
    simp only [traceWalk]
    split_ifs
    · rw [SimpleGraph.Walk.length_copy]
      exact (ih _ _).trans (Nat.le_succ n)
    · simp only [SimpleGraph.Walk.length_cons]
      exact Nat.succ_le_succ (ih _ _)

/-- No physical vertex is invented when holdings are erased. -/
lemma traceWalk_support : ∀ (n : ℕ) (w : Trace V n) (h : Legal B w) (v : V),
    v ∈ (traceWalk B n w h).support → ∃ i : Fin (n + 1), w i = v := by
  intro n
  induction n with
  | zero =>
    intro w h v hv
    simp only [traceWalk, SimpleGraph.Walk.support_nil, List.mem_singleton] at hv
    exact ⟨0, hv.symm⟩
  | succ n ih =>
    intro w h v hv
    simp only [traceWalk] at hv
    split_ifs at hv
    · rw [SimpleGraph.Walk.support_copy] at hv
      obtain ⟨i, hi⟩ := ih _ _ v hv
      exact ⟨i.succ, hi⟩
    · simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hv
      rcases hv with hv | hv
      · exact ⟨0, hv.symm⟩
      · obtain ⟨i, hi⟩ := ih _ _ v hv
        exact ⟨i.succ, hi⟩

/-- Every physical edge came from a genuine nonholding trace transition. -/
lemma traceWalk_edges : ∀ (n : ℕ) (w : Trace V n) (h : Legal B w) (e : Sym2 V),
    e ∈ (traceWalk B n w h).edges →
      ∃ j : Fin n, B.Adj (w j.castSucc) (w j.succ) ∧ e = s(w j.castSucc, w j.succ) := by
  intro n
  induction n with
  | zero => intro w h e he; simpa [traceWalk] using he
  | succ n ih =>
    intro w h e he
    simp only [traceWalk] at he
    split_ifs at he with hh
    · rw [SimpleGraph.Walk.edges_copy] at he
      obtain ⟨j, hj, he⟩ := ih _ _ e he
      refine ⟨j.succ, ?_, ?_⟩
      · simpa only [Fin.tail, Fin.castSucc_succ] using hj
      · simpa only [Fin.tail, Fin.castSucc_succ] using he
    · simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
      rcases he with he | he
      · exact ⟨0, (h 0).resolve_left hh, he⟩
      · obtain ⟨j, hj, he⟩ := ih _ _ e he
        refine ⟨j.succ, ?_, ?_⟩
        · simpa only [Fin.tail, Fin.castSucc_succ] using hj
        · simpa only [Fin.tail, Fin.castSucc_succ] using he

section Ambient
variable {G : SimpleGraph A} (φ : B →g G) {x y : A}
variable {n : ℕ} (w : Trace V n) (h : Legal B w)
variable (hx : G.Adj x (φ (w 0))) (hy : G.Adj y (φ (w (Fin.last n))))

/-- The only added edges are the two actual external spokes. -/
def physicalWalk : G.Walk x y :=
  .cons hx (((traceWalk B n w h).map φ).append (.cons hy.symm .nil))

/-- This is a vertex-simple path in the ORIGINAL ambient graph. -/
def physicalPath : G.Path x y := (physicalWalk B φ w h hx hy).toPath

lemma physicalPath_isPath : (physicalPath B φ w h hx hy).val.IsPath :=
  (physicalPath B φ w h hx hy).property

lemma physicalPath_length : (physicalPath B φ w h hx hy).val.length ≤ n + 2 := by
  refine ((physicalWalk B φ w h hx hy).length_bypass_le_length).trans ?_
  simp only [physicalWalk, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_append,
    SimpleGraph.Walk.length_map, SimpleGraph.Walk.length_nil]
  have hh := traceWalk_length B n w h
  omega

/-- All interiors lie in the trace's actual bulk vertex set. -/
lemma physicalPath_support {z : A}
    (hz : z ∈ (physicalPath B φ w h hx hy).val.support) :
    z = x ∨ z = y ∨ ∃ i : Fin (n + 1), φ (w i) = z := by
  have hs := (physicalWalk B φ w h hx hy).support_toPath_subset_support hz
  simp only [physicalWalk, SimpleGraph.Walk.support_cons, List.mem_cons,
    SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.support_nil,
    List.mem_singleton, List.not_mem_nil, or_false] at hs
  rcases hs with hzx | (hb | hzy | hzy)
  · exact Or.inl hzx
  · rw [SimpleGraph.Walk.support_map, List.mem_map] at hb
    obtain ⟨v, hv, he⟩ := hb
    obtain ⟨i, hi⟩ := traceWalk_support B n w h v hv
    exact Or.inr (Or.inr ⟨i, hi ▸ he⟩)
  · exact Or.inr (Or.inr ⟨Fin.last n, hzy.symm⟩)
  · exact Or.inr (Or.inl hzy)

/-- A loop-erased edge is a spoke or an actually traversed bulk edge. -/
lemma physicalPath_edges {e : Sym2 A}
    (he : e ∈ (physicalPath B φ w h hx hy).val.edges) :
    e = s(x, φ (w 0)) ∨ e = s(y, φ (w (Fin.last n))) ∨
      ∃ j : Fin n, B.Adj (w j.castSucc) (w j.succ) ∧
        e = s(φ (w j.castSucc), φ (w j.succ)) := by
  have hs := (physicalWalk B φ w h hx hy).edges_toPath_subset_edges he
  simp only [physicalWalk, SimpleGraph.Walk.edges_cons, List.mem_cons,
    SimpleGraph.Walk.edges_append, List.mem_append, SimpleGraph.Walk.edges_nil,
    List.not_mem_nil, or_false] at hs
  rcases hs with hstart | hbulk | hend
  · exact Or.inl hstart
  · rw [SimpleGraph.Walk.edges_map, List.mem_map] at hbulk
    obtain ⟨e', he', hm⟩ := hbulk
    obtain ⟨j, hj, he⟩ := traceWalk_edges B n w h e' he'
    refine Or.inr (Or.inr ⟨j, hj, ?_⟩)
    rw [he] at hm
    exact hm.symm
  · exact Or.inr (Or.inl (hend.trans (Sym2.eq_swap)))

/-- The full physical interior, not just its two bulk endpoints. -/
def interiorVertices : Finset A :=
  ((physicalPath B φ w h hx hy).val.support.toFinset.erase x).erase y

lemma interiorVertices_subset : interiorVertices B φ w h hx hy ⊆
    Finset.univ.image (fun i : Fin (n + 1) => φ (w i)) := by
  intro z hz
  obtain ⟨hzy, hz⟩ := Finset.mem_erase.mp hz
  obtain ⟨hzx, hz⟩ := Finset.mem_erase.mp hz
  rcases physicalPath_support B φ w h hx hy (List.mem_toFinset.mp hz) with hzx' | hzy' | hi
  · exact (hzx hzx').elim
  · exact (hzy hzy').elim
  · obtain ⟨i, hi⟩ := hi
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩

lemma interiorVertices_card : (interiorVertices B φ w h hx hy).card ≤ n + 1 := by
  exact (Finset.card_le_card (interiorVertices_subset B φ w h hx hy)).trans
    ((Finset.card_image_le).trans (by simp))

/-- A forbidden set disjoint from the actual bulk is avoided by EVERY interior. -/
lemma interiorVertices_avoids (W : Finset A) (hW : ∀ v, φ v ∉ W) :
    Disjoint (interiorVertices B φ w h hx hy) W := by
  apply Finset.disjoint_left.mpr
  intro z hz hzW
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (interiorVertices_subset B φ w h hx hy hz)
  exact hW (w i) hzW

end Ambient
end StarWindowBridge
