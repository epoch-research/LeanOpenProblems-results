import Submission.Transversal
import Submission.Balls
import Submission.LayerColoring

/-!
# An obstruction to arbitrarily slow growth of local bipartite edge distances

Choose the size thresholds so that for each `i`, at most `i` edges suffice to
hit every odd closed walk up to a prescribed length. Around the endpoints of the
first `i+1` transversals take the union of the balls of radius `i`. Each new layer
is bipartite: the preceding transversal only deletes edges in earlier layers, and
the remaining graph has no short odd walk. The vertices outside all layers also
induce a bipartite graph. This gives a four-coloring.
-/

open Filter SimpleGraph

namespace Erdos74

variable {V : Type*}

/-- Invert a sequence of finite size thresholds to make a slowly divergent function. -/
private lemma exists_slow (b : ℕ → ℕ) : ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧
    ∀ k n, n ≤ b k → f n ≤ k := by
  classical
  let B (k : ℕ) := max k (b k)
  have hex (n : ℕ) : ∃ i, n ≤ B i := ⟨n, le_max_left ..⟩
  let f (n : ℕ) := Nat.find (hex n)
  refine ⟨f, tendsto_atTop_atTop.mpr ?_, ?_⟩
  · intro k
    refine ⟨(Finset.range k).sup B + 1, fun n hn => ?_⟩
    by_contra! hlt
    have hB := Finset.le_sup (f := B) (Finset.mem_range.mpr hlt)
    have hnB : n ≤ B (f n) := Nat.find_spec (hex n)
    omega
  · intro k n hn
    exact Nat.find_min' (hex n) (hn.trans (le_max_right ..))

/-- Endpoints of all the transversals up to and including index `i`. -/
private noncomputable def centers (F : ℕ → Finset (Sym2 V)) (i : ℕ) : Finset V := by
  classical
  exact (Finset.range (i + 1)).biUnion (fun j => (F j).biUnion Sym2.toFinset)

private lemma endpoint_mem {F : ℕ → Finset (Sym2 V)} {i j : ℕ} {e : Sym2 V} {v : V}
    (hji : j ≤ i) (he : e ∈ F j) (hv : v ∈ e) : v ∈ centers F i := by
  classical
  exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr (by omega),
    Finset.mem_biUnion.mpr ⟨e, he, Sym2.mem_toFinset.mpr hv⟩⟩

private lemma centers_step (F : ℕ → Finset (Sym2 V)) (i : ℕ) :
    centers F i ⊆ centers F (i + 1) := by
  classical
  intro v hv
  obtain ⟨j, hj, hv⟩ := Finset.mem_biUnion.mp hv
  exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)), hv⟩

private def centerBudget (i : ℕ) := (i + 1) * (i * 2)

private lemma centers_card (F : ℕ → Finset (Sym2 V)) (hF : ∀ i, (F i).card ≤ i) (i : ℕ) :
    (centers F i).card ≤ centerBudget i := by
  classical
  have h (e : Sym2 V) : e.toFinset.card ≤ 2 := by rw [Sym2.card_toFinset]; split <;> decide
  have hv (j) (hj : j ∈ Finset.range (i + 1)) : ((F j).biUnion Sym2.toFinset).card ≤ i * 2 := by
    apply (Finset.card_biUnion_le_card_mul (F j) Sym2.toFinset 2 (fun e _ => h e)).trans
    exact Nat.mul_le_mul_right 2 ((hF j).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
  simpa only [centers, Finset.card_range, centerBudget] using
    Finset.card_biUnion_le_card_mul (Finset.range (i + 1)) _ (i * 2) hv

private def lengthQuota (i : ℕ) := max i (ballCost (centerBudget (i + 1)) (i + 1))

private lemma mem_tube_of_mem {G : SimpleGraph V} {S : Finset V} {r : ℕ} {x : V} (hx : x ∈ S) :
    x ∈ tube G S r := ⟨x, hx, Walk.nil, Nat.zero_le _⟩

/-- If both endpoints of each deleted edge are centers, every point in the old tube is
still covered: when a walk crosses a deleted edge we can restart from its end. -/
private lemma tube_after_delete (G : SimpleGraph V) (S : Finset V) (F : Finset (Sym2 V))
    (hF : ∀ ⦃x y : V⦄, s(x, y) ∈ F → y ∈ S) (r : ℕ) :
    tube G S r ⊆ tube (G.deleteEdges (F : Set (Sym2 V))) S r := by
  classical
  have aux {a b : V} (p : G.Walk a b) :
      a ∈ S → b ∈ tube (G.deleteEdges (F : Set (Sym2 V))) S p.length := by
    induction p using Walk.concatRec with
    | Hnil => exact mem_tube_of_mem
    | @Hconcat u v w p hvw ih =>
      intro hu
      by_cases he : s(v, w) ∈ F
      · exact mem_tube_of_mem (hF he)
      · obtain ⟨z, hz, q, hq⟩ := ih hu
        refine ⟨z, hz, q.concat (deleteEdges_adj.mpr ⟨hvw, he⟩), ?_⟩
        simpa only [Walk.length_concat] using Nat.add_le_add_right hq 1
  rintro b ⟨a, ha, p, hp⟩
  obtain ⟨z, hz, q, hq⟩ := aux p ha
  exact ⟨z, hz, q, hq.trans hp⟩

/-- From short-odd-walk transversals at all our scales, assemble a four-coloring. -/
private lemma colorable_of_transversals (G : SimpleGraph V) (F : ℕ → Finset (Sym2 V))
    (hF : ∀ i, (F i).card ≤ i)
    (hshort : ∀ i (x : V) (p : (G.deleteEdges (F i : Set (Sym2 V))).Walk x x),
      p.length ≤ lengthQuota i → Even p.length) : G.Colorable 4 := by
  classical
  let A (i : ℕ) := tube G (centers F i) i
  have hend (i) {x y : V} (h : s(x, y) ∈ F i) : y ∈ centers F i :=
    endpoint_mem le_rfl h (Sym2.mem_mk_right ..)
  apply colorable_of_layers G A
  · have hz := centers_card F hF 0
    have he : centers F 0 = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hz)
    simp [A, he, tube]
  · rintro i x y ⟨z, hz, p, hp⟩ hxy
    exact ⟨z, centers_step F i hz, p.concat hxy, by simpa only [Walk.length_concat] using Nat.succ_le_succ hp⟩
  · intro i
    have hsub : A (i + 1) ⊆ tube (G.deleteEdges (F i : Set (Sym2 V))) (centers F (i+1)) (i+1) :=
      tube_after_delete G _ _ (fun ⦃_ _⦄ he => centers_step F i (hend i he)) _
    obtain ⟨c, hc⟩ := tubeColor (G.deleteEdges (F i : Set (Sym2 V))) (centers F (i + 1)) _
      (i + 1) (centers_card F hF _) (fun x p hp => hshort i x p (hp.trans (le_max_right ..)))
    refine ⟨c, fun ⦃x y⦄ hx hy _ hny hxy => hc (hsub hx) (hsub hy) ?_⟩
    exact deleteEdges_adj.mpr ⟨hxy, fun he => hny (mem_tube_of_mem (hend i he))⟩
  · let T : Set V := {x | ∀ i, x ∉ A i}
    have hom (i : ℕ) : G.induce T →g G.deleteEdges (F i : Set (Sym2 V)) :=
      { toFun := Subtype.val
        map_rel' := fun {x y} hxy => deleteEdges_adj.mpr ⟨hxy, fun he =>
          y.property i (mem_tube_of_mem (hend i he))⟩ }
    apply two_colorable_iff_forall_loop_even.mpr
    intro x p
    have hlen : (p.map (hom p.length)).length ≤ lengthQuota p.length := by
      rw [Walk.length_map]
      exact le_max_left ..
    simpa only [Walk.length_map] using hshort p.length _ _ hlen

/-- A single diverging function for which the local repair bound forces a four-coloring. -/
lemma exists_four_color_bound.{u} : ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧
    ∀ {V : Type u} (G : SimpleGraph V),
      (∀ s : Finset V, ∃ F : Finset (Sym2 V), F.card ≤ f s.card ∧
        ((G.deleteEdges (F : Set (Sym2 V))).induce (s : Set V)).Colorable 2) → G.Colorable 4 := by
  obtain ⟨f, hf, hb⟩ := exists_slow (fun k => hitCost k (lengthQuota k))
  refine ⟨f, hf, fun {V} G hlocal => ?_⟩
  have h (k : ℕ) := shortTransversal G k (lengthQuota k) (by
    intro s hs
    obtain ⟨F, hF, hc⟩ := hlocal s
    exact ⟨F, hF.trans (hb k s.card hs), hc⟩)
  choose F hF hshort using h
  exact colorable_of_transversals G F hF hshort

end Erdos74
