import Submission.Power

/-!
# Edge count from avoiding bad packings

Order the host vertices `E → K` and evaluate the polynomials on each pair in increasing
order. A monochromatic copy of the undirected power would contain `t` copies with the same
edge orientations, yielding a bad packing for the corresponding flip of the pattern.
-/

namespace Erdos571.Pattern

open MvPolynomial SimpleGraph

variable {R U E K : Type*}

/-- The two coordinate blocks of the smaller and larger host vertex, respectively. -/
private def sortedPoint [LinearOrder (E → K)] (s : Sym2 (E → K)) (p : Bool × E) : K :=
  (if p.1 then s.sup else s.inf) p.2

private theorem sortedPoint_pair [LinearOrder (E → K)] (z : Bool → E → K) (j : Bool) (a : E) :
    sortedPoint s(z false, z true) (j, a) = z (if z true < z false then !j else j) a := by
  by_cases h : z true < z false
  · cases j <;> simp [sortedPoint, h, h.le]
  · cases j <;> simp [sortedPoint, h, le_of_not_gt h]

private noncomputable def edgeColor [Field K] [LinearOrder (E → K)] {D : ℕ}
    (P : U → restrictTotalDegree (Bool × E) K D) (s : Sym2 (E → K)) (i : U) : K :=
  eval (sortedPoint s) (P i).val

private def colorGraph {V C : Type*} (color : Sym2 V → C) (v : C) : SimpleGraph V :=
  fromEdgeSet {s | color s = v}

/-- A fiber of size at least `t`, indexed injectively by `Fin t`. -/
private theorem exists_const_embedding {I O : Type*} [Fintype I] [Fintype O] [Nonempty O]
    (f : I → O) (t : ℕ) (h : Fintype.card O * t ≤ Fintype.card I) :
    ∃ (o : O) (s : Fin t ↪ I), ∀ l, f (s l) = o := by
  classical
  obtain ⟨o, ho⟩ := Fintype.exists_le_card_fiber_of_mul_le_card f h
  have hs : Fintype.card (Fin t) ≤ Fintype.card {l // f l = o} := by
    simpa only [Fintype.card_fin, Fintype.card_subtype] using ho
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le hs
  exact ⟨o, j.trans (.subtype _), fun l => (j l).property⟩

/-- In a single color class, a power copy would supply a common orientation and disjoint
placements hitting that color at every edge. -/
private theorem power_free_colorGraph (T : Pattern R U E) [Fintype E] [Field K]
    [LinearOrder (E → K)] {t D : ℕ} (P : U → restrictTotalDegree (Bool × E) K D)
    (hloop : T.NoLoops) (v : U → K)
    (hgood : ∀ (o : E → Bool) (r : R → E → K), ¬ (T.flip o).Bad t D r P v) :
    (T.power ((2 ^ Fintype.card E) * t)).Free (colorGraph (edgeColor P) v) := by
  classical
  rintro ⟨c⟩
  let N := (2 ^ Fintype.card E) * t
  let z (l : Fin N) (e : E) (j : Bool) := c (atCopy l (T.endpt e j))
  have adj (l : Fin N) (e : E) : (T.power N).Adj
      (atCopy l (T.endpt e false)) (atCopy l (T.endpt e true)) :=
    ⟨(Function.injective_id.sumMap (Prod.mk_right_injective l)).ne (hloop e),
      l, e, false, rfl, rfl⟩
  have hcolor (l : Fin N) (e : E) : edgeColor P s(z l e false, z l e true) = v :=
    (c.toHom.map_adj (adj l e)).1
  let orient (l : Fin N) (e : E) := decide (z l e true < z l e false)
  obtain ⟨o, f, hf⟩ := exists_const_embedding orient t (by simp [N])
  let r (a : R) := c (.inl a)
  let x (l : Fin t) (p : U × E) := c (.inr (f l, p.1)) p.2
  apply hgood o r
  refine ⟨x, ?_, ?_⟩
  · have he : pack r x = c ∘ Sum.map id (Prod.map f id) := by
      funext u
      cases u <;> rfl
    rw [he]
    exact c.injective.comp (Function.injective_id.sumMap (f.injective.prodMap Function.injective_id))
  · intro i l e
    have hread (j : Bool) (a : E) : (T.flip o).pt r (x l) e (j, a) =
        c (atCopy (f l) ((T.flip o).endpt e j)) a := by
      cases he : (T.flip o).endpt e j <;> simp [pt, jetPoint, subs, atCopy, he, r, x]
    have hpt : (T.flip o).pt r (x l) e = sortedPoint s(z (f l) e false, z (f l) e true) := by
      funext ⟨j, a⟩
      rw [hread, sortedPoint_pair]
      by_cases h : z (f l) e true < z (f l) e false <;>
        simp [flip, ← congrFun (hf l) e, orient, h] <;> rfl
    rw [hpt]
    exact congrFun (hcolor (f l) e) i

/-- The edge finsets of the color graphs are the fibers on the edges of the complete graph. -/
private theorem count_free_colorGraphs {V C W : Type*} [Fintype V] [Fintype C]
    (color : Sym2 V → C) (H : SimpleGraph W) (hfree : ∀ v, H.Free (colorGraph color v)) :
    (Fintype.card V).choose 2 ≤ Fintype.card C * extremalNumber (Fintype.card V) H := by
  classical
  let edges := (⊤ : SimpleGraph V).edgeFinset
  have fiber (v : C) : (edges.filter fun s => color s = v) = (colorGraph color v).edgeFinset := by
    ext s
    simp only [edges, Finset.mem_filter, mem_edgeFinset]
    simp [colorGraph, and_comm]
  calc
    (Fintype.card V).choose 2 = edges.card := card_edgeFinset_top_eq_card_choose_two.symm
    _ = ∑ v : C, (edges.filter fun s => color s = v).card :=
      Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
    _ ≤ ∑ _v : C, extremalNumber (Fintype.card V) H := by
      apply Finset.sum_le_sum
      intro v _
      rw [fiber]
      exact card_edgeFinset_le_extremalNumber (hfree v)
    _ = _ := by simp

/-- If every orientation avoids bad `t`-packings at every choice of roots and color, the
complete graph on `E → K` splits into `#K ^ #U` graphs free of the indicated power. -/
theorem choose_two_le_mul_extremalNumber_power (T : Pattern R U E) [Fintype U] [Fintype E]
    [Field K] [Fintype K] (t D : ℕ) (P : U → restrictTotalDegree (Bool × E) K D)
    (hloop : T.NoLoops)
    (hgood : ∀ (o : E → Bool) (r : R → E → K) (v : U → K), ¬ (T.flip o).Bad t D r P v) :
    (Fintype.card K ^ Fintype.card E).choose 2 ≤
      Fintype.card K ^ Fintype.card U *
        extremalNumber (Fintype.card K ^ Fintype.card E) (T.power ((2 ^ Fintype.card E) * t)) := by
  classical
  let : LinearOrder (E → K) := (Fintype.equivFin (E → K)).linearOrder
  simpa only [Fintype.card_fun] using
    count_free_colorGraphs (edgeColor P) (T.power ((2 ^ Fintype.card E) * t))
      (fun v => power_free_colorGraph T P hloop v (fun o r => hgood o r v))

end Erdos571.Pattern
