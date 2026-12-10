import Submission.FamilyGap713

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! # Apply the family gap to a restriction with at most `q²` vertices

Only the excellent induced graph is padded. Images of a copy of the split Fano
in the padded graph lie in the unpadded vertex set, since it has no isolates. -/

namespace Erdos713.BaseFinish713
open SimpleGraph Finset
open scoped Classical

variable {V W X : Type*}

/-- Isolated padding along an embedding preserves the ordered-common-neighbour property. -/
theorem codegUnique_map {G : SimpleGraph V} (e : V ↪ W) (hu : CodegUnique G) :
    CodegUnique (G.map e) := by
  intro u v huv p r hup hvp hur hvr
  obtain ⟨a,b,hab,rfl,rfl⟩ := (map_adj e G _ _).mp hup
  obtain ⟨c,d,hcd,rfl,rfl⟩ := (map_adj e G _ _).mp hvr
  exact congrArg e (hu (fun he => huv (congrArg e he)) hab (map_adj_apply.mp hvp)
    (map_adj_apply.mp hur) hcd)

/-- A pattern without isolates cannot use any of the padding labels. -/
theorem copy_of_copy_map {K : SimpleGraph X} (hK : ∀ x, ∃ y, K.Adj x y)
    {G : SimpleGraph V} (e : V ↪ W) (f : K.Copy (G.map e)) : Nonempty (K.Copy G) := by
  have pre (x : X) : ∃ a : V, e a = f x := by
    obtain ⟨y,hxy⟩ := hK x
    obtain ⟨a,_,_,ha,_⟩ := (map_adj e G _ _).mp (f.toHom.map_rel hxy)
    exact ⟨a,ha⟩
  choose g hg using pre
  refine ⟨⟨⟨g,?_⟩,?_⟩⟩
  · intro x y hxy
    apply (map_adj_apply (f := e)).mp
    rw [hg,hg]; exact f.toHom.map_rel hxy
  · intro x y hxy
    exact f.injective ((hg x).symm.trans ((congrArg e hxy).trans (hg y)))

variable [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Version of the family extremal upper bound with an inequality on the order. -/
theorem edges_le_family_of_card_le {n : ℕ} (hn : Fintype.card V ≤ n)
    (hu : CodegUnique G) (hf : Polarity.H.Free G) : G.edgeFinset.card ≤ FamilyExt.fe n := by
  let e := (Fintype.equivFin V).toEmbedding.trans (Fin.castLEEmb hn)
  have ha : ∀ x, ∃ y, Polarity.H.Adj x y := by decide
  have hf' : Polarity.H.Free (G.map e) := fun ⟨f⟩ => hf (copy_of_copy_map ha e f)
  have h := FamilyExt.card_edges_le_fe (codegUnique_map e hu) hf'
  simpa only [card_edgeFinset_map, Fintype.card_fin] using h

/-- At a missing order, density at the strict-gap threshold already forces a copy. -/
theorem original_of_gap (j : ℕ) (hq : 10^40 ≤ 3*2^j) (hn : Fintype.card V ≤ (3*2^j)^2)
    (hu : CodegUnique G) (he : (1-1/10^40)*((3:ℝ)*2^j)^3 ≤ 2*(G.edgeFinset.card : ℝ)) :
    Nonempty (Polarity.H.Copy G) := by
  by_contra hf
  have h := edges_le_family_of_card_le G hn hu hf
  have h' : (G.edgeFinset.card : ℝ) ≤ FamilyExt.fe ((3*2^j)^2) := by exact_mod_cast h
  linarith only [he,h',FamilyGap.missing_orders_gap j hq]

/-- The degree mass retained by the actual induced graph on `Y`, with the
lost oriented edges charged to the ambient degrees on its complement. -/
theorem degree_sum_le_induced (Y : Finset V) :
    (∑ v, (G.degree v : ℝ)) ≤ 2*((G.induce (Y : Set V)).edgeFinset.card : ℝ) +
      2*(∑ v ∈ univ \ Y, (G.degree v : ℝ)) := by
  let C := G.induce (Y : Set V)
  have row (v : (Y : Set V)) : C.degree v = ((G.neighborFinset v) ∩ Y).card := by
    have h := congrArg Finset.card (map_neighborFinset_induce (G := G) v)
    simpa only [card_map, card_neighborFinset_eq_degree, ← card_neighborSet_eq_degree,
      ← Nat.card_eq_fintype_card, toFinset_coe] using h
  have hin : (∑ v ∈ Y, ((G.neighborFinset v) ∩ Y).card) = 2*C.edgeFinset.card := calc
    _ = ∑ v : (Y : Set V), ((G.neighborFinset v) ∩ Y).card := (sum_coe_sort Y _).symm
    _ = ∑ v, C.degree v := sum_congr rfl fun v _ => (row v).symm
    _ = _ := C.sum_degrees_eq_twice_card_edges
  have h := PencilChoice.sum_degree_le_internal_add_twice_bad G Y
  rw [hin] at h
  exact_mod_cast h

end Erdos713.BaseFinish713
