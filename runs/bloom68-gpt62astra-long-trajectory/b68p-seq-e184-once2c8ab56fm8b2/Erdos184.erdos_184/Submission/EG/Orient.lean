import Submission.EG.Traces
import Submission.EG.OrientBlocks

/-! # Orienting an even graph with few two-step descents

First orient the edges so that each consecutive pair at each vertex has one incoming
and one outgoing edge. Then send each incoming edge to the outgoing edge of the next
pair, cyclically at its arrival vertex. Only a transition from the final pair can descend.
-/

namespace EG

/-- Orient the paired circuits, expressed as a perfect matching of blocks to edges.
Here `f` identifies block ports and edge ports. Hall's condition follows by counting
ports (there are two per block and two per edge). The unused ports form the other matching. -/
private theorem split_ports {B A : Type*} [Fintype B] [Fintype A] (f : B × Bool ≃ A × Bool) :
    ∃ (t : B → Bool) (outgoing incoming : B ≃ A),
      (∀ b, (f (b, t b)).1 = outgoing b) ∧
      (∀ b, (f (b, !(t b))).1 = incoming b) := by
  classical
  let incident (b : B) : Finset A := Finset.univ.image fun c : Bool => (f (b, c)).1
  have hall (S : Finset B) : S.card ≤ (S.biUnion incident).card := by
    have h : (S ×ˢ (Finset.univ : Finset Bool)).card ≤
        (S.biUnion incident ×ˢ (Finset.univ : Finset Bool)).card := by
      refine Finset.card_le_card_of_injOn f ?_ f.injective.injOn
      rintro ⟨b, c⟩ hbc
      exact Finset.mem_product.mpr ⟨Finset.mem_biUnion.mpr
        ⟨b, (Finset.mem_product.mp hbc).1, Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩⟩,
        Finset.mem_univ _⟩
    simp only [Finset.card_product, Finset.card_univ, Fintype.card_bool] at h
    omega
  obtain ⟨g, hg, hmem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' incident).mp hall
  have hcard : Fintype.card B = Fintype.card A := by
    have h := Fintype.card_congr f
    simp only [Fintype.card_prod, Fintype.card_bool] at h
    omega
  let out := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg, hcard⟩)
  have hex (b : B) : ∃ c : Bool, (f (b, c)).1 = out b := by
    obtain ⟨c, -, hc⟩ := Finset.mem_image.mp (hmem b)
    exact ⟨c, hc⟩
  choose t ht using hex
  let inc (b : B) := (f (b, !(t b))).1
  have hsurj : Function.Surjective inc := by
    intro e
    let b := out.symm e
    let q := f (b, t b)
    obtain ⟨⟨b', c'⟩, hbc⟩ := f.surjective (e, !q.2)
    have hc : c' = !(t b') := by
      apply Bool.eq_not_of_ne
      rintro rfl
      have hmatch : out b' = e := (ht b').symm.trans (congrArg Prod.fst hbc)
      have hb : b' = b := out.injective (hmatch.trans (out.apply_symm_apply e).symm)
      subst b'
      have hs : q.2 = !q.2 := congrArg Prod.snd hbc
      exact (Bool.eq_not_self _).mp hs
    refine ⟨b', ?_⟩
    change (f (b', !(t b'))).1 = e
    rw [← hc]
    exact congrArg Prod.fst hbc
  exact ⟨t, out, Equiv.ofBijective inc ((Fintype.bijective_iff_surjective_and_card inc).mpr
    ⟨hsurj, hcard⟩), ht, fun _ => rfl⟩

open Orient in
/-- An even graph admits a cyclic successor on its edges with at most one
predecessor-to-successor label descent per vertex. -/
theorem orient_low {W : Finset ℕ} {E : Edges} (hE : On W E) (he : EvenDeg W E) :
    ∃ (p : Equiv.Perm E) (s : E → ℕ), Fits p s ∧ dCount p s ≤ W.card := by
  classical
  obtain ⟨t, out, inc, ho, hi⟩ := split_ports (flags hE he)
  let p := inc.symm.trans ((nextBlock W E).trans out)
  let s (e : E) : ℕ := (out.symm e).1.val
  have dest (e : E) : out.symm (p e) = nextBlock W E (inc.symm e) := by simp [p]
  have at_dest (e : E) : s (p e) = (inc.symm e).1.val := by
    change (out.symm (p e)).1.val = _
    rw [dest, nextBlock_vertex]
  -- Outgoing and incoming ports of the same edge read its endpoints in reverse order.
  have ends (e : E) : s e = label he (inc.symm e) (!(t (inc.symm e))) ∧
      label he (out.symm e) (t (out.symm e)) = (inc.symm e).1.val := by
    apply flag_cross hE he
    · rw [ho, hi, out.apply_symm_apply, inc.apply_symm_apply]
    · intro h
      have hb : out.symm e = inc.symm e := congrArg Prod.fst h
      have ht : t (out.symm e) = !(t (inc.symm e)) := congrArg Prod.snd h
      rw [hb] at ht
      exact (Bool.eq_not_self _).mp ht
  refine ⟨p, s, ?_, ?_⟩
  · intro e
    rw [at_dest, ← (ends e).2]
    change edge (out.symm e).1.val (label he (out.symm e) (t (out.symm e))) = e.val
    rw [← flag_edge hE he, ho, out.apply_symm_apply]
  · have bad_last (e : E) (h : s (p (p e)) < s e) : Last (inc.symm e) := by
      by_contra hn
      have hlt := label_lt_next he (inc.symm e) hn (!(t (inc.symm e)))
        (t (nextBlock W E (inc.symm e)))
      rw [← (ends e).1, ← dest e, (ends (p e)).2, ← at_dest (p e)] at hlt
      exact lt_asymm h hlt
    unfold dCount
    refine Finset.card_le_card_of_injOn (fun e : E => (inc.symm e).1.val) ?_ ?_
    · exact fun e _ => (inc.symm e).1.property
    · intro e he₁ e' he₂ hv
      apply inc.symm.injective
      exact eq_of_last (bad_last e (Finset.mem_filter.mp he₁).2)
        (bad_last e' (Finset.mem_filter.mp he₂).2) (Subtype.ext hv)

end EG
