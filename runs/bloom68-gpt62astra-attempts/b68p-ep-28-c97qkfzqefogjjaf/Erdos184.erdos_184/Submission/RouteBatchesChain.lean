import Submission.RouteBatchesSpend
import Submission.RouteBatchesWords

/-! # Routing one cyclically ordered batch

For a suffix ending back at `first.a`, the trace excludes that final vertex.
Thus the empty suffix has empty word, and a step prepends just the rod word
and its fresh internal sites. `A` is local to the current batch.
-/

namespace EG.Route.Closing

variable {V : Type*} [DecidableEq V]

private structure Trace (R A : Finset V) (first : Rod V) (b : Batch V) (Q : ES V)
    (w : List V) : Prop where
  starts : w.headD first.a = (b.headD first).a
  long : b ≠ [] → 3 ≤ w.length
  nodup : w.Nodup
  support : ∀ v ∈ w, v ∈ b.flatMap Rod.word ∨ v ∈ R \ A
  edges : (links (w ++ [first.a])).toFinset = (b.flatMap Rod.edgeList).toFinset ∪ Q

variable {W R A : Finset V} {E H Q : ES V} {rel : V → V → Prop} {m f d t : ℕ}

private theorem Trace.empty (R A : Finset V) (first : Rod V) : Trace R A first [] ∅ [] :=
  ⟨rfl, by simp, by simp, by simp, rfl⟩

private theorem Trace.prepend {first p : Rod V} {ps : Batch V} {s w : List V}
    (tr : Trace R (A ∪ s.toFinset) first ps Q w) (hWR : Disjoint W R)
    (hn : ((p :: ps).flatMap Rod.word).Nodup)
    (hsup : ∀ v ∈ (p :: ps).flatMap Rod.word, v ∈ W)
    (hsne : s ≠ []) (hsn : s.Nodup) (hs : ∀ v ∈ s, v ∈ R \ A) :
    Trace R A first (p :: ps) (joinEdges p.z (ps.headD first).a s ∪ Q) (p.word ++ (s ++ w)) := by
  obtain ⟨hp, _, hpt⟩ := List.nodup_append'.mp hn
  have hpW {v} (hv : v ∈ p.word) := hsup v (List.mem_append_left _ hv)
  have htW {v} (hv : v ∈ ps.flatMap Rod.word) := hsup v (List.mem_append_right _ hv)
  have hsR {v} (hv : v ∈ s) := (Finset.mem_sdiff.mp (hs v hv)).1
  have hps : p.word.Disjoint s := fun _ hv hm => Finset.disjoint_left.mp hWR (hpW hv) (hsR hm)
  have hpw : p.word.Disjoint w := by
    intro v hv hw
    rcases tr.support v hw with ht | hR
    · exact hpt hv ht
    · exact Finset.disjoint_left.mp hWR (hpW hv) (Finset.mem_sdiff.mp hR).1
  have hsw : s.Disjoint w := by
    intro v hs' hw
    rcases tr.support v hw with ht | hR
    · exact Finset.disjoint_left.mp hWR (htW ht) (hsR hs')
    · exact (Finset.mem_sdiff.mp hR).2 (Finset.mem_union_right _ (List.mem_toFinset.mpr hs'))
  refine ⟨rfl, fun _ => ?_, hp.append (hsn.append tr.nodup hsw) ?_, ?_, ?_⟩
  · have := List.length_pos_iff.mpr hsne
    simp only [List.length_append, Rod.word, List.length_cons]
    omega
  · intro v hv hm
    exact (List.mem_append.mp hm).elim (hps hv) (hpw hv)
  · intro v hv
    rcases List.mem_append.mp hv with hp | hsw
    · exact Or.inl (List.mem_append_left _ hp)
    rcases List.mem_append.mp hsw with hs' | hw
    · exact Or.inr (hs v hs')
    rcases tr.support v hw with ht | hR
    · exact Or.inl (List.mem_append_right _ ht)
    · exact Or.inr (Finset.sdiff_subset_sdiff_right R Finset.subset_union_left hR)
  · obtain ⟨l, hl⟩ : ∃ l, w ++ [first.a] = (ps.headD first).a :: l := by
      rw [← tr.starts]
      cases w <;> simp
    have hb : links ((p.word ++ (s ++ w)) ++ [first.a]) =
        p.edgeList ++ (links (p.z :: (s ++ [(ps.headD first).a])) ++ links (w ++ [first.a])) := by
      rw [List.append_assoc, List.append_assoc, hl, links_block]
    rw [hb, List.toFinset_append, List.toFinset_append, tr.edges, List.flatMap_cons, List.toFinset_append]
    unfold joinEdges
    ac_rfl

/-- Route the requests of a suffix in order. Each recursive call sees all
preceding connector edges and all sites already used in this batch. -/
private theorem routeChain (hWR : Disjoint W R) (join : CanJoin E W R rel m f d t)
    (first : Rod V) (b : Batch V) (hn : (b.flatMap Rod.word).Nodup)
    (hsup : ∀ v ∈ b.flatMap Rod.word, v ∈ W)
    (hg : ∀ pq ∈ gaps first b, pq.1.z ∈ W ∧ pq.2.a ∈ W ∧ pq.1.z ≠ pq.2.a ∧ rel pq.1.z pq.2.a)
    (budget : Budget W E H m d (b.length * t) (charges first b)) (hA : A ⊆ R)
    (haf : A.card + b.length * t ≤ f) :
    ∃ w Q, Trace R A first b Q w ∧ Spent W E H Q (b.length * t) (charges first b) := by
  induction b generalizing A H with
  | nil => exact ⟨[], ∅, Trace.empty .., by simpa [charges, gaps] using Spent.empty W E H⟩
  | cons p ps ih =>
    have hcost : (p :: ps).length * t = t + ps.length * t := by simp [Nat.add_mul, Nat.add_comm]
    rw [hcost, charges_cons] at budget ⊢
    rw [hcost] at haf
    obtain ⟨ha, hb, hab, hr⟩ := hg (p, ps.headD first) (.head _)
    obtain ⟨s, hsne, hsn, hs, ht, he⟩ := join H budget.sub (by have := budget.size; omega)
      A hA (by omega) p.z ha (ps.headD first).a hb hab hr
      (by have := budget.load p.z ha; omega) (by have := budget.load (ps.headD first).a hb; omega)
    have spend := spent_join hWR hsne hs ht he
    have hAR : A ∪ s.toFinset ⊆ R := Finset.union_subset hA fun _ hv =>
      (Finset.mem_sdiff.mp (hs _ (List.mem_toFinset.mp hv))).1
    have hAf : (A ∪ s.toFinset).card + ps.length * t ≤ f := by
      have := Finset.card_union_le A s.toFinset
      have := s.toFinset_card_le
      omega
    obtain ⟨w, Q, tr, rest⟩ := ih (List.nodup_append'.mp hn).2.1
      (fun v hv => hsup v (List.mem_append_right _ hv)) (fun pq hm => hg pq (.tail _ hm))
      (budget.advance spend) hAR hAf
    exact ⟨_, _, tr.prepend hWR hn hsup hsne hsn hs, spend.append rest⟩

/-- The hypotheses that can be restricted to a single batch without reference
to the other payload edges. -/
structure Ready (W : Finset V) (rel : V → V → Prop) (b : Batch V) (t f : ℕ) : Prop where
  nonempty : b ≠ []
  nodup : (b.flatMap Rod.word).Nodup
  support : ∀ p ∈ b, ∀ v ∈ p.word, v ∈ W
  aligned : Aligned rel b
  width : b.length * t ≤ f

theorem routeBatch (hWR : Disjoint W R) (join : CanJoin E W R rel m f d t)
    {b : Batch V} (ready : Ready W rel b t f)
    (budget : Budget W E H m d (b.length * t) (b.flatMap Rod.ends)) :
    ∃ Q, Spent W E H Q (b.length * t) (b.flatMap Rod.ends) ∧
      Part ((b.flatMap Rod.edgeList).toFinset ∪ Q) 1 := by
  cases b with
  | nil => exact (ready.nonempty rfl).elim
  | cons p ps =>
    have cap : Budget W E H m d ((p :: ps).length * t) (charges p (p :: ps)) :=
      ⟨budget.sub, budget.size, fun v hv => (count_charges p ps v).symm ▸ budget.load v hv⟩
    obtain ⟨w, Q, tr, spend⟩ := routeChain hWR join p (p :: ps) ready.nodup
      (fun v hv => by obtain ⟨q,hq,hv⟩ := List.mem_flatMap.mp hv; exact ready.support q hq v hv)
      (gaps_ready ready.nodup ready.support ready.aligned) cap (A := ∅) (by simp) (by simpa using ready.width)
    have hlen := tr.long ready.nonempty
    have hring : ring w = links (w ++ [p.a]) := by
      cases w with
      | nil => simp at hlen
      | cons a l =>
        have h : a = p.a := tr.starts
        simp only [ring, h]
    refine ⟨Q, ⟨spend.sub, spend.outside, spend.size, fun v hv => count_charges p ps v ▸ spend.load v hv⟩, ?_⟩
    rw [← tr.edges, ← hring]
    exact Part.cycle w tr.nodup hlen

end EG.Route.Closing
