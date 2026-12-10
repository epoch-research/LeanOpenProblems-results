import Submission.EGInterfaces
import Submission.EGSplitCut

/-! Decompose a bipartite successor system into simple cycles, charging each
cycle to a unit of the original weak two-step descent count. -/

namespace EG

open Finset

/-- Induct on the edges still present, allowing the successor to change after
peeling off a simple cycle. The multiset in `Cost` records the exact partition. -/
private theorem cost_subset {V : Finset ℕ} {E : Edges} (hv : Valid V E) (A : Set ℕ)
    (ac : Across A E) (o : Orient E) (s : Finset E) (f : Equiv.Perm E)
    (hf : ∀ e, o.src (f e) = o.dst e) (hs : ∀ e ∈ s, f e ∈ s) :
    Cost (s.val.map Subtype.val) (Split.tally o f s) := by
  classical
  induction s using Finset.strongInductionOn generalizing f with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, by simp, by simp, by simp⟩
    obtain ⟨c⟩ := Split.segment_exists o f s hne hs
    obtain ⟨g, hg, hgs, hdrop⟩ := c.peel A ac hf hs
    obtain ⟨ps, hgood, hsum, hcard⟩ :=
      ih (s \ c.edges) (sdiff_ssubset c.edges_subset c.edges_nonempty) g hg hgs
    refine ⟨c.edges.val.map Subtype.val ::ₘ ps, ?_, ?_, ?_⟩
    · intro q hq
      rcases Multiset.mem_cons.mp hq with rfl | hq
      · exact c.good hv hf
      · exact hgood _ hq
    · have hpartition : (s \ c.edges).val + c.edges.val = s.val := by
        rw [sdiff_val, Multiset.sub_add_cancel (val_le_iff.mpr c.edges_subset)]
      rw [Multiset.sum_cons, hsum, add_comm, ← Multiset.map_add, hpartition]
    · rw [Multiset.card_cons]
      omega

/-- The weak two-step descents of any bipartite successor system pay for an
exact decomposition of its undirected edges into simple cycles. -/
theorem cost_of_succ (V : Finset ℕ) (E : Edges) (hv : Valid V E) (A : Set ℕ)
    (ac : Across A E) (o : Orient E) (f : Equiv.Perm E)
    (hf : ∀ e, o.src (f e) = o.dst e) : Cost E.val (descCount o f) := by
  have htotal : (Finset.univ : Finset E).val.map Subtype.val = E.val := by
    rw [← E.attach_eq_univ, attach_val, Multiset.attach_map_val]
  simpa only [htotal, Split.tally_card, descCount] using
    cost_subset hv A ac o univ f hf (by simp)

end EG
