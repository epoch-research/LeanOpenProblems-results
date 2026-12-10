import Submission.Paths.Basic
import Submission.Paths.EdgeList
import Submission.Paths.RunBase
import Submission.Paths.Nesting
/-! Extract normalized path families from a nested transition system. -/
namespace Erdos184
open SimpleGraph Finset
variable {V E : Type*} [Fintype V] [LinearOrder V] [Fintype E] {G : SimpleGraph V}

open scoped Classical in
theorem NestedTurns.orbit_meets_cut (T : NestedTurns G E) (e : E) :
    ∃ b ∈ T.cut, T.perm.SameCycle e b := by
  classical
  let span (i : E) := univ.filter (fun x : V ↦ min (T.tail i) (T.head i) ≤ x ∧ x ≤ max (T.tail i) (T.head i))
  have less (i : E) (hi : i ∉ T.cut) : (span (T.perm i)).card < (span i).card := by
    apply card_lt_card
    have h := T.consistent i hi
    have hn := T.narrow i hi
    have sub : span (T.perm i) ⊆ span i := by
      simp only [span, subset_iff, mem_filter, mem_univ, true_and, ← h]
      rcases hn with hn | hn <;> intro x hx <;> grind
    rw [ssubset_iff_of_subset sub]
    refine ⟨T.tail i, ?_, ?_⟩
    · simp [span]
    · rcases hn with hn | hn <;> simp only [span, mem_filter, mem_univ, true_and, ← h] <;> grind
  let S := univ.filter (fun j ↦ T.perm.SameCycle e j)
  have hS : S.Nonempty := ⟨e, mem_filter.mpr ⟨mem_univ _, Equiv.Perm.SameCycle.refl T.perm e⟩⟩
  obtain ⟨b, hb, hbmin⟩ := S.exists_min_image (fun i ↦ (span i).card) hS
  have hsc : T.perm.SameCycle e b := (mem_filter.mp hb).2
  refine ⟨b, ?_, hsc⟩
  by_contra hc
  exact (less b hc).not_ge (hbmin _ (mem_filter.mpr ⟨mem_univ _, hsc.apply_right⟩))

/-- Helper for normalizing arbitrary finite path indices using a cardinal equivalence. -/
private theorem filter_le_fiber {I J A : Type*} [Fintype I] [DecidableEq J]
    [DecidableEq A] (s : Finset J) (f : I ≃ s) (h : J → A) (a : A) :
    (univ.filter fun i : I ↦ h (f i) = a).card ≤ (s.filter fun j ↦ h j = a).card := by
  apply card_le_card_of_injOn (fun i : I ↦ (f i).val)
  · intro i hi
    exact mem_filter.mpr ⟨(f i).prop,(mem_filter.mp hi).2⟩
  · exact (Subtype.val_injective.comp f.injective).injOn

open scoped Classical in
/-- Convert extracted simple edge-list segments into a bounded endpoint-load cover. -/
theorem NestedTurns.cover_of_runs [DecidableEq E] (T : NestedTurns G E)
    (R : Wheel184.PermRuns T.perm T.cut)
    (hnd : ∀ b : T.cut, (T.tail ((R.run b).head (R.nonempty b)) :: (R.run b).map T.head).Nodup) :
    Nonempty (PackedPaths G) := by
  classical
  let k := T.cut.card
  let f : Fin k ≃ T.cut := T.cut.equivFin.symm
  let src (i : Fin k) := T.tail ((R.run (f i)).head (R.nonempty (f i)))
  let dst (i : Fin k) := T.head ((R.run (f i)).getLast (R.nonempty (f i)))
  have build (i : Fin k) : ∃ w : G.Walk (src i) (dst i), w.IsPath ∧
       w.edges = (R.run (f i)).map (fun e ↦ s(T.tail e, T.head e)) := by
    have hc := (R.chain (f i)).imp (fun ⦃a b⦄ (hab : a ∉ T.cut ∧ T.perm a = b) ↦
      show T.head a = T.tail b from hab.2 ▸ T.consistent a hab.1)
    obtain ⟨w, hs, _, he⟩ := EdgeList.exists_path T.tail T.head G T.adj
      (R.run (f i)) (R.nonempty _) hc (hnd _)
    exact ⟨w, hs, he⟩
  choose W hs he using build
  refine ⟨⟨k, src, dst, W, hs, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro i
    have hn := R.nonempty (f i)
    simpa only [← Walk.length_edges, he, List.length_map, List.length_pos_iff] using hn
  · intro i j hij
    refine Set.disjoint_left.mpr ?_
    intro e hei hej
    have hei' := (Walk.mem_edgeSet.mp hei)
    have hej' := (Walk.mem_edgeSet.mp hej)
    rw [he, List.mem_map] at hei' hej'
    obtain ⟨a, ha, ea⟩ := hei'
    obtain ⟨b, hb, eb⟩ := hej'
    obtain rfl := T.inj (ea.trans eb.symm)
    exact hij (f.injective ((R.covers a).unique ha hb))
  · refine le_trans (card_le_card ?_) T.missing
    intro e h0
    obtain ⟨hg, hm⟩ := mem_sdiff.mp h0
    refine mem_sdiff.mpr ⟨hg, ?_⟩
    intro hi
    obtain ⟨a, _, rfl⟩ := mem_image.mp hi
    obtain ⟨b, hb, _⟩ := R.covers a
    apply hm
    apply mem_biUnion.mpr ⟨f.symm b, mem_univ _, ?_⟩
    rw [List.mem_toFinset, he, List.mem_map, f.apply_symm_apply]
    exact ⟨a, hb, rfl⟩
  · intro v
    calc
      _ ≤ (T.cut.filter fun b ↦ T.tail (T.perm b) = v).card +
          (T.cut.filter fun b ↦ T.head b = v).card := by
          apply Nat.add_le_add
          · simpa only [src, R.start_eq, Function.comp_apply, Classical.decEq] using filter_le_fiber T.cut f (T.tail ∘ T.perm) v
          · convert! (filter_le_fiber T.cut (f.trans R.next) T.head v) using 1
            congr 1
            ext i
            simp only [mem_filter, mem_univ, true_and, dst, R.end_eq, Equiv.trans_apply]
            constructor
            · exact fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
            · exact fun h => (Finset.mem_filter.mp h).2
      _ ≤ _ := by simpa [add_comm] using T.few_at v
  · have hb (v : V) : (T.cut.filter fun e ↦ T.head e = v).card ≤ 8 :=
       le_trans (Nat.le_add_right ..) (T.few_at v)
    have hbb := T.cut.card_le_mul_card_image 8 (f := T.head) (fun v _ => hb v)
    exact le_trans hbb <| Nat.mul_le_mul_left _ (card_le_univ _)
/-- Existence of the endpoint-controlled path cover from an ordered transition certificate. -/
theorem NestedTurns.cover (T : NestedTurns G E) : Nonempty (PackedPaths G) := by
  classical
  obtain ⟨R⟩ := Wheel184.nonempty_runs T.perm T.cut T.orbit_meets_cut
  apply T.cover_of_runs R
  intro b
  apply Nesting.chain_support_nodup T.tail T.head _ _ (fun e ↦ (T.adj e).ne)
  refine (R.chain b).imp ?_
  rintro i _ ⟨hi,rfl⟩
  exact ⟨T.consistent i hi,T.narrow i hi⟩

end Erdos184
