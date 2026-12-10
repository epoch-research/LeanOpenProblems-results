import Submission.Stages
import Submission.KernelPath

/-! Color edge-disjoint short paths for vertex separation. Each path through
`x` can be charged to a distinct neighbor of `x` in the payload graph. -/
namespace EG184.Batching
open Finset Kernel

private lemma through_bound {P : Finset (Path ℕ)} {H : ES} (hPH : pathBody P ⊆ H)
    (hd : (P : Set (Path ℕ)).PairwiseDisjoint Path.edges) (x : ℕ) :
    (P.filter (fun q => x ∈ q.vs.toFinset)).card ≤ (nb H x).card := by
  classical
  let T := P.filter (fun q => x ∈ q.vs.toFinset)
  have inc (q : Path ℕ) (hq : q ∈ T) : ∃ y : ℕ, s(x,y) ∈ q.edges := by
    obtain ⟨e, he, hxe⟩ := mem_verts.mp (verts_on_path q (List.mem_toFinset.mp (mem_filter.mp hq).2))
    exact ⟨_, Sym2.other_spec hxe ▸ he⟩
  choose! f hf using inc
  apply card_le_card_of_injOn f
  · intro q hq; exact mem_nb.mpr (hPH (mem_biUnion.mpr ⟨q, (mem_filter.mp hq).1, hf q hq⟩))
  · intro q hq r hr h; by_contra hne
    exact disjoint_left.mp (hd (mem_filter.mp hq).1 (mem_filter.mp hr).1 hne)
      (hf q hq) (h.symm ▸ hf r hr)

open scoped Classical in
private lemma conflict_bound {P : Finset (Path ℕ)} {H : ES} {D : ℕ}
    (hPH : pathBody P ⊆ H) (hd : (P : Set (Path ℕ)).PairwiseDisjoint Path.edges)
    (hdeg : ∀ x ∈ verts H, (nb H x).card ≤ D) (q : Path ℕ) (hq : q ∈ P) (hlen : q.mid.length ≤ 1) :
    (P.filter (fun r => ¬ Disjoint q.vs.toFinset r.vs.toFinset)).card ≤ 3*D := by
  let V := q.vs.toFinset
  let thru (x : ℕ) := P.filter fun r => x ∈ r.vs.toFinset
  have hsub : P.filter (fun r => ¬ Disjoint V r.vs.toFinset) ⊆ V.biUnion thru := by
    intro r hr
    obtain ⟨x, hx, hrx⟩ := not_disjoint_iff.mp (mem_filter.mp hr).2
    exact mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨(mem_filter.mp hr).1,hrx⟩⟩
  have hVs : V ⊆ verts H := fun x hx => verts_mono ((subset_biUnion_of_mem Path.edges hq).trans hPH)
    (verts_on_path q (List.mem_toFinset.mp hx))
  have hcard : V.card ≤ 3 := calc
    _ ≤ q.vs.length := List.toFinset_card_le _
    _ ≤ _ := by simp only [Path.vs, List.length_cons, List.length_append, List.length_nil]; omega
  calc
    _ ≤ (V.biUnion thru).card := card_le_card hsub
    _ ≤ ∑ x ∈ V, (thru x).card := card_biUnion_le
    _ ≤ ∑ _ ∈ V, D := sum_le_sum fun x hx => (through_bound hPH hd x).trans (hdeg x (hVs hx))
    _ = V.card*D := by simp
    _ ≤ 3*D := Nat.mul_le_mul_right _ hcard

open scoped Classical in
private lemma greedy {α : Type*} (P : Finset α) (V : α → Block) (k : ℕ) (hk : 0 < k)
    (hb : ∀ q ∈ P, (P.filter (fun r => ¬ Disjoint (V q) (V r))).card < k) :
    ∃ c : α → Fin k, ∀ q ∈ P, ∀ r ∈ P, q ≠ r → c q = c r → Disjoint (V q) (V r) := by
  induction P using Finset.induction with
  | empty => exact ⟨fun _ => ⟨0,hk⟩, by simp⟩
  | @insert q P hn ih =>
    have hb' (r : α) (hr : r ∈ insert q P) : (P.filter (fun t => ¬ Disjoint (V r) (V t))).card < k :=
      (card_le_card (filter_subset_filter _ (subset_insert ..))).trans_lt (hb r hr)
    obtain ⟨c,hc⟩ := ih fun r hr => hb' r (mem_insert_of_mem hr)
    let F := P.filter fun r => ¬ Disjoint (V q) (V r)
    have hF : (F.image c).card < (univ : Finset (Fin k)).card := by
      simpa using (card_image_le (f := c) (s := F)).trans_lt (hb' q (mem_insert_self q P))
    obtain ⟨v, _, hv⟩ := exists_mem_notMem_of_card_lt_card hF
    have good (r : α) (hr : r ∈ P) (heq : v = c r) : Disjoint (V q) (V r) := by
      by_contra! h; exact hv (heq ▸ mem_image_of_mem c (mem_filter.mpr ⟨hr,h⟩))
    refine ⟨Function.update c q v, ?_⟩
    intro r hr t ht hne heq
    by_cases hrq : r = q
    · subst r; exact good t (mem_insert.mp ht |>.resolve_left hne.symm)
        (by simpa [Function.update_of_ne hne.symm] using heq)
    by_cases htq : t = q
    · subst t; exact (good r (mem_insert.mp hr |>.resolve_left hne)
        (by simpa [Function.update_of_ne hne] using heq.symm)).symm
    exact hc r ((mem_insert.mp hr).resolve_left hrq) t ((mem_insert.mp ht).resolve_left htq) hne
      (by simpa [Function.update_of_ne hrq, Function.update_of_ne htq] using heq)

/-- A partition by color, keeping both the edge accounting and the vertex
separation needed by the subsequent routing stage. -/
structure Colored {k : ℕ} (P : Finset (Path ℕ)) (f : Fin k → Finset (Path ℕ)) : Prop where
  sub : ∀ j, f j ⊆ P
  total : (∑ j, (f j).card) = P.card
  union_eq : univ.biUnion (fun j => pathBody (f j)) = pathBody P
  distinct : Set.univ.PairwiseDisjoint (fun j => pathBody (f j))
  separate : ∀ j, (f j : Set (Path ℕ)).PairwiseDisjoint (fun q => q.vs.toFinset)

/-- Three vertices per path and at most `D` incident paths per vertex. -/
theorem color_paths {P : Finset (Path ℕ)} {H : ES} {D k : ℕ} (hk : 3*D < k)
    (hPH : pathBody P ⊆ H) (hd : (P : Set (Path ℕ)).PairwiseDisjoint Path.edges)
    (hlen : ∀ q ∈ P, q.mid.length ≤ 1) (hdeg : ∀ x ∈ verts H, (nb H x).card ≤ D) :
    ∃ f : Fin k → Finset (Path ℕ), Colored P f := by
  classical
  obtain ⟨c,hc⟩ := greedy P (fun q => q.vs.toFinset) k (by omega) (fun q hq =>
    (conflict_bound hPH hd hdeg q hq (hlen q hq)).trans_lt hk)
  let f (j : Fin k) := P.filter fun q => c q = j
  refine ⟨f, fun _ => filter_subset .., (card_eq_sum_card_fiberwise (fun q (_ : q ∈ P) => mem_univ (c q))).symm, ?_, ?_, ?_⟩
  · ext e; constructor
    · intro he; obtain ⟨j, _, hj⟩ := mem_biUnion.mp he
      obtain ⟨q, hq, he⟩ := mem_biUnion.mp hj
      exact mem_biUnion.mpr ⟨q,(mem_filter.mp hq).1,he⟩
    · intro he; obtain ⟨q,hq,he⟩ := mem_biUnion.mp he
      exact mem_biUnion.mpr ⟨c q,mem_univ _,mem_biUnion.mpr ⟨q,mem_filter.mpr ⟨hq,rfl⟩,he⟩⟩
  · intro j _ t _ hjt
    apply disjoint_left.mpr; intro e he he'
    obtain ⟨q,hq,he⟩ := mem_biUnion.mp he; obtain ⟨r,hr,he'⟩ := mem_biUnion.mp he'
    obtain ⟨hq,hqj⟩ := mem_filter.mp hq; obtain ⟨hr,hrt⟩ := mem_filter.mp hr
    exact disjoint_left.mp (hd hq hr (by rintro rfl; exact hjt (hqj.symm.trans hrt))) he he'
  · intro j q hq r hr hne
    obtain ⟨hq,hqj⟩ := mem_filter.mp hq; obtain ⟨hr,hrj⟩ := mem_filter.mp hr
    exact hc q hq r hr hne (hqj.trans hrj.symm)

end EG184.Batching
