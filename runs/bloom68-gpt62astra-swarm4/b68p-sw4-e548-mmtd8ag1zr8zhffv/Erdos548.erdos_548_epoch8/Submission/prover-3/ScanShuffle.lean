import Submission.ScanBase

/-! # Shuffling rejection blocks between scans with the same source multiplicities -/

namespace Erdos548.Scan

open List

variable {V W : Type*}

/-- If the sources already agree slot by slot, record the old child of each
new slot in `p`. Validity makes each update fresh, so the table retains its
initial values on `seen`. -/
private theorem child_map_of_aligned {bs ds : List (V × V)} {seen : List V}
    (hn : Valid seen bs) (hs : bs.map Prod.fst = ds.map Prod.fst) (init : V → V) :
    ∃ p : V → V, bs.map (fun z => (z.1, p z.2)) = ds ∧ ∀ v ∈ seen, p v = init v := by
  classical
  induction bs generalizing ds seen init with
  | nil =>
    have hd : ds = [] := map_eq_nil_iff.mp hs.symm
    exact ⟨init, hd.symm, fun _ _ => rfl⟩
  | cons z bs ih =>
    cases ds with
    | nil => simp at hs
    | cons d ds =>
      obtain ⟨hsrc, ht⟩ := cons.inj hs
      obtain ⟨_, hfresh, hv⟩ := hn
      obtain ⟨p, hp, hseen⟩ := ih hv ht (Function.update init z.2 d.2)
      have hc : p z.2 = d.2 := by simpa using hseen z.2 (mem_cons_self ..)
      refine ⟨p, by simp only [map_cons, hsrc, hc, hp], ?_⟩
      intro v hmem
      have hne : v ≠ z.2 := fun he => hfresh (he ▸ hmem)
      exact (hseen v (mem_cons_of_mem _ hmem)).trans (Function.update_of_ne hne ..)

/-- Up to permutation a word consists of all label images, all rejection
blocks, and the unchanged tail. No disjointness of these letters is needed. -/
private theorem word_perm_parts (r : V) (es : List (V × V)) (f : V → W)
    (b : V → List W) (tail : List W) :
    (word r es f b tail).Perm (((labels r es).map f ++ es.flatMap (fun z => b z.2)) ++ tail) := by
  have hseg : (segment f b es).Perm ((es.map fun z => f z.2) ++ es.flatMap (fun z => b z.2)) :=
    (Perm.flatMap_left es (fun z _ => perm_append_singleton (f z.2) (b z.2))).trans
      (map_append_flatMap_perm es (fun z => f z.2) (fun z => b z.2)).symm
  simpa only [word, labels, map_cons, map_map, Function.comp_def, cons_append] using
    (hseg.append_right tail).cons (f r)

/-- Match slots once, independently of the host, the label images, and the
blocks. Equal sources preserve rejection, and every old slot is hit. Only
the destination plan needs to be valid. -/
theorem exists_shuffle_of_perm {r s : V} {es bs : List (V × V)} (hn : Valid [s] bs)
    (hs : (es.map Prod.fst).Perm (bs.map Prod.fst)) (hl : (labels r es).Perm (labels s bs)) :
    ∃ sh : (V → List W) → (V → List W),
      (∀ (f : V → W) b tail, (word r es f b tail).Perm (word s bs f (sh b) tail)) ∧
      (∀ (G : SimpleGraph W) f b, Rejects G es f b → Rejects G bs f (sh b)) ∧
      (∀ b b', (∀ z ∈ bs, sh b z.2 = sh b' z.2) → ∀ z ∈ es, b z.2 = b' z.2) := by
  -- Lift the source permutation to whole edges, keeping repeated sources as distinct slots.
  obtain ⟨ds, hsrc, hd⟩ : ∃ ds : List (V × V), bs.map Prod.fst = ds.map Prod.fst ∧ ds.Perm es := by
    change Relation.Comp (fun xs ys => xs = ys.map Prod.fst) List.Perm (bs.map Prod.fst) es
    rw [List.eq_map_comp_perm]
    exact hs.symm
  obtain ⟨p, hp, _⟩ := child_map_of_aligned hn hsrc id
  have hm : (bs.map (fun z => (z.1, p z.2))).Perm es := by rwa [hp]
  refine ⟨fun b v => b (p v), ?_, ?_, ?_⟩
  · intro f b tail
    have hb : (es.flatMap fun z => b z.2).Perm (bs.flatMap fun z => b (p z.2)) := by
      simpa only [flatMap_map, Function.comp_def] using hm.symm.flatMap_right (fun z => b z.2)
    exact (word_perm_parts r es f b tail).trans <| (((hl.map f).append hb).append_right tail).trans
      (word_perm_parts s bs f (fun v => b (p v)) tail).symm
  · intro G f b hrej z hz x hx
    exact hrej (z.1, p z.2) (hm.mem_iff.mp (mem_map_of_mem (f := fun d => (d.1, p d.2)) hz)) x hx
  · intro b b' he z hz
    obtain ⟨d, hd', rfl⟩ := mem_map.mp (hm.mem_iff.mpr hz)
    exact he d hd'

-- Retain the named `ho` hypothesis in the two-valid-plan interface.
set_option linter.unusedVariables false in
/-- Shuffle the blocks of a scan ending in `e` into a scan rooted at `e.1`. -/
theorem exists_shuffle {r : V} {as bs : List (V × V)} {e : V × V}
    (ho : Valid [r] (as ++ [e])) (hn : Valid [e.1] bs)
    (hs : ((as ++ [e]).map Prod.fst).Perm (bs.map Prod.fst))
    (hl : (labels r (as ++ [e])).Perm (labels e.1 bs)) :
    ∃ sh : (V → List W) → (V → List W),
      (∀ (f : V → W) b tail, (word r (as ++ [e]) f b tail).Perm (word e.1 bs f (sh b) tail)) ∧
      (∀ (G : SimpleGraph W) f b, Rejects G (as ++ [e]) f b → Rejects G bs f (sh b)) ∧
      (∀ b b', (∀ z ∈ bs, sh b z.2 = sh b' z.2) → ∀ z ∈ as ++ [e], b z.2 = b' z.2) :=
  exists_shuffle_of_perm hn hs hl

end Erdos548.Scan
