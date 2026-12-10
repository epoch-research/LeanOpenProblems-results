import Submission.ESSextract

/-! # Reordering a charged scan into a uniquely readable permutation

A frame consists of the selected host vertices, the successive blocks of failed comparisons,
and the suffix following the marked neighbor. Rerooting the selected tree changes the order in
which we write the blocks. Each is followed by a neighbor of the very vertex tested during that
block, so the reordered word uniquely determines all the data of the marked pair.
-/

namespace ESS

variable {V : Type*}

private structure Frame (V : Type*) where
  vertex : ℕ → V
  block : ℕ → List V
  tail : List V

private def Frame.word (f : Frame V) (r : ℕ) (steps : List (ℕ × ℕ)) : List V :=
  f.vertex r :: assemble f.vertex f.block steps f.tail

private def Frame.Fits (f : Frame V) (G : SimpleGraph V) (p : ℕ → ℕ) (m : ℕ) : Prop :=
  G.Adj (f.vertex 0) (f.vertex (m+1)) ∧
  (∀ b < m, G.Adj (f.vertex (p b)) (f.vertex (b+1))) ∧
  ∀ b ≤ m, ∀ z ∈ f.block b, ¬ G.Adj (f.vertex (p b)) z

private theorem assemble_perm (v : ℕ → V) (B : ℕ → List V) (steps : List (ℕ × ℕ)) (tail : List V) :
    (assemble v B steps tail).Perm (((steps.map Prod.snd).map v) ++
      ((steps.map Prod.fst).flatMap B ++ tail)) := by
  induction steps with
  | nil => simp [assemble]
  | cons step steps ih =>
    rcases step with ⟨b,t⟩
    refine ((ih.cons (v t)).append_left (B b)).trans ?_
    simpa only [List.map_cons, List.flatMap_cons, List.cons_append, List.append_assoc] using
      List.perm_append_comm_assoc (B b) (v t :: (steps.map Prod.snd).map v)
        ((steps.map Prod.fst).flatMap B ++ tail)

private theorem word_flat (f : Frame V) (r : ℕ) (st : List (ℕ × ℕ)) :
    (f.word r st).Perm (((r :: st.map Prod.snd).map f.vertex) ++
      ((st.map Prod.fst).flatMap f.block ++ f.tail)) :=
  (assemble_perm ..).cons _

private theorem word_reorder {m : ℕ} {p : ℕ → ℕ} (sch : Schedule p m) (f : Frame V) :
    (f.word (p m) sch.steps).Perm (f.word 0 (originalSteps m)) := by
  refine (word_flat ..).trans <| List.Perm.trans ?_ (word_flat ..).symm
  apply List.Perm.append
  · apply List.Perm.map
    convert sch.verts using 1
    simp only [originalSteps, List.map_map]
    exact List.range_succ_eq_map.symm
  · apply List.Perm.append_right
    apply List.Perm.flatMap_right
    simpa [originalSteps, List.map_map, Function.comp_def] using sch.blocks

/-- In a word consisting of failed comparisons followed by a success, the boundary is unique. -/
private theorem delimiter {P : V → Prop} {l l' : List V} {x x' : V} {r r' : List V}
    (hl : ∀ z ∈ l, ¬P z) (hl' : ∀ z ∈ l', ¬P z) (hx : P x) (hx' : P x')
    (he : l ++ x :: r = l' ++ x' :: r') : l = l' ∧ x = x' ∧ r = r' := by
  classical
  let pred (z : V) : Bool := decide (¬P z)
  have get (L : List V) (u : V) (R : List V) (hL : ∀ z ∈ L, ¬P z) (hU : P u) :
      (L ++ u :: R).takeWhile pred = L := by
    rw [List.takeWhile_append_of_pos (fun z hz ↦ by simp [pred, hL z hz])]
    simp [pred, hU]
  have eq := congrArg (List.takeWhile pred) he
  rw [get _ _ _ hl hx, get _ _ _ hl' hx'] at eq
  subst l'
  exact ⟨rfl, List.cons.inj (List.append_cancel_left he)⟩

/-- Equality of the encoded suffixes forces agreement at every block and every delimiter.
Read from left to right, using only labels which have already been read. -/
private theorem parse_words {G : SimpleGraph V} {p : ℕ → ℕ} {st : List (ℕ × ℕ)}
    {f g : Frame V} {known : List ℕ} (reach : ReachSchedule p known st)
    (hk : ∀ t ∈ known, f.vertex t = g.vertex t)
    (hF : ∀ b t, (b,t) ∈ st → G.Adj (f.vertex (p b)) (f.vertex t) ∧
        ∀ z ∈ f.block b, ¬G.Adj (f.vertex (p b)) z)
    (hG : ∀ b t, (b,t) ∈ st → G.Adj (g.vertex (p b)) (g.vertex t) ∧
        ∀ z ∈ g.block b, ¬G.Adj (g.vertex (p b)) z)
    (he : assemble f.vertex f.block st f.tail = assemble g.vertex g.block st g.tail) :
    f.tail = g.tail ∧ (∀ b ∈ st.map Prod.fst, f.block b = g.block b) ∧
      ∀ t ∈ st.map Prod.snd, f.vertex t = g.vertex t := by
  induction st generalizing known with
  | nil => exact ⟨he, by simp, by simp⟩
  | cons step st ih =>
    rcases step with ⟨b,t⟩
    obtain ⟨hr,hrst⟩ := reach
    have a := hF b t (.head _)
    have c := hG b t (.head _)
    rw [← hk _ hr] at c
    obtain ⟨hb,ht,hrest⟩ := delimiter a.2 c.2 a.1 c.1 he
    have hk' : ∀ u ∈ t :: known, f.vertex u = g.vertex u := by
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact ht
      · exact hk u hu
    obtain ⟨hR,hB,hV⟩ := ih hrst hk' (fun q s hs => hF q s (List.mem_cons_of_mem _ hs))
        (fun q s hs => hG q s (List.mem_cons_of_mem _ hs)) hrest
    exact ⟨hR, by simpa only [List.map_cons, List.forall_mem_cons] using And.intro hb hB,
      by simpa only [List.map_cons, List.forall_mem_cons] using And.intro ht hV⟩

private theorem read_fits {G : SimpleGraph V} {p : ℕ → ℕ} {m : ℕ} (sch : Schedule p m)
    {f : Frame V} (h : f.Fits G p m) {b v : ℕ} (hs : (b,v) ∈ sch.steps) :
    G.Adj (f.vertex (p b)) (f.vertex v) ∧ ∀ z ∈ f.block b, ¬G.Adj (f.vertex (p b)) z := by
  refine ⟨?_,h.2.2 _ ?_⟩
  · rcases sch.edge b v hs with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨t,ht, hh | hh⟩
    · simpa only [h1,h2] using h.1
    · simpa only [h1,h2] using h.1.symm
    · simpa only [hh.1, hh.2] using h.2.1 t ht
    · simpa only [hh.1, hh.2] using (h.2.1 t ht).symm
  · have := sch.blocks.mem_iff.mp (List.mem_map_of_mem (f := Prod.fst) hs)
    simpa only [List.mem_range, Nat.lt_succ_iff] using this

private theorem assemble_congr {v v' : ℕ → V} {B B' : ℕ → List V} {st : List (ℕ × ℕ)}
    (hv : ∀ i ∈ st.map Prod.snd, v i = v' i) (hB : ∀ i ∈ st.map Prod.fst, B i = B' i)
    (r : List V) : assemble v B st r = assemble v' B' st r := by
  induction st with
  | nil => rfl
  | cons step st ih =>
    rcases step with ⟨b,t⟩
    rw [List.map_cons, List.forall_mem_cons] at hv hB
    simp only [assemble, hB.1, hv.1, ih hv.2 hB.2]

private theorem recover {G : SimpleGraph V} {p : ℕ → ℕ} {m : ℕ} (sch : Schedule p m)
    {f g : Frame V} (hF : f.Fits G p m) (hG : g.Fits G p m)
    (he : f.word (p m) sch.steps = g.word (p m) sch.steps) :
    f.word 0 (originalSteps m) = g.word 0 (originalSteps m) ∧
      f.vertex (m+1) = g.vertex (m+1) := by
  obtain ⟨hr,hrest⟩ := List.cons.inj he
  obtain ⟨hr',hB,hV⟩ := parse_words sch.reach (by simpa only [List.forall_mem_singleton] using hr)
    (fun _ _ => read_fits sch hF) (fun _ _ => read_fits sch hG) hrest
  have hv (i : ℕ) (hi : i < m+2) : f.vertex i = g.vertex i := by
    have := sch.verts.mem_iff.mpr (List.mem_range.mpr hi)
    rcases List.mem_cons.mp this with h | h
    · simpa only [h] using hr
    · exact hV i h
  have hb (i : ℕ) (hi : i < m+1) := hB i (sch.blocks.mem_iff.mpr (List.mem_range.mpr hi))
  refine ⟨?_,hv (m+1) (by omega)⟩
  unfold Frame.word
  rw [hv 0 (by omega), hr']
  congr 1
  apply assemble_congr
  · intro i hi
    simp [originalSteps, List.mem_map, Function.comp_def] at hi
    obtain ⟨s,hs,rfl⟩ := hi
    exact hv _ (by omega)
  · intro i hi
    simp [originalSteps, Function.comp_def] at hi
    exact hb i (by omega)

/-- If no full parent pattern can be embedded, each root-neighbor pair in a permutation word
injects into a step number and an (unmarked) permutation word. -/
theorem charge_injection (G : SimpleGraph V) (p : ℕ → ℕ) (hp : ∀ i, p i ≤ i)
    (schedules : ∀ m, Nonempty (Schedule p m)) (j : ℕ) (s : List V) (hs : s.Nodup)
    (hfree : ¬ ∃ f : Fin (j+2) ↪ V, G.Adj (f 0) (f (Fin.last (j+1))) ∧
      ∀ i : Fin j, G.Adj (f ⟨p i, by have := hp i.val; omega⟩) (f ⟨i.val+1, by omega⟩)) :
    Nonempty (RootNeighbor G s ↪ Fin j × OrderWord s) := by
  classical
  let sch : ∀ m, Schedule p m := fun m => (schedules m).some
  let rel (q : RootNeighbor G s) (i : Fin j) (w : OrderWord s) := ∃ f : Frame V,
    f.Fits G p i ∧ q.val.1 = f.word 0 (originalSteps i) ∧ q.val.2 = f.vertex (i.val+1) ∧
      w.val = f.word (p i) (sch i).steps
  have total (q : RootNeighbor G s) : ∃ i w, rel q i w := by
    obtain ⟨m,hm,v,B,r,h₁,h₂,h₃,h₄,h₅⟩ := extract_charge G p hp j s hs q hfree
    let f : Frame V := ⟨v,B,r⟩
    have hv : f.Fits G p m := ⟨h₃,h₄,h₅⟩
    have hword : q.val.1 = f.word 0 (originalSteps m) := h₁
    have hw := (word_reorder (sch m) f).trans (hword ▸ q.prop.1)
    exact ⟨⟨m,hm⟩, ⟨_,hw⟩, f,hv,hword,h₂,rfl⟩
  choose i w hw using total
  refine ⟨⟨fun q => (i q,w q), ?_⟩⟩
  intro a b he
  obtain ⟨hi,hwo⟩ := Prod.mk.inj he
  have ha := hw a
  rw [hi,hwo] at ha
  obtain ⟨f,hf,ha₁,ha₂,ha₃⟩ := ha
  obtain ⟨g,hg,hb₁,hb₂,hb₃⟩ := hw b
  obtain ⟨hword,hmark⟩ := recover _ hf hg (ha₃.symm.trans hb₃)
  exact Subtype.ext (Prod.ext (ha₁.trans (hword.trans hb₁.symm)) (ha₂.trans (hmark.trans hb₂.symm)))

end ESS
