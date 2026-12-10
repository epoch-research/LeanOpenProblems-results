import Submission.LiftQuotient

/-! Lifting cyclic words: each quotient vertex gets an arrival and a departure,
and its block in the new word consists of these two vertices (or just one if equal). -/
namespace E184.Lift

abbrev Arc := ℕ × ℕ
def arcEdge (k : Arc) : Edge := s(k.1,k.2)

private def arcsTo (z : ℕ) : List ℕ → List Arc
  | [] => []
  | a :: t => (a, t.headD z) :: arcsTo z t

def arcs (b : List ℕ) := arcsTo (b.headD 0) b

private theorem arcsTo_fst (z : ℕ) (b : List ℕ) : (arcsTo z b).map Prod.fst = b := by
  induction b <;> simp [arcsTo, *]

private theorem arcsTo_snd (z a : ℕ) (t : List ℕ) :
    (arcsTo z (a :: t)).map Prod.snd = t ++ [z] := by
  induction t generalizing a with
  | nil => rfl
  | cons u t ih => exact congrArg (u :: ·) (ih u)

private theorem arcsTo_edges (z : ℕ) (b : List ℕ) :
    (arcsTo z b).map arcEdge = wordEdges (b ++ [z]) := by
  induction b with
  | nil => rfl
  | cons a t ih => cases t with
    | nil => rfl
    | cons u t => exact congrArg (s(a,u) :: ·) ih

theorem arcs_fst (b : List ℕ) : (arcs b).map Prod.fst = b := arcsTo_fst ..

theorem arcs_snd (b : List ℕ) : ((arcs b).map Prod.snd).Perm b := by
  cases b with
  | nil => rfl
  | cons a t => rw [arcs, arcsTo_snd]; exact List.perm_append_singleton a t

theorem arcs_edgeSet (b : List ℕ) : ((arcs b).map arcEdge).toFinset = cedges b := by
  cases b with
  | nil => rfl
  | cons a t => exact congrArg List.toFinset (arcsTo_edges a (a :: t))

theorem outgoing {b : List ℕ} {u : ℕ} (hu : u ∈ b) : ∃ k ∈ arcs b, k.1 = u :=
  List.mem_map.mp (show u ∈ (arcs b).map Prod.fst by rwa [arcs_fst])

theorem incoming {b : List ℕ} {u : ℕ} (hu : u ∈ b) : ∃ k ∈ arcs b, k.2 = u :=
  List.mem_map.mp ((arcs_snd b).mem_iff.mpr hu)

theorem arc_ends {b : List ℕ} {k : Arc} (hk : k ∈ arcs b) : k.1 ∈ b ∧ k.2 ∈ b :=
  ⟨arcs_fst b ▸ List.mem_map_of_mem hk, (arcs_snd b).subset (List.mem_map_of_mem hk)⟩

def bridge (X Y : ℕ → ℕ) (k : Arc) : Edge := s(Y k.1, X k.2)

/-- The local data at a visit, labelled by its quotient vertex. -/
structure Visits {v T : Nodes} {cs : List Nodes} {E : Edges} (M : Model v T cs E) (b : List ℕ) where
  arrive : ℕ → ℕ
  leave : ℕ → ℕ
  arrived : ∀ a ∈ b, arrive a ∈ v ∧ M.proj (arrive a) = a
  leaving : ∀ a ∈ b, leave a ∈ v ∧ M.proj (leave a) = a
  joins : ∀ k ∈ arcs b, bridge arrive leave k ∈ E

private theorem label_by (as : List Arc) (key val : Arc → ℕ) (hn : (as.map key).Nodup) :
    ∃ g : ℕ → ℕ, ∀ k ∈ as, g (key k) = val k := by
  classical
  let g := fun a => if h : ∃ k ∈ as, key k = a then val h.choose else 0
  refine ⟨g, fun k hk => ?_⟩
  have h : ∃ u ∈ as, key u = key k := ⟨k,hk,rfl⟩
  rw [show g (key k) = val h.choose by simp only [g, dif_pos h]]
  exact congrArg val (List.inj_on_of_nodup_map hn h.choose_spec.1 hk h.choose_spec.2)

theorem liftVisits {v T : Nodes} {cs : List Nodes} {E : Edges} (M : Model v T cs E)
    {b : List ℕ} (hn : b.Nodup) (he : cedges b ⊆ M.edges) : Nonempty (Visits M b) := by
  classical
  have ex (k : Arc) : ∃ x y, k ∈ arcs b → s(x,y) ∈ E ∧ M.proj x = k.1 ∧ M.proj y = k.2 := by
    by_cases hk : k ∈ arcs b
    · have h := he (arcs_edgeSet b ▸ List.mem_toFinset.mpr (List.mem_map_of_mem (f := arcEdge) hk))
      obtain ⟨x,y,hh⟩ := M.lift h
      exact ⟨x,y,fun _ => hh⟩
    · exact ⟨0,0,fun h => (hk h).elim⟩
  choose left right h using ex
  obtain ⟨X,hX⟩ := label_by (arcs b) Prod.snd right ((arcs_snd b).nodup_iff.mpr hn)
  obtain ⟨Y,hY⟩ := label_by (arcs b) Prod.fst left (by rwa [arcs_fst])
  refine ⟨⟨X,Y,?_,?_,?_⟩⟩
  · intro a ha
    obtain ⟨k,hk,rfl⟩ := incoming ha
    rw [hX _ hk]; exact ⟨(M.graph (h k hk).1).2.1, (h k hk).2.2⟩
  · intro a ha
    obtain ⟨k,hk,rfl⟩ := outgoing ha
    rw [hY _ hk]; exact ⟨(M.graph (h k hk).1).1, (h k hk).2.1⟩
  · intro k hk
    simpa only [bridge, hY _ hk, hX _ hk] using (show s(left k,right k) ∈ E from (h k hk).1)

/-- One or two distinct actual vertices, in traversal order. -/
def chunk (X Y : ℕ → ℕ) (a : ℕ) : List ℕ := X a :: (if X a = Y a then [] else [Y a])
def splits (X Y : ℕ → ℕ) (b : List ℕ) : List ℕ := b.filter (fun a => X a ≠ Y a)
def gap (C : ℕ → Nodes) (X Y : ℕ → ℕ) (a : ℕ) : Hole := ⟨X a, Y a, C a, C a⟩
def expanded (C : ℕ → Nodes) (X Y : ℕ → ℕ) (b : List ℕ) : Frame :=
  ⟨b.flatMap (chunk X Y), (splits X Y b).map (gap C X Y)⟩

theorem mem_chunk {X Y : ℕ → ℕ} {a z : ℕ} : z ∈ chunk X Y a ↔ z = X a ∨ z = Y a := by
  by_cases h : X a = Y a <;> simp [chunk, h]

theorem chunk_nodup (X Y : ℕ → ℕ) (a : ℕ) : (chunk X Y a).Nodup := by
  by_cases h : X a = Y a <;> simp [chunk, h]

theorem chunk_length (X Y : ℕ → ℕ) (b : List ℕ) : b.length ≤ (b.flatMap (chunk X Y)).length := by
  induction b with
  | nil => rfl
  | cons a t ih => simp only [List.flatMap_cons, List.length_append, chunk, List.length_cons]; omega

theorem mem_splits {X Y : ℕ → ℕ} {b : List ℕ} {a : ℕ} :
    a ∈ splits X Y b ↔ a ∈ b ∧ X a ≠ Y a := by simp [splits]

theorem tips_sub (C : ℕ → Nodes) (X Y : ℕ → ℕ) (b : List ℕ) :
    ((expanded C X Y b).holes.flatMap Hole.tips).Sublist (expanded C X Y b).body := by
  induction b with
  | nil => rfl
  | cons a t ih =>
    by_cases h : X a = Y a
    · simpa only [expanded, splits, List.filter_cons, h, ne_self_iff_false, decide_false,
        Bool.false_eq_true, if_false, List.flatMap_cons, chunk, if_true, List.singleton_append]
        using ih.cons (Y a)
    · simpa [expanded, splits, h, chunk, gap, Hole.tips] using (ih.cons_cons (Y a)).cons_cons (X a)

private theorem pedges_to (C : ℕ → Nodes) (X Y : ℕ → ℕ) (z : ℕ) (b : List ℕ) :
    pedges (b.flatMap (chunk X Y) ++ [X z]) = ((arcsTo z b).map (bridge X Y)).toFinset ∪
      (((splits X Y b).map (gap C X Y)).map Hole.edge).toFinset := by
  induction b with
  | nil => rfl
  | cons a t ih =>
    obtain ⟨w, hw⟩ : ∃ w, t.flatMap (chunk X Y) ++ [X z] = X (t.headD z) :: w :=
      by cases t <;> exact ⟨_,rfl⟩
    have h : pedges ((a :: t).flatMap (chunk X Y) ++ [X z]) =
        pedges (chunk X Y a ++ [X (t.headD z)]) ∪ pedges (t.flatMap (chunk X Y) ++ [X z]) := by
      rw [List.flatMap_cons, List.append_assoc, hw]
      unfold pedges
      rw [wordEdges_append_joint, List.toFinset_append]
    rw [h, ih]
    ext e
    by_cases eq : X a = Y a <;>
      simp [arcsTo, splits, chunk, bridge, gap, Hole.edge, eq]

/-- The boundary consists exactly of the lifted edges and the gaps within the split blocks. -/
theorem expanded_edges (C : ℕ → Nodes) (X Y : ℕ → ℕ) (b : List ℕ) :
    cedges (expanded C X Y b).body = ((arcs b).map (bridge X Y)).toFinset ∪
      ((expanded C X Y b).holes.map Hole.edge).toFinset := by
  cases b with
  | nil => rfl
  | cons a t => exact pedges_to C X Y a (a :: t)

end E184.Lift
