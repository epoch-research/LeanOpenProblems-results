import Submission.EGCost

/-!
# Vertex embeddings preserve decomposition cost

The transport works for arbitrary vertex types, including infinite and empty
ones. To reflect a cycle, first show every vertex in its cyclic list is an
endpoint of a listed edge. Thus the entire list lifts along the embedding; no
arbitrary vertex outside its range has to be assigned a preimage.
-/

namespace Erdos184.EG

variable {V W : Type*}

private theorem walkEdges_cons_cons [DecidableEq (Sym2 V)] (x y : V) (p : List V) :
    walkEdges (x :: y :: p) = insert s(x, y) (walkEdges (y :: p)) := by
  ext e
  simp [walkEdges]

/-- Mapping vertices acts pointwise on consecutive unordered edges. -/
theorem map_walkEdges (f : V ↪ W) (p : List V) :
    (walkEdges p).map f.sym2Map = walkEdges (p.map f) := by
  classical
  induction p using List.twoStepInduction with
  | nil => simp [walkEdges]
  | singleton x => simp [walkEdges]
  | cons_cons x y p _ ih =>
    simpa only [List.map_cons, walkEdges_cons_cons, Finset.map_insert,
      Function.Embedding.sym2Map_apply, Sym2.map_mk] using
      congrArg (insert s(f x, f y)) (ih y)

theorem map_cycleEdges (f : V ↪ W) (p : List V) :
    (cycleEdges p).map f.sym2Map = cycleEdges (p.map f) := by
  simp only [cycleEdges, map_walkEdges, List.map_append, List.map_take]

/-- In particular no vertex of a list cycle is lost on passing to its edge set. -/
theorem exists_incident_cycleEdges {p : List V} {v : V} (hv : v ∈ p) :
    ∃ e ∈ cycleEdges p, v ∈ e := by
  classical
  cases p with
  | nil => simp at hv
  | cons x t =>
    let l := (x :: t) ++ [x]
    have ht : v ∈ l.tail := by simpa [l, or_comm] using hv
    have hz : v ∈ (l.zip l.tail).map Prod.snd := by
      rw [List.map_snd_zip (by simp)]; exact ht
    obtain ⟨ab, hab, rfl⟩ := List.mem_map.mp hz
    refine ⟨s(ab.1, ab.2), ?_, Sym2.mem_mk_right ..⟩
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨ab, hab, rfl⟩)

private theorem lift_list {p : List W} (f : V ↪ W) (hr : ∀ v ∈ p, v ∈ Set.range f) :
    ∃ q : List V, q.map f = p := by
  induction p with
  | nil => exact ⟨[], rfl⟩
  | cons x t ih =>
    obtain ⟨v, rfl⟩ := hr x List.mem_cons_self
    obtain ⟨q, rfl⟩ := ih fun y hy ↦ hr y (List.mem_cons_of_mem _ hy)
    exact ⟨v :: q, rfl⟩

theorem IsPiece.map {A : Edges V} (h : IsPiece A) (f : V ↪ W) : IsPiece (A.map f.sym2Map) := by
  rcases h with h | ⟨p, hp, hl, rfl⟩
  · exact .inl (by simpa using h)
  · exact .inr ⟨p.map f, hp.map f.injective, by simpa using hl, (map_cycleEdges f p).symm⟩

@[simp] theorem isPiece_map_iff (f : V ↪ W) {A : Edges V} :
    IsPiece (A.map f.sym2Map) ↔ IsPiece A := by
  refine ⟨?_, fun h ↦ h.map f⟩
  rintro (h | ⟨p, hp, hl, he⟩)
  · exact .inl (by simpa using h)
  · have hr (v : W) (hv : v ∈ p) : v ∈ Set.range f := by
      obtain ⟨e, hec, hve⟩ := exists_incident_cycleEdges hv
      rw [he] at hec
      obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hec
      obtain ⟨x, _, h⟩ := Sym2.mem_map.mp hve
      exact ⟨x, h⟩
    obtain ⟨q, rfl⟩ := lift_list f hr
    refine .inr ⟨q, (List.nodup_map_iff f.injective).mp hp, by simpa using hl, ?_⟩
    exact (Finset.map_injective f.sym2Map) ((map_cycleEdges f q).trans he)

/-- Push an admissible decomposition forward without changing its budget. -/
theorem Admits.map {E : Edges V} {k : ℕ} (h : Admits E k) (f : V ↪ W) : Admits (E.map f.sym2Map) k := by
  classical
  obtain ⟨D, hp, hd, hk⟩ := h
  refine ⟨D.image (Finset.map f.sym2Map), ?_, ⟨?_, ?_⟩, Finset.card_image_le.trans hk⟩
  · intro A hA
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hA
    exact (hp B hB).map f
  · intro A hA B hB hne
    obtain ⟨A', hA', rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨B', hB', rfl⟩ := Finset.mem_image.mp hB
    exact (Finset.disjoint_map _).mpr (hd.1 hA' hB' (fun heq ↦ hne (congrArg _ heq)))
  · rw [Finset.image_biUnion, ← hd.2]
    simp only [id_eq, Finset.map_eq_image, Finset.biUnion_image]

/-- Pulling back pieces only uses the preimage on the finite source edge set. -/
@[simp] theorem admits_map_iff (f : V ↪ W) {E : Edges V} {k : ℕ} :
    Admits (E.map f.sym2Map) k ↔ Admits E k := by
  classical
  refine ⟨?_, fun h ↦ h.map f⟩
  rintro ⟨D, hp, hd, hk⟩
  let pull (A : Edges W) : Edges V := E.filter (fun e ↦ f.sym2Map e ∈ A)
  have hproj (A : Edges W) (hA : A ∈ D) : (pull A).map f.sym2Map = A := by
    ext e
    constructor
    · intro he
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp he
      exact (Finset.mem_filter.mp hb).2
    · intro he
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp (hd.part_subset hA he)
      exact Finset.mem_map_of_mem _ (Finset.mem_filter.mpr ⟨hb, he⟩)
  refine ⟨D.image pull, ?_, ⟨?_, ?_⟩, Finset.card_image_le.trans hk⟩
  · intro A hA
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hA
    apply (isPiece_map_iff f).mp
    rw [hproj _ hB]
    exact hp B hB
  · intro A hA B hB hne
    obtain ⟨A', hA', rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨B', hB', rfl⟩ := Finset.mem_image.mp hB
    apply (Finset.disjoint_map f.sym2Map).mp
    change Disjoint ((pull A').map _) ((pull B').map _)
    rw [hproj _ hA', hproj _ hB']
    exact hd.1 hA' hB' (fun heq ↦ hne (congrArg pull heq))
  · ext e
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨A, hA, he⟩
      obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp hA
      exact (Finset.mem_filter.mp he).1
    · intro he
      obtain ⟨B, hB, hef⟩ := hd.mem_iff.mp (Finset.mem_map_of_mem f.sym2Map he)
      exact ⟨pull B, Finset.mem_image_of_mem _ hB, Finset.mem_filter.mpr ⟨he, hef⟩⟩

@[simp] theorem cost_map (f : V ↪ W) (E : Edges V) : cost (E.map f.sym2Map) = cost E :=
  Nat.le_antisymm (cost_le_of_admits ((cost_admits E).map f))
    (cost_le_of_admits ((admits_map_iff f).mp (cost_admits _)))

/-- A form for statements presented using `Finset.image` rather than the embedding's `map`. -/
theorem cost_image [DecidableEq (Sym2 W)] (f : V → W) (hf : Function.Injective f) (E : Edges V) :
    cost (E.image (Sym2.map f)) = cost E := by
  let g : V ↪ W := ⟨f, hf⟩
  change cost (E.image (⇑g.sym2Map)) = cost E
  rw [← Finset.map_eq_image, cost_map]

end Erdos184.EG
