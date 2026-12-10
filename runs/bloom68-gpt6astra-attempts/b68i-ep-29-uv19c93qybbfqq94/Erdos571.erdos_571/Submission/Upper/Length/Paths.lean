import Submission.Upper.PathInteriors

/-! Reversal and gluing for actual injective indexed paths. -/
set_option backward.isDefEq.respectTransparency false

namespace Erdos571.Upper.FPath
open Finset Function SimpleGraph
variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {k l : ℕ}

@[simp] theorem mem_vertices_iff (p : FPath G k) (v : V) :
    v ∈ p.vertices ↔ ∃ i, p.vertex i = v := by
  classical
  simp [vertices]

theorem vertex_mem (p : FPath G k) (i : Fin (k + 1)) : p.vertex i ∈ p.vertices :=
  (mem_vertices_iff _ _).mpr ⟨i, rfl⟩

theorem vertices_cases (p : FPath G k) {v : V} (hv : v ∈ p.vertices) :
    v = p.val.start ∨ v = p.val.finish ∨ v ∈ p.interior := by
  obtain ⟨i, rfl⟩ := (mem_vertices_iff _ _).mp hv
  by_cases h0 : i = 0
  · exact Or.inl (by rw [h0]; rfl)
  by_cases hk : i = Fin.last k
  · exact Or.inr (Or.inl (by rw [hk]; rfl))
  · exact Or.inr (Or.inr ((mem_interior_iff _ _).mpr ⟨i,
      by have := i.isLt; have : i.val ≠ 0 := fun he => h0 (Fin.ext he); omega,
      by have := i.isLt; have : i.val ≠ k := fun he => hk (Fin.ext he); omega, rfl⟩))

/-- Map an indexed path through an injective ordinary graph copy. -/
def map (p : FPath G k) (f : G.Copy H) : FPath H k :=
  ⟨⟨fun i => f (p.vertex i), fun i => f.toHom.map_rel (p.val.property i)⟩,
    f.injective.comp p.vertex_injective⟩

@[simp] theorem map_vertex (p : FPath G k) (f : G.Copy H) (i) :
    (p.map f).vertex i = f (p.vertex i) := rfl
@[simp] theorem map_start (p : FPath G k) (f : G.Copy H) :
    (p.map f).val.start = f p.val.start := rfl
@[simp] theorem map_finish (p : FPath G k) (f : G.Copy H) :
    (p.map f).val.finish = f p.val.finish := rfl

/-- Reverse the order of all vertices, without changing length. -/
def reverse (p : FPath G k) : FPath G k :=
  ⟨⟨fun i => p.vertex i.rev, fun i => by
    simpa only [Fin.rev_castSucc, Fin.rev_succ, vertex] using (p.val.property i.rev).symm⟩,
    p.vertex_injective.comp Fin.rev_injective⟩

@[simp] theorem reverse_vertex (p : FPath G k) (i) :
    p.reverse.vertex i = p.vertex i.rev := rfl
@[simp] theorem reverse_start (p : FPath G k) : p.reverse.val.start = p.val.finish := by
  simp [reverse, FWalk.start, FWalk.finish, vertex]
@[simp] theorem reverse_finish (p : FPath G k) : p.reverse.val.finish = p.val.start := by
  simp [reverse, FWalk.start, FWalk.finish, vertex]
@[simp] theorem reverse_reverse (p : FPath G k) : p.reverse.reverse = p := by
  apply Subtype.ext; apply Subtype.ext; funext i
  exact congrArg p.vertex (Fin.rev_involutive i)
@[simp] theorem reverse_vertices (p : FPath G k) : p.reverse.vertices = p.vertices := by
  classical
  ext v
  simp only [mem_vertices_iff, reverse_vertex]
  exact ⟨fun ⟨i, hi⟩ => ⟨i.rev, hi⟩, fun ⟨i, hi⟩ =>
    ⟨i.rev, by simpa only [Fin.rev_rev] using hi⟩⟩
@[simp] theorem reverse_interior (p : FPath G k) : p.reverse.interior = p.interior := by
  classical
  ext v
  simp only [mem_interior_iff, reverse_vertex]
  constructor
  · rintro ⟨i, hi0, hik, he⟩
    exact ⟨i.rev, by simp only [Fin.val_rev]; omega,
      by simp only [Fin.val_rev]; omega, he⟩
  · rintro ⟨i, hi0, hik, he⟩
    exact ⟨i.rev, by simp only [Fin.val_rev]; omega,
      by simp only [Fin.val_rev]; omega, by simpa only [Fin.rev_rev] using he⟩

/-- Transport the numerical length, preserving the actual vertex sequence. -/
def cast (p : FPath G k) (h : k = l) : FPath G l := h ▸ p
@[simp] theorem cast_start (p : FPath G k) (h : k = l) :
    (p.cast h).val.start = p.val.start := by subst l; rfl
@[simp] theorem cast_finish (p : FPath G k) (h : k = l) :
    (p.cast h).val.finish = p.val.finish := by subst l; rfl
@[simp] theorem cast_vertices (p : FPath G k) (h : k = l) :
    (p.cast h).vertices = p.vertices := by subst l; rfl
@[simp] theorem cast_interior (p : FPath G k) (h : k = l) :
    (p.cast h).interior = p.interior := by subst l; rfl

private def joinVertex (p : FPath G k) (q : FPath G l) (i : Fin (k + l + 1)) : V :=
  if h : i.val ≤ k then p.vertex ⟨i.val, by omega⟩
  else q.vertex ⟨i.val - k, by omega⟩

private theorem join_adj (p : FPath G k) (q : FPath G l)
    (he : p.val.finish = q.val.start) (i : Fin (k + l)) :
    G.Adj (joinVertex p q i.castSucc) (joinVertex p q i.succ) := by
  by_cases hi : i.val < k
  · simpa only [joinVertex, Fin.val_castSucc, Fin.val_succ, vertex, Fin.castSucc, Fin.castAdd, Fin.castLE, Fin.succ,
      dif_pos (show i.val ≤ k by omega), dif_pos (show i.val + 1 ≤ k by omega)]
      using p.val.property ⟨i.val, hi⟩
  · by_cases hik : i.val = k
    · have hl : 0 < l := by omega
      have hq := q.val.property ⟨0, hl⟩
      have hlast : (⟨i.val, by omega⟩ : Fin (k + 1)) = Fin.last k := Fin.ext hik
      simp only [joinVertex, Fin.val_castSucc, Fin.val_succ,
        dif_pos (show i.val ≤ k by omega), dif_neg (show ¬i.val + 1 ≤ k by omega),
        hlast, show i.val + 1 - k = 1 by omega, vertex] 
      change G.Adj p.val.finish (q.vertex ⟨1, by omega⟩)
      rw [he]
      exact hq
    · have hi' : k < i.val := by omega
      have he' : i.val + 1 - k = (i.val - k) + 1 := by omega
      simpa only [joinVertex, Fin.val_castSucc, Fin.val_succ, vertex, Fin.castSucc, Fin.castAdd, Fin.castLE, Fin.succ,
        dif_neg (show ¬i.val ≤ k by omega), dif_neg (show ¬i.val + 1 ≤ k by omega), he']
        using q.val.property ⟨i.val - k, by omega⟩

/-- Interior avoidance plus exclusion of the initial endpoint gives the exact
cross-index condition needed for injective gluing. -/
theorem cross_of_avoids (p : FPath G k) (q : FPath G l)
    (he : p.val.finish = q.val.start)
    (hs : p.val.start ∉ q.vertices) (hi : Disjoint p.interior q.vertices) :
    ∀ i j, p.vertex i = q.vertex j → i = Fin.last k ∧ j = 0 := by
  intro i j hij
  rcases p.vertices_cases (p.vertex_mem i) with h | h | h
  · exact (hs (h ▸ hij.symm ▸ q.vertex_mem j)).elim
  · refine ⟨p.vertex_injective h, ?_⟩
    apply q.vertex_injective
    exact hij.symm.trans (h.trans he)
  · exact (Finset.disjoint_left.mp hi h (hij.symm ▸ q.vertex_mem j)).elim

/-- Glue paths that meet only at the indicated last/first vertex. The cross
condition records both indices, so injectivity is proved, not postulated. -/
def join (p : FPath G k) (q : FPath G l)
    (he : p.val.finish = q.val.start)
    (hcross : ∀ i j, p.vertex i = q.vertex j → i = Fin.last k ∧ j = 0) :
    FPath G (k + l) :=
  ⟨⟨joinVertex p q, join_adj p q he⟩, by
    intro i j hij
    dsimp [joinVertex] at hij
    split_ifs at hij with hi hj hj
    · apply Fin.ext
      exact congrArg (fun x : Fin (k + 1) => x.val) (p.vertex_injective hij)
    · have hc := hcross _ _ hij
      have hv := congrArg Fin.val hc.2
      dsimp at hv
      omega
    · have hc := hcross _ _ hij.symm
      have hv := congrArg Fin.val hc.2
      dsimp at hv
      omega
    · have hh := congrArg Fin.val (q.vertex_injective hij)
      apply Fin.ext
      dsimp at hh
      omega⟩

@[simp] theorem join_start (p : FPath G k) (q : FPath G l) (he hc) :
    (p.join q he hc).val.start = p.val.start := by
  simp [join, joinVertex, FWalk.start, vertex]
@[simp] theorem join_finish (p : FPath G k) (q : FPath G l) (he hc) :
    (p.join q he hc).val.finish = q.val.finish := by
  by_cases hl : l = 0
  · subst l
    simpa [join, joinVertex, FWalk.finish, FWalk.start, vertex, Fin.last] using he
  · simp [join, joinVertex, FWalk.finish, vertex, Fin.last, show ¬k + l ≤ k by omega]

/-- Every glued vertex belongs to one of the original paths. -/
theorem join_vertices_subset [DecidableEq V] (p : FPath G k) (q : FPath G l) (he hc) :
    (p.join q he hc).vertices ⊆ p.vertices ∪ q.vertices := by
  classical
  intro v hv
  obtain ⟨i, rfl⟩ := (mem_vertices_iff _ _).mp hv
  change joinVertex p q i ∈ _
  unfold joinVertex
  split_ifs <;> simp only [mem_union]
  · exact Or.inl (p.vertex_mem _)
  · exact Or.inr (q.vertex_mem _)

/-- Apart from interior vertices of the first path, every interior vertex
of a glued path belongs to the second path (including the join vertex). -/
theorem join_interior_cases [DecidableEq V] (p : FPath G k) (q : FPath G l)
    (he hc) {v : V} (hv : v ∈ (p.join q he hc).interior) :
    v ∈ p.interior ∨ v ∈ q.vertices := by
  have hv' : v ∈ (p.join q he hc).vertices := by
    obtain ⟨i, _, _, hi⟩ := (mem_interior_iff _ _).mp hv
    exact (mem_vertices_iff _ _).mpr ⟨i, hi⟩
  rcases Finset.mem_union.mp (join_vertices_subset p q he hc hv') with h | h
  · rcases p.vertices_cases h with h | h | h
    · exact ((p.join q he hc).start_not_mem_interior (by simpa [h] using hv)).elim
    · exact Or.inr (h.symm ▸ he.symm ▸ q.vertex_mem 0)
    · exact Or.inl h
  · exact Or.inr h

/-- Interior avoidance survives gluing if the join vertex is also allowed. -/
theorem join_interior_avoids [DecidableEq V] (p : FPath G k) (q : FPath G l) (he hc)
    (Z : Finset V) (hp : Disjoint p.interior Z) (hq : Disjoint q.interior Z)
    (hm : p.val.finish ∉ Z) : Disjoint (p.join q he hc).interior Z := by
  classical
  apply Finset.disjoint_left.mpr
  intro v hv hvZ
  have hv' : v ∈ (p.join q he hc).vertices := by
    obtain ⟨i, _, _, hi⟩ := (mem_interior_iff _ _).mp hv
    exact (mem_vertices_iff _ _).mpr ⟨i, hi⟩
  rcases mem_union.mp (join_vertices_subset p q he hc hv') with h | h
  · rcases p.vertices_cases h with h | h | h
    · exact (p.join q he hc).start_not_mem_interior (by simpa [h] using hv)
    · exact hm (h ▸ hvZ)
    · exact Finset.disjoint_left.mp hp h hvZ
  · rcases q.vertices_cases h with h | h | h
    · exact hm (by simpa [h, he] using hvZ)
    · exact (p.join q he hc).finish_not_mem_interior (by simpa [h] using hv)
    · exact Finset.disjoint_left.mp hq h hvZ

end Erdos571.Upper.FPath
