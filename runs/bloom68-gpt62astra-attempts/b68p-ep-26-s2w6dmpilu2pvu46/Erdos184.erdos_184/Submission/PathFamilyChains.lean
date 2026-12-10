import Submission.PathFamilyData

/-! Maximal chains of a routing and their nested vertex lists. -/
namespace EG.PF
open Finset Relation

private def Nested (a b : ℕ) : List ℕ → Prop
  | [] => True
  | c :: l => Inside a b c ∧ Nested b c l

private theorem nested_inside {a b : ℕ} {l : List ℕ} (h : Nested a b l) :
    ∀ c ∈ l, Inside a b c := by
  induction l generalizing a b with
  | nil => simp
  | cons c l ih =>
    obtain ⟨hc, h'⟩ := h
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hdl
    · exact hc
    · have h'' := ih h' d hdl
      unfold Inside at *; omega

private theorem nested_nodup {a b : ℕ} {l : List ℕ} (h : Nested a b l) (hne : a ≠ b) :
    (a :: b :: l).Nodup := by
  induction l generalizing a b with
  | nil => simpa using hne
  | cons c l ih =>
    have hc : Inside a b c := h.1
    have hbc : b ≠ c := by unfold Inside at hc; omega
    refine List.nodup_cons.mpr ⟨?_, ih h.2 hbc⟩
    intro ha
    rcases List.mem_cons.mp ha with he | he
    · exact hne he
    · have := nested_inside h a he
      unfold Inside at this; omega

namespace Routing
variable {E : ES} {S : VS} (D : Routing E S)

/-- Build the entire forward chain, by recursion on its initial width. -/
theorem trace_exists (i : E) : ∃ l : List E, (i :: l).IsChain D.turn ∧
    (i :: l).getLast (by simp) ∈ sinks D.turn ∧
    ∀ j, j ∈ i :: l ↔ ReflTransGen D.turn i j := by
  classical
  by_cases H : ∃ j, D.turn i j
  · obtain ⟨j, hij⟩ := H
    obtain ⟨l, hc, hz, hm⟩ := trace_exists j
    refine ⟨j :: l, .cons_cons hij hc, hz, fun k => ?_⟩
    rw [List.mem_cons, hm]
    constructor
    · rintro (rfl | h)
      · exact .refl
      · exact .head hij h
    · intro h
      rcases h.cases_head with heq | ⟨a, hia, ha⟩
      · exact Or.inl heq.symm
      · exact Or.inr (D.next_uniq hia hij ▸ ha)
  · have hs : ∀ j, ¬D.turn i j := fun j hj => H ⟨j, hj⟩
    exact ⟨[], .singleton _, mem_sinks.mpr hs, fun j => by simp [reflTransGen_iff_eq hs]⟩
termination_by width i
 decreasing_by exact D.shrink hij

/-- Follow predecessors in the opposite direction. Width is bounded because
there are only finitely many edges. -/
theorem exists_source (i : E) : ∃ s ∈ sources D.turn, ReflTransGen D.turn s i := by
  classical
  by_cases H : ∃ j, D.turn j i
  · obtain ⟨j, hji⟩ := H
    obtain ⟨s, hs, hr⟩ := exists_source j
    exact ⟨s, hs, hr.tail hji⟩
  · exact ⟨i, mem_sources.mpr (fun j hj => H ⟨j, hj⟩), .refl⟩
termination_by (univ : Finset E).sup width - width i
 decreasing_by
  have hu := Finset.le_sup (f := width) (mem_univ j)
  have hh := D.shrink hji
  omega

/-- Two maximal chains that share an edge have the same source. -/
theorem source_unique {i j k : E} (hi : i ∈ sources D.turn) (hj : j ∈ sources D.turn)
    (hik : ReflTransGen D.turn i k) (hjk : ReflTransGen D.turn j k) : i = j := by
  induction hik with
  | refl =>
    rcases hjk.cases_tail with he | ⟨a, _, ha⟩
    · exact he
    · exact (mem_sources.mp hi a ha).elim
  | tail _ hab ih =>
    rcases hjk.cases_tail with rfl | ⟨a, hja, ha⟩
    · exact (mem_sources.mp hj _ hab).elim
    · exact ih (D.prev_uniq ha hab ▸ hja)

def vertices (i : E) (l : List E) : List ℕ := D.src i :: (i :: l).map D.dst

private theorem nested_vertices {i : E} {l : List E} (hc : (i :: l).IsChain D.turn) :
    Nested (D.src i) (D.dst i) (l.map D.dst) := by
  induction l generalizing i with
  | nil => trivial
  | cons j l ih =>
    obtain ⟨hij, hc'⟩ := List.isChain_cons_cons.mp hc
    exact ⟨D.inside hij, D.fit hij ▸ ih hc'⟩

theorem path_vertices {i : E} {l : List E} (hc : (i :: l).IsChain D.turn) :
    Path (D.vertices i l) :=
  ⟨nested_nodup (D.nested_vertices hc) (D.diff i), by simp [vertices]⟩

theorem mem_vertices {i : E} {l : List E} {x : ℕ} (hx : x ∈ D.vertices i l) : x ∈ S := by
  rcases List.mem_cons.mp hx with rfl | h
  · exact D.src_mem i
  · obtain ⟨e, _, rfl⟩ := List.mem_map.mp h
    exact D.dst_mem e

theorem pel_vertices {i : E} {l : List E} (hc : (i :: l).IsChain D.turn) :
    pel (D.vertices i l) = (i :: l).map Subtype.val := by
  induction l generalizing i with
  | nil => simp [pel, vertices, D.edge_eq]
  | cons j l ih =>
    obtain ⟨ht, hc'⟩ := List.isChain_cons_cons.mp hc
    change ed (D.src i) (D.dst i) :: pel (D.dst i :: (j :: l).map D.dst) = i.val :: _
    rw [D.edge_eq, D.fit ht]
    exact congrArg (List.cons i.val) (ih hc')

theorem end_vertices (i : E) (l : List E) :
    (D.vertices i l).getLast! = D.dst ((i :: l).getLast (by simp)) := by
  change (D.src i :: D.dst i :: l.map D.dst).getLast! = _
  simp only [List.getLast!_eq_getLast?_getD, List.getLast?_cons_cons]
  change (((i :: l).map D.dst).getLast?).getD default = _
  rw [List.getLast?_map, List.getLast?_eq_some_getLast (by simp : i :: l ≠ [])]; rfl

end Routing
end EG.PF
