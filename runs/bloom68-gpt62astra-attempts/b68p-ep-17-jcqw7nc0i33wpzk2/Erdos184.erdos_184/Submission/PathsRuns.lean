import Submission.GraphCost

/-!
# Cutting a partial transition into nesting paths

A kept transition strictly enlarges the interval spanned by the current edge. For
its last edge `e`, form a run backwards by following the unique predecessors. The
vertices of the run lie in `e`'s interval, so prepending a new outside vertex
preserves simplicity. Summing only the terminal runs counts each edge exactly
once: the contributions of the nonterminal prefixes cancel. The same cancellation
identifies the multiset of old (last in the reversed word) endpoints.
-/

namespace EG184.Paths

noncomputable section

/-- Directed real edges and the partial transition retained after cutting. -/
structure Routing (E : Type*) where
  src : E → ℕ
  dst : E → ℕ
  distinct : ∀ e, src e ≠ dst e
  step : E → E → Prop
  next_unique : ∀ {a b c}, step a b → step a c → b = c
  prev_unique : ∀ {a b c}, step a c → step b c → a = b
  link : ∀ {a b}, step a b → dst a = src b
  expands : ∀ {a b}, step a b →
    (dst a < src a ∧ src a < dst b) ∨ (dst b < src a ∧ src a < dst a)

namespace Routing
variable {E : Type*} (T : Routing E)

private def width (e : E) := max (T.src e) (T.dst e) - min (T.src e) (T.dst e)

private theorem width_lt {a b : E} (h : T.step a b) : T.width a < T.width b := by
  have := T.link h
  have := T.expands h
  unfold width; omega

open scoped Classical in
private def prior (e : E) : List ℕ :=
  if h : ∃ a, T.step a e then T.src h.choose :: prior h.choose else []
termination_by T.width e
decreasing_by exact T.width_lt h.choose_spec

/-- Reversed traversal, from the new outside vertex to the start of the run. -/
def word (e : E) : List ℕ := T.dst e :: T.src e :: T.prior e

private theorem word_step {a b : E} (h : T.step a b) : T.word b = T.dst b :: T.word a := by
  have hp : ∃ a, T.step a b := ⟨a, h⟩
  simp only [word, prior.eq_def T b, dif_pos hp, T.prev_unique hp.choose_spec h, T.link h]

private theorem word_source {b : E} (h : ¬∃ a, T.step a b) : T.word b = [T.dst b, T.src b] := by
  simp only [word, prior.eq_def T b, dif_neg h]

private theorem word_spec {S : Finset ℕ} (hs : ∀ a, T.src a ∈ S ∧ T.dst a ∈ S) (b : E) :
    (T.word b).Nodup ∧ ∀ x ∈ T.word b,
      x ∈ S ∧ min (T.src b) (T.dst b) ≤ x ∧ x ≤ max (T.src b) (T.dst b) := by
  by_cases hp : ∃ a, T.step a b
  · obtain ⟨a, ha⟩ := hp
    obtain ⟨hn, hm⟩ := word_spec hs a
    have he := T.expands ha
    have hl := T.link ha
    rw [T.word_step ha]
    refine ⟨List.nodup_cons.mpr ⟨fun hc => ?_, hn⟩, ?_⟩
    · obtain ⟨_, hlo, hhi⟩ := hm _ hc; omega
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | h
      · exact ⟨(hs _).2, min_le_right .., le_max_right ..⟩
      · obtain ⟨hs', hlo, hhi⟩ := hm _ h; exact ⟨hs', by omega, by omega⟩
  · rw [T.word_source hp]
    refine ⟨by simp [(T.distinct b).symm], ?_⟩
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨(hs _).2, min_le_right .., le_max_right ..⟩
    · exact ⟨(hs _).1, min_le_left .., le_max_left ..⟩
termination_by T.width b
decreasing_by exact T.width_lt ha

variable [Fintype E]

open scoped Classical in
def stops : Finset E := Finset.univ.filter (fun a => ¬∃ b, T.step a b)
open scoped Classical in
def starts : Finset E := Finset.univ.filter (fun b => ¬∃ a, T.step a b)

def paths : List (List ℕ) := T.stops.toList.map T.word

@[simp] theorem length_paths : T.paths.length = T.stops.card := by simp [paths]

theorem paths_good {S : Finset ℕ} (hs : ∀ a, T.src a ∈ S ∧ T.dst a ∈ S) :
    ∀ l ∈ T.paths, l.Nodup ∧ 2 ≤ l.length ∧ ∀ x ∈ l, x ∈ S := by
  intro l hl
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hl
  obtain ⟨hn, hm⟩ := T.word_spec hs a
  exact ⟨hn, by simp [word], fun x hx => (hm x hx).1⟩

/-- Summing an additive run statistic over maximal runs only. -/
private theorem telescope {M : Type*} [AddCommMonoid M] [IsLeftCancelAdd M] (f g : E → M)
    (initial : ∀ b, (¬∃ a, T.step a b) → f b = g b)
    (extend : ∀ a b, T.step a b → f b = g b + f a) : ∑ b ∈ T.stops, f b = ∑ a, g a := by
  classical
  have atB (b : E) : f b = g b + ∑ a, if T.step a b then f a else 0 := by
    by_cases h : ∃ a, T.step a b
    · obtain ⟨a, ha⟩ := h
      rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ a) (fun c _ hc =>
        if_neg (fun h => hc (T.prev_unique h ha))), if_pos ha, extend a b ha]
    · simpa [not_exists.mp h] using initial b h
  have atA (a : E) : (∑ b, if T.step a b then f a else 0) =
      if ∃ b, T.step a b then f a else 0 := by
    by_cases h : ∃ b, T.step a b
    · obtain ⟨b, hb⟩ := h
      rw [if_pos (show ∃ b, T.step a b from ⟨b, hb⟩),
        Finset.sum_eq_single_of_mem b (Finset.mem_univ b) (fun c _ hc =>
          if_neg (fun h => hc (T.next_unique h hb))), if_pos hb]
    · simp [not_exists.mp h]
  let P := fun a => ∃ b, T.step a b
  apply add_left_cancel (a := ∑ a ∈ Finset.univ.filter P, f a)
  calc
    _ = ∑ a, f a := Finset.sum_filter_add_sum_filter_not _ P f
    _ = ∑ b, g b + ∑ b, ∑ a, if T.step a b then f a else 0 := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun b _ => atB b
    _ = _ := by rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun b a =>
                  if T.step a b then f a else 0)]; simp only [atA, Finset.sum_filter, P]; ac_rfl

theorem sum_pathEdges :
    (T.paths.map (fun l => (↑(pathEdges l) : Multiset Edge))).sum = ∑ a, {ed (T.src a) (T.dst a)} := by
  let f := fun a => (↑(pathEdges (T.word a)) : Multiset Edge)
  change (((T.stops.toList.map T.word).map _).sum) = _
  rw [List.map_map, Finset.sum_map_toList]
  apply T.telescope f
  · intro b h
    rw [show f b = ↑(pathEdges [T.dst b, T.src b]) by simp [f, T.word_source h]]
    change ({ed (T.dst b) (T.src b)} : Multiset Edge) = _
    rw [show ed (T.dst b) (T.src b) = ed (T.src b) (T.dst b) from Sym2.eq_swap]
  · intro a b h
    rw [show f b = ↑(ed (T.dst b) (T.dst a) :: pathEdges (T.word a)) by
      dsimp only [f]; rw [T.word_step h]; rfl, T.link h]
    change ed (T.dst b) (T.src b) ::ₘ f a = _
    rw [show ed (T.dst b) (T.src b) = ed (T.src b) (T.dst b) from Sym2.eq_swap,
      Multiset.singleton_add]

private theorem countP_map_sum {α β : Type*} (s : Finset α) (m : α → β) (p : β → Bool) :
    (s.toList.map m).countP p = ∑ a ∈ s, if p (m a) then 1 else 0 := by
  rw [← Finset.sum_map_toList]
  generalize s.toList = l
  induction l with
  | nil => rfl
  | cons a l ih => cases h : p (m a) <;> simp [h, ih, Nat.add_comm]

theorem count_head (v : ℕ) :
    T.paths.countP (fun l => l.head? == some v) = (T.stops.filter (fun a => T.dst a = v)).card := by
  rw [paths, countP_map_sum, Finset.card_filter]
  simp only [word, List.head?_cons, beq_iff_eq, Option.some.injEq]

theorem count_last (v : ℕ) :
    T.paths.countP (fun l => l.getLast? == some v) = (T.starts.filter (fun b => T.src b = v)).card := by
  classical
  rw [paths, countP_map_sum]
  let f (b : E) := if (T.word b).getLast? = some v then 1 else 0
  let g (b : E) := if (¬∃ a, T.step a b) ∧ T.src b = v then 1 else 0
  have ht := T.telescope f g (by
    intro b h; simp [f, g, T.word_source h, not_exists.mp h]) (by
    intro a b h
    have hp : ∃ a, T.step a b := ⟨a, h⟩
    simp [f, g, hp, T.word_step h, List.getLast?_cons_of_ne_nil (show T.word a ≠ [] by simp [word])])
  simpa only [beq_iff_eq, starts, Finset.filter_filter, Finset.card_filter, f, g] using ht

end Routing
end
end EG184.Paths
