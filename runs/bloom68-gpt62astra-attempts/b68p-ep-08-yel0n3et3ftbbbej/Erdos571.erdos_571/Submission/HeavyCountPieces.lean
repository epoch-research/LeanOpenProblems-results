import Submission.PathCounts

/-! Endpoint and proper-piece facts for counting the two orientations of a path fiber. -/

noncomputable section
open scoped Classical
open Finset
namespace Erdos571.HeavyCount
open Paths
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : ℕ → Finset (List V)}

abbrev rich (P : Finset (List V)) (T : ℕ) (x y : V) : Prop := T ≤ (between P x y).card

def partners (R : V → V → Prop) (X : Finset V) (y : V) : Finset V := X.filter (fun x => R x y)

omit [Fintype V] in
theorem mem_partners {R : V → V → Prop} {X : Finset V} {x y : V} :
    x ∈ partners R X y ↔ x ∈ X ∧ R x y := mem_filter

private theorem path_ne_nil {p : List V} {j : ℕ} (hp : p ∈ paths G j) : p ≠ [] := by
  rintro rfl
  simpa using (mem_paths.mp hp).1

theorem head_spec (a : V) {p : List V} {j : ℕ} (hp : p ∈ paths G j) :
    p.head? = some (p.headD a) := by simp [List.head?_eq_some_head (path_ne_nil hp)]

theorem last_spec (a : V) {p : List V} {j : ℕ} (hp : p ∈ paths G j) :
    p.getLast? = some (p.getLastD a) := by simp [List.getLast?_eq_some_getLast (path_ne_nil hp)]

theorem front_adj (a : V) {p : List V} {i : ℕ} (hp : p ∈ paths G (i+1)) :
    G.Adj (p.headD a) (p.tail.headD a) := by
  obtain ⟨hl, _, hc⟩ := mem_paths.mp hp
  match p with
  | [] | [_] => simp at hl
  | _ :: _ :: _ => exact hc.rel

theorem back_adj (a : V) {p : List V} {i : ℕ} (hp : p ∈ paths G (i+1)) :
    G.Adj (p.dropLast.getLastD a) (p.getLastD a) := by
  simpa using (front_adj a (reverse_mem_paths hp)).symm

theorem tail_last (a : V) {p : List V} {i : ℕ} (hp : p ∈ paths G (i+1)) :
    p.tail.getLastD a = p.getLastD a := by
  simp [List.getLast?_tail, (mem_paths.mp hp).1]

theorem prefix_head (a : V) {p : List V} {i : ℕ} (hp : p ∈ paths G (i+1)) :
    p.dropLast.headD a = p.headD a := by
  simp [List.head?_dropLast, (mem_paths.mp hp).1]

theorem tail_piece {p : List V} {i : ℕ} (hi : 0 < i) (hp : p ∈ adm G S (i+1)) :
    p.tail ∈ S i := by
  obtain ⟨h, hs⟩ := mem_filter.mp hp
  have ht := hs i hi (by omega) 1 (by omega)
  rwa [List.drop_one, List.take_of_length_le (by simp [(mem_paths.mp h).1])] at ht

theorem prefix_piece {p : List V} {i : ℕ} (hi : 0 < i) (hp : p ∈ adm G S (i+1)) :
    p.dropLast ∈ S i := by
  obtain ⟨h, hs⟩ := mem_filter.mp hp
  simpa [List.dropLast_eq_take, (mem_paths.mp h).1] using hs i hi (by omega) 0 (by omega)

omit [Fintype V] in
theorem tail_inj_at {p q : List V} {x : V} (hp : p.head? = some x) (hq : q.head? = some x)
    (he : p.tail = q.tail) : p = q := by
  obtain ⟨_, rfl⟩ := List.head?_eq_some_iff.mp hp
  obtain ⟨_, rfl⟩ := List.head?_eq_some_iff.mp hq
  exact congrArg (List.cons x) he

omit [Fintype V] in
theorem prefix_inj_at {p q : List V} {y : V} (hp : p.getLast? = some y) (hq : q.getLast? = some y)
    (he : p.dropLast = q.dropLast) : p = q := by
  obtain ⟨_, rfl⟩ := List.getLast?_eq_some_iff.mp hp
  obtain ⟨_, rfl⟩ := List.getLast?_eq_some_iff.mp hq
  simp only [List.dropLast_concat] at he
  exact congrArg (· ++ [y]) he

end Erdos571.HeavyCount
