import Submission.EG.Traces

/-! # Choosing an extremal path

Among longest simple paths, minimize the length of the part left over after a
closable initial segment. (A pair of adjacent vertices counts as closable here.) -/

namespace EG.Pocket

structure Path (W : Finset ℕ) (E : Edges) (p : List ℕ) : Prop where
  nodup : p.Nodup
  vertices : p.toFinset ⊆ W
  chain : p.IsChain fun a b => edge a b ∈ E

variable {W : Finset ℕ} {E : Edges} {p : List ℕ}

theorem canonical {e : Edge} (hlt : e.1 < e.2) : edge e.1 e.2 = e := by
  simp [edge, min_eq_left hlt.le, max_eq_right hlt.le]

theorem no_loop (hO : On W E) {x : ℕ} : edge x x ∉ E := by
  intro h
  simpa [edge] using (hO _ h).2.2

theorem chain_edges {p : List ℕ} (hc : p.IsChain fun a b => edge a b ∈ E) : edgesOf p ⊆ E := by
  match p with
  | [] | [_] => exact Finset.empty_subset _
  | a :: b :: r => exact Finset.insert_subset_iff.mpr ⟨hc.rel, chain_edges (p := b :: r) hc.tail⟩

private theorem length_le (hp : Path W E p) : p.length ≤ W.card :=
  (List.toFinset_card_of_nodup hp.nodup) ▸ Finset.card_le_card hp.vertices

private theorem longest_length (hO : On W E) (hE : E.Nonempty) :
    ∃ m : ℕ, 2 ≤ m ∧ (∃ p, Path W E p ∧ p.length = m) ∧ ∀ p, Path W E p → p.length ≤ m := by
  classical
  obtain ⟨e, he⟩ := hE
  obtain ⟨hx, hy, hlt⟩ := hO e he
  let L (m : ℕ) := ∃ p, Path W E p ∧ p.length = m
  have hp : Path W E [e.1, e.2] := by
    refine ⟨by simp [hlt.ne], ?_, List.isChain_pair.mpr (by rwa [canonical hlt])⟩
    simpa only [List.toFinset_cons, List.toFinset_nil, Finset.insert_subset_iff,
      Finset.empty_subset, and_true] using And.intro hx hy
  have hTwo : L 2 := ⟨_, hp, rfl⟩
  have hle : 2 ≤ W.card := length_le hp
  exact ⟨Nat.findGreatest L W.card, Nat.le_findGreatest hle hTwo,
    Nat.findGreatest_spec hle hTwo, fun p h => Nat.le_findGreatest (length_le h) ⟨p, h, rfl⟩⟩

/-- The first and last distinct positions of the segment can be joined. -/
def Closes (E : Edges) (s : List ℕ) : Prop :=
  ∃ (x y : ℕ) (r : List ℕ), s = (x :: r) ++ [y] ∧ edge x y ∈ E

/-- For a longest path `s ++ t` with its optimally chosen closable segment `s`,
*any* path `q ++ t` of the same length has all neighbors of its tip on `q`. -/
theorem extremal_path (hO : On W E) (hE : E.Nonempty) :
    ∃ s t : List ℕ, Closes E s ∧ Path W E (s ++ t) ∧
      ∀ (x : ℕ) (r : List ℕ), Path W E ((x :: r) ++ t) → (x :: r).length = s.length →
        ∀ y ∈ nbr W E x, y ∈ x :: r := by
  classical
  obtain ⟨m, hm, ⟨p, hp, hpm⟩, hmax⟩ := longest_length hO hE
  let D (k : ℕ) := ∃ s t : List ℕ, Closes E s ∧ Path W E (s ++ t) ∧
      (s ++ t).length = m ∧ t.length = k
  have hex : ∃ k, D k := by
    match p with
    | [] | [_] => simp at hpm; omega
    | x :: y :: u => exact ⟨_, [x,y], u, ⟨x, y, [], rfl, hp.chain.rel⟩, hp, hpm, rfl⟩
  obtain ⟨s, t, hclose, hs, hsm, htm⟩ := Nat.find_spec hex
  refine ⟨s, t, hclose, hs, ?_⟩
  intro x r hq hlen y hy
  obtain ⟨hyW, hxy⟩ := Finset.mem_filter.mp hy
  have hqm : ((x :: r) ++ t).length = m := by rw [List.length_append, hlen, ← List.length_append, hsm]
  by_contra hn
  have hyAll : y ∈ (x :: r) ++ t := by
    by_contra hyNot
    have hext : Path W E (y :: ((x :: r) ++ t)) := by
      refine ⟨List.nodup_cons.mpr ⟨hyNot, hq.nodup⟩, ?_, ?_⟩
      · simpa only [List.toFinset_cons] using (Finset.insert_subset_iff.mpr ⟨hyW, hq.vertices⟩)
      · exact hq.chain.cons_cons (by rwa [edge_comm])
    have hb := hmax _ hext
    rw [List.length_cons, hqm] at hb
    omega
  obtain ⟨b, u, htu, _⟩ := List.eq_append_cons_of_mem ((List.mem_append.mp hyAll).resolve_left hn)
  have heq : ((((x :: r) ++ b) ++ [y]) ++ u) = (x :: r) ++ t := by simp [htu, List.append_assoc]
  have hD : D u.length := ⟨_, u, ⟨x, y, r ++ b, rfl, hxy⟩, heq ▸ hq, heq ▸ hqm, rfl⟩
  have hmin := Nat.find_min' hex hD
  rw [htu, List.length_append, List.length_cons] at htm
  omega

end EG.Pocket
