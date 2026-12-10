import Submission.EGPacking

/-!
# Exact-length paths in a finite edge set

If no path with `d` edges fits in a vertex set, peel vertices of degree
at most `d`. If peeling ever gets stuck in a nonempty set, a simple path
can be extended one vertex at a time up to the prescribed length.
-/

namespace EG.Inner

open Finset

/-- A simple leg with exactly `d` edges, entirely in the specified graph. -/
structure PathIn (S : Finset ℕ) (F : Edges) (d : ℕ) (l : Leg) : Prop where
  nodup : l.word.Nodup
  inside : ∀ x ∈ l.word, x ∈ S
  edges : ∀ e ∈ l.edges, e ∈ F
  len : l.mid.length + 1 = d

theorem PathIn.mono {S T : Finset ℕ} {F G : Edges} {d : ℕ} {l : Leg}
    (h : PathIn S F d l) (hs : S ⊆ T) (hf : F ⊆ G) : PathIn T G d l :=
  ⟨h.nodup, fun x hx => hs (h.inside x hx), fun e he => hf (h.edges e he), h.len⟩

theorem PathIn.word_length {S : Finset ℕ} {F : Edges} {d : ℕ} {l : Leg}
    (h : PathIn S F d l) : l.word.length = d + 1 := by simp [Leg.word, h.len]

private theorem chain_length (x : ℕ) (t : List ℕ) : (chainEdges (x :: t)).length = t.length := by
  induction t generalizing x with
  | nil => rfl
  | cons b t ih => simp only [chainEdges, List.length_cons, ih]

theorem PathIn.edge_length {S : Finset ℕ} {F : Edges} {d : ℕ} {l : Leg}
    (h : PathIn S F d l) : l.edges.length = d := by simpa [Leg.edges, Leg.word, chain_length] using h.len

theorem chain_vertex (l : List ℕ) : ∀ e ∈ chainEdges l, ∀ x ∈ e, x ∈ l := by
  induction l using List.twoStepInduction with
  | nil => simp [chainEdges]
  | singleton a => simp [chainEdges]
  | cons_cons a b t _ ih =>
    intro e he x hx
    rcases List.mem_cons.mp he with rfl | he
    · rcases Sym2.mem_iff.mp hx with rfl | rfl <;> simp
    · exact List.mem_cons_of_mem _ (ih b e he x hx)

theorem chain_simple {l : List ℕ} (hn : l.Nodup) : (chainEdges l).Nodup := by
  induction l using List.twoStepInduction with
  | nil => simp [chainEdges]
  | singleton a => simp [chainEdges]
  | cons_cons a b t _ ih =>
    obtain ⟨ha, ht⟩ := List.nodup_cons.mp hn
    exact List.nodup_cons.mpr ⟨fun he => ha (chain_vertex _ _ he a (Sym2.mem_mk_left ..)), ih b ht⟩

theorem one_edge {S : Finset ℕ} {F : Edges} {x y : ℕ} (hx : x ∈ S) (hy : y ∈ S)
    (hne : x ≠ y) (he : s(x,y) ∈ F) : PathIn S F 1 ⟨x, [], y⟩ := by
  exact ⟨by simpa [Leg.word], by simpa [Leg.word] using And.intro hx hy,
    by simpa [Leg.edges, Leg.word, chainEdges] using he, rfl⟩

/-- In a graph of large minimum degree the front of the current word has a
neighbor not used anywhere in the word. -/
private theorem grow_word {S : Finset ℕ} {F : Edges} {d : ℕ} (hs : S.Nonempty)
    (hdeg : ∀ x ∈ S, d < (neigh F x S).card) (i : ℕ) (hi : i ≤ d) :
    ∃ (a : ℕ) (m : List ℕ), m.length = i ∧ (a :: m).Nodup ∧
      (∀ v ∈ a :: m, v ∈ S) ∧ ∀ e ∈ chainEdges (a :: m), e ∈ F := by
  induction i with
  | zero =>
    obtain ⟨a, ha⟩ := hs
    exact ⟨a, [], rfl, by simp, by simpa using ha, by simp [chainEdges]⟩
  | succ i ih =>
    obtain ⟨a, m, hm, hn, hin, he⟩ := ih (by omega)
    have hc : (a :: m).toFinset.card < (neigh F a S).card :=
      (a :: m).toFinset_card_le.trans_lt <| (by simpa [hm] using hi : (a :: m).length ≤ d).trans_lt
        (hdeg a (hin _ List.mem_cons_self))
    obtain ⟨v, hv, hnew⟩ := exists_mem_notMem_of_card_lt_card hc
    have hadj := (mem_filter.mp hv).2
    refine ⟨v, a :: m, by simp [hm], List.nodup_cons.mpr ⟨by simpa using hnew, hn⟩,
      List.forall_mem_cons.mpr ⟨(mem_filter.mp hv).1, hin⟩, ?_⟩
    exact List.forall_mem_cons.mpr ⟨(Sym2.eq_swap ▸ hadj : s(v,a) ∈ F), he⟩

private theorem path_of_min_degree {S : Finset ℕ} {F : Edges} {d : ℕ} (hd : 0 < d)
    (hs : S.Nonempty) (hdeg : ∀ x ∈ S, d < (neigh F x S).card) : ∃ l, PathIn S F d l := by
  obtain ⟨a, m, hm, hn, hin, he⟩ := grow_word hs hdeg d le_rfl
  have hne : m ≠ [] := by intro h; simp [h] at hm; omega
  let l : Leg := ⟨a, m.dropLast, m.getLast hne⟩
  have hw : l.word = a :: m := congrArg (List.cons a) (List.dropLast_append_getLast hne)
  exact ⟨l, hw ▸ hn, hw ▸ hin, by simpa only [Leg.edges, hw] using he, by simp [l, hm]; omega⟩

/-- A coarse bound using all ordered pairs; also handles the empty graph. -/
theorem valid_card {S : Finset ℕ} {F : Edges} (hv : Valid S F) : F.card ≤ S.card * S.card := by
  have hsub : F ⊆ (S ×ˢ S).image (fun xy => s(xy.1,xy.2)) := by
    intro e he
    induction e using Sym2.ind with
    | h x y => exact mem_image.mpr ⟨(x,y), mem_product.mpr ⟨(hv x y he).1, (hv x y he).2.1⟩, rfl⟩
  simpa using (card_le_card hsub).trans card_image_le

/-- The path-free remainder has at most `d` edges per vertex. Each peeling
step deletes exactly the edges from the removed vertex to its neighbors. -/
theorem path_free_card {S : Finset ℕ} {F : Edges} {d : ℕ} (hd : 0 < d) (hv : Valid S F)
    (hn : ¬∃ l, PathIn S F d l) : F.card ≤ d * S.card := by
  classical
  induction S using Finset.strongInduction generalizing F with
  | _ S ih =>
    by_cases hlow : ∃ x ∈ S, (neigh F x S).card ≤ d
    · obtain ⟨x, hx, hdeg⟩ := hlow
      let C := (neigh F x S).image fun y => s(x,y)
      have hC : C ⊆ F := by
        intro e he
        obtain ⟨y, hy, rfl⟩ := mem_image.mp he
        exact (mem_filter.mp hy).2
      have hit (y : ℕ) (hy : y ∈ S) (he : s(x,y) ∈ F) : s(x,y) ∈ C :=
        mem_image.mpr ⟨y, mem_filter.mpr ⟨hy, he⟩, rfl⟩
      have hv' : Valid (S.erase x) (F \ C) := by
        intro a b he
        obtain ⟨hab, hmiss⟩ := mem_sdiff.mp he
        obtain ⟨ha, hb, hne⟩ := hv a b hab
        refine ⟨mem_erase.mpr ⟨?_, ha⟩, mem_erase.mpr ⟨?_, hb⟩, hne⟩
        · rintro rfl; exact hmiss (hit _ hb hab)
        · rintro rfl; rw [Sym2.eq_swap] at hab hmiss; exact hmiss (hit _ ha hab)
      have hr := ih (S.erase x) (erase_ssubset hx) hv'
        (fun ⟨l, hl⟩ => hn ⟨l, hl.mono (erase_subset ..) sdiff_subset⟩)
      have hc : C.card ≤ d := card_image_le.trans hdeg
      calc
        F.card = (F \ C).card + C.card := (card_sdiff_add_card_eq_card hC).symm
        _ ≤ d * (S.erase x).card + d := Nat.add_le_add hr hc
        _ = d * S.card := by rw [← card_erase_add_one hx, Nat.mul_succ]
    · by_cases hS : S.Nonempty
      · exact (hn (path_of_min_degree hd hS fun x hx => Nat.lt_of_not_ge fun h => hlow ⟨x, hx, h⟩)).elim
      · have hz := not_nonempty_iff_eq_empty.mp hS
        simpa [hz] using valid_card hv

end EG.Inner
