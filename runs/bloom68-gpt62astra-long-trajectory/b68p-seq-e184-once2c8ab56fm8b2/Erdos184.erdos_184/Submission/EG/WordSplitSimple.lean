import Submission.EG.WordSplitCut

/-! A simple closed trace in the bipartite graph is one cycle. Both of its
alternating vertex classes contribute to the two-step descent count. -/

namespace EG.WordSplit

private theorem cross_at {A : Finset ℕ} {l : List ℕ} (hb : Crosses A (cEdges l).toFinset)
    {x y : ℕ} (h : (x,y) ∈ l.zip (l.rotate 1)) : x ∈ A ↔ y ∉ A := by
  have hm : edge x y ∈ cEdges l := by
    rw [cEdges, ← List.map_uncurry_zip_eq_zipWith]
    exact List.mem_map.mpr ⟨(x,y), h, rfl⟩
  have hc := hb _ (List.mem_toFinset.mpr hm)
  rcases le_total x y with hxy | hyx
  · simpa [edge, min_eq_left hxy, max_eq_right hxy] using hc
  · have hy : y ∈ A ↔ x ∉ A := by simpa [edge, min_eq_right hyx, max_eq_left hyx] using hc
    tauto

/-- Counting in the two classes gives equal totals, as rotation by one exchanges them. -/
private theorem even_length {A : Finset ℕ} {l : List ℕ} (hb : Crosses A (cEdges l).toFinset) :
    Even l.length := by
  let q := l.zip (l.rotate 1)
  let pos := fun x : ℕ => decide (x ∈ A)
  let neg := fun x : ℕ => decide (x ∉ A)
  have hf : q.map Prod.fst = l := List.map_fst_zip (by simp)
  have ht : q.map Prod.snd = l.rotate 1 := List.map_snd_zip (by simp)
  have he : l.countP pos = l.countP neg := calc
    l.countP pos = q.countP (pos ∘ Prod.fst) := by rw [← hf, List.countP_map]
    _ = q.countP (neg ∘ Prod.snd) := by
      apply List.countP_congr
      rintro ⟨x,y⟩ h
      simpa [pos, neg] using cross_at hb h
    _ = (l.rotate 1).countP neg := by rw [← ht, List.countP_map]
    _ = l.countP neg := (List.rotate_perm l 1).countP_eq _
  have hlen : l.length = l.countP pos + l.countP neg := by
    simpa [pos, neg] using List.length_eq_countP_add_countP pos (l := l)
  exact ⟨l.countP pos, by omega⟩

private theorem long_length {l : List ℕ} (hl : l ≠ []) (hn : (cEdges l).Nodup)
    (he : Even l.length) : 4 ≤ l.length := by
  have ht : l.length ≠ 2 := by
    intro h
    obtain ⟨a,b,rfl⟩ := List.length_eq_two.mp h
    simp [cEdges, edge_comm a b] at hn
  obtain ⟨k,hk⟩ := he
  have hp := List.length_pos_of_ne_nil hl
  omega

private theorem rotate_to_three {l : List ℕ} {x : ℕ} (hx : x ∈ l) (hlen : 3 ≤ l.length) :
    ∃ n y z r, l.rotate n = x :: y :: z :: r := by
  obtain ⟨p,t,rfl⟩ := List.append_of_mem hx
  refine ⟨p.length, ?_⟩
  rw [List.rotate_append_length_eq, List.cons_append]
  have h : 2 ≤ (t ++ p).length := by simp at hlen ⊢; omega
  cases hv : t ++ p with
  | nil => simp [hv] at h
  | cons y v =>
    cases v with
    | nil => simp [hv] at h
    | cons z r => exact ⟨y,z,r,rfl⟩

/-- The two-step successor of any vertex in a simple word is distinct from it
and is back in its class. -/
private theorem following_two {A : Finset ℕ} {l : List ℕ} (hb : Crosses A (cEdges l).toFinset)
    (hd : l.Nodup) (hlen : 3 ≤ l.length) {x : ℕ} (hx : x ∈ l) :
    ∃ z ∈ l, (x,z) ∈ l.zip (l.rotate 2) ∧ z ≠ x ∧ (x ∈ A ↔ z ∈ A) := by
  obtain ⟨n,y,z,r,hr⟩ := rotate_to_three hx hlen
  have hb' : Crosses A (cEdges (x :: y :: z :: r)).toFinset := by
    rw [← hr, edges_rotate]
    intro e he
    apply hb e
    simpa only [List.mem_toFinset, List.mem_rotate] using he
  have hxy : x ∈ A ↔ y ∉ A := cross_at hb' (by simp)
  have hyz : y ∈ A ↔ z ∉ A := cross_at hb' (by simp)
  have hz : z ∈ l := List.mem_rotate.mp (show z ∈ l.rotate n by rw [hr]; simp)
  have nd : (x :: y :: z :: r).Nodup := hr ▸ List.nodup_rotate.mpr hd
  refine ⟨z, hz, ?_, ?_, by tauto⟩
  · apply (List.mem_rotate (n := n)).mp
    rw [← pairs_rotate, hr]
    simp
  · intro h
    exact (List.nodup_cons.mp nd).1 (by simp [h])

/-- A largest vertex on the side containing `x` gives a descent on that side. -/
private theorem side_descent {A : Finset ℕ} {l : List ℕ} (hb : Crosses A (cEdges l).toFinset)
    (hd : l.Nodup) (hlen : 3 ≤ l.length) {x : ℕ} (hx : x ∈ l) :
    ∃ p ∈ l.zip (l.rotate 2), (p.1 ∈ A ↔ x ∈ A) ∧ p.2 < p.1 := by
  let s := l.toFinset.filter fun y => y ∈ A ↔ x ∈ A
  have hx' : x ∈ s := by simp [s,hx]
  let m := s.max' ⟨x,hx'⟩
  have hm : m ∈ l ∧ (m ∈ A ↔ x ∈ A) := by
    simpa only [s, Finset.mem_filter, List.mem_toFinset] using s.max'_mem ⟨x,hx'⟩
  obtain ⟨z,hz,hp,hn,hs⟩ := following_two hb hd hlen hm.1
  have hz' : z ∈ s := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hz, hs.symm.trans hm.2⟩
  exact ⟨(m,z), hp, hm.2, lt_of_le_of_ne (s.le_max' z hz') hn⟩

private theorem closed_edges (a z : ℕ) (s : List ℕ) :
    (List.zipWith edge (a :: s) (s ++ [z])).toFinset = edgesOf ((a :: s) ++ [z]) := by
  induction s generalizing a with
  | nil => simp [edgesOf]
  | cons b s ih =>
    change (edge a b :: List.zipWith edge (b :: s) (s ++ [z])).toFinset =
      insert (edge a b) (edgesOf ((b :: s) ++ [z]))
    rw [List.toFinset_cons, ih]

/-- A terminal word is one piece and has at least two descents, one from the
maximum on each side of the bipartition. -/
theorem simple {A : Finset ℕ} {l : List ℕ} (hb : Crosses A (cEdges l).toFinset)
    (hn : (cEdges l).Nodup) (hd : l.Nodup) (hl : l ≠ []) :
    IsPiece (cEdges l).toFinset ∧ 2 ≤ cDesc l := by
  have hlen := long_length hl hn (even_length hb)
  obtain ⟨a,r,rfl⟩ := List.exists_cons_of_ne_nil hl
  refine ⟨.inr ⟨a,r,hd,?_,?_⟩, ?_⟩
  · simp only [List.length_cons] at hlen; omega
  · simpa [cEdges] using closed_edges a a r
  cases r with
  | nil => simp at hlen
  | cons b r =>
    have hab : a ∈ A ↔ b ∉ A := cross_at hb (by simp)
    obtain ⟨p,hp,hpc,hpd⟩ := side_descent hb hd (by omega) (x := a) (by simp)
    obtain ⟨q,hq,hqc,hqd⟩ := side_descent hb hd (by omega) (x := b) (by simp)
    have hne : p ≠ q := by rintro rfl; tauto
    let l := a :: b :: r
    let D := (l.zip (l.rotate 2)).filter fun v => decide (v.2 < v.1)
    have hp' : p ∈ D.toFinset := List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hp, by simpa using hpd⟩)
    have hq' : q ∈ D.toFinset := List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hq, by simpa using hqd⟩)
    have hc := Finset.one_lt_card.mpr ⟨p,hp',q,hq',hne⟩
    rw [cDesc, List.countP_eq_length_filter]
    exact hc.trans_le (List.toFinset_card_le D)

end EG.WordSplit
