import FormalConjecturesUtil

/-! Cyclic splicing of paths with pairwise disjoint tail supports. -/

namespace EGSplice
open SimpleGraph
open scoped Classical

variable {V : Type*} {G : SimpleGraph V}

private def chain (s : ℕ → V) (p : ∀ i, G.Walk (s i) (s (i+1))) :
    ∀ n, G.Walk (s 0) (s n)
  | 0 => .nil
  | n+1 => (chain s p n).append (p n)

private lemma chain_edges (s : ℕ → V) (p : ∀ i, G.Walk (s i) (s (i+1))) (n : ℕ) (e : Sym2 V) :
    e ∈ (chain s p n).edges ↔ ∃ i < n, e ∈ (p i).edges := by
  induction n with
  | zero => simp [chain]
  | succ n ih =>
    simp only [chain, Walk.edges_append, List.mem_append, ih]
    constructor
    · rintro (⟨i,hi,h⟩ | he)
      · exact ⟨i,by omega,h⟩
      · exact ⟨n,by omega,he⟩
    · rintro ⟨i,hi,he⟩
      by_cases h : i = n
      · exact .inr (h ▸ he)
      · exact .inl ⟨i,by omega,he⟩

private lemma chain_support (s : ℕ → V) (p : ∀ i, G.Walk (s i) (s (i+1))) (n : ℕ) (x : V) :
    x ∈ (chain s p n).support.tail ↔ ∃ i < n, x ∈ (p i).support.tail := by
  induction n with
  | zero => simp [chain]
  | succ n ih =>
    simp only [chain, Walk.tail_support_append, List.mem_append, ih]
    constructor
    · rintro (⟨i,hi,h⟩ | he)
      · exact ⟨i,by omega,h⟩
      · exact ⟨n,by omega,he⟩
    · rintro ⟨i,hi,he⟩
      by_cases h : i = n
      · exact .inr (h ▸ he)
      · exact .inl ⟨i,by omega,he⟩

private lemma chain_nodup (s : ℕ → V) (p : ∀ i, G.Walk (s i) (s (i+1))) (n : ℕ)
    (hnd : ∀ i < n, (p i).support.tail.Nodup)
    (hd : ∀ i < n, ∀ j < n, i ≠ j → (p i).support.tail.Disjoint (p j).support.tail) :
    (chain s p n).support.tail.Nodup := by
  induction n with
  | zero => simp [chain]
  | succ n ih =>
    rw [chain, Walk.tail_support_append,List.nodup_append']
    refine ⟨ih (fun i hi ↦ hnd i (by omega)) (fun i hi j hj ↦ hd i (by omega) j (by omega)),
      hnd n (by omega), ?_⟩
    intro a ha hb
    obtain ⟨i,hi,he⟩ := (chain_support ..).mp ha
    exact hd i (by omega) n (by omega) (by omega) he hb

private lemma chain_length (s : ℕ → V) (p : ∀ i, G.Walk (s i) (s (i+1))) (n : ℕ) :
    (chain s p n).length = ∑ i ∈ Finset.range n, (p i).length := by
  induction n with
  | zero => simp [chain]
  | succ n ih => simp [chain, ih, Finset.sum_range_succ]

/-- The vertices after the first vertex of each link, in cyclic order, have
no repetitions. If their total number is at least three the splice is a cycle. -/
theorem cyclic {n : ℕ} [NeZero n] (s : Fin n → V) (p : ∀ i, G.Walk (s i) (s (i+1)))
    (hnd : ∀ i, (p i).support.tail.Nodup)
    (hd : Pairwise fun i j ↦ (p i).support.tail.Disjoint (p j).support.tail)
    (h₃ : 3 ≤ ∑ i, (p i).length) : ∃ g : G.Walk (s 0) (s 0), g.IsCycle ∧
      ∀ e, e ∈ g.edges ↔ ∃ i, e ∈ (p i).edges := by
  classical
  let v (i : ℕ) := s (Fin.ofNat n i)
  let q (i : ℕ) : G.Walk (v i) (v (i+1)) := (p (Fin.ofNat n i)).copy rfl (by apply congrArg s; ext; simp [Fin.ofNat,Fin.add_def, Nat.add_mod])
  let g := (chain v q n).copy (by simp [v] : v 0 = s 0) (by simp [v] : v n = s 0)
  have heq (i : Fin n) : Fin.ofNat n i.val = i := Fin.ext (by simp)
  have hglen : g.length = ∑ i, (p i).length := by
    rw [show g.length = (chain v q n).length from Walk.length_copy .., chain_length]
    rw [← Fin.sum_univ_eq_sum_range (fun i ↦ (q i).length) n]
    apply Finset.sum_congr rfl; intro i _; simp only [q, Walk.length_copy]; rw [heq i]
  have hgnd : g.support.tail.Nodup := by
    rw [show g.support = (chain v q n).support from Walk.support_copy ..]
    apply chain_nodup
    · intro i hi; simpa [q] using hnd (Fin.ofNat n i)
    · intro i hi j hj hne
      have hij : (Fin.ofNat n i) ≠ (Fin.ofNat n j) := by
        simp only [Fin.ofNat_eq_cast, Fin.natCast_eq_mk hi, Fin.natCast_eq_mk hj, ne_eq, Fin.mk.injEq]; exact hne
      simpa [q] using hd hij
  have hn : ¬g.Nil := fun h ↦ by have h' := Walk.length_eq_zero_iff.mpr h; omega
  refine ⟨g, Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨Walk.IsPath.mk' ?_, hglen ▸ h₃⟩, ?_⟩
  · rwa [Walk.support_tail_of_not_nil _ hn]
  · intro e
    rw [show g.edges = (chain v q n).edges from Walk.edges_copy .., chain_edges]
    constructor
    · rintro ⟨i,hi,he⟩; exact ⟨(Fin.ofNat n i),by simpa [q] using he⟩
    · rintro ⟨i,hi⟩; exact ⟨i.val,i.isLt,by simp only [q, Walk.edges_copy]; rwa [heq i]⟩

/-- Cycle alternating distinct centers with a family of mutually disjoint
router paths. The paths may have length zero. -/
theorem splice {n : ℕ} [NeZero n] (cen L R : Fin n → V)
    (inlink : ∀ i, G.Adj (cen i) (L i)) (outlink : ∀ i, G.Adj (R i) (cen (i+1)))
    (r : ∀ i, G.Walk (L i) (R i)) (rp : ∀ i, (r i).IsPath)
    (rd : Pairwise fun i j ↦ (r i).support.Disjoint (r j).support)
    (avoid : ∀ i j, cen i ∉ (r j).support)
    (hinj : Function.Injective cen) (hlen : 3 ≤ 2*n+∑ i, (r i).length) :
    ∃ g : G.Walk (cen 0) (cen 0), g.IsCycle ∧ ∀ e,
      e ∈ g.edges ↔ ∃ i, e = s(cen i,L i) ∨ e ∈ (r i).edges ∨ e = s(R i,cen (i+1)) := by
  classical
  let p (i : Fin n) := ((r i).concat (outlink i)).cons (inlink i)
  have ps i : (p i).support.tail = (r i).support ++ [cen (i+1)] := by simp [p]
  have plen i : (p i).length = 2+(r i).length := by simp [p]; omega
  have psnd (i : Fin n) : (p i).support.tail.Nodup := by
    rw [ps,List.nodup_append']
    exact ⟨(rp i).support_nodup, by simp, by simpa using avoid (i+1) i⟩
  have psdis : Pairwise fun i j ↦ (p i).support.tail.Disjoint (p j).support.tail := by
    intro i j hne
    rw [ps,ps]
    intro x hx hy
    simp only [List.mem_append, List.mem_singleton] at hx hy
    rcases hx with hx | rfl <;> rcases hy with hy | hy
    · exact rd hne hx hy
    · exact avoid (j+1) i (hy ▸ hx)
    · exact avoid (i+1) j hy
    · exact hne (add_right_cancel (hinj hy))
  obtain ⟨g,hg,hge⟩ := cyclic cen p psnd psdis (by
    simpa [plen, Finset.sum_add_distrib, Nat.mul_comm] using hlen)
  refine ⟨g,hg,fun e ↦ ?_⟩
  rw [hge]
  simp [p, Walk.edges_concat, List.concat_eq_append]

end EGSplice
