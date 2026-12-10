import Submission.Base

/-! Extracting a simple cycle from consecutive steps of an edge permutation. -/

namespace EG.Bip
open SimpleGraph Finset Function
variable {I V : Type*} {G : SimpleGraph V}

/-- Following a permutation in a finite invariant set, choose a shortest nonempty
segment whose first and last vertex agree. All vertices before its last are distinct. -/
theorem shortest_segment [Fintype I] (f : Equiv.Perm I) (S : Finset I) (v : I → V)
    (hne : S.Nonempty) (hs : ∀ i ∈ S, f i ∈ S) :
    ∃ (n : ℕ) (x : ℕ → I), 0 < n ∧ (∀ i, x i ∈ S) ∧ (∀ i, f (x i) = x (i + 1)) ∧
      v (x n) = v (x 0) ∧ Set.InjOn (fun i => v (x i)) (Set.Iio n) := by
  classical
  let P (k : ℕ) := 0 < k ∧ ∃ a ∈ S, v ((f ^ k) a) = v a
  obtain ⟨b, hb⟩ := hne
  have hex : ∃ k, P k := ⟨orderOf f, orderOf_pos f, b, hb, by simp [pow_orderOf_eq_one]⟩
  let n := Nat.find hex
  obtain ⟨hn, a, ha, he⟩ := Nat.find_spec hex
  let x (i : ℕ) := (f ^ i) a
  have hz : x 0 = a := by simp [x]
  have hstep i : f (x i) = x (i + 1) := by simp [x, pow_succ', Equiv.Perm.mul_apply]
  have hmem i : x i ∈ S := by
    induction i with
    | zero => rwa [hz]
    | succ i ih => rw [← hstep]; exact hs _ ih
  refine ⟨n, x, hn, hmem, hstep, by simpa only [hz] using he, ?_⟩
  have hlt {i j : ℕ} (hij : i < j) (hj : j < n) (h : v (x i) = v (x j)) : False := by
    have eqj : (f ^ (j - i)) (x i) = x j := by
      change (f ^ (j - i)) ((f ^ i) a) = (f ^ j) a
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hij.le]
    have hP : P (j - i) := ⟨by omega, x i, hmem i, by rwa [eqj, eq_comm]⟩
    have hmin : n ≤ j - i := Nat.find_min' hex hP
    omega
  intro i hi j hj h
  exact le_antisymm (le_of_not_gt (fun hh => hlt hh hi h.symm))
    (le_of_not_gt (fun hh => hlt hh hj h))

/-- Traverse a dart sequence backwards, so that `support.tail` has exactly the
source vertices (one for each index in the half-open interval). -/
private theorem reverse_prefix (q : ℕ → G.Dart) (hc : ∀ i, (q i).snd = (q (i + 1)).fst) (n : ℕ) :
    ∃ p : G.Walk (q n).fst (q 0).fst,
      p.support = (q n).fst :: (List.range n).reverse.map (fun i => (q i).fst) ∧
      p.edges = (List.range n).reverse.map (fun i => (q i).edge) := by
  induction n with
  | zero => exact ⟨.nil, rfl, rfl⟩
  | succ i ih =>
    obtain ⟨p, hv, he⟩ := ih
    have h : G.Adj (q (i + 1)).fst (q i).fst := hc i ▸ (q i).adj.symm
    refine ⟨.cons h p, by simp [hv, List.range_succ], ?_⟩
    simp only [Walk.edges_cons, he, List.range_succ, List.reverse_append, List.reverse_singleton,
      List.singleton_append, List.map_cons]
    rw [← hc i, Dart.edge, Sym2.eq_swap]

private theorem nodup_segment {n : ℕ} {α : Type*} (u : ℕ → α) (hu : Set.InjOn u (Set.Iio n)) :
    ((List.range n).reverse.map u).Nodup := by
  refine List.Nodup.map_on (fun x hx y hy h => hu ?_ ?_ h) (by simpa using (List.nodup_range (n := n)))
  · simpa using hx
  · simpa using hy

open scoped Classical in
/-- The undirected edges of a vertex-simple closed segment of the routing form
one of the `Pack.cycle` atoms (in the original graph). -/
theorem segment_atom (q : ℕ → G.Dart) (hc : ∀ i, (q i).snd = (q (i + 1)).fst) {n : ℕ}
    (hn : 0 < n) (hclosed : (q n).fst = (q 0).fst)
    (hv : Set.InjOn (fun i => (q i).fst) (Set.Iio n))
    (he : Set.InjOn (fun i => (q i).edge) (Set.Iio n)) :
    Pack ((range n).image fun i => (q i).edge) 1 := by
  classical
  obtain ⟨p, hv', he'⟩ := reverse_prefix q hc n
  let w := p.copy hclosed rfl
  have hE : w.edges = (List.range n).reverse.map (fun i => (q i).edge) := by simpa [w] using he'
  have hV : w.support.tail = (List.range n).reverse.map (fun i => (q i).fst) := by simp [w, hv']
  have hw : w.IsCycle := by
    rw [Walk.isCycle_def, Walk.isTrail_def, hV, hE]
    refine ⟨nodup_segment _ he, ?_, nodup_segment _ hv⟩
    intro h
    have := congrArg List.length hE
    simp [h] at this
    omega
  have hh : w.edges.toFinset = (range n).image (fun i => (q i).edge) := by
    ext e; simp [hE]
  rw [← hh]
  exact .cycle hw

end EG.Bip
