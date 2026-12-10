import Submission.EG.Tasks

/-! Cyclic concatenation of nonempty vertex blocks. Consecutive blocks are
connected by one edge, not by identifying their ends. -/

namespace EG.Quotient

private lemma edges_cons (a b : ℕ) (p : List ℕ) :
    pathEdges (a :: b :: p) = insert s(a,b) (pathEdges (b :: p)) := by simp [pathEdges]

/-- Split at a common vertex, counting all edges but no extra edge at the join. -/
private lemma edges_glue (p : List ℕ) (a : ℕ) (q : List ℕ) :
    pathEdges (p ++ a :: q) = pathEdges (p ++ [a]) ∪ pathEdges (a :: q) := by
  induction p with
  | nil => simp [pathEdges]
  | cons x p ih =>
    cases p with
    | nil => simp [pathEdges]
    | cons y p =>
      simpa only [List.cons_append, edges_cons, Finset.insert_union] using congrArg (insert s(x,y)) ih

private lemma chain_head {n : ℕ} (v : Fin (n+1) → ℕ) (q : Fin n → List ℕ)
    (hq : ∀ i, (q i).head? = some (v i.castSucc)) :
    ((List.ofFn q).flatten ++ [v (Fin.last n)]).head? = some (v 0) := by
  cases n with
  | zero => simp
  | succ n =>
    obtain ⟨r, hr⟩ := List.head?_eq_some_iff.mp (hq 0)
    simp only [List.ofFn_succ, List.flatten_cons, hr, List.cons_append, List.head?_cons,
      Fin.castSucc_zero]

/-- Linear block identity with a specified terminal vertex. Each block is extended
by the head of the following block, or by the terminal vertex for the final block. -/
private lemma chain_edges {n : ℕ} (v : Fin (n+1) → ℕ) (q : Fin n → List ℕ)
    (hq : ∀ i, (q i).head? = some (v i.castSucc)) :
    pathEdges ((List.ofFn q).flatten ++ [v (Fin.last n)]) =
      Finset.univ.biUnion (fun i => pathEdges (q i ++ [v i.succ])) := by
  induction n with
  | zero => simp [pathEdges]
  | succ n ih =>
    let w := fun i : Fin (n+1) => v i.succ
    let r := fun i : Fin n => q i.succ
    have hh : ∀ i, (r i).head? = some (w i.castSucc) := fun i => hq i.succ
    obtain ⟨s, hs⟩ := List.head?_eq_some_iff.mp (chain_head w r hh)
    calc
      _ = pathEdges (q 0 ++ ((List.ofFn r).flatten ++ [w (Fin.last n)])) := by
        rw [List.ofFn_succ, List.flatten_cons, List.append_assoc]; rfl
      _ = pathEdges (q 0 ++ [w 0]) ∪ pathEdges ((List.ofFn r).flatten ++ [w (Fin.last n)]) := by
        rw [hs, edges_glue]
      _ = _ := by
        rw [ih w r hh]; ext e
        simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
          Fin.exists_fin_succ]; rfl

/-- Cyclic block identity. The edge out of the final block goes to the first head. -/
private lemma cycle_edges {n : ℕ} (q : Fin n → List ℕ) (a : Fin n → ℕ)
    (hq : ∀ i, (q i).head? = some (a i)) :
    cycEdges (List.ofFn q).flatten =
      Finset.univ.biUnion (fun i => pathEdges (q i ++ [a (finRotate n i)])) := by
  cases n with
  | zero => simp [cycEdges, pathEdges]
  | succ n =>
    let v : Fin (n+1+1) → ℕ := Fin.snoc a (a 0)
    have hv : ∀ i, (q i).head? = some (v i.castSucc) := by
      intro i; simpa only [v, Fin.snoc_castSucc] using hq i
    have hend : v (Fin.last _) = a 0 := Fin.snoc_last ..
    have hn (i : Fin (n+1)) : v i.succ = a (finRotate (n+1) i) := by
      induction i using Fin.lastCases with
      | last => rw [finRotate_last]; exact hend
      | cast j =>
        change v j.succ.castSucc = a (finRotate (n+1) j.castSucc)
        have hj : finRotate (n+1) j.castSucc = j.succ := finRotate_of_lt j.isLt
        rw [hj]; exact Fin.snoc_castSucc ..
    obtain ⟨r, hr⟩ := List.head?_eq_some_iff.mp (hq 0)
    have htake : (List.ofFn q).flatten.take 1 = [a 0] := by
      rw [List.ofFn_succ, List.flatten_cons, hr]; rfl
    rw [cycEdges, htake, ← hend, chain_edges v q hv]
    simp only [hn]

private lemma edges_snoc {l : List ℕ} {b : ℕ} (hb : l.getLast? = some b) (a : ℕ) :
    pathEdges (l ++ [a]) = insert s(b,a) (pathEdges l) := by
  obtain ⟨r,rfl⟩ := List.getLast?_eq_some_iff.mp hb
  rw [List.append_assoc, List.singleton_append, edges_glue]
  simp [pathEdges]

/-- Keep all internal block edges and exactly the last-to-next-first edges. -/
lemma block_edges {n : ℕ} (q : Fin n → List ℕ) (a b : Fin n → ℕ)
    (ha : ∀ i, (q i).head? = some (a i)) (hb : ∀ i, (q i).getLast? = some (b i)) :
    cycEdges (List.ofFn q).flatten =
      (Finset.univ.image fun i => s(b i, a (finRotate n i))) ∪
        Finset.univ.biUnion (fun i => pathEdges (q i)) := by
  rw [cycle_edges q a ha]
  simp_rw [edges_snoc (hb _)]
  ext e
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_union, Finset.mem_image, exists_or, eq_comm (a := e)]

private lemma flatten_singletons {n : ℕ} (v : Fin n → ℕ) :
    (List.ofFn fun i => [v i]).flatten = List.ofFn v := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.ofFn_succ, List.flatten_cons, List.singleton_append,
      ih (fun i => v i.succ), List.ofFn_succ (f := v)]

/-- A cyclic list, in its given orientation, has these unordered edges. -/
lemma node_edges {n : ℕ} (v : Fin n → ℕ) : cycEdges (List.ofFn v) =
    Finset.univ.image (fun i => s(v i, v (finRotate n i))) := by
  rw [← flatten_singletons v, block_edges _ v v (fun _ => rfl) (fun _ => rfl)]
  simp [pathEdges]

/-- Distinct quotient nodes suffice for global simplicity, provided every
block is simple and lies entirely in the fiber of its own node. -/
lemma piece_of_blocks {n : ℕ} (hn : 3 ≤ n) {π : ℕ → ℕ} {v : Fin n → ℕ}
    (hv : Function.Injective v) (q : Fin n → List ℕ) (a b : Fin n → ℕ)
    (ha : ∀ i, (q i).head? = some (a i)) (hb : ∀ i, (q i).getLast? = some (b i))
    (hnd : ∀ i, (q i).Nodup) (hfib : ∀ i, ∀ x ∈ q i, π x = v i) :
    Piece ((Finset.univ.image fun i => s(b i, a (finRotate n i))) ∪
      Finset.univ.biUnion (fun i => pathEdges (q i))) := by
  refine Or.inr ⟨(List.ofFn q).flatten, ?_, ?_, (block_edges q a b ha hb).symm⟩
  · refine List.nodup_flatten.mpr ⟨List.forall_mem_ofFn_iff.mpr hnd, List.pairwise_ofFn.mpr ?_⟩
    intro i j hij; apply List.disjoint_left.mpr
    intro x hi hj
    exact hij.ne (hv ((hfib i x hi).symm.trans (hfib j x hj)))
  · rw [List.length_flatten, List.map_ofFn, List.sum_ofFn]
    apply hn.trans
    calc n = ∑ _i : Fin n, 1 := by simp
         _ ≤ _ := Finset.sum_le_sum fun i _ => by
           obtain ⟨t,ht⟩ := List.head?_eq_some_iff.mp (ha i)
           simp [Function.comp_apply, ht]

end EG.Quotient
