import Submission.EG.Tasks

/-! # Routing a batch as a local task

The request after path `i` goes from its last vertex to the first vertex of the
cyclic successor of `i`. In the resulting cycle we keep every vertex of each main
path, but only the interior vertices of each connector.
-/

namespace EG
namespace BatchTask

/-- The cyclic successor includes the last-to-first request, even in a one-path batch. -/
def ask (b : Batch) (i : Fin b.paths.length) : Ask :=
  ⟨last (b.paths.get i), first (b.paths.get (finRotate _ i)), b.color, ∅⟩

/-- One request per path, in the given list order. -/
def task (b : Batch) : Task := ⟨b.edges, List.ofFn (ask b)⟩

@[simp] theorem base (b : Batch) : (task b).base = b.edges := rfl
@[simp] theorem width (b : Batch) : (task b).req.length = b.paths.length := List.length_ofFn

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

private lemma head_first {l : List ℕ} (h : l ≠ []) : l.head? = some (first l) := by
  simp [first, List.head?_eq_some_head h]

private lemma last_last {l : List ℕ} (h : l ≠ []) : l.getLast? = some (last l) := by
  simp [last, List.getLast?_eq_some_getLast h]

private lemma nonempty_of_two {l : List ℕ} (h : 2 ≤ l.length) : l ≠ [] := by
  rintro rfl; simp at h

private lemma ends_ne {l : List ℕ} (h : l.Nodup) (hlen : 2 ≤ l.length) : last l ≠ first l := by
  match l with
  | [] | [_] => simp at hlen
  | a :: b :: r =>
    have ht := last_last (l := a :: b :: r) (by simp)
    rw [List.getLast?_cons_cons] at ht
    change last (a :: b :: r) ≠ a
    exact fun he => (List.nodup_cons.mp h).1 (he ▸ List.mem_of_getLast? ht)

/-- Peel off the two (distinct) endpoints of a routed request. -/
private lemma interior {a : Ask} {U : Finset ℕ} {col : ℕ → Fin 3} {q : List ℕ}
    (hf : a.Fits U col q) (hne : a.src ≠ a.dst) :
    ∃ r, q = a.src :: (r ++ [a.dst]) ∧ r.Nodup ∧
      ∀ x ∈ r, x ∈ q ∧ x ≠ a.src ∧ x ≠ a.dst ∧ x ∈ U ∧ col x = a.color := by
  obtain ⟨t, hq⟩ := List.head?_eq_some_iff.mp hf.2.1
  have ht : t ≠ [] := by
    intro h
    have he := hf.2.2.1
    rw [hq, h] at he
    exact hne (Option.some.inj he)
  have hlast := hf.2.2.1
  rw [hq, List.getLast?_cons_of_ne_nil ht] at hlast
  obtain ⟨r, rfl⟩ := List.getLast?_eq_some_iff.mp hlast
  have hnodup := hf.1
  rw [hq, List.nodup_cons] at hnodup
  obtain ⟨hr, _, hd⟩ := List.nodup_append'.mp hnodup.2
  refine ⟨r, hq, hr, ?_⟩
  intro x hx
  have hxt := List.mem_append_left [a.dst] hx
  have hxq : x ∈ q := hq ▸ List.mem_cons_of_mem _ hxt
  have hxs : x ≠ a.src := fun h => hnodup.1 (h ▸ hxt)
  have hxd : x ≠ a.dst := fun h => List.disjoint_left.mp hd hx (List.mem_singleton.mpr h)
  exact ⟨hxq, hxs, hxd, hf.2.2.2.1 (List.mem_toFinset.mpr hxq), (hf.2.2.2.2 x hxq hxs hxd).1⟩

private lemma edges_join {m c r : List ℕ} {u v : ℕ} (hm : m.getLast? = some u)
    (hc : c = u :: (r ++ [v])) :
    pathEdges ((m ++ r) ++ [v]) = pathEdges m ∪ pathEdges c := by
  obtain ⟨s, rfl⟩ := List.getLast?_eq_some_iff.mp hm
  subst c
  simpa only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using edges_glue s u (r ++ [v])

private lemma joined_edges {n : ℕ} (m r c : Fin n → List ℕ) (hm : ∀ i, m i ≠ [])
    (hc : ∀ i, c i = last (m i) :: (r i ++ [first (m (finRotate n i))])) :
    cycEdges (List.ofFn (fun i => m i ++ r i)).flatten =
      Finset.univ.biUnion (fun i => pathEdges (m i)) ∪ Finset.univ.biUnion (fun i => pathEdges (c i)) := by
  have hh (i) : (m i ++ r i).head? = some (first (m i)) := by simp [head_first (hm i)]
  rw [cycle_edges _ _ hh]
  simp_rw [edges_join (last_last (hm _)) (hc _)]
  ext e; simp [Finset.mem_biUnion, exists_or]

private lemma joined_nodup {n : ℕ} (m r : Fin n → List ℕ)
    (hm : ∀ i, (m i).Nodup) (hr : ∀ i, (r i).Nodup)
    (hmm : Pairwise (fun i j => (m i).Disjoint (m j)))
    (hrr : Pairwise (fun i j => (r i).Disjoint (r j))) (hrm : ∀ i j, (r i).Disjoint (m j)) :
    (List.ofFn (fun i => m i ++ r i)).flatten.Nodup := by
  refine List.nodup_flatten.mpr ⟨List.forall_mem_ofFn_iff.mpr ?_, List.pairwise_ofFn.mpr ?_⟩
  · exact fun i => (hm i).append (hr i) (hrm i i).symm
  · intro i j hij
    exact List.disjoint_append_left.mpr
      ⟨List.disjoint_append_right.mpr ⟨hmm hij.ne, (hrm j i).symm⟩,
       List.disjoint_append_right.mpr ⟨hrm i j, hrr hij.ne⟩⟩

private lemma path_has_edge {q : List ℕ} (hq : 2 ≤ q.length) : (pathEdges q).Nonempty := by
  match q with
  | [] | [_] => simp at hq
  | a :: b :: r => exact ⟨s(a,b), edges_cons a b r ▸ Finset.mem_insert_self ..⟩

/-- A cyclic vertex list of length at most two cannot carry two distinct (undirected) edges. -/
private lemma long_cycle {l : List ℕ} {e f : Sym2 ℕ} (hne : e ≠ f)
    (he : e ∈ cycEdges l) (hf : f ∈ cycEdges l) : 3 ≤ l.length := by
  match l with
  | [] => simp [cycEdges, pathEdges] at he
  | [a] =>
    simp [cycEdges, pathEdges] at he hf
    exact (hne (he.trans hf.symm)).elim
  | [a,b] =>
    have htwo : cycEdges [a,b] = {s(a,b)} := by
      simp [cycEdges, pathEdges, Sym2.eq_swap (a := b) (b := a)]
    rw [htwo, Finset.mem_singleton] at he hf
    exact (hne (he.trans hf.symm)).elim
  | _ :: _ :: _ :: _ => simp

private lemma result_long {t : Task} {p : Fin t.req.length → List ℕ} {l : List ℕ}
    (h : t.result p = cycEdges l) (hb : t.base.Nonempty) {i : Fin t.req.length}
    (hp : 2 ≤ (p i).length) (hd : Disjoint (pathEdges (p i)) t.base) : 3 ≤ l.length := by
  obtain ⟨e, he⟩ := path_has_edge hp
  obtain ⟨f, hf⟩ := hb
  apply long_cycle (e := e) (f := f) (fun hef => Finset.disjoint_left.mp hd he (hef ▸ hf))
  · rw [← h]; exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, he⟩)
  · rw [← h]; exact Finset.mem_union_left _ hf

/-- The harmless reindexing between path positions and positions in `List.ofFn`. -/
private def port (b : Batch) : Fin b.paths.length ≃ Fin (task b).req.length := finCongr (width b).symm

private lemma get_port (b : Batch) (i : Fin b.paths.length) : (task b).req.get (port b i) = ask b i := by
  exact List.get_ofFn (ask b) (port b i)

private lemma result_eq (b : Batch) (p : Fin (task b).req.length → List ℕ) :
    (task b).result p = Finset.univ.biUnion (fun i => pathEdges (b.paths.get i)) ∪
      Finset.univ.biUnion (fun i => pathEdges (p (port b i))) := by
  have hbase : (task b).base = (List.ofFn b.paths.get).toFinset.biUnion pathEdges := by
    simp only [base, List.ofFn_get, Batch.edges]
  rw [Task.result, hbase]; congr 1
  · ext e; simp only [Finset.mem_biUnion, List.mem_toFinset, List.mem_ofFn, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, hi⟩; exact ⟨i, hi⟩
    · rintro ⟨i, hi⟩; exact ⟨_, ⟨i, rfl⟩, hi⟩
  · ext e; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact (port b).surjective.exists

variable {b : Batch} {U : Finset ℕ} {col : ℕ → Fin 3}

private lemma main_separate (hb : b.valid U col) :
    Pairwise (fun i j => (b.paths.get i).Disjoint (b.paths.get j)) := by
  intro i j hij
  apply List.disjoint_toFinset_iff_disjoint.mp
  rcases lt_or_gt_of_ne hij with h | h
  · exact hb.separate.rel_get_of_lt h
  · exact (hb.separate.rel_get_of_lt h).symm

private lemma ask_distinct (hb : b.valid U col) (i : Fin b.paths.length) : (ask b i).src ≠ (ask b i).dst := by
  let j := finRotate _ i
  change last (b.paths.get i) ≠ first (b.paths.get j)
  have hi := hb.paths_ok _ (b.paths.get_mem i)
  by_cases h : i = j
  · rw [← h]; exact ends_ne hi.1 hi.2.1
  · have hj := hb.paths_ok _ (b.paths.get_mem j)
    exact List.disjoint_iff_ne.mp (main_separate hb h) _
      (List.mem_of_getLast? (last_last (nonempty_of_two hi.2.1))) _
      (List.mem_of_head? (head_first (nonempty_of_two hj.2.1)))

/-- The interiors avoid *every* main path. `misses` reduces a possible intersection
 to an endpoint of a main path. Each such endpoint is a connector endpoint (use the
 inverse rotation for a first vertex), so even that intersection is impossible. -/
private lemma routed_nodup (hb : b.valid U col) (q r : Fin b.paths.length → List ℕ)
    (hf : ∀ i, (ask b i).Fits U col (q i)) (hr : ∀ i, (r i).Nodup)
    (hi : ∀ i, ∀ x ∈ r i, x ∈ q i ∧ x ≠ (ask b i).src ∧ x ≠ (ask b i).dst ∧ x ∈ U ∧ col x = b.color)
    (ha : ∀ i j, i ≠ j → ∀ x ∈ r i, x ∉ q j) :
    (List.ofFn (fun i => b.paths.get i ++ r i)).flatten.Nodup := by
  apply joined_nodup _ _ (fun i => (hb.paths_ok _ (b.paths.get_mem i)).1) hr (main_separate hb)
  · intro i j hij
    exact List.disjoint_left.mpr fun {x} hxi hxj => ha i j hij x hxi (hi j x hxj).1
  · intro i j
    refine List.disjoint_left.mpr ?_
    intro x hxr hxm
    obtain ⟨_, hs, hd, hxU, hcol⟩ := hi i x hxr
    have noEnd (k : Fin b.paths.length) : x ≠ (ask b k).src ∧ x ≠ (ask b k).dst := by
      by_cases hik : i = k
      · subst k; exact ⟨hs, hd⟩
      · have hnot := ha i k hik x hxr
        exact ⟨fun h => hnot (h ▸ List.mem_of_head? (hf k).2.1),
          fun h => hnot (h ▸ List.mem_of_getLast? (hf k).2.2.1)⟩
    rcases hb.misses _ (b.paths.get_mem j) x hxm hxU hcol with hj | hj
    · obtain ⟨k, hk⟩ := (finRotate _).surjective j
      apply (noEnd k).2
      change x = first (b.paths.get (finRotate _ k)); rwa [hk]
    · exact (noEnd j).1 hj

/-- In fact the result is always the cycle alternative of `Piece`, with *exactly*
 the base and routed edges. Edge-disjointness from the base rules out a digon. -/
theorem result_cycle (hb : b.valid U col) (p : Fin (task b).req.length → List ℕ)
    (hf : ∀ i, ((task b).req.get i).Fits U col (p i)) (ha : (task b).apart p)
    (hd : ∀ i, Disjoint (pathEdges (p i)) (task b).base) :
    ∃ l : List ℕ, l.Nodup ∧ 3 ≤ l.length ∧ (task b).result p = cycEdges l := by
  let q := fun i => p (port b i)
  have fits (i) : (ask b i).Fits U col (q i) := by simpa only [get_port] using hf (port b i)
  choose r shape hr hi using fun i => interior (fits i) (ask_distinct hb i)
  have apart (i j) (hij : i ≠ j) (x) (hx : x ∈ r i) : x ∉ q j := by
    obtain ⟨hxq, hs, ht, _⟩ := hi i x hx
    have h := ha (port b i) (port b j) ((port b).injective.ne hij) x hxq
    rw [get_port] at h; exact h hs ht
  let l := (List.ofFn (fun i => b.paths.get i ++ r i)).flatten
  have he : (task b).result p = cycEdges l := (result_eq b p).trans
    (joined_edges b.paths.get r q (fun i => nonempty_of_two (hb.paths_ok _ (b.paths.get_mem i)).2.1) shape).symm
  refine ⟨l, routed_nodup hb q r fits hr hi apart, ?_, he⟩
  let i : Fin b.paths.length := ⟨0, List.length_pos_of_ne_nil hb.ne⟩
  have hbase : (task b).base.Nonempty := by
    obtain ⟨e, hmem⟩ := path_has_edge (hb.paths_ok _ (b.paths.get_mem i)).2.1
    exact ⟨e, Finset.mem_biUnion.mpr ⟨_, List.mem_toFinset.mpr (b.paths.get_mem i), hmem⟩⟩
  apply result_long he hbase (i := port b i) _ (hd _)
  change 2 ≤ (q i).length
  simp [shape]

theorem sound (hb : b.valid U col) : (task b).sound U col :=
  fun p hf ha hd => Or.inr (result_cycle hb p hf ha hd)

theorem req_spec {a : Ask} (ha : a ∈ (task b).req) : a.color = b.color ∧ a.avoid = ∅ := by
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
  exact ⟨rfl, rfl⟩

private lemma count_ofFn {α : Type*} {n : ℕ} (f : Fin n → α) (P : α → Prop) [DecidablePred P] :
    ((List.ofFn f).filter (fun a => decide (P a))).length = ∑ i, if P (f i) then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.filter_cons, Fin.sum_univ_succ]
    by_cases h : P (f 0) <;> simp [h, ih, Nat.add_comm]

/-- Count a hit at either end by charging the two adjacent path positions. The
second sum is just a reindexing of the first, since the successor is a permutation. -/
theorem load_le (b : Batch) (x : ℕ) : (task b).load x ≤ 2 * b.load x := by
  let w (i : Fin b.paths.length) := if first (b.paths.get i) = x ∨ last (b.paths.get i) = x then 1 else 0
  have hw : (∑ i, w i) = b.load x := by
    simpa only [List.ofFn_get, Batch.load, w] using
      (count_ofFn b.paths.get (fun p => first p = x ∨ last p = x)).symm
  calc
    (task b).load x = ∑ i, if (ask b i).src = x ∨ (ask b i).dst = x then 1 else 0 :=
      count_ofFn (ask b) (fun a => a.src = x ∨ a.dst = x)
    _ ≤ ∑ i, (w i + w (finRotate _ i)) := by
      apply Finset.sum_le_sum; intro i _
      dsimp only [w, ask]
      grind
    _ = 2 * b.load x := by rw [Finset.sum_add_distrib, Equiv.sum_comp (finRotate _) w, hw, two_mul]

theorem localPlan {B : Finset Batch} (hB : Batches B U col) : LocalPlan (B.image task) U col := by
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ht
    exact sound (hB.valid b hb)
  · intro t ht t' ht' hne
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp ht'
    exact hB.dj hb hb' (fun he => hne (congrArg task he))
  · intro t ht a ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    have ok := (hB.valid b hb).paths_ok
    exact ⟨(ok _ (b.paths.get_mem i)).2.2.2, (ok _ (b.paths.get_mem (finRotate _ i))).2.2.1⟩

end BatchTask

/-- Convert all batches at once. The witness is the image under `BatchTask.task`;
no injectivity assumption is needed for the cardinality or accounting bounds. -/
theorem batches_to_tasks {B : Finset Batch} {U : Finset ℕ} {col : ℕ → Fin 3} (hB : Batches B U col) :
    ∃ D : Finset Task, LocalPlan D U col ∧ bases D = batchEdges B ∧ D.card ≤ B.card ∧
      calls D ≤ batchCalls B ∧ (∀ x, load D x ≤ 2 * batchLoad B x) ∧
      (∀ t ∈ D, ∃ b ∈ B, t.req.length = b.paths.length) ∧
      (∀ t ∈ D, ∀ a ∈ t.req, a.avoid = ∅) ∧
      D.sup (fun t => t.req.toFinset.sup (fun a => a.avoid.card)) = 0 := by
  let D := B.image BatchTask.task
  have havoid (t : Task) (ht : t ∈ D) (a : Ask) (ha : a ∈ t.req) : a.avoid = ∅ := by
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp ht
    exact (BatchTask.req_spec ha).2
  refine ⟨D, BatchTask.localPlan hB, ?_, Finset.card_image_le, ?_, ?_, ?_, havoid, ?_⟩
  · simp only [D, bases, Finset.image_biUnion, BatchTask.base, batchEdges]
  · calc
      calls D ≤ ∑ b ∈ B, (BatchTask.task b).req.length :=
        Finset.sum_image_le_of_nonneg (s := B) (g := BatchTask.task) (f := fun t => t.req.length)
          (fun _ _ => Nat.zero_le _)
      _ = batchCalls B := by simp only [BatchTask.width, batchCalls]
  · intro x
    calc
      load D x ≤ ∑ b ∈ B, (BatchTask.task b).load x :=
        Finset.sum_image_le_of_nonneg (s := B) (g := BatchTask.task) (f := fun t => t.load x)
          (fun _ _ => Nat.zero_le _)
      _ ≤ ∑ b ∈ B, 2 * b.load x := Finset.sum_le_sum (fun b _ => BatchTask.load_le b x)
      _ = 2 * batchLoad B x := (Finset.mul_sum ..).symm
  · intro t ht
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ht
    exact ⟨b, hb, BatchTask.width b⟩
  · apply Finset.sup_eq_zero.mpr
    intro t ht; apply Finset.sup_eq_zero.mpr
    intro a ha; simp only [havoid t ht a (List.mem_toFinset.mp ha), Finset.card_empty]

end EG
