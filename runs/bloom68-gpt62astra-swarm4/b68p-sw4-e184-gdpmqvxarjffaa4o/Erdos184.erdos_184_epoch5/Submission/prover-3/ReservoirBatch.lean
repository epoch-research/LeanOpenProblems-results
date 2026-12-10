import Submission.ReservoirTypes

/-!
# Routing a finite batch of paired requests

The occupied edges of the processed requests form the forbidden set for the next
oracle call. Its size is controlled by the lengths of the links, and its load at
any vertex outside the reserve is controlled by the number of requests having
that vertex as an endpoint. Only the second link of a pair has to avoid the
internal vertices of the first.
-/

open SimpleGraph

namespace Erdos184.Highmin

variable {V : Type*} {G : SimpleGraph V} {U : Finset V} {k : ℕ}

private theorem link_edges_card_le {x y : V} (p : Link G U x y) :
    p.edges.card ≤ p.walk.length := by
  classical
  exact p.walk.edges.toFinset_card_le.trans_eq p.walk.length_edges

private theorem link_inner_card_le {x y : V} (p : Link G U x y) :
    p.inner.card ≤ p.walk.length + 1 := by
  classical
  exact (Finset.card_le_card Finset.sdiff_subset).trans
    (p.walk.support.toFinset_card_le.trans_eq p.walk.length_support)

open scoped Classical in
private theorem load_union_le (A B : Finset (Sym2 V)) (v : V) :
    edgeLoad (A ∪ B) v ≤ edgeLoad A v + edgeLoad B v := by
  simp only [edgeLoad, Finset.filter_union]
  exact Finset.card_union_le _ _

private theorem load_le_one_of_unique_neighbor {E : Finset (Sym2 V)} {v : V} (w : V)
    (h : ∀ z, s(v, z) ∈ E → z = w) : edgeLoad E v ≤ 1 := by
  classical
  refine (Finset.card_le_card (t := {s(v, w)}) ?_).trans_eq (Finset.card_singleton _)
  intro d hd
  obtain ⟨hdE, hvd⟩ := Finset.mem_filter.mp hd
  obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.mp hvd
  rw [h z hdE]
  exact Finset.mem_singleton_self _

open scoped Classical in
/-- Outside the reserve only the two endpoints can carry load. At either endpoint
there is at most one incident edge, by simplicity of the path. -/
private theorem link_load_le {x y v : V} (p : Link G U x y) (hv : v ∉ U) :
    edgeLoad p.edges v ≤ if v = x ∨ v = y then 1 else 0 := by
  split_ifs with he
  · rcases he with rfl | rfl
    · exact load_le_one_of_unique_neighbor p.walk.snd fun _ hz =>
        p.path.eq_snd_of_mem_edges (List.mem_toFinset.mp hz)
    · exact load_le_one_of_unique_neighbor p.walk.penultimate fun _ hz =>
        p.path.eq_penultimate_of_mem_edges (List.mem_toFinset.mp hz)
  · rw [edgeLoad, Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro d hd hvd
    have h := p.body v (Walk.mem_support_of_mem_edges (List.mem_toFinset.mp hd) hvd)
    exact h.elim (fun hx => he (Or.inl hx)) (fun h' => h'.elim (fun hy => he (Or.inr hy)) hv)

open scoped Classical in
/-- `F` is the edge set occupied by one successfully routed request. -/
private def Realized (G : SimpleGraph V) (U : Finset V) (k : ℕ) (x y z w : V)
    (F : Finset (Sym2 V)) : Prop :=
  ∃ (p : Link G U x y) (q : Link G U z w),
    p.walk.length ≤ 2 * k ^ 9 ∧ q.walk.length ≤ 2 * k ^ 9 ∧
    Disjoint p.edges q.edges ∧ Disjoint p.inner q.inner ∧ F = p.edges ∪ q.edges

private theorem realized_card_le {x y z w : V} {F : Finset (Sym2 V)}
    (h : Realized G U k x y z w F) : F.card ≤ 4 * k ^ 9 := by
  classical
  obtain ⟨p, q, hp, hq, _, _, rfl⟩ := h
  have hp' := (link_edges_card_le p).trans hp
  have hq' := (link_edges_card_le q).trans hq
  exact (Finset.card_union_le _ _).trans (by omega)

open scoped Classical in
private theorem realized_load_le {x y z w v : V} {F : Finset (Sym2 V)}
    (h : Realized G U k x y z w F) (hv : v ∉ U) :
    edgeLoad F v ≤ if v = x ∨ v = y ∨ v = z ∨ v = w then 2 else 0 := by
  obtain ⟨p, q, _, _, _, _, rfl⟩ := h
  refine (load_union_le _ _ v).trans
    ((Nat.add_le_add (link_load_le p hv) (link_load_le q hv)).trans ?_)
  by_cases he : v = x ∨ v = y ∨ v = z ∨ v = w
  · rw [if_pos he]; split_ifs <;> decide
  · simp only [not_or] at he
    simp [he.1, he.2.1, he.2.2.1, he.2.2.2]

open scoped Classical in
/-- To bound the load of the union, sum only over requests incident to `v`. -/
private theorem load_biUnion_le {α : Type*} [Fintype α] (s : Finset α)
    (F : α → Finset (Sym2 V)) (v : V) (incident : α → Prop) [DecidablePred incident]
    (hF : ∀ j ∈ s, edgeLoad (F j) v ≤ if incident j then 2 else 0) :
    edgeLoad (s.biUnion F) v ≤ (Finset.univ.filter incident).card * 2 := by
  calc
    edgeLoad (s.biUnion F) v ≤ ∑ j ∈ s, edgeLoad (F j) v := by
      simp only [edgeLoad, Finset.filter_biUnion]
      exact Finset.card_biUnion_le
    _ ≤ ∑ j ∈ s, (if incident j then 2 else 0) := Finset.sum_le_sum hF
    _ = (s.filter incident).card * 2 := by rw [← Finset.sum_filter]; simp
    _ ≤ _ := Nat.mul_le_mul_right 2 <| Finset.card_le_card (Finset.filter_subset_filter _ s.subset_univ)

variable {Cs : Finset (Finset V)} [Fintype V]

/-- Make a pair of links. The size budget reserves space to forbid the first
link's edges as well as `E` when the oracle is called a second time. -/
private theorem fresh_pair (fresh : FreshOracle G Cs U k) {x y z w : V}
    (hout : x ∉ U ∧ y ∉ U ∧ z ∉ U ∧ w ∉ U)
    (hcover : (∃ C ∈ Cs, x ∈ C ∧ y ∈ C) ∧ (∃ D ∈ Cs, z ∈ D ∧ w ∈ D))
    (E : Finset (Sym2 V)) (hE : E.card + 2 * k ^ 9 ≤ 128 * Fintype.card V * k ^ 9)
    (hL : ∀ v ∉ U, edgeLoad E v ≤ 64) (hk : 65 < k ^ 80) :
    ∃ T, Realized G U k x y z w T ∧ Disjoint T E := by
  classical
  obtain ⟨hx, hy, hz, hw⟩ := hout
  obtain ⟨⟨C, hC, hxC, hyC⟩, D, hD, hzD, hwD⟩ := hcover
  have hload {v : V} (hv : v ∉ U) : edgeLoad E v < k ^ 80 :=
    (hL v hv).trans_lt (by omega)
  obtain ⟨p, hpl, hpE, _⟩ := fresh C hC x y hxC hyC hx hy E ∅
    (by omega) (by simp) (hload hx) (hload hy)
  have hcard : (p.edges ∪ E).card ≤ 128 * Fintype.card V * k ^ 9 := by
    have := (link_edges_card_le p).trans hpl
    exact (Finset.card_union_le _ _).trans (by omega)
  have hload' {v : V} (hv : v ∉ U) : edgeLoad (p.edges ∪ E) v < k ^ 80 := by
    have hpv : edgeLoad p.edges v ≤ 1 := (link_load_le p hv).trans (by split <;> decide)
    have := hL v hv
    exact (load_union_le _ _ v).trans_lt (by omega)
  obtain ⟨q, hql, hqE, hqp⟩ := fresh D hD z w hzD hwD hz hw (p.edges ∪ E) p.inner hcard
    ((link_inner_card_le p).trans (by omega)) (hload' hz) (hload' hw)
  obtain ⟨hqP, hqOld⟩ := Finset.disjoint_union_right.mp hqE
  exact ⟨p.edges ∪ q.edges, ⟨p, q, hpl, hql, hqP.symm, hqp.symm, rfl⟩,
    Finset.disjoint_union_left.mpr ⟨hpE, hqOld⟩⟩

open scoped Classical in
/-- Greedily select disjoint edge sets. Only the sets already selected on `s`
need to be realized, so the induction needs no default connector. -/
private theorem select_disjoint {ι ε : Type*} [Fintype ι] [DecidableEq ε]
    (ok : ι → Finset ε → Prop)
    (step : ∀ (s : Finset ι) (i : ι), i ∉ s → ∀ F : ι → Finset ε,
      (∀ j ∈ s, ok j (F j)) → ∃ T, ok i T ∧ Disjoint T (s.biUnion F)) :
    ∃ F : ι → Finset ε, (∀ i, ok i (F i)) ∧ ∀ i j, i ≠ j → Disjoint (F i) (F j) := by
  have build (s : Finset ι) : ∃ F : ι → Finset ε, (∀ i ∈ s, ok i (F i)) ∧
      (s : Set ι).PairwiseDisjoint F := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => ∅, by simp, by simp⟩
    | insert i s hi ih =>
      obtain ⟨F, hF, hd⟩ := ih
      obtain ⟨T, hT, hdis⟩ := step s i hi F hF
      let F' : ι → Finset ε := Function.update F i T
      have hnew : F' i = T := Function.update_self ..
      have hold {j : ι} (hj : j ∈ s) : F' j = F j :=
        Function.update_of_ne (fun e : j = i => hi (e ▸ hj)) T F
      refine ⟨F', ?_, ?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · rwa [hnew]
        · rw [hold hj]; exact hF j hj
      · rw [Finset.coe_insert, Set.pairwiseDisjoint_insert_of_notMem (Finset.mem_coe.not.2 hi)]
        refine ⟨hd.mono_on (fun _ hj => (hold hj).le), ?_⟩
        intro j hj
        rw [hnew, hold hj]
        exact (Finset.disjoint_biUnion_right ..).mp hdis j hj
  obtain ⟨F, hF, hd⟩ := build Finset.univ
  exact ⟨F, fun i => hF i (Finset.mem_univ _),
    fun _ _ hij => hd (Finset.mem_univ _) (Finset.mem_univ _) hij⟩

open scoped Classical in
/-- Simultaneously route two links per request. All links are edge-disjoint;
within each request their internal vertices are disjoint as well. -/
theorem FreshOracle.batch {α : Type*} [Fintype α] (fresh : FreshOracle G Cs U k)
    (hk : 10 ^ 7 ≤ k) (a b e f : α → V) (hm : Fintype.card α ≤ 32 * Fintype.card V)
    (hinc : ∀ v : V,
      (Finset.univ.filter fun i => v = a i ∨ v = b i ∨ v = e i ∨ v = f i).card ≤ 32)
    (hout : ∀ i, a i ∉ U ∧ b i ∉ U ∧ e i ∉ U ∧ f i ∉ U)
    (hcover : ∀ i, (∃ C ∈ Cs, a i ∈ C ∧ b i ∈ C) ∧ (∃ D ∈ Cs, e i ∈ D ∧ f i ∈ D)) :
    ∃ (P : ∀ i, Link G U (a i) (b i)) (Q : ∀ i, Link G U (e i) (f i)),
      (∀ i, Disjoint (P i).edges (Q i).edges) ∧ (∀ i, Disjoint (P i).inner (Q i).inner) ∧
      ∀ i j, i ≠ j → Disjoint ((P i).edges ∪ (Q i).edges) ((P j).edges ∪ (Q j).edges) := by
  let ok (i : α) := Realized G U k (a i) (b i) (e i) (f i)
  have extend (s : Finset α) (i : α) (hi : i ∉ s) (F : α → Finset (Sym2 V))
      (hF : ∀ j ∈ s, ok j (F j)) : ∃ T, ok i T ∧ Disjoint T (s.biUnion F) := by
    have hcard : (s.biUnion F).card ≤ s.card * (4 * k ^ 9) :=
      Finset.card_biUnion_le_card_mul s F _ fun j hj => realized_card_le (hF j hj)
    -- Count the current request too, reserving room for the second oracle call.
    have hstep : s.card + 1 ≤ 32 * Fintype.card V := by
      simpa only [Finset.card_insert_of_notMem hi] using (Finset.card_le_univ (insert i s)).trans hm
    apply fresh_pair fresh (hout i) (hcover i)
    · calc
        (s.biUnion F).card + 2 * k ^ 9 ≤ (s.card + 1) * (4 * k ^ 9) := by
          rw [Nat.add_mul, one_mul]; omega
        _ ≤ (32 * Fintype.card V) * (4 * k ^ 9) := Nat.mul_le_mul_right _ hstep
        _ = 128 * Fintype.card V * k ^ 9 := by ring
    · intro v hv
      exact (load_biUnion_le s F v (fun j => v = a j ∨ v = b j ∨ v = e j ∨ v = f j)
        fun j hj => realized_load_le (hF j hj) hv).trans
        (Nat.mul_le_mul_right 2 (hinc v))
    · exact (show 65 < k by omega).trans_le (Nat.le_pow (by decide))
  obtain ⟨F, hF, hd⟩ := select_disjoint ok extend
  simp only [ok, Realized] at hF
  choose P Q _ _ hpq hinner hEdges using hF
  refine ⟨P, Q, hpq, hinner, fun i j hij => ?_⟩
  rw [← hEdges i, ← hEdges j]
  exact hd i j hij

end Erdos184.Highmin
