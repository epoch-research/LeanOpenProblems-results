import FormalConjecturesUtil

/-! A tunable small-separator/short-circumference lemma in finite graphs. -/

open SimpleGraph
namespace Erdos184.DFSClusters

set_option linter.unusedSectionVars false

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

/-- There is a walk all of whose vertices lie in the given set. -/
private def Inside (G : SimpleGraph V) (s : Finset V) (u v : V) : Prop :=
  ∃ w : G.Walk u v, ∀ z ∈ w.support, z ∈ s

private lemma Inside.left {s : Finset V} {x y : V} (h : Inside G s x y) : x ∈ s := by
  obtain ⟨p,hp⟩ := h
  exact hp _ p.start_mem_support

private lemma Inside.right {s : Finset V} {x y : V} (h : Inside G s x y) : y ∈ s := by
  obtain ⟨p,hp⟩ := h
  exact hp _ p.end_mem_support

private lemma Inside.rfl {s : Finset V} {x : V} (h : x ∈ s) : Inside G s x x :=
  ⟨.nil, by simpa using h⟩

private lemma Inside.symm {s : Finset V} {x y : V} (h : Inside G s x y) : Inside G s y x := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p.reverse, by simpa using hp⟩

private lemma Inside.trans {s : Finset V} {x y z : V} (h : Inside G s x y) (k : Inside G s y z) :
    Inside G s x z := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := k
  exact ⟨p.append q, fun a ha ↦ (Walk.mem_support_append_iff _ _).mp ha |>.elim (hp a) (hq a)⟩

private lemma Inside.path {s : Finset V} {x y : V} (h : Inside G s x y) :
    ∃ p : G.Walk x y, p.IsPath ∧ ∀ z ∈ p.support, z ∈ s := by
  obtain ⟨q,hq⟩ := h
  exact ⟨q.toPath, q.toPath.isPath, fun z hz ↦ hq z (q.support_toPath_subset_support hz)⟩

open scoped Classical in
private noncomputable def comp (G : SimpleGraph V) (s : Finset V) (x : V) : Finset V :=
  s.filter (Inside G s x)

private lemma mem_comp {s : Finset V} {x y : V} : y ∈ comp G s x ↔ Inside G s x y := by
  classical
  simp only [comp, Finset.mem_filter]
  exact and_iff_right_of_imp Inside.right

private lemma comp_subset {s : Finset V} {x : V} : comp G s x ⊆ s :=
  fun _ hy ↦ (mem_comp.mp hy).right

private lemma comp_self {s : Finset V} {x : V} (h : x ∈ s) : x ∈ comp G s x :=
  mem_comp.mpr (Inside.rfl h)

private lemma comp_closed {s : Finset V} {x y z : V} (h : y ∈ comp G s x) (hz : z ∈ s)
    (hyz : G.Adj y z) : z ∈ comp G s x := by
  rw [mem_comp] at h ⊢
  exact h.trans ⟨hyz.toWalk, by simpa [Adj.toWalk, h.right] using hz⟩

private lemma inside_comp {s : Finset V} {x y : V} (h : y ∈ comp G s x) :
    Inside G (comp G s x) x y := by
  obtain ⟨p,hp⟩ := mem_comp.mp h
  refine ⟨p, fun z hz ↦ mem_comp.mpr ⟨p.takeUntil z hz, fun a ha ↦ hp a ?_⟩⟩
  exact p.support_takeUntil_subset_support hz ha

private lemma comp_join {s : Finset V} {x y z : V} (hy : y ∈ comp G s x) (hz : z ∈ comp G s x) :
    Inside G (comp G s x) y z := (inside_comp hy).symm.trans (inside_comp hz)

open scoped Classical in
/-- Outside neighbors, restricted to an ambient finite vertex set that may shrink as bags are
peeled. -/
noncomputable def boundary (G : SimpleGraph V) (W S : Finset V) : Finset V :=
  W.filter (fun y ↦ y ∉ S ∧ ∃ z ∈ S, G.Adj y z)

@[simp] lemma mem_boundary {W S : Finset V} {y : V} :
    y ∈ boundary G W S ↔ y ∈ W ∧ y ∉ S ∧ ∃ z ∈ S, G.Adj y z := by
  classical
  simp [boundary]

private lemma boundary_comp_empty {W : Finset V} {x : V} : boundary G W (comp G W x) = ∅ := by
  ext z
  simp only [mem_boundary, Finset.notMem_empty, iff_false]
  rintro ⟨hz, hn, y, hy, hzy⟩
  exact hn (comp_closed hy hz hzy.symm)

/-- If x's component before erasing x contained every vertex in R then each component after
its erasure has a neighbor of x. -/
private lemma comp_adj_root {R : Finset V} {x y : V} (hy : y ∈ R.erase x)
    (hc : Inside G R x y) : ∃ z ∈ comp G (R.erase x) y, G.Adj x z := by
  obtain ⟨p,hp,hs⟩ := hc.path
  cases p with
  | nil => simp at hy
  | @cons _ z _ h p =>
    refine ⟨z, mem_comp.mpr (Inside.symm ⟨p, fun a ha ↦ Finset.mem_erase.mpr ⟨?_, ?_⟩⟩), h⟩
    · rintro rfl
      exact (Walk.cons_isPath_iff .. |>.mp hp).2 ha
    · exact hs _ (List.mem_cons_of_mem _ ha)

/-- With a simple stack path p based at x, any vertex on the stack attaching to the unexplored
component R lies among the first t+2 entries. Otherwise the path in R and the stack segment give
a simple cycle longer than t. -/
private lemma stack_contact {W R : Finset V} {t : ℕ} (hcirc : ∀ (a : V) (q : G.Walk a a),
    q.IsCycle → q.length ≤ t) {x r : V} (p : G.Walk x r) (hp : p.IsPath)
    (hr : ∀ z ∈ R, Inside G R x z) (hd : ∀ z ∈ p.support.tail, z ∉ R)
    {y : V} (hy : y ∈ p.support) (hh : y ∈ boundary G W R) :
    y ∈ p.support.take (t+2) := by
  rw [List.mem_take_iff_idxOf_lt hy, ← Walk.length_takeUntil _ hy]
  by_contra! hl
  obtain ⟨_,hny,z,hz,hyz⟩ := mem_boundary.mp hh
  obtain ⟨q,hq,hqs⟩ := (hr z hz).symm.path
  have hq' : (Walk.cons hyz q).IsPath := (Walk.cons_isPath_iff ..).mpr
    ⟨hq, fun hx ↦ hny (hqs _ hx)⟩
  let c := (p.takeUntil y hy).append (Walk.cons hyz q)
  have hprefix := p.support_takeUntil_prefix_support hy
  have hdis : (p.takeUntil y hy).support.tail.Disjoint (Walk.cons hyz q).support.tail := by
    intro a ha hb
    have ha' : a ∈ p.support := hprefix.subset (List.tail_subset _ ha)
    have hnx : x ∉ (p.takeUntil y hy).support.tail := by
      have hh := (hp.takeUntil hy).support_nodup
      rw [← Walk.cons_tail_support (p.takeUntil y hy)] at hh
      exact hh.notMem
    have hane : a ≠ x := fun he ↦ hnx (he ▸ ha)
    exact hd a ((p.mem_support_iff.mp ha').resolve_left hane) (hqs a hb)
  have hcy : c.IsCycle := (hp.takeUntil hy).isCycle_append hq' hdis (Or.inl (by omega))
  have := hcirc x c hcy
  simp [c] at this
  omega


/-- Group components below the desired size threshold without overshooting by a factor two. -/
private lemma group_small {A : Finset V} {L : ℕ} (hL : 0 < L) (hA : L ≤ A.card)
    (hsmall : ∀ x ∈ A, (comp G A x).card < L) :
    ∃ S ⊆ A, L ≤ S.card ∧ S.card ≤ 2 * L ∧
      ∀ y ∈ S, ∀ z ∈ A, G.Adj y z → z ∈ S := by
  let rec go (S : Finset V) (hS : S ⊆ A) (hb : S.card < L)
      (hc : ∀ y ∈ S, ∀ z ∈ A, G.Adj y z → z ∈ S) :
      ∃ S' ⊆ A, L ≤ S'.card ∧ S'.card ≤ 2 * L ∧
        ∀ y ∈ S', ∀ z ∈ A, G.Adj y z → z ∈ S' := by
    obtain ⟨x,hx,hxn⟩ := Finset.exists_mem_notMem_of_card_lt_card (hb.trans_le hA)
    let T := S ∪ comp G A x
    have hT : T ⊆ A := Finset.union_subset hS comp_subset
    have hTc : ∀ y ∈ T, ∀ z ∈ A, G.Adj y z → z ∈ T := by
      intro y hy z hz hyz
      cases Finset.mem_union.mp hy with
      | inl h => exact Finset.mem_union_left _ (hc _ h _ hz hyz)
      | inr h => exact Finset.mem_union_right _ (comp_closed h hz hyz)
    by_cases hLt : L ≤ T.card
    · have ha := Finset.card_union_le S (comp G A x)
      have hb := hsmall x hx
      exact ⟨T, hT, hLt, by dsimp [T]; omega, hTc⟩
    · have hST : S.card < T.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.subset_union_left, fun he ↦ hxn (he ▸ Finset.mem_union_right _ (comp_self hx))⟩)
      exact go T hT (Nat.lt_of_not_ge hLt) hTc
  termination_by A.card - S.card
  decreasing_by
    change A.card - T.card < A.card - S.card
    have hTA := Finset.card_le_card hT
    omega
  exact go ∅ (Finset.empty_subset _) (by simpa using hL) (by simp)

private lemma stack_card {x r : V} (p : G.Walk x r) (t : ℕ) :
    (p.support.take (t+2)).toFinset.card ≤ t+2 :=
  (List.toFinset_card_le _).trans <| (List.length_take_le _ _)

private lemma stack_root {x r : V} (p : G.Walk x r) (t : ℕ) : x ∈ p.support.take (t+2) := by
  rw [List.mem_take_iff_idxOf_lt p.start_mem_support, ← Walk.length_takeUntil _ p.start_mem_support]
  simp

private def Peel (G : SimpleGraph V) (W : Finset V) (L t : ℕ) :=
  ∃ S ⊆ W, L ≤ S.card ∧ S.card ≤ 2 * L ∧ (boundary G W S).card ≤ t+2

/-- Follow a depth-first search until all branches just beyond the head of the stack are small.
This formulation avoids having to construct a DFS forest. -/
private lemma dfs {W : Finset V} {L t : ℕ} (hL : 0 < L)
    (hcirc : ∀ (a : V) (q : G.Walk a a), q.IsCycle → q.length ≤ t)
    (R : Finset V) (hRW : R ⊆ W) (hb : L ≤ R.card)
    {x r : V} (p : G.Walk x r) (hp : p.IsPath) (hx : x ∈ R)
    (hr : ∀ z ∈ R, Inside G R x z) (hd : ∀ z ∈ p.support.tail, z ∉ R)
    (hn : ∀ z ∈ boundary G W R, z ∈ p.support) : Peel G W L t := by
  let A := R.erase x
  by_cases H : ∃ y ∈ A, L ≤ (comp G A y).card
  · obtain ⟨y,hy,hlarge⟩ := H
    obtain ⟨z,hz,hxz⟩ := comp_adj_root (G:=G) hy (hr y (Finset.mem_of_mem_erase hy))
    let T := comp G A y
    have hTR : T ⊆ R := comp_subset.trans <| Finset.erase_subset ..
    have hz' : z ∈ T := hz
    have hxr : x ∉ T := fun h ↦ Finset.notMem_erase _ _ (comp_subset h)
    have hzn : z ∉ p.support := by
      intro h
      rcases p.mem_support_iff.mp h with h | h
      · exact hxr (h ▸ hz')
      · exact hd z h (hTR hz')
    have hlt : T.card < R.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨hTR, fun he ↦ hxr (he ▸ hx)⟩)
    refine dfs hL hcirc T (hTR.trans hRW) hlarge (.cons hxz.symm p)
      ((Walk.cons_isPath_iff ..).mpr ⟨hp, hzn⟩) hz (fun a ha ↦ comp_join hz' ha) ?_ ?_
    · intro a ha haT
      change a ∈ p.support at ha
      rcases p.mem_support_iff.mp ha with h | h
      · exact hxr (h ▸ haT)
      · exact hd _ h (hTR haT)
    · intro a ha
      obtain ⟨haW,haT,b,hbT,hab⟩ := mem_boundary.mp ha
      apply List.mem_cons_of_mem
      by_cases har : a ∈ R
      · by_cases he : a = x
        · exact he ▸ p.start_mem_support
        · exact False.elim (haT (comp_closed hbT (Finset.mem_erase.mpr ⟨he, har⟩) hab.symm))
      · exact hn a (mem_boundary.mpr ⟨haW,har,b,hTR hbT,hab⟩)
  · have hbound : boundary G W R ⊆ (p.support.take (t+2)).toFinset := by
      intro z hz
      exact List.mem_toFinset.mpr (stack_contact hcirc p hp hr hd (hn z hz) hz)
    by_cases hs : R.card ≤ 2 * L
    · exact ⟨R,hRW,hb,hs,(Finset.card_le_card hbound).trans (stack_card p t)⟩
    have hA : L ≤ A.card := by simp [A,Finset.card_erase_of_mem hx]; omega
    have hsmall : ∀ z ∈ A, (comp G A z).card < L := by simpa only [not_exists,not_and,not_le] using H
    obtain ⟨S,hSA,hLS,hSL,hS⟩ := group_small hL hA hsmall
    have hSR : S ⊆ R := hSA.trans <| Finset.erase_subset ..
    refine ⟨S,hSR.trans hRW,hLS,hSL, (Finset.card_le_card ?_).trans (stack_card p t)⟩
    intro z hz
    obtain ⟨hzW,hzS,y,hyS,hzy⟩ := mem_boundary.mp hz
    by_cases hzr : z ∈ R
    · by_cases he : z = x
      · exact List.mem_toFinset.mpr (he ▸ stack_root p t)
      · exact False.elim (hzS (hS _ hyS _ (Finset.mem_erase.mpr ⟨he,hzr⟩) hzy.symm))
    · exact hbound (mem_boundary.mpr ⟨hzW,hzr,y,hSR hyS,hzy⟩)
termination_by R.card

/-- If a graph has no cycles longer than `t`, then any nonempty induced set of its vertices has
a nonempty peel of size at most `2 * L`; it incurs a vertex separator of size at most `t+2`,
and incurs any nonempty separator only if it peels at least `L` vertices. -/
theorem exists_small_peel {L t : ℕ} (hL : 0 < L)
    (hcirc : ∀ (a : V) (q : G.Walk a a), q.IsCycle → q.length ≤ t)
    (W : Finset V) (hn : W.Nonempty) :
    ∃ S ⊆ W, S.Nonempty ∧ S.card ≤ 2 * L ∧ (boundary G W S).card ≤ t+2 ∧
      (L ≤ S.card ∨ boundary G W S = ∅) := by
  obtain ⟨x,hx⟩ := hn
  let R := comp G W x
  have hxr : x ∈ R := comp_self hx
  by_cases hb : L ≤ R.card
  · obtain ⟨S,hSW,hb',hS,hS'⟩ := dfs hL hcirc R comp_subset hb (.nil : G.Walk x x) .nil hxr
        (fun z hz ↦ inside_comp hz) (by simp) (by simp [R,boundary_comp_empty])
    exact ⟨S,hSW,Finset.card_pos.mp (hL.trans_le hb'),hS,hS',Or.inl hb'⟩
  · have he : boundary G W R = ∅ := boundary_comp_empty
    exact ⟨R,comp_subset,⟨x,hxr⟩,by omega,by simp [he],Or.inr he⟩


private lemma inter_card_split (A W S : Finset V) (hS : S ⊆ W) :
    ((W \ S) ∩ A).card + (S ∩ A).card = (W ∩ A).card := by
  have he : (W \ S) ∩ A = (W ∩ A) \ (S ∩ A) := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_sdiff]
    tauto
  rw [he,Finset.card_sdiff_add_card_eq_card]
  exact Finset.inter_subset_inter_right hS

/-- A finite graph of circumference at most `t` has an edge cover by pieces on at most
`2*L+t+2` vertices each. The number of duplicated vertices is at most `(t+2)*n/L`, even counting
multiplicities. The weighted form for arbitrary sets `A` can keep track of one side of a
bipartition. -/
theorem exists_cluster_cover {L t : ℕ} (hL : 0 < L)
    (hcirc : ∀ (a : V) (q : G.Walk a a), q.IsCycle → q.length ≤ t) (W : Finset V) :
    ∃ B : List (Finset V),
      (∀ s ∈ B, s ⊆ W ∧ s.card ≤ 2 * L + t + 2) ∧
      (∀ x ∈ W, ∀ y ∈ W, G.Adj x y → ∃ s ∈ B, x ∈ s ∧ y ∈ s) ∧
      ∀ A : Finset V, (B.map (fun s ↦ (s ∩ A).card)).sum * L ≤
        (W ∩ A).card * L + W.card * (t+2) := by
  by_cases hW : W.Nonempty
  · obtain ⟨S,hSW,hSn,hSc,hNc,hpay⟩ := exists_small_peel hL hcirc W hW
    let R := W \ S
    have hRW : R ⊆ W := Finset.sdiff_subset
    have hcard : R.card + S.card = W.card := Finset.card_sdiff_add_card_eq_card hSW
    have hlt : R.card < W.card := by have hpos := Finset.card_pos.mpr hSn; omega
    obtain ⟨B,hB,hE,hA⟩ := exists_cluster_cover hL hcirc R
    let N := boundary G W S
    let P := S ∪ N
    have hPW : P ⊆ W := Finset.union_subset hSW (fun _ hy ↦ (mem_boundary.mp hy).1)
    have hPc : P.card ≤ 2 * L + t + 2 := by
      have := Finset.card_union_le S N
      change N.card ≤ _ at hNc
      dsimp [P]
      omega
    refine ⟨P :: B, ?_, ?_, ?_⟩
    · intro s hs
      rcases List.mem_cons.mp hs with rfl | hs
      · exact ⟨hPW,hPc⟩
      · exact ⟨(hB s hs).1.trans hRW,(hB s hs).2⟩
    · intro x hx y hy hxy
      by_cases hxs : x ∈ S
      · refine ⟨P, List.mem_cons_self, Finset.mem_union_left _ hxs,?_⟩
        by_cases hys : y ∈ S
        · exact Finset.mem_union_left _ hys
        · exact Finset.mem_union_right _ (mem_boundary.mpr ⟨hy,hys,x,hxs,hxy.symm⟩)
      · by_cases hys : y ∈ S
        · exact ⟨P, List.mem_cons_self, Finset.mem_union_right _
            (mem_boundary.mpr ⟨hx,hxs,y,hys,hxy⟩), Finset.mem_union_left _ hys⟩
        · obtain ⟨s,hs,hz⟩ := hE x (Finset.mem_sdiff.mpr ⟨hx,hxs⟩) y
            (Finset.mem_sdiff.mpr ⟨hy,hys⟩) hxy
          exact ⟨s,List.mem_cons_of_mem P hs,hz⟩
    · intro A
      have hpay' : N.card * L ≤ S.card * (t+2) := by
        cases hpay with
        | inl h => exact (Nat.mul_le_mul_right L hNc).trans (by nlinarith)
        | inr h => simp [N,h]
      have hPa : (P ∩ A).card ≤ (S ∩ A).card + N.card := by
        have hi : P ∩ A ⊆ (S ∩ A) ∪ N := by
          intro x hx
          obtain ⟨hu, ha⟩ := Finset.mem_inter.mp hx
          exact (Finset.mem_union.mp hu).elim (fun h ↦ Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨h,ha⟩))
            (Finset.mem_union_right _)
        exact (Finset.card_le_card hi).trans (Finset.card_union_le _ _)
      have hs := inter_card_split A W S hSW
      change (R ∩ A).card + _ = _ at hs
      simp only [List.map_cons,List.sum_cons,Nat.add_mul]
      calc
        _ ≤ ((S ∩ A).card + N.card) * L + ((R ∩ A).card * L + R.card * (t+2)) :=
          Nat.add_le_add (Nat.mul_le_mul_right L hPa) (hA A)
        _ ≤ ((R ∩ A).card + (S ∩ A).card) * L + (R.card + S.card) * (t+2) := by
          rw [Nat.add_mul,Nat.add_mul,Nat.add_mul]; omega
        _ = _ := by rw [hcard, hs]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hW]
    exact ⟨[],by simp⟩
termination_by W.card

end Erdos184.DFSClusters
