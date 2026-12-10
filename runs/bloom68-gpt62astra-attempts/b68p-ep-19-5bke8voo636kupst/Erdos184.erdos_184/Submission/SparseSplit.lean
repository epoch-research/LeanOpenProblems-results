import Submission.Graph

/-! # Splitting graphs of bounded circumference

A search region is attached to a simple stack path: every vertex of the region can
reach the top inside the region, and no edge leaves the region except to the stack.
An edge going too far back on the stack closes a long simple cycle. We find a block
with small boundary by descending to a smaller search region; no spanning forest
or connectivity assumption on the input graph is needed.
-/

namespace EG
namespace SparseSplit

private abbrev Adj (E : Edges) (x y : ℕ) := s(x,y) ∈ E

private theorem adj_symm {E : Edges} {x y : ℕ} (h : Adj E x y) : Adj E y x := by
  rwa [Adj, Sym2.eq_swap]

/-- The internal vertices `q` stay in `A`. The whole list, including the stack,
is a simple path, with the most recently pushed stack vertex first. -/
private def Route (E : Edges) (A : Vert) (p : List ℕ) (x : ℕ) : Prop :=
  ∃ q : List ℕ, (∀ y ∈ q, y ∈ A) ∧
    (x :: (q ++ p)).Nodup ∧ (x :: (q ++ p)).IsChain (Adj E)

private def Attached (E : Edges) (A : Vert) (p : List ℕ) : Prop :=
  ∀ x ∈ A, Route E A p x

private def ClosedTo (E : Edges) (A : Vert) (p : List ℕ) : Prop :=
  ∀ x ∈ A, ∀ y, Adj E x y → y ∈ A ∨ y ∈ p

private def Short (E : Edges) (t : ℕ) : Prop :=
  ∀ l : List ℕ, l.Nodup → 3 ≤ l.length → cycE l ⊆ E → l.length ≤ t

private theorem steps_mem {E : Edges} {u : ℕ} {q : List ℕ}
    (hc : (u :: q).IsChain (Adj E)) : ∀ e ∈ steps u q, e ∈ E := by
  induction q generalizing u with
  | nil => simp [steps]
  | cons v q ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact hc.rel
    · exact ih hc.tail _ he

/-- If `y` is on the stack and touches `x`, it occurs among the first `t`
stack vertices. Otherwise the route from `x` followed by the stack up to `y`
can be closed by `yx`. In particular the case of a single tree edge is harmless. -/
private theorem backedge_near {E : Edges} {t x y : ℕ} {q p : List ℕ}
    (ht : 1 ≤ t) (hshort : Short E t) (hn : (x :: (q ++ p)).Nodup)
    (hc : (x :: (q ++ p)).IsChain (Adj E)) (hy : y ∈ p) (he : Adj E x y) :
    y ∈ p.take t := by
  obtain ⟨a, b, rfl⟩ := List.mem_iff_append.mp hy
  have hlt : a.length < t := by
    by_contra! hge
    let k := q ++ a
    have hN : ((x :: (k ++ [y])) ++ b).Nodup := by simpa [k] using hn
    have hC : (x :: (k ++ y :: b)).IsChain (Adj E) := by simpa [k] using hc
    have hcycle : cycE (x :: (k ++ [y])) ⊆ E := by
      intro e hm
      have hclose : (x :: ((k ++ [y]) ++ [x])).IsChain (Adj E) := by
        rw [List.append_assoc]
        apply List.isChain_cons_split.mpr
        exact ⟨(List.isChain_cons_split.mp hC).1, by simpa using adj_symm he⟩
      exact steps_mem hclose _ (List.mem_toFinset.mp hm)
    have hlen : (x :: (k ++ [y])).length = q.length + a.length + 2 := by simp [k]; omega
    have hbound := hshort _ (List.nodup_append.mp hN).1 (by omega) hcycle
    omega
  rw [List.take_append, List.take_of_length_le (by omega : a.length ≤ t)]
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t - a.length ≠ 0)
  simp [hn]

private theorem tip_of_route {E : Edges} {A : Vert} {p q : List ℕ} {x : ℕ}
    (hx : x ∈ A) (hq : ∀ y ∈ q, y ∈ A) (hn : (x :: (q ++ p)).Nodup)
    (hc : (x :: (q ++ p)).IsChain (Adj E)) :
    ∃ a ∈ A, (a :: p).Nodup ∧ (a :: p).IsChain (Adj E) := by
  induction q generalizing x with
  | nil => exact ⟨x, hx, hn, hc⟩
  | cons y q ih => exact ih (hq y (by simp)) (fun z hz => hq z (by simp [hz])) hn.tail hc.tail

private theorem route_stays {E : Edges} {A B : Vert} {p q : List ℕ} {x : ℕ}
    (hcut : ∀ x ∈ B, ∀ y ∈ A, Adj E x y → y ∈ B) (hx : x ∈ B)
    (hq : ∀ y ∈ q, y ∈ A) (hc : (x :: (q ++ p)).IsChain (Adj E)) : ∀ y ∈ q, y ∈ B := by
  induction q generalizing x with
  | nil => simp
  | cons z q ih =>
    have hz := hcut x hx z (hq z (by simp)) hc.rel
    exact List.forall_mem_cons.mpr ⟨hz, ih hz (fun w hw => hq w (by simp [hw])) hc.tail⟩

private theorem attached_restrict {E : Edges} {A B : Vert} {p : List ℕ}
    (hA : Attached E A p) (hB : B ⊆ A) (hcut : ∀ x ∈ B, ∀ y ∈ A, Adj E x y → y ∈ B) :
    Attached E B p := by
  intro x hx
  obtain ⟨q, hq, hn, hc⟩ := hA x (hB hx)
  exact ⟨q, route_stays hcut hx hq hc, hn, hc⟩

private theorem Route.mono {E : Edges} {A B : Vert} {p : List ℕ} {x : ℕ}
    (h : Route E A p x) (hAB : A ⊆ B) : Route E B p x := by
  obtain ⟨q, hq, hn, hc⟩ := h
  exact ⟨q, fun v hv => hAB (hq v hv), hn, hc⟩

private theorem Route.off_stack {E : Edges} {A : Vert} {p : List ℕ} {x : ℕ}
    (h : Route E A p x) : x ∉ p := by
  obtain ⟨q, _, hn, _⟩ := h
  exact fun hx => (List.nodup_cons.mp hn).1 (List.mem_append_right _ hx)

/-- Grow the branch at `a` maximally inside `A`. If an edge could leave the
branch inside `A`, prepending that edge to a route would enlarge the branch. -/
private theorem rooted_branch {E : Edges} {A : Vert} {a : ℕ} {p : List ℕ}
    (hA : Attached E A p) (hn : (a :: p).Nodup) (hc : (a :: p).IsChain (Adj E)) :
    ∃ D ⊆ A.erase a, Attached E D (a :: p) ∧
      ∀ x ∈ insert a D, ∀ y ∈ A, Adj E x y → y ∈ insert a D := by
  classical
  let family := (A.erase a).powerset.filter (fun D => Attached E D (a :: p))
  have mem_family (D : Vert) : D ∈ family ↔ D ⊆ A.erase a ∧ Attached E D (a :: p) := by
    simp [family]
  have hne : family.Nonempty := ⟨∅, (mem_family ∅).mpr ⟨Finset.empty_subset _, by simp [Attached]⟩⟩
  obtain ⟨D, hD, hmax⟩ := family.exists_max_image Finset.card hne
  obtain ⟨hsub, hroute⟩ := (mem_family D).mp hD
  refine ⟨D, hsub, hroute, ?_⟩
  intro x hx y hy hxy
  by_contra hout
  obtain ⟨hya, hyD⟩ : y ≠ a ∧ y ∉ D := by simpa using hout
  have hyp : y ∉ a :: p := by
    simp only [List.mem_cons, not_or]
    exact ⟨hya, (hA y hy).off_stack⟩
  have hnew : Route E D (a :: p) y := by
    rcases Finset.mem_insert.mp hx with rfl | hxD
    · exact ⟨[], by simp, List.nodup_cons.mpr ⟨hyp, hn⟩, hc.cons_cons (adj_symm hxy)⟩
    · obtain ⟨q, hq, hnx, hcx⟩ := hroute x hxD
      have hfresh : y ∉ x :: (q ++ a :: p) := by
        intro hm
        rcases List.mem_cons.mp hm with rfl | hm
        · exact hyD hxD
        · exact (List.mem_append.mp hm).elim (fun h => hyD (hq _ h)) hyp
      exact ⟨x :: q, List.forall_mem_cons.mpr ⟨hxD, hq⟩, List.nodup_cons.mpr ⟨hfresh, hnx⟩,
        hcx.cons_cons (adj_symm hxy)⟩
  have hlarge : insert y D ∈ family := by
    refine (mem_family _).mpr ⟨Finset.insert_subset (Finset.mem_erase.mpr ⟨hya, hy⟩) hsub, ?_⟩
    intro z hz
    apply Route.mono _ (Finset.subset_insert ..)
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hnew
    · exact hroute z hz
  have hle := hmax _ hlarge
  rw [Finset.card_insert_of_notMem hyD] at hle
  omega

private def HasBlock (S : Vert) (E : Edges) (L t : ℕ) : Prop :=
  ∃ U B : Vert, U ⊆ S ∧ B ⊆ S ∧ Disjoint U B ∧
    L ≤ U.card ∧ U.card < 2 * L ∧ B.card ≤ t ∧
    ∀ x ∈ U, ∀ y, s(x,y) ∈ E → y ∈ U ∪ B

/-- Descend through closed regions. A branch with at least `L` vertices after
pushing `a` is large enough for descent. In the other case its vertices together
with `a` number at most `L`, so deleting them leaves another large region on the
*same* stack. This plays the role of grouping small sibling subtrees in DFS. -/
private theorem block_of_region {S A : Vert} {E : Edges} {L t : ℕ}
    (hL : 1 ≤ L) (ht : 1 ≤ t) (hshort : Short E t) (p : List ℕ)
    (hAS : A ⊆ S) (hpS : ∀ v ∈ p, v ∈ S) (hs : L ≤ A.card)
    (hA : Attached E A p) (hcl : ClosedTo E A p) : HasBlock S E L t := by
  classical
  induction A using Finset.strongInduction generalizing p with | H A ih => _
  by_cases hsmall : A.card < 2 * L
  · let B := (p.take t).toFinset
    have hBp {v : ℕ} (hv : v ∈ B) : v ∈ p := List.mem_of_mem_take (List.mem_toFinset.mp hv)
    refine ⟨A, B, hAS, fun _ hv => hpS _ (hBp hv),
      Finset.disjoint_left.mpr (fun _ hx hB => (hA _ hx).off_stack (hBp hB)), hs, hsmall,
      ((p.take t).toFinset_card_le).trans (List.length_take_le ..), ?_⟩
    intro x hx y hxy
    apply Finset.mem_union.mpr
    rcases hcl x hx _ hxy with hy | hy
    · exact Or.inl hy
    · obtain ⟨q, _, hn, hc⟩ := hA x hx
      exact Or.inr (List.mem_toFinset.mpr (backedge_near ht hshort hn hc hy hxy))
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
  obtain ⟨q, hq, hn, hc⟩ := hA x hx
  obtain ⟨a, ha, hna, hca⟩ := tip_of_route hx hq hn hc
  obtain ⟨D, hD, hAtt, hcut⟩ := rooted_branch hA hna hca
  have hDA : D ⊆ A := hD.trans (Finset.erase_subset ..)
  by_cases hbig : L ≤ D.card
  · have hlt := Finset.ssubset_iff_exists_subset_erase.mpr ⟨a, ha, hD⟩
    refine ih D hlt (a :: p) (hDA.trans hAS) (List.forall_mem_cons.mpr ⟨hAS ha, hpS⟩) hbig hAtt ?_
    intro v hv w hvw
    rcases hcl v (hDA hv) w hvw with hw | hw
    · rcases Finset.mem_insert.mp (hcut v (Finset.mem_insert_of_mem hv) w hw hvw) with rfl | hwD
      · exact Or.inr (List.mem_cons_self ..)
      · exact Or.inl hwD
    · exact Or.inr (List.mem_cons_of_mem _ hw)
  · let R := A \ insert a D
    have hR : R ⊆ A := Finset.sdiff_subset
    have hcutR : ∀ v ∈ R, ∀ w ∈ A, Adj E v w → w ∈ R := by
      intro v hv w hw hvw
      exact Finset.mem_sdiff.mpr ⟨hw, fun h => (Finset.mem_sdiff.mp hv).2
        (hcut w h v (hR hv) (adj_symm hvw))⟩
    have hlt : R ⊂ A := (Finset.ssubset_iff_of_subset hR).mpr ⟨a, ha, by simp [R]⟩
    have hsum : R.card + (insert a D).card = A.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.insert_subset ha hDA)
    have hcD := Finset.card_insert_le a D
    refine ih R hlt p (hR.trans hAS) hpS (by omega) (attached_restrict hA hR hcutR) ?_
    intro v hv w hvw
    exact (hcl v (hR hv) w hvw).imp (fun hw => hcutR v hv w hw hvw) id

end SparseSplit

/-- A removable block of between `L` and `2L-1` vertices, with at most `t`
external neighbours, in a graph with no simple cycle longer than `t`. -/
theorem sparse_block {S : Vert} {E : Edges} {L t : ℕ} (hOn : On S E)
    (hL : 1 ≤ L) (ht : 1 ≤ t) (hsize : L ≤ S.card)
    (hshort : ∀ l : List ℕ, l.Nodup → 3 ≤ l.length → cycE l ⊆ E → l.length ≤ t) :
    ∃ U B : Vert, U ⊆ S ∧ B ⊆ S ∧ Disjoint U B ∧
      L ≤ U.card ∧ U.card < 2 * L ∧ B.card ≤ t ∧
      ∀ x ∈ U, ∀ y, s(x,y) ∈ E → y ∈ U ∪ B := by
  apply SparseSplit.block_of_region hL ht hshort [] (Finset.Subset.refl S) (by simp) hsize
  · intro x _
    exact ⟨[], by simp, by simp, List.isChain_singleton _⟩
  · intro x _ y he
    exact Or.inl ((hOn _ he).2 _ (Sym2.mem_mk_right ..))

namespace SparseSplit

/-- The edges not wholly in the remainder all touch the block and therefore
have both ends in `U ∪ B`. -/
private theorem on_removed {S U B : Vert} {E : Edges} (hOn : On S E)
    (hnb : ∀ x ∈ U, ∀ y, s(x,y) ∈ E → y ∈ U ∪ B) :
    On (U ∪ B) (E \ inside E (S \ U)) := by
  classical
  intro e
  induction e using Sym2.ind with | h x y => _
  intro he
  obtain ⟨hxy, hout⟩ := Finset.mem_sdiff.mp he
  have hS := Sym2.ball.mp (hOn _ hxy).2
  refine ⟨(hOn _ hxy).1, Sym2.ball.mpr ?_⟩
  by_cases hx : x ∈ U
  · exact ⟨Finset.mem_union_left _ hx, hnb x hx y hxy⟩
  by_cases hy : y ∈ U
  · exact ⟨hnb y hy x (adj_symm hxy), Finset.mem_union_left _ hy⟩
  exact (hout (Finset.mem_filter.mpr ⟨hxy, Sym2.ball.mpr
    ⟨Finset.mem_sdiff.mpr ⟨hS.1, hx⟩, Finset.mem_sdiff.mpr ⟨hS.2, hy⟩⟩⟩)).elim

end SparseSplit

/-- **Sparse DFS split.** Partition the edges of a labelled graph with no
simple cycle longer than `t` into graphs on at most `2*L+t` vertices each.
The total number of vertex occurrences exceeds the original order by at most
`t * (S.card / L)`. The sets of vertices are all subsets of `S`.
-/
theorem sparse_split {S : Vert} {E : Edges} {L t : ℕ} (hOn : On S E)
    (hL : 1 ≤ L) (ht : 1 ≤ t)
    (hshort : ∀ l : List ℕ, l.Nodup → 3 ≤ l.length → cycE l ⊆ E → l.length ≤ t) :
    ∃ D : List (Vert × Edges),
      (∀ Q ∈ D, On Q.1 Q.2 ∧ Q.1 ⊆ S ∧ Q.1.card ≤ 2 * L + t) ∧
      D.Pairwise (fun P Q => Disjoint P.2 Q.2) ∧ D.toFinset.biUnion Prod.snd = E ∧
      (D.map (fun Q => Q.1.card)).sum ≤ S.card + t * (S.card / L) := by
  classical
  induction S using Finset.strongInduction generalizing E with | H S ih => _
  by_cases hsmall : S.card ≤ 2 * L + t
  · exact ⟨[(S,E)], by simp [hOn, hsmall], by simp, by simp, by simp⟩
  obtain ⟨U, B, hU, hB, hd, hlow, hhigh, hb, hnbr⟩ := sparse_block hOn hL ht (by omega) hshort
  let R := S \ U
  let F := inside E R
  have hFE : F ⊆ E := Finset.filter_subset ..
  have hR : R ⊂ S := Finset.sdiff_ssubset hU (Finset.card_pos.mp (by omega))
  have hOnR : On R F := by
    intro e he
    exact ⟨(hOn e (hFE he)).1, (Finset.mem_filter.mp he).2⟩
  obtain ⟨D, hmem, hpair, hcover, hsum⟩ :=
    ih R hR hOnR (fun l hn hlen he => hshort l hn hlen (he.trans hFE))
  refine ⟨(U ∪ B, E \ F) :: D, ?_, ?_, ?_, ?_⟩
  · refine List.forall_mem_cons.mpr ⟨⟨SparseSplit.on_removed hOn hnbr, Finset.union_subset hU hB, ?_⟩, ?_⟩
    · change (U ∪ B).card ≤ _
      rw [Finset.card_union_of_disjoint hd]
      omega
    · intro Q hQ
      obtain ⟨hOnQ, hQR, hsize⟩ := hmem Q hQ
      exact ⟨hOnQ, hQR.trans Finset.sdiff_subset, hsize⟩
  · refine List.pairwise_cons.mpr ⟨?_, hpair⟩
    intro Q hQ
    have hQF : Q.2 ⊆ F := hcover ▸ Finset.subset_biUnion_of_mem Prod.snd (List.mem_toFinset.mpr hQ)
    exact Finset.sdiff_disjoint.mono_right hQF
  · rw [List.toFinset_cons, Finset.biUnion_insert, hcover]
    exact Finset.sdiff_union_of_subset hFE
  · have htot : R.card + U.card = S.card := Finset.card_sdiff_add_card_eq_card hU
    have hstep : R.card / L + 1 ≤ S.card / L := by
      rw [← Nat.add_div_right _ hL]
      exact Nat.div_le_div_right (by omega)
    have hcharge := Nat.mul_le_mul_left t hstep
    rw [Nat.mul_add, Nat.mul_one] at hcharge
    simp only [List.map_cons, List.sum_cons, Finset.card_union_of_disjoint hd]
    omega

end EG
