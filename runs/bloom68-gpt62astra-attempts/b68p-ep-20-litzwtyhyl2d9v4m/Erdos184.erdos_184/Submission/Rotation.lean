import Submission.Base

/-! # A cycle patch from rotations of a longest path -/

namespace EG184

variable {V : Type*} {E : Edges V} {K : Finset V} {n : ℕ}

/-- A simple path indexed on the closed interval `[0,n]`. Values outside that
interval are immaterial. -/
private structure RPath (E : Edges V) (K : Finset V) (n : ℕ) where
  v : ℕ → V
  inside : ∀ i, i ≤ n → v i ∈ K
  inj : ∀ {i j}, i ≤ n → j ≤ n → v i = v j → i = j
  step : ∀ i, i < n → s(v i, v (i + 1)) ∈ E

private def RPath.Hits (P : RPath E K n) (x : V) : Prop :=
  ∃ i, i ≤ n ∧ P.v i = x

private def RPath.single (x : V) (hx : x ∈ K) : RPath E K 0 where
  v := fun _ => x
  inside := fun _ _ => hx
  inj := by intros; omega
  step := by intros; omega

private def RPath.extend (P : RPath E K n) (x : V) (hx : x ∈ K)
    (he : s(P.v n, x) ∈ E) (hf : ¬ P.Hits x) : RPath E K (n + 1) where
  v i := if i ≤ n then P.v i else x
  inside i hi := by split <;> first | exact P.inside _ ‹_› | exact hx
  inj := by
    intro i j hi hj hij
    split at hij <;> split at hij
    · exact P.inj ‹_› ‹_› hij
    · exact (hf ⟨i, ‹_›, hij⟩).elim
    · exact (hf ⟨j, ‹_›, hij.symm⟩).elim
    · omega
  step i hi := by
    by_cases h : i < n
    · simpa [show i ≤ n by omega, show i + 1 ≤ n by omega] using P.step i h
    · obtain rfl : i = n := by omega
      simpa using he

private theorem RPath.bound [Fintype V] (P : RPath E K n) : n ≤ Fintype.card V := by
  have h := Fintype.card_le_of_injective (fun i : Fin (n+1) => P.v i.val)
    (fun i j hij => Fin.ext (P.inj (by have := i.isLt; omega) (by have := j.isLt; omega) hij))
  simp only [Fintype.card_fin] at h
  omega

/-- Maximality is used for every path of this length, not just the chosen one. -/
private theorem longest [Fintype V] [DecidableEq V] (E : Edges V) (K : Finset V)
    (hK : K.Nonempty) : ∃ n, ∃ _ : RPath E K n,
      ∀ (Q : RPath E K n) (x : V), x ∈ nbr E K (Q.v n) → Q.Hits x := by
  classical
  let L := fun m => Nonempty (RPath E K m)
  obtain ⟨x, hx⟩ := hK
  have h0 : L 0 := ⟨RPath.single x hx⟩
  let n := Nat.findGreatest L (Fintype.card V)
  have hn : L n := Nat.findGreatest_spec (Nat.zero_le _) h0
  obtain ⟨P⟩ := hn
  refine ⟨n, P, ?_⟩
  intro Q y hy
  by_contra hf
  obtain ⟨hyK, he⟩ := Finset.mem_filter.mp hy
  let T := Q.extend y hyK he hf
  have hT : L (n+1) := ⟨T⟩
  have : n+1 ≤ n := Nat.le_findGreatest T.bound hT
  omega

/-- Index reversal strictly after `k`; this is the permutation of a rotation. -/
private def revAfter (n k i : ℕ) : ℕ := if i ≤ k then i else k + 1 + (n - i)

private theorem revAfter_le {k i : ℕ} (hi : i ≤ n) : revAfter n k i ≤ n := by
  unfold revAfter; split <;> omega

private theorem revAfter_twice {k i : ℕ} (hi : i ≤ n) :
    revAfter n k (revAfter n k i) = i := by
  by_cases hik : i ≤ k
  · simp [revAfter, hik]
  · simp only [revAfter, if_neg hik]
    split <;> omega

/-- Any symmetric step relation survives rotation provided the new joining
edge satisfies it. All steps strictly beyond the pivot are just reversed. -/
private theorem rotated_steps {α : Type*} (v : ℕ → α) (R : α → α → Prop)
    (symm : ∀ {x y}, R x y → R y x) (hs : ∀ i, i < n → R (v i) (v (i+1)))
    (k : ℕ) (hk : k < n) (he : R (v k) (v n)) (i : ℕ) (hi : i < n) :
    R (v (revAfter n k i)) (v (revAfter n k (i+1))) := by
  rcases lt_trichotomy i k with h | rfl | h
  · simpa [revAfter, h.le, show i+1 ≤ k by omega] using hs i hi
  · simpa [revAfter, show i + 1 + (n - (i + 1)) = n by omega] using he
  · have h₁ : revAfter n k (i+1) < n := by simp [revAfter, show ¬ i+1 ≤ k by omega]; omega
    have h₂ : revAfter n k i = revAfter n k (i+1) + 1 := by
      simp only [revAfter, if_neg (show ¬ i ≤ k by omega), if_neg (show ¬ i+1 ≤ k by omega)]
      omega
    rw [h₂]
    exact symm (hs _ h₁)

private theorem edge_comm {x y : V} (he : s(x,y) ∈ E) : s(y,x) ∈ E := Sym2.eq_swap ▸ he

private def RPath.turn (Q : RPath E K n) (k : ℕ) (hk : k < n)
    (he : s(Q.v k,Q.v n) ∈ E) : RPath E K n where
  v i := Q.v (revAfter n k i)
  inside _ hi := Q.inside _ (revAfter_le hi)
  inj := by
    intro i j hi hj hij
    have h := congrArg (revAfter n k) (Q.inj (revAfter_le hi) (revAfter_le hj) hij)
    simpa only [revAfter_twice hi, revAfter_twice hj] using h
  step := rotated_steps Q.v (fun x y => s(x,y) ∈ E) edge_comm Q.step k hk he

private theorem RPath.turn_end (Q : RPath E K n) (k : ℕ) (hk : k < n)
    (he : s(Q.v k,Q.v n) ∈ E) : (Q.turn k hk he).v n = Q.v (k+1) := by
  simp [RPath.turn, revAfter, Nat.not_le.mpr hk]

private inductive Reach (P : RPath E K n) : RPath E K n → Prop
  | start : Reach P P
  | turn {Q : RPath E K n} (hq : Reach P Q) (k : ℕ) (hk : k < n)
      (he : s(Q.v k,Q.v n) ∈ E) : Reach P (Q.turn k hk he)

private theorem Reach.hits {P Q : RPath E K n} (hq : Reach P Q) (x : V) :
    Q.Hits x ↔ P.Hits x := by
  induction hq with
  | start => rfl
  | @turn Q hq k hk he ih =>
    apply Iff.trans _ ih
    constructor
    · rintro ⟨i, hi, hv⟩
      exact ⟨revAfter n k i, revAfter_le hi, hv⟩
    · rintro ⟨i, hi, hv⟩
      refine ⟨revAfter n k i, revAfter_le hi, ?_⟩
      change Q.v (revAfter n k (revAfter n k i)) = x
      rwa [revAfter_twice hi]

private noncomputable def ends [Fintype V] (P : RPath E K n) : Finset V := by
  classical
  exact Finset.univ.filter (fun x => ∃ Q, Reach P Q ∧ Q.v n = x)

private theorem mem_ends [Fintype V] {P : RPath E K n} {x : V} :
    x ∈ ends P ↔ ∃ Q, Reach P Q ∧ Q.v n = x := by
  classical
  simp [ends]

private theorem Reach.end_mem [Fintype V] {P Q : RPath E K n} (hq : Reach P Q) :
    Q.v n ∈ ends P := mem_ends.mpr ⟨Q, hq, rfl⟩

private theorem Reach.succ_mem [Fintype V] {P Q : RPath E K n} (hq : Reach P Q)
    (k : ℕ) (hk : k < n) (he : s(Q.v k,Q.v n) ∈ E) : Q.v (k+1) ∈ ends P :=
  Q.turn_end k hk he ▸ (hq.turn k hk he).end_mem

/-- An index lookup, with default 0 off the path. -/
private noncomputable def RPath.idx (P : RPath E K n) (x : V) : ℕ := by
  classical
  exact if h : P.Hits x then h.choose else 0

private theorem RPath.idx_le (P : RPath E K n) (x : V) : P.idx x ≤ n := by
  classical
  unfold RPath.idx
  split
  · next h => exact h.choose_spec.1
  · omega

private theorem RPath.idx_v (P : RPath E K n) (i : ℕ) (hi : i ≤ n) : P.idx (P.v i) = i := by
  classical
  have h : P.Hits (P.v i) := ⟨i, hi, rfl⟩
  rw [RPath.idx, dif_pos h]
  exact P.inj h.choose_spec.1 hi h.choose_spec.2

/-- Along every attainable path, if one vertex of a step is an attainable
end, its partner belongs to `U`. In a rotation the successor of the pivot
becomes an end, so the old step invariant puts the pivot in `U`. Thus the
new joining edge (pivot, old end) has *both* vertices in `U`. -/
private theorem neighborhood [Fintype V] [DecidableEq V] (P : RPath E K n) (h : On E K)
    (hm : ∀ (Q : RPath E K n) (x : V), x ∈ nbr E K (Q.v n) → Q.Hits x) :
    ∃ U : Finset V, ends P ⊆ U ∧ U ⊆ K ∧ U.card ≤ 3 * (ends P).card ∧
      ∀ x ∈ ends P, nbr E K x ⊆ U := by
  classical
  let S := ends P
  let prev := fun x => P.v (P.idx x - 1)
  let nextV := fun x => P.v (min (P.idx x + 1) n)
  let U := S ∪ S.image prev ∪ S.image nextV
  have sub : S ⊆ U := fun _ hx => Finset.mem_union_left _ (Finset.mem_union_left _ hx)
  have hprev {x} (hx : x ∈ S) : prev x ∈ U :=
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx))
  have hnext {x} (hx : x ∈ S) : nextV x ∈ U :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)
  refine ⟨U, sub, ?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · rcases Finset.mem_union.mp hx with hx | hx
      · obtain ⟨Q, _, rfl⟩ := mem_ends.mp hx
        exact Q.inside _ le_rfl
      · obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
        exact P.inside _ ((Nat.sub_le _ _).trans (P.idx_le y))
    · obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
      exact P.inside _ (min_le_right _ _)
  · change (S ∪ S.image prev ∪ S.image nextV).card ≤ 3 * S.card
    have h₁ := Finset.card_union_le S (S.image prev)
    have h₂ := Finset.card_union_le (S ∪ S.image prev) (S.image nextV)
    have h₃ : (S.image prev).card ≤ S.card := Finset.card_image_le
    have h₄ : (S.image nextV).card ≤ S.card := Finset.card_image_le
    omega
  · let R := fun x y : V => (x ∈ S → y ∈ U) ∧ (y ∈ S → x ∈ U)
    have safe (Q : RPath E K n) (hq : Reach P Q) : ∀ i, i < n → R (Q.v i) (Q.v (i+1)) := by
      induction hq with
      | start =>
        intro i hi
        constructor
        · intro hx
          simpa [nextV, P.idx_v i hi.le, min_eq_left (show i+1 ≤ n by omega)] using hnext hx
        · intro hx
          simpa [prev, P.idx_v (i+1) (by omega)] using hprev hx
      | @turn T hT k hk he ih =>
        have hpiv : T.v k ∈ U := (ih k hk).2 (hT.succ_mem k hk he)
        have hend : T.v n ∈ U := sub hT.end_mem
        exact rotated_steps T.v R (fun hh => hh.symm) ih k hk ⟨fun _ => hend, fun _ => hpiv⟩
    intro x hx z hz
    obtain ⟨Q, hq, rfl⟩ := mem_ends.mp hx
    obtain ⟨i, hi, rfl⟩ := hm Q z hz
    have he : s(Q.v n,Q.v i) ∈ E := (Finset.mem_filter.mp hz).2
    have hlt : i < n := lt_of_le_of_ne hi (fun hh => (h _ _ he).2.2 (by rw [hh]))
    exact (safe Q hq i hlt).2 (hq.succ_mem i hlt (edge_comm he))

/-- The earliest original vertex adjacent to an attainable end. There are two
distinct neighbors of the original end, both strictly before it. Thus the
first possible pivot leaves at least two edges in the suffix. -/
private theorem first_neighbor [DecidableEq V] (P : RPath E K n) (h : On E K)
    (hd : ∀ v ∈ K, 2 ≤ (nbr E K v).card)
    (hm : ∀ (Q : RPath E K n) (x : V), x ∈ nbr E K (Q.v n) → Q.Hits x) :
    ∃ j, j+2 ≤ n ∧ (∃ Q, Reach P Q ∧ s(P.v j,Q.v n) ∈ E) ∧
      ∀ i Q, Reach P Q → s(P.v i,Q.v n) ∈ E → j ≤ i := by
  classical
  let pivot := fun i => ∃ Q, Reach P Q ∧ s(P.v i,Q.v n) ∈ E
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (hd _ (P.inside n le_rfl))
  obtain ⟨i, hi, rfl⟩ := hm P a ha
  obtain ⟨l, hl, rfl⟩ := hm P b hb
  have ei : s(P.v i,P.v n) ∈ E := edge_comm (Finset.mem_filter.mp ha).2
  have el : s(P.v l,P.v n) ∈ E := edge_comm (Finset.mem_filter.mp hb).2
  have hi' : i < n := lt_of_le_of_ne hi (fun eq => (h _ _ ei).2.2 (congrArg P.v eq))
  have hl' : l < n := lt_of_le_of_ne hl (fun eq => (h _ _ el).2.2 (congrArg P.v eq))
  have hil : i ≠ l := fun eq => hab (congrArg P.v eq)
  have pi : pivot i := ⟨P, .start, ei⟩
  have pl : pivot l := ⟨P, .start, el⟩
  have hex : ∃ t, pivot t := ⟨i, pi⟩
  let j := Nat.find hex
  have least (t) (ht : pivot t) : j ≤ t := Nat.find_min' hex ht
  refine ⟨j, ?_, Nat.find_spec hex, fun t Q hQ ht => least t ⟨Q, hQ, ht⟩⟩
  have := least i pi
  have := least l pl
  omega

/-- No pivot can be before `j`: by induction it would still be in its
original position, contradicting minimality. -/
private theorem Reach.fixed {P Q : RPath E K n} (hq : Reach P Q) (j : ℕ)
    (least : ∀ i T, Reach P T → s(P.v i,T.v n) ∈ E → j ≤ i) :
    ∀ i, i ≤ j → Q.v i = P.v i := by
  induction hq with
  | start => intros; rfl
  | @turn T hT k hk he ih =>
    have hjk : j ≤ k := by
      by_contra! hkj
      have hpos := ih k hkj.le
      have := least k T hT (hpos ▸ he)
      omega
    intro i hi
    change T.v (revAfter n k i) = P.v i
    rw [revAfter, if_pos (hi.trans hjk)]
    exact ih _ hi

private def RPath.segment (Q : RPath E K n) (j : ℕ) : List V :=
  List.ofFn (fun i : Fin (n - j + 1) => Q.v (j+i.val))

private theorem RPath.segment_mem (Q : RPath E K n) {j i : ℕ} (hj : j ≤ i) (hi : i ≤ n) :
    Q.v i ∈ Q.segment j := by
  apply List.mem_ofFn.mpr
  refine ⟨⟨i-j, by omega⟩, ?_⟩
  change Q.v (j + (i-j)) = Q.v i
  rw [show j + (i-j) = i by omega]

private theorem pathEdges_of_chain [DecidableEq V] (p : List V)
    (h : p.IsChain (fun x y => s(x,y) ∈ E)) : pathEdges p ⊆ E := by
  induction p with
  | nil => simp [pathEdges]
  | cons a l ih =>
    cases l with
    | nil => simp [pathEdges]
    | cons b l =>
      have hh := List.isChain_cons_cons.mp h
      exact Finset.insert_subset hh.1 (ih hh.2)

private theorem segment_cycle [DecidableEq V] (Q : RPath E K n) (j : ℕ) (hj : j+2 ≤ n)
    (he : s(Q.v j,Q.v n) ∈ E) :
    (Q.segment j).Nodup ∧ 3 ≤ (Q.segment j).length ∧ cycleEdges (Q.segment j) ⊆ E := by
  let p := Q.segment j
  have len : p.length = n-j+1 := List.length_ofFn
  have hl : 3 ≤ p.length := by omega
  refine ⟨?_, hl, ?_⟩
  · apply List.nodup_ofFn.mpr
    intro i l hil
    apply Fin.ext
    have hi := i.isLt
    have hl' := l.isLt
    change Q.v (j+i.val) = Q.v (j+l.val) at hil
    have eq := Q.inj (by omega) (by omega) hil
    omega
  · let R := fun x y : V => s(x,y) ∈ E
    have hc : p.IsChain R := by
      apply List.isChain_ofFn.mpr
      intro i hi
      exact Q.step (j+i) (by omega)
    have hp : p ≠ [] := by intro eq; simp [eq] at hl
    have hh : p.head? = some (Q.v j) := by
      rw [List.head?_eq_some_head hp]
      exact congrArg some (List.head_ofFn hp)
    have hlast : p.getLast? = some (Q.v n) := by
      rw [List.getLast?_eq_some_getLast hp]
      apply congrArg some
      calc
        p.getLast hp = Q.v (j + (n-j+1-1)) := List.getLast_ofFn hp
        _ = Q.v n := congrArg Q.v (by omega)
    have htake : p.take 1 = [Q.v j] := by rw [List.take_one, hh]; rfl
    change pathEdges (p ++ p.take 1) ⊆ E
    rw [htake]
    apply pathEdges_of_chain
    exact hc.append (by simp) (by simpa [hlast, R] using edge_comm he)

private theorem enclosing_cycle [Fintype V] [DecidableEq V] (P : RPath E K n) (h : On E K)
    (hd : ∀ v ∈ K, 2 ≤ (nbr E K v).card)
    (hm : ∀ (Q : RPath E K n) (x : V), x ∈ nbr E K (Q.v n) → Q.Hits x) :
    ∃ p : List V, p.Nodup ∧ 3 ≤ p.length ∧ cycleEdges p ⊆ E ∧ ends P ⊆ p.toFinset := by
  obtain ⟨j, hj, ⟨Q, hq, he⟩, least⟩ := first_neighbor P h hd hm
  have heQ : s(Q.v j,Q.v n) ∈ E := by rwa [hq.fixed j least j le_rfl]
  obtain ⟨hs, hl, hE⟩ := segment_cycle Q j hj heQ
  refine ⟨Q.segment j, hs, hl, hE, ?_⟩
  intro x hx
  obtain ⟨T, hT, rfl⟩ := mem_ends.mp hx
  have ht : T.Hits (T.v n) := ⟨n, le_rfl, rfl⟩
  obtain ⟨i, hi, ei⟩ := (hq.hits _).mpr ((hT.hits _).mp ht)
  have hji : j ≤ i := by
    by_contra! hij
    have eq := (hT.fixed j least i hij.le).trans (hq.fixed j least i hij.le).symm
    have := T.inj hi le_rfl (eq.trans ei)
    omega
  rw [List.mem_toFinset, ← ei]
  exact Q.segment_mem hji hi

/-- A Pósa rotation patch: all attainable ends lie on one simple cycle, and
their neighborhoods are covered by at most three vertices per end. -/
theorem rotation_patch {V : Type*} [Fintype V] [LinearOrder V] (E : Edges V) (K : Finset V)
    (h : On E K) (hK : K.Nonempty) (hd : ∀ v ∈ K, 2 ≤ (nbr E K v).card) :
    ∃ (p : List V) (S U : Finset V), p.Nodup ∧ 3 ≤ p.length ∧ cycleEdges p ⊆ E ∧
      S.Nonempty ∧ S ⊆ p.toFinset ∧ S ⊆ U ∧ U ⊆ K ∧ U.card ≤ 3 * S.card ∧
      ∀ x ∈ S, nbr E K x ⊆ U := by
  obtain ⟨n, P, hm⟩ := longest E K hK
  obtain ⟨U, hSU, hUK, hcard, hNbr⟩ := neighborhood P h hm
  obtain ⟨p, hp, hlen, hcycle, hSp⟩ := enclosing_cycle P h hd hm
  have hroot : Reach P P := .start
  exact ⟨p, ends P, U, hp, hlen, hcycle, ⟨P.v n, hroot.end_mem⟩, hSp, hSU, hUK, hcard, hNbr⟩

end EG184
