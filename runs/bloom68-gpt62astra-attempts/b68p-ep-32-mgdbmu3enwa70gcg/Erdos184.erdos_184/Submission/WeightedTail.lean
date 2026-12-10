import Mathlib

/-!
Weighted fixed-root Pósa alternative on a finite simple graph. Lists are written
with the *movable* end first, so a rotation reverses an initial segment.
-/
open SimpleGraph
open scoped Classical

universe u
namespace Weighted184
variable {V : Type u} {G : SimpleGraph V}

/-- The fixed-root rotation closure, with input given in reverse path order. -/
inductive Rot (G : SimpleGraph V) (A : List V) : List V → Prop
  | start : Rot G A A
  | turn {p t : List V} {y : V} (hr : Rot G A (p ++ y :: t)) (hp : p ≠ [])
      (hadj : G.Adj (p.head hp) y) : Rot G A (p.reverse ++ y :: t)

theorem Rot.perm {A B : List V} (h : Rot G A B) : B.Perm A := by
  induction h with
  | start => exact .refl _
  | @turn p t y hr hp hadj ih => exact ((p.reverse_perm).append_right _).trans ih

theorem Rot.chain {A B : List V} (h : Rot G A B) (hA : A.IsChain G.Adj) : B.IsChain G.Adj := by
  induction h with
  | start => exact hA
  | @turn p t y hr hp hadj ih =>
    refine (List.isChain_reverse.mpr <| ih.left_of_append.imp fun _ _ h ↦ h.symm).append
      ih.right_of_append ?_
    simpa [List.head?_eq_some_head hp] using hadj

theorem Rot.last {A B : List V} (h : Rot G A B) : B.getLast? = A.getLast? := by
  induction h with
  | start => rfl
  | @turn p t y hr hp hadj ih =>
    rw [← ih]
    cases t <;> simp [List.getLast?_append, List.getLast?_cons]

noncomputable def ends [Fintype V] (G : SimpleGraph V) (A : List V) : Finset V :=
  Finset.univ.filter (fun x ↦ ∃ B, Rot G A B ∧ B.head? = some x)

theorem mem_ends [Fintype V] {A B : List V} {x : V} (h : Rot G A B)
    (hx : B.head? = some x) : x ∈ ends G A := by simpa [ends] using ⟨B, h, hx⟩

theorem turn_end [Fintype V] {A p t : List V} {y : V}
    (hr : Rot G A (p ++ y :: t)) (hp : p ≠ []) (hadj : G.Adj (p.head hp) y) :
    p.getLast hp ∈ ends G A := by
  apply mem_ends (hr.turn hp hadj)
  rw [List.head?_append_of_ne_nil _ (by simpa using hp), List.head?_reverse,
    List.getLast?_eq_some_getLast hp]

/-- Successors along the original list of members of `s`. -/
private noncomputable def successors (s : Finset V) : List V → Finset V
  | [] | [_] => ∅
  | x :: y :: l => if x ∈ s then insert y (successors s (y :: l)) else successors s (y :: l)

theorem succ_count (s : Finset V) (l : List V) :
    (successors s l).card ≤ (l.filter (fun x ↦ decide (x ∈ s))).length := by
  induction l using List.twoStepInduction with
  | nil => simp [successors]
  | singleton => simp [successors]
  | cons_cons a b l _ ih =>
    by_cases ha : a ∈ s
    · calc
        _ ≤ (successors s (b :: l)).card + 1 := by simpa [successors, ha] using
            (Finset.card_insert_le (s := successors s (b :: l)) b)
        _ ≤ _ := by simpa [ha] using Nat.add_le_add_right (ih b) 1
    · simpa [successors, ha] using ih b

theorem succ_card (s : Finset V) (l : List V) (hd : l.Nodup) :
    (successors s l).card ≤ s.card := by
  refine (succ_count s l).trans ?_
  rw [← List.toFinset_card_of_nodup (hd.filter _)]
  apply Finset.card_le_card
  intro x hx
  exact (List.mem_filter.mp (List.mem_toFinset.mp hx)).2 |> of_decide_eq_true

theorem succ_safe {s : Finset V} {l : List V} {y : V} (h : y ∉ successors s l) :
    l.IsChain (fun a b ↦ a ∈ s → b ≠ y) := by
  induction l using List.twoStepInduction with
  | nil => exact .nil
  | singleton => exact .singleton _
  | cons_cons a b l _ ih =>
    by_cases ha : a ∈ s
    · simp only [successors, ha, if_true, Finset.mem_insert, not_or] at h
      exact .cons_cons (fun _ ↦ Ne.symm h.1) (ih b h.2)
    · exact .cons_cons (fun ha' ↦ (ha ha').elim) (ih b (by simpa [successors, ha] using h))

private def Safe (s : Finset V) (y a b : V) : Prop := (a ∈ s → b ≠ y) ∧ (b ∈ s → a ≠ y)

theorem initial_safe {s : Finset V} {l : List V} {y : V}
    (hn : y ∉ successors s l ∪ successors s l.reverse) : l.IsChain (Safe s y) := by
  have h1 := succ_safe (fun hy ↦ hn (Finset.mem_union_left _ hy))
  have h2 := List.isChain_reverse.mp (succ_safe (fun hy ↦ hn (Finset.mem_union_right _ hy)))
  apply List.isChain_iff_forall_rel_of_append_cons_cons.mpr
  intro a b p t he
  exact ⟨List.isChain_iff_forall_rel_of_append_cons_cons.mp h1 he,
    List.isChain_iff_forall_rel_of_append_cons_cons.mp h2 he⟩

/-- If a point starts outside the original path-neighbors of all ends and is
not itself an end, no rotation can introduce such a path-neighbor there. -/
theorem rotate_safe [Fintype V] {A B : List V} {y : V} (hr : Rot G A B)
    (hy : y ∉ ends G A) (hinit : A.IsChain (Safe (ends G A) y)) : B.IsChain (Safe (ends G A) y) := by
  induction hr with
  | start => exact hinit
  | @turn p t z hr hp hadj ih =>
    have hl := turn_end hr hp hadj
    have hold := ih.rel_getLast_head_of_append hp (List.cons_ne_nil z t)
    have hz : z ≠ y := hold.1 hl
    have hhead : p.head hp ∈ ends G A := mem_ends hr (by
      rw [List.head?_append_of_ne_nil _ hp, List.head?_eq_some_head hp])
    have hny : p.head hp ≠ y := fun he ↦ hy (he ▸ hhead)
    refine (List.isChain_reverse.mpr (ih.left_of_append.imp (fun _ _ h ↦ ⟨h.2,h.1⟩))).append
      ih.right_of_append ?_
    simpa [List.head?_eq_some_head hp] using
      (show Safe (ends G A) y (p.head hp) z from ⟨fun _ ↦ hz, fun _ ↦ hny⟩)

/-- External neighborhood (does not count members of the endpoint set). -/
noncomputable def border [Fintype V] (G : SimpleGraph V) (s : Finset V) : Finset V :=
  Finset.univ.filter (fun y ↦ y ∉ s ∧ ∃ x ∈ s, G.Adj x y)

/-- The counting part of Pósa's lemma uses only closure of neighbors of
reachable ends in the rotatable part, not a bound on any vertex degrees. -/
theorem border_ends_le [Fintype V] {A : List V} (hd : A.Nodup)
    (closed : ∀ {B x y}, Rot G A B → B.head? = some x → G.Adj x y → y ∈ B) :
    (border G (ends G A)).card ≤ 2 * (ends G A).card := by
  let S := ends G A
  suffices hsub : border G S ⊆ successors S A ∪ successors S A.reverse by
    have := (Finset.card_le_card hsub).trans (Finset.card_union_le ..)
    have h1 := succ_card S A hd
    have h2 := succ_card S A.reverse (by simpa using hd)
    change (border G S).card ≤ 2*S.card
    omega
  intro y hy
  obtain ⟨hny,x,hx,hxy⟩ : y ∉ S ∧ ∃ x ∈ S, G.Adj x y := by simpa [border] using hy
  obtain ⟨B,hr,hB⟩ : ∃ B, Rot G A B ∧ B.head? = some x := by simpa [S, ends] using hx
  obtain ⟨p,t,rfl⟩ := List.append_of_mem (closed hr hB hxy)
  have hp : p ≠ [] := by rintro rfl; simp at hB; exact hny (hB.symm ▸ hx)
  have he : p.head hp = x := by
    simpa [List.head?_append_of_ne_nil _ hp, List.head?_eq_some_head hp] using hB
  have hl := turn_end hr hp (he ▸ hxy)
  by_contra hbad
  have hs := rotate_safe hr hny (initial_safe hbad)
  exact (hs.rel_getLast_head_of_append hp (List.cons_ne_nil y t)).1 hl rfl

/-- Weights on distinct support vertices, including the root only once. -/
def Light (G : SimpleGraph V) (w : V → ℝ) : Prop :=
  ∀ {r} (p : G.Walk r r), p.IsCycle → ∑ x ∈ p.support.toFinset, w x < 1

private def mass (w : V → ℝ) (l : List V) : ℝ := (l.map w).sum

theorem window {P : List V} (hP : 2 ≤ P.length) {w : V → ℝ} (hw : ∀ x, w x < 1) :
    ∃ A Q : List V, P = A ++ Q ∧ 2 ≤ A.length ∧ mass w A < 2 ∧ (Q ≠ [] → 1 ≤ mass w A) := by
  by_cases h : mass w P < 1
  · exact ⟨P, [], by simp, hP, by linarith, by simp⟩
  have hex : ∃ k, 1 ≤ mass w (P.take k) := ⟨P.length, by simpa using le_of_not_gt h⟩
  have hk : Nat.find hex ≤ P.length := Nat.find_min' hex (by simpa using le_of_not_gt h)
  have hbig := Nat.find_spec hex
  generalize he : Nat.find hex = k at hk hbig
  cases k with
  | zero => norm_num [mass] at hbig
  | succ k =>
    have hj : mass w (P.take k) < 1 := lt_of_not_ge (Nat.find_min hex (by omega : k < Nat.find hex))
    have hk' : k < P.length := by omega
    have hadd : mass w (P.take (k+1)) = mass w (P.take k) + w P[k] := by
      rw [List.take_succ_eq_append_getElem hk']; simp only [mass, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
    have hone := hw P[k]
    have hkpos : k ≠ 0 := by rintro rfl; rw [hadd] at hbig; norm_num [mass] at hbig; linarith
    exact ⟨P.take (k+1), P.drop (k+1), (List.take_append_drop ..).symm, by simp; omega,
      by linarith, fun _ ↦ hbig⟩

theorem chord_light {w : V → ℝ} (hlight : Light G w) {l : List V} (hl : l.Nodup)
    (hc : l.IsChain G.Adj) (hn : l ≠ []) (h3 : 3 ≤ l.length)
    (hadj : G.Adj (l.getLast hn) (l.head hn)) : mass w l < 1 := by
  let p := Walk.ofSupport l hn hc
  let c := Walk.cons hadj p
  have hcyc : c.IsCycle := by
    apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    constructor
    · simpa [c, p, Walk.isPath_def] using hl
    · simp [c, p, Walk.length_ofSupport]; omega
  have h := hlight c hcyc
  simpa [c, p, Walk.support_cons, Finset.insert_eq_of_mem, List.sum_toFinset _ hl, mass] using h

theorem longest [Fintype V] (he : ∃ x y, G.Adj x y) :
    ∃ P : List V, P.Nodup ∧ P.IsChain G.Adj ∧ 2 ≤ P.length ∧
      ∀ l : List V, l.Nodup → l.IsChain G.Adj → l.length ≤ P.length := by
  obtain ⟨x,y,hxy⟩ := he
  let good := fun n ↦ ∃ l : List V, l.length = n ∧ l.Nodup ∧ l.IsChain G.Adj
  have hnd : [x,y].Nodup := by simpa using hxy.ne
  have h2 : good 2 := ⟨[x,y],rfl,hnd,List.isChain_pair.mpr hxy⟩
  have hle : 2 ≤ Fintype.card V := hnd.length_le_card
  obtain ⟨P,hp,hd,hc⟩ := Nat.findGreatest_spec hle h2
  exact ⟨P,hd,hc,hp ▸ Nat.le_findGreatest hle h2, fun l hl hc ↦
    hp ▸ Nat.le_findGreatest hl.length_le_card (show good l.length from ⟨_,rfl,hl,hc⟩)⟩

/-- Nonnegative weights less than one; if every cycle is light then a genuine
nonempty endpoint set has small external neighborhood and *the whole closed
neighborhood* has weight less than two. Every endpoint has positive degree. -/
theorem weighted_posa [Fintype V] {w : V → ℝ} (hn : ∀ x, 0 ≤ w x) (hw : ∀ x, w x < 1)
    (light : Light G w) (he : ∃ x y, G.Adj x y) :
    ∃ S : Finset V, S.Nonempty ∧ (border G S).card ≤ 2*S.card ∧
      (∑ x ∈ S ∪ border G S, w x) < 2 ∧ ∀ x ∈ S, 0 < G.degree x := by
  obtain ⟨P,hpd,hpc,hplen,hm⟩ := longest he
  obtain ⟨A,Q,rfl,hA2,hAs,hAl⟩ := window hplen hw
  let S := ends G A
  have hAd := (List.nodup_append.mp hpd).1
  have hAne : A ≠ [] := by rintro rfl; simp at hA2
  have hS : S.Nonempty := ⟨_,mem_ends (Rot.start (G := G) (A := A)) (List.head?_eq_some_head hAne)⟩
  have closed {B : List V} {x y : V} (hr : Rot G A B) (hx : B.head? = some x) (hxy : G.Adj x y) :
      y ∈ B := by
    have hB2 : 2 ≤ B.length := hr.perm.length_eq ▸ hA2
    have hBne : B ≠ [] := by rintro rfl; simp at hB2
    have hxh : B.head hBne = x := by simpa [List.head?_eq_some_head hBne] using hx
    have hnd := (hr.perm.append_right Q).nodup_iff.mpr hpd
    have hch : (B ++ Q).IsChain G.Adj := (hr.chain hpc.left_of_append).append hpc.right_of_append
      (hr.last ▸ (List.isChain_append.mp hpc).2.2)
    by_contra hout
    have hyQ : y ∈ Q := by
      by_contra hnot
      have hl := hm (y :: (B ++ Q)) (List.nodup_cons.mpr ⟨by simp [hout,hnot],hnd⟩)
        (List.isChain_cons.mpr ⟨by simpa [List.head?_append_of_ne_nil _ hBne,hx] using hxy.symm, hch⟩)
      simp [hr.perm.length_eq] at hl
    have hbig := hAl (by rintro rfl; simp at hyQ)
    obtain ⟨m,t,rfl⟩ := List.append_of_mem hyQ
    let l := B ++ m ++ [y]
    have heq : B ++ (m ++ y :: t) = l ++ t := by simp [l]
    rw [heq] at hnd hch
    have h3 : 3 ≤ l.length := by simp [l]; omega
    have hlne : l ≠ [] := by rintro hh; simp [hh] at h3
    have hhead : l.head hlne = x := by
      have : l.head? = some x := by simpa [l,List.append_assoc,List.head?_append_of_ne_nil _ hBne] using hx
      simpa [List.head?_eq_some_head hlne] using this
    have hlast : l.getLast hlne = y := by simp [l]
    have hsmall := chord_light light (List.nodup_append.mp hnd).1 hch.left_of_append hlne h3
      (by simpa [hhead,hlast] using hxy.symm)
    have hBA : mass w B = mass w A := (hr.perm.map w).sum_eq
    have hm0 : 0 ≤ mass w m := List.sum_nonneg (by simpa using fun x (_ : x ∈ m) ↦ hn x)
    simp only [l,mass,List.map_append,List.sum_append,List.map_singleton,List.sum_singleton] at hsmall
    change mass w B + mass w m + w y < 1 at hsmall
    linarith [hn y]
  refine ⟨S,hS,border_ends_le hAd @closed,?_,?_⟩
  · have hs : S ∪ border G S ⊆ A.toFinset := by
      intro y hy
      rcases Finset.mem_union.mp hy with hy | hy
      · obtain ⟨B,hr,hb⟩ : ∃ B, Rot G A B ∧ B.head? = some y := by simpa [S,ends] using hy
        exact List.mem_toFinset.mpr (hr.perm.subset (List.mem_of_mem_head? hb))
      · obtain ⟨_,x,hx,hxy⟩ : y ∉ S ∧ ∃ x ∈ S, G.Adj x y := by simpa [border] using hy
        obtain ⟨B,hr,hb⟩ : ∃ B, Rot G A B ∧ B.head? = some x := by simpa [S,ends] using hx
        exact List.mem_toFinset.mpr (hr.perm.subset (closed hr hb hxy))
    exact (Finset.sum_le_sum_of_subset_of_nonneg hs (fun x _ _ ↦ hn x)).trans_lt
      (by simpa [List.sum_toFinset _ hAd, mass] using hAs)
  · intro x hx
    obtain ⟨B,hr,hb⟩ : ∃ B, Rot G A B ∧ B.head? = some x := by simpa [S,ends] using hx
    have h2 : 2 ≤ B.length := hr.perm.length_eq ▸ hA2
    cases B with
    | nil => simp at h2
    | cons a t =>
      cases t with
      | nil => simp at h2
      | cons y t =>
        simp only [List.head?_cons,Option.some.injEq] at hb
        subst x
        exact ((hr.chain hpc.left_of_append).rel : G.Adj a y).degree_pos_left

end Weighted184
