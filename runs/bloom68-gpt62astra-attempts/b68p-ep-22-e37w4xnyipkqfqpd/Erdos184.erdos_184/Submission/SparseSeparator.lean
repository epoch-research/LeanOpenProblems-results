import Submission.SparsePath

/-! # A balanced separator in a graph without long cycles

`closed_block` follows the bigger side of disconnected cuts. Once it returns a
heavy connected block, `descend` deletes its root and repeats on what remains.
A heavy child must have a neighbor of the previous root, so the successive
roots form a simple path. At the final balanced block, every external neighbor
is either the last root or on its path of ancestors. Connecting a vertex of
the block to that last root inside the previous connected block, `short_chord`
bounds how far back on the ancestor path its external neighbors can be.
-/

namespace EG.Sparse

open Finset
variable {V : Type*} [DecidableEq V]

/-- `A` has no edges to `T \\ A`. -/
private def Closed (E : Edges V) (T A : Finset V) : Prop :=
  ∀ a ∈ A, ∀ b ∈ T, Adj E a b → b ∈ A

/-- Connectivity in terms of closed sets. -/
private def Coh (E : Edges V) (T : Finset V) : Prop :=
  ∀ A ⊆ T, A.Nonempty → Closed E T A → T ⊆ A

private def ToRoot (E : Edges V) (R : Finset V) (x z : V) : Prop :=
  ∃ l : List V, (z::l).Nodup ∧ (∀ u ∈ z::l, u ∈ R) ∧
    (z::l).IsChain (Adj E) ∧ (z::l).getLast? = some x

private theorem toRoot_of_coh {E : Edges V} {R : Finset V} {x z : V}
    (hcoh : Coh E R) (hx : x ∈ R) (hz : z ∈ R) : ToRoot E R x z := by
  classical
  let A := R.filter (ToRoot E R x)
  have hroot : x ∈ A := mem_filter.mpr ⟨hx, [], by simp, by simpa using hx, .singleton _, rfl⟩
  apply (mem_filter.mp (hcoh A (filter_subset ..) ⟨x, hroot⟩ ?_ hz)).2
  intro a ha b hb he
  obtain ⟨l, hn, hv, hc, hl⟩ := (mem_filter.mp ha).2
  refine mem_filter.mpr ⟨hb, ?_⟩
  by_cases hm : b ∈ a::l
  · obtain ⟨pre, post, h⟩ := List.append_of_mem hm
    have suf : (b::post) <:+ (a::l) := ⟨pre, h.symm⟩
    refine ⟨post, suf.nodup hn, fun u hu => hv u (suf.subset hu), hc.suffix suf, ?_⟩
    simpa only [h, List.getLast?_append_cons] using hl
  · exact ⟨a::l, List.nodup_cons.mpr ⟨hm, hn⟩, fun u hu =>
      (List.mem_cons.mp hu).elim (fun h => h ▸ hb) (hv u),
      .cons_cons (adj_symm he) hc, by simpa only [List.getLast?_cons_cons] using hl⟩

/-- Starting with at least one third of the vertices, obtain either a
balanced closed subset or a heavy *connected* closed subset. -/
private theorem closed_block (E : Edges V) (n : ℕ) (T : Finset V) (hT : n ≤ 3*T.card) :
    ∃ H ⊆ T, Closed E T H ∧ n ≤ 3*H.card ∧
      (3*H.card ≤ 2*n ∨ (2*n < 3*H.card ∧ Coh E H)) := by
  classical
  have self : Closed E T T := fun _ _ _ hb _ => hb
  by_cases h : 3*T.card ≤ 2*n
  · exact ⟨T, Subset.rfl, self, hT, .inl h⟩
  by_cases hc : Coh E T
  · exact ⟨T, Subset.rfl, self, hT, .inr ⟨by omega, hc⟩⟩
  simp only [Coh, not_forall] at hc
  obtain ⟨A, hAT, hA, hcl, hne⟩ := hc
  let B := T \ A
  have hBA : B ⊆ T := sdiff_subset
  obtain ⟨z,hz,hz'⟩ := not_subset.mp hne
  have hB : B.Nonempty := ⟨z, mem_sdiff.mpr ⟨hz, hz'⟩⟩
  have hclB : Closed E T B := by
    intro a ha b hb he
    exact mem_sdiff.mpr ⟨hb, fun ha' => (mem_sdiff.mp ha).2
      (hcl b ha' a (mem_sdiff.mp ha).1 (adj_symm he))⟩
  have hadd : B.card + A.card = T.card := card_sdiff_add_card_eq_card hAT
  have ha := card_pos.mpr hA; have hb := card_pos.mpr hB
  have pick : ∃ U ⊆ T, Closed E T U ∧ n ≤ 3*U.card ∧ U.card < T.card := by
    by_cases e : A.card ≤ B.card
    · exact ⟨B, hBA, hclB, by omega, by omega⟩
    · exact ⟨A, hAT, hcl, by omega, by omega⟩
  obtain ⟨U, hUT, hclU, hU, hlt⟩ := pick
  obtain ⟨H, hHU, hclH, hs, hh⟩ := closed_block E n U hU
  exact ⟨H, hHU.trans hUT, fun a ha b hb he =>
    hclH a ha b (hclU a (hHU ha) b hb he) he, hs, hh⟩
termination_by T.card

private def CutWitness (E : Edges V) (S : Finset V) (k : ℕ) : Prop :=
  ∃ A ⊆ S, ∃ X ⊆ S, S.card ≤ 3*A.card ∧ 3*A.card ≤ 2*S.card ∧ X.card ≤ k+1 ∧
    ∀ a ∈ A, ∀ b ∈ S, Adj E a b → b ∈ A ∨ b ∈ X

private theorem descend {E : Edges V} {S : Finset V} {k : ℕ} (hs : Short E k) (hk : 2 ≤ k)
    (horder : 3 ≤ S.card) (R : Finset V) (hRS : R ⊆ S) (hbig : 2*S.card < 3*R.card)
    (hcoh : Coh E R) (x : V) (hx : x ∈ R) (p : List V)
    (hp : ∀ u ∈ p, u ∈ S ∧ u ∉ R) (hd : (x::p).Nodup) (hc : (x::p).IsChain (Adj E))
    (hbd : ∀ a ∈ R, ∀ b ∈ S, Adj E a b → b ∈ R ∨ b ∈ p) : CutWitness E S k := by
  classical
  let T := R.erase x
  have hTR : T ⊆ R := erase_subset ..
  have hcard : T.card + 1 = R.card := card_erase_add_one hx
  obtain ⟨A, hAT, hcl, hlo, hcase⟩ := closed_block E S.card T (by omega)
  have hAR := hAT.trans hTR
  have hx' : x ∉ A := fun ha => (mem_erase.mp (hAT ha)).1 rfl
  have hbdy (a) (ha : a ∈ A) (b) (hb : b ∈ S) (he : Adj E a b) : b ∈ A ∨ b = x ∨ b ∈ p := by
    rcases hbd a (hAR ha) b hb he with hr | hp'
    · by_cases hbx : b = x
      · exact .inr (.inl hbx)
      · exact .inl (hcl a ha b (mem_erase.mpr ⟨hbx, hr⟩) he)
    · exact .inr (.inr hp')
  rcases hcase with hbal | ⟨hheavy, hconn⟩
  · let X := insert x (p.take k).toFinset
    have hXS : X ⊆ S := insert_subset (hRS hx) (fun u hu =>
      (hp u (List.mem_of_mem_take (List.mem_toFinset.mp hu))).1)
    have hsize : X.card ≤ k+1 := (card_insert_le ..).trans
      (Nat.add_le_add_right ((List.toFinset_card_le _).trans (List.length_take_le ..)) 1)
    refine ⟨A, hAR.trans hRS, X, hXS, hlo, hbal, hsize, ?_⟩
    intro a ha b hb he
    rcases hbdy a ha b hb he with ha' | rfl | hp'
    · exact .inl ha'
    · exact .inr (mem_insert_self ..)
    · obtain ⟨q, hqn, hqv, hqc, hql⟩ := toRoot_of_coh hcoh hx (hAR ha)
      have hdis : (a::q).Disjoint p := List.disjoint_left.mpr (fun u hv hm => (hp u hm).2 (hqv u hv))
      have hpath : ((a::q)++p).IsChain (Adj E) := hqc.append hc.of_cons (by
        intro u hu v hv
        have heq : x = u := by simpa only [hql, Option.mem_some_iff] using hu
        exact heq ▸ hc.rel_head? hv)
      exact .inr (mem_insert_of_mem (List.mem_toFinset.mpr
        (short_chord hs hk (hqn.append hd.of_cons hdis) hpath he hp')))
  · have hne : A.Nonempty := card_pos.mp (by omega)
    have hnbr : ∃ y ∈ A, Adj E x y := by
      by_contra! hn
      have hclR : Closed E R A := by
        intro a ha b hb he
        by_cases hbx : b = x
        · subst b; exact (hn a ha (adj_symm he)).elim
        · exact hcl a ha b (mem_erase.mpr ⟨hbx,hb⟩) he
      exact hx' (hcoh A hAR hne hclR hx)
    obtain ⟨y, hy, hxy⟩ := hnbr
    have hpnew (u) (hu : u ∈ x::p) : u ∈ S ∧ u ∉ A := by
      rcases List.mem_cons.mp hu with rfl | hu
      · exact ⟨hRS hx, hx'⟩
      · exact ⟨(hp u hu).1, fun h => (hp u hu).2 (hAR h)⟩
    have hdnew : (y::x::p).Nodup := List.nodup_cons.mpr ⟨fun hm => (hpnew y hm).2 hy, hd⟩
    have hlt : A.card < R.card := by have := card_le_card hAT; omega
    exact descend hs hk horder A (hAR.trans hRS) hheavy hconn y hy (x::p) hpnew hdnew
      (.cons_cons (adj_symm hxy) hc) (fun a ha b hb he => (hbdy a ha b hb he).imp_right List.mem_cons.mpr)
termination_by R.card

/-- Balanced separator with an explicit boundary size. The set `A` has
between one and two thirds of the vertices, and its external neighborhood
is contained in `X`, of size at most `k+1`. -/
theorem balanced_separator {E : Edges V} {S : Finset V} {k : ℕ}
    (hs : Short E k) (hk : 2 ≤ k) (hn : 3 ≤ S.card) :
    ∃ A ⊆ S, ∃ X ⊆ S, S.card ≤ 3*A.card ∧ 3*A.card ≤ 2*S.card ∧ X.card ≤ k+1 ∧
      ∀ a ∈ A, ∀ b ∈ S, Adj E a b → b ∈ A ∨ b ∈ X := by
  obtain ⟨R, hRS, hcl, hlo, hcase⟩ := closed_block E S.card S (by omega)
  rcases hcase with hbal | ⟨hbig, hc⟩
  · exact ⟨R, hRS, ∅, empty_subset _, hlo, hbal, by simp, fun a ha b hb he => .inl (hcl a ha b hb he)⟩
  · obtain ⟨x,hx⟩ : R.Nonempty := card_pos.mp (by omega)
    exact descend hs hk hn R hRS hbig hc x hx [] (by simp) (by simp) (.singleton _)
      (fun a ha b hb he => .inl (hcl a ha b hb he))

end EG.Sparse
