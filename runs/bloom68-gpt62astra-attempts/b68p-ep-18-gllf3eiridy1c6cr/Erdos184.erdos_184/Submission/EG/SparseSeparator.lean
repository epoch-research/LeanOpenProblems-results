import Submission.EG.SparseCycles
import Submission.EG.SparseRegions

/-! # A balanced separator from a bound on circumference

Only one branch of a depth-first search is needed. Keep a simple path into a
heavy component, the most recent vertex first. An edge from the component to a
far ancestor closes a long simple cycle, using an internal path in the component.
If the current tip and its last `t` ancestors do not balance the graph, the new
heavy component must be strictly inside the old one. Finite descent gives the bag.
-/

namespace EG.Sparse
open Finset

private theorem pedges_le_of_chain {E : Ed} (p : List ℕ) (hp : p.IsChain (Adj E)) : pedges p ⊆ E := by
  match p with
  | [] | [_] => simp [pedges]
  | a :: b :: p => exact insert_subset_iff.mpr ⟨hp.rel,pedges_le_of_chain (b :: p) hp.tail⟩

/-- `P` lists ancestors starting at the parent of `x`. The entire region `C` is
outside `P`. Any ancestor touching `C` is among the first `t` entries of `P`. -/
theorem attachment_near {E : Ed} {t x a y : ℕ} {C : Vs} {P : List ℕ}
    (ht : 1 ≤ t) (hshort : Short E t) (hC : Linked E C) (hx : x ∈ C)
    (hpath : (x :: P).IsChain (Adj E)) (hd : P.Nodup) (hoff : ∀ b ∈ P, b ∉ C)
    (hy : y ∈ C) (ha : a ∈ P) (he : Adj E y a) : a ∈ P.take t := by
  obtain ⟨p,q,rfl⟩ := List.mem_iff_append.mp ha
  by_contra hfar
  have hlen : t ≤ p.length := by
    by_contra! h
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (n := t - p.length) (by omega)
    simp [List.take_append,hk] at hfar
  let u := p ++ [a]
  have hp : (x :: u).IsChain (Adj E) := (List.isChain_cons_split.mp hpath).1
  have hud : u.Nodup := List.Nodup.of_append_left (l₂ := q) (by simpa [u] using hd)
  obtain ⟨l,hl,hld,hchain,hv⟩ := hC.path hx hy
  have hdu : (y :: l).Disjoint u := List.disjoint_left.mpr (by
    intro b hb hbu
    have hbP : b ∈ p ++ a :: q := by
      have := List.mem_append_left q hbu
      simpa [u] using this
    exact hoff b hbP (hv b hb))
  have hn : ((y :: l) ++ u).Nodup := hld.append hud hdu
  have hchain' : ((y :: l) ++ u).IsChain (Adj E) := hchain.append hp.tail (by
    intro b hb c hc
    rw [hl] at hb
    obtain rfl := Option.mem_some_iff.mp hb
    exact hp.rel_head? hc)
  have hlast : ((y :: l) ++ u).getLast? = some a := by
    rw [List.getLast?_append_of_ne_nil _ (by simp [u])]
    exact List.getLast?_concat
  have hclosed : (((y :: l) ++ u) ++ [y]).IsChain (Adj E) := hchain'.append (.singleton _) (by
    intro b hb c hc
    rw [hlast] at hb
    obtain rfl := Option.mem_some_iff.mp hb
    obtain rfl : y = c := Option.mem_some_iff.mp hc
    exact adj_swap he)
  have h₂ : 2 ≤ (l ++ u).length := by simp [u]; omega
  have hsmall := hshort.length_le (x := y) (l := l ++ u) hn h₂ (pedges_le_of_chain _ hclosed)
  simp [u] at hsmall
  omega

private theorem heavy_meet {V C D : Vs} (hc : C ⊆ V) (hd : D ⊆ V)
    (hC : V.card < 2*C.card) (hD : V.card < 2*D.card) : ∃ z ∈ C, z ∈ D := by
  apply not_disjoint_iff.mp
  intro h
  have hsum := card_le_card (union_subset hc hd)
  rw [card_union_of_disjoint h] at hsum
  omega

/-- The stack excludes the tip: `C` lives outside the stack and `x ∈ C`. -/
private structure Branch (V : Vs) (E : Ed) (C : Vs) (x : ℕ) (P : List ℕ) : Prop where
  region : Region E (V \ P.toFinset) C
  big : V.card < 2*C.card
  tip : x ∈ C
  stack_subset : P.toFinset ⊆ V
  nodup : P.Nodup
  path : (x :: P).IsChain (Adj E)

private theorem descent {V : Vs} {E : Ed} {t : ℕ} (ht : 1 ≤ t) (hs : Short E t)
    (hf : ∀ Z ⊆ V, Z.card ≤ t+1 → ∃ D, Region E (V \ Z) D ∧ V.card < 2*D.card) (C : Vs) :
    ∀ x P, Branch V E C x P → False := by
  induction C using Finset.strongInductionOn with
  | _ C ih =>
    intro x P h
    let Z := insert x (P.take t).toFinset
    have hCV : C ⊆ V := h.region.subset.trans sdiff_subset
    have hoff {b : ℕ} (hb : b ∈ C) : b ∉ P := by simpa using (mem_sdiff.mp (h.region.subset hb)).2
    have hZV : Z ⊆ V := insert_subset_iff.mpr ⟨hCV h.tip,fun _ hb =>
      h.stack_subset (List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp hb)))⟩
    have hsize : Z.card ≤ t+1 := (card_insert_le _ _).trans
      (Nat.succ_le_succ ((List.toFinset_card_le _).trans (List.length_take_le _ _)))
    have hbag {b : ℕ} (hb : b ∈ C) : b ∈ Z ↔ b = x := by
      simp only [Z,mem_insert,List.mem_toFinset]
      exact ⟨fun e => e.elim id (fun hh => (hoff hb (List.mem_of_mem_take hh)).elim), Or.inl⟩
    obtain ⟨D,hD,hbig⟩ := hf Z hZV hsize
    have hDV : D ⊆ V := hD.subset.trans sdiff_subset
    have hout {b : ℕ} (hb : b ∈ D) : b ∉ Z := (mem_sdiff.mp (hD.subset hb)).2
    have hxD : x ∉ D := fun hdx => hout hdx ((hbag h.tip).mpr rfl)
    obtain ⟨z,hzC,hzD⟩ := heavy_meet hCV hDV h.big hbig
    -- The two heavy components meet. No edge can leave the old one within the new one:
    -- an attachment to the stack would be inside the new bag.
    have hDC : D ⊆ C := by
      apply (hD.linked (D ∩ C) inter_subset_left ⟨z,mem_inter.mpr ⟨hzD,hzC⟩⟩ ?_).trans inter_subset_right
      intro a ha b hb he
      refine mem_inter.mpr ⟨hb,?_⟩
      by_cases hbp : b ∈ P
      · have hnear := attachment_near ht hs h.region.linked h.tip h.path h.nodup
          (fun _ hm hC => hoff hC hm) (mem_inter.mp ha).2 hbp he
        exact (hout hb (mem_insert_of_mem (List.mem_toFinset.mpr hnear))).elim
      · exact h.region.closed (mem_inter.mp ha).2 (mem_sdiff.mpr ⟨hDV hb,by simpa using hbp⟩) he
    -- Inside C the bag removes just x. Hence some vertex of D touches x.
    obtain ⟨y,hy,hey⟩ : ∃ y ∈ D, Adj E y x := by
      by_contra! hno
      have hcl : ClosedIn E C D := by
        intro a ha b hb he
        by_cases hbx : b = x
        · exact (hno a ha (hbx ▸ he)).elim
        · exact hD.closed ha (mem_sdiff.mpr ⟨hCV hb, mt (hbag hb).mp hbx⟩) he
      exact hxD (h.region.linked D hDC ⟨z,hzD⟩ hcl h.tip)
    have hsub : D ⊆ V \ (x :: P).toFinset := by
      intro b hb
      have hne : b ≠ x := fun heq => hxD (heq ▸ hb)
      exact mem_sdiff.mpr ⟨hDV hb, by simp [hne, hoff (hDC hb)]⟩
    have hZsub : Z ⊆ (x :: P).toFinset := by
      intro b hb
      rcases mem_insert.mp hb with rfl | hb
      · simp
      · exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_of_mem_take (List.mem_toFinset.mp hb)))
    have hcl : ClosedIn E (V \ (x :: P).toFinset) D := fun _ ha _ hb he =>
      hD.closed ha (mem_sdiff.mpr ⟨(mem_sdiff.mp hb).1,fun hz => (mem_sdiff.mp hb).2 (hZsub hz)⟩) he
    have hlt : D ⊂ C := Finset.ssubset_iff_subset_ne.mpr ⟨hDC,fun e => hxD (e ▸ h.tip)⟩
    exact ih D hlt y (x :: P) ⟨⟨hsub,hcl,hD.linked⟩, hbig, hy,
      by simpa using insert_subset_iff.mpr ⟨hCV h.tip,h.stack_subset⟩,
      List.nodup_cons.mpr ⟨hoff h.tip,h.nodup⟩, h.path.cons_cons hey⟩

/-- Circumference at most `t` implies a balanced bag of at most `t+1` vertices.
This needs no connectedness or minimum-order assumption. -/
theorem exists_separation {V : Vs} {E : Ed} {t : ℕ} (ht : 1 ≤ t) (hs : Short E t) :
    ∃ A B Z, Separation V E A B Z ∧ Z.card ≤ t+1 := by
  classical
  by_contra hn
  have hf : ∀ Z ⊆ V, Z.card ≤ t+1 → ∃ D, Region E (V \ Z) D ∧ V.card < 2*D.card := by
    intro Z hZ hsize
    apply heavy_of_no_separation hZ
    rintro ⟨A,B,h⟩
    exact hn ⟨A,B,Z,h,hsize⟩
  obtain ⟨C,hC,hbig⟩ := hf ∅ (empty_subset _) (by simp)
  obtain ⟨x,hx⟩ : C.Nonempty := card_pos.mp (by omega)
  exact descent ht hs hf C x [] ⟨by simpa using hC, hbig, hx, by simp, by simp, .singleton _⟩

end EG.Sparse
