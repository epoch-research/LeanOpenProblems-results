import Submission.FanGuest713
import Mathlib.Combinatorics.Hall.Basic

/-!
# A finite lift from dense block pairs

`Blocks` records only finite counts in the two ordinary graphs. The theorem
`lift` turns an injective copy of the split configuration in the quotient into
an injective copy of the (29+52 bare vertex) fan-and-book guest in the host.
-/

namespace Erdos713.FanLift
open SimpleGraph Finset Function
open Erdos713.NonFano Erdos713.FanGuest Erdos713.Wire

abbrev size (k : ℕ) := Fintype.card (WV k (extra k) (pages k))

variable {B V : Type*} [Fintype B] [Fintype V] [DecidableEq B] [DecidableEq V]
variable (F : SimpleGraph B) (G : SimpleGraph V) [DecidableRel F.Adj] [DecidableRel G.Adj]
variable (S : B → Finset V)

def nbrs (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) (x : V) : Finset V :=
  T.filter (G.Adj x)

def missing (G : SimpleGraph V) [DecidableRel G.Adj] (T U : Finset V) : Finset (V × V) :=
  (T ×ˢ U).filter fun p => ¬ G.Adj p.1 p.2

def goodBlocks (k : ℕ) (b : B) (x : V) : Finset B :=
  (F.neighborFinset b).filter fun c => 95 * fiberSize k ≤ 100 * (nbrs G (S c) x).card

/-- All inequalities use natural numbers. Isolates need not supply any new blocks. -/
structure Blocks (k : ℕ) : Prop where
  disj : ∀ b c, b ≠ c → Disjoint (S b) (S c)
  lower : ∀ b, 99 * fiberSize k ≤ 100 * (S b).card
  upper : ∀ b, 100 * (S b).card ≤ 101 * fiberSize k
  mask : ∀ b c, F.Adj b c → 100000000 * (missing G (S b) (S c)).card ≤ (fiberSize k)^2
  supply : ∀ b, F.degree b ≠ 0 → ∀ x ∈ S b, size k + 100 ≤ (goodBlocks F G S k b x).card
  common : ∀ b, ∀ x ∈ S b, ∀ y ∈ S b, x ≠ y → size k < Fintype.card (G.commonNeighbors x y)

private theorem book_card {I : Type*} [Fintype I] : Fintype.card (BookV I) = 2*(Fintype.card I+1) := by
  let e : BookV I ≃ Bool × Option I :=
    { toFun := fun | .a => (false,none) | .b => (true,none)
                   | .left i => (false,some i) | .right i => (true,some i)
      invFun := fun | (false,none) => .a | (true,none) => .b
                    | (false,some i) => .left i | (true,some i) => .right i
      left_inv := by rintro (_|_|i|i) <;> rfl
      right_inv := by rintro ⟨(_|_),(_|i)⟩ <;> rfl }
  simpa using Fintype.card_congr e

private theorem size_eq (k : ℕ) : size k = Fintype.card (AP k (extra k)) +
    Fintype.card (ML k) * (2*(pages k+1)) := by
  simp only [size, WV, Fintype.card_sum, Fintype.card_prod, book_card, Fintype.card_fin]

private theorem big_r {k : ℕ} (hk : 100 ≤ k) : 40000 ≤ fiberSize k := by
  unfold fiberSize
  nlinarith [Nat.mul_le_mul hk hk]

/-- Many choices per request give distinct representatives, also avoiding a prescribed set. -/
private theorem allocate {I X : Type*} [Fintype I] [DecidableEq X] (T : I → Finset X)
    (used : Finset X) (budget : ∀ i, Fintype.card I + used.card ≤ (T i).card) :
    ∃ f : I ↪ X, ∀ i, f i ∈ T i ∧ f i ∉ used := by
  classical
  let pools (i : I) := T i \ used
  have hall (a : Finset I) : a.card ≤ (a.biUnion pools).card := by
    rcases a.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · simp
    · calc a.card ≤ Fintype.card I := card_le_univ _
           _ ≤ (pools i).card := by
              have := card_le_card_sdiff_add_card (s := T i) (t := used)
              have := budget i
              dsimp [pools]; omega
           _ ≤ _ := card_le_card (subset_biUnion_of_mem pools hi)
  obtain ⟨f, hf, hmem⟩ := (all_card_le_biUnion_card_iff_exists_injective pools).mp hall
  exact ⟨⟨f,hf⟩, fun i => mem_sdiff.mp (hmem i)⟩

omit [DecidableEq V] in
private theorem block_eq {k : ℕ} {F : SimpleGraph B} {G : SimpleGraph V}
    [DecidableRel F.Adj] [DecidableRel G.Adj] {S : B → Finset V}
    (h : Blocks F G S k) {b c : B} {x : V} (hb : x ∈ S b) (hc : x ∈ S c) : b = c := by
  by_contra ne
  exact disjoint_left.mp (h.disj _ _ ne) hb hc

private def gaps (U : Finset V) (x : V) := U.filter fun y => ¬ G.Adj x y
private def bad (r : ℕ) (T U : Finset V) := T.filter fun x => r < 100 * (gaps G U x).card

omit [Fintype V] [DecidableEq V] in
private theorem gaps_sum (T U : Finset V) : ∑ x ∈ T, (gaps G U x).card = (missing G T U).card := by
  classical
  simp [gaps, missing, card_filter, sum_product]

omit [Fintype V] [DecidableEq V] in
/-- At most one ten-thousandth of a block, measured in units of `r`, can
miss more than one hundredth of `r` on a specified adjacent block. -/
private theorem bad_le {r : ℕ} (hr : 0 < r) (T U : Finset V)
    (mask : 100000000 * (missing G T U).card ≤ r^2) : (bad G r T U).card ≤ r/10000 := by
  have h₁ : (bad G r T U).card * r ≤ ∑ x ∈ bad G r T U, 100 * (gaps G U x).card := by
    rw [← sum_const_nat (s := bad G r T U) (f := fun _ => r) (fun _ _ => rfl)]
    exact sum_le_sum fun x hx => (mem_filter.mp hx).2.le
  have h₂ : (∑ x ∈ bad G r T U, (gaps G U x).card) ≤ (missing G T U).card := by
    rw [← gaps_sum]
    exact sum_le_sum_of_subset (filter_subset ..)
  rw [← mul_sum] at h₁
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 10000)).mpr
  refine Nat.le_of_mul_le_mul_right ?_ hr
  calc (bad G r T U).card * 10000 * r = 10000 * ((bad G r T U).card * r) := by ring
       _ ≤ 10000 * (100 * (missing G T U).card) := Nat.mul_le_mul_left _ <|
          h₁.trans (Nat.mul_le_mul_left _ h₂)
       _ ≤ 100000000 * (missing G T U).card := by omega
       _ ≤ r*r := by simpa [sq] using mask

/-- Frame of distinct line blocks, all separate from the seven row blocks. -/
private structure Frame (L : Type*) where
  row : Point ↪ B
  col : L ↪ B
  sep : ∀ i l, row i ≠ col l
  rowAct : ∀ i, F.degree (row i) ≠ 0
  colAct : ∀ l, F.degree (col l) ≠ 0

private structure Drawing {A L : Type*} (rowOf : A → Point) (inc : A → L → Prop)
    extends Frame F L where
  pt : A ↪ V
  mark : L → V
  pmem : ∀ a, pt a ∈ S (row (rowOf a))
  lmem : ∀ l, mark l ∈ S (col l)
  edge : ∀ a l, inc a l → G.Adj (pt a) (mark l)
  frameEdge : ∀ a l, inc a l → F.Adj (row (rowOf a)) (col l)

/-- Prescribed row of an old head or flag alias. -/
def bareRow : BP → Point := Sum.elim id (fun f => f.val.1)

omit [DecidableEq B] in
private theorem active_of_adj {b c : B} (h : F.Adj b c) : F.degree b ≠ 0 :=
  ((F.degree_pos_iff_exists_adj _).2 ⟨c,h⟩).ne'

omit [DecidableEq V] in
/-- Put every old contact on its pattern line, and give each private diamond
line its own unused neighbor block of the appropriate point. -/
private theorem bareFrame {k : ℕ} (hk : 100 ≤ k) (h : Blocks F G S k) (e : P.Copy F) :
    ∃ q : Frame F BL, (∀ i, q.row i = e (.inl i)) ∧ (∀ j, q.col (.inl j) = e (.inr j)) ∧
      ∀ p l, bareInc p l → F.Adj (q.row (bareRow p)) (q.col l) := by
  classical
  let row (i : Point) := e (.inl i)
  let old (l : Line) := e (.inr l)
  have flagAdj {i : Point} {l : Line} (hf : flag i l = true) : F.Adj (row i) (old l) :=
    e.toHom.map_adj (show P.Adj (.inl i) (.inr l) from hf)
  have rowAct (i : Point) : F.degree (row i) ≠ 0 := by
    obtain ⟨l,hl⟩ := (by decide : ∀ i, ∃ l, flag i l = true) i
    exact active_of_adj _ (flagAdj hl)
  let used := univ.image (e : Label → B)
  have memUsed (a : Label) : e a ∈ used := mem_image_of_mem _ (mem_univ a)
  let pool (d : Flag × Bool) := F.neighborFinset (row d.1.val.1)
  obtain ⟨priv, hp⟩ := allocate pool used (by
    intro d
    have hu : used.card ≤ 15 := card_image_le.trans (le_of_eq (card_univ.trans card_label))
    have hd : Fintype.card (Flag × Bool) = 44 := by simp
    have hl := h.lower (row d.1.val.1)
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (S (row d.1.val.1)).card by have := big_r hk; omega)
    have hs := h.supply _ (rowAct _) x hx
    have hs' : (goodBlocks F G S k (row d.1.val.1) x).card ≤ (pool d).card :=
      card_le_card (filter_subset ..)
    omega)
  have nePriv (a : Label) (d : Flag × Bool) : e a ≠ priv d :=
    fun eq => (hp d).2 (eq ▸ memUsed a)
  have edgePriv (d : Flag × Bool) : F.Adj (row d.1.val.1) (priv d) :=
    (F.mem_neighborFinset ..).mp (hp d).1
  let q : Frame F BL :=
    { row := ⟨row, e.injective.comp Sum.inl_injective⟩
      col := ⟨Sum.elim old priv, (e.injective.comp Sum.inr_injective).sumElim priv.injective
                              (fun l d => nePriv (.inr l) d)⟩
      sep := by
        rintro i (l|d)
        · exact fun eq => Sum.inl_ne_inr (e.injective eq)
        · exact nePriv (.inl i) d
      rowAct := rowAct
      colAct := by
        rintro (l|d)
        · obtain ⟨i,hi⟩ := (by decide : ∀ l, ∃ i, flag i l = true) l
          exact active_of_adj _ (flagAdj hi).symm
        · exact active_of_adj _ (edgePriv d).symm }
  refine ⟨q, fun _ => rfl, fun _ => rfl, ?_⟩
  rintro (x|f) (l|⟨g,s⟩) hi
  · exact False.elim hi
  · change x = g.val.1 at hi
    subst x; exact edgePriv (g,s)
  · change f.val.2 = l at hi
    subst l; exact flagAdj f.property
  · change f = g at hi
    subst g; exact edgePriv (f,s)

/-- Deterministic fixed-pattern mask argument. Each of the 29 point choices
excludes atypical rows for at most 52 rectangles; each mark then avoids at
most 29 short missing lists. Neither union involves `k` fans or books. -/
private theorem bareDrawing {k : ℕ} (hk : 100 ≤ k) (h : Blocks F G S k) (e : P.Copy F) :
    ∃ q : Drawing F G S bareRow bareInc, (∀ i, q.row i = e (.inl i)) ∧
      ∀ j, q.col (.inl j) = e (.inr j) := by
  classical
  obtain ⟨q,rows,cols,hq⟩ := bareFrame F G S hk h e
  let r := fiberSize k
  have hr : 40000 ≤ r := big_r hk
  let T (a : BP) := S (q.row (bareRow a))
  let U (l : BL) := S (q.col l)
  let targets (a : BP) := univ.filter (bareInc a)
  let atyp (a : BP) := (targets a).biUnion (fun l => bad G r (T a) (U l))
  have small (a : BP) : (atyp a).card ≤ 52 * (r/10000) := by
    calc _ ≤ (targets a).card * (r/10000) := card_biUnion_le_card_mul _ _ _ fun l hl =>
           bad_le G (by omega) _ _ (h.mask _ _ (hq a l (mem_filter.mp hl).2))
         _ ≤ _ := Nat.mul_le_mul_right _ ((card_le_univ _).trans card_BL.le)
  obtain ⟨pt,hpt⟩ := allocate (fun a => T a \ atyp a) ∅ (by
    intro a
    have h₁ : 99*r ≤ 100*(T a).card := h.lower _
    have h₂ := card_le_card_sdiff_add_card (s := T a) (t := atyp a)
    have h₃ := small a
    rw [card_BP, card_empty]; omega)
  have typ {a l} (hi : bareInc a l) : (gaps G (U l) (pt a)).card ≤ r/100 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 100)).mpr
    have hx := mem_sdiff.mp (hpt a).1
    by_contra! big
    exact hx.2 (mem_biUnion.mpr ⟨l,mem_filter.mpr ⟨mem_univ _,hi⟩,
      mem_filter.mpr ⟨hx.1,by omega⟩⟩)
  let sources (l : BL) := univ.filter fun a => bareInc a l
  let holes (l : BL) := (sources l).biUnion fun a => gaps G (U l) (pt a)
  have holeSmall (l : BL) : (holes l).card ≤ 29*(r/100) := by
    calc _ ≤ (sources l).card * (r/100) := card_biUnion_le_card_mul _ _ _ fun a ha =>
             typ (mem_filter.mp ha).2
         _ ≤ _ := Nat.mul_le_mul_right _ ((card_le_univ _).trans card_BP.le)
  have pick (l : BL) : ∃ y ∈ U l, y ∉ holes l := by
    have hl : 99*r ≤ 100*(U l).card := h.lower _
    have := holeSmall l
    exact exists_mem_notMem_of_card_lt_card (by omega)
  choose mark hm hh using pick
  refine ⟨{ q with pt := pt, mark := mark, pmem := fun a => (mem_sdiff.mp (hpt a).1).1,
                    lmem := hm, edge := ?_, frameEdge := hq }, rows, cols⟩
  intro a l hi
  by_contra hn
  exact hh l (mem_biUnion.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,hi⟩,mem_filter.mpr ⟨hm l,hn⟩⟩)

omit [DecidableEq V] in
/-- Allocate blocks outside *both* sides of the current frame. -/
private theorem freshBlocks {I L : Type*} [Fintype I] [Fintype L] {k : ℕ}
    (h : Blocks F G S k) (q : Frame F L) (b : I → B) (x : I → V)
    (act : ∀ i, F.degree (b i) ≠ 0) (hm : ∀ i, x i ∈ S (b i))
    (budget : Fintype.card I + (7 + Fintype.card L) ≤ size k + 100) :
    ∃ f : I ↪ B, (∀ i, f i ∈ goodBlocks F G S k (b i) (x i)) ∧
      (∀ p i, q.row p ≠ f i) ∧ (∀ l i, q.col l ≠ f i) := by
  classical
  let used := (univ.image q.row) ∪ (univ.image q.col)
  have hu : used.card ≤ 7 + Fintype.card L := by
    apply (card_union_le ..).trans (Nat.add_le_add _ _)
    · exact card_image_le.trans (by decide : (univ : Finset Point).card ≤ 7)
    · exact card_image_le.trans card_univ.le
  obtain ⟨f,hf⟩ := allocate (fun i => goodBlocks F G S k (b i) (x i)) used (by
    intro i; exact (Nat.add_le_add_left hu _).trans (budget.trans (h.supply _ (act i) _ (hm i))))
  refine ⟨f, fun i => (hf i).1, ?_, ?_⟩
  · intro p i eq
    exact (hf i).2 (eq ▸ mem_union_left _ (mem_image_of_mem _ (mem_univ p)))
  · intro l i eq
    exact (hf i).2 (eq ▸ mem_union_right _ (mem_image_of_mem _ (mem_univ l)))

omit [Fintype V] [DecidableEq B] [DecidableEq V] in
private theorem pair_adj {k b c x} (hc : c ∈ goodBlocks F G S k b x) : F.Adj b c :=
  (F.mem_neighborFinset ..).mp (mem_filter.mp hc).1

omit [DecidableEq B] [DecidableEq V] in
/-- From a good block pick an actual neighbor with high degree back. No
uniform pointwise condition on a *specified* edge of the quotient is assumed. -/
private theorem reciprocal {k : ℕ} (hk : 100 ≤ k) (h : Blocks F G S k) {b c x}
    (hc : c ∈ goodBlocks F G S k b x) :
    ∃ z ∈ S c, G.Adj x z ∧ 95*fiberSize k ≤ 100*(nbrs G (S b) z).card := by
  have hab := pair_adj F G S hc
  have hr := big_r hk
  have hbad := bad_le G (by omega : 0 < fiberSize k) _ _ (h.mask c b hab.symm)
  have hgood := (mem_filter.mp hc).2
  obtain ⟨z,hz,typ⟩ := exists_mem_notMem_of_card_lt_card
    (show (bad G (fiberSize k) (S c) (S b)).card < (nbrs G (S c) x).card by omega)
  obtain ⟨hz',hxz⟩ := mem_filter.mp hz
  have miss : 100*(gaps G (S b) z).card ≤ fiberSize k := by
    by_contra! hn; exact typ (mem_filter.mpr ⟨hz',hn⟩)
  have part : (nbrs G (S b) z).card + (gaps G (S b) z).card = (S b).card :=
    card_filter_add_card_filter_not _
  have hl := h.lower b
  exact ⟨z,hz',hxz,by omega⟩

private theorem two_marks_le (k : ℕ) : 2 * Fintype.card (ML k) ≤ size k := by
  rw [size_eq]; nlinarith

/-- Row of every point-side label, including the extra slots of a fan. -/
def coreRow {k m} : AP k m → Point := Sum.elim bareRow fun d => corner d.1.1

private theorem corner_inj : Injective corner := by decide

/-- Attach the two banks of fans. Requests for extra points are allocated
separately in each bank, not all against the capacity of one row block. -/
private theorem coreDrawing {k : ℕ} (hk : 100 ≤ k) (h : Blocks F G S k)
    (q : Drawing F G S bareRow bareInc) :
    ∃ d : Drawing F G S (coreRow (k := k) (m := extra k)) coreInc,
      (∀ i, d.row i = q.row i) ∧ ∀ l, d.col (.inl l) = q.col l := by
  classical
  let head (s : Bool) : BP := Sum.inl (corner s)
  let row (s : Bool) := q.row (corner s)
  let x (s : Bool) := q.pt (head s)
  let r := fiberSize k
  obtain ⟨c,hc,rc,lc⟩ := freshBlocks F G S h q.toFrame
    (fun i : FanIx k × Bool => row i.1.1) (fun i => x i.1.1)
    (fun _ => q.rowAct _) (fun i => q.pmem (head i.1.1)) (by
      have := two_marks_le k
      simp only [card_ML] at this
      simp only [FanIx,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,card_BL]; omega)
  choose y ym xy ydeg using fun i => reciprocal F G S hk h (hc i)
  let near (s : Bool) (i : Fin k) (u : Bool) := nbrs G (S (row s)) (y ((s,i),u))
  let both (s : Bool) (i : Fin k) := near s i false ∩ near s i true
  have large (s : Bool) (i : Fin k) : 89*r ≤ 100*(both s i).card := by
    have h₀ : 95*r ≤ 100*(near s i false).card := ydeg ((s,i),false)
    have h₁ : 95*r ≤ 100*(near s i true).card := ydeg ((s,i),true)
    have hu : (near s i false ∪ near s i true).card ≤ (S (row s)).card :=
      card_le_card (union_subset (filter_subset ..) (filter_subset ..))
    have hp := card_union_add_card_inter (near s i false) (near s i true)
    have hb : 100*(S (row s)).card ≤ 101*r := h.upper _
    dsimp only [both]; omega
  let used := univ.image q.pt
  have hu : used.card ≤ 29 := card_image_le.trans (card_univ.trans card_BP).le
  have cap : 100*(k*(extra k)+29) ≤ 89*r := by
    dsimp only [r, fiberSize, extra]; nlinarith [Nat.mul_le_mul_right k hk]
  have bank (s : Bool) := allocate (fun ij : Fin k × Fin (extra k) => both s ij.1) used (by
    intro ij; have := large s ij.1
    simp only [Fintype.card_prod,Fintype.card_fin]; omega)
  choose z hz using bank
  let more (i : FanIx k × Fin (extra k)) := z i.1.1 (i.1.2,i.2)
  have inNear (i : FanIx k × Fin (extra k)) (u : Bool) : more i ∈ near i.1.1 i.1.2 u := by
    have hi := mem_inter.mp (hz i.1.1 (i.1.2,i.2)).1
    cases u
    · exact hi.1
    · exact hi.2
  have moreMem (i) : more i ∈ S (row i.1.1) := (mem_filter.mp (inNear i false)).1
  have moreInj : Injective more := by
    rintro ⟨⟨s,i⟩,j⟩ ⟨⟨s',i'⟩,j'⟩ eq
    have he : s = s' := corner_inj <| q.row.injective <| block_eq h
      (eq ▸ moreMem ((s,i),j)) (moreMem ((s',i'),j'))
    subst s'
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj ((z s).injective eq)
    rfl
  have ptSep (a : BP) (i) : q.pt a ≠ more i := fun eq =>
    (hz i.1.1 (i.1.2,i.2)).2 (mem_image.mpr ⟨a,mem_univ _,eq⟩)
  refine ⟨{ row := q.row, col := ⟨Sum.elim q.col c, q.col.injective.sumElim c.injective lc⟩
            sep := fun i => Sum.rec (q.sep i) (rc i)
            rowAct := q.rowAct
            colAct := by
              rintro (l|d)
              · exact q.colAct l
              · exact active_of_adj F (pair_adj F G S (hc d)).symm
            pt := ⟨Sum.elim q.pt more, q.pt.injective.sumElim moreInj ptSep⟩
            mark := Sum.elim q.mark y, pmem := ?_, lmem := ?_, edge := ?_, frameEdge := ?_ },
            fun _ => rfl, fun _ => rfl⟩
  · rintro (a|i)
    · exact q.pmem a
    · exact moreMem i
  · rintro (l|i)
    · exact q.lmem l
    · exact ym i
  · rintro (a|⟨i,j⟩) (l|⟨i',s⟩) hi
    · exact q.edge a l hi
    · change a = Sum.inl (corner i'.1) at hi
      subst a; exact xy (i',s)
    · exact False.elim hi
    · change i = i' at hi
      subst i'; exact (show G.Adj _ _ from (mem_filter.mp (inNear (i,j) s)).2).symm

  · rintro (a|⟨i,j⟩) (l|⟨i',s⟩) hi
    · exact q.frameEdge a l hi
    · change a = Sum.inl (corner i'.1) at hi
      subst a; exact pair_adj F G S (hc (i',s))
    · exact False.elim hi
    · change i = i' at hi
      subst i'; exact pair_adj F G S (hc (i,s))

private def sides {L X : Type*} (a b : L → X) : L × Bool → X
  | (l,false) => a l | (l,true) => b l

private theorem sides_injective {L X : Type*} {a b : L → X} (ha : Injective a)
    (hb : Injective b) (hab : ∀ l j, a l ≠ b j) : Injective (sides a b) := by
  rintro ⟨l,(_|_)⟩ ⟨j,(_|_)⟩ eq
  · exact Prod.ext (ha eq) rfl
  · exact (hab l j eq).elim
  · exact (hab j l eq.symm).elim
  · exact Prod.ext (hb eq) rfl

/-- The false side is the old mark; the true side is its fresh tip. All
endpoint blocks are separate, including those belonging to different books. -/
private structure Spines {L : Type*} (row : Point → B) (mark : L → V) (k : ℕ) where
  block : L × Bool ↪ B
  sep : ∀ p i, row p ≠ block i
  vertex : L × Bool → V
  mem : ∀ i, vertex i ∈ S (block i)
  root : ∀ l, vertex (l,false) = mark l
  edge : ∀ l, G.Adj (vertex (l,false)) (vertex (l,true))
  many : ∀ l s, 95*fiberSize k ≤ 100*(nbrs G (S (block (l,s))) (vertex (l,!s))).card

omit [DecidableEq V] in
private theorem bookSpines {k : ℕ} (hk : 100 ≤ k) (h : Blocks F G S k)
    (q : Drawing F G S (coreRow (k := k) (m := extra k)) coreInc) :
    ∃ sp : Spines G S q.row q.mark k, (∀ l, sp.block (l,false) = q.col l) ∧
      ∀ l, F.Adj (sp.block (l,false)) (sp.block (l,true)) := by
  classical
  obtain ⟨tip,hc,rt,ct⟩ := freshBlocks F G S h q.toFrame q.col q.mark q.colAct q.lmem (by
    have := two_marks_le k; omega)
  choose z zm yz zdeg using fun l => reciprocal F G S hk h (hc l)
  refine ⟨{ block := ⟨sides q.col tip, sides_injective q.col.injective tip.injective ct⟩
            sep := ?_, vertex := sides q.mark z, mem := ?_, root := fun _ => rfl,
            edge := yz, many := ?_ }, fun _ => rfl, fun l => pair_adj F G S (hc l)⟩
  · rintro p ⟨l,(_|_)⟩
    · exact q.sep p l
    · exact rt p l
  · rintro ⟨l,(_|_)⟩
    · exact q.lmem l
    · exact zm l
  · rintro l (_|_)
    · exact zdeg l
    · exact (mem_filter.mp (hc l)).2

private abbrev Half (k : ℕ) := Fin (3*k^2)
private abbrev Side (k : ℕ) := ML k × Bool
private abbrev Saved (k : ℕ) := AP k (extra k) ⊕ (Side k × Option (Half k))
private abbrev Fill (k : ℕ) := Side k × Half k
private abbrev Slot (k : ℕ) := Saved k ⊕ Fill k

/-- Reserve all non-book points and all spine and anchor vertices before
allowing even one common-neighbor completion to use an ambient vertex. -/
private theorem reserve {k : ℕ} (hk : 100 ≤ k) (h : Blocks F G S k)
    (q : Drawing F G S (coreRow (k := k) (m := extra k)) coreInc) (sp : Spines G S q.row q.mark k) :
    ∃ f : Saved k ↪ V, (∀ a, f (.inl a) = q.pt a) ∧
      (∀ i, f (.inr (i,none)) = sp.vertex i) ∧
      (∀ i j, f (.inr (i,j)) ∈ S (sp.block i)) ∧
      ∀ i j, G.Adj (sp.vertex (i.1,!i.2)) (f (.inr (i,some j))) := by
  classical
  let cand (i : Side k) := nbrs G (S (sp.block i)) (sp.vertex (i.1,!i.2))
  have pick (i : Side k) := allocate (fun _ : Half k => cand i) {sp.vertex i} (by
    intro j
    have hn : 95 * fiberSize k ≤ 100*(cand i).card := sp.many i.1 i.2
    have hr := big_r hk
    simp only [Half,Fintype.card_fin,card_singleton]; unfold fiberSize at hn hr; omega)
  choose a ha using pick
  let put (i : Side k) (j : Option (Half k)) := j.elim (sp.vertex i) (a i)
  have putMem (i j) : put i j ∈ S (sp.block i) := by
    cases j with
    | none => exact sp.mem i
    | some j => exact (mem_filter.mp (ha i j).1).1
  have putInj (i) : Injective (put i) := by
    rintro (_|j) (_|j') eq
    · rfl
    · exact absurd (mem_singleton.mpr eq.symm) (ha i j').2
    · exact absurd (mem_singleton.mpr eq) (ha i j).2
    · exact congrArg some ((a i).injective eq)
  have gi : Injective (uncurry put) := by
    rintro ⟨i,j⟩ ⟨i',j'⟩ eq
    change put i j = put i' j' at eq
    have hi := sp.block.injective <| block_eq h (eq ▸ putMem i j) (putMem i' j')
    subst i'; exact Prod.ext rfl (putInj _ eq)
  have sep (p) (d : Side k × Option (Half k)) : q.pt p ≠ uncurry put d := by
    intro eq
    exact sp.sep (coreRow p) d.1 (block_eq h (eq ▸ q.pmem p) (putMem ..))
  refine ⟨⟨Sum.elim q.pt (uncurry put), q.pt.injective.sumElim gi sep⟩,
    fun _ => rfl, fun _ => rfl, putMem, fun i j => (mem_filter.mp (ha i j).1).2⟩

private theorem slot_count (k : ℕ) : Fintype.card (Fill k) + Fintype.card (Saved k) = size k := by
  rw [size_eq]; simp only [Fill,Saved,Side,Half,Fintype.card_sum,Fintype.card_prod,
    Fintype.card_option,Fintype.card_fin,Fintype.card_bool,pages]; ring

-- On a false page the right vertex is the anchor in the mark block; on a
-- true page the left vertex is the anchor in the tip block.
private abbrev seat {k} (l : ML k) (s : Bool) (j : Option (Half k)) : Slot k := .inl (.inr ((l,s),j))
private abbrev freeSeat {k} (l : ML k) (s : Bool) (j : Half k) : Slot k := .inr ((l,s),j)
private def leftSeat {k} (l : ML k) : Bool × Half k → Slot k
  | (false,j) => freeSeat l false j | (true,j) => seat l true (some j)
private def rightSeat {k} (l : ML k) : Bool × Half k → Slot k
  | (false,j) => seat l false (some j) | (true,j) => freeSeat l true j

private def route {k} (e : Fin (pages k) ≃ Bool × Half k) : WV k (extra k) (pages k) → Slot k
  | .inl a => .inl (.inl a)
  | .inr (l,.a) => seat l false none
  | .inr (l,.b) => seat l true none
  | .inr (l,.left i) => leftSeat l (e i)
  | .inr (l,.right i) => rightSeat l (e i)

private theorem route_injective {k} (e : Fin (pages k) ≃ Bool × Half k) : Injective (route e) := by
  let read : Slot k → WV k (extra k) (pages k)
    | .inl (.inl a) => .inl a
    | .inl (.inr ((l,false),none)) => .inr (l,.a)
    | .inl (.inr ((l,true),none)) => .inr (l,.b)
    | .inl (.inr ((l,false),some j)) => .inr (l,.right (e.symm (false,j)))
    | .inl (.inr ((l,true),some j)) => .inr (l,.left (e.symm (true,j)))
    | .inr ((l,false),j) => .inr (l,.left (e.symm (false,j)))
    | .inr ((l,true),j) => .inr (l,.right (e.symm (true,j)))
  apply LeftInverse.injective (g := read)
  rintro (p|⟨l,(_|_|i|i)⟩) <;> try rfl
  all_goals
    obtain ⟨⟨s,j⟩,rfl⟩ := e.symm.surjective i
    cases s <;> simp [route,read,leftSeat,rightSeat]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- Verify the routing against the actual `Wire.bookArc` on each page. -/
private theorem route_book {k} (e : Fin (pages k) ≃ Bool × Half k) (v : Slot k → V) (l : ML k)
    (spine : G.Adj (v (seat l false none)) (v (seat l true none)))
    (anchor : ∀ s j, G.Adj (v (seat l (!s) none)) (v (seat l s (some j))))
    (first : ∀ s j, G.Adj (v (seat l s none)) (v (freeSeat l s j)))
    (second : ∀ s j, G.Adj (v (seat l s (some j))) (v (freeSeat l s j)))
    {u w : BookV (Fin (pages k))} (hw : (book _).Adj u w) :
    G.Adj (v (route e (.inr (l,u)))) (v (route e (.inr (l,w)))) := by
  let R (u : BookV (Fin (pages k))) := v (route e (.inr (l,u)))
  have al (i) : G.Adj (R .a) (R (.left i)) := by
    rcases he : e i with ⟨(_|_),j⟩ <;> simp only [R,route,he,leftSeat]
    · exact first false j
    · exact anchor true j
  have middle (i) : G.Adj (R (.left i)) (R (.right i)) := by
    rcases he : e i with ⟨(_|_),j⟩ <;> simp only [R,route,he,leftSeat,rightSeat]
    · exact (second false j).symm
    · exact second true j
  have rb (i) : G.Adj (R (.right i)) (R .b) := by
    rcases he : e i with ⟨(_|_),j⟩ <;> simp only [R,route,he,rightSeat]
    · exact (anchor false j).symm
    · exact (first true j).symm
  have arc {u₁ u₂} (hbc : bookArc u₁ u₂) : G.Adj (R u₁) (R u₂) := by
    cases u₁ <;> cases u₂ <;> simp only [bookArc] at hbc <;>
      first | contradiction | exact spine | exact al _ | exact rb _ | subst_vars; exact middle _
  exact hw.2.elim arc (fun h => (arc h).symm)

/-- Complete all pages simultaneously, avoiding the entire reserved drawing.
There is exactly one unreserved slot for each requested common neighbor. -/
private theorem finish {k : ℕ} (hk : 100 ≤ k) (h : Blocks F G S k)
    (q : Drawing F G S (coreRow (k := k) (m := extra k)) coreInc) (sp : Spines G S q.row q.mark k) :
    ∃ w : (guest k).Copy G, (∀ a, w (.inl a) = q.pt a) ∧
      (∀ l, w (.inr (l,.a)) = sp.vertex (l,false)) ∧ ∀ l, w (.inr (l,.b)) = sp.vertex (l,true) := by
  classical
  obtain ⟨f,pts,ends,loc,adj⟩ := reserve F G S hk h q sp
  let pool (d : Fill k) := (G.commonNeighbors (f (.inr (d.1,none))) (f (.inr (d.1,some d.2)))).toFinset
  have huge (d : Fill k) : size k < (pool d).card := by
    rw [show (pool d).card = _ from Set.toFinset_card _]
    exact h.common _ _ (loc _ _) _ (loc _ _) (f.injective.ne (by simp))
  let used := univ.image f
  obtain ⟨g,hg⟩ := allocate pool used (by
    intro d
    have hu : used.card ≤ Fintype.card (Saved k) := card_image_le.trans card_univ.le
    have hc := slot_count k; have hd := huge d; omega)
  let v : Slot k ↪ V := ⟨Sum.elim f g, f.injective.sumElim g.injective
    (fun a d eq => (hg d).2 (mem_image.mpr ⟨a,mem_univ _,eq⟩))⟩
  have finishAdj (l : ML k) (s : Bool) (j : Half k) :
      G.Adj (v (seat l s none)) (v (freeSeat l s j)) ∧
      G.Adj (v (seat l s (some j))) (v (freeSeat l s j)) :=
    G.mem_commonNeighbors.mp (Set.mem_toFinset.mp (hg ((l,s),j)).1)
  let e : Fin (pages k) ≃ Bool × Half k := Fintype.equivOfCardEq (by
    simp only [Half,Fintype.card_fin,Fintype.card_prod,Fintype.card_bool,pages]; ring)
  have bookEdges (l) {u w} (huw : (book (Fin (pages k))).Adj u w) :
      G.Adj (v (route e (.inr (l,u)))) (v (route e (.inr (l,w)))) := by
    apply route_book G e v l _ _ (fun s j => (finishAdj l s j).1) (fun s j => (finishAdj l s j).2) huw
    · change G.Adj (f (.inr ((l,false),none))) (f (.inr ((l,true),none)))
      simpa only [ends] using sp.edge l
    · intro s j
      change G.Adj (f (.inr ((l,!s),none))) (f (.inr ((l,s),some j)))
      rw [ends]; exact adj (l,s) j
  have inc (a l) (hi : coreInc a l) : G.Adj (v (route e (.inl a))) (v (route e (.inr (l,.a)))) := by
    change G.Adj (f (.inl a)) (f (.inr ((l,false),none)))
    rw [pts,ends,sp.root]; exact q.edge a l hi
  refine ⟨⟨⟨fun w => v (route e w), ?_⟩, v.injective.comp (route_injective e)⟩, pts, fun l => ends (l,false), fun l => ends (l,true)⟩
  rintro (a|⟨l,t⟩) (c|⟨j,d⟩) hi
  · exact False.elim hi
  · obtain ⟨he,rfl⟩ := hi; exact inc a j he
  · obtain ⟨he,rfl⟩ := hi; exact (inc c l he).symm
  · obtain ⟨rfl,he⟩ := hi; exact bookEdges l he

/-- An inspectable placement over the *given* copy `e`. The false endpoint is
one of the 52+4k marks, the true endpoint its tip. Distinct endpoints use
distinct blocks; none uses a point block. -/
structure Placed {k : ℕ} (e : P.Copy F) (w : (guest k).Copy G) where
  endpoint : ML k × Bool ↪ B
  points : ∀ p, w (.inl p) ∈ S (e (.inl (coreRow p)))
  marks : ∀ l, w (.inr (l,.a)) ∈ S (endpoint (l,false))
  tips : ∀ l, w (.inr (l,.b)) ∈ S (endpoint (l,true))
  sep : ∀ i d, e (.inl i) ≠ endpoint d
  contacts : ∀ j : Line, endpoint (.inl (.inl j),false) = e (.inr j)
  incidence : ∀ (p : AP k (extra k)) l, coreInc p l → F.Adj (e (.inl (coreRow p))) (endpoint (l,false))
  spines : ∀ l, F.Adj (endpoint (l,false)) (endpoint (l,true))

/-- Lift a specified injective pattern and keep the certificate of its ports. -/
theorem lift_copy {k : ℕ} (hk : 100 ≤ k) (h : Blocks F G S k) (e : P.Copy F) :
    ∃ w : (guest k).Copy G, Nonempty (Placed F G S e w) := by
  obtain ⟨bare,br,bc⟩ := bareDrawing F G S hk h e
  obtain ⟨q,qr,qc⟩ := coreDrawing F G S hk h bare
  obtain ⟨sp,roots,spines⟩ := bookSpines F G S hk h q
  obtain ⟨w,pt,ma,ti⟩ := finish F G S hk h q sp
  have row (i) : q.row i = e (.inl i) := (qr i).trans (br i)
  exact ⟨w, ⟨{ endpoint := sp.block
               points := fun p => by rw [pt,← row]; exact q.pmem p
               marks := fun l => by rw [ma]; exact sp.mem (l,false)
               tips := fun l => by rw [ti]; exact sp.mem (l,true)
               sep := fun i d => by rw [← row]; exact sp.sep i d
               contacts := fun j => (roots _).trans ((qc _).trans (bc j))
               incidence := fun p l hi => by rw [← row, roots]; exact q.frameEdge p l hi
               spines := spines }⟩⟩

/-- **Finite dense-block lift.** The accuracy constants are absolute; the
only growing requirements are actual counts of fresh blocks and of ambient
common neighbors. All graphs and copies are ordinary (not induced). -/
theorem lift {k : ℕ} (hk : 100 ≤ k) (h : Blocks F G S k) (hP : P ⊑ F) : guest k ⊑ G := by
  obtain ⟨e⟩ := hP
  obtain ⟨w,_⟩ := lift_copy F G S hk h e
  exact ⟨w⟩

/-- Cardinal budget in natural-number arithmetic, without enumerating guest labels. -/
theorem size_formula (k : ℕ) : size k = 29 + 2*k*(extra k) + (52+2*k*2)*(2*(pages k+1)) := by
  rw [size_eq,card_AP,card_ML]

/-- Express the measured degrees as ordinary intersections. -/
theorem nbrs_eq_inter (T : Finset V) (x : V) : nbrs G T x = T ∩ G.neighborFinset x := by
  ext; simp [nbrs]

end Erdos713.FanLift
