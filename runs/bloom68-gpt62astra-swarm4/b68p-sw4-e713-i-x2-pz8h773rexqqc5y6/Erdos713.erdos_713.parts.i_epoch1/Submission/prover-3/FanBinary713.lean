import Submission.FanGuest713

/-!
# Binary lower construction for the split fan-and-book guest

We project a putative ordinary copy in a uniform blowup of a square-free
base. Each private book spends more than half a fibre at its mark, so the
line labels are separated, and the flag diamonds and both fan banks fold.
Separation is needed only *within* each of the two split-Fano roles, not
between points and lines. The host is the actual affine binary polarity.
-/

namespace Erdos713.FanGuest
open SimpleGraph Function Finset
open Erdos713.NonFano Erdos713.Wire

variable {V : Type*} {G : SimpleGraph V} {r k m t : ℕ}

section Books
open scoped Classical

/-- One private book spends at least `t + 2 - r` vertices in its mark fibre:
the two endpoints and one interior vertex per page all lie in the union of
the two endpoint fibres, and at most `r` of these can lie in the tip fibre. -/
theorem book_center_budget {I : Type*} [Fintype I] (hG : (cycleGraph 4).Free G)
    (e : (book I).Copy (blowUp G r)) :
    Fintype.card I + 2 ≤ Fintype.card {v : BookV I // (e v).1 = (e .a).1} + r := by
  classical
  let p (v : BookV I) := (e v).1
  have edge {v w} (h : (book I).Adj v w) : G.Adj (p v) (p w) := e.toHom.map_adj h
  have fold (i : I) : p (.right i) = p .a ∨ p (.left i) = p .b := by
    apply square_fold hG (b := p (.left i)) (d := p .b) <;> apply edge <;> simp [book, bookArc]
  let w := bookWitness (fun i => decide (p (.right i) = p .a))
  have loc (i : Option (Option I)) : p (w i) = p .a ∨ p (w i) = p .b := by
    rcases i with _ | (_ | i)
    · exact Or.inl rfl
    · exact Or.inr rfl
    · by_cases hi : p (.right i) = p .a
      · exact Or.inl (by simp [w, bookWitness, hi])
      · exact Or.inr (by simpa [w, bookWitness, hi] using (fold i).resolve_left hi)
  let S := {v : BookV I // p v = p .a}
  let code (i : Option (Option I)) : S ⊕ Fin r :=
    if h : p (w i) = p .a then .inl ⟨w i, h⟩ else .inr (e (w i)).2
  let read : S ⊕ Fin r → V × Fin r := Sum.elim (fun v => e v.1) (p .b, ·)
  have recover (i) : read (code i) = e (w i) := by
    dsimp only [code]; split_ifs with h
    · rfl
    · exact Prod.ext ((loc i).resolve_left h).symm rfl
  have inj : Injective code := fun {i j} eq => w.injective <| e.injective <|
    (recover i).symm.trans ((congrArg read eq).trans (recover j))
  simpa only [Fintype.card_option, Fintype.card_sum, Fintype.card_fin] using
    Fintype.card_le_of_injective code inj

/-- The untruncated one-sided count in the regime `r ≤ t`. -/
theorem book_mark_fiber_lower (hG : (cycleGraph 4).Free G) (hrt : r ≤ t)
    (e : (book (Fin t)).Copy (blowUp G r)) :
    t - r + 2 ≤ Fintype.card {v : BookV (Fin t) // (e v).1 = (e .a).1} := by
  have h := book_center_budget hG e
  rw [Fintype.card_fin] at h
  omega

/-- Base image of a marked core line, i.e. of its own book's `.a`. -/
def markBase (e : (W k m t).Copy (blowUp G r)) (l : ML k) : V := (e (.inr (l,.a))).1

/-- Distinct line marks have disjoint private books. If two marks projected
together, one book would have to accommodate the other's mark-fibre spend. -/
theorem marks_injective (hG : (cycleGraph 4).Free G) (ht : 3*r < 2*(t+2))
    (e : (W k m t).Copy (blowUp G r)) : Injective (markBase e) := by
  classical
  intro l j heq
  by_contra hlj
  let E := e.comp (bookCopy (m := m) (t := t) j)
  let S := {v : BookV (Fin t) // (E v).1 = (E .a).1}
  let ex : S ↪ WV k m t := ⟨fun z => .inr (j,z.1), fun _ _ h =>
    Subtype.ext (Prod.mk.inj (Sum.inr.inj h)).2⟩
  have cap := book_capacity hG e (bookCopy l) ex (by
    intro z v eq
    exact hlj (Prod.mk.inj (Sum.inr.inj eq)).1.symm) (by
    intro z
    exact Or.inl (z.property.trans heq.symm))
  have low : t+2 ≤ Fintype.card S + r := by
    simpa only [Fintype.card_fin] using book_center_budget hG E
  simp only [Fintype.card_fin] at cap
  omega

end Books
/-- If the two seeds coincide, the target is either a seed or at the intersection
of two distinct marked lines already incident with their common image. -/
private abbrev forced (u v x : Point) : Prop :=
  x = u ∨ x = v ∨ ∃ l n : Line, l ≠ n ∧ flag x l = true ∧ flag x n = true ∧
    (flag u l = true ∨ flag v l = true) ∧ (flag u n = true ∨ flag v n = true)

private instance (u v x : Point) : Decidable (forced u v x) := by unfold forced; infer_instance

/-- This finite check involves just the given flag table, not the host. -/
private theorem split_seed_table (u v : Point) (hne : u ≠ v) :
    (forced u v .A ∧ forced u v .B) ∨ (forced u v .C ∧ forced u v .D) := by
  cases u <;> cases v <;> first | exact (hne rfl).elim | decide

/-- With all line labels distinct, equality of *any* two different rows forces
all seven rows to co-project. No separation between point and line labels. -/
theorem split_row_collapse (hG : (cycleGraph 4).Free G) (p : Point → V) (l : Line → V)
    (hil : Injective l) (hflag : ∀ i j, flag i j = true → G.Adj (p i) (l j))
    {u v : Point} (huv : u ≠ v) (heq : p u = p v) : ∀ x, p x = p .A := by
  have force {i j : Point} (h : p i = p j) (x : Point) (hx : forced i j x) : p x = p i := by
    rcases hx with rfl | rfl | ⟨a,b,hab,hxa,hxb,ha,hb⟩
    · rfl
    · exact h.symm
    · have hit (s : Line) (hs : flag i s = true ∨ flag j s = true) : G.Adj (p i) (l s) := by
        rcases hs with hs | hs
        · exact hflag _ _ hs
        · rw [h]; exact hflag _ _ hs
      exact (square_fold hG (hflag _ _ hxa) (hit a ha).symm (hit b hb) (hflag _ _ hxb).symm).resolve_right
        (hil.ne hab)
  have ab : p .A = p .B := by
    rcases split_seed_table u v huv with ⟨a,b⟩ | ⟨c,d⟩
    · exact (force heq _ a).trans (force heq _ b).symm
    · have cd := (force heq _ c).trans (force heq _ d).symm
      exact (force cd .A (by decide)).trans (force cd .B (by decide)).symm
  have ac := (force ab .C (by decide)).symm
  have finish : ∀ x, forced .A .B x ∨ forced .A .C x := by decide
  intro x
  rcases finish x with hx | hx
  · exact force ab x hx
  · exact force ac x hx

/-- Projection into an ordinary square-free base: the seven row images alone
form an injection, as do the eight contact images alone; all flags survive.
The two injections need not have disjoint ranges. -/
theorem project_split (hG : (cycleGraph 4).Free G) (ht : 3*r < 2*(t+2))
    (hf : r < 2*k*m) (e : (W k m t).Copy (blowUp G r)) :
    ∃ (row : Point ↪ V) (col : Line ↪ V), ∀ i j, flag i j = true → G.Adj (row i) (col j) := by
  let px (x : AP k m) := (e (.inl x)).1
  let row (i : Point) := px (.inl (.inl i))
  let col (j : Line) := markBase e (.inl (.inl j))
  have hm := marks_injective hG ht e
  have hc : Injective col := fun _ _ h => Sum.inl.inj (Sum.inl.inj (hm h))
  have inc {x : AP k m} {l : ML k} (h : coreInc x l) : G.Adj (px x) (markBase e l) :=
    e.toHom.map_adj (show (W k m t).Adj (.inl x) (.inr (l,.a)) from ⟨h,rfl⟩)
  have common {x y : AP k m} (l n : ML k) (hne : l ≠ n)
      (hxl : coreInc x l) (hyl : coreInc y l) (hyn : coreInc y n) (hxn : coreInc x n) :
      px x = px y :=
    (square_fold hG (inc hxl) (inc hyl).symm (inc hyn) (inc hxn).symm).resolve_right (hm.ne hne)
  have diamond (s : Flag) : row s.1.1 = px (.inl (.inr s)) :=
    common (.inl (.inr (s,false))) (.inl (.inr (s,true))) (by simp) rfl rfl rfl rfl
  have fan (i : FanIx k) (a : Fin m) : px (.inr (i,a)) = row (corner i.1) :=
    common (.inr (i,false)) (.inr (i,true)) (by simp) rfl rfl rfl rfl
  have routed (i : Point) (j : Line) (h : flag i j = true) : G.Adj (row i) (col j) := by
    let s : Flag := ⟨(i,j), h⟩
    rw [show row i = px (.inl (.inr s)) from diamond s]
    exact inc (l := .inl (.inl j)) rfl
  refine ⟨⟨row, ?_⟩, ⟨col,hc⟩, routed⟩
  intro i j hij
  by_contra hne
  have collapse := split_row_collapse hG row col hc routed hne hij
  let extPt (s : FanIx k × Fin m) : V × Fin r := e (.inl (.inr s))
  have same (s) : (extPt s).1 = row .A := (fan s.1 s.2).trans (collapse _)
  have inj : Injective (fun s => (extPt s).2) := by
    intro a b eq
    have h : extPt a = extPt b := Prod.ext ((same a).trans (same b).symm) eq
    exact Sum.inr.inj (Sum.inl.inj (e.injective h))
  have cap := Fintype.card_le_of_injective _ inj
  simp only [FanIx, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] at cap
  exact hf.not_ge cap

/-- Freeness holds for the actual polarity in characteristic two. Applying
mere ordinary `P`-freeness here would incorrectly assume cross-role separation. -/
theorem guest_polarity_free (K : Type*) [Field K] [CharP K 2] (k : ℕ) (hk : 0 < k) :
    (guest k).Free (blowUp (polarity K) (fiberSize k)) := by
  rintro ⟨e⟩
  have ht : 3 * fiberSize k < 2 * (pages k + 2) := by unfold fiberSize pages; omega
  have hf : fiberSize k < 2*k*extra k := by unfold fiberSize extra; nlinarith only [hk]
  obtain ⟨row,col,flags⟩ := project_split polarity_C4_free ht hf e
  exact split_not_realizable row col (fun i j h => (flags i j h).2)

section Counting
open scoped Classical

/-- In the full uniform blowup each neighboring base vertex supplies all `r`
clone slots, with no edges in a single fibre. -/
theorem blowUp_degree [Fintype V] (G : SimpleGraph V) (r : ℕ) (x : V × Fin r) :
    (blowUp G r).degree x = r * G.degree x.1 := by
  classical
  have hn : (blowUp G r).neighborFinset x = G.neighborFinset x.1 ×ˢ (univ : Finset (Fin r)) := by
    ext y
    simp only [mem_neighborFinset, mem_product, mem_univ, and_true]
    rfl
  rw [← card_neighborFinset_eq_degree, hn, card_product, card_univ, Fintype.card_fin,
    card_neighborFinset_eq_degree, Nat.mul_comm]

/-- Exact edge scaling by handshaking on the ordinary, not doubled, graph. -/
theorem blowUp_edges [Fintype V] (G : SimpleGraph V) (r : ℕ) :
    #(blowUp G r).edgeFinset = r^2 * #G.edgeFinset := by
  classical
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  calc
    2 * #(blowUp G r).edgeFinset = ∑ x, (blowUp G r).degree x := by
      convert! (blowUp G r).sum_degrees_eq_twice_card_edges.symm
    _ = ∑ x : V, r^2 * G.degree x := by
      simp_rw [blowUp_degree]
      rw [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro x _
      rw [sum_const_nat (m := r * G.degree x) (fun _ _ => rfl)]
      simp [pow_two, mul_assoc]
    _ = r^2 * (2 * #G.edgeFinset) := by
      rw [← mul_sum]; congr 1; convert! G.sum_degrees_eq_twice_card_edges
    _ = _ := by ring

/-- Binary polarity witnesses on exactly `r q²` vertices for the actual guest,
where `q = 2^j` and `r = 4 k²`. -/
theorem binary_bound (k j : ℕ) (hk : 0 < k) (hj : 0 < j) :
    (fiberSize k)^2 * (2^j)^2 * ((2^j)-1) ≤
      2 * extremalNumber ((fiberSize k)*(2^j)^2) (guest k) := by
  classical
  let K := GaloisField 2 j
  let : Fintype K := Fintype.ofFinite _
  let r := fiberSize k
  have hq : Fintype.card K = 2^j := by
    rw [Fintype.card_eq_nat_card]; exact GaloisField.card 2 j hj.ne'
  have hn : Fintype.card ((K × K) × Fin r) = r*(2^j)^2 := by
    simp only [Fintype.card_prod, Fintype.card_fin, hq, pow_two]; ac_rfl
  calc
    r^2 * (2^j)^2 * ((2^j)-1) = r^2 * ((Fintype.card K)^2 * (Fintype.card K - 1)) := by
      rw [hq, mul_assoc]
    _ ≤ r^2 * (2 * #(polarity K).edgeFinset) := Nat.mul_le_mul_left _ (edge_lower K)
    _ = 2 * #(blowUp (polarity K) r).edgeFinset := by rw [blowUp_edges]; ring
    _ ≤ 2 * extremalNumber (r*(2^j)^2) (guest k) := by
      rw [← hn]
      exact Nat.mul_le_mul_left _ (card_edgeFinset_le_extremalNumber (guest_polarity_free K k hk))

/-- Two different contact books already supply two different spine edges,
independently of the number of pages or fans. -/
theorem w_two_edges_general (k m t : ℕ) : 2 ≤ #(W k m t).edgeFinset := by
  classical
  let mark (j : Line) : WV k m t := .inr (.inl (.inl j), .a)
  let tip (j : Line) : WV k m t := .inr (.inl (.inl j), .b)
  have mem (j : Line) : s(mark j, tip j) ∈ (W k m t).edgeFinset :=
    mem_edgeFinset.mpr ((mem_edgeSet (W k m t)).mpr ⟨rfl, by simp [book, bookArc]⟩)
  exact one_lt_card_iff.mpr ⟨_, _, mem .AB, mem .AC, by simp [mark, tip]⟩

/-- The nondegeneracy required by the extremal-number problem, on `guest k` itself. -/
theorem w_two_edges (k : ℕ) : 2 ≤ #(guest k).edgeFinset :=
  w_two_edges_general k (extra k) (pages k)

end Counting
end Erdos713.FanGuest
