import Submission.RegularOffers
import Submission.StemGraph
import Submission.StrongHops

/-!
# One row of the anchored caterpillar from a least active path length

Thin an input fan in the retained stem graph until its leaves have a common
reservoir of rich neighbors. Embed one new fan in the previous graph; `m'` of
its leaves are output candidates and the other `c` stand for the naked terminals.
The size of the input buffer depends only on the clean path costs and `t`,
not the final taboo bound or the sizes of the new fan and the cutoff for routing.
-/
namespace Erdos571.SP
open Filter Finset SimpleGraph Spine

private theorem subfan {V : Type*} {M t : ℕ} (A : Fan V M) (T : Finset V)
    (hT : T ⊆ univ.map A.leaf) (hcard : T.card = t) :
    ∃ g : Fin t ↪ Fin M, ∀ i, A.leaf (g i) ∈ T := by
  classical
  let e := (T.equivFinOfCardEq hcard).symm
  have h (i : Fin t) : ∃ z : Fin M, A.leaf z = (e i).1 := by
    obtain ⟨z, _, hz⟩ := mem_map.mp (hT (e i).2)
    exact ⟨z,hz⟩
  choose g hg using h
  use ⟨g,fun i j hij => e.injective (Subtype.ext ((hg i).symm.trans ((congrArg A.leaf hij).trans (hg j))))⟩
  exact fun i => (hg i).symm ▸ (e i).2

private theorem fan_card_le {V : Type*} {m : ℕ} (A : Fan V m) : A.verts.card ≤ m+1 := by
  classical
  exact (card_insert_le ..).trans (Nat.add_le_add_right (card_image_le.trans_eq (Fintype.card_fin m)) _)

private theorem disjoint_fan {V : Type*} {m : ℕ} {D : Finset V} {A : Fan V m}
    (hh : A.hub ∉ D) (hl : ∀ i, A.leaf i ∉ D) : Disjoint A.verts D := by
  classical
  refine disjoint_left.mpr (fun x hx => ?_)
  rcases mem_insert.mp hx with rfl | hm
  · exact hh
  · obtain ⟨i, _, rfl⟩ := mem_image.mp hm
    exact hl i

/-- Once an active length and a starting shade have been found, the dense stem
refinement delivers a one-row strip, including the universal choice of output
thinning. Even `k` preserves the shade and odd `k` switches it. -/
theorem CleanSubseq.delivers {S : HostSeq} {b : Bool} {j k c t : ℕ}
    (P : CleanSubseq S j) (hs : P.StartsOn b) (hb : S.Bounded) (hD : Tendsto S.D atTop atTop)
    (hj : 2 ≤ j) (hjk : j ≤ k) (ht : 0 < t) :
    Delivers (P.stemRef hs hb hj).val b (if Even k then b else !b) k 1 c t := by
  classical
  let F := P.stemRef hs hb hj
  let R := stemRowCost P.A j P.C
  have hR : 0 < R := stemRowCost_pos P.A j P.C_pos
  let M := 2*R*t
  intro m' _
  refine ⟨M,le_mul_of_one_le_left (Nat.zero_le t) (by dsimp [R] at hR ⊢; omega : 1 ≤ 2*R),?_⟩
  intro Z
  let T := (2*R)^t
  have hT : 0 < T := Nat.pow_pos (Nat.mul_pos (by decide) hR)
  let B := offerBudget k c t m' Z
  let N := m'+c
  let L := 2*(N+1 + N*(B+1)*(k-j) + (Z+(M+1)) + t)*T
  filter_upwards [(hD.comp P.strict.tendsto_atTop).eventually (eventually_gt_atTop 0),
    eventually_gt_atTop L, eventually_ge_atTop (B+(k-j)+1)] with n hdeg hmass havoid
  intro A W hed hcol hAW hW
  let X := univ.map A.leaf
  have hX : X.card = M := by simp [X]
  have onX {p : Fin (S.n (P.σ n)) → Prop} (h : ∀ i, p (A.leaf i)) : ∀ a ∈ X, p a := by
    rintro _ ha
    obtain ⟨i, _, rfl⟩ := mem_map.mp ha
    exact h i
  obtain ⟨U,hUX,hU,Y,hY,hprop,hrich⟩ := P.stemRef_rectangle hs hb hj n A.hub X ht hX.ge
    (onX (p:=fun v => (F.val.G n).Adj A.hub v) hed) (onX (p:=fun v => S.color (P.σ n) v = b) hcol)
  obtain ⟨g,hg⟩ := subfan A U hUX hU
  let D := W ∪ A.verts
  have hDc : D.card ≤ Z+(M+1) := by
    refine (card_union_le ..).trans (Nat.add_le_add hW ?_)
    exact fan_card_le A
  have RR := StrongHopRectangle.of_pathEnds (S.proper _) hj (bounded_iff_maxDegree.mp hb _) hdeg hT
    (card_pos.mp (ht.trans_eq hU.symm)) (fun a ha => onX (p:=fun v => S.color (P.σ n) v = b) hcol a (hUX ha))
    hY hprop hrich
  have mass : 2*(N+1 + N*(B+1)*(k-j) + D.card + U.card)*T < n := by
    apply lt_of_le_of_lt _ hmass
    dsimp only [L]
    gcongr
    exact hU.le
  obtain ⟨w,leaf,hw,_,hadj,hfree,_,hcolor,hr⟩ := RR.star D N hjk mass havoid
  let K : Fan (Fin (S.n (P.σ n))) N := ⟨w, leaf, fun z => (hadj z).ne⟩
  have hK : Disjoint K.verts D := disjoint_fan hw hfree
  let f := Fin.castAddEmb (n:=m') c
  refine ⟨K.pick f, fun z => hadj (f z),fun z => hcolor (f z),
    disjoint_fan (fun hw' => hw (mem_union_left _ hw')) (fun i hi => hfree (f i) (mem_union_left _ hi)),?_⟩
  exact offers_of_rich_star_of_decidableEq A W g K (fun z => F.val.le n (hed z)) hAW hK hadj hW
    (fun l z => hr _ (hg l) z)

/-- One dense refinement supporting the unknown initial shade, for an even target length. -/
theorem exists_delivers_even {S : HostSeq} {j k c t : ℕ} (hb : S.Bounded)
    (hD : Tendsto S.D atTop atTop) (ha : S.Active j) (hi : ∀ l ∈ Ico 2 j, S.Inactive l)
    (hj : 2 ≤ j) (hjk : j ≤ k) (he : Even k) (ht : 0 < t) :
    ∃ A : S.Ref, ∃ b : Bool, Delivers A.val b b k 1 c t := by
  obtain ⟨P⟩ := exists_clean_subseq hb ha hi
  obtain ⟨b,Q,hs,_⟩ := P.exists_shore
  exact ⟨Q.stemRef hs hb hj,b,by simpa only [if_pos he] using Q.delivers (c:=c) hs hb hD hj hjk ht⟩

/-- One dense refinement supporting a prescribed initial shade at odd active and target lengths. -/
theorem exists_delivers_switching {S : HostSeq} {j k c t : ℕ} (hb : S.Bounded)
    (hD : Tendsto S.D atTop atTop) (ha : S.Active j) (hi : ∀ l ∈ Ico 2 j, S.Inactive l)
    (hj : 2 ≤ j) (hjk : j ≤ k) (ho : Odd k) (hoj : Odd j) (ht : 0 < t) (b : Bool) :
    ∃ A : S.Ref, Delivers A.val b (!b) k 1 c t := by
  obtain ⟨P⟩ := exists_clean_subseq hb ha hi
  obtain ⟨Q,hs,_⟩ := P.exists_prescribed_shore hoj b
  refine ⟨Q.stemRef hs hb hj, ?_⟩
  simpa only [if_neg (Nat.not_even_iff_odd.mpr ho)] using Q.delivers (c:=c) hs hb hD hj hjk ht

/-- Definitionally expanded `SequenceReduction.EvenStepCase`, without depending on the outer theorem. -/
theorem evenStepCase (n e : ℕ) (_hne : n+1 ≤ e) (m : ℕ) (_hm : 0 < m)
    (t : ℕ) (ht : 0 < t) (S : HostSeq) (hb : S.Bounded) (hd : S.Dense)
    (_hg : S.Grows ((e : ℝ) / (((m+1 : ℕ) : ℝ) * e + ((n+1 : ℕ) : ℝ))))
    (_hn : Tendsto S.n atTop atTop) (hD : Tendsto S.D atTop atTop) (j : ℕ) (hj : j ∈ Icc 2 (m+1))
    (hpersistent : ∀ F : S.Ref, F.out.Active j ∧ ∀ l ∈ Ico 2 j, F.out.Inactive l)
    (_hshort : m+1 < 2*j) (he : Even (m+1)) :
    ∃ A : S.Ref, ∃ b : Bool, Delivers A.val b b (m+1) 1 (e-n) t := by
  obtain ⟨ha,hi⟩ := hpersistent (HostSeq.Ref.id S hd)
  exact exists_delivers_even hb hD ha hi (mem_Icc.mp hj).1 (mem_Icc.mp hj).2 he ht

/-- Definitionally expanded `SequenceReduction.SwitchCase`, without depending on the outer theorem. -/
theorem switchCase (n e : ℕ) (_hne : n+1 ≤ e) (m : ℕ) (_hm : 0 < m)
    (t : ℕ) (ht : 0 < t) (S : HostSeq) (hb : S.Bounded) (hd : S.Dense)
    (_hg : S.Grows ((e : ℝ) / (((m+1 : ℕ) : ℝ) * e + ((n+1 : ℕ) : ℝ))))
    (_hn : Tendsto S.n atTop atTop) (hD : Tendsto S.D atTop atTop) (j : ℕ) (hj : j ∈ Icc 2 (m+1))
    (hpersistent : ∀ F : S.Ref, F.out.Active j ∧ ∀ l ∈ Ico 2 j, F.out.Inactive l)
    (_hshort : m+1 < 2*j) (ho : Odd (m+1)) (hoj : Odd j) (b : Bool) :
    ∃ A : S.Ref, Delivers A.val b (!b) (m+1) 1 (e-n) t := by
  obtain ⟨ha,hi⟩ := hpersistent (HostSeq.Ref.id S hd)
  exact exists_delivers_switching hb hD ha hi (mem_Icc.mp hj).1 (mem_Icc.mp hj).2 ho hoj ht b

end Erdos571.SP
