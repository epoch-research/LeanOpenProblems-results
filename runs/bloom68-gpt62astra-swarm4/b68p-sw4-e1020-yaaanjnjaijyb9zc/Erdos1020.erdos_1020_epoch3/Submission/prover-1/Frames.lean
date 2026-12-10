import Submission.TriplePartition

/-!
# Minimum-gap frames in arbitrary rank

On `r*s+(r-1)` vertices, any matching-free pair of consecutive layers with
full upper shadow is cardinality-dominated in **each** layer by a shifted pair
with a frame. The gap `H` minimizes the index sum among *all* missing short
edges. In particular, replacing a hole point by an earlier nonhole gives a
present short edge. Thus every hole point and every point of the outside link
of `H` precedes every nonhole nonlinker, in the **ambient** order. No assumption
about interleaving of the blocks is made.

The matching extraction and filling generalize `TriplePartition`. We first
maximize total size subject to the two separate cardinality floors, then use
`MaxPair` to get a shifted maximizer. Hence adjoining *any* missing short and
its upper shadow is obstructed, without a shiftedness hypothesis on the addition.
-/

namespace Erdos1020.Frames
open Finset Shifts
open scoped FinsetFamily

/-- Ambient vertices for `s` full blocks of size `r` and an `(r-1)`-vertex hole. -/
abbrev V (r s : ℕ) := Fin (r*s+(r-1))

/-- The two hypotheses on rank and the matching/shadow constraints of `TwoLayer`. -/
structure Admissible {n : ℕ} (r k : ℕ) (L R : Finset (Finset (Fin n))) : Prop where
  short : (L : Set (Finset (Fin n))).Sized (r-1)
  full : (R : Set (Finset (Fin n))).Sized r
  nested : ∂⁺ L ⊆ R
  noMatching : ¬ HasMatching (L ∪ R) k

/-- Full blocks partition the outside of an earliest missing short edge.
`arm i` denotes the *distinguished* arm (the minimum); other points in a block
can also be in the outside link. -/
structure Frame (r s : ℕ) (L R : Finset (Finset (V r s))) where
  rank_ge : 2 ≤ r
  hole : Finset (V r s)
  block : Fin s → Finset (V r s)
  arm : Fin s → V r s
  hole_card : hole.card = r-1
  hole_notMem : hole ∉ L
  hole_earliest : ∀ g : Finset (V r s), g.card = r-1 → g ∉ L →
    (∑ x ∈ hole, x.val) ≤ ∑ x ∈ g, x.val
  block_mem : ∀ i, block i ∈ R
  block_card : ∀ i, (block i).card = r
  block_disjoint : Pairwise fun i j ↦ Disjoint (block i) (block j)
  hole_disjoint : ∀ i, Disjoint hole (block i)
  cover : univ.biUnion block = univ \ hole
  arm_mem : ∀ i, arm i ∈ block i
  arm_min : ∀ i x, x ∈ block i → arm i ≤ x
  arm_edge : ∀ i, insert (arm i) hole ∈ R
  edge_arm : ∀ e ∈ R, Disjoint hole e →
    ∃ b ∈ e, (∀ x ∈ e, b ≤ x) ∧ insert b hole ∈ R

/-- Closure under replacing several vertices: all the new points are earlier
than all the removed ones. Only differences are compared, so common vertices
can occur anywhere. -/
theorem mem_of_lower {n : ℕ} {F : Finset (Finset (Fin n))} (hs : LeftShifted F)
    {e f : Finset (Fin n)} (he : e ∈ F) (hc : f.card = e.card)
    (hlt : ∀ x ∈ f, x ∉ e → ∀ y ∈ e, y ∉ f → x < y) : f ∈ F := by
  classical
  by_cases hsub : f ⊆ e
  · simpa only [eq_of_subset_of_card_le hsub hc.ge] using he
  obtain ⟨x, hxf, hxe⟩ := not_subset.mp hsub
  obtain ⟨y, hye, hyf⟩ := not_subset.mp (show ¬ e ⊆ f from
    fun h ↦ hsub (eq_of_subset_of_card_le h hc.le).ge)
  let q := insert x (e.erase y)
  have hxy := hlt x hxf hxe y hye hyf
  have hq : q ∈ F := TriplePartition.leftShifted_iff.mp hs e he x y hxy hye hxe
  have hcq : q.card = e.card := by
    simp [q, card_insert_of_notMem (show x ∉ e.erase y by simp [hxe]), card_erase_of_mem hye,
      Nat.sub_add_cancel (card_pos.mpr ⟨y,hye⟩)]
  apply mem_of_lower hs hq (hc.trans hcq.symm)
  intro a haf haq b hbq hbf
  apply hlt a haf _ b _ hbf
  · intro hae
    exact haq (mem_insert_of_mem (mem_erase.mpr ⟨fun h ↦ hyf (h ▸ haf), hae⟩))
  · exact mem_of_mem_erase ((mem_insert.mp hbq).resolve_left fun h ↦ hbf (h ▸ hxf))
termination_by (f \ e).card
decreasing_by
  apply card_lt_card
  refine (ssubset_iff_of_subset ?_).mpr ⟨x, mem_sdiff.mpr ⟨hxf,hxe⟩,
    fun hx ↦ (mem_sdiff.mp hx).2 (mem_insert_self ..)⟩
  intro a ha
  obtain ⟨haf,haq⟩ := mem_sdiff.mp ha
  exact mem_sdiff.mpr ⟨haf,fun hae ↦ haq (mem_insert_of_mem
    (mem_erase.mpr ⟨fun h ↦ hyf (h ▸ haf),hae⟩))⟩

/-- A single genuine lowering of an earliest missing short is present. -/
private lemma earlier {n d : ℕ} {L : Finset (Finset (Fin n))} {g : Finset (Fin n)}
    (hc : g.card = d) (hmin : ∀ f : Finset (Fin n), f.card = d → f ∉ L →
      (∑ x ∈ g, x.val) ≤ ∑ x ∈ f, x.val)
    {i j : Fin n} (hij : i < j) (hj : j ∈ g) (hi : i ∉ g) : insert i (g.erase j) ∈ L := by
  classical
  have hi' : i ∉ g.erase j := fun hh ↦ hi (mem_of_mem_erase hh)
  by_contra hn
  have hh := hmin _ (by rw [card_insert_of_notMem hi', card_erase_of_mem hj, ← hc,
    Nat.sub_add_cancel (card_pos.mpr ⟨j,hj⟩)]) hn
  rw [sum_insert hi'] at hh
  have := Finset.add_sum_erase g Fin.val hj
  have hlt : i.val < j.val := hij
  omega

private lemma extends_of_earlier {n d : ℕ} {L R : Finset (Finset (Fin n))} {g : Finset (Fin n)}
    (hup : ∂⁺ L ⊆ R) (hc : g.card = d) (hmin : ∀ f : Finset (Fin n), f.card = d → f ∉ L →
      (∑ x ∈ g, x.val) ≤ ∑ x ∈ f, x.val)
    {x a : Fin n} (ha : a ∈ g) (hx : x ∉ g) (hxa : x < a) : insert x g ∈ R := by
  have hl := earlier hc hmin hxa ha hx
  have ha' : a ∉ insert x (g.erase a) := by simp [hxa.ne']
  simpa only [insert_comm a x, insert_erase ha] using hup (insert_mem_upShadow hl ha')

/-- A complete short layer would already contain `s+1` disjoint short edges. -/
private lemma exists_missing {r s : ℕ} (hr : 2 ≤ r) {L F : Finset (Finset (V r s))}
    (hno : ¬ HasMatching (L ∪ F) (s+1)) : ∃ g : Finset (V r s), g.card = r-1 ∧ g ∉ L := by
  classical
  by_contra! hall
  let T : Fin (r-1) × Fin (s+1) ↪ V r s := finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb (by
    rw [Nat.mul_succ]; exact Nat.add_le_add_right (Nat.mul_le_mul_right s (Nat.sub_le r 1)) _))
  let t (i : Fin (s+1)) : Fin (r-1) ↪ V r s :=
    ⟨fun j ↦ T (j,i), fun _ _ h ↦ congrArg Prod.fst (T.injective h)⟩
  let q (i : Fin (s+1)) := univ.map (t i)
  have hd : Pairwise fun i j ↦ Disjoint (q i) (q j) := by
    intro i j hij; rw [disjoint_left]; intro x hx hy
    obtain ⟨a,-,rfl⟩ := mem_map.mp hx; obtain ⟨b,-,hh⟩ := mem_map.mp hy
    exact hij (congrArg Prod.snd (T.injective hh.symm))
  have hi : Function.Injective q := by
    intro i j h; by_contra hn
    have he : Disjoint (q i) (q j) := hd hn
    rw [← h, disjoint_self] at he
    have hmem : t i ⟨0, by omega⟩ ∈ q i := mem_map.mpr ⟨_, mem_univ _, rfl⟩
    simp [he] at hmem
  apply hno
  refine ⟨univ.image q, ?_, by simp [card_image_of_injective _ hi], ?_⟩
  · intro e he; obtain ⟨i,-,rfl⟩ := mem_image.mp he
    exact mem_union_left _ (hall _ (by simp [q]))
  · intro e he f hf hef
    obtain ⟨i,-,rfl⟩ := mem_image.mp he; obtain ⟨j,-,rfl⟩ := mem_image.mp hf
    exact hd fun h ↦ hef (congrArg q h)

/-- Strong saturation at the two cardinality floors: even an addition that is
not shifted must create a matching. We shall use this at the least missing short. -/
theorem exists_shifted_maximal {n r k : ℕ} (hr : 2 ≤ r) {L R : Finset (Finset (Fin n))}
    (h : Admissible r k L R) : ∃ A F : Finset (Finset (Fin n)),
      L.card ≤ A.card ∧ R.card ≤ F.card ∧ Admissible r k A F ∧ LeftShifted A ∧ LeftShifted F ∧
      (∀ g : Finset (Fin n), g.card = r-1 → g ∉ A →
        HasMatching (insert g A ∪ (F ∪ ∂⁺ (insert g A))) k) ∧
      (∀ e : Finset (Fin n), e.card = r → e ∉ F → HasMatching (A ∪ insert e F) k) := by
  classical
  let C : Set (Finset (Finset (Fin n)) × Finset (Finset (Fin n))) :=
    {p | L.card ≤ p.1.card ∧ R.card ≤ p.2.card ∧ Admissible r k p.1 p.2}
  obtain ⟨⟨X,Y⟩, ⟨hx,hy,hxy⟩, hmax⟩ := Set.exists_max_image C
    (fun p ↦ p.1.card + p.2.card) C.toFinite ⟨(L,R), le_rfl, le_rfl, h⟩
  obtain ⟨A,F,hA,hF,hAF,hno,hXA,hYF,hsA,hsF,hadd⟩ := MaxPair.exists_shifted_saturated
    (by omega : 1 ≤ r) X Y hxy.short hxy.full hxy.nested hxy.noMatching
  have hLA := hx.trans hXA
  have hRF := hy.trans hYF
  refine ⟨A,F,hLA,hRF,⟨hA,hF,hAF,hno⟩,hsA,hsF,?_,hadd⟩
  intro g hcg hng
  by_contra hn
  let A' := insert g A
  let F' := F ∪ ∂⁺ A'
  have hA' : (A' : Set (Finset (Fin n))).Sized (r-1) := by
    intro e he; rcases mem_insert.mp he with rfl | he
    · exact hcg
    · exact hA he
  have hF' : (F' : Set (Finset (Fin n))).Sized r := by
    intro e he; rcases mem_union.mp he with he | he
    · exact hF he
    · simpa only [Nat.sub_add_cancel (by omega : 1 ≤ r)] using hA'.upShadow he
  have hFF : F.card ≤ F'.card := card_le_card subset_union_left
  have hcomp : (A',F') ∈ C := ⟨hLA.trans (card_le_card (subset_insert ..)),
    hRF.trans hFF, ⟨hA',hF',subset_union_right,hn⟩⟩
  have hle : A'.card + F'.card ≤ X.card + Y.card := hmax (A',F') hcomp
  rw [show A'.card = A.card+1 from card_insert_of_notMem hng] at hle
  omega

/-- Exactly one edge of the obstructing matching is new: new edges all contain the hole.
Deleting that edge gives an indexed matching of old edges outside the hole. -/
private theorem outside_matching {n r s : ℕ} {L F : Finset (Finset (Fin n))} {g : Finset (Fin n)}
    (h : Admissible r (s+1) L F) (hg : g.Nonempty)
    (hm : HasMatching (insert g L ∪ (F ∪ ∂⁺ (insert g L))) (s+1)) :
    ∃ q : Fin s → Finset (Fin n), (∀ i, q i ∈ L ∪ F) ∧ (∀ i, Disjoint g (q i)) ∧
      Pairwise fun i j ↦ Disjoint (q i) (q j) := by
  classical
  obtain ⟨M, hM, hc, hd⟩ := hm
  have contains (e : Finset (Fin n)) (he : e ∈ M) (hn : e ∉ L ∪ F) : g ⊆ e := by
    rcases mem_union.mp (hM he) with hL | hR
    · rcases mem_insert.mp hL with rfl | hL
      · exact Subset.rfl
      · exact (hn (mem_union_left _ hL)).elim
    rcases mem_union.mp hR with hF | hs
    · exact (hn (mem_union_right _ hF)).elim
    obtain ⟨d, hd', x, hx, rfl⟩ := mem_upShadow_iff.mp hs
    rcases mem_insert.mp hd' with rfl | hL
    · exact subset_insert ..
    · exact (hn (mem_union_right _ (h.nested (insert_mem_upShadow hL hx)))).elim
  have hnot : ¬ M ⊆ L ∪ F := fun hsub ↦ h.noMatching ⟨M,hsub,hc,hd⟩
  obtain ⟨e, he, hn⟩ := not_subset.mp hnot
  have hge := contains e he hn
  let P := M.erase e
  have hcP : P.card = s := by simp [P, card_erase_of_mem he, hc]
  let idx := (P.equivFinOfCardEq hcP).symm
  let q (i : Fin s) : Finset (Fin n) := idx i
  have hq (i : Fin s) : q i ∈ P := (idx i).property
  have hdg (i : Fin s) : Disjoint g (q i) := by
    have hh := mem_erase.mp (hq i)
    exact (hd he hh.2 (Ne.symm hh.1)).mono_left hge
  refine ⟨q, ?_, hdg, ?_⟩
  · intro i; by_contra hn'
    have hgi := contains (q i) (mem_of_mem_erase (hq i)) hn'
    obtain ⟨x,hx⟩ := hg
    exact disjoint_left.mp (hdg i) hx (hgi hx)
  · intro i j hij
    apply hd (mem_of_mem_erase (hq i)) (mem_of_mem_erase (hq j))
    exact fun hh ↦ hij (idx.injective (Subtype.ext hh))

/-- Fill all short traces of a matching outside the hole. The unused vertices of its complement
are in bijection with the short traces; assigning any such bijection gives the desired tiling. -/
private theorem fill_matching {r s : ℕ} (hr : 2 ≤ r) {L F : Finset (Finset (V r s))}
    (h : Admissible r (s+1) L F) {g : Finset (V r s)} (hcg : g.card = r-1)
    (q : Fin s → Finset (V r s)) (hq : ∀ i, q i ∈ L ∪ F)
    (hdg : ∀ i, Disjoint g (q i)) (hd : Pairwise fun i j ↦ Disjoint (q i) (q j)) :
    ∃ p : Fin s → Finset (V r s), (∀ i, p i ∈ F) ∧ (∀ i, Disjoint g (p i)) ∧
      (Pairwise fun i j ↦ Disjoint (p i) (p j)) ∧ univ.biUnion p = univ \ g := by
  classical
  let Q := univ.biUnion q
  let S := univ.filter fun i ↦ q i ∈ L
  let T := univ \ (g ∪ Q)
  have old (i : Fin s) (hi : i ∉ S) : q i ∈ F :=
    (mem_union.mp (hq i)).resolve_left fun hh ↦ hi (mem_filter.mpr ⟨mem_univ _, hh⟩)
  have cQ : Q.card = ∑ i, (q i).card := card_biUnion fun i _ j _ hh ↦ hd hh
  have count (i : Fin s) : (q i).card + (if q i ∈ L then 1 else 0) = r := by
    by_cases hi : q i ∈ L
    · simp [hi, h.short hi, Nat.sub_add_cancel (by omega : 1 ≤ r)]
    · simp [hi, h.full ((mem_union.mp (hq i)).resolve_left hi)]
  have balance : Q.card + S.card = r*s := by
    rw [cQ, show S.card = ∑ i, (if q i ∈ L then 1 else 0 : ℕ) by simp [S], ← sum_add_distrib]
    simp [count, Nat.mul_comm]
  have dgQ : Disjoint g Q := (disjoint_biUnion_right ..).mpr fun i _ ↦ hdg i
  have cT : T.card = S.card := by
    rw [show T = univ \ (g ∪ Q) from rfl, card_sdiff_of_subset (subset_univ _),
      card_union_of_disjoint dgQ, hcg, card_univ, Fintype.card_fin]
    omega
  let f : S ≃ T := equivOfCardEq cT.symm
  let extra (i : Fin s) : Finset (V r s) := if hi : i ∈ S then {(f ⟨i,hi⟩).val} else ∅
  let p (i : Fin s) := q i ∪ extra i
  have subT (i : Fin s) : extra i ⊆ T := by
    intro x hx
    by_cases hi : i ∈ S
    · have hh : x = (f ⟨i,hi⟩).val := by simpa [extra,hi] using hx
      exact hh ▸ (f ⟨i,hi⟩).property
    · simp [extra,hi] at hx
  have subQ (i : Fin s) : q i ⊆ Q := subset_biUnion_of_mem q (mem_univ i)
  have dTU : Disjoint T (g ∪ Q) := sdiff_disjoint
  have deq (i j : Fin s) : Disjoint (extra i) (q j) :=
    dTU.mono (subT i) ((subQ j).trans subset_union_right)
  have dee : Pairwise fun i j ↦ Disjoint (extra i) (extra j) := by
    intro i j hij
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
    · simp only [extra, dif_pos hi, dif_pos hj, disjoint_singleton_left, mem_singleton]
      exact fun hh ↦ hij (congrArg Subtype.val (f.injective (Subtype.ext hh)))
    all_goals simp [extra,hi,hj]
  have hp (i : Fin s) : p i ∈ F := by
    by_cases hi : i ∈ S
    · let x := (f ⟨i,hi⟩).val
      have hx : x ∈ extra i := by simp [extra,hi,x]
      have hxi : x ∉ q i := disjoint_left.mp (deq i i) hx
      simpa [p, extra, hi, x] using h.nested (insert_mem_upShadow (mem_filter.mp hi).2 hxi)
    · simpa [p, extra, hi] using old i hi
  have hdgp (i : Fin s) : Disjoint g (p i) :=
    disjoint_union_right.mpr ⟨hdg i, dTU.symm.mono subset_union_left (subT i)⟩
  have hdp : Pairwise fun i j ↦ Disjoint (p i) (p j) := by
    intro i j hij
    exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨hd hij, (deq j i).symm⟩,
      disjoint_union_right.mpr ⟨deq i j, dee hij⟩⟩
  refine ⟨p, hp, hdgp, hdp, eq_of_subset_of_card_le ?_ ?_⟩
  · intro x hx
    obtain ⟨i,-,hi⟩ := mem_biUnion.mp hx
    exact mem_sdiff.mpr ⟨mem_univ _, disjoint_left.mp (hdgp i).symm hi⟩
  · rw [card_biUnion (fun i _ j _ hij ↦ hdp hij), card_sdiff_of_subset (subset_univ _), hcg]
    simp [h.full (hp _), Nat.mul_comm]

/-- The minimum of any disjoint full row is in the outside link. If it
precedes some hole point use a missing-short variation; otherwise lower all
other points of the full row onto the hole. -/
private theorem min_extends {n r : ℕ} (hr : 2 ≤ r) {L F : Finset (Finset (Fin n))}
    (hs : LeftShifted F) (hu : (F : Set (Finset (Fin n))).Sized r) (hup : ∂⁺ L ⊆ F)
    {g : Finset (Fin n)} (hc : g.card = r-1) (hmin : ∀ d : Finset (Fin n),
      d.card = r-1 → d ∉ L → (∑ x ∈ g, x.val) ≤ ∑ x ∈ d, x.val)
    {e : Finset (Fin n)} (he : e ∈ F) (hd : Disjoint g e) {b : Fin n} (hb : b ∈ e)
    (hfirst : ∀ x ∈ e, b ≤ x) : insert b g ∈ F := by
  have hbg : b ∉ g := disjoint_left.mp hd.symm hb
  by_cases small : ∃ a ∈ g, b < a
  · obtain ⟨a,ha,hba⟩ := small
    exact extends_of_earlier hup hc hmin ha hbg hba
  apply mem_of_lower hs he (by rw [card_insert_of_notMem hbg,hc,hu he]; omega)
  intro x hx hxe y hy _
  have hxg := (mem_insert.mp hx).resolve_left (fun h ↦ hxe (h ▸ hb))
  exact lt_of_le_of_ne ((le_of_not_gt (fun h ↦ small ⟨x,hxg,h⟩)).trans (hfirst y hy))
    (disjoint_iff_ne.mp hd x hxg y hy)

/-- **Variable-rank structural reduction.** The enlarged shifted layers
separately dominate the input sizes. The gap is an actual minimum-sum missing
short; the blocks cover its complement, even for `s = 0`. -/
theorem exists_frame {r s : ℕ} (hr : 2 ≤ r) {L F : Finset (Finset (V r s))}
    (h : Admissible r (s+1) L F) :
    ∃ L' F' : Finset (Finset (V r s)), L.card ≤ L'.card ∧ F.card ≤ F'.card ∧
      Admissible r (s+1) L' F' ∧ LeftShifted L' ∧ LeftShifted F' ∧ Nonempty (Frame r s L' F') := by
  classical
  obtain ⟨L',F',hLL,hFF,ha,hsL,hsF,hadd,-⟩ := exists_shifted_maximal hr h
  let D : Set (Finset (V r s)) := {g | g.card = r-1 ∧ g ∉ L'}
  obtain ⟨g, ⟨hcg,hng⟩, hmin⟩ := Set.exists_min_image D (fun g ↦ ∑ x ∈ g, x.val) D.toFinite
    (exists_missing hr ha.noMatching)
  have early d hd hn := hmin d (show d ∈ D from ⟨hd,hn⟩)
  obtain ⟨q,hq,hdg,hd⟩ := outside_matching ha (card_pos.mp (by omega : 0 < g.card)) (hadd g hcg hng)
  obtain ⟨p,hp,hdgp,hdp,hcover⟩ := fill_matching hr ha hcg q hq hdg hd
  have hArm (e : Finset (V r s)) (he : e ∈ F') (hd : Disjoint g e) :
      ∃ b ∈ e, (∀ x ∈ e, b ≤ x) ∧ insert b g ∈ F' := by
    have hn : e.Nonempty := card_pos.mp (by rw [ha.full he]; omega)
    let b := e.min' hn
    have hb : b ∈ e := e.min'_mem hn
    have hfirst (x : V r s) (hx : x ∈ e) : b ≤ x := e.min'_le x hx
    exact ⟨b, hb, hfirst, min_extends hr hsF ha.full ha.nested hcg early he hd hb hfirst⟩
  choose arm hmem hfirst hEdge using fun i ↦ hArm _ (hp i) (hdgp i)
  exact ⟨L',F',hLL,hFF,ha,hsL,hsF,⟨hr,g,p,arm,hcg,hng,early,hp,fun i ↦ ha.full (hp i),
    hdp,hdgp,hcover,hmem,hfirst,hEdge,hArm⟩⟩

/-- The critical two-layer inequality tested only on shifted systems with a frame. -/
def FrameBound (r s : ℕ) : Prop :=
  ∀ L F : Finset (Finset (V r s)), Admissible r (s+1) L F → LeftShifted L → LeftShifted F →
    Frame r s L F → (r*s+(r-1)-s).choose r * L.card ≤
      ((r*s+(r-1)).choose r - F.card) * Interpolate.B (r*s+(r-1)) s (r-1)

/-- This restriction of `TwoLayer` loses nothing for any full rank at least two. -/
theorem twoLayer_iff_frameBound (r s : ℕ) (hr : 2 ≤ r) :
    LayerReduction.TwoLayer r (s+1) ↔ FrameBound r s := by
  unfold LayerReduction.TwoLayer FrameBound
  rw [show r*(s+1)-1 = r*s+(r-1) by rw [Nat.mul_succ]; omega, show s+1-1 = s by omega]
  constructor
  · intro h L F ha _ _ _; exact h L F ha.short ha.full ha.nested ha.noMatching
  · intro h L F hL hF hup hno
    obtain ⟨L',F',hLL,hFF,ha,hsL,hsF,⟨fr⟩⟩ := exists_frame hr (L:=L) (F:=F) ⟨hL,hF,hup,hno⟩
    exact (Nat.mul_le_mul_left _ hLL).trans ((h L' F' ha hsL hsF fr).trans
      (Nat.mul_le_mul_right _ (Nat.sub_le_sub_left hFF _)))

/-- A local matching on the hole and `I` blocks could be padded by all the other blocks.
Any selected `t` blocks and the hole thus exclude `(t+1)`-matchings. -/
theorem Frame.noMatching_restrict {r s : ℕ} {L F : Finset (Finset (V r s))}
    (fr : Frame r s L F) (h : Admissible r (s+1) L F) (I : Finset (Fin s)) :
    ¬ HasMatching ((L ∪ F).filter (· ⊆ fr.hole ∪ I.biUnion fr.block)) (I.card+1) := by
  classical
  rintro ⟨M, hM, hc, hd⟩
  let J := Iᶜ
  let N := J.image fr.block
  have hne (i : Fin s) : (fr.block i).Nonempty := card_pos.mp (by rw [fr.block_card]; have := fr.rank_ge; omega)
  have hdisj {e : Finset (V r s)} (he : e ∈ M) {i : Fin s} (hi : i ∈ J) :
      Disjoint e (fr.block i) := by
    have hi' : i ∉ I := mem_compl.mp hi
    apply Disjoint.mono_left (mem_filter.mp (hM he)).2
    exact disjoint_union_left.mpr ⟨fr.hole_disjoint i, (disjoint_biUnion_left ..).mpr
      (fun j hj ↦ fr.block_disjoint (fun hji ↦ hi' (hji ▸ hj)))⟩
  have hi : Function.Injective fr.block := by
    intro i j hij
    by_contra hneij
    have hh : Disjoint (fr.block i) (fr.block j) := fr.block_disjoint hneij
    rw [← hij, disjoint_self] at hh
    exact (hne i).ne_empty hh
  have hNM : Disjoint M N := by
    rw [disjoint_left]; intro e he hen
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hen
    exact (hne i).ne_empty (disjoint_self.mp (hdisj he hi))
  apply h.noMatching
  refine ⟨M ∪ N, ?_, ?_, ?_⟩
  · apply union_subset (hM.trans (filter_subset ..))
    intro e he; obtain ⟨i,_,rfl⟩ := mem_image.mp he; exact mem_union_right _ (fr.block_mem i)
  · rw [card_union_of_disjoint hNM,hc,show N.card = J.card from card_image_of_injective _ hi]
    have hI : I.card ≤ s := by simpa using I.card_le_univ
    simp [J, card_compl]; omega
  · intro e he f hf hef
    rcases mem_union.mp he with he | he <;> rcases mem_union.mp hf with hf | hf
    · exact hd he hf hef
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp hf; exact hdisj he hi
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp he; exact (hdisj hf hi).symm
    · obtain ⟨i,_,rfl⟩ := mem_image.mp he; obtain ⟨j,_,rfl⟩ := mem_image.mp hf
      exact fr.block_disjoint (fun h ↦ hef (congrArg fr.block h))

namespace Frame
variable {r s : ℕ} {L F : Finset (Finset (V r s))} (fr : Frame r s L F)

/-- Outside points which extend the gap. These include all distinguished arms. -/
def IsLink (x : V r s) : Prop := x ∉ fr.hole ∧ insert x fr.hole ∈ F

theorem arm_isLink (i : Fin s) : fr.IsLink (fr.arm i) :=
  ⟨disjoint_left.mp (fr.hole_disjoint i).symm (fr.arm_mem i), fr.arm_edge i⟩

/-- Thus the chosen hole also minimizes the gap sum over all matchings of
`s` full rows: the gap of any such matching cannot itself be a short row. -/
theorem hole_earliest_matching (ha : Admissible r (s+1) L F) {g : Finset (V r s)}
    (hc : g.card = r-1) (hm : HasMatching (F.filter (Disjoint g ·)) s) :
    (∑ x ∈ fr.hole, x.val) ≤ ∑ x ∈ g, x.val := by
  apply fr.hole_earliest _ hc
  intro hg
  obtain ⟨M,hM,hcM,hd⟩ := hm
  have hgM : g ∉ M := by
    intro h; have := ha.full (mem_filter.mp (hM h)).1; have := fr.rank_ge; omega
  apply ha.noMatching
  refine ⟨insert g M,insert_subset (mem_union_left _ hg)
    (hM.trans ((filter_subset ..).trans subset_union_right)),by rw [card_insert_of_notMem hgM,hcM],?_⟩
  rw [coe_insert,Set.pairwiseDisjoint_insert_of_notMem hgM]
  exact ⟨hd,fun _ he ↦ (mem_filter.mp (hM he)).2⟩

/-- One distinguished center per block, with no coincidences. -/
theorem arm_injective : Function.Injective fr.arm := by
  intro i j h
  by_contra hn
  exact disjoint_left.mp (fr.block_disjoint hn) (fr.arm_mem i) (h ▸ fr.arm_mem j)

def centers : Finset (V r s) := univ.image fr.arm

@[simp] theorem centers_card : fr.centers.card = s := by
  rw [centers,card_image_of_injective _ fr.arm_injective,card_univ,Fintype.card_fin]

/-- The earliest-short variation, before using the upper shadow. -/
theorem earlier_short {h x : V r s} (hh : h ∈ fr.hole) (hx : x ∉ fr.hole) (hlt : x < h) :
    insert x (fr.hole.erase h) ∈ L := earlier fr.hole_card fr.hole_earliest hlt hh hx

/-- No nonhole point can be both earlier than a hole point and missing from the link. -/
theorem isLink_of_lt_hole (ha : Admissible r (s+1) L F) {h x : V r s}
    (hh : h ∈ fr.hole) (hx : x ∉ fr.hole) (hlt : x < h) : fr.IsLink x :=
  ⟨hx, extends_of_earlier ha.nested fr.hole_card fr.hole_earliest hh hx hlt⟩

/-- The link is an initial segment *among nonholes*, by a shift fixing `H`. -/
theorem isLink_of_lt (hsF : LeftShifted F) {a x : V r s} (ha : fr.IsLink a)
    (hx : x ∉ fr.hole) (hlt : x < a) : fr.IsLink x := by
  have hh := TriplePartition.leftShifted_iff.mp hsF _ ha.2 x a hlt (mem_insert_self ..)
    (by simp [hx,hlt.ne])
  exact ⟨hx, by rwa [erase_insert ha.1] at hh⟩

/-- Every hole point and every linker (not just the distinguished minima) is
strictly earlier in the global order than every nonhole nonlinker. -/
theorem lt_of_not_link (ha : Admissible r (s+1) L F) (hsF : LeftShifted F)
    {a x : V r s} (ha' : a ∈ fr.hole ∨ fr.IsLink a) (hx : x ∉ fr.hole) (hn : ¬ fr.IsLink x) :
    a < x := by
  rcases lt_trichotomy a x with h | rfl | h
  · exact h
  · exact (ha'.elim hx hn).elim
  · exact (hn (ha'.elim (fun hh ↦ fr.isLink_of_lt_hole ha hh hx h)
      (fun hl ↦ fr.isLink_of_lt hsF hl hx h))).elim

/-- Only one outside-link point in each indicated block. Since its minimum is
always a linker, this is the local all-ones profile, without any conditions on
the other blocks. -/
def OneArm (I : Finset (Fin s)) : Prop :=
  ∀ i ∈ I, ∀ x ∈ fr.block i, insert x fr.hole ∈ F → x = fr.arm i

/-- In particular every hole point and EVERY global block minimum precedes
any nondistinguished point in a one-arm block of a canonical panel. -/
theorem oneArm_lt (ha : Admissible r (s+1) L F) (hsF : LeftShifted F)
    {I : Finset (Fin s)} (hone : fr.OneArm I) {i : Fin s} (hi : i ∈ I)
    {a x : V r s} (ha' : a ∈ fr.hole ∨ ∃ j, a = fr.arm j) (hx : x ∈ fr.block i)
    (hn : x ≠ fr.arm i) : a < x := by
  apply fr.lt_of_not_link ha hsF (ha'.imp_right (fun ⟨j,hj⟩ ↦ hj ▸ fr.arm_isLink j))
    (disjoint_left.mp (fr.hole_disjoint i).symm hx)
  exact fun hh ↦ hn (hone i hi x hx hh.2)

/-- Stronger than the disjoint-row conclusion: **every** positive row, even
one meeting the hole, contains an outside linker. Otherwise, in the short case
lower to the hole, and in the full case keep one nonhole point and lower to
its forbidden extension of the hole. -/
theorem hits_link (ha : Admissible r (s+1) L F) (hsL : LeftShifted L) (hsF : LeftShifted F)
    {e : Finset (V r s)} (he : e ∈ L ∪ F) : ∃ x ∈ e, fr.IsLink x := by
  by_contra! hn
  have order {a b : V r s} (haa : a ∈ fr.hole) (hb : b ∈ e) (hbh : b ∉ fr.hole) : a < b :=
    fr.lt_of_not_link ha hsF (Or.inl haa) hbh (hn b hb)
  rcases mem_union.mp he with he | he
  · apply fr.hole_notMem
    exact mem_of_lower hsL he (fr.hole_card.trans (ha.short he).symm) (fun _ h _ _ ↦ order h)
  · have hr := fr.rank_ge
    obtain ⟨x,hxe,hxh⟩ := not_subset.mp (show ¬ e ⊆ fr.hole by
      intro h; have := card_le_card h; rw [ha.full he,fr.hole_card] at this; omega)
    apply hn x hxe
    refine ⟨hxh, mem_of_lower hsF he (by rw [card_insert_of_notMem hxh,fr.hole_card,ha.full he]; omega) ?_⟩
    intro a hax hae b hbe hb
    exact order ((mem_insert.mp hax).resolve_left (fun h ↦ hae (h ▸ hxe))) hbe
      (fun hh ↦ hb (mem_insert_of_mem hh))

/-- Hence in a canonical panel all local positive rows are in its center star. -/
theorem hits_arm_of_oneArm (ha : Admissible r (s+1) L F) (hsL : LeftShifted L) (hsF : LeftShifted F)
    {I : Finset (Fin s)} (hone : fr.OneArm I) {e : Finset (V r s)} (he : e ∈ L ∪ F)
    (hsub : e ⊆ fr.hole ∪ I.biUnion fr.block) : ∃ i ∈ I, fr.arm i ∈ e := by
  obtain ⟨x,hxe,hx⟩ := fr.hits_link ha hsL hsF he
  obtain ⟨i,hi,hxi⟩ := mem_biUnion.mp ((mem_union.mp (hsub hxe)).resolve_left hx.1)
  exact ⟨i,hi,hone i hi x hxi hx.2 ▸ hxe⟩

end Frame
end Erdos1020.Frames
