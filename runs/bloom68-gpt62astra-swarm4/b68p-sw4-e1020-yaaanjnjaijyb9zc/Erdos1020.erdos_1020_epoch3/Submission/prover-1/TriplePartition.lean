import Submission.LayerReduction
import Submission.MaxPair

/-!
# An armed triple partition for the two-layer problem

On `3*s+2` vertices a shifted matching-free pair/triple system can be enlarged
until an earliest missing pair cannot be added, even together with all its
one-point extensions. A matching witnessing this obstruction tiles the complement
of the pair after its short edges are filled. The minimum of each resulting block
extends the hole to a triple. In fact the same assertion holds for *every* triple
in the enlarged family disjoint from the hole.
-/

namespace Erdos1020.TriplePartition
open Finset Shifts
open scoped FinsetFamily

/-- The hypotheses of the pair/triple case of `LayerReduction.TwoLayer`. -/
structure Admissible {n : ℕ} (k : ℕ) (L F : Finset (Finset (Fin n))) : Prop where
  pairs : (L : Set (Finset (Fin n))).Sized 2
  triples : (F : Set (Finset (Fin n))).Sized 3
  nested : ∂⁺ L ⊆ F
  noMatching : ¬ HasMatching (L ∪ F) k

/-- A two-vertex hole, partition of its complement, and a distinguished arm in each block. -/
structure Frame {s : ℕ} (L F : Finset (Finset (Fin (3*s+2)))) where
  hole : Finset (Fin (3*s+2))
  block : Fin s → Finset (Fin (3*s+2))
  arm : Fin s → Fin (3*s+2)
  hole_card : hole.card = 2
  hole_notMem : hole ∉ L
  hole_earliest : ∀ g : Finset (Fin (3*s+2)), g.card = 2 → g ∉ L →
    (∑ x ∈ hole, x.val) ≤ ∑ x ∈ g, x.val
  block_mem : ∀ i, block i ∈ F
  block_card : ∀ i, (block i).card = 3
  block_disjoint : Pairwise fun i j ↦ Disjoint (block i) (block j)
  hole_disjoint : ∀ i, Disjoint hole (block i)
  cover : univ.biUnion block = univ \ hole
  arm_mem : ∀ i, arm i ∈ block i
  arm_min : ∀ i x, x ∈ block i → arm i ≤ x
  arm_edge : ∀ i, insert (arm i) hole ∈ F
  edge_arm : ∀ e ∈ F, Disjoint hole e →
    ∃ b ∈ e, (∀ x ∈ e, b ≤ x) ∧ insert b hole ∈ F

/-- Fixed by every left shift if and only if every single-vertex lowering remains in the family. -/
theorem leftShifted_iff {n : ℕ} {F : Finset (Finset (Fin n))} :
    LeftShifted F ↔ ∀ e ∈ F, ∀ i j : Fin n, i < j → j ∈ e → i ∉ e →
      insert i (e.erase j) ∈ F := by
  classical
  have rep {e : Finset (Fin n)} {i j : Fin n} (hij : i < j) (hj : j ∈ e) (hi : i ∉ e) :
      UV.compress {i} {j} e = insert i (e.erase j) := by
    rw [UV.compress_of_disjoint_of_le (by simpa using hi) (by simpa using hj)]
    ext x; simp [sup_eq_union]; grind
  constructor
  · intro hs e he i j hij hj hi
    rw [← rep hij hj hi, ← (hs i j hij).eq]
    exact UV.compress_mem_compression he
  · intro h i j hij
    have closed (e : Finset (Fin n)) (he : e ∈ F) : UV.compress {i} {j} e ∈ F := by
      by_cases hj : j ∈ e
      · by_cases hi : i ∈ e
        · simpa [UV.compress, hi] using he
        · rw [rep hij hj hi]; exact h e he i j hij hj hi
      · simpa [UV.compress, hj] using he
    apply Finset.eq_of_subset_of_card_le _ (UV.card_compression _ _ _).ge
    intro e he
    rcases UV.mem_compression.mp he with h | ⟨-, b, hb, rfl⟩
    · exact h.1
    · exact closed b hb

private lemma shifted_union {n : ℕ} {A B : Finset (Finset (Fin n))}
    (hA : LeftShifted A) (hB : LeftShifted B) : LeftShifted (A ∪ B) := by
  apply leftShifted_iff.mpr
  intro e he i j hij hj hi
  exact mem_union.mpr ((mem_union.mp he).imp
    (fun h ↦ leftShifted_iff.mp hA e h i j hij hj hi)
    (fun h ↦ leftShifted_iff.mp hB e h i j hij hj hi))

private lemma shifted_upShadow {n : ℕ} {A : Finset (Finset (Fin n))}
    (hA : LeftShifted A) : LeftShifted (∂⁺ A) := by
  apply leftShifted_iff.mpr
  intro e he i j hij hj hi
  obtain ⟨t, ht, x, hx, rfl⟩ := mem_upShadow_iff.mp he
  have hit : i ∉ t := fun h ↦ hi (mem_insert_of_mem h)
  by_cases hjx : j = x
  · subst j; rw [erase_insert hx]; exact insert_mem_upShadow ht hit
  have hjt := (mem_insert.mp hj).resolve_left hjx
  have hx' : x ∉ insert i (t.erase j) := by
    simp [hx, show x ≠ i from fun h ↦ hi (h ▸ mem_insert_self x t)]
  rw [erase_insert_of_ne (Ne.symm hjx), insert_comm]
  exact insert_mem_upShadow (leftShifted_iff.mp hA t ht i j hij hjt hit) hx'

/-- Replacing one vertex by a genuinely earlier one lowers the index sum. -/
private lemma earlier {n : ℕ} {L : Finset (Finset (Fin n))} {g : Finset (Fin n)}
    (hc : g.card = 2) (hmin : ∀ d : Finset (Fin n), d.card = 2 → d ∉ L →
      (∑ x ∈ g, x.val) ≤ ∑ x ∈ d, x.val)
    {i j : Fin n} (hij : i < j) (hj : j ∈ g) (hi : i ∉ g) : insert i (g.erase j) ∈ L := by
  classical
  have hi' : i ∉ g.erase j := fun hh ↦ hi (mem_of_mem_erase hh)
  by_contra hn
  have h := hmin _ (by rw [card_insert_of_notMem hi', card_erase_of_mem hj, hc]) hn
  rw [sum_insert hi'] at h
  have := Finset.add_sum_erase g Fin.val hj
  have hlt : i.val < j.val := hij
  omega

private lemma shifted_insert_earliest {n : ℕ} {L : Finset (Finset (Fin n))} {g : Finset (Fin n)}
    (hL : LeftShifted L) (hc : g.card = 2)
    (hmin : ∀ d : Finset (Fin n), d.card = 2 → d ∉ L → (∑ x ∈ g, x.val) ≤ ∑ x ∈ d, x.val) :
    LeftShifted (insert g L) := by
  apply leftShifted_iff.mpr
  intro e he i j hij hj hi
  apply mem_insert_of_mem
  rcases mem_insert.mp he with rfl | he
  · exact earlier hc hmin hij hj hi
  · exact leftShifted_iff.mp hL e he i j hij hj hi

/-- A complete pair layer would already contain `s+1` disjoint pairs. -/
private lemma exists_missing {s : ℕ} {L F : Finset (Finset (Fin (3*s+2)))}
    (hno : ¬ HasMatching (L ∪ F) (s+1)) : ∃ g : Finset (Fin (3*s+2)), g.card = 2 ∧ g ∉ L := by
  classical
  by_contra! hall
  let T : Fin 2 × Fin (s+1) ↪ Fin (3*s+2) := finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb (by omega))
  let t (i : Fin (s+1)) : Fin 2 ↪ Fin (3*s+2) :=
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
    have hmem : t i 0 ∈ q i := mem_map.mpr ⟨0, mem_univ _, rfl⟩
    simp [he] at hmem
  apply hno
  refine ⟨univ.image q, ?_, by simp [card_image_of_injective _ hi], ?_⟩
  · intro e he; obtain ⟨i,-,rfl⟩ := mem_image.mp he
    exact mem_union_left _ (hall _ (by simp [q]))
  · intro e he f hf hef
    obtain ⟨i,-,rfl⟩ := mem_image.mp he; obtain ⟨j,-,rfl⟩ := mem_image.mp hf
    exact hd fun h ↦ hef (congrArg q h)

/-- Maximize the pair layer among shifted admissible supersystems. Adding an earliest missing
pair and its upper shadow would preserve shifting, so it must now create a matching. -/
private theorem exists_obstruction {s : ℕ} {L F : Finset (Finset (Fin (3*s+2)))}
    (h : Admissible (s+1) L F) (hL : LeftShifted L) (hF : LeftShifted F) :
    ∃ L' F' : Finset (Finset (Fin (3*s+2))), L ⊆ L' ∧ F ⊆ F' ∧ Admissible (s+1) L' F' ∧
      LeftShifted L' ∧ LeftShifted F' ∧ ∃ g : Finset (Fin (3*s+2)), g.card = 2 ∧ g ∉ L' ∧
        (∀ d : Finset _, d.card = 2 → d ∉ L' → (∑ x ∈ g, x.val) ≤ ∑ x ∈ d, x.val) ∧
        HasMatching (insert g L' ∪ (F' ∪ ∂⁺ (insert g L'))) (s+1) := by
  classical
  let C : Set (Finset (Finset (Fin (3*s+2))) × Finset (Finset (Fin (3*s+2)))) :=
    {p | L ⊆ p.1 ∧ F ⊆ p.2 ∧ Admissible (s+1) p.1 p.2 ∧ LeftShifted p.1 ∧ LeftShifted p.2}
  obtain ⟨⟨L', F'⟩, hc, hmax⟩ := Set.exists_max_image C (fun p ↦ p.1.card) C.toFinite
    ⟨(L,F), Subset.rfl, Subset.rfl, h, hL, hF⟩
  rcases hc with ⟨hLL,hFF,ha,hsL,hsF⟩
  let D : Set (Finset (Fin (3*s+2))) := {g | g.card = 2 ∧ g ∉ L'}
  obtain ⟨g, ⟨hcg, hng⟩, hmin⟩ := Set.exists_min_image D (fun g ↦ ∑ x ∈ g, x.val) D.toFinite
    (exists_missing ha.noMatching)
  have early := fun d hd hn ↦ hmin d (show d ∈ D from ⟨hd,hn⟩)
  refine ⟨L', F', hLL, hFF, ha, hsL, hsF, g, hcg, hng, early, ?_⟩
  by_contra hno
  let A := insert g L'
  let R := F' ∪ ∂⁺ A
  have hA : (A : Set (Finset (Fin (3*s+2)))).Sized 2 := by
    intro e he; rcases mem_insert.mp he with rfl | he
    · exact hcg
    · exact ha.pairs he
  have hR : (R : Set (Finset (Fin (3*s+2)))).Sized 3 := by
    intro e he; exact (mem_union.mp he).elim (fun h ↦ ha.triples h) (fun h ↦ hA.upShadow h)
  have hsA : LeftShifted A := shifted_insert_earliest hsL hcg early
  have hc' : (A,R) ∈ C := ⟨hLL.trans (subset_insert ..), hFF.trans subset_union_left,
    ⟨hA,hR,subset_union_right,hno⟩, hsA, shifted_union hsF (shifted_upShadow hsA)⟩
  have hle : A.card ≤ L'.card := hmax (A,R) hc'
  simp [A, card_insert_of_notMem hng] at hle

/-- Exactly one edge of the obstructing matching is new: new edges all contain the hole.
Deleting that edge gives an indexed matching of old edges outside the hole. -/
private theorem outside_matching {n s : ℕ} {L F : Finset (Finset (Fin n))} {g : Finset (Fin n)}
    (h : Admissible (s+1) L F) (hg : g.Nonempty)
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

/-- Fill all short traces of a matching outside a pair. The unused vertices of its complement
are in bijection with the short traces; assigning any such bijection gives the desired tiling. -/
private theorem fill_matching {s : ℕ} {L F : Finset (Finset (Fin (3*s+2)))}
    (h : Admissible (s+1) L F) {g : Finset (Fin (3*s+2))} (hcg : g.card = 2)
    (q : Fin s → Finset (Fin (3*s+2))) (hq : ∀ i, q i ∈ L ∪ F)
    (hdg : ∀ i, Disjoint g (q i)) (hd : Pairwise fun i j ↦ Disjoint (q i) (q j)) :
    ∃ p : Fin s → Finset (Fin (3*s+2)), (∀ i, p i ∈ F) ∧ (∀ i, Disjoint g (p i)) ∧
      (Pairwise fun i j ↦ Disjoint (p i) (p j)) ∧ univ.biUnion p = univ \ g := by
  classical
  let Q := univ.biUnion q
  let S := univ.filter fun i ↦ q i ∈ L
  let T := univ \ (g ∪ Q)
  have old (i : Fin s) (hi : i ∉ S) : q i ∈ F :=
    (mem_union.mp (hq i)).resolve_left fun hh ↦ hi (mem_filter.mpr ⟨mem_univ _, hh⟩)
  have cQ : Q.card = ∑ i, (q i).card := card_biUnion fun i _ j _ hh ↦ hd hh
  have count (i : Fin s) : (q i).card + (if q i ∈ L then 1 else 0) = 3 := by
    by_cases hi : q i ∈ L
    · simp [hi, h.pairs hi]
    · simp [hi, h.triples ((mem_union.mp (hq i)).resolve_left hi)]
  have balance : Q.card + S.card = 3*s := by
    rw [cQ, show S.card = ∑ i, (if q i ∈ L then 1 else 0 : ℕ) by simp [S], ← sum_add_distrib]
    simp [count, Nat.mul_comm]
  have dgQ : Disjoint g Q := (disjoint_biUnion_right ..).mpr fun i _ ↦ hdg i
  have cT : T.card = S.card := by
    rw [show T = univ \ (g ∪ Q) from rfl, card_sdiff_of_subset (subset_univ _),
      card_union_of_disjoint dgQ, hcg, card_univ, Fintype.card_fin]
    omega
  let f : S ≃ T := equivOfCardEq cT.symm
  let extra (i : Fin s) : Finset (Fin (3*s+2)) := if hi : i ∈ S then {(f ⟨i,hi⟩).val} else ∅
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
    simp [h.triples (hp _), Nat.mul_comm]

/-- If the minimum of a triple precedes a hole vertex, lowering that vertex gives a link pair.
Otherwise lower the other two vertices of the triple onto the hole by shiftedness. -/
private theorem min_extends {n : ℕ} {L F : Finset (Finset (Fin n))} (hs : LeftShifted F)
    (hu : (F : Set (Finset (Fin n))).Sized 3) (hup : ∂⁺ L ⊆ F) {g : Finset (Fin n)}
    (hc : g.card = 2) (hmin : ∀ d : Finset (Fin n), d.card = 2 → d ∉ L →
      (∑ x ∈ g, x.val) ≤ ∑ x ∈ d, x.val)
    {e : Finset (Fin n)} (he : e ∈ F) (hd : Disjoint g e) {b : Fin n} (hb : b ∈ e)
    (hfirst : ∀ x ∈ e, b ≤ x) : insert b g ∈ F := by
  classical
  have hbg : b ∉ g := disjoint_left.mp hd.symm hb
  by_cases small : ∃ a ∈ g, b < a
  · obtain ⟨a, ha, hba⟩ := small
    have hl := earlier hc hmin hba ha hbg
    have ha' : a ∉ insert b (g.erase a) := by simp [hba.ne']
    simpa only [insert_comm a b, insert_erase ha] using hup (insert_mem_upShadow hl ha')
  have hle (a : Fin n) (ha : a ∈ g) (x : Fin n) (hx : x ∈ e) : a < x := by
    have hab : a ≤ b := le_of_not_gt (fun h ↦ small ⟨a,ha,h⟩)
    exact lt_of_le_of_ne (hab.trans (hfirst x hx)) (disjoint_iff_ne.mp hd a ha x hx)
  have hc' : (e.erase b).card = 2 := by rw [card_erase_of_mem hb, hu he]
  obtain ⟨u,v,huv,her⟩ := card_eq_two.mp hc'
  obtain ⟨a,c,hac,hg⟩ := card_eq_two.mp hc
  have ha : a ∈ g := hg ▸ mem_insert_self _ _
  have hcg : c ∈ g := by simp [hg]
  have hu' : u ∈ e.erase b := by simp [her]
  have hv' : v ∈ e.erase b := by simp [her]
  have ⟨hub, hue⟩ := mem_erase.mp hu'
  have ⟨hvb, hve⟩ := mem_erase.mp hv'
  have hae : a ∉ e := disjoint_left.mp hd ha
  have hce : c ∉ e := disjoint_left.mp hd hcg
  have h1 := leftShifted_iff.mp hs e he a u (hle a ha u hue) hue hae
  have hv1 : v ∈ insert a (e.erase u) := mem_insert_of_mem (mem_erase.mpr ⟨huv.symm,hve⟩)
  have hc1 : c ∉ insert a (e.erase u) := by simp [hac.symm,hce]
  have h2 := leftShifted_iff.mp hs _ h1 c v (hle c hcg v hve) hv1 hc1
  have heq : e = {b,u,v} := (insert_erase hb).symm.trans (congrArg (insert b) her)
  convert h2 using 1
  ext x; simp only [heq, hg, mem_insert, mem_erase, mem_singleton]; grind

/-- **Armed partition, with containment.** If the input layers are already shifted,
both are contained in the output layers. The output is still admissible and shifted. -/
theorem exists_frame_of_shifted {s : ℕ} {L F : Finset (Finset (Fin (3*s+2)))}
    (h : Admissible (s+1) L F) (hL : LeftShifted L) (hF : LeftShifted F) :
    ∃ L' F' : Finset (Finset (Fin (3*s+2))), L ⊆ L' ∧ F ⊆ F' ∧ Admissible (s+1) L' F' ∧
      LeftShifted L' ∧ LeftShifted F' ∧ Nonempty (Frame L' F') := by
  obtain ⟨L',F',hLL,hFF,ha,hsL,hsF,g,hcg,hng,hmin,hm⟩ := exists_obstruction h hL hF
  obtain ⟨q,hq,hdg,hd⟩ := outside_matching ha (card_pos.mp (by omega : 0 < g.card)) hm
  obtain ⟨p,hp,hdgp,hdp,hcover⟩ := fill_matching ha hcg q hq hdg hd
  have hArm (e : Finset (Fin (3*s+2))) (he : e ∈ F') (hd : Disjoint g e) :
      ∃ b ∈ e, (∀ x ∈ e, b ≤ x) ∧ insert b g ∈ F' := by
    have hn : e.Nonempty := card_pos.mp (by rw [ha.triples he]; decide)
    let b := e.min' hn
    have hb : b ∈ e := e.min'_mem hn
    have hfirst (x : Fin (3*s+2)) (hx : x ∈ e) : b ≤ x := e.min'_le x hx
    exact ⟨b, hb, hfirst, min_extends hsF ha.triples ha.nested hcg hmin he hd hb hfirst⟩
  choose arm hmem hfirst hEdge using fun i ↦ hArm _ (hp i) (hdgp i)
  exact ⟨L',F',hLL,hFF,ha,hsL,hsF,⟨g,p,arm,hcg,hng,hmin,hp,fun i ↦ ha.triples (hp i),
    hdp,hdgp,hcover,hmem,hfirst,hEdge,hArm⟩⟩

/-- Without initial shiftedness, joint compression gives cardinality domination in each
layer (not literal containment). This is sufficient to carry an upper tradeoff back. -/
theorem exists_frame {s : ℕ} {L F : Finset (Finset (Fin (3*s+2)))}
    (h : Admissible (s+1) L F) :
    ∃ L' F' : Finset (Finset (Fin (3*s+2))), L.card ≤ L'.card ∧ F.card ≤ F'.card ∧
      Admissible (s+1) L' F' ∧ LeftShifted L' ∧ LeftShifted F' ∧ Nonempty (Frame L' F') := by
  obtain ⟨A,R,hA,hR,hAR,hM,hLA,hFR,hsA,hsR,-⟩ :=
    MaxPair.exists_shifted_saturated (by decide : 1 ≤ 3) L F h.pairs h.triples h.nested h.noMatching
  obtain ⟨L',F',hAL,hRF,rest⟩ := exists_frame_of_shifted (L:=A) (F:=R) ⟨hA,hR,hAR,hM⟩ hsA hsR
  exact ⟨L',F',hLA.trans (card_le_card hAL),hFR.trans (card_le_card hRF),rest⟩

/-- The numerical rank-three tradeoff tested only on shifted systems with an armed partition. -/
def FrameBound (s : ℕ) : Prop :=
  ∀ L F : Finset (Finset (Fin (3*s+2))), Admissible (s+1) L F → LeftShifted L → LeftShifted F →
    Frame L F → (2*s+2).choose 3 * L.card ≤ ((3*s+2).choose 3 - F.card) * Interpolate.B (3*s+2) s 2

/-- There is no loss in the original unshifted `TwoLayer` inequality in restricting to frames. -/
theorem twoLayer_iff_frameBound (s : ℕ) : LayerReduction.TwoLayer 3 (s+1) ↔ FrameBound s := by
  unfold LayerReduction.TwoLayer FrameBound
  rw [show 3*(s+1)-1 = 3*s+2 by omega, show s+1-1 = s by omega, show 3*s+2-s = 2*s+2 by omega]
  constructor
  · intro h L F ha _ _ _; exact h L F ha.pairs ha.triples ha.nested ha.noMatching
  · intro h L F hL hF hup hno
    obtain ⟨L',F',hLL,hFF,ha,hsL,hsF,⟨fr⟩⟩ := exists_frame (L:=L) (F:=F) ⟨hL,hF,hup,hno⟩
    exact (Nat.mul_le_mul_left _ hLL).trans ((h L' F' ha hsL hsF fr).trans
      (Nat.mul_le_mul_right _ (Nat.sub_le_sub_left hFF _)))

/-- A local matching on the hole and `I` blocks could be padded by all the other blocks.
In particular the subsystem on three blocks and the hole has no four-edge matching. -/
theorem Frame.noMatching_restrict {s : ℕ} {L F : Finset (Finset (Fin (3*s+2)))}
    (fr : Frame L F) (h : Admissible (s+1) L F) (I : Finset (Fin s)) :
    ¬ HasMatching ((L ∪ F).filter (· ⊆ fr.hole ∪ I.biUnion fr.block)) (I.card+1) := by
  classical
  rintro ⟨M, hM, hc, hd⟩
  let J := Iᶜ
  let N := J.image fr.block
  have hne (i : Fin s) : (fr.block i).Nonempty := card_pos.mp (by rw [fr.block_card]; decide)
  have hdisj {e : Finset (Fin (3*s+2))} (he : e ∈ M) {i : Fin s} (hi : i ∈ J) :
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

end Erdos1020.TriplePartition
