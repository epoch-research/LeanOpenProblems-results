import Submission.AnchorTypes

/-! # Assembling a complete anchored system from rich pairs

The two classes of the auxiliary relation are finite sets of vertices of the same graph;
they need not be disjoint. Fresh vertices and disjointness are always tested in the host graph.
-/

namespace Erdos571.Anchor

open Finset

namespace RichAssembly

variable {V : Type*}

/-- Greedy packing with a finite budget: each request must be satisfiable after excluding
all the vertices in the original forbidden set and all previously chosen blocks. -/
private theorem pack {I C : Type*} [DecidableEq V] [Nonempty C]
    (T : Finset I) (base : Finset V) (b : ℕ) (blk : C → Finset V) (P : I → C → Prop)
    (hcard : ∀ c, (blk c).card ≤ b)
    (supply : ∀ i ∈ T, ∀ S : Finset V, S.card ≤ base.card + T.card * b →
      ∃ c, P i c ∧ Disjoint (blk c) S) :
    ∃ f : I → C, (∀ i ∈ T, P i (f i) ∧ Disjoint (blk (f i)) base) ∧
      ∀ i ∈ T, ∀ k ∈ T, i ≠ k → Disjoint (blk (f i)) (blk (f k)) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨fun _ => Classical.arbitrary C, by simp, by simp⟩
  | @insert a T ha ih =>
    have hle : T.card * b ≤ (insert a T).card * b := by
      gcongr; exact subset_insert _ _
    obtain ⟨f, hf, hpair⟩ := ih fun i hi S hS =>
      supply i (mem_insert_of_mem hi) S (by omega)
    let U := T.biUnion (fun i => blk (f i))
    have hU : U.card ≤ T.card * b := card_biUnion_le_card_mul _ _ _ (fun i _ => hcard _)
    have hS := card_union_le base U
    obtain ⟨c, hc, hdis⟩ := supply a (mem_insert_self ..) (base ∪ U) (by omega)
    obtain ⟨hbase, hrest⟩ := disjoint_union_right.mp hdis
    have hcross (i : I) (hi : i ∈ T) : Disjoint (blk c) (blk (f i)) :=
      hrest.mono_right (fun _ hg => mem_biUnion.mpr ⟨i, hi, hg⟩)
    refine ⟨Function.update f a c, ?_, ?_⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · simpa using And.intro hc hbase
      · have hia : i ≠ a := ne_of_mem_of_not_mem hi ha
        simpa [Function.update_of_ne hia] using hf i hi
    · intro i hi k hk hik
      by_cases hia : i = a
      · subst i
        have hk' := (mem_insert.mp hk).resolve_left hik.symm
        simpa [Function.update_of_ne hik.symm] using hcross k hk'
      · have hi' := (mem_insert.mp hi).resolve_left hia
        by_cases hka : k = a
        · subst k
          simpa [Function.update_of_ne hia] using (hcross i hi').symm
        · have hk' := (mem_insert.mp hk).resolve_left hka
          simpa [Function.update_of_ne hia, Function.update_of_ne hka] using hpair i hi' k hk' hik

/-- Index some `m` distinct elements of a sufficiently large finset. -/
private theorem indexSet {I : Type*} {D : Finset I} {m : ℕ} (h : m ≤ D.card) :
    ∃ f : Fin m ↪ I, ∀ i, f i ∈ D := by
  let g := (Fin.castLEEmb h).trans D.equivFin.symm.toEmbedding
  exact ⟨g.trans (Function.Embedding.subtype _), fun i => (g i).property⟩

/-- A tail contributes every vertex except its common right endpoint (the first vertex). -/
private def tailBlock [DecidableEq V] {n : ℕ} (q : Seq V n) : Finset V :=
  univ.image (fun i : Fin n => q i.succ)

private theorem tailBlock_card [DecidableEq V] {n : ℕ} (q : Seq V n) :
    (tailBlock q).card ≤ n := by simpa [tailBlock] using
  (card_image_le (s := (univ : Finset (Fin n))) (f := fun i => q i.succ))

private theorem mem_tailBlock [DecidableEq V] {n : ℕ} (q : Seq V n) {i : Fin (n+1)}
    (hi : 0 < i.val) : q i ∈ tailBlock q := by
  refine mem_image.mpr ⟨⟨i.val-1, by have := i.isLt; omega⟩, mem_univ _, ?_⟩
  exact congrArg q (Fin.ext (by change i.val-1+1 = i.val; omega))

/-- From this side of the core, exactly `n` steps lead to the rich (`Y`) side. -/
private def side (Y Z : Finset V) (n : ℕ) := if n % 2 = 0 then Y else Z

open Classical in
/-- Neighbors in the actual two-copy relation, in the direction toward `side Y Z k`. -/
private noncomputable def coreNeighbors (Y Z : Finset V) (R : V → V → Prop) (k : ℕ) (a : V) :=
  if k % 2 = 0 then Y.filter (fun y => R y a) else Z.filter (R a)

open Classical in
private theorem coreDegree (G : SimpleGraph V) (Y Z : Finset V) (R : V → V → Prop) (M : ℕ)
    (hR : ∀ y ∈ Y, ∀ z ∈ Z, R y z → G.Adj y z)
    (hY : ∀ y ∈ Y, M ≤ (Z.filter (fun z => R y z)).card)
    (hZ : ∀ z ∈ Z, M ≤ (Y.filter (fun y => R y z)).card)
    (k : ℕ) (a : V) (ha : a ∈ side Y Z (k+1)) :
    M ≤ (coreNeighbors Y Z R k a).card ∧
      ∀ b ∈ coreNeighbors Y Z R k a, b ∈ side Y Z k ∧ G.Adj a b := by
  by_cases he : k % 2 = 0
  · have hn : (k+1) % 2 ≠ 0 := by omega
    simp only [side, if_neg hn] at ha
    simp only [coreNeighbors, side, if_pos he]
    refine ⟨hZ a ha, fun y hy => ?_⟩
    obtain ⟨hy, hr⟩ := mem_filter.mp hy
    exact ⟨hy, (hR y hy a ha hr).symm⟩
  · have hn : (k+1) % 2 = 0 := by omega
    simp only [side, if_pos hn] at ha
    simp only [coreNeighbors, side, if_neg he]
    refine ⟨hY a ha, fun z hz => ?_⟩
    obtain ⟨hz, hr⟩ := mem_filter.mp hz
    exact ⟨hz, hR a ha z hz hr⟩

/-- Greedily grow a single simple tail from `a` to `Y`, avoiding `S` *after* position zero.
In particular the zero-length tail is allowed, even if `a ∈ S`. -/
private theorem growTail [DecidableEq V] (G : SimpleGraph V) (Y Z : Finset V) (M : ℕ)
    (N : ℕ → V → Finset V) (deg : ∀ k a, a ∈ side Y Z (k+1) →
      M ≤ (N k a).card ∧ ∀ b ∈ N k a, b ∈ side Y Z k ∧ G.Adj a b)
    (n : ℕ) (a : V) (ha : a ∈ side Y Z n) (S : Finset V) (hroom : S.card + n < M) :
    ∃ q : Seq V n, q.Steps G ∧ Function.Injective q ∧ q.first = a ∧ q.last ∈ Y ∧
      Disjoint (tailBlock q) S := by
  induction n generalizing a S with
  | zero =>
    refine ⟨fun _ => a, (fun i => i.elim0),
      fun i k _ => Fin.ext (by have := i.isLt; have := k.isLt; omega), rfl, ?_, ?_⟩
    · simpa [side, Seq.last] using ha
    · simp [tailBlock]
  | succ n ih =>
    have hins := card_insert_le a S
    obtain ⟨b, hb, hb'⟩ := exists_mem_notMem_of_card_lt_card
      (show (insert a S).card < (N n a).card by have := (deg n a ha).1; omega)
    obtain ⟨hb, hab⟩ := (deg n a ha).2 b hb
    obtain ⟨q, hq, hqi, hqb, hqy, hqs⟩ := ih b hb (insert a S) (by omega)
    change q 0 = b at hqb
    have hav : ∀ i, q i ∉ insert a S := by
      rw [Fin.forall_fin_succ]
      exact ⟨hqb ▸ hb', fun i => disjoint_left.mp hqs (mem_tailBlock q (i := i.succ) (by simp))⟩
    refine ⟨Fin.cons a q, ?_, ?_, ?_, ?_, ?_⟩
    · unfold Seq.Steps
      rw [Fin.forall_fin_succ]
      simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, Fin.castSucc_succ]
      exact ⟨hqb ▸ hab, hq⟩
    · apply Fin.cons_injective_of_injective _ hqi
      rintro ⟨i, hi⟩
      exact hav i (hi ▸ mem_insert_self ..)
    · simp [Seq.first]
    · simpa only [Seq.last, ← Fin.succ_last, Fin.cons_succ] using hqy
    · apply disjoint_left.mpr
      intro v hv hvS
      obtain ⟨i, _, rfl⟩ := mem_image.mp hv
      exact hav i (mem_insert_of_mem (by simpa only [Fin.cons_succ] using hvS))

open Classical in
/-- A row of rich pairs. Excluding `bad` costs at most half the guaranteed degree.
Double count the remaining pairs between `D` and `X ∖ bad`. -/
private theorem chooseRow {I : Type*} [DecidableEq V] (D : Finset I) (X bad : Finset V)
    (r : I → V → Prop) (H q : ℕ) (hH : 0 < H) (hX : 0 < X.card)
    (hbad : 2*H*bad.card ≤ X.card) (hD : (2*H)*q ≤ D.card)
    (hr : ∀ a ∈ D, X.card ≤ H * (X.filter (r a)).card) :
    ∃ x ∈ X, x ∉ bad ∧ q ≤ (D.filter (fun a => r a x)).card := by
  classical
  let E := X \ bad
  have hE : E.Nonempty := by
    have hb : bad.card < X.card := by nlinarith
    obtain ⟨x, hx, hx'⟩ := exists_mem_notMem_of_card_lt_card hb
    exact ⟨x, mem_sdiff.mpr ⟨hx, hx'⟩⟩
  have hdeg (a : I) (ha : a ∈ D) : X.card ≤ (2*H) * (E.filter (r a)).card := by
    have hfilter : (X.filter (r a) \ bad) = E.filter (r a) := by ext; simp [E, and_right_comm]
    have h := card_le_card_sdiff_add_card (s := X.filter (r a)) (t := bad)
    rw [hfilter] at h
    have hle := (hr a ha).trans (Nat.mul_le_mul_left H h)
    nlinarith only [hbad, hle]
  have hsum : D.card * X.card ≤ (2*H) * ∑ x ∈ E, (D.filter (fun i => r i x)).card := calc
    _ = ∑ _ ∈ D, X.card := by simp
    _ ≤ ∑ i ∈ D, (2*H) * (E.filter (r i)).card := sum_le_sum hdeg
    _ = _ := by
      rw [← mul_sum]
      exact congrArg ((2*H) * ·) (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
        (s := D) (t := E) r)
  have hle : E.card * q ≤ ∑ x ∈ E, (D.filter (fun i => r i x)).card := by
    have hEcard : E.card ≤ X.card := card_le_card sdiff_subset
    have h := Nat.mul_le_mul hD hEcard
    apply Nat.le_of_mul_le_mul_left (c := 2*H) _ (by omega)
    simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h.trans hsum
  obtain ⟨x, hx, hh⟩ := exists_le_of_sum_le (f := fun _ => q) hE (by simpa using hle)
  exact ⟨x, (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2, hh⟩

open Classical in
/-- At row `i` use only columns still common to the preceding rows. The loss per row is
at most a factor `2H`, and the newly chosen left vertex is excluded in subsequent rows. -/
private theorem rectangle {I : Type*} [DecidableEq V] (X : Finset V) (H : ℕ)
    (hH : 0 < H) (hX : 0 < X.card) (s t : ℕ) (D : Finset I) (bad : Finset V)
    (r : Fin s → I → V → Prop) (hD : (2*H)^s * t ≤ D.card)
    (hbad : 2*H*(bad.card+s) ≤ X.card)
    (hr : ∀ i a, a ∈ D → X.card ≤ H * (X.filter (r i a)).card) :
    ∃ l : Fin s ↪ V, ∃ d : Fin t ↪ I, (∀ i, l i ∈ X ∧ l i ∉ bad) ∧
      (∀ k, d k ∈ D) ∧ ∀ i k, r i (d k) (l i) := by
  classical
  induction s generalizing D bad with
  | zero =>
    obtain ⟨d, hd⟩ := indexSet (show t ≤ D.card by simpa using hD)
    exact ⟨⟨Fin.elim0, fun i => i.elim0⟩, d, fun i => i.elim0, hd, fun i => i.elim0⟩
  | succ s ih =>
    have hb := (Nat.mul_le_mul_left (2*H) (Nat.le_add_right bad.card (s+1))).trans hbad
    obtain ⟨x, hx, hxb, hD'⟩ := chooseRow D X bad (r 0) H ((2*H)^s*t) hH hX hb
      (by simpa only [pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hD)
      (hr 0)
    let D' := D.filter (fun a => r 0 a x)
    have hb' : (insert x bad).card + s ≤ bad.card + (s+1) := by
      have := card_insert_le x bad; omega
    obtain ⟨l, d, hl, hd, hgood⟩ := ih D' (insert x bad) (fun i => r i.succ) hD'
      ((Nat.mul_le_mul_left _ hb').trans hbad)
      (fun i a ha => hr i.succ a (mem_filter.mp ha).1)
    have hxl : x ∉ Set.range l := by
      rintro ⟨i, hi⟩; exact (hl i).2 (hi ▸ mem_insert_self ..)
    refine ⟨⟨Fin.cons x l, Fin.cons_injective_of_injective hxl l.injective⟩, d, ?_,
      fun k => (mem_filter.mp (hd k)).1, ?_⟩
    · rw [Fin.forall_fin_succ]
      exact ⟨⟨hx, hxb⟩, fun i => by
        simpa using And.intro (hl i).1 (fun (hm : l i ∈ bad) => (hl i).2 (mem_insert_of_mem hm))⟩
    · rw [Fin.forall_fin_succ]
      exact ⟨fun k => (mem_filter.mp (hd k)).2, fun i k => by simpa using hgood i k⟩

/-- The prefix `p` runs from the left endpoint to the join; `q` runs from the right
endpoint to the join. The vertex at position `j` is taken from `q`, including if `n=0`. -/
private def joined {j n : ℕ} (p : Seq V j) (q : Seq V n) : Seq V (j+n) :=
  fun i => if h : i.val < j then p ⟨i.val, by omega⟩ else q ⟨j+n-i.val, by omega⟩

private theorem joined_first {j n : ℕ} (p : Seq V j) (q : Seq V n) (hj : 0 < j) :
    (joined p q).first = p.first := by simp [Seq.first, joined, hj]

private theorem joined_last {j n : ℕ} (p : Seq V j) (q : Seq V n) :
    (joined p q).last = q.first := by simp [Seq.last, Seq.first, joined]

private theorem joined_steps {j n : ℕ} {G : SimpleGraph V} {p : Seq V j} {q : Seq V n}
    (hp : p.Steps G) (hq : q.Steps G) (he : p.last = q.last) : (joined p q).Steps G := by
  intro i
  have hi := i.isLt
  simp only [joined, Fin.val_castSucc, Fin.val_succ]
  by_cases h : i.val < j
  · rw [dif_pos h]
    by_cases h' : i.val+1 < j
    · rw [dif_pos h']; exact hp ⟨i.val, h⟩
    · rw [dif_neg h']
      let a : Fin j := ⟨i.val, h⟩
      have ha : a.succ = Fin.last j := Fin.ext (by change i.val+1=j; omega)
      have hb : (⟨j+n-(i.val+1), by omega⟩ : Fin (n+1)) = Fin.last n := Fin.ext (by dsimp; omega)
      rw [hb]
      have hadj := hp a
      rw [ha] at hadj
      change p (Fin.last j) = q (Fin.last n) at he
      exact he ▸ hadj
  · have h' : ¬ i.val+1 < j := by omega
    rw [dif_neg h, dif_neg h']
    let a : Fin n := ⟨j+n-(i.val+1), by omega⟩
    have ha : (⟨j+n-i.val, by omega⟩ : Fin (n+1)) = a.succ := Fin.ext (by dsimp [a]; omega)
    rw [ha]
    exact (hq a).symm

/-- Enumeration of precisely the internal positions used by `System.clean`. -/
private def mid {l : ℕ} (p : Seq V l) (k : Fin (l-1)) : V :=
  p ⟨k.val+1, by have := k.isLt; omega⟩

private theorem mem_ints [DecidableEq V] {j : ℕ} (p : Seq V j) {i : Fin (j+1)}
    (hpos : 0 < i.val) (hlt : i.val < j) : p i ∈ p.Ints :=
  mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hpos, hlt⟩, rfl⟩

private theorem ints_card [DecidableEq V] {j : ℕ} (p : Seq V j) : p.Ints.card ≤ j+1 := by
  exact (card_image_le.trans (card_filter_le ..)).trans_eq (by simp)

private theorem joined_mid_mem [DecidableEq V] {j n : ℕ} (p : Seq V j) (q : Seq V n)
    (k : Fin (j+n-1)) : mid (joined p q) k ∈ p.Ints ∪ tailBlock q := by
  have hk := k.isLt
  simp only [mid, joined]
  split
  · next h => exact mem_union_left _ (mem_ints p (by dsimp; omega) h)
  · exact mem_union_right _ (mem_tailBlock q (by dsimp; omega))

private theorem joined_mid_injective [DecidableEq V] {j n : ℕ} {p : Seq V j} {q : Seq V n}
    (hp : Function.Injective p) (hq : Function.Injective q) (hd : Disjoint p.Ints (tailBlock q)) :
    Function.Injective (mid (joined p q)) := by
  intro i k h
  have hi := i.isLt
  have hk := k.isLt
  simp only [mid, joined] at h
  split at h <;> rename_i hi' <;> split at h <;> rename_i hk'
  · have := congrArg Fin.val (hp h); exact Fin.ext (by dsimp at this; omega)
  · exact (disjoint_left.mp hd (mem_ints p (by dsimp; omega) hi')
      (h ▸ mem_tailBlock q (by dsimp; omega))).elim
  · exact (disjoint_left.mp hd (mem_ints p (by dsimp; omega) hk')
      (h ▸ mem_tailBlock q (by dsimp; omega))).elim
  · have := congrArg Fin.val (hq h); exact Fin.ext (by dsimp at this; omega)

/-- Turn the packed pieces into a `System`. `old ⊆ tails ⊆ base` are the sets reserved
at three successive stages: anchors and right vertices, tail blocks, and left vertices. -/
private theorem finish [DecidableEq V] {s t j n : ℕ} (hj : 0 < j) (G : SimpleGraph V)
    (w v : V) (hvw : v ≠ w) (x : Fin s ↪ V) (u : Fin t ↪ V)
    (hxa : ∀ i, G.Adj w (x i)) (hua : ∀ k, G.Adj v (u k)) (huw : ∀ k, u k ≠ w)
    (old tails base : Finset V) (hot : old ⊆ tails) (htb : tails ⊆ base)
    (hw : w ∈ old) (hv : v ∈ old) (hu : ∀ k, u k ∈ old)
    (hx : ∀ i, x i ∈ base ∧ x i ∉ tails)
    (q : Fin s × Fin t → Seq V n) (p : Fin s × Fin t → Seq V j)
    (hQ : ∀ a, (q a).Steps G ∧ Function.Injective (q a) ∧ (q a).first = u a.2 ∧
      tailBlock (q a) ⊆ tails ∧ Disjoint (tailBlock (q a)) old)
    (hQQ : ∀ a b, a ≠ b → Disjoint (tailBlock (q a)) (tailBlock (q b)))
    (hP : ∀ a, (p a).Steps G ∧ Function.Injective (p a) ∧ (p a).first = x a.1 ∧
      (p a).last = (q a).last ∧ Disjoint (p a).Ints base)
    (hPP : ∀ a b, a ≠ b → Disjoint (p a).Ints (p b).Ints) : Nonempty (System G (j+n) s t) := by
  let blk := fun a => (p a).Ints ∪ tailBlock (q a)
  have cross (a b) : Disjoint (p a).Ints (tailBlock (q b)) :=
    (hP a).2.2.2.2.mono_right (Subset.trans (hQ b).2.2.2.1 htb)
  have pair (a b) (hne : a ≠ b) : Disjoint (blk a) (blk b) := disjoint_union_left.mpr
    ⟨disjoint_union_right.mpr ⟨hPP a b hne, cross a b⟩,
     disjoint_union_right.mpr ⟨(cross b a).symm, hQQ a b hne⟩⟩
  have cleanOld (a) : Disjoint (blk a) old := disjoint_union_left.mpr
    ⟨(hP a).2.2.2.2.mono_right (Subset.trans hot htb), (hQ a).2.2.2.2⟩
  let m := fun z : Fin s × Fin t × Fin (j+n-1) =>
    mid (joined (p (z.1,z.2.1)) (q (z.1,z.2.1))) z.2.2
  have mm z : m z ∈ blk (z.1, z.2.1) := joined_mid_mem ..
  have mo z : m z ∉ old := disjoint_left.mp (cleanOld _) (mm z)
  have mx i z : x i ≠ m z := by
    intro e
    rcases mem_union.mp (mm z) with hp | hq
    · exact disjoint_left.mp (hP _).2.2.2.2 hp (e ▸ (hx i).1)
    · exact (hx i).2 (e ▸ (hQ _).2.2.2.1 hq)
  have mi : Function.Injective m := by
    rintro ⟨i,k,h⟩ ⟨i',k',h'⟩ e
    have same : (i,k) = (i',k') := by
      by_contra hn
      exact disjoint_left.mp (pair _ _ hn) (mm (i,k,h)) (e ▸ mm (i',k',h'))
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    have := joined_mid_injective (hP (i,k)).2.1 (hQ (i,k)).2.1 (cross _ _) e
    cases this; rfl
  refine ⟨{ leftAnchor := w, rightAnchor := v, left := x, right := u,
            via := fun i k => joined (p (i,k)) (q (i,k)), left_adj := hxa, right_adj := hua,
            linked := fun i k => joined_steps (hP _).1 (hQ _).1 (hP _).2.2.2.1,
            start := fun i k => (joined_first _ _ hj).trans (hP _).2.2.1,
            stop := fun i k => (joined_last _ _).trans (hQ _).2.2.1, clean := ?_ }⟩
  let a := fun b : Bool => if b then w else v
  have ai : Function.Injective a := by
    intro b c; cases b <;> cases c <;> simp [a, hvw, hvw.symm]
  have ao (b) : a b ∈ old := by cases b <;> simp [a, hw, hv]
  change Function.Injective (Sum.elim a (Sum.elim x (Sum.elim u m)))
  refine ai.sumElim (x.injective.sumElim (u.injective.sumElim mi ?_) ?_) ?_
  · intro k z e; exact mo z (e ▸ hu k)
  · intro i z
    rcases z with k | z
    · intro e; exact (hx i).2 (e ▸ hot (hu k))
    · exact mx i z
  · intro b z
    rcases z with i | k | z
    · intro e; change a b = x i at e; exact (hx i).2 (e ▸ hot (ao b))
    · cases b
      · exact (hua k).ne
      · exact (huw k).symm
    · intro e; change a b = m z at e; exact mo z (e ▸ ao b)

end RichAssembly

open RichAssembly Classical in
/-- Rich `j`-step routes from neighbors of `w` to the `Y` side of a large bipartite
relation force a clean anchored `s`-by-`t` system of length `L`. The density condition is
written without division: for each `y`, at least `|X| / H` vertices of `X` are rich.

`R y z` goes from the `Y` copy to the `Z` copy; the underlying vertex sets may overlap.
Only the *internal* vertices of a rich route have to avoid the forbidden set. The two
thresholds are chosen before the host graph, the vertex sets and both relations. -/
theorem richAssembly (j L s t H : ℕ) (hj : 2 ≤ j) (hjL : j ≤ L)
    (hs : 0 < s) (ht : 0 < t) (hH : 0 < H) :
    ∃ M Wbound : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) (w : V) (X Y Z : Finset V) (R rich : V → V → Prop),
      (∀ x ∈ X, G.Adj w x) → M ≤ X.card → Y.Nonempty → Z.Nonempty →
      (∀ y ∈ Y, ∀ z ∈ Z, R y z → G.Adj y z) →
      (∀ y ∈ Y, M ≤ (Z.filter (fun z => R y z)).card) →
      (∀ z ∈ Z, M ≤ (Y.filter (fun y => R y z)).card) →
      (∀ y ∈ Y, X.card ≤ H * (X.filter (fun x => rich x y)).card) →
      (∀ x ∈ X, ∀ y ∈ Y, rich x y → x ≠ y → ∀ S : Finset V, S.card ≤ Wbound →
        ∃ p : Seq V j, p.Steps G ∧ Function.Injective p ∧ p.first = x ∧ p.last = y ∧
          Disjoint p.Ints S) → Nonempty (System G L s t) := by
  classical
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hjL
  let A := (2*H)^s*t
  let boundT := 2 + A + (s*A)*n
  let Wbound := boundT + s + (s*t)*(j+1) + n + 2
  let M := 2*H*Wbound + Wbound + 2
  refine ⟨M, Wbound, ?_⟩
  intro V _ _ G w X Y Z R rich hXadj hX hYne hZne hR hY hZ hRich extend
  let : Nonempty V := ⟨w⟩
  have room : Wbound < M := by dsimp [M]; omega
  have boundAW : A+1 ≤ Wbound := by dsimp [Wbound, boundT]; omega
  have boundTW : boundT+n < Wbound := by dsimp [Wbound]; omega
  have boundPW : boundT+s+(s*t)*(j+1) ≤ Wbound := by dsimp [Wbound]; omega
  have bigX : 2*H*Wbound ≤ X.card := le_trans (by dsimp [M]; omega) hX

  -- Choose the right anchor on the correct side of the core and reserve A neighbors.
  have deg := coreDegree G Y Z R M hR hY hZ
  have side_ne (k : ℕ) : (side Y Z k).Nonempty := by unfold side; split <;> assumption
  obtain ⟨a, ha⟩ := side_ne (n+1+1)
  have hvdeg : M ≤ (side Y Z (n+1)).card := (deg (n+1) a ha).1.trans
    (card_le_card fun b hb => ((deg (n+1) a ha).2 b hb).1)
  have hA : 0 < A := Nat.mul_pos (pow_pos (by omega) _) ht
  obtain ⟨v, hv, hvw⟩ := exists_mem_ne (show 1 < (side Y Z (n+1)).card by omega) w
  let N := coreNeighbors Y Z R n v
  have hN : M ≤ N.card := (deg n v hv).1
  have hN' : A ≤ (N \ {w}).card := by
    have h := card_le_card_sdiff_add_card (s := N) (t := {w})
    simp only [card_singleton] at h; omega
  obtain ⟨u, hu⟩ := indexSet hN'
  have huCore k := (deg n v hv).2 (u k) (mem_sdiff.mp (hu k)).1
  have huSide k : u k ∈ side Y Z n := (huCore k).1
  have huAdj k : G.Adj v (u k) := (huCore k).2
  have huw k : u k ≠ w := by simpa using (mem_sdiff.mp (hu k)).2
  let old := insert w (insert v (univ.image u))
  have hwOld : w ∈ old := mem_insert_self ..
  have hvOld : v ∈ old := mem_insert_of_mem (mem_insert_self ..)
  have huOld k : u k ∈ old :=
    mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem u (mem_univ k)))
  have holdCard : old.card ≤ 2 + A := by
    have h₁ := card_insert_le w (insert v (univ.image u))
    have h₂ := card_insert_le v (univ.image u)
    have h₃ : (univ.image u).card ≤ A := card_image_le.trans_eq (by simp)
    dsimp [old]; omega

  -- Pack one tail for each row and each original column. Only position zero may be shared.
  let I := Fin s × Fin A
  let Pq := fun (a : I) (q : Seq V n) =>
    q.Steps G ∧ Function.Injective q ∧ q.first = u a.2 ∧ q.last ∈ Y
  have cI : (univ : Finset I).card = s*A := by simp [I]
  obtain ⟨q, hq₀, hqq₀⟩ := pack (univ : Finset I) old n tailBlock Pq tailBlock_card (by
    intro a _ S hS
    have hr : S.card + n < M := by rw [cI] at hS; dsimp [boundT] at boundTW; omega
    obtain ⟨q, h₁, h₂, h₃, h₄, hd⟩ := growTail G Y Z M _ deg n (u a.2) (huSide _) S hr
    exact ⟨q, ⟨h₁, h₂, h₃, h₄⟩, hd⟩)
  have hq a := hq₀ a (mem_univ a)
  have hqq a b := hqq₀ a (mem_univ a) b (mem_univ b)
  let tails := old ∪ univ.biUnion (fun a => tailBlock (q a))
  have hot : old ⊆ tails := subset_union_left
  have hqt (a : I) : tailBlock (q a) ⊆ tails :=
    fun _ hb => mem_union_right _ (mem_biUnion.mpr ⟨a, mem_univ _, hb⟩)
  have htailCard : tails.card ≤ boundT := by
    have h := card_biUnion_le_card_mul (univ : Finset I) (fun a => tailBlock (q a)) n
      (fun _ _ => tailBlock_card _)
    rw [cI] at h
    exact (card_union_le ..).trans (Nat.add_le_add holdCard h)
  have endY (a : I) : (q a).last ∈ Y := (hq a).1.2.2.2
  have endTail (a : I) : (q a).last ∈ tails := by
    change q a (Fin.last n) ∈ tails
    by_cases hn : n = 0
    · have he : Fin.last n = (0 : Fin (n+1)) := Fin.ext (by simpa using hn)
      have hfirst : q a 0 = u a.2 := (hq a).1.2.2.1
      rw [he, hfirst]; exact hot (huOld _)
    · exact hqt a (mem_tailBlock _ (i := Fin.last n) (by simp; omega))

  -- Select distinct left vertices and t columns simultaneously good for all of them.
  have hbad : 2*H*(tails.card+s) ≤ X.card :=
    (Nat.mul_le_mul_left _ (by omega : tails.card+s ≤ Wbound)).trans bigX
  obtain ⟨x, d, hx, _, hgood⟩ := rectangle X H hH (by omega) s t (univ : Finset (Fin A))
    tails (fun i k x => rich x (q (i,k)).last) (by simp [A]) hbad
    (fun i k _ => hRich _ (endY (i,k)))
  let e : Fin s × Fin t ↪ I := (Function.Embedding.refl (Fin s)).prodMap d
  let base := tails ∪ univ.image x
  have htb : tails ⊆ base := subset_union_left
  have hxb i : x i ∈ base := mem_union_right _ (mem_image_of_mem x (mem_univ i))
  have hbaseCard : base.card ≤ boundT+s := (card_union_le ..).trans
    (Nat.add_le_add htailCard (card_image_le.trans_eq (by simp)))

  -- Attach a rich prefix to each selected tail, avoiding all previous vertices and prefixes.
  let Pp := fun (a : Fin s × Fin t) (p : Seq V j) =>
    p.Steps G ∧ Function.Injective p ∧ p.first = x a.1 ∧ p.last = (q (e a)).last
  obtain ⟨p, hp₀, hpp₀⟩ := pack (univ : Finset (Fin s × Fin t)) base (j+1) Seq.Ints Pp
    ints_card (by
      intro a _ S hS
      have hr : S.card ≤ Wbound := by
        simp only [card_univ, Fintype.card_prod, Fintype.card_fin] at hS; omega
      have hne : x a.1 ≠ (q (e a)).last := fun he => (hx _).2 (he ▸ endTail _)
      obtain ⟨p, h₁, h₂, h₃, h₄, hd⟩ :=
        extend _ (hx _).1 _ (endY (e a)) (hgood a.1 a.2) hne S hr
      exact ⟨p, ⟨h₁, h₂, h₃, h₄⟩, hd⟩)
  apply finish (by omega : 0 < j) G w v hvw x (d.trans u)
    (fun i => hXadj _ (hx i).1) (fun k => huAdj (d k)) (fun k => huw (d k))
    old tails base hot htb hwOld hvOld (fun k => huOld (d k))
    (fun i => ⟨hxb i, (hx i).2⟩) (fun a => q (e a)) p
  · intro a
    obtain ⟨⟨h₁, h₂, h₃, _⟩, hd⟩ := hq (e a)
    exact ⟨h₁, h₂, h₃, hqt _, hd⟩
  · intro a b hab; exact hqq _ _ (e.injective.ne hab)
  · intro a
    obtain ⟨⟨h₁, h₂, h₃, h₄⟩, hd⟩ := hp₀ a (mem_univ _)
    exact ⟨h₁, h₂, h₃, h₄, hd⟩
  · intro a b; exact hpp₀ a (mem_univ _) b (mem_univ _)

open Classical in
/-- Real-ratio form of `richAssembly`, using the literal lower bound `|X| / H`. -/
theorem richAssembly_real (j L s t : ℕ) (H : ℝ) (hj : 2 ≤ j) (hjL : j ≤ L)
    (hs : 0 < s) (ht : 0 < t) (hH : 1 ≤ H) :
    ∃ M Wbound : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) (w : V) (X Y Z : Finset V) (R rich : V → V → Prop),
      (∀ x ∈ X, G.Adj w x) → M ≤ X.card → Y.Nonempty → Z.Nonempty →
      (∀ y ∈ Y, ∀ z ∈ Z, R y z → G.Adj y z) →
      (∀ y ∈ Y, M ≤ (Z.filter (fun z => R y z)).card) →
      (∀ z ∈ Z, M ≤ (Y.filter (fun y => R y z)).card) →
      (∀ y ∈ Y, (X.card : ℝ) / H ≤ (X.filter (fun x => rich x y)).card) →
      (∀ x ∈ X, ∀ y ∈ Y, rich x y → x ≠ y → ∀ S : Finset V, S.card ≤ Wbound →
        ∃ p : Seq V j, p.Steps G ∧ Function.Injective p ∧ p.first = x ∧ p.last = y ∧
          Disjoint p.Ints S) → Nonempty (System G L s t) := by
  classical
  have pos : 0 < H := by linarith
  obtain ⟨M, W, h⟩ := richAssembly j L s t ⌈H⌉₊ hj hjL hs ht (Nat.ceil_pos.mpr pos)
  refine ⟨M, W, ?_⟩
  intro V _ _ G w X Y Z R rich hX hM hY hZ hR hYZ hZY hr he
  apply h G w X Y Z R rich hX hM hY hZ hR hYZ hZY _ he
  intro y hy
  have h' := (div_le_iff₀ pos).mp (hr y hy)
  have h'' : (X.card : ℝ) ≤ (⌈H⌉₊ : ℝ) * (X.filter (fun x => rich x y)).card :=
    h'.trans ((mul_le_mul_of_nonneg_left (Nat.le_ceil H) (by positivity)).trans_eq (mul_comm ..))
  exact_mod_cast h''

end Erdos571.Anchor
