import Submission.BridgeContracts

/-!
# Pruning paths for the anchored bridge

At each length, prune at an arbitrary prescribed accuracy, controlling the number
of surviving paths with the same ordered endpoints. Restricting longer paths to
have only surviving short segments costs at most a union bound over segments.
-/

namespace Erdos571.Anchor
open Finset SeqCount

open scoped Classical in
private noncomputable def endFiber {V : Type*} {k : ℕ} (A : Finset (Seq V k)) (x y : V) :=
  A.filter fun p => p.first = x ∧ p.last = y

private theorem mem_endFiber {V : Type*} {k : ℕ} {A : Finset (Seq V k)} {p : Seq V k} {x y : V} :
    p ∈ endFiber A x y ↔ p ∈ A ∧ p.first = x ∧ p.last = y := by
  classical
  exact mem_filter

private def EndBound {V : Type*} {k : ℕ} (A : Finset (Seq V k)) (D : ℕ) :=
  ∀ x y, (endFiber A x y).card ≤ D

private theorem short_endBound {V : Type*} {k : ℕ} (A : Finset (Seq V k)) (hk : k ≤ 1) :
    EndBound A 1 := by
  intro x y
  apply card_le_one.mpr
  intro p hp q hq
  obtain ⟨_, hp₀, hp₁⟩ := mem_endFiber.mp hp
  obtain ⟨_, hq₀, hq₁⟩ := mem_endFiber.mp hq
  funext i
  by_cases hi : i.val = 0
  · have e : i = 0 := Fin.ext hi
    rw [e]; exact hp₀.trans hq₀.symm
  · have e : i = Fin.last k := Fin.ext (by have := i.isLt; change i.val = k; omega)
    rw [e]; exact hp₁.trans hq₁.symm

private theorem seg_mem_paths {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {p : Seq V k} (hp : p ∈ paths G k) (a j : ℕ) (h : a+j ≤ k) :
    p.seg a j h ∈ paths G j := by
  obtain ⟨hs, hi⟩ := mem_paths.mp hp
  apply mem_paths.mpr
  constructor
  · intro i
    exact hs ⟨a+i.val, by have := i.isLt; omega⟩
  · intro i i' he
    have he' := congrArg Fin.val (hi he)
    apply Fin.ext
    change a+i.val = a+i'.val at he'
    omega

/-- Two segments meeting at a cut determine the entire sequence. -/
private theorem split_injective {V : Type*} {k : ℕ} (i : Fin (k+1)) :
    Function.Injective (fun p : Seq V k =>
      (p.seg 0 i.val (by have := i.isLt; omega), p.seg i.val (k-i.val) (by omega))) := by
  intro p q he
  funext b
  by_cases h : b.val ≤ i.val
  · have e := congrFun (congrArg Prod.fst he) (⟨b.val, by omega⟩ : Fin (i.val+1))
    simpa [Seq.seg] using e
  · have e := congrFun (congrArg Prod.snd he) (⟨b.val-i.val, by have := b.isLt; omega⟩ : Fin (k-i.val+1))
    simpa [Seq.seg, Nat.add_sub_of_le (show i.val ≤ b.val by omega)] using e

/-- The middle segment, together with both anchors, also determines the sequence. -/
private theorem eq_of_middle {V : Type*} {L : ℕ} {p q : Seq V (L+2)}
    (h₀ : p.first = q.first) (h₁ : p.last = q.last)
    (he : p.seg 1 L (by omega) = q.seg 1 L (by omega)) : p = q := by
  funext b
  by_cases h : b.val = 0
  · rw [show b = 0 from Fin.ext h]; exact h₀
  by_cases h' : b.val = L+2
  · rw [show b = Fin.last (L+2) from Fin.ext h']; exact h₁
  have e := congrFun he (⟨b.val-1, by have := b.isLt; omega⟩ : Fin (L+1))
  simpa [Seq.seg, Nat.add_sub_of_le (show 1 ≤ b.val by omega)] using e

open scoped Classical in
/-- Keep precisely the simple paths all of whose segments of length less than `m`
lie in their prescribed sets. -/
private noncomputable def corePaths {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) {m : ℕ}
    (T : (j : Fin m) → Finset (Seq V j.val)) : Finset (Seq V k) :=
  (paths G k).filter fun p => ∀ (a : ℕ) (j : Fin m) (h : a+j.val ≤ k), p.seg a j.val h ∈ T j

private theorem core_subset {V : Type*} [Fintype V] {G : SimpleGraph V} {k m : ℕ}
    {T : (j : Fin m) → Finset (Seq V j.val)} : corePaths G k T ⊆ paths G k := by
  classical
  exact filter_subset ..

private theorem core_seg {V : Type*} [Fintype V] {G : SimpleGraph V} {k m : ℕ}
    {T : (j : Fin m) → Finset (Seq V j.val)} {p : Seq V k} (hp : p ∈ corePaths G k T)
    (a j : ℕ) (hj : j < m) (h : a+j ≤ k) : p.seg a j h ∈ T ⟨j,hj⟩ := by
  classical
  exact (mem_filter.mp hp).2 a ⟨j,hj⟩ h

/-- With the vertices at both ends and at a cut prescribed, the number of
possibilities is bounded by the product of the two shorter endpoint bounds. -/
private theorem core_cut_bound {V : Type*} [Fintype V] {G : SimpleGraph V} {k m D : ℕ}
    {T : (j : Fin m) → Finset (Seq V j.val)} (hT : ∀ j, EndBound (T j) D)
    {S : Finset (Seq V k)} (hS : S ⊆ corePaths G k T) (i : Fin (k+1))
    (hl : i.val < m) (hr : k-i.val < m) (x z y : V)
    (hv : ∀ p ∈ S, p.first = x ∧ p i = z ∧ p.last = y) : S.card ≤ D*D := by
  let l : Fin m := ⟨i.val, hl⟩
  let r : Fin m := ⟨k-i.val, hr⟩
  calc
    S.card ≤ (endFiber (T l) x z ×ˢ endFiber (T r) z y).card := by
      apply card_le_card_of_injOn (fun p : Seq V k =>
        (p.seg 0 i.val (by have := i.isLt; omega), p.seg i.val (k-i.val) (by omega)))
      · intro p hp
        obtain ⟨hx, hz, hy⟩ := hv p hp
        apply mem_product.mpr
        constructor
        · apply mem_endFiber.mpr
          refine ⟨core_seg (hS hp) 0 i.val hl (by have := i.isLt; omega), ?_, ?_⟩
          · exact hx
          · simpa [Seq.last, Seq.seg] using hz
        · apply mem_endFiber.mpr
          refine ⟨core_seg (hS hp) i.val (k-i.val) hr (by have := i.isLt; omega), ?_, ?_⟩
          · exact hz
          · simpa [r, Seq.last, Fin.last, Seq.seg, Nat.add_sub_of_le (show i.val ≤ k by omega)] using hy
      · exact (split_injective i).injOn
    _ = (endFiber (T l) x z).card * (endFiber (T r) z y).card := card_product ..
    _ ≤ D*D := Nat.mul_le_mul (hT l x z) (hT r z y)

private theorem core_load {V : Type*} [Fintype V] {G : SimpleGraph V} {j D : ℕ}
    {T : (n : Fin j) → Finset (Seq V n.val)} (hT : ∀ n, EndBound (T n) D) :
    Load (corePaths G j T) (D*D) := by
  classical
  intro x y z i hi hij
  refine core_cut_bound hT (filter_subset _ _) i hij (by omega) x z y ?_
  intro p hp
  obtain ⟨_, hx, hy, hz⟩ := mem_filter.mp hp
  exact ⟨hx, hz, hy⟩

/-- Number of possible (offset, length) pairs, times the requested accuracy
and the worst factor from the maximum degree in the extension bound. -/
private def precision (k m K Q : ℕ) := Q * ((k+1)*m) * K^k

open scoped Classical in
private theorem core_loss {V : Type*} [Fintype V] (G : SimpleGraph V) [G.LocallyFinite]
    {k m K Q d : ℕ} (hm : 0 < m) (hK : 0 < K) (hdeg : ∀ v, G.degree v ≤ K*d)
    (T : (j : Fin m) → Finset (Seq V j.val))
    (hT : ∀ j, precision k m K Q * (paths G j.val \ T j).card ≤ Fintype.card V * d^j.val) :
    Q * (paths G k \ corePaths G k T).card ≤ Fintype.card V * d^k := by
  classical
  let I := Fin (k+1) × Fin m
  let bad (b : I) : Finset (Seq V k) :=
    if h : b.1.val+b.2.val ≤ k then segWalks G b.1.val b.2.val k h (paths G b.2.val \ T b.2) else ∅
  have cover : paths G k \ corePaths G k T ⊆ univ.biUnion bad := by
    intro p hp
    obtain ⟨hp, hn⟩ := mem_sdiff.mp hp
    have hh : ¬ ∀ (a : ℕ) (j : Fin m) (h : a+j.val ≤ k), p.seg a j.val h ∈ T j :=
      fun h => hn (mem_filter.mpr ⟨hp,h⟩)
    push Not at hh
    obtain ⟨a, j, hj, he⟩ := hh
    refine mem_biUnion.mpr ⟨(⟨a, by omega⟩, j), mem_univ _, ?_⟩
    simp only [bad, dif_pos hj]
    exact mem_segWalks.mpr ⟨(mem_paths.mp hp).1, mem_sdiff.mpr ⟨seg_mem_paths hp a j.val hj, he⟩⟩
  have hbad (b : I) : (Q * ((k+1)*m)) * (bad b).card ≤ Fintype.card V * d^k := by
    by_cases h : b.1.val+b.2.val ≤ k
    · have hj : b.2.val ≤ k := by omega
      rw [show bad b = _ from dif_pos h]
      calc
        _ ≤ (Q*((k+1)*m)) * ((paths G b.2.val \ T b.2).card * (K*d)^(k-b.2.val)) :=
          Nat.mul_le_mul_left _ (card_segWalks_le G hdeg _ _ _ h _)
        _ = (Q*((k+1)*m)) * (paths G b.2.val \ T b.2).card * K^(k-b.2.val) * d^(k-b.2.val) := by
          rw [mul_pow]; ac_rfl
        _ ≤ (Q*((k+1)*m)) * (paths G b.2.val \ T b.2).card * K^k * d^(k-b.2.val) := by
          gcongr
          exact Nat.sub_le ..
        _ = (precision k m K Q * (paths G b.2.val \ T b.2).card) * d^(k-b.2.val) := by
          unfold precision; ac_rfl
        _ ≤ (Fintype.card V * d^b.2.val) * d^(k-b.2.val) := Nat.mul_le_mul_right _ (hT b.2)
        _ = Fintype.card V * d^k := by rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hj]
    · simp [bad, h]
  have hu : (univ : Finset I).Nonempty := ⟨(0, ⟨0,hm⟩), mem_univ _⟩
  obtain ⟨b, _, hb⟩ := exists_max_image univ (fun b => (bad b).card) hu
  have hc := (card_le_card cover).trans (card_biUnion_le_card_mul univ bad _ hb)
  calc
    _ ≤ Q * ((univ : Finset I).card * (bad b).card) := Nat.mul_le_mul_left Q hc
    _ = (Q * ((k+1)*m)) * (bad b).card := by simp [I, mul_assoc]
    _ ≤ _ := hbad b

open scoped Classical in
/-- Removing overflow never splits an endpoint class: a nonempty surviving
class already had at most `c` paths before truncation. -/
private theorem truncate_bound {V : Type*} [Fintype V] {k : ℕ} (A : Finset (Seq V k)) (c : ℕ) :
    EndBound (A \ overflow A c) c := by
  intro x y
  by_cases h : (endFiber (A \ overflow A c) x y).Nonempty
  · obtain ⟨p, hp⟩ := h
    obtain ⟨hp, hx, hy⟩ := mem_endFiber.mp hp
    obtain ⟨hpA, hn⟩ := mem_sdiff.mp hp
    have hc : (endFiber A x y).card ≤ c := by
      by_contra! hc
      apply hn
      apply mem_filter.mpr
      exact ⟨hpA, hx ▸ hy ▸ hc⟩
    refine (card_le_card ?_).trans hc
    intro q hq
    obtain ⟨hq, hx, hy⟩ := mem_endFiber.mp hq
    exact mem_endFiber.mpr ⟨(mem_sdiff.mp hq).1, hx, hy⟩
  · rw [not_nonempty_iff_eq_empty.mp h]; simp

private theorem truncate_loss {α : Type*} [DecidableEq α] (U A B : Finset α) (Q N : ℕ)
    (hA : (2*Q) * (U \ A).card ≤ N) (hB : (2*Q) * B.card ≤ N) :
    Q * (U \ (A \ B)).card ≤ N := by
  have hsub : U \ (A \ B) ⊆ (U \ A) ∪ B := by
    intro x hx
    simp only [mem_sdiff, mem_union] at hx ⊢
    tauto
  have hle := Nat.mul_le_mul_left Q ((card_le_card hsub).trans (card_union_le _ _))
  rw [Nat.mul_add] at hle
  rw [mul_assoc] at hA hB
  omega

open scoped Classical in
/-- A pruned family at accuracy `Q` with endpoint bound `D`. -/
private structure Pruned {V : Type} [Fintype V] (G : SimpleGraph V) (d Q D : ℕ) {j : ℕ}
    (T : Finset (Seq V j)) : Prop where
  sub : T ⊆ paths G j
  bound : EndBound T D
  loss : Q * (paths G j \ T).card ≤ Fintype.card V * d^j

private theorem pruned_short {V : Type} [Fintype V] (G : SimpleGraph V) (j d Q : ℕ) (hj : j ≤ 1) :
    Pruned G d Q 1 (paths G j) :=
  ⟨Subset.rfl, short_endBound _ hj, by classical simp⟩

open scoped Classical in
private theorem pruned_truncation {V : Type} [Fintype V] {G : SimpleGraph V} {j d Q c D : ℕ}
    {A : Finset (Seq V j)} (hA : A ⊆ paths G j) (hc : c ≤ D)
    (hl : (2*Q) * (paths G j \ A).card ≤ Fintype.card V * d^j)
    (ho : (2*Q) * (overflow A c).card ≤ Fintype.card V * d^j) : ∃ T : Finset (Seq V j), Pruned G d Q D T := by
  refine ⟨A \ overflow A c, sdiff_subset.trans hA, fun x y => (truncate_bound A c x y).trans hc, ?_⟩
  exact truncate_loss _ _ _ _ _ hl ho

/-- The threshold is chosen before the graph and its minimum degree. We may
work throughout under the negation of the system alternative. -/
private def Stage (L s t K j Q D : ℕ) :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ), D ≤ d → (∀ x, d ≤ G.degree x ∧ G.degree x ≤ K*d) → ¬Nonempty (System G L s t) →
    ∃ T : Finset (Seq V j), Pruned G d Q D T

/-- Take one uniform threshold for a finite collection of earlier stages. -/
private theorem collect_thresholds {L s t K m Q : ℕ} (H : ∀ j : Fin m, ∃ D, Stage L s t K j.val Q D) :
    ∃ D : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (d : ℕ), D ≤ d → (∀ x, d ≤ G.degree x ∧ G.degree x ≤ K*d) → ¬Nonempty (System G L s t) →
      ∃ T : (j : Fin m) → Finset (Seq V j.val), ∀ j, Pruned G d Q D (T j) := by
  classical
  choose b hb using H
  let D := univ.sup b
  refine ⟨D, ?_⟩
  intro V _ _ G _ d hd hg hn
  have hbD (j : Fin m) : b j ≤ D := Finset.le_sup (mem_univ j)
  have h (j : Fin m) := hb j G d ((hbD j).trans hd) hg hn
  choose T hT using h
  exact ⟨T, fun j => ⟨(hT j).sub, fun x y => ((hT j).bound x y).trans (hbD j), (hT j).loss⟩⟩

private theorem pruned_stages (L s t K : ℕ) (hK : 0 < K)
    (hh : ∀ j, 2 ≤ j → j ≤ L → HeavyBP L s t K j) :
    ∀ j, j ≤ L → ∀ Q, ∃ D, Stage L s t K j Q D := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj Q
    by_cases hj₁ : j ≤ 1
    · refine ⟨1, ?_⟩
      intro V _ _ G _ d _ _ _
      exact ⟨paths G j, pruned_short G j d Q hj₁⟩
    have hj₂ : 2 ≤ j := by omega
    let q := precision j j K (2*Q)
    obtain ⟨B, hB⟩ := collect_thresholds (m := j) fun i =>
      ih i.val i.isLt (Nat.le_trans (Nat.le_of_lt i.isLt) hj) q
    obtain ⟨c, _, hc⟩ := hh j hj₂ hj (2*Q) (B*B)
    refine ⟨max B c, ?_⟩
    intro V _ _ G _ d hd hg hn
    obtain ⟨T, hT⟩ := hB G d ((le_max_left ..).trans hd) hg hn
    let A := corePaths G j T
    have hload : Load A (B*B) := core_load (fun n => (hT n).bound)
    rcases hc G d ((le_max_right ..).trans hd) hg A core_subset hload with hsys | ho
    · exact (hn hsys).elim
    exact pruned_truncation core_subset (le_max_right ..)
      (core_loss G (by omega) hK (fun v => (hg v).2) T (fun n => (hT n).loss)) ho

open scoped Classical in
/-- At accuracy four the good core still accounts for one quarter of the
minimum-degree lower bound on walks. -/
private theorem core_mass {V : Type*} [Fintype V] (G : SimpleGraph V) [G.LocallyFinite]
    {k m K d : ℕ} (hm : 0 < m) (hK : 0 < K) (hd : ∀ v, d ≤ G.degree v)
    (hdeg : ∀ v, G.degree v ≤ K*d) (hk : 2*k*k ≤ d) (T : (j : Fin m) → Finset (Seq V j.val))
    (hT : ∀ j, precision k m K 4 * (paths G j.val \ T j).card ≤ Fintype.card V * d^j.val) :
    Fintype.card V * d^k ≤ 4 * (corePaths G k T).card := by
  have hpaths := card_mul_pow_le_twice_paths G hd k hk
  have hl := core_loss G hm hK hdeg T hT
  have he := card_sdiff_add_card_eq_card (core_subset (G := G) (k := k) (T := T))
  omega

/-- Choose the largest of the `|V|²` ordered endpoint classes, then cancel
one factor of `|V|` using nonemptiness of the vertex type. -/
private theorem dense_endFiber {V : Type*} [Fintype V] [Nonempty V] {k d : ℕ}
    (A : Finset (Seq V k)) (hA : Fintype.card V * d^k ≤ 4 * A.card) :
    ∃ w v, d^k ≤ 4 * Fintype.card V * (endFiber A w v).card := by
  classical
  let size (b : V × V) := (endFiber A b.1 b.2).card
  obtain ⟨⟨w,v⟩, _, hm⟩ := exists_max_image univ size univ_nonempty
  have hc : A.card ≤ size (w,v) * (univ : Finset (V × V)).card := by
    apply card_le_mul_card_image_of_maps_to (f := fun p : Seq V k => (p.first, p.last))
      (fun _ _ => mem_univ _)
    intro ⟨x,y⟩ hxy
    simpa [size, endFiber] using hm (x,y) hxy
  refine ⟨w,v, Nat.le_of_mul_le_mul_left (c := Fintype.card V) ?_ Fintype.card_pos⟩
  calc
    Fintype.card V * d^k ≤ 4 * A.card := hA
    _ ≤ 4 * (size (w,v) * (univ : Finset (V × V)).card) := Nat.mul_le_mul_left 4 hc
    _ = Fintype.card V * (4 * Fintype.card V * (endFiber A w v).card) := by
      simp only [size, card_univ, Fintype.card_prod]; ac_rfl

private theorem distinct_ends {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ} {w v : V}
    {A : Finset (Seq V k)} (hA : A ⊆ paths G k) (hk : 0 < k) (hP : (endFiber A w v).Nonempty) :
    w ≠ v := by
  intro he
  obtain ⟨p, hp⟩ := hP
  obtain ⟨hA', hw, hv⟩ := mem_endFiber.mp hp
  have e : (0 : Fin (k+1)) = Fin.last k := (mem_paths.mp (hA hA')).2 (hw.trans (he.trans hv.symm))
  have := congrArg Fin.val e
  change 0 = k at this
  omega

/-- With both anchors fixed, only the middle `L`-segment need be counted. -/
private theorem core_middle_bound {V : Type*} [Fintype V] {G : SimpleGraph V} {L D : ℕ}
    {T : (j : Fin (L+1)) → Finset (Seq V j.val)} (hT : ∀ j, EndBound (T j) D)
    {S : Finset (Seq V (L+2))} (hS : S ⊆ corePaths G (L+2) T) (w x y v : V)
    (hv : ∀ p ∈ S, p.first = w ∧ p ⟨1, by omega⟩ = x ∧ p ⟨L+1, by omega⟩ = y ∧ p.last = v) :
    S.card ≤ D := by
  let l : Fin (L+1) := ⟨L, by omega⟩
  calc
    S.card ≤ (endFiber (T l) x y).card := by
      apply card_le_card_of_injOn (fun p : Seq V (L+2) => p.seg 1 L (by omega))
      · intro p hp
        obtain ⟨_, hx, hy, _⟩ := hv p hp
        apply mem_endFiber.mpr
        refine ⟨core_seg (hS hp) 1 L l.isLt (by omega), hx, ?_⟩
        simpa [l, Seq.seg, Seq.last, Nat.add_comm] using hy
      · intro p hp q hq he
        exact eq_of_middle ((hv p hp).1.trans (hv q hq).1.symm)
          ((hv p hp).2.2.2.trans (hv q hq).2.2.2.symm) he
    _ ≤ D := hT l x y

private theorem family_of_core {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {L d B C : ℕ}
    {T : (j : Fin (L+1)) → Finset (Seq V j.val)} (hT : ∀ j, EndBound (T j) B)
    {w v : V} (hbig : d^(L+2) ≤ 4 * Fintype.card V * (endFiber (corePaths G (L+2) T) w v).card)
    (h4 : 4 ≤ C) (hB : B ≤ C) (hB₂ : B*B ≤ C) :
    GoodFamily G L d C w v (endFiber (corePaths G (L+2) T) w v) := by
  let P := endFiber (corePaths G (L+2) T) w v
  have hP : P ⊆ corePaths G (L+2) T := fun _ hp => (mem_endFiber.mp hp).1
  have ends : ∀ p ∈ P, p.first = w ∧ p.last = v := fun _ hp => (mem_endFiber.mp hp).2
  refine ⟨hbig.trans ?_, hP.trans core_subset, ends, ?_, ?_⟩
  · gcongr
  · intro i z hi hil
    apply le_trans ?_ hB₂
    apply core_cut_bound hT ((filter_subset _ P).trans hP) i (by omega) (by omega) w z v
    intro p hp
    obtain ⟨hp, hz⟩ := mem_filter.mp hp
    exact ⟨(ends p hp).1, hz, (ends p hp).2⟩
  · intro x y
    apply le_trans ?_ hB
    apply core_middle_bound hT ((filter_subset _ P).trans hP) w x y v
    intro p hp
    obtain ⟨hp, hx, hy⟩ := mem_filter.mp hp
    exact ⟨(ends p hp).1, hx, hy, (ends p hp).2⟩

/-- Heavy-path pruning at the lengths `2, …, L` suffices to obtain the
anchored good-family alternative. No heavy-path input at length one is needed. -/
theorem goodBridge_of_heavy (L s t K : ℕ) (hL : 0 < L) (hs : 0 < s) (ht : 0 < t) (hK : 0 < K)
    (hh : ∀ j, 2 ≤ j → j ≤ L → HeavyBP L s t K j) : GoodBridge L s t K := by
  let k := L+2
  let q := precision k (L+1) K 4
  obtain ⟨B, hB⟩ := collect_thresholds (m := L+1) fun i =>
    pruned_stages L s t K hK hh i.val (by have := i.isLt; omega) q
  let C := (L+s+t+K) + 2*k*k + B + B*B
  have hbase : 4 ≤ L+s+t+K := by omega
  have h4 : 4 ≤ C := hbase.trans (by dsimp [C]; omega)
  have hk : 2*k*k ≤ C := by dsimp [C]; omega
  have hBC : B ≤ C := by dsimp [C]; omega
  have hB₂ : B*B ≤ C := by dsimp [C]; omega
  refine ⟨C, by omega, ?_⟩
  intro V _ _ G _ d hd hg hV
  by_cases hsys : Nonempty (System G L s t)
  · exact Or.inl hsys
  obtain ⟨T, hT⟩ := hB G d (hBC.trans hd) hg hsys
  let _ : Nonempty V := hV
  have hm := core_mass G (k := k) (by omega) hK (fun v => (hg v).1) (fun v => (hg v).2)
    (hk.trans hd) T (fun j => (hT j).loss)
  obtain ⟨w, v, hbig⟩ := dense_endFiber _ hm
  let P := endFiber (corePaths G k T) w v
  change d^k ≤ 4 * Fintype.card V * P.card at hbig
  have hp : P.Nonempty := by
    apply card_pos.mp
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he, mul_zero] at hbig
    exact (Nat.not_lt_of_ge hbig) (pow_pos (by omega) _)
  exact Or.inr ⟨w, v, P, distinct_ends core_subset (by dsimp [k]; omega) hp,
    family_of_core (fun j => (hT j).bound) hbig h4 hBC hB₂⟩

end Erdos571.Anchor
