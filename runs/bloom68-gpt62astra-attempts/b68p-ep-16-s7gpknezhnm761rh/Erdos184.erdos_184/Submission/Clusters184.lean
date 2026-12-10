import Submission.Basic184

/-! # Splitting sparse cuts at integral scales

All cuts are measured in the original finite edge set. At each split of a
block we charge its smaller side. A charged vertex moves to a block of at
most half the order, so its available `Nat.log 2` budget falls by at least
one. We only need to bound the incidences at the vertices ultimately omitted.
-/

namespace EG184

universe u
variable {V : Type u}

open Classical in
/-- Number of ordered adjacent pairs in `X × Y`. For a cut (disjoint `X`, `Y`)
this counts each crossing edge just once. -/
noncomputable def cutSize (E : Finset (Sym2 V)) (X Y : Finset V) : ℕ :=
  ((X.product Y).filter fun p => s(p.1, p.2) ∈ E).card

theorem cutSize_eq_sum (E : Finset (Sym2 V)) (X Y : Finset V) :
    cutSize E X Y = ∑ x ∈ X, (nb E Y x).card := by
  classical
  simp only [cutSize, nb, Finset.card_filter]
  exact Finset.sum_product X Y (fun p => if s(p.1, p.2) ∈ E then 1 else 0)

theorem cutSize_comm (E : Finset (Sym2 V)) (X Y : Finset V) :
    cutSize E X Y = cutSize E Y X := by
  classical
  simp only [cutSize_eq_sum, nb, Finset.card_filter]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by rw [Sym2.eq_swap]

theorem cutSize_le_card_mul (E : Finset (Sym2 V)) (X Y : Finset V) :
    cutSize E X Y ≤ X.card * Y.card := by
  classical
  exact (Finset.card_filter_le ..).trans_eq (Finset.card_product X Y)

namespace CutSplitting

private theorem mono_left (E : Finset (Sym2 V)) {A B : Finset V} (C : Finset V)
    (h : A ⊆ B) : cutSize E A C ≤ cutSize E B C := by
  simp only [cutSize_eq_sum]
  exact Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ => Nat.zero_le _

variable [DecidableEq V]

private theorem union_left (E : Finset (Sym2 V)) {A B : Finset V} (C : Finset V)
    (d : Disjoint A B) : cutSize E (A ∪ B) C = cutSize E A C + cutSize E B C := by
  simp only [cutSize_eq_sum, Finset.sum_union d]

private theorem union_right (E : Finset (Sym2 V)) (C : Finset V) {A B : Finset V}
    (d : Disjoint A B) : cutSize E C (A ∪ B) = cutSize E C A + cutSize E C B := by
  rw [cutSize_comm E C (A ∪ B), union_left E C d, cutSize_comm E A C, cutSize_comm E B C]

/-- Uncovered vertices of either child can incur at most two incidences per
crossing edge, in addition to their incidences internal to the children. -/
private theorem merge_loss (E : Finset (Sym2 V)) {A B : Finset V} (d : Disjoint A B)
    (F G : Finset (Finset V)) :
    cutSize E ((A ∪ B) \ (F ∪ G).biUnion id) (A ∪ B) ≤
      cutSize E (A \ F.biUnion id) A + cutSize E (B \ G.biUnion id) B + 2 * cutSize E A B := by
  classical
  let L := A \ F.biUnion id
  let M := B \ G.biUnion id
  have hL : L ⊆ A := Finset.sdiff_subset
  have hM : M ⊆ B := Finset.sdiff_subset
  have incl : (A ∪ B) \ (F ∪ G).biUnion id ⊆ L ∪ M := by
    rw [Finset.union_biUnion]
    intro x hx
    simp only [L, M, Finset.mem_sdiff, Finset.mem_union] at hx ⊢
    tauto
  calc
    _ ≤ cutSize E (L ∪ M) (A ∪ B) := mono_left E _ incl
    _ = cutSize E L A + cutSize E L B + (cutSize E M A + cutSize E M B) := by
      rw [union_left E _ (d.mono hL hM), union_right E L d, union_right E M d]
    _ ≤ cutSize E L A + cutSize E A B + (cutSize E B A + cutSize E M B) := by
      exact Nat.add_le_add (Nat.add_le_add_left (mono_left E B hL) _)
        (Nat.add_le_add_right (mono_left E A hM) _)
    _ = _ := by rw [cutSize_comm E B A]; dsimp [L, M]; omega

/-- Total log-budget released by a split pays at least one unit for every
vertex on the smaller side. This is a sum of per-vertex budgets, not a bound
on the depth of the whole split tree. -/
private theorem pay_smaller (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    a * Nat.log 2 a + b * Nat.log 2 b + min a b ≤ (a+b) * Nat.log 2 (a+b) := by
  wlog hab : a ≤ b generalizing a b
  · simpa only [add_comm b a, min_comm b a, add_comm (b * _) (a * _)] using
      this b a hb ha (by omega)
  have h₁ : Nat.log 2 a + 1 ≤ Nat.log 2 (a+b) := by
    rw [← Nat.log_mul_base Nat.one_lt_two ha.ne']
    exact Nat.log_mono_right (by omega)
  have h₂ : Nat.log 2 b ≤ Nat.log 2 (a+b) := Nat.log_mono_right (by omega)
  rw [min_eq_left hab, add_mul]
  calc
    _ = a * (Nat.log 2 a + 1) + b * Nat.log 2 b := by ring
    _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_left _ h₁) (Nat.mul_le_mul_left _ h₂)

private def Expands (E : Finset (Sym2 V)) (h : ℕ) (C : Finset V) : Prop :=
  ∀ X ⊆ C, h * min X.card (C \ X).card ≤ cutSize E X (C \ X)

/-- The loss account counts ordered incidences only at the omitted vertices. -/
private structure Split (E : Finset (Sym2 V)) (h : ℕ) (W : Finset V)
    (F : Finset (Finset V)) : Prop where
  sub : ∀ C ∈ F, C ⊆ W
  disj : (F : Set (Finset V)).PairwiseDisjoint id
  good : ∀ C ∈ F, 1 < C.card ∧ Expands E h C
  loss : cutSize E (W \ F.biUnion id) W ≤ 2*h * (W.card * Nat.log 2 W.card)

private theorem merge {E : Finset (Sym2 V)} {h : ℕ} {A B : Finset V} {F G : Finset (Finset V)}
    (f : Split E h A F) (g : Split E h B G) (d : Disjoint A B)
    (ha : 0 < A.card) (hb : 0 < B.card) (cheap : cutSize E A B ≤ h * min A.card B.card) :
    Split E h (A ∪ B) (F ∪ G) := by
  classical
  constructor
  · intro C hC
    rcases Finset.mem_union.mp hC with hC | hC
    · exact (f.sub C hC).trans Finset.subset_union_left
    · exact (g.sub C hC).trans Finset.subset_union_right
  · rw [Finset.coe_union]
    exact f.disj.union g.disj fun _ hi _ hj _ => d.mono (f.sub _ hi) (g.sub _ hj)
  · intro C hC
    exact (Finset.mem_union.mp hC).elim (f.good C) (g.good C)
  · refine (merge_loss E d F G).trans ?_
    rw [Finset.card_union_of_disjoint d]
    calc
      _ ≤ 2*h * (A.card * Nat.log 2 A.card) + 2*h * (B.card * Nat.log 2 B.card) +
          2 * (h * min A.card B.card) :=
        Nat.add_le_add (Nat.add_le_add f.loss g.loss) (Nat.mul_le_mul_left 2 cheap)
      _ = 2*h * (A.card * Nat.log 2 A.card + B.card * Nat.log 2 B.card + min A.card B.card) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (pay_smaller A.card B.card ha hb)

omit [DecidableEq V] in
/-- A block of order at most one has no internal incidence in a loopless graph. -/
private theorem tiny (E : Finset (Sym2 V)) (loopless : ∀ x : V, s(x,x) ∉ E)
    (W : Finset V) (h : W.card ≤ 1) : cutSize E W W = 0 := by
  classical
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  rintro ⟨x, y⟩ hxy
  obtain ⟨hm, he⟩ := Finset.mem_filter.mp hxy
  obtain ⟨hx, hy⟩ := Finset.mem_product.mp hm
  obtain rfl := Finset.card_le_one.mp h x hx y hy
  exact loopless x he

private theorem split_exists (E : Finset (Sym2 V)) (loopless : ∀ x : V, s(x,x) ∉ E)
    (h : ℕ) (W : Finset V) : ∃ F, Split E h W F := by
  classical
  induction W using Finset.strongInductionOn with | _ W ih =>
  by_cases hW : 1 < W.card
  · by_cases ok : Expands E h W
    · refine ⟨{W}, ?_, ?_, ?_, ?_⟩
      · simp
      · simp [Set.PairwiseDisjoint]
      · simpa using And.intro hW ok
      · simp [cutSize]
    · unfold Expands at ok
      push Not at ok
      obtain ⟨A, hA, cheap⟩ := ok
      let B := W \ A
      change cutSize E A B < h * min A.card B.card at cheap
      have hB : B ⊆ W := Finset.sdiff_subset
      have ha : 0 < A.card := by
        by_contra! hz
        simp [Nat.eq_zero_of_le_zero hz] at cheap
      have hb : 0 < B.card := by
        by_contra! hz
        simp [Nat.eq_zero_of_le_zero hz] at cheap
      have hsum : B.card + A.card = W.card := Finset.card_sdiff_add_card_eq_card hA
      have hAs : A ⊂ W := lt_of_le_of_ne hA fun eq => by rw [eq] at hsum; omega
      have hBs : B ⊂ W := lt_of_le_of_ne hB fun eq => by rw [eq] at hsum; omega
      obtain ⟨F, hf⟩ := ih A hAs
      obtain ⟨G, hg⟩ := ih B hBs
      have d : Disjoint A B := Finset.disjoint_sdiff
      have hu : A ∪ B = W := Finset.union_sdiff_of_subset hA
      exact ⟨F ∪ G, hu ▸ merge hf hg d ha hb cheap.le⟩
  · refine ⟨∅, by simp, by simp [Set.PairwiseDisjoint], by simp, ?_⟩
    simpa only [Finset.biUnion_empty, Finset.sdiff_empty, tiny E loopless W (by omega)] using
      (Nat.zero_le (2*h * (W.card * Nat.log 2 W.card)))

/-- Apply expansion to a singleton. Its cut has at most `C.card - 1` edges. -/
private theorem large_block {E : Finset (Sym2 V)} {h : ℕ} {C : Finset V}
    (hc : 1 < C.card) (hex : Expands E h C) : h < C.card := by
  classical
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < C.card by omega)
  have hs : {x} ⊆ C := Finset.singleton_subset_iff.mpr hx
  have hc' := Finset.card_sdiff_add_card_eq_card hs
  rw [Finset.card_singleton] at hc'
  have lo := hex {x} hs
  have hcomp : 1 ≤ (C \ {x}).card := by omega
  rw [Finset.card_singleton, min_eq_left hcomp, Nat.mul_one] at lo
  have hi : cutSize E {x} (C \ {x}) ≤ (C \ {x}).card := by
    simpa only [Finset.card_singleton, Nat.one_mul] using cutSize_le_card_mul E {x} (C \ {x})
  omega

private theorem linear_le_pow {k : ℕ} (hk : 32 ≤ k) : 40*(1+1000*(k+1)) ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ]
    have h₁ : 1000 ≤ 1+1000*(k+1) := by rw [mul_add, mul_one]; omega
    calc
      _ = 40*(1+1000*(k+1)) + 40*1000 := by ring
      _ ≤ 2^k + 2^k := Nat.add_le_add ih ((Nat.mul_le_mul_left 40 h₁).trans ih)
      _ = _ := (Nat.mul_two _).symm

set_option exponentiation.threshold 1000 in
/-- Integral logarithmic estimate, uniform in the graph and its order. -/
private theorem log_bound {t N : ℕ} (ht : 2^32 ≤ t) (hN : N ≤ 2*t^1000) :
    40 * Nat.log 2 N ≤ t := by
  let k := Nat.log 2 t
  have hk : 32 ≤ k := Nat.le_log_of_pow_le Nat.one_lt_two ht
  have htk : t ≤ 2^(k+1) := (Nat.lt_pow_succ_log_self Nat.one_lt_two t).le
  have hpow : N ≤ 2^(1 + 1000*(k+1)) := calc
    N ≤ 2*t^1000 := hN
    _ ≤ 2*(2^(k+1))^1000 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left htk _)
    _ = _ := by rw [pow_add 2 1, pow_one, Nat.mul_comm 1000, pow_mul]
  have hl := Nat.log_mono_right (b := 2) hpow
  rw [Nat.log_pow Nat.one_lt_two] at hl
  exact ((Nat.mul_le_mul_left 40 hl).trans (linear_le_pow hk)).trans
    (Nat.pow_log_le_self 2 (by intro he; simp [he] at ht))

private theorem count_blocks {E : Finset (Sym2 V)} {t : ℕ} {U : Finset V}
    {F : Finset (Finset V)} (p : Split E (t^998) U F) (ht : 2 ≤ t) (hN : U.card ≤ 2*t^1000) :
    F.card ≤ t^3 := by
  classical
  have hK : F.biUnion id ⊆ U := Finset.biUnion_subset.mpr p.sub
  have hsum : F.card * t^998 ≤ U.card := calc
    _ = ∑ _C ∈ F, t^998 := by simp
    _ ≤ ∑ C ∈ F, C.card := Finset.sum_le_sum fun C hC =>
      (large_block (p.good C hC).1 (p.good C hC).2).le
    _ = (F.biUnion id).card := (Finset.card_biUnion p.disj).symm
    _ ≤ _ := Finset.card_le_card hK
  apply Nat.le_of_mul_le_mul_right (hsum.trans (hN.trans ?_)) (pow_pos (by omega : 0 < t) _)
  calc
    2*t^1000 = 2*(t^2*t^998) := by rw [← pow_add]
    _ ≤ t*(t^2*t^998) := Nat.mul_le_mul_right _ ht
    _ = _ := by rw [← mul_assoc, pow_succ' t 2]

/-- Each specified vertex outside the clusters contributes at least `t^999`
incidences to the loss account. The integral log bound makes their number at
most `|U|/20`, enough to retain `|U|/5` specified vertices. -/
private theorem coverage {E : Finset (Sym2 V)} {t : ℕ} {U S : Finset V}
    {F : Finset (Finset V)} (p : Split E (t^998) U F) (ht : 0 < t)
    (hlog : 40 * Nat.log 2 U.card ≤ t) (hS : S ⊆ U) (h4 : U.card ≤ 4*S.card)
    (deg : ∀ x ∈ S, t^999 ≤ (nb E U x).card) : U.card ≤ 5*(S ∩ F.biUnion id).card := by
  classical
  let K := F.biUnion id
  let B := S \ K
  have bd : t^999 * B.card ≤ cutSize E (U \ K) U := calc
    _ = ∑ _x ∈ B, t^999 := by simp [Nat.mul_comm]
    _ ≤ ∑ x ∈ B, (nb E U x).card := Finset.sum_le_sum fun x hx => deg x (Finset.mem_sdiff.mp hx).1
    _ = cutSize E B U := (cutSize_eq_sum ..).symm
    _ ≤ _ := mono_left E U (Finset.sdiff_subset_sdiff_left K hS)
  have miss : 20 * B.card ≤ U.card := by
    apply Nat.le_of_mul_le_mul_left (c := t^999) _ (pow_pos ht _)
    calc
      t^999 * (20 * B.card) = 20 * (t^999 * B.card) := by ac_rfl
      _ ≤ 20 * (2*t^998 * (U.card * Nat.log 2 U.card)) := Nat.mul_le_mul_left _ (bd.trans p.loss)
      _ = t^998 * (40 * Nat.log 2 U.card) * U.card := by ring
      _ ≤ t^998 * t * U.card := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hlog)
      _ = _ := by rw [← pow_succ]
  have hsum : B.card + (S ∩ K).card = S.card := Finset.card_sdiff_add_card_inter S K
  change U.card ≤ 5*(S ∩ K).card
  omega

end CutSplitting

open Classical CutSplitting in
/-- Sparse-cut splitting before any omission of edges, at the scales of
`Peeling`. The threshold can be taken to be `2^32`, before choosing `V`. -/
theorem cut_splitting : ∃ t₀ : ℕ, ∀ {V : Type u} (t : ℕ) (U S : Finset V)
    (E : Finset (Sym2 V)), t₀ ≤ t → t^1000 ≤ U.card → U.card ≤ 2*t^1000 →
    On E U → S ⊆ U → U.card ≤ 4*S.card → (∀ x ∈ S, t^999 ≤ (nb E U x).card) →
    ∃ cl : Finset (Finset V), (∀ C ∈ cl, C ⊆ U) ∧ (cl : Set (Finset V)).PairwiseDisjoint id ∧
      cl.card ≤ t^3 ∧ (∀ C ∈ cl, 1 < C.card ∧ t^998 < C.card ∧
        ∀ X ⊆ C, t^998 * min X.card (C \ X).card ≤ cutSize E X (C \ X)) ∧
      U.card ≤ 5*(S ∩ cl.biUnion id).card := by
  classical
  refine ⟨2^32, fun {V} t U S E ht _ hN hOn hS h4 deg => ?_⟩
  have ht₂ : 2 ≤ t := (by decide : 2 ≤ 2^32).trans ht
  have loopless : ∀ x : V, s(x,x) ∉ E := fun x hx => (hOn _ _ hx).2.2 rfl
  obtain ⟨cl, p⟩ := split_exists E loopless (t^998) U
  refine ⟨cl, p.sub, p.disj, count_blocks p ht₂ hN, ?_, coverage p (by omega) (log_bound ht hN) hS h4 deg⟩
  intro C hC
  obtain ⟨hc, hex⟩ := p.good C hC
  exact ⟨hc, large_block hc hex, hex⟩

end EG184
