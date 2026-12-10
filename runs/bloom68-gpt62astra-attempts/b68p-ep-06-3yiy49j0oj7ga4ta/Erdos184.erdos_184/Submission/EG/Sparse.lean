import Submission.EG.Contracts

/-!
# The sparse reduction from a balanced separator

Peel long cycles, charging each one to its distinct edges. Split the remainder
once, duplicating only separator vertices. Both children have order at most
three quarters of the parent's, so their subtracted power terms pay for the
peeled cycles and the duplicated vertices.
-/

namespace EG.Sparse

section Pieces

variable {V : Type*} [DecidableEq V]

private lemma path_cons_cons (a b : V) (l : List V) :
    pathEdges (a :: b :: l) = insert s(a,b) (pathEdges (b :: l)) := by
  simp [pathEdges]

private lemma path_endpoints {x y : V} (l : List V) :
    s(x,y) ∈ pathEdges l → x ∈ l ∧ y ∈ l := by
  induction l with
  | nil => simp [pathEdges]
  | cons a l ih =>
    cases l with
    | nil => simp [pathEdges]
    | cons b l =>
      rw [path_cons_cons]
      intro he
      rcases Finset.mem_insert.mp he with he | he
      · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      · exact ⟨List.mem_cons_of_mem _ (ih he).1, List.mem_cons_of_mem _ (ih he).2⟩

private lemma card_pathEdges (l : List V) (hn : l.Nodup) :
    (pathEdges l).card = l.length - 1 := by
  induction l with
  | nil => simp [pathEdges]
  | cons a l ih =>
    cases l with
    | nil => simp [pathEdges]
    | cons b l =>
      have hf : s(a,b) ∉ pathEdges (b :: l) :=
        fun h => (List.nodup_cons.mp hn).1 (path_endpoints _ h).1
      rw [path_cons_cons, Finset.card_insert_of_notMem hf, ih hn.of_cons]
      simp

/-- Closing a simple path of at least three vertices uses exactly one edge per vertex. -/
lemma card_cycEdges (l : List V) (hn : l.Nodup) (hl : 3 ≤ l.length) :
    (cycEdges l).card = l.length := by
  obtain _ | ⟨a, l⟩ := l <;> [simp at hl; skip]
  obtain _ | ⟨b, l⟩ := l <;> [simp at hl; skip]
  obtain _ | ⟨c, l⟩ := l <;> [simp at hl; skip]
  have hrot : (b :: c :: (l ++ [a])).Nodup :=
    List.nodup_append_comm.mpr (show ([a] ++ (b :: c :: l)).Nodup from hn)
  have hf : s(a,b) ∉ pathEdges (b :: c :: (l ++ [a])) := by
    rw [path_cons_cons]
    intro he
    rcases Finset.mem_insert.mp he with he | he
    · rcases Sym2.eq_iff.mp he with ⟨hab, _⟩ | ⟨hac, _⟩
      · exact (List.nodup_cons.mp hn).1 (by simp [hab])
      · exact (List.nodup_cons.mp hn).1 (by simp [hac])
    · exact (List.nodup_cons.mp hrot).1 (path_endpoints _ he).2
  change (pathEdges (a :: b :: c :: (l ++ [a]))).card = _
  rw [path_cons_cons, Finset.card_insert_of_notMem hf, card_pathEdges _ hrot]
  simp

/-- Disjoint edge sets can be decomposed independently; the costs add. -/
lemma decomp_union {E F : Edges V} {k m : ℕ} (hef : Disjoint E F)
    (he : Decomp E k) (hf : Decomp F m) : Decomp (E ∪ F) (k + m) := by
  classical
  obtain ⟨D, hD, hd, rfl, hk⟩ := he
  obtain ⟨J, hJ, hj, rfl, hm⟩ := hf
  refine ⟨D ∪ J, ?_, ?_, Finset.union_biUnion, (Finset.card_union_le ..).trans (add_le_add hk hm)⟩
  · intro P hP
    rcases Finset.mem_union.mp hP with h | h
    · exact hD P h
    · exact hJ P h
  · rw [Finset.coe_union]
    apply hd.union hj
    intro P hP Q hQ _
    exact hef.mono (Finset.subset_biUnion_of_mem id hP) (Finset.subset_biUnion_of_mem id hQ)

private lemma decomp_one {P : Edges V} (hP : Piece P) : Decomp P 1 := by
  classical
  refine ⟨{P}, ?_, ?_, ?_, by simp⟩
  · simpa using hP
  · simp [Set.pairwiseDisjoint_singleton]
  · simp

end Pieces

/-- Stop at bounded circumference, retaining a lift for *any* decomposition of
what remains. The integral edge charge also holds when no cycles were peeled. -/
lemma peel (E : Edges ℕ) (t : ℕ) :
    ∃ (R : Edges ℕ) (r : ℕ), R ⊆ E ∧ CircAtMost R t ∧ r * (t + 1) ≤ E.card ∧
      ∀ k, Decomp R k → Decomp E (r + k) := by
  classical
  by_cases h : CircAtMost E t
  · exact ⟨E, 0, Finset.Subset.rfl, h, by simp, by simp⟩
  · unfold CircAtMost at h
    push Not at h
    obtain ⟨l, hn, hl, hs, hlong⟩ := h
    let P := cycEdges l
    have hP : Piece P := Or.inr ⟨l, hn, hl, rfl⟩
    have hcard : P.card = l.length := card_cycEdges l hn hl
    have hsub : P.card ≤ E.card := Finset.card_le_card hs
    have hdel : (E \ P).card = E.card - P.card := Finset.card_sdiff_of_subset hs
    have hlt : (E \ P).card < E.card := by omega
    obtain ⟨R, r, hR, hcirc, hr, lift⟩ := peel (E \ P) t
    refine ⟨R, r + 1, hR.trans Finset.sdiff_subset, hcirc, ?_, ?_⟩
    · rw [add_mul, one_mul]
      omega
    · intro k hk
      have hd := decomp_union Finset.disjoint_sdiff (decomp_one hP) (lift k hk)
      rw [Finset.union_sdiff_of_subset hs] at hd
      simpa [Nat.add_comm, Nat.add_assoc, Nat.add_left_comm] using hd
termination_by E.card

/-- Assign all edges on the first child to it, in particular all edges inside
`C`. No edge of the complement then touches `A`. -/
private lemma split_edges {R : Edges ℕ} {S A B C : Finset ℕ} (hOn : On R S)
    (hS : A ∪ B ∪ C = S) (hc : NoCross R A B) :
    ∃ EA EB : Edges ℕ, EA ⊆ R ∧ EB ⊆ R ∧ On EA (A ∪ C) ∧ On EB (B ∪ C) ∧
      Disjoint EA EB ∧ EA ∪ EB = R := by
  let EA := induced R (A ∪ C)
  have hEA : EA ⊆ R := Finset.inter_subset_left
  refine ⟨EA, R \ EA, hEA, Finset.sdiff_subset, ?_, ?_, Finset.disjoint_sdiff,
    Finset.union_sdiff_of_subset hEA⟩
  · intro x y hxy
    obtain ⟨he, hmem⟩ := Finset.mem_inter.mp hxy
    obtain ⟨hx, hy⟩ := Finset.mk_mem_sym2_iff.mp hmem
    exact ⟨hx, hy, (hOn x y he).2.2⟩
  · intro x y hxy
    obtain ⟨he, hnot⟩ := Finset.mem_sdiff.mp hxy
    obtain ⟨hx, hy, hne⟩ := hOn x y he
    rw [← hS] at hx hy
    have hnotAC : ¬ (x ∈ A ∪ C ∧ y ∈ A ∪ C) := fun h =>
      hnot (Finset.mem_inter.mpr ⟨he, Finset.mk_mem_sym2_iff.mpr h⟩)
    have hnotAB : ¬ (x ∈ A ∧ y ∈ B) := fun h => hc x h.1 y h.2 he
    have hnotBA : ¬ (x ∈ B ∧ y ∈ A) := fun h => hc y h.2 x h.1 (by rwa [Sym2.eq_swap])
    simp only [Finset.mem_union] at hx hy hnotAC ⊢
    tauto

section Estimates

open Filter

private noncomputable abbrev peelExp : ℝ := 1 - eps / 2
private noncomputable abbrev d : ℝ := eps / 8
private noncomputable abbrev gain : ℝ := (3 / 4 : ℝ) ^ (-d)
private noncomputable def threshold (N : ℕ) : ℕ := ⌊(N : ℝ) ^ peelExp⌋₊

/-- Each peeled cycle pays more than the unrounded threshold in edges. -/
private lemma peel_count_le {N r e : ℕ} (hN : 0 < (N : ℝ))
    (hr : r * (threshold N + 1) ≤ e) (he : (e : ℝ) ≤ (N : ℝ) ^ (2 - eps)) :
    (r : ℝ) ≤ (N : ℝ) ^ peelExp := by
  have ht : (N : ℝ) ^ peelExp ≤ (threshold N : ℝ) + 1 := (Nat.lt_floor_add_one _).le
  have hr' : (r : ℝ) * ((threshold N : ℝ) + 1) ≤ (e : ℝ) := by exact_mod_cast hr
  have hsq : (N : ℝ) ^ peelExp * (N : ℝ) ^ peelExp = (N : ℝ) ^ (2 - eps) := by
    rw [← Real.rpow_add hN, show peelExp + peelExp = 2 - eps by dsimp [peelExp]; ring]
  apply (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos hN peelExp)).mp
  exact (mul_le_mul_of_nonneg_left ht r.cast_nonneg).trans (hr'.trans (he.trans_eq hsq.symm))

/-- Any fixed constant is eventually absorbed by a strict exponent gap. -/
private lemma scaled_rpow_le (a b K : ℝ) (hab : a < b) :
    ∀ᶠ N : ℕ in atTop, K * (N : ℝ) ^ a ≤ (N : ℝ) ^ b := by
  have ht : Tendsto (fun N : ℕ => (N : ℝ) ^ (b - a)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hab)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop K), eventually_gt_atTop (0 : ℕ)] with N hK hN
  calc K * (N : ℝ) ^ a ≤ (N : ℝ) ^ (b - a) * (N : ℝ) ^ a :=
         mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg N.cast_nonneg _)
       _ = (N : ℝ) ^ b := by rw [← Real.rpow_add (Nat.cast_pos.mpr hN), sub_add_cancel]

/-- Bounding the child orders above bounds their power *per vertex* below. -/
private lemma child_power {n a b : ℝ} (hn : 0 < n) (ha : 0 < a) (hb : 0 < b)
    (ha' : a ≤ 3 / 4 * n) (hb' : b ≤ 3 / 4 * n) (hsum : n ≤ a + b) :
    gain * n ^ (1 - d) ≤ a ^ (1 - d) + b ^ (1 - d) := by
  have term (x : ℝ) (hx : 0 < x) (hxu : x ≤ 3 / 4 * n) :
      x * (3 / 4 * n) ^ (-d) ≤ x ^ (1 - d) := calc
    _ ≤ x * x ^ (-d) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hx hxu (by norm_num [d, eps])) hx.le
    _ = _ := by rw [sub_eq_add_neg, Real.rpow_add hx, Real.rpow_one]
  calc gain * n ^ (1 - d) = n * (3 / 4 * n) ^ (-d) := by
         rw [Real.mul_rpow (by norm_num : 0 ≤ (3 / 4 : ℝ)) hn.le,
           sub_eq_add_neg, Real.rpow_add hn, Real.rpow_one]
         dsimp [gain]
         ring
       _ ≤ (a + b) * (3 / 4 * n) ^ (-d) :=
         mul_le_mul_of_nonneg_right hsum (Real.rpow_nonneg (by positivity) _)
       _ = a * (3 / 4 * n) ^ (-d) + b * (3 / 4 * n) ^ (-d) := add_mul ..
       _ ≤ _ := add_le_add (term a ha ha') (term b hb hb')

/-- The gain over the parent is a fixed positive multiple of `N^(1-d)`,
whereas the peeled cycles and separator cost at most `2*N^peelExp + 2`. -/
private lemma eventually_budget : ∀ᶠ N : ℕ in atTop,
    8 * (threshold N + 2) ≤ N ∧
    ∀ a b c r : ℕ, 0 < a → 0 < b → 4 * a ≤ 3 * N → 4 * b ≤ 3 * N →
      a + b = N + c → c ≤ threshold N + 2 → (r : ℝ) ≤ (N : ℝ) ^ peelExp →
      (r : ℝ) + potential a + potential b ≤ potential N := by
  have hgain : 1 < gain := Real.one_lt_rpow_of_pos_of_lt_one_of_neg
    (by norm_num) (by norm_num) (by norm_num [d, eps])
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    scaled_rpow_le peelExp 1 24 (by norm_num [peelExp, eps]),
    scaled_rpow_le peelExp (1 - d) (8 / (gain - 1)) (by norm_num [peelExp, d, eps])]
    with N hN hsize hgap
  have hN' : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hp : 1 ≤ (N : ℝ) ^ peelExp := Real.one_le_rpow hN' (by norm_num [peelExp, eps])
  have ht : (threshold N : ℝ) ≤ (N : ℝ) ^ peelExp := Nat.floor_le (by positivity)
  rw [Real.rpow_one] at hsize
  rw [div_mul_eq_mul_div, div_le_iff₀ (sub_pos.mpr hgain)] at hgap
  constructor
  · have : (8 : ℝ) * ((threshold N : ℝ) + 2) ≤ N := by linarith
    exact_mod_cast this
  · intro a b c r ha hb ha' hb' hsum hc hr
    have bound (x : ℕ) (hx : 4 * x ≤ 3 * N) : (x : ℝ) ≤ 3 / 4 * (N : ℝ) := by
      have : 4 * (x : ℝ) ≤ 3 * (N : ℝ) := by exact_mod_cast hx
      linarith
    have hsum' : (a : ℝ) + b = (N : ℝ) + c := by exact_mod_cast hsum
    have hc' : (c : ℝ) ≤ (threshold N : ℝ) + 2 := by exact_mod_cast hc
    have hpow := child_power (zero_lt_one.trans_le hN') (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr hb)
      (bound a ha') (bound b hb') (by linarith [c.cast_nonneg (α := ℝ)])
    unfold potential
    nlinarith only [hsum', hc', hr, ht, hp, hgap, hpow]

end Estimates

end EG.Sparse

namespace EG

open Filter Sparse

/-- A balanced separator for bounded circumference gives the sparse induction step. -/
theorem sparseStep_of_sep : BalSep → SparseStep := by
  intro sep
  unfold SparseStep
  filter_upwards [eventually_budget] with N hbudget
  obtain ⟨hsize, hpay⟩ := hbudget
  intro S E hcard hOn he
  have hpos : 0 < N := by omega
  obtain ⟨R, r, hRE, hcirc, hr, lift⟩ := peel E (threshold N)
  have hRS : On R S := fun x y hxy => hOn x y (hRE hxy)
  obtain ⟨A, B, C, hcover, hAB, hAC, hBC, hcross, hc, ha, hb⟩ :=
    sep S R (threshold N) hRS hcirc (by rwa [hcard])
  obtain ⟨EA, EB, hEA, hEB, hOnA, hOnB, hdis, hpart⟩ := split_edges hRS hcover hcross
  have hsum : A.card + B.card + C.card = N := by
    rw [← Finset.card_union_of_disjoint hAB,
      ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩), hcover, hcard]
  have hA := Finset.card_union_of_disjoint hAC
  have hB := Finset.card_union_of_disjoint hBC
  rw [hcard] at ha hb
  refine ⟨A ∪ C, B ∪ C, EA, EB, r, ?_, ?_, hEA.trans hRE, hEB.trans hRE, hOnA, hOnB,
    by omega, by omega, ?_, ?_⟩
  · rw [← hcover]
    exact Finset.union_subset (Finset.subset_union_left.trans Finset.subset_union_left)
      Finset.subset_union_right
  · rw [← hcover]
    exact Finset.union_subset (Finset.subset_union_right.trans Finset.subset_union_left)
      Finset.subset_union_right
  · exact hpay _ _ C.card r (by omega) (by omega) (by omega) (by omega) (by omega) hc
      (peel_count_le (Nat.cast_pos.mpr hpos) hr he)
  · intro ka kb hka hkb
    have hd := decomp_union hdis hka hkb
    rw [hpart] at hd
    simpa only [Nat.add_assoc] using lift _ hd

end EG
