import Submission.Trident.ClusterDefs

/-! # Extracting a packing from good centers

In a good pencil, averaging the number of misses over ordered pairs of leaves
produces a common-neighbor block with a large core. The bound on bad pairs
then forces any two such blocks to be disjoint or equal.
-/

namespace Trident.Descent
open Finset Fintype SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- A high-degree center with few bad pairs and small total trident defect. -/
def GoodCenter (k D m : ℕ) (l : V) : Prop :=
  D ≤ G.degree l + m ∧ 100 * badN G k l ≤ D ^ 2 ∧
    2 * D * badN G k l + openN G k l ≤ m * (G.degree l) ^ 2

private noncomputable def badPair (k : ℕ) (a b : V) : ℕ :=
  if a = b ∨ w G a b ≠ k then 1 else 0

private noncomputable def openTriple (k : ℕ) (a b c : V) : ℕ :=
  if a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ w G a b = k ∧ w G a c = k ∧ cn G a b ≠ cn G a c
    then 1 else 0

/-- A miss is a repeated leaf at `a`, a wrong join size for `(a,b)`, or a
failure of `(a,c)` to give the same block. Taking `b = c` is not itself a miss. -/
private noncomputable def miss (k : ℕ) (a b c : V) : ℕ :=
  if a = b ∨ a = c ∨ w G a b ≠ k ∨ cn G a b ≠ cn G a c then 1 else 0

private theorem miss_le (k : ℕ) (a b c : V) :
    miss G k a b c ≤ badPair G k a b + badPair G k a c + openTriple G k a b c := by
  by_cases hab : a = b ∨ w G a b ≠ k
  · simp only [miss, badPair, if_pos hab]
    split <;> omega
  by_cases hac : a = c ∨ w G a c ≠ k
  · simp only [miss, badPair, if_pos hac]
    split <;> omega
  obtain ⟨hneab, hwab⟩ := not_or.mp hab
  obtain ⟨hneac, hwac⟩ := not_or.mp hac
  by_cases he : cn G a b = cn G a c
  · simp [miss, hneab, hneac, not_ne_iff.mp hwab, he]
  have hnebc : b ≠ c := fun h => he (congrArg (cn G a) h)
  simp [miss, badPair, openTriple, hneab, hneac, hnebc,
    not_ne_iff.mp hwab, not_ne_iff.mp hwac, he]

private theorem sum_pair_lifts {α : Type*} (N : Finset α)
    (p : α → α → ℕ) (q : α → α → α → ℕ) :
    (∑ a ∈ N, ∑ b ∈ N, ∑ c ∈ N, (p a b + p a c + q a b c)) =
      2 * N.card * (∑ a ∈ N, ∑ b ∈ N, p a b) + ∑ a ∈ N, ∑ b ∈ N, ∑ c ∈ N, q a b c := by
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id, ← mul_sum]
  ring

private theorem pencil_misses_le (k D : ℕ) (l : V) (hd : G.degree l ≤ D) :
    (∑ a ∈ G.neighborFinset l, ∑ b ∈ G.neighborFinset l, ∑ c ∈ G.neighborFinset l,
      miss G k a b c) ≤ 2 * D * badN G k l + openN G k l := by
  let N := G.neighborFinset l
  calc
    _ ≤ ∑ a ∈ N, ∑ b ∈ N, ∑ c ∈ N,
        (badPair G k a b + badPair G k a c + openTriple G k a b c) :=
      sum_le_sum fun a _ => sum_le_sum fun b _ => sum_le_sum fun c _ => miss_le G k a b c
    _ = 2 * N.card * badN G k l + openN G k l := sum_pair_lifts N (badPair G k) (openTriple G k)
    _ ≤ _ := by
      have hN : N.card ≤ D := (G.card_neighborFinset_eq_degree l).le.trans hd
      gcongr

private theorem block_of_good (k D m : ℕ) (l : V) (hgap : 10 * m < D)
    (hd : G.degree l ≤ D) (hl : GoodCenter G k D m l) :
    ∃ S : Finset V, l ∈ S ∧ S.card = k ∧ D ≤ (core G S).card + 2 * m := by
  let N := G.neighborFinset l
  have hN : N.card = G.degree l := G.card_neighborFinset_eq_degree l
  have hhigh := hl.1
  have hmN : m < N.card := by omega
  have hne : N.Nonempty := card_pos.mp (by omega)
  have hsum : (∑ a ∈ N, ∑ b ∈ N, ∑ c ∈ N, miss G k a b c) ≤ ∑ _a ∈ N, ∑ _b ∈ N, m := calc
    _ ≤ 2 * D * badN G k l + openN G k l := pencil_misses_le G k D l hd
    _ ≤ m * (G.degree l) ^ 2 := hl.2.2
    _ = _ := by simp only [sum_const, nsmul_eq_mul, Nat.cast_id, hN]; ring
  obtain ⟨a, ha, ha_sum⟩ := exists_le_of_sum_le hne hsum
  obtain ⟨b, hb, hb_sum⟩ := exists_le_of_sum_le hne ha_sum
  have hw : w G a b = k := by
    by_contra h
    have : N.card ≤ m := by simpa [miss, h] using hb_sum
    omega
  refine ⟨cn G a b, mem_cn.mpr ⟨((G.mem_neighborFinset l a).mp ha).symm,
    ((G.mem_neighborFinset l b).mp hb).symm⟩, hw, ?_⟩
  have hpart : (N.filter fun c => cn G a b = cn G a c).card +
      (N.filter fun c => ¬cn G a b = cn G a c).card = N.card :=
    card_filter_add_card_filter_not (fun c => cn G a b = cn G a c)
  have hfew : (N.filter fun c => ¬cn G a b = cn G a c).card ≤ m := calc
    _ = ∑ c ∈ N, (if ¬cn G a b = cn G a c then 1 else 0 : ℕ) := by
      simp only [sum_boole, Nat.cast_id]
    _ ≤ ∑ c ∈ N, miss G k a b c := sum_le_sum fun c _ => by
      by_cases h : cn G a b = cn G a c
      · simp [h]
      · simp [miss, h]
    _ ≤ m := hb_sum
  have hsub : (N.filter fun c => cn G a b = cn G a c) ⊆ core G (cn G a b) := by
    intro c hc
    apply (mem_core G).mpr
    intro v hv
    rw [(mem_filter.mp hc).2] at hv
    exact (mem_cn.mp hv).2.symm
  have := card_le_card hsub
  omega

private theorem core_sub_neighbors {A : Finset V} {j : V} (hj : j ∈ A) :
    core G A ⊆ G.neighborFinset j := fun u hu =>
  (G.mem_neighborFinset j u).mpr ((mem_core G).mp hu j hj)

private theorem subset_cn_of_core {A : Finset V} {a b : V} (ha : a ∈ core G A)
    (hb : b ∈ core G A) : A ⊆ cn G a b := fun v hv =>
  mem_cn.mpr ⟨((mem_core G).mp ha v hv).symm, ((mem_core G).mp hb v hv).symm⟩

/-- Every ordered pair in `C` contributes to `badN`, including the diagonal. -/
private theorem bad_square_le (k : ℕ) (l : V) (C : Finset V) (hsub : C ⊆ G.neighborFinset l)
    (hb : ∀ a ∈ C, ∀ b ∈ C, w G a b ≠ k) : C.card ^ 2 ≤ badN G k l := by
  have hrow (a : V) (ha : a ∈ C) : (∑ b ∈ C, badPair G k a b) = C.card := calc
    _ = ∑ _b ∈ C, (1 : ℕ) := sum_congr rfl fun b h => if_pos (Or.inr (hb a ha b h))
    _ = _ := by simp
  calc
    C.card ^ 2 = ∑ a ∈ C, ∑ b ∈ C, badPair G k a b := by rw [sum_const_nat hrow, pow_two]
    _ ≤ ∑ a ∈ C, ∑ b ∈ G.neighborFinset l, badPair G k a b :=
      sum_le_sum fun _ _ => sum_le_sum_of_subset hsub
    _ ≤ badN G k l := sum_le_sum_of_subset hsub

private theorem intersecting_blocks_eq {k D m : ℕ} (hgap : 10 * m < D)
    (hmax : ∀ v, G.degree v ≤ D) {l j : V} {S T : Finset V} (hl : GoodCenter G k D m l)
    (hlS : l ∈ S) (hjS : j ∈ S) (hjT : j ∈ T) (hS : S.card = k) (hT : T.card = k)
    (hs : D ≤ (core G S).card + 2 * m) (ht : D ≤ (core G T).card + 2 * m) : S = T := by
  let C := core G S ∩ core G T
  have hu : (core G S ∪ core G T).card ≤ D := calc
    _ ≤ (G.neighborFinset j).card :=
      card_le_card (union_subset (core_sub_neighbors G hjS) (core_sub_neighbors G hjT))
    _ = G.degree j := G.card_neighborFinset_eq_degree j
    _ ≤ D := hmax j
  have hcard : (core G S ∪ core G T).card + C.card = (core G S).card + (core G T).card :=
    card_union_add_card_inter _ _
  have hhalf : D < 2 * C.card := by omega
  by_contra hne
  have hbad : ∀ a ∈ C, ∀ b ∈ C, w G a b ≠ k := by
    intro a ha b hb hw
    apply hne
    have hScn : S ⊆ cn G a b := subset_cn_of_core G (mem_inter.mp ha).1 (mem_inter.mp hb).1
    have hTcn : T ⊆ cn G a b := subset_cn_of_core G (mem_inter.mp ha).2 (mem_inter.mp hb).2
    exact (eq_of_subset_of_card_le hScn (show w G a b ≤ S.card by omega)).trans
      (eq_of_subset_of_card_le hTcn (show w G a b ≤ T.card by omega)).symm
  have hsub : C ⊆ G.neighborFinset l := fun _ h => core_sub_neighbors G hlS (mem_inter.mp h).1
  have hcount := bad_square_le G k l C hsub hbad
  have hsq : D ^ 2 < (2 * C.card) ^ 2 := Nat.pow_lt_pow_left hhalf (by decide)
  have hfactor : (2 * C.card) ^ 2 ≤ 100 * C.card ^ 2 := by
    rw [mul_pow]; exact Nat.mul_le_mul_right _ (by decide)
  exact hsq.not_ge (hfactor.trans ((Nat.mul_le_mul_left 100 hcount).trans hl.2.1))

/-- Extract disjoint size-`k` blocks covering every good center. Every block's
simultaneous neighborhood has size at least `D - 2*m`. -/
theorem extract_packing (k D m : ℕ) (_hk : 1 ≤ k) (_hm : 0 < m) (hgap : 10 * m < D)
    (hmax : ∀ v, G.degree v ≤ D) :
    ∃ P : Packing V k, (∀ l, GoodCenter G k D m l → l ∈ P.covered) ∧
      ∀ S ∈ P.blocks, D ≤ (core G S).card + 2 * m := by
  choose S hmem hsize hcore using fun l : {x // GoodCenter G k D m x} =>
    block_of_good G k D m l.1 hgap (hmax l.1) l.2
  refine ⟨⟨univ.image S, ?_, ?_⟩, ?_, ?_⟩
  · intro A hA
    obtain ⟨l, _, rfl⟩ := mem_image.mp hA
    exact hsize l
  · intro A hA B hB hne
    obtain ⟨l, _, rfl⟩ := mem_image.mp hA
    obtain ⟨l', _, rfl⟩ := mem_image.mp hB
    apply Finset.disjoint_left.mpr
    intro j hj hj'
    exact hne (intersecting_blocks_eq G hgap hmax l.2 (hmem l) hj hj' (hsize l) (hsize l')
      (hcore l) (hcore l'))
  · intro l hl
    let i : {x // GoodCenter G k D m x} := ⟨l, hl⟩
    exact mem_biUnion.mpr ⟨S i, mem_image_of_mem S (mem_univ i), hmem i⟩
  · intro A hA
    obtain ⟨l, _, rfl⟩ := mem_image.mp hA
    exact hcore l

end Trident.Descent
