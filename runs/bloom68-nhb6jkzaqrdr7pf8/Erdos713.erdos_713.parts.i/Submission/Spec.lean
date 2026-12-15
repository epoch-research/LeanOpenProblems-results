import FormalConjecturesUtil
import Submission.SymplecticPolarity
import Submission.PartialLatinSquare
import Submission.UpperBound

/-!
# Erdős Problem 713

*References:*
- [erdosproblems.com/713](https://www.erdosproblems.com/713)
- [Er67d] Erdős, P., *Some recent results on extremal problems in graph theory. {R}esults*. (1967),
  117--123 (English); pp. 124--130 (French).
- [ErSi70] Erdős, P. and Simonovits, M., *Some extremal problems in graph theory*. Combinatorial
  theory and its applications, I-III (Proc. Colloq., Balatonfüred, 1969) (1970), 377-390.
- [FrFu87] Frankl, P. and Füredi, Z., *Exact solution of some Turán-type problems*. J. Combin.
  Theory Ser. A (1987), 226--262.
- [FuGe21] Füredi, Zoltán and Gerbner, Dániel, *Hypergraphs without exponents*. J. Combin. Theory
  Ser. A (2021), Paper No. 105517, 9.
-/

open Filter SimpleGraph

namespace Erdos713

variable {V : Type*}

/-- The split `G15` vertex map on `Fin 15` for the `c₂ = c'₂` (`F_{14}`) case when
    `a₁` has a second common neighbor `ℓ'₁ ≠ ℓ₁` with `d₂`. -/
def splitG15Map (d₂ ℓ₁ ℓ'₁ ℓ₂ ℓ₃ a₁ a₂ b₁ b₂ c₁ c₂ ℓ₁₂ ℓ₃₄ ℓ₁₄ ℓ₂₃ : V) : Fin 15 → V
  | ⟨0, _⟩ => c₁
  | ⟨1, _⟩ => c₂
  | ⟨2, _⟩ => b₁
  | ⟨3, _⟩ => b₂
  | ⟨4, _⟩ => d₂
  | ⟨5, _⟩ => a₁
  | ⟨6, _⟩ => a₂
  | ⟨7, _⟩ => ℓ₃
  | ⟨8, _⟩ => ℓ₂
  | ⟨9, _⟩ => ℓ₁₂
  | ⟨10, _⟩ => ℓ₁₄
  | ⟨11, _⟩ => ℓ₃₄
  | ⟨12, _⟩ => ℓ₂₃
  | ⟨13, _⟩ => ℓ'₁
  | ⟨14, _⟩ => ℓ₁

/-- Partition of `Fin 15` into 6 vertex groups for `splitG15Map`. -/
def splitG15Grp : Fin 15 → Fin 6
  | ⟨0, _⟩ => 4
  | ⟨1, _⟩ => 4
  | ⟨2, _⟩ => 3
  | ⟨3, _⟩ => 3
  | ⟨4, _⟩ => 0
  | ⟨5, _⟩ => 2
  | ⟨6, _⟩ => 2
  | ⟨7, _⟩ => 1
  | ⟨8, _⟩ => 1
  | ⟨9, _⟩ => 5
  | ⟨10, _⟩ => 5
  | ⟨11, _⟩ => 5
  | ⟨12, _⟩ => 5
  | ⟨13, _⟩ => 1
  | ⟨14, _⟩ => 1

theorem splitG15Map_adj {H : SimpleGraph V}
    {d₂ ℓ₁ ℓ'₁ ℓ₂ ℓ₃ a₁ a₂ b₁ b₂ c₁ c₂ ℓ₁₂ ℓ₃₄ ℓ₁₄ ℓ₂₃ : V}
    (hd2_l'1 : H.Adj d₂ ℓ'₁) (hd2_l2 : H.Adj d₂ ℓ₂) (hd2_l3 : H.Adj d₂ ℓ₃)
    (ha1_l1 : H.Adj a₁ ℓ₁) (ha1_l'1 : H.Adj a₁ ℓ'₁) (ha2_l1 : H.Adj a₂ ℓ₁)
    (hb1_l2 : H.Adj b₁ ℓ₂) (hb2_l2 : H.Adj b₂ ℓ₂)
    (hc1_l3 : H.Adj c₁ ℓ₃) (hc2_l3 : H.Adj c₂ ℓ₃)
    (ha1_12 : H.Adj a₁ ℓ₁₂) (hb1_12 : H.Adj b₁ ℓ₁₂) (hc1_12 : H.Adj c₁ ℓ₁₂)
    (ha2_34 : H.Adj a₂ ℓ₃₄) (hb2_34 : H.Adj b₂ ℓ₃₄) (hc1_34 : H.Adj c₁ ℓ₃₄)
    (ha1_14 : H.Adj a₁ ℓ₁₄) (hb2_14 : H.Adj b₂ ℓ₁₄) (hc2_14 : H.Adj c₂ ℓ₁₄)
    (ha2_23 : H.Adj a₂ ℓ₂₃) (hb1_23 : H.Adj b₁ ℓ₂₃) (hc2_23 : H.Adj c₂ ℓ₂₃) :
    ∀ u v : Fin 15, G15.Adj u v →
      H.Adj (splitG15Map d₂ ℓ₁ ℓ'₁ ℓ₂ ℓ₃ a₁ a₂ b₁ b₂ c₁ c₂ ℓ₁₂ ℓ₃₄ ℓ₁₄ ℓ₂₃ u)
            (splitG15Map d₂ ℓ₁ ℓ'₁ ℓ₂ ℓ₃ a₁ a₂ b₁ b₂ c₁ c₂ ℓ₁₂ ℓ₃₄ ℓ₁₄ ℓ₂₃ v) := by
  let f := splitG15Map d₂ ℓ₁ ℓ'₁ ℓ₂ ℓ₃ a₁ a₂ b₁ b₂ c₁ c₂ ℓ₁₂ ℓ₃₄ ℓ₁₄ ℓ₂₃
  have hadj_dir : ∀ u v : Fin 15, (u, v) ∈ g15Edges → H.Adj (f u) (f v) := by
    intro u v h
    simp only [g15Edges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hc1_l3
    · exact hc2_l3
    · exact hb1_l2
    · exact hb2_l2
    · exact hc1_12
    · exact hb1_12
    · exact hc2_14
    · exact hb2_14
    · exact hc1_34
    · exact hb2_34
    · exact hc2_23
    · exact hb1_23
    · exact hd2_l3
    · exact hd2_l2
    · exact ha1_12
    · exact ha1_14
    · exact ha2_34
    · exact ha2_23
    · exact hd2_l'1
    · exact ha1_l'1
    · exact ha1_l1
    · exact ha2_l1
  intro u v huv
  change ((u, v) ∈ g15Edges || (v, u) ∈ g15Edges) = true at huv
  rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at huv
  rcases huv with h | h
  · exact hadj_dir u v h
  · exact (hadj_dir v u h).symm

/-- **The Split `G15` Rectangle Theorem (`c₂ = c'₂` / `F_{14}` case)**:
    On any 3-claw `(d₂; ℓ₁, ℓ₂, ℓ₃)` in a `G15`-free graph `H`, if `a₁` has a second common
    neighbor `ℓ'₁ ≠ ℓ₁` with `d₂`, then no `2 × 2` rectangle of `GoodQuad`s can have `c₂ = c'₂`. -/
theorem false_of_free_G15_of_split_goodQuad_rect [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj]
    (hfree : G15.Free H)
    {d₂ ℓ₁ ℓ'₁ ℓ₂ ℓ₃ : V}
    (h12 : ℓ₁ ≠ ℓ₂) (h13 : ℓ₁ ≠ ℓ₃) (h23 : ℓ₂ ≠ ℓ₃) (hl'1_ne : ℓ'₁ ≠ ℓ₁)
    {a₁ a₂ b₁ b₂ c₁ c₂ c'₂ ℓ₁₂ ℓ₃₄ ℓ₁₄ ℓ₂₃ : V}
    (hadj_d2_l1 : H.Adj d₂ ℓ₁) (hadj_d2_l'1 : H.Adj d₂ ℓ'₁)
    (hadj_a1_l1 : H.Adj a₁ ℓ₁) (hadj_a1_l'1 : H.Adj a₁ ℓ'₁)
    (ha₁_ne_d2 : a₁ ≠ d₂) (ha₁_not_d2 : ¬H.Adj d₂ a₁)
    (ha₁_not_l2 : ¬H.Adj a₁ ℓ₂) (ha₁_not_l3 : ¬H.Adj a₁ ℓ₃)
    (ha₂ : a₂ ∈ Branch H d₂ ℓ₁)
    (hb₁ : b₁ ∈ Branch H d₂ ℓ₂) (hb₂ : b₂ ∈ Branch H d₂ ℓ₂)
    (hc₁ : c₁ ∈ Branch H d₂ ℓ₃) (hc₂ : c₂ ∈ Branch H d₂ ℓ₃) (hc'₂ : c'₂ ∈ Branch H d₂ ℓ₃)
    (ha₂_not_d2 : ¬H.Adj d₂ a₂)
    (hb₁_not_d2 : ¬H.Adj d₂ b₁) (hb₂_not_d2 : ¬H.Adj d₂ b₂)
    (hc₁_not_d2 : ¬H.Adj d₂ c₁) (hc₂_not_d2 : ¬H.Adj d₂ c₂)
    (hl12_not_d2 : ¬H.Adj d₂ ℓ₁₂) (hl34_not_d2 : ¬H.Adj d₂ ℓ₃₄)
    (hl14_not_d2 : ¬H.Adj d₂ ℓ₁₄) (hl23_not_d2 : ¬H.Adj d₂ ℓ₂₃)
    (hq11 : GoodQuad H ℓ₁ ℓ₂ ℓ₃ a₁ b₁ c₁ ℓ₁₂)
    (hq22 : GoodQuad H ℓ₁ ℓ₂ ℓ₃ a₂ b₂ c₁ ℓ₃₄)
    (hq12 : GoodQuad H ℓ₁ ℓ₂ ℓ₃ a₁ b₂ c₂ ℓ₁₄)
    (hq21 : GoodQuad H ℓ₁ ℓ₂ ℓ₃ a₂ b₁ c'₂ ℓ₂₃)
    (hc_eq : c₂ = c'₂) :
    False := by
  subst hc_eq
  by_cases ha : a₁ = a₂
  · subst ha
    exact hl'1_ne ((mem_branch.mp ha₂).2.2.2 ℓ'₁ hadj_a1_l'1 hadj_d2_l'1)
  have hb : b₁ ≠ b₂ := by
    intro hb_eq
    subst hb_eq
    exact ha (hq11.col_inj hq22)
  have hc1_c2 : c₁ ≠ c₂ := by
    intro hcc
    subst hcc
    exact hb (hq11.row_inj hq12)
  have hl12_l34 : ℓ₁₂ ≠ ℓ₃₄ := fun h => ha (hq11.eq_a_of_eq_l (h ▸ hq22))
  have hl12_l14 : ℓ₁₂ ≠ ℓ₁₄ := fun h => hb (hq11.eq_b_of_eq_l (h ▸ hq12))
  have hl12_l23 : ℓ₁₂ ≠ ℓ₂₃ := fun h => ha (hq11.eq_a_of_eq_l (h ▸ hq21))
  have hl34_l14 : ℓ₃₄ ≠ ℓ₁₄ := fun h => ha (hq22.eq_a_of_eq_l (h ▸ hq12)).symm
  have hl34_l23 : ℓ₃₄ ≠ ℓ₂₃ := fun h => hb (hq22.eq_b_of_eq_l (h ▸ hq21)).symm
  have hl14_l23 : ℓ₁₄ ≠ ℓ₂₃ := fun h => ha (hq12.eq_a_of_eq_l (h ▸ hq21))
  have hadj_d2_l2 : H.Adj d₂ ℓ₂ := branch_d2_adj hb₁
  have hadj_d2_l3 : H.Adj d₂ ℓ₃ := branch_d2_adj hc₁
  have hl'1_l2 : ℓ'₁ ≠ ℓ₂ := fun h => ha₁_not_l2 (h ▸ hadj_a1_l'1)
  have hl'1_l3 : ℓ'₁ ≠ ℓ₃ := fun h => ha₁_not_l3 (h ▸ hadj_a1_l'1)
  apply hfree
  let f := splitG15Map d₂ ℓ₁ ℓ'₁ ℓ₂ ℓ₃ a₁ a₂ b₁ b₂ c₁ c₂ ℓ₁₂ ℓ₃₄ ℓ₁₄ ℓ₂₃
  have hadj : ∀ u v : Fin 15, G15.Adj u v → H.Adj (f u) (f v) :=
    splitG15Map_adj hadj_d2_l'1 hadj_d2_l2 hadj_d2_l3
      hadj_a1_l1 hadj_a1_l'1 (branch_adj ha₂)
      (branch_adj hb₁) (branch_adj hb₂)
      (branch_adj hc₁) (branch_adj hc₂)
      hq11.uc_ab.1 hq11.uc_ab.2.1 hq11.uc_ac.2.1
      hq22.uc_ab.1 hq22.uc_ab.2.1 hq22.uc_ac.2.1
      hq12.uc_ab.1 hq12.uc_ab.2.1 hq12.uc_ac.2.1
      hq21.uc_ab.1 hq21.uc_ab.2.1 hq21.uc_ac.2.1
  let P : Fin 6 → V → Prop
    | ⟨0, _⟩, x => x = d₂
    | ⟨1, _⟩, x => H.Adj d₂ x
    | ⟨2, _⟩, x => x ≠ d₂ ∧ ¬H.Adj d₂ x ∧ H.Adj x ℓ₁ ∧ ¬H.Adj x ℓ₂ ∧ ¬H.Adj x ℓ₃
    | ⟨3, _⟩, x => x ≠ d₂ ∧ ¬H.Adj d₂ x ∧ ¬H.Adj x ℓ₁ ∧ H.Adj x ℓ₂ ∧ ¬H.Adj x ℓ₃
    | ⟨4, _⟩, x => x ≠ d₂ ∧ ¬H.Adj d₂ x ∧ ¬H.Adj x ℓ₁ ∧ ¬H.Adj x ℓ₂ ∧ H.Adj x ℓ₃
    | ⟨5, _⟩, x => x ≠ d₂ ∧ ¬H.Adj d₂ x ∧ ¬H.Adj x ℓ₁ ∧ ¬H.Adj x ℓ₂ ∧ ¬H.Adj x ℓ₃
  have hP_lt : ∀ i j : Fin 6, i < j → ∀ x : V, P i x → P j x → False := by
    intro i j hij x hi hj
    fin_cases i <;> fin_cases j <;> try ( revert hij; decide )
    · exact H.ne_of_adj hj hi.symm
    all_goals
      dsimp only [P] at hi hj
      tauto
  have hP_eq : ∀ i j : Fin 6, ∀ x : V, P i x → P j x → i = j := by
    intro i j x hi hj
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact (hP_lt i j hij x hi hj).elim
    · rfl
    · exact (hP_lt j i hji x hj hi).elim
  have hfP : ∀ u : Fin 15, P (splitG15Grp u) (f u) := by
    intro u
    fin_cases u
    · refine ⟨(mem_branch.mp hc₁).1, hc₁_not_d2, ?_, ?_, branch_adj hc₁⟩
      · exact fun h => h13 ((mem_branch.mp hc₁).2.2.2 ℓ₁ h hadj_d2_l1)
      · exact fun h => h23 ((mem_branch.mp hc₁).2.2.2 ℓ₂ h hadj_d2_l2)
    · refine ⟨(mem_branch.mp hc₂).1, hc₂_not_d2, ?_, ?_, branch_adj hc₂⟩
      · exact fun h => h13 ((mem_branch.mp hc₂).2.2.2 ℓ₁ h hadj_d2_l1)
      · exact fun h => h23 ((mem_branch.mp hc₂).2.2.2 ℓ₂ h hadj_d2_l2)
    · refine ⟨(mem_branch.mp hb₁).1, hb₁_not_d2, ?_, branch_adj hb₁, ?_⟩
      · exact fun h => h12 ((mem_branch.mp hb₁).2.2.2 ℓ₁ h hadj_d2_l1)
      · exact fun h => h23 ((mem_branch.mp hb₁).2.2.2 ℓ₃ h hadj_d2_l3).symm
    · refine ⟨(mem_branch.mp hb₂).1, hb₂_not_d2, ?_, branch_adj hb₂, ?_⟩
      · exact fun h => h12 ((mem_branch.mp hb₂).2.2.2 ℓ₁ h hadj_d2_l1)
      · exact fun h => h23 ((mem_branch.mp hb₂).2.2.2 ℓ₃ h hadj_d2_l3).symm
    · rfl
    · exact ⟨ha₁_ne_d2, ha₁_not_d2, hadj_a1_l1, ha₁_not_l2, ha₁_not_l3⟩
    · refine ⟨(mem_branch.mp ha₂).1, ha₂_not_d2, branch_adj ha₂, ?_, ?_⟩
      · exact fun h => h12 ((mem_branch.mp ha₂).2.2.2 ℓ₂ h hadj_d2_l2).symm
      · exact fun h => h13 ((mem_branch.mp ha₂).2.2.2 ℓ₃ h hadj_d2_l3).symm
    · exact hadj_d2_l3
    · exact hadj_d2_l2
    · exact ⟨fun h : ℓ₁₂ = d₂ => ha₁_not_d2 (h ▸ hq11.uc_ab.1).symm, hl12_not_d2, hq11.not_adj_l1, hq11.not_adj_l2, hq11.not_adj_l3⟩
    · exact ⟨fun h : ℓ₁₄ = d₂ => ha₁_not_d2 (h ▸ hq12.uc_ab.1).symm, hl14_not_d2, hq12.not_adj_l1, hq12.not_adj_l2, hq12.not_adj_l3⟩
    · exact ⟨fun h : ℓ₃₄ = d₂ => ha₂_not_d2 (h ▸ hq22.uc_ab.1).symm, hl34_not_d2, hq22.not_adj_l1, hq22.not_adj_l2, hq22.not_adj_l3⟩
    · exact ⟨fun h : ℓ₂₃ = d₂ => ha₂_not_d2 (h ▸ hq21.uc_ab.1).symm, hl23_not_d2, hq21.not_adj_l1, hq21.not_adj_l2, hq21.not_adj_l3⟩
    · exact hadj_d2_l'1
    · exact hadj_d2_l1
  have hinj_lt : ∀ u v : Fin 15, u < v → f u ≠ f v := by
    intro u v huv heq
    have hgrp : splitG15Grp u = splitG15Grp v :=
      hP_eq (splitG15Grp u) (splitG15Grp v) (f u) (hfP u) (heq ▸ hfP v)
    fin_cases u <;> fin_cases v <;> try ( revert huv hgrp; decide )
    · exact hc1_c2 heq
    · exact hb heq
    · exact ha heq
    · exact h23 heq.symm
    · exact hl'1_l3 heq.symm
    · exact h13 heq.symm
    · exact hl'1_l2 heq.symm
    · exact h12 heq.symm
    · exact hl12_l14 heq
    · exact hl12_l34 heq
    · exact hl12_l23 heq
    · exact hl34_l14 heq.symm
    · exact hl14_l23 heq
    · exact hl34_l23 heq
    · exact hl'1_ne heq
  have hinj : Function.Injective f := by
    intro u v heq
    rcases lt_trichotomy u v with huv | rfl | hvu
    · exact (hinj_lt u v huv heq).elim
    · rfl
    · exact (hinj_lt v u hvu heq.symm).elim
  exact ⟨⟨f, @hadj⟩, hinj⟩

/-- **Unconditional `Multi2Slice` Rectangle Contradiction**:
    Combining `goodQuad_rect_of_free_G15` (`dualG15Map`, `c₂ ≠ c'₂`) and
    `false_of_free_G15_of_split_goodQuad_rect` (`splitG15Map`, `c₂ = c'₂`), any `2 × 2`
    rectangle of `GoodQuad`s where `a₁` has a second common neighbor `ℓ'₁ ≠ ℓ₁` with `d₂`
    and `a₁ ∈ Branch H d₂ ℓ₁` (or `c₂ = c'₂`) immediately contradicts `G15.Free H`. -/
theorem false_of_free_G15_of_split_or_dual_goodQuad_rect [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj]
    (hfree : G15.Free H)
    {d₂ ℓ₁ ℓ'₁ ℓ₂ ℓ₃ : V}
    (h12 : ℓ₁ ≠ ℓ₂) (h13 : ℓ₁ ≠ ℓ₃) (h23 : ℓ₂ ≠ ℓ₃) (hl'1_ne : ℓ'₁ ≠ ℓ₁)
    {a₁ a₂ b₁ b₂ c₁ c₂ ℓ₁₂ ℓ₃₄ ℓ₁₄ ℓ₂₃ : V}
    (hadj_d2_l1 : H.Adj d₂ ℓ₁) (hadj_d2_l'1 : H.Adj d₂ ℓ'₁)
    (hadj_a1_l1 : H.Adj a₁ ℓ₁) (hadj_a1_l'1 : H.Adj a₁ ℓ'₁)
    (ha₁_ne_d2 : a₁ ≠ d₂) (ha₁_not_d2 : ¬H.Adj d₂ a₁)
    (ha₁_not_l2 : ¬H.Adj a₁ ℓ₂) (ha₁_not_l3 : ¬H.Adj a₁ ℓ₃)
    (ha₂ : a₂ ∈ Branch H d₂ ℓ₁)
    (hb₁ : b₁ ∈ Branch H d₂ ℓ₂) (hb₂ : b₂ ∈ Branch H d₂ ℓ₂)
    (hc₁ : c₁ ∈ Branch H d₂ ℓ₃) (hc₂ : c₂ ∈ Branch H d₂ ℓ₃)
    (ha₂_not_d2 : ¬H.Adj d₂ a₂)
    (hb₁_not_d2 : ¬H.Adj d₂ b₁) (hb₂_not_d2 : ¬H.Adj d₂ b₂)
    (hc₁_not_d2 : ¬H.Adj d₂ c₁) (hc₂_not_d2 : ¬H.Adj d₂ c₂)
    (hl12_not_d2 : ¬H.Adj d₂ ℓ₁₂) (hl34_not_d2 : ¬H.Adj d₂ ℓ₃₄)
    (hl14_not_d2 : ¬H.Adj d₂ ℓ₁₄) (hl23_not_d2 : ¬H.Adj d₂ ℓ₂₃)
    (hq11 : GoodQuad H ℓ₁ ℓ₂ ℓ₃ a₁ b₁ c₁ ℓ₁₂)
    (hq22 : GoodQuad H ℓ₁ ℓ₂ ℓ₃ a₂ b₂ c₁ ℓ₃₄)
    (hq12 : GoodQuad H ℓ₁ ℓ₂ ℓ₃ a₁ b₂ c₂ ℓ₁₄)
    (hq21 : GoodQuad H ℓ₁ ℓ₂ ℓ₃ a₂ b₁ c₂ ℓ₂₃) :
    False :=
  false_of_free_G15_of_split_goodQuad_rect hfree h12 h13 h23 hl'1_ne
    hadj_d2_l1 hadj_d2_l'1 hadj_a1_l1 hadj_a1_l'1
    ha₁_ne_d2 ha₁_not_d2 ha₁_not_l2 ha₁_not_l3
    ha₂ hb₁ hb₂ hc₁ hc₂ hc₂
    ha₂_not_d2 hb₁_not_d2 hb₂_not_d2 hc₁_not_d2 hc₂_not_d2
    hl12_not_d2 hl34_not_d2 hl14_not_d2 hl23_not_d2
    hq11 hq22 hq12 hq21 rfl

/-- **Dual `G15` Rectangle Theorem without `UniqueCommon H a₁ d₂ ℓ₁` (`c₂ ≠ c'₂` case)**:
    Even when `a₁` is in `Multi2Slice H ℓ₁ d₂` rather than `Branch H d₂ ℓ₁`, any `2 × 2`
    rectangle of `GoodQuad`s with `c₂ ≠ c'₂` embeds `G15` via `dualG15Map`. -/
theorem false_of_free_G15_of_dual_goodQuad_rect [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj]
    (hfree : G15.Free H)
    {d₂ ℓ₁ ℓ₂ ℓ₃ : V}
    (h12 : ℓ₁ ≠ ℓ₂) (h13 : ℓ₁ ≠ ℓ₃) (h23 : ℓ₂ ≠ ℓ₃)
    {a₁ a₂ b₁ b₂ c₁ c₂ c'₂ ℓ₁₂ ℓ₃₄ ℓ₁₄ ℓ₂₃ : V}
    (hadj_d2_l1 : H.Adj d₂ ℓ₁) (hadj_a1_l1 : H.Adj a₁ ℓ₁)
    (ha₁_ne_d2 : a₁ ≠ d₂) (ha₁_not_d2 : ¬H.Adj d₂ a₁)
    (ha₁_not_l2 : ¬H.Adj a₁ ℓ₂) (ha₁_not_l3 : ¬H.Adj a₁ ℓ₃)
    (ha₂ : a₂ ∈ Branch H d₂ ℓ₁)
    (hb₁ : b₁ ∈ Branch H d₂ ℓ₂) (hb₂ : b₂ ∈ Branch H d₂ ℓ₂)
    (hc₁ : c₁ ∈ Branch H d₂ ℓ₃) (hc₂ : c₂ ∈ Branch H d₂ ℓ₃) (hc'₂ : c'₂ ∈ Branch H d₂ ℓ₃)
    (ha₂_not_d2 : ¬H.Adj d₂ a₂)
    (hb₁_not_d2 : ¬H.Adj d₂ b₁) (hb₂_not_d2 : ¬H.Adj d₂ b₂)
    (hc₁_not_d2 : ¬H.Adj d₂ c₁) (hc₂_not_d2 : ¬H.Adj d₂ c₂) (hc'₂_not_d2 : ¬H.Adj d₂ c'₂)
    (hl12_not_d2 : ¬H.Adj d₂ ℓ₁₂) (hl34_not_d2 : ¬H.Adj d₂ ℓ₃₄)
    (hl14_not_d2 : ¬H.Adj d₂ ℓ₁₄) (hl23_not_d2 : ¬H.Adj d₂ ℓ₂₃)
    (hq11 : GoodQuad H ℓ₁ ℓ₂ ℓ₃ a₁ b₁ c₁ ℓ₁₂)
    (hq22 : GoodQuad H ℓ₁ ℓ₂ ℓ₃ a₂ b₂ c₁ ℓ₃₄)
    (hq12 : GoodQuad H ℓ₁ ℓ₂ ℓ₃ a₁ b₂ c₂ ℓ₁₄)
    (hq21 : GoodQuad H ℓ₁ ℓ₂ ℓ₃ a₂ b₁ c'₂ ℓ₂₃)
    (hc_ne : c₂ ≠ c'₂) :
    False := by
  have ha : a₁ ≠ a₂ := by
    intro ha_eq
    subst ha_eq
    have hb_eq : b₁ = b₂ := hq11.row_inj hq22
    subst hb_eq
    exact hc_ne (hq12.eq_c hq21)
  have hb : b₁ ≠ b₂ := by
    intro hb_eq
    subst hb_eq
    exact ha (hq11.col_inj hq22)
  have hc1_c2 : c₁ ≠ c₂ := fun h => hb (hq11.row_inj (h ▸ hq12))
  have hc1_c'2 : c₁ ≠ c'₂ := fun h => hb (hq22.row_inj (h ▸ hq21)).symm
  have hl12_l34 : ℓ₁₂ ≠ ℓ₃₄ := fun h => ha (hq11.eq_a_of_eq_l (h ▸ hq22))
  have hl12_l14 : ℓ₁₂ ≠ ℓ₁₄ := fun h => hb (hq11.eq_b_of_eq_l (h ▸ hq12))
  have hl12_l23 : ℓ₁₂ ≠ ℓ₂₃ := fun h => ha (hq11.eq_a_of_eq_l (h ▸ hq21))
  have hl34_l14 : ℓ₃₄ ≠ ℓ₁₄ := fun h => ha (hq22.eq_a_of_eq_l (h ▸ hq12)).symm
  have hl34_l23 : ℓ₃₄ ≠ ℓ₂₃ := fun h => hb (hq22.eq_b_of_eq_l (h ▸ hq21)).symm
  have hl14_l23 : ℓ₁₄ ≠ ℓ₂₃ := fun h => ha (hq12.eq_a_of_eq_l (h ▸ hq21))
  have hadj_d2_l2 : H.Adj d₂ ℓ₂ := branch_d2_adj hb₁
  have hadj_d2_l3 : H.Adj d₂ ℓ₃ := branch_d2_adj hc₁
  apply hfree
  let f := dualG15Map d₂ ℓ₁ ℓ₂ ℓ₃ a₁ a₂ b₁ b₂ c₁ c₂ c'₂ ℓ₁₂ ℓ₃₄ ℓ₁₄ ℓ₂₃
  have hadj_dir : ∀ u v : Fin 15, (u, v) ∈ g15Edges → H.Adj (f u) (f v) := by
    intro u v h
    simp only [g15Edges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hadj_a1_l1.symm
    · exact hq11.uc_ab.1.symm
    · exact (branch_adj hb₂).symm
    · exact hq22.uc_ab.2.1.symm
    · exact hadj_d2_l1.symm
    · exact hadj_d2_l2.symm
    · exact hq11.uc_ac.2.1.symm
    · exact hq22.uc_ac.2.1.symm
    · exact (branch_adj ha₂).symm
    · exact hq22.uc_ab.1.symm
    · exact hq11.uc_ab.2.1.symm
    · exact (branch_adj hb₁).symm
    · exact hq12.uc_ab.1.symm
    · exact hq12.uc_ab.2.1.symm
    · exact hadj_d2_l3.symm
    · exact (branch_adj hc₁).symm
    · exact hq21.uc_ab.1.symm
    · exact hq21.uc_ab.2.1.symm
    · exact hq12.uc_ac.2.1.symm
    · exact (branch_adj hc₂).symm
    · exact (branch_adj hc'₂).symm
    · exact hq21.uc_ac.2.1.symm
  have hadj : ∀ u v : Fin 15, G15.Adj u v → H.Adj (f u) (f v) := by
    intro u v huv
    change ((u, v) ∈ g15Edges || (v, u) ∈ g15Edges) = true at huv
    rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at huv
    rcases huv with h | h
    · exact hadj_dir u v h
    · exact (hadj_dir v u h).symm
  let P : Fin 6 → V → Prop
    | ⟨0, _⟩, x => x = d₂
    | ⟨1, _⟩, x => H.Adj d₂ x
    | ⟨2, _⟩, x => x ≠ d₂ ∧ ¬H.Adj d₂ x ∧ H.Adj x ℓ₁ ∧ ¬H.Adj x ℓ₂ ∧ ¬H.Adj x ℓ₃
    | ⟨3, _⟩, x => x ≠ d₂ ∧ ¬H.Adj d₂ x ∧ ¬H.Adj x ℓ₁ ∧ H.Adj x ℓ₂ ∧ ¬H.Adj x ℓ₃
    | ⟨4, _⟩, x => x ≠ d₂ ∧ ¬H.Adj d₂ x ∧ ¬H.Adj x ℓ₁ ∧ ¬H.Adj x ℓ₂ ∧ H.Adj x ℓ₃
    | ⟨5, _⟩, x => x ≠ d₂ ∧ ¬H.Adj d₂ x ∧ ¬H.Adj x ℓ₁ ∧ ¬H.Adj x ℓ₂ ∧ ¬H.Adj x ℓ₃
  have hP_lt : ∀ i j : Fin 6, i < j → ∀ x : V, P i x → P j x → False := by
    intro i j hij x hi hj
    fin_cases i <;> fin_cases j <;> try ( revert hij; decide )
    · exact H.ne_of_adj hj hi.symm
    all_goals
      dsimp only [P] at hi hj
      tauto
  have hP_eq : ∀ i j : Fin 6, ∀ x : V, P i x → P j x → i = j := by
    intro i j x hi hj
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact (hP_lt i j hij x hi hj).elim
    · rfl
    · exact (hP_lt j i hji x hj hi).elim
  have hfP : ∀ u : Fin 15, P (dualG15Grp u) (f u) := by
    intro u
    fin_cases u
    · exact hadj_d2_l1
    · exact ⟨fun h : ℓ₁₂ = d₂ => ha₁_not_d2 (h ▸ hq11.uc_ab.1).symm, hl12_not_d2, hq11.not_adj_l1, hq11.not_adj_l2, hq11.not_adj_l3⟩
    · exact hadj_d2_l2
    · exact ⟨fun h : ℓ₃₄ = d₂ => ha₂_not_d2 (h ▸ hq22.uc_ab.1).symm, hl34_not_d2, hq22.not_adj_l1, hq22.not_adj_l2, hq22.not_adj_l3⟩
    · exact ⟨fun h : ℓ₁₄ = d₂ => ha₁_not_d2 (h ▸ hq12.uc_ab.1).symm, hl14_not_d2, hq12.not_adj_l1, hq12.not_adj_l2, hq12.not_adj_l3⟩
    · exact hadj_d2_l3
    · exact ⟨fun h : ℓ₂₃ = d₂ => ha₂_not_d2 (h ▸ hq21.uc_ab.1).symm, hl23_not_d2, hq21.not_adj_l1, hq21.not_adj_l2, hq21.not_adj_l3⟩
    · exact ⟨ha₁_ne_d2, ha₁_not_d2, hadj_a1_l1, ha₁_not_l2, ha₁_not_l3⟩
    · refine ⟨(mem_branch.mp hb₂).1, hb₂_not_d2, ?_, branch_adj hb₂, ?_⟩
      · exact fun h => h12 ((mem_branch.mp hb₂).2.2.2 ℓ₁ h hadj_d2_l1)
      · exact fun h => h23 ((mem_branch.mp hb₂).2.2.2 ℓ₃ h hadj_d2_l3).symm
    · rfl
    · refine ⟨(mem_branch.mp hc₁).1, hc₁_not_d2, ?_, ?_, branch_adj hc₁⟩
      · exact fun h => h13 ((mem_branch.mp hc₁).2.2.2 ℓ₁ h hadj_d2_l1)
      · exact fun h => h23 ((mem_branch.mp hc₁).2.2.2 ℓ₂ h hadj_d2_l2)
    · refine ⟨(mem_branch.mp ha₂).1, ha₂_not_d2, branch_adj ha₂, ?_, ?_⟩
      · exact fun h => h12 ((mem_branch.mp ha₂).2.2.2 ℓ₂ h hadj_d2_l2).symm
      · exact fun h => h13 ((mem_branch.mp ha₂).2.2.2 ℓ₃ h hadj_d2_l3).symm
    · refine ⟨(mem_branch.mp hb₁).1, hb₁_not_d2, ?_, branch_adj hb₁, ?_⟩
      · exact fun h => h12 ((mem_branch.mp hb₁).2.2.2 ℓ₁ h hadj_d2_l1)
      · exact fun h => h23 ((mem_branch.mp hb₁).2.2.2 ℓ₃ h hadj_d2_l3).symm
    · refine ⟨(mem_branch.mp hc₂).1, hc₂_not_d2, ?_, ?_, branch_adj hc₂⟩
      · exact fun h => h13 ((mem_branch.mp hc₂).2.2.2 ℓ₁ h hadj_d2_l1)
      · exact fun h => h23 ((mem_branch.mp hc₂).2.2.2 ℓ₂ h hadj_d2_l2)
    · refine ⟨(mem_branch.mp hc'₂).1, hc'₂_not_d2, ?_, ?_, branch_adj hc'₂⟩
      · exact fun h => h13 ((mem_branch.mp hc'₂).2.2.2 ℓ₁ h hadj_d2_l1)
      · exact fun h => h23 ((mem_branch.mp hc'₂).2.2.2 ℓ₂ h hadj_d2_l2)
  have hinj_lt : ∀ u v : Fin 15, u < v → f u ≠ f v := by
    intro u v huv heq
    have hgrp : dualG15Grp u = dualG15Grp v :=
      hP_eq (dualG15Grp u) (dualG15Grp v) (f u) (hfP u) (heq ▸ hfP v)
    fin_cases u <;> fin_cases v <;> try ( revert huv hgrp; decide )
    · exact h12 heq
    · exact h13 heq
    · exact hl12_l34 heq
    · exact hl12_l14 heq
    · exact hl12_l23 heq
    · exact h23 heq
    · exact hl34_l14 heq
    · exact hl34_l23 heq
    · exact hl14_l23 heq
    · exact ha heq
    · exact hb heq.symm
    · exact hc1_c2 heq
    · exact hc1_c'2 heq
    · exact hc_ne heq
  have hinj : Function.Injective f := by
    intro u v heq
    rcases lt_trichotomy u v with huv | rfl | hvu
    · exact (hinj_lt u v huv heq).elim
    · rfl
    · exact (hinj_lt v u hvu heq.symm).elim
  exact ⟨⟨f, @hadj⟩, hinj⟩

/-- **Combined Unconditional Dichotomy Rectangle Theorem**:
    Whether `c₂ = c'₂` (`splitG15Map`) or `c₂ ≠ c'₂` (`dualG15Map`), any `2 × 2` rectangle of
    `GoodQuad`s where `a₁` has a second common neighbor `ℓ'₁ ≠ ℓ₁` with `d₂` embeds `G15` in `H`. -/
theorem false_of_free_G15_of_multi2Slice_goodQuad_rect_any_c [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj]
    (hfree : G15.Free H)
    {d₂ ℓ₁ ℓ'₁ ℓ₂ ℓ₃ : V}
    (h12 : ℓ₁ ≠ ℓ₂) (h13 : ℓ₁ ≠ ℓ₃) (h23 : ℓ₂ ≠ ℓ₃) (hl'1_ne : ℓ'₁ ≠ ℓ₁)
    {a₁ a₂ b₁ b₂ c₁ c₂ c'₂ ℓ₁₂ ℓ₃₄ ℓ₁₄ ℓ₂₃ : V}
    (hadj_d2_l1 : H.Adj d₂ ℓ₁) (hadj_d2_l'1 : H.Adj d₂ ℓ'₁)
    (hadj_a1_l1 : H.Adj a₁ ℓ₁) (hadj_a1_l'1 : H.Adj a₁ ℓ'₁)
    (ha₁_ne_d2 : a₁ ≠ d₂) (ha₁_not_d2 : ¬H.Adj d₂ a₁)
    (ha₁_not_l2 : ¬H.Adj a₁ ℓ₂) (ha₁_not_l3 : ¬H.Adj a₁ ℓ₃)
    (ha₂ : a₂ ∈ Branch H d₂ ℓ₁)
    (hb₁ : b₁ ∈ Branch H d₂ ℓ₂) (hb₂ : b₂ ∈ Branch H d₂ ℓ₂)
    (hc₁ : c₁ ∈ Branch H d₂ ℓ₃) (hc₂ : c₂ ∈ Branch H d₂ ℓ₃) (hc'₂ : c'₂ ∈ Branch H d₂ ℓ₃)
    (ha₂_not_d2 : ¬H.Adj d₂ a₂)
    (hb₁_not_d2 : ¬H.Adj d₂ b₁) (hb₂_not_d2 : ¬H.Adj d₂ b₂)
    (hc₁_not_d2 : ¬H.Adj d₂ c₁) (hc₂_not_d2 : ¬H.Adj d₂ c₂) (hc'₂_not_d2 : ¬H.Adj d₂ c'₂)
    (hl12_not_d2 : ¬H.Adj d₂ ℓ₁₂) (hl34_not_d2 : ¬H.Adj d₂ ℓ₃₄)
    (hl14_not_d2 : ¬H.Adj d₂ ℓ₁₄) (hl23_not_d2 : ¬H.Adj d₂ ℓ₂₃)
    (hq11 : GoodQuad H ℓ₁ ℓ₂ ℓ₃ a₁ b₁ c₁ ℓ₁₂)
    (hq22 : GoodQuad H ℓ₁ ℓ₂ ℓ₃ a₂ b₂ c₁ ℓ₃₄)
    (hq12 : GoodQuad H ℓ₁ ℓ₂ ℓ₃ a₁ b₂ c₂ ℓ₁₄)
    (hq21 : GoodQuad H ℓ₁ ℓ₂ ℓ₃ a₂ b₁ c'₂ ℓ₂₃) :
    False := by
  by_cases hc : c₂ = c'₂
  · exact false_of_free_G15_of_split_goodQuad_rect hfree h12 h13 h23 hl'1_ne
      hadj_d2_l1 hadj_d2_l'1 hadj_a1_l1 hadj_a1_l'1
      ha₁_ne_d2 ha₁_not_d2 ha₁_not_l2 ha₁_not_l3
      ha₂ hb₁ hb₂ hc₁ hc₂ hc'₂
      ha₂_not_d2 hb₁_not_d2 hb₂_not_d2 hc₁_not_d2 hc₂_not_d2
      hl12_not_d2 hl34_not_d2 hl14_not_d2 hl23_not_d2
      hq11 hq22 hq12 hq21 hc
  · exact false_of_free_G15_of_dual_goodQuad_rect hfree h12 h13 h23
      hadj_d2_l1 hadj_a1_l1
      ha₁_ne_d2 ha₁_not_d2 ha₁_not_l2 ha₁_not_l3
      ha₂ hb₁ hb₂ hc₁ hc₂ hc'₂
      ha₂_not_d2 hb₁_not_d2 hb₂_not_d2 hc₁_not_d2 hc₂_not_d2 hc'₂_not_d2
      hl12_not_d2 hl34_not_d2 hl14_not_d2 hl23_not_d2
      hq11 hq22 hq12 hq21 hc

theorem rpow_nine_ge_27 {α : ℝ} (hα : (3 : ℝ) / 2 ≤ α) :
    (27 : ℝ) ≤ (9 : ℝ) ^ α := by
  have h1 : (27 : ℝ) = (9 : ℝ) ^ ((3 : ℝ) / 2) := by
    have h9 : (9 : ℝ) = (3 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [h9, ← Real.rpow_mul (by positivity)]
    norm_num
  rw [h1]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hα

theorem rpow_sixteen_div_nine_le {α : ℝ} (hα : α ≤ (3 : ℝ) / 2) :
    (27 : ℝ) * (16 : ℝ) ^ α ≤ (64 : ℝ) * (9 : ℝ) ^ α := by
  have hle : ((16 : ℝ) / 9) ^ α ≤ ((16 : ℝ) / 9) ^ ((3 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hα
  have hval : ((16 : ℝ) / 9) ^ ((3 : ℝ) / 2) = (64 : ℝ) / 27 := by
    have h169 : ((16 : ℝ) / 9) = ((4 : ℝ) / 3) ^ (2 : ℝ) := by norm_num
    rw [h169, ← Real.rpow_mul (by positivity)]
    norm_num
  rw [hval, Real.div_rpow (by positivity) (by positivity)] at hle
  have h9 : (0 : ℝ) < (9 : ℝ) ^ α := Real.rpow_pos_of_pos (by positivity) α
  rw [div_le_div_iff₀ h9 (by positivity)] at hle
  linarith

theorem isEquivalent_bounds {f : ℕ → ℝ} {α c ε : ℝ} (hc : 0 < c) (hε : 0 < ε)
    (heq : Asymptotics.IsEquivalent atTop f (fun n : ℕ => c * (n : ℝ) ^ α)) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀,
      (1 - ε) * (c * (n : ℝ) ^ α) ≤ f n ∧ f n ≤ (1 + ε) * (c * (n : ℝ) ^ α) := by
  have hlo := heq.isLittleO.def hε
  rw [Filter.eventually_atTop] at hlo
  rcases hlo with ⟨N₀, hN₀⟩
  refine ⟨N₀, fun n hn => ?_⟩
  have h := hN₀ n hn
  simp only [Pi.sub_apply, Real.norm_eq_abs] at h
  have hpos : 0 ≤ c * (n : ℝ) ^ α := mul_nonneg (le_of_lt hc) (Real.rpow_nonneg (Nat.cast_nonneg n) α)
  rw [abs_of_nonneg hpos] at h
  have habs := abs_le.mp h
  constructor <;> nlinarith

theorem real_asymptotic_contradiction {M R9 R16 X Y ε : ℝ}
    (hM : 10 ≤ M) (hX : 0 < X) (hY : 0 < Y) (hε_pos : 0 < ε)
    (hε_def : 8 * M * ε = 1)
    (hub : 2 * M * (1 - ε) * (R9 * X) ≤ (M - 1) * 27 * Y)
    (hlb1 : (1 - ε) * Y ≤ 2 * (1 + ε) * X)
    (hlb2 : 64 * (1 - ε) * Y ≤ 2 * (1 + ε) * (R16 * X))
    (hpow : 27 ≤ R9 ∨ 27 * R16 ≤ 64 * R9) :
    False := by
  have h1mε : 0 < 1 - ε := by nlinarith
  rcases hpow with h9 | h16
  · have h1 : 27 * X ≤ R9 * X := mul_le_mul_of_nonneg_right h9 (le_of_lt hX)
    have h2 : 2 * M * (1 - ε) * (27 * X) ≤ (M - 1) * 27 * Y := by nlinarith
    have h3 : M * (1 - ε) ^ 2 * (27 * Y) ≤ (M - 1) * (1 + ε) * (27 * Y) := by nlinarith
    have h4 : M * (1 - ε) ^ 2 ≤ (M - 1) * (1 + ε) := by nlinarith
    nlinarith
  · have h1 : 27 * (R16 * X) ≤ 64 * (R9 * X) := by nlinarith
    have h2 : 2 * M * (1 - ε) * (27 * (R16 * X)) ≤ 64 * ((M - 1) * 27 * Y) := by nlinarith
    have h3 : M * (1 - ε) ^ 2 * (64 * 27 * Y) ≤ (M - 1) * (1 + ε) * (64 * 27 * Y) := by nlinarith
    have h4 : M * (1 - ε) ^ 2 ≤ (M - 1) * (1 + ε) := by nlinarith
    nlinarith

open scoped Classical in
theorem exists_free_eq_extremalNumber (n : ℕ) :
    ∃ H : SimpleGraph (Fin n), G15.Free H ∧ H.edgeFinset.card = extremalNumber n G15 := by
  have hbot : G15.Free (⊥ : SimpleGraph (Fin n)) := by
    rintro ⟨⟨f, hf⟩, _⟩
    have hadj : G15.Adj ⟨0, by decide⟩ ⟨7, by decide⟩ := by decide
    exact hf hadj
  let S := (Finset.univ : Finset (SimpleGraph (Fin n))).filter (fun H => G15.Free H)
  have hne : S.Nonempty := ⟨⊥, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbot⟩⟩
  obtain ⟨H, hH_mem, hH_sup⟩ := Finset.exists_mem_eq_sup S hne (fun x => x.edgeFinset.card)
  refine ⟨H, (Finset.mem_filter.mp hH_mem).2, ?_⟩
  rw [← hH_sup]
  rfl

theorem arith_for_upper_bound {e₁ S M_card : ℕ}
    (he₁ : 10000000000000 ≤ e₁)
    (hS : (5000000000000000000000 - 1) * (3 * (536870912 * e₁)) ^ 3 < 5000000000000000000000 * S)
    (hM : 400 * M_card ≤ (3 * (536870912 * e₁)) ^ 2 * e₁ ^ 2) :
    1000 * (524288 * e₁) < 536870912 * e₁ ∧
    100 ≤ e₁ ∧
    100 * (3 * (536870912 * e₁)) * e₁ ≤ (524288 * e₁) ^ 2 ∧
    200 * (M_card + 2 * (3 * (536870912 * e₁)) * ((3 * (536870912 * e₁)) ^ 3 - S) + (3 * (536870912 * e₁)) ^ 3) ≤
      (3 * (536870912 * e₁)) ^ 2 * e₁ ^ 2 := by
  refine ⟨by omega, by omega, by nlinarith, ?_⟩
  let D := 3 * (536870912 * e₁)
  change 200 * (M_card + 2 * D * (D ^ 3 - S) + D ^ 3) ≤ D ^ 2 * e₁ ^ 2
  change 400 * M_card ≤ D ^ 2 * e₁ ^ 2 at hM
  have hD_eq : D = 1610612736 * e₁ := by dsimp [D]; ring
  have hsub : 5000000000000000000000 * (D ^ 3 - S) ≤ D ^ 3 := by
    change (5000000000000000000000 - 1) * D ^ 3 < 5000000000000000000000 * S at hS
    omega
  have hsubD : 5000000000000000000000 * (2 * D * (D ^ 3 - S)) ≤ 2 * (D * D ^ 3) := by
    calc 5000000000000000000000 * (2 * D * (D ^ 3 - S))
        = 2 * D * (5000000000000000000000 * (D ^ 3 - S)) := by ring
      _ ≤ 2 * D * D ^ 3 := Nat.mul_le_mul_left (2 * D) hsub
      _ = 2 * (D * D ^ 3) := by ring
  have hD_le : 1600 * D ≤ e₁ ^ 2 := by
    rw [hD_eq]; nlinarith
  have hD3_le : 1600 * D ^ 3 ≤ D ^ 2 * e₁ ^ 2 := by
    calc 1600 * D ^ 3 = D ^ 2 * (1600 * D) := by ring
      _ ≤ D ^ 2 * e₁ ^ 2 := Nat.mul_le_mul_left _ hD_le
  have hD4_le : 800 * (2 * (D * D ^ 3)) ≤ 5000000000000000000000 * (D ^ 2 * e₁ ^ 2) := by
    have : 1600 * (D * D) ≤ 5000000000000000000000 * e₁ ^ 2 := by
      rw [hD_eq]; nlinarith
    calc 800 * (2 * (D * D ^ 3)) = D ^ 2 * (1600 * (D * D)) := by ring
      _ ≤ D ^ 2 * (5000000000000000000000 * e₁ ^ 2) := Nat.mul_le_mul_left _ this
      _ = 5000000000000000000000 * (D ^ 2 * e₁ ^ 2) := by ring
  omega

open scoped Classical in
theorem upper_bound_of_multi2Paths_le
    (hreg2 : ∀ (k : ℕ) (H : SimpleGraph (Fin ((3 * 2 ^ k) ^ 2))),
      75 ≤ k → G15.Free H →
      400 * (Multi2Paths H).card ≤ (3 * 2 ^ k) ^ 2 * (2 ^ (k - 29)) ^ 2) :
    ∀ k ≥ 75,
      2 * 5000000000000000000000 * extremalNumber ((3 * 2 ^ k) ^ 2) G15 ≤
        (5000000000000000000000 - 1) * (3 * 2 ^ k) ^ 3 := by
  intro k hk
  by_contra hlt
  obtain ⟨H, hfree, hcard_edges⟩ := exists_free_eq_extremalNumber ((3 * 2 ^ k) ^ 2)
  have hsum_deg : ∑ x : Fin ((3 * 2 ^ k) ^ 2), H.degree x = 2 * extremalNumber ((3 * 2 ^ k) ^ 2) G15 := by
    rw [SimpleGraph.sum_degrees_eq_twice_card_edges, hcard_edges]
  let e₁ := 2 ^ (k - 29)
  have h2k_eq : 2 ^ k = 536870912 * e₁ := by
    have hk29 : k = 29 + (k - 29) := by omega
    calc 2 ^ k = 2 ^ (29 + (k - 29)) := by rw [← hk29]
      _ = 2 ^ 29 * 2 ^ (k - 29) := Nat.pow_add 2 29 (k - 29)
      _ = 536870912 * e₁ := by rfl
  have he₁_big : 10000000000000 ≤ e₁ := by
    have h46 : 46 ≤ k - 29 := by omega
    have h2_46 : 2 ^ 46 ≤ 2 ^ (k - 29) := Nat.pow_le_pow_right (by norm_num) h46
    dsimp [e₁]
    omega
  have hS : (5000000000000000000000 - 1) * (3 * (536870912 * e₁)) ^ 3 <
      5000000000000000000000 * ∑ x : Fin ((3 * 2 ^ k) ^ 2), H.degree x := by
    rw [← h2k_eq, hsum_deg]
    omega
  have hM : 400 * (Multi2Paths H).card ≤ (3 * (536870912 * e₁)) ^ 2 * e₁ ^ 2 := by
    rw [← h2k_eq]
    exact hreg2 k H hk hfree
  obtain ⟨hd₀, he₁_pos, he₁_d₀, hB⟩ := arith_for_upper_bound he₁_big hS hM
  rw [← h2k_eq] at hd₀ he₁_d₀ hB
  exact false_of_free_G15_of_multi2Paths_le hfree (Fintype.card_fin _) hd₀ he₁_pos he₁_d₀ hB

open scoped Classical in
theorem disproof_of_upper_bound {M k₀ : ℕ} (hM : 10 ≤ M)
    (hub : ∀ k ≥ k₀, 2 * M * extremalNumber ((3 * 2 ^ k) ^ 2) G15 ≤ (M - 1) * (3 * 2 ^ k) ^ 3)
    (hconj : ∀ (q : ℕ) (G : SimpleGraph (Fin q)), G.IsBipartite → 2 ≤ G.edgeFinset.card →
      ∃ α c : ℝ, α ∈ Set.Ico 1 2 ∧ 0 < c ∧
        Asymptotics.IsEquivalent atTop
          (fun n : ℕ => (extremalNumber n G : ℝ))
          (fun n : ℕ => c * (n : ℝ) ^ α)) :
    False := by
  have hG15_card : 2 ≤ (@SimpleGraph.edgeFinset (Fin 15) G15
      (@SimpleGraph.fintypeEdgeSet (Fin 15) G15 Sym2.instFintype
        (fun a b => Classical.propDecidable (G15.Adj a b)))).card := by
    convert G15_two_le_card_edgeFinset
  obtain ⟨α, c, hα, hc, heq⟩ := hconj 15 G15 G15_isBipartite hG15_card
  obtain ⟨ε, hε_pos, hε_def⟩ : ∃ ε : ℝ, 0 < ε ∧ (8 : ℝ) * M * ε = 1 := by
    refine ⟨1 / (8 * (M : ℝ)), by positivity, ?_⟩
    have : (0 : ℝ) < M := by positivity
    field_simp
  obtain ⟨N₀, hN₀⟩ := isEquivalent_bounds hc hε_pos heq
  obtain ⟨k, hk_k₀, hk_N₀, hk_M, hk_pos⟩ : ∃ k : ℕ, k₀ ≤ k ∧ N₀ ≤ k ∧ 8 * M ≤ k ∧ k ≠ 0 :=
    ⟨max k₀ (max N₀ (8 * M)) + 1, by omega, by omega, by omega, by omega⟩
  have hk2_pos : k + 2 ≠ 0 := by omega
  have h4k_eq : 4 ^ k = (2 ^ k) ^ 2 := by
    calc 4 ^ k = (2 * 2) ^ k := by norm_num
      _ = 2 ^ k * 2 ^ k := mul_pow 2 2 k
      _ = (2 ^ k) ^ 2 := (sq _).symm
  have h9_4k_eq : (3 * 2 ^ k) ^ 2 = 9 * 4 ^ k := by
    calc (3 * 2 ^ k) ^ 2 = 9 * (2 ^ k) ^ 2 := by ring
      _ = 9 * 4 ^ k := by rw [← h4k_eq]
  have h16_4k_eq : 4 ^ (k + 2) = 16 * 4 ^ k := by ring
  have hk_lt_4k : k ≤ 4 ^ k := (Nat.lt_pow_self (by norm_num : 1 < 4)).le
  have h4k_ge : N₀ ≤ 4 ^ k := by omega
  have h9_4k_ge : N₀ ≤ 9 * 4 ^ k := by omega
  have h16_4k_ge : N₀ ≤ 16 * 4 ^ k := by omega
  have h4k_big : 8 * M ≤ 4 ^ k := by omega
  have hub_k := hub k hk_k₀
  rw [h9_4k_eq] at hub_k
  have hlb_k := two_mul_extremalNumber_G15_ge k hk_pos
  have hlb_k2 := two_mul_extremalNumber_G15_ge (k + 2) hk2_pos
  have h2_k2 : 2 ^ (k + 2) = 4 * 2 ^ k := by ring
  rw [h16_4k_eq, h2_k2] at hlb_k2
  have hb_n2 := (hN₀ (9 * 4 ^ k) h9_4k_ge).1
  have hb_n1 := (hN₀ (4 ^ k) h4k_ge).2
  have hb_n3 := (hN₀ (16 * 4 ^ k) h16_4k_ge).2
  obtain ⟨A, hA_eq, hA_real⟩ : ∃ A : ℕ, A = 4 ^ k ∧ (8 : ℝ) * M ≤ (A : ℝ) :=
    ⟨4 ^ k, rfl, by exact_mod_cast h4k_big⟩
  obtain ⟨B, hB_eq⟩ : ∃ B : ℕ, B = 2 ^ k := ⟨2 ^ k, rfl⟩
  have hA_pos : 1 ≤ A := by omega
  have hB_pos : 1 ≤ B := by
    rw [hB_eq]
    exact Nat.one_le_two_pow
  have h3 : (3 * 2 ^ k) ^ 3 = 27 * A * B := by
    calc (3 * 2 ^ k) ^ 3 = 27 * (2 ^ k) ^ 2 * 2 ^ k := by ring
      _ = 27 * 4 ^ k * 2 ^ k := by rw [← h4k_eq]
      _ = 27 * A * B := by rw [← hA_eq, ← hB_eq]
  rw [h3, ← hA_eq] at hub_k
  rw [← hA_eq] at hlb_k hlb_k2 hb_n2 hb_n1 hb_n3
  rw [← hB_eq] at hlb_k hlb_k2
  have hub_real : (2 : ℝ) * M * (extremalNumber (9 * A) G15 : ℝ) ≤
      ((M : ℝ) - 1) * 27 * ((A : ℝ) * (B : ℝ)) := by
    have h1 : ((2 * M * extremalNumber (9 * A) G15 : ℕ) : ℝ) ≤
        (((M - 1) * (27 * A * B) : ℕ) : ℝ) := Nat.cast_le.mpr hub_k
    push_cast [show 1 ≤ M by omega] at h1
    linarith
  have hlb1_real : ((A : ℝ) - 1) * (B : ℝ) ≤ (2 : ℝ) * (extremalNumber A G15 : ℝ) := by
    have h1 : (((A - 1) * B : ℕ) : ℝ) ≤ ((2 * extremalNumber A G15 : ℕ) : ℝ) := Nat.cast_le.mpr hlb_k
    push_cast [hA_pos] at h1
    linarith
  have hlb2_real : ((16 : ℝ) * (A : ℝ) - 1) * (4 : ℝ) * (B : ℝ) ≤
      (2 : ℝ) * (extremalNumber (16 * A) G15 : ℝ) := by
    have h1 : (((16 * A - 1) * (4 * B) : ℕ) : ℝ) ≤
        ((2 * extremalNumber (16 * A) G15 : ℕ) : ℝ) := Nat.cast_le.mpr hlb_k2
    push_cast [show 1 ≤ 16 * A by omega] at h1
    linarith
  have hrpow9 : ((9 * A : ℕ) : ℝ) ^ α = (9 : ℝ) ^ α * (A : ℝ) ^ α := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by positivity) (by positivity)]
  have hrpow16 : ((16 * A : ℕ) : ℝ) ^ α = (16 : ℝ) ^ α * (A : ℝ) ^ α := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by positivity) (by positivity)]
  rw [hrpow9] at hb_n2
  rw [hrpow16] at hb_n3
  have hA_rpos : (0 : ℝ) < (A : ℝ) := by positivity
  have hB_rpos : (0 : ℝ) < (B : ℝ) := by positivity
  have h1_le : (1 : ℝ) ≤ ε * (A : ℝ) := by nlinarith
  have hY_lb1 : (1 - ε) * ((A : ℝ) * (B : ℝ)) ≤ ((A : ℝ) - 1) * (B : ℝ) := by nlinarith
  have hY_lb2 : (64 : ℝ) * (1 - ε) * ((A : ℝ) * (B : ℝ)) ≤
      ((16 : ℝ) * (A : ℝ) - 1) * (4 : ℝ) * (B : ℝ) := by nlinarith
  have hpow : (27 : ℝ) ≤ (9 : ℝ) ^ α ∨ (27 : ℝ) * (16 : ℝ) ^ α ≤ (64 : ℝ) * (9 : ℝ) ^ α := by
    rcases le_total ((3 : ℝ) / 2) α with h | h
    · exact Or.inl (rpow_nine_ge_27 h)
    · exact Or.inr (rpow_sixteen_div_nine_le h)
  exact real_asymptotic_contradiction
    (M := (M : ℝ)) (R9 := (9 : ℝ) ^ α) (R16 := (16 : ℝ) ^ α)
    (X := c * (A : ℝ) ^ α) (Y := (A : ℝ) * (B : ℝ)) (ε := ε)
    (by exact_mod_cast hM)
    (mul_pos hc (Real.rpow_pos_of_pos hA_rpos α))
    (mul_pos hA_rpos hB_rpos)
    hε_pos hε_def
    (by nlinarith)
    (by linarith)
    (by linarith)
    hpow

open scoped Classical in
/--
Is it true that, for every bipartite graph $G$, there exists some $\alpha\in [1,2)$ and $c>0$ such that $$\mathrm{ex}(n;G)\sim cn^\alpha?$$

The condition that $G$ have at least two edges excludes degenerate forbidden graphs whose
extremal number is eventually zero, for which the displayed asymptotic with $c>0$ is impossible.
-/
theorem erdos_713.parts.i : 
    ∀ (q : ℕ) (G : SimpleGraph (Fin q)), G.IsBipartite → 2 ≤ G.edgeFinset.card →
      ∃ α c : ℝ, α ∈ Set.Ico 1 2 ∧ 0 < c ∧
        Asymptotics.IsEquivalent atTop
          (fun n : ℕ => (extremalNumber n G : ℝ))
          (fun n : ℕ => c * (n : ℝ) ^ α) := by
  sorry

end Erdos713

theorem Erdos713.erdos_713.parts.i.disproof : ¬ (type_of% @Erdos713.erdos_713.parts.i) := by
  intro hconj
  apply Erdos713.disproof_of_upper_bound (M := 5000000000000000000000) (k₀ := 75) (by omega)
  · apply Erdos713.upper_bound_of_multi2Paths_le
    intro k H hk hfree
    sorry
  · exact hconj
