import Submission.HypergraphBridge
import Submission.BinomialBounds
import Submission.Shifting

/-!
# Cross-Layer (`AL`) Bounds and the Colex Shadow Reduction for Erdős Problem 1020

This file defines the cross-layer (`AL`) predicates (`HasCrossMatching`, `complFamily`, `IsALPair`,
`ALBound`) on `Fin N` and proves:

1. The clique-vs-star inequality on `[M]` ($M = (s + 1)r - 1$) for $1 \le a \le r - 1$:
   $$\binom{(s + 1)a - 1}{a} \le \binom{M}{a} - \binom{M - s}{a}.$$
2. Base cases and structural consequences of `IsALPair`:
   - `alBound_of_compl_ge`, `IsALPair.not_hasMatching_left`, and
     `IsALPair.card_left_le_star_of_emc`;
   - `alBound_s_eq_one`: `ALBound a r 1 (a + r)` unconditionally for $1 \le a < r$;
   - `alBound_a_eq_one`: `ALBound 1 r s (1 + s * r)` for $2 \le r$, $1 \le s$ from EMC at smaller
     matching numbers.
3. The Colex Shadow Reduction Theorem (`alBound_of_codim_one`):
   for $3 \le r$, $1 \le s$, $1 \le a \le r - 1$, and $M = (s + 1)r - 1$, assuming EMC at
   uniformity $a$ and `ALBound (r - 1) r s M`, `ALBound a r s M` holds via Mathlib's
   `Finset.iterated_kk`, local LYM on colex blocks, and piecewise-linear concavity.
-/

namespace Erdos1020

/-
## Cross-layer (`AL`) definitions and basic complement properties
-/

/-- `HasCrossMatching F G s` holds if there exist an edge `A₀ ∈ F` and a matching `M ⊆ G` of size
`s` whose edges are all disjoint from `A₀`. -/
def HasCrossMatching {N : ℕ} (F G : Finset (Finset (Fin N))) (s : ℕ) : Prop :=
  ∃ A₀ ∈ F, ∃ M ⊆ G, M.card = s ∧ (M : Set (Finset (Fin N))).PairwiseDisjoint id ∧
    ∀ B ∈ M, Disjoint A₀ B

/-- The `r`-uniform complement of `G` inside `Fin N`: all `r`-subsets of `Fin N` not in `G`. -/
def complFamily {N : ℕ} (r : ℕ) (G : Finset (Finset (Fin N))) : Finset (Finset (Fin N)) :=
  (Finset.univ : Finset (Fin N)).powersetCard r \ G

/-- `(F, G)` is an `(a, r, s, N)` cross-layer pair if `F` is `a`-uniform and shifted, `G` is
`r`-uniform and shifted, every `r`-superset of an edge in `F` lies in `G`, and `(F, G)` has no
cross-matching of size `s`. -/
structure IsALPair (a r s N : ℕ) (F G : Finset (Finset (Fin N))) : Prop where
  unifF : IsUniform F a
  unifG : IsUniform G r
  shiftedF : IsShifted F
  shiftedG : IsShifted G
  upward : ∀ ⦃A B : Finset (Fin N)⦄, A ∈ F → A ⊆ B → B.card = r → B ∈ G
  noCross : ¬ HasCrossMatching F G s

/-- The cross-layer (`AL`) linear inequality at `(a, r, s, N)`. -/
def ALBound (a r s N : ℕ) : Prop :=
  ∀ F G : Finset (Finset (Fin N)), IsALPair a r s N F G →
    (N - s).choose r * F.card ≤ (N.choose a - (N - s).choose a) * (complFamily r G).card

theorem card_complFamily_add_card {N r : ℕ} {G : Finset (Finset (Fin N))}
    (hUnif : IsUniform G r) :
    (complFamily r G).card + G.card = N.choose r := by
  have hSub := hUnif.subset_powersetCard_univ
  have hAdd := Finset.card_sdiff_add_card_eq_card hSub
  simpa [complFamily] using hAdd

theorem card_complFamily {N r : ℕ} {G : Finset (Finset (Fin N))}
    (hUnif : IsUniform G r) :
    (complFamily r G).card = N.choose r - G.card := by
  have hAdd := card_complFamily_add_card hUnif
  omega

/-
## 1. Clique-vs-Star on `[M]` for `1 ≤ a ≤ r - 1`
-/

/-- `m ↦ m.choose a - (m - s).choose a` is monotone non-decreasing for `s ≤ m`. -/
theorem choose_sub_choose_mono {a s m₁ m₂ : ℕ} (hsm : s ≤ m₁) (hm : m₁ ≤ m₂) :
    m₁.choose a - (m₁ - s).choose a ≤ m₂.choose a - (m₂ - s).choose a := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  · have h1 : (m₁ - s) + s = m₁ := Nat.sub_add_cancel hsm
    have h2 : (m₂ - s) + s = m₂ := Nat.sub_add_cancel (hsm.trans hm)
    calc
      m₁.choose a - (m₁ - s).choose a
        = ((m₁ - s) + s).choose a - (m₁ - s).choose a := by rw [h1]
      _ = ∑ j ∈ Finset.range s, (m₁ - s + j).choose (a - 1) :=
          choose_add_sub_choose_eq_sum ha s
      _ ≤ ∑ j ∈ Finset.range s, (m₂ - s + j).choose (a - 1) := by
          apply Finset.sum_le_sum
          intro j _
          exact Nat.choose_le_choose (a - 1) (by omega)
      _ = ((m₂ - s) + s).choose a - (m₂ - s).choose a :=
          (choose_add_sub_choose_eq_sum ha s).symm
      _ = m₂.choose a - (m₂ - s).choose a := by rw [h2]

/-- Clique-vs-Star on `[M]` ($M = (s + 1)r - 1$) for $2 \le r$, $1 \le s$, and $1 \le a \le r - 1$:
$$\binom{(s + 1)a - 1}{a} \le \binom{M}{a} - \binom{M - s}{a}.$$ -/
theorem clique_le_star_on_M {r s a : ℕ} (hr : 2 ≤ r) (hs : 1 ≤ s) (ha1 : 1 ≤ a)
    (har : a ≤ r - 1) :
    ((s + 1) * a - 1).choose a ≤
      ((s + 1) * r - 1).choose a - (((s + 1) * r - 1) - s).choose a := by
  have hr' : 2 ≤ a + 1 := by omega
  have hTwo := two_mul_choose_le_choose (r := a + 1) hr' hs
  have hMulA : (s + 1) * (a + 1) = (s + 1) * a + s + 1 := by ring
  have hPosA : 2 ≤ (s + 1) * a := by
    calc
      2 = 2 * 1 := rfl
      _ ≤ (s + 1) * a := Nat.mul_le_mul (by omega) ha1
  have hSub1 : ((s + 1) * (a + 1) - 1) - 1 - s = (s + 1) * a - 1 := by omega
  have hSubA : (a + 1) - 1 = a := by omega
  rw [hSub1, hSubA] at hTwo
  have hBase : ((s + 1) * a - 1).choose a ≤
      (((s + 1) * (a + 1) - 1) - 1).choose a - ((s + 1) * a - 1).choose a := by
    omega
  have hMono : (((s + 1) * (a + 1) - 1) - 1).choose a -
      ((((s + 1) * (a + 1) - 1) - 1) - s).choose a ≤
      ((s + 1) * r - 1).choose a - (((s + 1) * r - 1) - s).choose a := by
    apply choose_sub_choose_mono
    · omega
    · have hLeMul : (s + 1) * (a + 1) ≤ (s + 1) * r :=
        Nat.mul_le_mul_left (s + 1) (by omega)
      omega
  rw [hSub1] at hMono
  exact hBase.trans hMono

/-- Named-`M` version of `clique_le_star_on_M`. -/
theorem clique_le_star_on_M_of_eq {r s a M : ℕ} (hr : 2 ≤ r) (hs : 1 ≤ s) (ha1 : 1 ≤ a)
    (har : a ≤ r - 1) (hM : M = (s + 1) * r - 1) :
    ((s + 1) * a - 1).choose a ≤ M.choose a - (M - s).choose a := by
  subst hM
  exact clique_le_star_on_M hr hs ha1 har

/-
## 2. Structural Matching Bounds and Base Cases of `ALBound`
-/

/-- Partition helper: `s` pairwise disjoint `a`-sets disjoint from `U` can be extended using
`s * (r - a)` elements of `U` to `s` pairwise disjoint `r`-sets inside `(M₁.biUnion id) ∪ U`. -/
private lemma exists_disjoint_supersets {N a r : ℕ} (ha : 1 ≤ a) (har : a ≤ r) :
    ∀ (s : ℕ) (M₁ : Finset (Finset (Fin N))) (U : Finset (Fin N)),
      M₁.card = s →
      (M₁ : Set (Finset (Fin N))).PairwiseDisjoint id →
      (∀ A ∈ M₁, A.card = a) →
      Disjoint (M₁.biUnion id) U →
      s * (r - a) ≤ U.card →
      ∃ M' : Finset (Finset (Fin N)),
        M'.card = s ∧
        (M' : Set (Finset (Fin N))).PairwiseDisjoint id ∧
        M'.biUnion id ⊆ M₁.biUnion id ∪ U ∧
        (∀ B ∈ M', B.card = r ∧ ∃ A ∈ M₁, A ⊆ B) := by
  intro s
  induction s with
  | zero =>
    intro M₁ U _ _ _ _ _
    refine ⟨∅, Finset.card_empty, by simp, Finset.empty_subset _, ?_⟩
    intro B hB
    exact False.elim (Finset.notMem_empty B hB)
  | succ s ih =>
    intro M₁ U hCard hDisj hUnif hDisjU hUcard
    have hNonempty : M₁.Nonempty := Finset.card_pos.mp (by omega)
    rcases hNonempty with ⟨A₁, hA₁⟩
    let M₁' := M₁.erase A₁
    have hCard' : M₁'.card = s := by
      have := Finset.card_erase_add_one hA₁
      dsimp [M₁']
      omega
    have hDisj' : (M₁' : Set (Finset (Fin N))).PairwiseDisjoint id :=
      hDisj.subset (Finset.erase_subset A₁ M₁)
    have hUnif' : ∀ A ∈ M₁', A.card = a := fun A hA ↦ hUnif A (Finset.mem_of_mem_erase hA)
    have hSubBi : M₁'.biUnion id ⊆ M₁.biUnion id := by
      intro x hx
      rcases Finset.mem_biUnion.mp hx with ⟨A, hA, hxA⟩
      exact Finset.mem_biUnion.mpr ⟨A, Finset.mem_of_mem_erase hA, hxA⟩
    have hELe : r - a ≤ U.card := by
      have : 1 * (r - a) ≤ (s + 1) * (r - a) := Nat.mul_le_mul_right (r - a) (by omega)
      omega
    rcases Finset.exists_subset_card_eq hELe with ⟨E₁, hE₁U, hE₁card⟩
    let U' := U \ E₁
    have hU'card : s * (r - a) ≤ U'.card := by
      have hAdd := Finset.card_sdiff_add_card_eq_card hE₁U
      have hMul : (s + 1) * (r - a) = s * (r - a) + (r - a) := Nat.succ_mul s (r - a)
      dsimp [U']
      omega
    have hDisjU' : Disjoint (M₁'.biUnion id) U' :=
      hDisjU.mono hSubBi Finset.sdiff_subset
    rcases ih M₁' U' hCard' hDisj' hUnif' hDisjU' hU'card with
      ⟨M'', hM''card, hM''disj, hM''sub, hM''prop⟩
    let B₁ := A₁ ∪ E₁
    have hA₁subBi : A₁ ⊆ M₁.biUnion id := Finset.subset_biUnion_of_mem id hA₁
    have hDisjA₁E₁ : Disjoint A₁ E₁ := hDisjU.mono hA₁subBi hE₁U
    have hB₁card : B₁.card = r := by
      rw [Finset.card_union_of_disjoint hDisjA₁E₁, hUnif A₁ hA₁, hE₁card]
      omega
    have hDisjA₁Bi' : Disjoint A₁ (M₁'.biUnion id) := by
      rw [Finset.disjoint_biUnion_right]
      intro A hA
      rcases Finset.mem_erase.mp hA with ⟨hne, hAM₁⟩
      exact hDisj hA₁ hAM₁ hne.symm
    have hDisjB₁Rest : Disjoint B₁ (M₁'.biUnion id ∪ U') := by
      refine Finset.disjoint_union_left.mpr ⟨?_, ?_⟩
      · exact Finset.disjoint_union_right.mpr ⟨hDisjA₁Bi', hDisjU.mono hA₁subBi Finset.sdiff_subset⟩
      · exact Finset.disjoint_union_right.mpr
          ⟨(hDisjU.mono hSubBi hE₁U).symm, disjoint_sdiff_self_right⟩
    have hDisjB₁M'' : ∀ B ∈ M'', Disjoint B₁ B := by
      intro B hB
      exact hDisjB₁Rest.mono_right ((Finset.subset_biUnion_of_mem id hB).trans hM''sub)
    have hB₁notMem : B₁ ∉ M'' := by
      intro hMem
      have hSelf := hDisjB₁M'' B₁ hMem
      rw [Finset.disjoint_self_iff_empty] at hSelf
      rw [hSelf, Finset.card_empty] at hB₁card
      omega
    refine ⟨insert B₁ M'', ?_, ?_, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hB₁notMem, hM''card]
    · rw [Finset.coe_insert, Set.pairwiseDisjoint_insert]
      exact ⟨hM''disj, fun B hB _ ↦ hDisjB₁M'' B hB⟩
    · intro x hx
      rw [Finset.mem_biUnion] at hx
      rcases hx with ⟨B, hB, hxB⟩
      rcases Finset.mem_insert.mp hB with rfl | hBM''
      · rcases Finset.mem_union.mp hxB with hxA₁ | hxE₁
        · exact Finset.mem_union_left _ (hA₁subBi hxA₁)
        · exact Finset.mem_union_right _ (hE₁U hxE₁)
      · have hxSub := hM''sub (Finset.mem_biUnion.mpr ⟨B, hBM'', hxB⟩)
        rcases Finset.mem_union.mp hxSub with hxBi' | hxU'
        · exact Finset.mem_union_left _ (hSubBi hxBi')
        · exact Finset.mem_union_right _ (Finset.sdiff_subset hxU')
    · intro B hB
      rcases Finset.mem_insert.mp hB with rfl | hBM''
      · exact ⟨hB₁card, A₁, hA₁, Finset.subset_union_left⟩
      · rcases hM''prop B hBM'' with ⟨hBc, A, hAM₁', hAB⟩
        exact ⟨hBc, A, Finset.mem_of_mem_erase hAM₁', hAB⟩

/-- Any `(a, r, s, N)` cross-layer pair with $1 \le a \le r$ and $sr + a \le N$ has no
$(s + 1)$-matching in `F`. -/
theorem IsALPair.not_hasMatching_left {a r s N : ℕ} {F G : Finset (Finset (Fin N))}
    (hFG : IsALPair a r s N F G) (ha : 1 ≤ a) (har : a ≤ r) (hN : s * r + a ≤ N) :
    ¬ HasMatching F (s + 1) := by
  rintro ⟨M₀, hM₀F, hM₀card, hM₀disj⟩
  have hNonempty : M₀.Nonempty := Finset.card_pos.mp (by omega)
  rcases hNonempty with ⟨A₀, hA₀M₀⟩
  let M₁ := M₀.erase A₀
  have hM₁card : M₁.card = s := by
    have := Finset.card_erase_add_one hA₀M₀
    dsimp [M₁]
    omega
  have hM₀BiCard : (M₀.biUnion id).card = (s + 1) * a := by
    rw [Finset.card_biUnion hM₀disj]
    have hUnifM₀ : ∀ A ∈ M₀, (id A).card = a := fun A hA ↦ hFG.unifF A (hM₀F hA)
    rw [Finset.sum_congr rfl hUnifM₀, Finset.sum_const, hM₀card, smul_eq_mul]
  let U := (Finset.univ : Finset (Fin N)) \ M₀.biUnion id
  have hUcard : s * (r - a) ≤ U.card := by
    have hSub : M₀.biUnion id ⊆ Finset.univ := Finset.subset_univ _
    have hAdd := Finset.card_sdiff_add_card_eq_card hSub
    rw [Finset.card_fin, hM₀BiCard] at hAdd
    have hId : s * (r - a) + (s + 1) * a = s * r + a := by
      rw [Nat.mul_sub, Nat.succ_mul]
      have hsa : s * a ≤ s * r := Nat.mul_le_mul_left s har
      omega
    dsimp [U]
    omega
  have hSubBi : M₁.biUnion id ⊆ M₀.biUnion id := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨A, hA, hxA⟩
    exact Finset.mem_biUnion.mpr ⟨A, Finset.mem_of_mem_erase hA, hxA⟩
  have hDisjBiU : Disjoint (M₁.biUnion id) U :=
    disjoint_sdiff_self_right.mono_left hSubBi
  rcases exists_disjoint_supersets ha har s M₁ U hM₁card
      (hM₀disj.subset (Finset.erase_subset A₀ M₀))
      (fun A hA ↦ hFG.unifF A (hM₀F (Finset.mem_of_mem_erase hA)))
      hDisjBiU hUcard with
    ⟨M', hM'card, hM'disj, hM'sub, hM'prop⟩
  apply hFG.noCross
  refine ⟨A₀, hM₀F hA₀M₀, M', ?_, hM'card, hM'disj, ?_⟩
  · intro B hB
    rcases hM'prop B hB with ⟨hBc, A, hAM₁, hAB⟩
    exact hFG.upward (hM₀F (Finset.mem_of_mem_erase hAM₁)) hAB hBc
  · intro B hB
    have hDisjA₀Rest : Disjoint A₀ (M₁.biUnion id ∪ U) := by
      refine Finset.disjoint_union_right.mpr ⟨?_, ?_⟩
      · rw [Finset.disjoint_biUnion_right]
        intro A hA
        rcases Finset.mem_erase.mp hA with ⟨hne, hAM₀⟩
        exact hM₀disj hA₀M₀ hAM₀ hne.symm
      · exact disjoint_sdiff_self_right.mono_left (Finset.subset_biUnion_of_mem id hA₀M₀)
    exact hDisjA₀Rest.mono_right ((Finset.subset_biUnion_of_mem id hB).trans hM'sub)

/-- On $M = (s + 1)r - 1$ with $2 \le r$, $1 \le s$, and $1 \le a \le r - 1$, every
`IsALPair a r s M F G` satisfies `¬ HasMatching F (s + 1)`. -/
theorem IsALPair.not_hasMatching_on_M {a r s M : ℕ} {F G : Finset (Finset (Fin M))}
    (_hr : 2 ≤ r) (_hs : 1 ≤ s) (ha1 : 1 ≤ a) (har : a ≤ r - 1) (hM : M = (s + 1) * r - 1)
    (hFG : IsALPair a r s M F G) :
    ¬ HasMatching F (s + 1) := by
  apply hFG.not_hasMatching_left ha1 (by omega)
  have hMul : (s + 1) * r = s * r + r := Nat.succ_mul s r
  omega

/-- Assuming EMC holds on `Fin M` ($M = (s + 1)r - 1$) at uniformity `a` ($1 \le a \le r - 1$),
every `IsALPair a r s M F G` satisfies `F.card ≤ M.choose a - (M - s).choose a`. -/
theorem IsALPair.card_left_le_star_of_emc {a r s M : ℕ} {F G : Finset (Finset (Fin M))}
    (hr : 2 ≤ r) (hs : 1 ≤ s) (ha1 : 1 ≤ a) (har : a ≤ r - 1) (hM : M = (s + 1) * r - 1)
    (hEMC : ∀ F' : Finset (Finset (Fin M)), IsUniform F' a → ¬ HasMatching F' (s + 1) →
      F'.card ≤ max (((s + 1) * a - 1).choose a) (M.choose a - (M - s).choose a))
    (hFG : IsALPair a r s M F G) :
    F.card ≤ M.choose a - (M - s).choose a := by
  have hNoMatch := hFG.not_hasMatching_on_M hr hs ha1 har hM
  have hBound := hEMC F hFG.unifF hNoMatch
  have hMax : max (((s + 1) * a - 1).choose a) (M.choose a - (M - s).choose a) =
      M.choose a - (M - s).choose a :=
    max_eq_right (clique_le_star_on_M_of_eq hr hs ha1 har hM)
  rwa [hMax] at hBound

/-- Trivial cross-layer inequality when `(N - s).choose r ≤ (complFamily r G).card` and
`F.card ≤ N.choose a - (N - s).choose a`. -/
theorem alBound_of_compl_ge {a r s N : ℕ} {F G : Finset (Finset (Fin N))}
    (hCompl : (N - s).choose r ≤ (complFamily r G).card)
    (hF : F.card ≤ N.choose a - (N - s).choose a) :
    (N - s).choose r * F.card ≤ (N.choose a - (N - s).choose a) * (complFamily r G).card := by
  calc
    (N - s).choose r * F.card ≤ (complFamily r G).card * (N.choose a - (N - s).choose a) :=
      Nat.mul_le_mul hCompl hF
    _ = (N.choose a - (N - s).choose a) * (complFamily r G).card := Nat.mul_comm _ _

/-- Base case `s = 1`, `N = a + r`: `ALBound a r 1 (a + r)` holds unconditionally for `1 ≤ a < r`
(and indeed all `1 ≤ a`). -/
theorem alBound_s_eq_one {a r : ℕ} (ha : 1 ≤ a) (_har : a < r) :
    ALBound a r 1 (a + r) := by
  intro F G hFG
  have hCoeff : (a + r).choose a - (a + r - 1).choose a = (a + r - 1).choose r := by
    have h1 : (a + r - 1) + 1 = a + r := by omega
    have h2 : (a - 1) + 1 = a := by omega
    have hPascal := Nat.choose_succ_succ (a + r - 1) (a - 1)
    rw [Nat.succ_eq_add_one, Nat.succ_eq_add_one, h1, h2] at hPascal
    have hSymm : (a + r - 1).choose (a - 1) = (a + r - 1).choose r :=
      Nat.choose_symm_of_eq_add (by omega)
    omega
  have hSubCompl : F.image compl ⊆ complFamily r G := by
    intro B hB
    rcases Finset.mem_image.mp hB with ⟨A, hAF, rfl⟩
    rw [complFamily, Finset.mem_sdiff, Finset.mem_powersetCard]
    refine ⟨⟨Finset.subset_univ _, ?_⟩, ?_⟩
    · rw [Finset.card_compl, Fintype.card_fin, hFG.unifF A hAF]
      omega
    · intro hMemG
      apply hFG.noCross
      refine ⟨A, hAF, {Aᶜ}, Finset.singleton_subset_iff.mpr hMemG, Finset.card_singleton _,
        by simp [Set.pairwiseDisjoint_singleton], ?_⟩
      intro C hC
      rw [Finset.mem_singleton.mp hC]
      exact disjoint_compl_right
  have hCardLe : F.card ≤ (complFamily r G).card := by
    calc
      F.card = (F.image compl).card := (Finset.card_image_of_injective F compl_injective).symm
      _ ≤ (complFamily r G).card := Finset.card_le_card hSubCompl
  rw [hCoeff]
  exact Nat.mul_le_mul_left _ hCardLe

/-
## 2b. `ALBound 1 r s (1 + s * r)` (`a = 1` Base Layer)
-/

/-- Double-counting bound on `s * r` vertices: any `r`-uniform family inside `U` (`|U| = s * r`)
with no `s`-matching misses at least `1 / s` of `U.powersetCard r`. -/
theorem choose_le_mul_compl_of_no_matching {N r : ℕ} (hr : 1 ≤ r) :
    ∀ (s : ℕ), 1 ≤ s → ∀ (U : Finset (Fin N)) (H : Finset (Finset (Fin N))),
      U.card = s * r → H ⊆ U.powersetCard r → ¬ HasMatching H s →
      (s * r).choose r ≤ s * (U.powersetCard r \ H).card := by
  intro s
  induction s with
  | zero =>
    intro hs
    omega
  | succ s ih =>
    intro _ U H hUcard hHsub hNoMatch
    rcases Nat.eq_zero_or_pos s with rfl | hsPos
    · have hEmpty : H = ∅ := eq_empty_of_not_hasMatching_one hNoMatch
      subst hEmpty
      simp [hUcard]
    · let Hbar := U.powersetCard r \ H
      have hPart : Hbar.card + H.card = ((s + 1) * r).choose r := by
        have hAdd := Finset.card_sdiff_add_card_eq_card hHsub
        rw [Finset.card_powersetCard, hUcard] at hAdd
        exact hAdd
      have hPerEdge : ∀ E ∈ H,
          (s * r).choose r ≤ s * (Hbar.filter (fun B ↦ Disjoint E B)).card := by
        intro E hEH
        rcases Finset.mem_powersetCard.mp (hHsub hEH) with ⟨hEU, hEcard⟩
        let U_E := U \ E
        have hUEcard : U_E.card = s * r := by
          have hAdd := Finset.card_sdiff_add_card_eq_card hEU
          rw [hUcard, hEcard, Nat.succ_mul] at hAdd
          dsimp [U_E]
          omega
        let H_E := H.filter (fun B ↦ B ⊆ U_E)
        have hHEsub : H_E ⊆ U_E.powersetCard r := by
          intro B hB
          rcases Finset.mem_filter.mp hB with ⟨hBH, hBUE⟩
          exact Finset.mem_powersetCard.mpr ⟨hBUE, (Finset.mem_powersetCard.mp (hHsub hBH)).2⟩
        have hHENoMatch : ¬ HasMatching H_E s := by
          rintro ⟨M, hMHE, hMcard, hMdisj⟩
          apply hNoMatch
          have hDisjEM : ∀ B ∈ M, Disjoint E B := by
            intro B hB
            have hBUE : B ⊆ U \ E := (Finset.mem_filter.mp (hMHE hB)).2
            exact disjoint_sdiff_self_right.mono_right hBUE
          have hEnotM : E ∉ M := by
            intro hEM
            have hSelf := hDisjEM E hEM
            rw [Finset.disjoint_self_iff_empty] at hSelf
            rw [hSelf, Finset.card_empty] at hEcard
            omega
          refine ⟨insert E M, ?_, ?_, ?_⟩
          · intro B hB
            rcases Finset.mem_insert.mp hB with rfl | hBM
            · exact hEH
            · exact (Finset.mem_filter.mp (hMHE hBM)).1
          · rw [Finset.card_insert_of_notMem hEnotM, hMcard]
          · rw [Finset.coe_insert, Set.pairwiseDisjoint_insert]
            exact ⟨hMdisj, fun B hBM _ ↦ hDisjEM B hBM⟩
        have hIH := ih hsPos U_E H_E hUEcard hHEsub hHENoMatch
        have hComplEq : U_E.powersetCard r \ H_E = Hbar.filter (fun B ↦ Disjoint E B) := by
          ext B
          simp only [U_E, H_E, Hbar, Finset.mem_sdiff, Finset.mem_powersetCard, Finset.mem_filter,
            Finset.subset_sdiff]
          constructor
          · rintro ⟨⟨⟨hBU, hDisjBE⟩, hBc⟩, hNot⟩
            refine ⟨⟨⟨hBU, hBc⟩, ?_⟩, hDisjBE.symm⟩
            intro hBH
            exact hNot ⟨hBH, hBU, hDisjBE⟩
          · rintro ⟨⟨⟨hBU, hBc⟩, hNotH⟩, hDisjEB⟩
            exact ⟨⟨⟨hBU, hDisjEB.symm⟩, hBc⟩, fun h ↦ hNotH h.1⟩
        rwa [hComplEq] at hIH
      have hSumLeft : H.card * (s * r).choose r ≤
          s * ∑ E ∈ H, (Hbar.filter (fun B ↦ Disjoint E B)).card := by
        calc
          H.card * (s * r).choose r = ∑ _E ∈ H, (s * r).choose r := by
            rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ E ∈ H, s * (Hbar.filter (fun B ↦ Disjoint E B)).card :=
            Finset.sum_le_sum hPerEdge
          _ = s * ∑ E ∈ H, (Hbar.filter (fun B ↦ Disjoint E B)).card :=
            (Finset.mul_sum _ _ _).symm
      have hSwap : ∑ E ∈ H, (Hbar.filter (fun B ↦ Disjoint E B)).card =
          ∑ B ∈ Hbar, (H.filter (fun E ↦ Disjoint E B)).card := by
        simp only [Finset.card_filter]
        rw [Finset.sum_comm]
      have hPerBar : ∀ B ∈ Hbar, (H.filter (fun E ↦ Disjoint E B)).card ≤ (s * r).choose r := by
        intro B hB
        rcases Finset.mem_powersetCard.mp (Finset.sdiff_subset hB) with ⟨hBU, hBcard⟩
        have hSubUB : H.filter (fun E ↦ Disjoint E B) ⊆ (U \ B).powersetCard r := by
          intro E hE
          rcases Finset.mem_filter.mp hE with ⟨hEH, hDisj⟩
          rcases Finset.mem_powersetCard.mp (hHsub hEH) with ⟨hEU, hEc⟩
          exact Finset.mem_powersetCard.mpr ⟨Finset.subset_sdiff.mpr ⟨hEU, hDisj⟩, hEc⟩
        have hUBcard : (U \ B).card = s * r := by
          have hAdd := Finset.card_sdiff_add_card_eq_card hBU
          rw [hUcard, hBcard, Nat.succ_mul] at hAdd
          omega
        calc
          (H.filter (fun E ↦ Disjoint E B)).card ≤ ((U \ B).powersetCard r).card :=
            Finset.card_le_card hSubUB
          _ = (s * r).choose r := by rw [Finset.card_powersetCard, hUBcard]
      have hSumRight : ∑ B ∈ Hbar, (H.filter (fun E ↦ Disjoint E B)).card ≤
          Hbar.card * (s * r).choose r := by
        calc
          ∑ B ∈ Hbar, (H.filter (fun E ↦ Disjoint E B)).card ≤
              ∑ _B ∈ Hbar, (s * r).choose r := Finset.sum_le_sum hPerBar
          _ = Hbar.card * (s * r).choose r := by rw [Finset.sum_const, smul_eq_mul]
      have hMulLe : H.card * (s * r).choose r ≤ (s * Hbar.card) * (s * r).choose r := by
        calc
          H.card * (s * r).choose r ≤
              s * ∑ B ∈ Hbar, (H.filter (fun E ↦ Disjoint E B)).card := by
            rwa [hSwap] at hSumLeft
          _ ≤ s * (Hbar.card * (s * r).choose r) := Nat.mul_le_mul_left s hSumRight
          _ = (s * Hbar.card) * (s * r).choose r := by ring
      have hPos : 0 < (s * r).choose r := Nat.choose_pos (Nat.le_mul_of_pos_left r hsPos)
      have hCardLe : H.card ≤ s * Hbar.card := Nat.le_of_mul_le_mul_right hMulLe hPos
      calc
        ((s + 1) * r).choose r = Hbar.card + H.card := hPart.symm
        _ ≤ Hbar.card + s * Hbar.card := Nat.add_le_add_left hCardLe _
        _ = (s + 1) * Hbar.card := by ring

private lemma mul_choose_mul_sub_one_eq {u r : ℕ} (hu : 1 ≤ u) (hr : 1 ≤ r) :
    u * (u * r - 1).choose r = (u - 1) * (u * r).choose r := by
  have hur : 1 ≤ u * r := Nat.mul_pos hu hr
  have h1 : (u * r - 1) + 1 = u * r := by omega
  have hId := Nat.choose_mul_succ_eq (u * r - 1) r
  rw [h1] at hId
  have hSub : u * r - r = (u - 1) * r := by
    rw [Nat.sub_one_mul]
  rw [hSub] at hId
  have hEq : (u * (u * r - 1).choose r) * r = ((u - 1) * (u * r).choose r) * r := by
    calc
      (u * (u * r - 1).choose r) * r = (u * r - 1).choose r * (u * r) := by ring
      _ = (u * r).choose r * ((u - 1) * r) := hId
      _ = ((u - 1) * (u * r).choose r) * r := by ring
  exact Nat.eq_of_mul_eq_mul_right hr hEq

private lemma add_mul_choose_le {u r : ℕ} (hu : 1 ≤ u) (hr : 2 ≤ r) (d : ℕ) :
    (u + d) * (u * r).choose r ≤ u * (u * r + d * (r - 1)).choose r := by
  induction d with
  | zero => simp
  | succ d ih =>
    let m := u * r + d * (r - 1)
    have hrm : r ≤ m := by
      have : 1 * r ≤ u * r := Nat.mul_le_mul_right r hu
      omega
    have hPos : 0 < m + 1 - r := by omega
    have hId := Nat.choose_mul_succ_eq m r
    have hFactor : (u + d + 1) * (m + 1 - r) ≤ (u + d) * (m + 1) := by
      have hmLe : m + 1 ≤ (u + d + 1) * r := by
        have h1 : d * (r - 1) ≤ d * r := Nat.mul_le_mul_left d (by omega)
        have h2 : (u + d + 1) * r = u * r + d * r + r := by ring
        dsimp [m]
        omega
      have hMul := Nat.add_le_add_left hmLe ((u + d) * (m + 1))
      have hL : (u + d) * (m + 1) + (m + 1) = (u + d + 1) * (m + 1) := by ring
      rw [hL] at hMul
      have hSub : (u + d + 1) * (m + 1 - r) = (u + d + 1) * (m + 1) - (u + d + 1) * r :=
        Nat.mul_sub (u + d + 1) (m + 1) r
      omega
    have hStep : (u + d + 1) * (u * r).choose r ≤ u * (m + 1).choose r := by
      apply Nat.le_of_mul_le_mul_right _ hPos
      calc
        ((u + d + 1) * (u * r).choose r) * (m + 1 - r)
          = (u * r).choose r * ((u + d + 1) * (m + 1 - r)) := by ring
        _ ≤ (u * r).choose r * ((u + d) * (m + 1)) := Nat.mul_le_mul_left _ hFactor
        _ = ((u + d) * (u * r).choose r) * (m + 1) := by ring
        _ ≤ (u * m.choose r) * (m + 1) := Nat.mul_le_mul_right _ ih
        _ = u * (m.choose r * (m + 1)) := by ring
        _ = u * ((m + 1).choose r * (m + 1 - r)) := by rw [hId]
        _ = (u * (m + 1).choose r) * (m + 1 - r) := by ring
    have hmNext : m + 1 ≤ u * r + (d + 1) * (r - 1) := by
      dsimp [m]
      rw [Nat.succ_mul]
      omega
    exact hStep.trans (Nat.mul_le_mul_left u (Nat.choose_le_choose r hmNext))

private lemma mul_choose_clique_le_sub_mul {r s t : ℕ} (hr : 2 ≤ r) (ht1 : 1 ≤ t) (hts : t ≤ s) :
    s * ((s - t + 1) * r - 1).choose r ≤ (s - t) * (1 + s * r - t).choose r := by
  let u := s - t + 1
  let d := t - 1
  have hu : 1 ≤ u := by omega
  have hud : u + d = s := by omega
  have hNt : u * r + d * (r - 1) = 1 + s * r - t := by
    have h1 : (u + d) * r = u * r + d * r := Nat.add_mul u d r
    rw [hud] at h1
    have h2 : d * (r - 1) = d * r - d := Nat.mul_sub_one d r
    have hdr : d ≤ d * r := Nat.le_mul_of_pos_right d (by omega)
    omega
  apply Nat.le_of_mul_le_mul_right _ hu
  calc
    (s * ((s - t + 1) * r - 1).choose r) * u
      = s * (u * (u * r - 1).choose r) := by
        dsimp [u]
        ring
    _ = s * ((u - 1) * (u * r).choose r) := by
        rw [mul_choose_mul_sub_one_eq hu (by omega)]
    _ = (u - 1) * ((u + d) * (u * r).choose r) := by
        rw [hud]
        ring
    _ ≤ (u - 1) * (u * (u * r + d * (r - 1)).choose r) :=
        Nat.mul_le_mul_left _ (add_mul_choose_le hu hr d)
    _ = ((s - t) * (1 + s * r - t).choose r) * u := by
        have hu1 : u - 1 = s - t := by omega
        rw [hu1, hNt]
        ring

/-- Every shifted `1`-uniform family `F` on `Fin N` consists precisely of the singletons `{x}`
with `x.val < F.card`. -/
theorem mem_singleton_iff_of_unif_one_shifted {N : ℕ} {F : Finset (Finset (Fin N))}
    (hUnif : IsUniform F 1) (hShift : IsShifted F) (x : Fin N) :
    ({x} : Finset (Fin N)) ∈ F ↔ x.val < F.card := by
  let S := (Finset.univ : Finset (Fin N)).filter (fun y ↦ ({y} : Finset (Fin N)) ∈ F)
  have hSmap : S.image (fun y : Fin N ↦ ({y} : Finset (Fin N))) = F := by
    ext e
    simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro he
      rcases Finset.card_eq_one.mp (hUnif e he) with ⟨y, rfl⟩
      exact ⟨y, he, rfl⟩
  have hScard : S.card = F.card := by
    rw [← hSmap]
    exact (Finset.card_image_of_injective S Finset.singleton_injective).symm
  have hSdown : ∀ y ∈ S, ∀ z : Fin N, z < y → z ∈ S := by
    intro y hy z hzy
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    have hne : z ≠ y := ne_of_lt hzy
    have hSwap := hShift hy hzy (Finset.mem_singleton_self y) (Finset.notMem_singleton.mpr hne)
    have hEq : ({y} : Finset (Fin N)).erase y ∪ {z} = {z} := by simp
    rwa [hEq] at hSwap
  let I := (Finset.univ : Finset (Fin N)).filter (fun y : Fin N ↦ y.val < F.card)
  have hFcardLe : F.card ≤ N := by
    have := hUnif.card_le_choose
    simpa using this
  have hIcard : I.card = F.card := card_filter_val_lt hFcardLe
  have hSubSI : S ⊆ I := by
    intro y hy
    by_contra hyI
    have hge : F.card ≤ y.val := by
      simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hyI
      exact hyI
    have hISubS : I ⊆ S := by
      intro z hz
      have hzlt : z.val < F.card := (Finset.mem_filter.mp hz).2
      exact hSdown y hy z (Fin.lt_def.mpr (lt_of_lt_of_le hzlt hge))
    have hStrict : I.card < S.card := Finset.card_lt_card ⟨hISubS, fun h ↦ hyI (h hy)⟩
    omega
  have hEqSI : S = I := Finset.eq_of_subset_of_card_le hSubSI (by omega)
  have hxMem : x ∈ S ↔ x ∈ I := by rw [hEqSI]
  simpa [S, I] using hxMem

/-- `ALBound 1 r s (1 + s * r)` holds assuming EMC at `(r, k')` only for strictly smaller matching
numbers `1 ≤ k' ≤ s - 1` (`k' < s`). The `t = 1` case is handled unconditionally by
`choose_le_mul_compl_of_no_matching`. -/
theorem alBound_a_eq_one_lt {r s : ℕ} (hr : 2 ≤ r) (hs : 1 ≤ s)
    (hEMC : ∀ (s' n' : ℕ), 1 ≤ s' → s' < s → r * s' - 1 ≤ n' →
      ∀ H : Finset (Finset (Fin n')), IsUniform H r → ¬ HasMatching H s' →
        H.card ≤ max ((r * s' - 1).choose r) (n'.choose r - (n' - s' + 1).choose r)) :
    ALBound 1 r s (1 + s * r) := by
  let N := 1 + s * r
  intro F G hFG
  have hsN : s < N := by
    have : 2 * s ≤ s * r := by
      calc
        2 * s = s * 2 := Nat.mul_comm 2 s
        _ ≤ s * r := Nat.mul_le_mul_left s hr
    dsimp [N]
    omega
  have hCoeff : N.choose 1 - (N - s).choose 1 = s := by
    simp only [Nat.choose_one_right]
    omega
  rw [hCoeff]
  let t := F.card
  rcases Nat.eq_zero_or_pos t with ht0 | htPos
  · change (N - s).choose r * t ≤ s * (complFamily r G).card
    rw [ht0, Nat.mul_zero]
    exact Nat.zero_le _
  · have hNoMatchF : ¬ HasMatching F (s + 1) :=
      hFG.not_hasMatching_left (le_refl 1) (by omega) (by omega)
    have hts : t ≤ s := by
      have := card_le_pred_of_r_eq_one (by omega : 0 < s + 1) hFG.unifF hNoMatchF
      omega
    let Vhigh := (Finset.univ : Finset (Fin N)).filter (fun x : Fin N ↦ t ≤ x.val)
    have hVhighCard : Vhigh.card = N - t := by
      have hPart := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin N))) (fun x : Fin N ↦ x.val < t)
      rw [card_filter_val_lt (by omega : t ≤ N), Finset.card_fin] at hPart
      have hEq : (Finset.univ : Finset (Fin N)).filter (fun x : Fin N ↦ ¬ x.val < t) = Vhigh := by
        ext x
        simp [Vhigh]
      rw [hEq] at hPart
      omega
    let Ghigh := G.filter (fun B ↦ B ⊆ Vhigh)
    have hGhighSub : Ghigh ⊆ Vhigh.powersetCard r := by
      intro B hB
      rcases Finset.mem_filter.mp hB with ⟨hBG, hBV⟩
      exact Finset.mem_powersetCard.mpr ⟨hBV, hFG.unifG B hBG⟩
    have hComplEq : complFamily r G = Vhigh.powersetCard r \ Ghigh := by
      ext B
      simp only [complFamily, Ghigh, Finset.mem_sdiff, Finset.mem_powersetCard,
        Finset.subset_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨hBc, hNotG⟩
        refine ⟨⟨?_, hBc⟩, fun h ↦ hNotG h.1⟩
        intro x hxB
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ x, ?_⟩
        by_contra hlt
        rw [not_le] at hlt
        have hxF : ({x} : Finset (Fin N)) ∈ F :=
          (mem_singleton_iff_of_unif_one_shifted hFG.unifF hFG.shiftedF x).mpr hlt
        exact hNotG (hFG.upward hxF (Finset.singleton_subset_iff.mpr hxB) hBc)
      · rintro ⟨⟨hBV, hBc⟩, hNot⟩
        exact ⟨hBc, fun hBG ↦ hNot ⟨hBG, hBV⟩⟩
    have hNoMatchGhigh : ¬ HasMatching Ghigh (s - t + 1) := by
      rintro ⟨M₁, hM₁G, hM₁card, hM₁disj⟩
      let S_mid := ((Finset.univ : Finset (Fin N)).filter
        (fun x : Fin N ↦ 1 ≤ x.val ∧ x.val < t)).image (fun x ↦ ({x} : Finset (Fin N)))
      have hMidCard : S_mid.card = t - 1 := by
        rw [Finset.card_image_of_injective _ Finset.singleton_injective]
        let A_t := (Finset.univ : Finset (Fin N)).filter (fun x : Fin N ↦ x.val < t)
        let A_1 := (Finset.univ : Finset (Fin N)).filter (fun x : Fin N ↦ x.val < 1)
        have hSub1 : A_1 ⊆ A_t := fun x hx ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ x, lt_of_lt_of_le (Finset.mem_filter.mp hx).2 htPos⟩
        have hSdiff : A_t \ A_1 =
            (Finset.univ : Finset (Fin N)).filter (fun x : Fin N ↦ 1 ≤ x.val ∧ x.val < t) := by
          ext x
          simp only [A_t, A_1, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        have hAdd := Finset.card_sdiff_add_card_eq_card hSub1
        rw [hSdiff, card_filter_val_lt (by omega : t ≤ N),
          card_filter_val_lt (by omega : 1 ≤ N)] at hAdd
        omega
      have hMidSubF : S_mid ⊆ F := by
        intro A hA
        rcases Finset.mem_image.mp hA with ⟨x, hx, rfl⟩
        exact (mem_singleton_iff_of_unif_one_shifted hFG.unifF hFG.shiftedF x).mpr
          (Finset.mem_filter.mp hx).2.2
      have hMidUnif : ∀ A ∈ S_mid, A.card = 1 := fun A hA ↦ hFG.unifF A (hMidSubF hA)
      have hMidDisj : (S_mid : Set (Finset (Fin N))).PairwiseDisjoint id :=
        IsUniform.pairwiseDisjoint_of_one hMidUnif
      have hM₁SubV : M₁.biUnion id ⊆ Vhigh := by
        intro x hx
        rcases Finset.mem_biUnion.mp hx with ⟨B, hBM₁, hxB⟩
        exact (Finset.mem_filter.mp (hM₁G hBM₁)).2 hxB
      have hM₁BiCard : (M₁.biUnion id).card = (s - t + 1) * r := by
        rw [Finset.card_biUnion hM₁disj]
        have hUnifM₁ : ∀ B ∈ M₁, (id B).card = r := fun B hB ↦
          hFG.unifG B (Finset.mem_filter.mp (hM₁G hB)).1
        rw [Finset.sum_congr rfl hUnifM₁, Finset.sum_const, hM₁card, smul_eq_mul]
      let U_rem := Vhigh \ M₁.biUnion id
      have hUremCard : (t - 1) * (r - 1) ≤ U_rem.card := by
        have hAdd := Finset.card_sdiff_add_card_eq_card hM₁SubV
        rw [hVhighCard, hM₁BiCard] at hAdd
        have hArith : (t - 1) * (r - 1) + (s - t + 1) * r = N - t := by
          have h1 : (t - 1) + (s - t + 1) = s := by omega
          have h2 : ((t - 1) + (s - t + 1)) * r = (t - 1) * r + (s - t + 1) * r :=
            Nat.add_mul (t - 1) (s - t + 1) r
          rw [h1] at h2
          have h3 : (t - 1) * (r - 1) = (t - 1) * r - (t - 1) := Nat.mul_sub_one (t - 1) r
          have h4 : t - 1 ≤ (t - 1) * r := Nat.le_mul_of_pos_right (t - 1) (by omega)
          dsimp [N]
          omega
        dsimp [U_rem]
        omega
      have hDisjMidV : Disjoint (S_mid.biUnion id) Vhigh := by
        rw [Finset.disjoint_left]
        intro x hxMid hxV
        rcases Finset.mem_biUnion.mp hxMid with ⟨A, hAMid, hxA⟩
        rcases Finset.mem_image.mp hAMid with ⟨y, hy, rfl⟩
        rw [Finset.mem_singleton.mp hxA] at hxV
        have h1 := (Finset.mem_filter.mp hy).2.2
        have h2 := (Finset.mem_filter.mp hxV).2
        omega
      rcases exists_disjoint_supersets (le_refl 1) (by omega : 1 ≤ r) (t - 1) S_mid U_rem
          hMidCard hMidDisj hMidUnif (hDisjMidV.mono_right Finset.sdiff_subset) hUremCard with
        ⟨M₂, hM₂card, hM₂disj, hM₂sub, hM₂prop⟩
      have hDisjM₁M₂ : ∀ B₁ ∈ M₁, ∀ B₂ ∈ M₂, Disjoint B₁ B₂ := by
        intro B₁ hB₁ B₂ hB₂
        have hB₁Sub : B₁ ⊆ M₁.biUnion id := Finset.subset_biUnion_of_mem id hB₁
        have hB₂Sub : B₂ ⊆ S_mid.biUnion id ∪ U_rem :=
          (Finset.subset_biUnion_of_mem id hB₂).trans hM₂sub
        refine (Finset.disjoint_union_right.mpr ⟨?_, ?_⟩).mono hB₁Sub hB₂Sub
        · exact (hDisjMidV.mono_right hM₁SubV).symm
        · exact disjoint_sdiff_self_right
      have hDisjFams : Disjoint M₁ M₂ := by
        rw [Finset.disjoint_left]
        intro B hB₁ hB₂
        have hSelf := hDisjM₁M₂ B hB₁ B hB₂
        rw [Finset.disjoint_self_iff_empty] at hSelf
        have hBc := (hM₂prop B hB₂).1
        rw [hSelf, Finset.card_empty] at hBc
        omega
      let x0 : Fin N := ⟨0, by dsimp [N]; omega⟩
      have hx0F : ({x0} : Finset (Fin N)) ∈ F :=
        (mem_singleton_iff_of_unif_one_shifted hFG.unifF hFG.shiftedF x0).mpr htPos
      apply hFG.noCross
      refine ⟨{x0}, hx0F, M₁ ∪ M₂, ?_, ?_, ?_, ?_⟩
      · intro B hB
        rcases Finset.mem_union.mp hB with hB₁ | hB₂
        · exact (Finset.mem_filter.mp (hM₁G hB₁)).1
        · rcases hM₂prop B hB₂ with ⟨hBc, A, hAMid, hAB⟩
          exact hFG.upward (hMidSubF hAMid) hAB hBc
      · rw [Finset.card_union_of_disjoint hDisjFams, hM₁card, hM₂card]
        omega
      · rw [Finset.coe_union, Set.pairwiseDisjoint_union]
        exact ⟨hM₁disj, hM₂disj, fun B₁ hB₁ B₂ hB₂ _ ↦ hDisjM₁M₂ B₁ hB₁ B₂ hB₂⟩
      · intro B hB
        rw [Finset.disjoint_singleton_left]
        intro hx0B
        rcases Finset.mem_union.mp hB with hB₁ | hB₂
        · have hx0V := hM₁SubV (Finset.mem_biUnion.mpr ⟨B, hB₁, hx0B⟩)
          have := (Finset.mem_filter.mp hx0V).2
          simp [x0] at this
          omega
        · have hx0Sub := hM₂sub (Finset.mem_biUnion.mpr ⟨B, hB₂, hx0B⟩)
          rcases Finset.mem_union.mp hx0Sub with hxMid | hxU
          · rcases Finset.mem_biUnion.mp hxMid with ⟨A, hAMid, hx0A⟩
            rcases Finset.mem_image.mp hAMid with ⟨y, hy, rfl⟩
            have hx0y : x0 = y := Finset.mem_singleton.mp hx0A
            rw [← hx0y] at hy
            have := (Finset.mem_filter.mp hy).2.1
            simp [x0] at this
          · have := (Finset.mem_filter.mp (Finset.sdiff_subset hxU)).2
            simp [x0] at this
            omega
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt htPos) with ht1 | htGt1
    · -- Case `t = 1`: apply `choose_le_mul_compl_of_no_matching` directly on `Vhigh` (`s * r` vertices)
      have htEq : t = 1 := ht1.symm
      have hV1 : Vhigh.card = s * r := by
        rw [hVhighCard, htEq]
        dsimp [N]
        omega
      have hNoM1 : ¬ HasMatching Ghigh s := by
        have hSubEq : s - t + 1 = s := by omega
        rwa [hSubEq] at hNoMatchGhigh
      have hBar := choose_le_mul_compl_of_no_matching (by omega : 1 ≤ r) s hs Vhigh Ghigh
        hV1 hGhighSub hNoM1
      rw [← hComplEq] at hBar
      change (N - s).choose r * t ≤ s * (complFamily r G).card
      rw [htEq, Nat.mul_one]
      have hChooseLe : (N - s).choose r ≤ (s * r).choose r :=
        Nat.choose_le_choose r (by dsimp [N]; omega)
      exact hChooseLe.trans hBar
    · -- Case `2 ≤ t ≤ s`: reindex `Ghigh` to `Fin (N - t)` and apply EMC at `s' = s - t + 1 < s`
      let n' := N - t
      let s' := s - t + 1
      have hs'1 : 1 ≤ s' := by omega
      have hs'lt : s' < s := by omega
      have hrk' : r * s' - 1 ≤ n' := by
        have h1 : (t - 1) + s' = s := by omega
        have h2 : ((t - 1) + s') * r = (t - 1) * r + s' * r := Nat.add_mul (t - 1) s' r
        rw [h1] at h2
        have h3 : t - 1 ≤ (t - 1) * r := Nat.le_mul_of_pos_right (t - 1) (by omega)
        rw [Nat.mul_comm r s']
        dsimp [n', N]
        omega
      let toFinN : Fin n' ↪ Fin N :=
        ⟨fun y ↦ ⟨y.val + t, by have hy := y.isLt; dsimp [n'] at hy; omega⟩,
         fun y₁ y₂ (h : (⟨y₁.val + t, _⟩ : Fin N) = ⟨y₂.val + t, _⟩) ↦ Fin.ext (by
           have hv : y₁.val + t = y₂.val + t := congrArg Fin.val h
           omega)⟩
      let H : Finset (Finset (Fin n')) :=
        ((Finset.univ : Finset (Fin n')).powersetCard r).filter
          (fun e ↦ e.map toFinN ∈ Ghigh)
      have hHUnif : IsUniform H r := fun e he ↦
        (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2
      have hMapInj : Function.Injective (fun e : Finset (Fin n') ↦ e.map toFinN) := by
        intro e₁ e₂ hEq
        ext y
        have := Finset.ext_iff.mp hEq (toFinN y)
        simpa using this
      have hHImage : H.image (fun e ↦ e.map toFinN) = Ghigh := by
        ext B
        simp only [H, Finset.mem_image, Finset.mem_filter, Finset.mem_powersetCard,
          Finset.subset_univ, true_and]
        constructor
        · rintro ⟨e, ⟨_, heG⟩, rfl⟩
          exact heG
        · intro hBG
          rcases Finset.mem_powersetCard.mp (hGhighSub hBG) with ⟨hBV, hBc⟩
          let e : Finset (Fin n') :=
            (Finset.univ : Finset (Fin n')).filter (fun y ↦ toFinN y ∈ B)
          have heMap : e.map toFinN = B := by
            ext x
            simp only [e, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, toFinN]
            constructor
            · rintro ⟨y, hyB, rfl⟩
              exact hyB
            · intro hxB
              have htx : t ≤ x.val := (Finset.mem_filter.mp (hBV hxB)).2
              let y₀ : Fin n' := ⟨x.val - t, by dsimp [n']; omega⟩
              have hy₀x : toFinN y₀ = x := Fin.ext (by
                show (x.val - t) + t = x.val
                omega)
              exact ⟨y₀, hy₀x.symm ▸ hxB, hy₀x⟩
          have hec : e.card = r := by
            rw [← Finset.card_map toFinN, heMap, hBc]
          exact ⟨e, ⟨hec, heMap.symm ▸ hBG⟩, heMap⟩
      have hHcard : H.card = Ghigh.card := by
        rw [← hHImage, Finset.card_image_of_injective H hMapInj]
      have hHNoMatch : ¬ HasMatching H s' := by
        rintro ⟨M, hMH, hMcard, hMdisj⟩
        apply hNoMatchGhigh
        refine ⟨M.image (fun e ↦ e.map toFinN), ?_, ?_, ?_⟩
        · intro B hB
          rcases Finset.mem_image.mp hB with ⟨e, heM, rfl⟩
          exact (Finset.mem_filter.mp (hMH heM)).2
        · rw [Finset.card_image_of_injective M hMapInj, hMcard]
        · intro B₁ hB₁ B₂ hB₂ hne
          rcases Finset.mem_image.mp hB₁ with ⟨e₁, he₁, rfl⟩
          rcases Finset.mem_image.mp hB₂ with ⟨e₂, he₂, rfl⟩
          have hne' : e₁ ≠ e₂ := fun h ↦ hne (congrArg _ h)
          exact Finset.disjoint_map toFinN |>.mpr (hMdisj he₁ he₂ hne')
      have hBoundH := hEMC s' n' hs'1 hs'lt hrk' H hHUnif hHNoMatch
      have hComplCard : (complFamily r G).card = n'.choose r - H.card := by
        have hAdd := Finset.card_sdiff_add_card_eq_card hGhighSub
        rw [← hComplEq, Finset.card_powersetCard, hVhighCard, ← hHcard] at hAdd
        dsimp [n']
        omega
      have hSubEq : n' - s' + 1 = N - s := by
        dsimp [n', s', N]
        omega
      rw [hSubEq] at hBoundH
      change (N - s).choose r * t ≤ s * (complFamily r G).card
      rw [hComplCard]
      rcases le_or_gt H.card (n'.choose r - (N - s).choose r) with hStar | hClique
      · have hCGe : (N - s).choose r ≤ n'.choose r - H.card := by
          have hHLe : H.card ≤ n'.choose r := hHUnif.card_le_choose
          have hSubCh : (N - s).choose r ≤ n'.choose r :=
            Nat.choose_le_choose r (by dsimp [n', N]; omega)
          omega
        calc
          (N - s).choose r * t ≤ (N - s).choose r * s := Nat.mul_le_mul_left _ hts
          _ = s * (N - s).choose r := Nat.mul_comm _ _
          _ ≤ s * (n'.choose r - H.card) := Nat.mul_le_mul_left s hCGe
      · have hHLeClique : H.card ≤ (r * s' - 1).choose r := by
          rcases max_choice ((r * s' - 1).choose r) (n'.choose r - (N - s).choose r) with hM | hM
          · rwa [hM] at hBoundH
          · rw [hM] at hBoundH
            omega
        have hMulIneq := mul_choose_clique_le_sub_mul hr htPos hts
        have hrs' : (s - t + 1) * r - 1 = r * s' - 1 := by
          dsimp [s']
          rw [Nat.mul_comm]
        rw [hrs'] at hMulIneq
        have hClLe : (r * s' - 1).choose r ≤ n'.choose r :=
          Nat.choose_le_choose r (by omega)
        have hDiffGe : n'.choose r - (r * s' - 1).choose r ≤ n'.choose r - H.card :=
          Nat.sub_le_sub_left hHLeClique _
        have hKey : (N - s).choose r * t ≤ s * (n'.choose r - (r * s' - 1).choose r) := by
          have htNt : (N - s).choose r * t ≤ n'.choose r * t :=
            Nat.mul_le_mul_right t (Nat.choose_le_choose r (by dsimp [n', N]; omega))
          have hSplit : s * n'.choose r = n'.choose r * t + (s - t) * n'.choose r := by
            have : t + (s - t) = s := by omega
            calc
              s * n'.choose r = (t + (s - t)) * n'.choose r := by rw [this]
              _ = n'.choose r * t + (s - t) * n'.choose r := by ring
          have hDist : s * (n'.choose r - (r * s' - 1).choose r) =
              s * n'.choose r - s * (r * s' - 1).choose r := Nat.mul_sub s _ _
          dsimp [n', N] at htNt hMulIneq hSplit hDist hClLe ⊢
          omega
        exact hKey.trans (Nat.mul_le_mul_left s hDiffGe)

/-- `ALBound 1 r s (1 + s * r)` assuming EMC at `(r, s')` for `1 ≤ s' ≤ s`. -/
theorem alBound_a_eq_one {r s : ℕ} (hr : 2 ≤ r) (hs : 1 ≤ s)
    (hEMC : ∀ (s' n' : ℕ), 1 ≤ s' → s' ≤ s → r * s' - 1 ≤ n' →
      ∀ H : Finset (Finset (Fin n')), IsUniform H r → ¬ HasMatching H s' →
        H.card ≤ max ((r * s' - 1).choose r) (n'.choose r - (n' - s' + 1).choose r)) :
    ALBound 1 r s (1 + s * r) :=
  alBound_a_eq_one_lt hr hs (fun s' n' hs1 hslt ↦ hEMC s' n' hs1 (le_of_lt hslt))

/-
## 3. The Colex Shadow Reduction Theorem (`alBound_of_codim_one`)
-/

/-- Characterization of the iterated upper shadow `(Finset.upShadow)^[b - a] F` for an `a`-uniform
family `F` (`a ≤ b`). -/
theorem mem_upShadow_iterate_of_isUniform {N a b : ℕ} {F : Finset (Finset (Fin N))}
    (hUnif : IsUniform F a) (hab : a ≤ b) (C : Finset (Fin N)) :
    C ∈ (Finset.upShadow)^[b - a] F ↔ C.card = b ∧ ∃ A ∈ F, A ⊆ C := by
  rw [Finset.mem_upShadow_iterate_iff_exists_mem_card_add]
  constructor
  · rintro ⟨A, hAF, hAC, hCard⟩
    rw [hUnif A hAF] at hCard
    exact ⟨by omega, A, hAF, hAC⟩
  · rintro ⟨hCc, A, hAF, hAC⟩
    refine ⟨A, hAF, hAC, ?_⟩
    rw [hUnif A hAF, hCc]
    omega

/-- Iterating `Finset.upShadow` from `a` to `r - 1` preserves `IsALPair`. -/
theorem IsALPair.upShadow_iterate {a r s N : ℕ} {F G : Finset (Finset (Fin N))}
    (har : a ≤ r - 1) (hFG : IsALPair a r s N F G) :
    IsALPair (r - 1) r s N ((Finset.upShadow)^[r - 1 - a] F) G where
  unifF C hC := ((mem_upShadow_iterate_of_isUniform hFG.unifF har C).mp hC).1
  unifG := hFG.unifG
  shiftedF := by
    intro C hC i j hij hjC hiC
    rcases (mem_upShadow_iterate_of_isUniform hFG.unifF har C).mp hC with ⟨hCc, A, hAF, hAC⟩
    rw [mem_upShadow_iterate_of_isUniform hFG.unifF har]
    refine ⟨(card_erase_union_singleton hjC hiC).trans hCc, ?_⟩
    by_cases hjA : j ∈ A
    · have hiA : i ∉ A := fun h ↦ hiC (hAC h)
      refine ⟨A.erase j ∪ {i}, hFG.shiftedF hAF hij hjA hiA, ?_⟩
      intro x hx
      rcases Finset.mem_union.mp hx with hxErase | hxI
      · rcases Finset.mem_erase.mp hxErase with ⟨hxne, hxA⟩
        exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hxne, hAC hxA⟩)
      · exact Finset.mem_union_right _ hxI
    · refine ⟨A, hAF, ?_⟩
      intro x hxA
      have hxne : x ≠ j := fun h ↦ hjA (h ▸ hxA)
      exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hxne, hAC hxA⟩)
  shiftedG := hFG.shiftedG
  upward := by
    intro C B hC hCB hBc
    rcases (mem_upShadow_iterate_of_isUniform hFG.unifF har C).mp hC with ⟨_, A, hAF, hAC⟩
    exact hFG.upward hAF (hAC.trans hCB) hBc
  noCross := by
    rintro ⟨C₀, hC₀, M', hM'G, hM'card, hM'disj, hDisjC₀⟩
    rcases (mem_upShadow_iterate_of_isUniform hFG.unifF har C₀).mp hC₀ with ⟨_, A₀, hA₀F, hA₀C₀⟩
    exact hFG.noCross ⟨A₀, hA₀F, M', hM'G, hM'card, hM'disj,
      fun B hB ↦ (hDisjC₀ B hB).mono_left hA₀C₀⟩

/-- Iterating `Finset.shadow` on `F.compls` commutes with `Finset.compls` and `Finset.upShadow`. -/
private lemma shadow_iterate_compls {N : ℕ} (k : ℕ) (F : Finset (Finset (Fin N))) :
    (Finset.shadow)^[k] F.compls = ((Finset.upShadow)^[k] F).compls := by
  induction k generalizing F with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Finset.shadow_compls, ih, Function.iterate_succ_apply]

/-- Pure-`ℕ` 1-step local LYM inequality on `Fin m`. -/
private lemma choose_mul_card_le_choose_mul_shadow {m u : ℕ} (hu1 : 1 ≤ u) (hum : u ≤ m)
    {𝒜 : Finset (Finset (Fin m))} (hSized : (𝒜 : Set (Finset (Fin m))).Sized u) :
    m.choose (u - 1) * 𝒜.card ≤ m.choose u * (Finset.shadow 𝒜).card := by
  have hLYM := Finset.local_lubell_yamamoto_meshalkin_inequality_mul hSized
  rw [Fintype.card_fin] at hLYM
  have hSub : m - u + 1 = m - (u - 1) := by omega
  rw [hSub] at hLYM
  have hId := Nat.choose_succ_right_eq m (u - 1)
  have huEq : (u - 1) + 1 = u := by omega
  rw [huEq] at hId
  apply Nat.le_of_mul_le_mul_right _ hu1
  calc
    (m.choose (u - 1) * 𝒜.card) * u
      = m.choose (u - 1) * (𝒜.card * u) := by ring
    _ ≤ m.choose (u - 1) * ((Finset.shadow 𝒜).card * (m - (u - 1))) :=
        Nat.mul_le_mul_left _ hLYM
    _ = (Finset.shadow 𝒜).card * (m.choose (u - 1) * (m - (u - 1))) := by ring
    _ = (Finset.shadow 𝒜).card * (m.choose u * u) := by rw [hId]
    _ = (m.choose u * (Finset.shadow 𝒜).card) * u := by ring

/-- Pure-`ℕ` iterated local LYM inequality on `Fin m`: for `k ≤ u ≤ m`,
`m.choose (u - k) * 𝒜.card ≤ m.choose u * ((Finset.shadow)^[k] 𝒜).card`. -/
private lemma choose_mul_card_le_choose_mul_shadow_iterate {m : ℕ} :
    ∀ (k u : ℕ), k ≤ u → u ≤ m → ∀ {𝒜 : Finset (Finset (Fin m))},
      (𝒜 : Set (Finset (Fin m))).Sized u →
      m.choose (u - k) * 𝒜.card ≤ m.choose u * ((Finset.shadow)^[k] 𝒜).card := by
  intro k
  induction k with
  | zero =>
    intro u _ _ 𝒜 _
    simp
  | succ k ih =>
    intro u hku hum 𝒜 hSized
    have hu1 : 1 ≤ u := by omega
    have hStep := choose_mul_card_le_choose_mul_shadow hu1 hum hSized
    have hIH := ih (u - 1) (by omega) (by omega) hSized.shadow
    have hSub : u - 1 - k = u - (k + 1) := by omega
    rw [hSub, ← Function.iterate_succ_apply] at hIH
    have hPos : 0 < m.choose (u - 1) := Nat.choose_pos (by omega)
    apply Nat.le_of_mul_le_mul_right _ hPos
    calc
      (m.choose (u - (k + 1)) * 𝒜.card) * m.choose (u - 1)
        = m.choose (u - (k + 1)) * (m.choose (u - 1) * 𝒜.card) := by ring
      _ ≤ m.choose (u - (k + 1)) * (m.choose u * (Finset.shadow 𝒜).card) :=
          Nat.mul_le_mul_left _ hStep
      _ = m.choose u * (m.choose (u - (k + 1)) * (Finset.shadow 𝒜).card) := by ring
      _ ≤ m.choose u * (m.choose (u - 1) * ((Finset.shadow)^[k + 1] 𝒜).card) :=
          Nat.mul_le_mul_left _ hIH
      _ = (m.choose u * ((Finset.shadow)^[k + 1] 𝒜).card) * m.choose (u - 1) := by ring

/-- Existence of a colex initial segment `𝒞` of `Fin M` of uniformity `q` and exact cardinality
`m` for any `m ≤ M.choose q`. -/
private lemma exists_isInitSeg_card_eq (M q : ℕ) :
    ∀ m : ℕ, m ≤ M.choose q →
      ∃ 𝒞 : Finset (Finset (Fin M)), Finset.Colex.IsInitSeg 𝒞 q ∧ 𝒞.card = m := by
  let P := (Finset.univ : Finset (Fin M)).powersetCard q
  have hPcard : P.card = M.choose q := by simp [P]
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨∅, Finset.Colex.isInitSeg_empty, Finset.card_empty⟩
  | succ m ih =>
    intro hm
    rcases ih (by omega) with ⟨𝒞, hInit, hCard⟩
    have hSubCP : 𝒞 ⊆ P := by
      intro s hs
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, hInit.1 hs⟩
    have hNotSub : ¬ P ⊆ 𝒞 := by
      intro hPC
      have hLe := Finset.card_le_card hPC
      omega
    have hNonempty : (P \ 𝒞).Nonempty := Finset.sdiff_nonempty.mpr hNotSub
    rcases Finset.exists_min_image (P \ 𝒞) toColex hNonempty with ⟨x, hxDiff, hxMin⟩
    rcases Finset.mem_sdiff.mp hxDiff with ⟨hxP, hxNotC⟩
    have hxq : x.card = q := (Finset.mem_powersetCard.mp hxP).2
    refine ⟨insert x 𝒞, ⟨?_, ?_⟩, ?_⟩
    · intro s hs
      rcases Finset.mem_insert.mp hs with rfl | hsC
      · exact hxq
      · exact hInit.1 hsC
    · intro s t hs hlt
      rcases Finset.mem_insert.mp hs with rfl | hsC
      · by_contra htNotIns
        have htNotC : t ∉ 𝒞 := fun htC ↦ htNotIns (Finset.mem_insert_of_mem htC)
        have htP : t ∈ P := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ t, hlt.2⟩
        have hLe := hxMin t (Finset.mem_sdiff.mpr ⟨htP, htNotC⟩)
        exact not_lt_of_ge hLe hlt.1
      · exact Finset.mem_insert_of_mem (hInit.2 hsC hlt)
    · rw [Finset.card_insert_of_notMem hxNotC, hCard]

/-- Binomial ratio monotonicity in the bottom index: for `m₂ ≤ m₁` and `p ≤ q ≤ m₂`,
`m₂.choose q * m₁.choose p ≤ m₁.choose q * m₂.choose p`. -/
private lemma choose_mul_choose_le_of_le {m₁ m₂ : ℕ} (hm : m₂ ≤ m₁) :
    ∀ {p q : ℕ}, p ≤ q → q ≤ m₂ →
      m₂.choose q * m₁.choose p ≤ m₁.choose q * m₂.choose p := by
  have hStep : ∀ k : ℕ, m₂.choose (k + 1) * m₁.choose k ≤ m₁.choose (k + 1) * m₂.choose k := by
    intro k
    have hId₂ := Nat.choose_succ_right_eq m₂ k
    have hId₁ := Nat.choose_succ_right_eq m₁ k
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos k)
    calc
      (m₂.choose (k + 1) * m₁.choose k) * (k + 1)
        = (m₂.choose (k + 1) * (k + 1)) * m₁.choose k := by ring
      _ = (m₂.choose k * (m₂ - k)) * m₁.choose k := by rw [← hId₂]
      _ ≤ (m₂.choose k * (m₁ - k)) * m₁.choose k :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right hm k))
      _ = m₂.choose k * (m₁.choose k * (m₁ - k)) := by ring
      _ = m₂.choose k * (m₁.choose (k + 1) * (k + 1)) := by rw [hId₁]
      _ = (m₁.choose (k + 1) * m₂.choose k) * (k + 1) := by ring
  intro p q hpq hqm₂
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hpq
  induction d with
  | zero =>
    simp [Nat.mul_comm]
  | succ d ih =>
    have hIH := ih (by omega) (by omega)
    have hNext := hStep (p + d)
    have hPos : 0 < m₂.choose (p + d) := Nat.choose_pos (by omega)
    apply Nat.le_of_mul_le_mul_right _ hPos
    calc
      (m₂.choose (p + (d + 1)) * m₁.choose p) * m₂.choose (p + d)
        = m₂.choose (p + d + 1) * (m₂.choose (p + d) * m₁.choose p) := by
          rw [← Nat.add_assoc]
          ring
      _ ≤ m₂.choose (p + d + 1) * (m₁.choose (p + d) * m₂.choose p) :=
          Nat.mul_le_mul_left _ hIH
      _ = (m₂.choose (p + d + 1) * m₁.choose (p + d)) * m₂.choose p := by ring
      _ ≤ (m₁.choose (p + d + 1) * m₂.choose (p + d)) * m₂.choose p :=
          Nat.mul_le_mul_right _ hNext
      _ = (m₁.choose (p + (d + 1)) * m₂.choose p) * m₂.choose (p + d) := by
          rw [← Nat.add_assoc]
          ring

/-- Abstract `ℕ` piecewise-linear concavity inequality over `s` blocks with non-increasing slopes
`v i / w i`. -/
private lemma piecewise_linear_concave_sum :
    ∀ (s : ℕ) (w v t b : ℕ → ℕ),
      (∀ i < s, 0 < w i) →
      (∀ i < s, t i ≤ w i) →
      (∀ i j, i < j → j < s → 0 < t j → t i = w i) →
      (∀ i < s, v i * t i ≤ w i * b i) →
      (∀ i j, i ≤ j → j < s → v j * w i ≤ v i * w j) →
      (∑ i ∈ Finset.range s, v i) * (∑ i ∈ Finset.range s, t i) ≤
        (∑ i ∈ Finset.range s, w i) * (∑ i ∈ Finset.range s, b i) := by
  intro s
  induction s with
  | zero =>
    intro w v t b _ _ _ _ _
    simp
  | succ s ih =>
    intro w v t b hwPos htLe hPref hLYM hSlope
    let W := ∑ i ∈ Finset.range s, w i
    let V := ∑ i ∈ Finset.range s, v i
    let T := ∑ i ∈ Finset.range s, t i
    let B := ∑ i ∈ Finset.range s, b i
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    change (V + v s) * (T + t s) ≤ (W + w s) * (B + b s)
    have hIH : V * T ≤ W * B :=
      ih w v t b
        (fun i hi ↦ hwPos i (Nat.lt_succ_of_lt hi))
        (fun i hi ↦ htLe i (Nat.lt_succ_of_lt hi))
        (fun i j hij hj ↦ hPref i j hij (Nat.lt_succ_of_lt hj))
        (fun i hi ↦ hLYM i (Nat.lt_succ_of_lt hi))
        (fun i j hij hj ↦ hSlope i j hij (Nat.lt_succ_of_lt hj))
    rcases Nat.eq_zero_or_pos (t s) with hts0 | htsPos
    · rw [hts0, Nat.add_zero]
      have hCross : v s * T ≤ w s * B := by
        dsimp [T, B]
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_le_sum
        intro i hi
        have his : i < s := Finset.mem_range.mp hi
        apply Nat.le_of_mul_le_mul_right _ (hwPos i (Nat.lt_succ_of_lt his))
        calc
          (v s * t i) * w i = (v s * w i) * t i := by ring
          _ ≤ (v i * w s) * t i :=
              Nat.mul_le_mul_right _ (hSlope i s (le_of_lt his) (Nat.lt_succ_self s))
          _ = w s * (v i * t i) := by ring
          _ ≤ w s * (w i * b i) :=
              Nat.mul_le_mul_left _ (hLYM i (Nat.lt_succ_of_lt his))
          _ = (w s * b i) * w i := by ring
      calc
        (V + v s) * T = V * T + v s * T := Nat.add_mul V (v s) T
        _ ≤ W * B + w s * B := Nat.add_le_add hIH hCross
        _ = (W + w s) * B := (Nat.add_mul W (w s) B).symm
        _ ≤ (W + w s) * (B + b s) := Nat.mul_le_mul_left _ (Nat.le_add_right B (b s))
    · have htFull : ∀ i ∈ Finset.range s, t i = w i := by
        intro i hi
        exact hPref i s (Finset.mem_range.mp hi) (Nat.lt_succ_self s) htsPos
      have hTEqW : T = W := Finset.sum_congr rfl htFull
      have hVLeB : V ≤ B := by
        apply Finset.sum_le_sum
        intro i hi
        have his : i < s := Finset.mem_range.mp hi
        have hLi := hLYM i (Nat.lt_succ_of_lt his)
        rw [htFull i hi, Nat.mul_comm (w i) (b i)] at hLi
        exact Nat.le_of_mul_le_mul_right hLi (hwPos i (Nat.lt_succ_of_lt his))
      have hvsW : v s * W ≤ V * w s := by
        dsimp [W, V]
        rw [Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_le_sum
        intro i hi
        have his : i < s := Finset.mem_range.mp hi
        exact hSlope i s (le_of_lt his) (Nat.lt_succ_self s)
      have hMid : V * t s + v s * W ≤ W * b s + w s * V := by
        apply Nat.le_of_mul_le_mul_right _ (hwPos s (Nat.lt_succ_self s))
        have hSplitV : V * w s = v s * W + (V * w s - v s * W) := (Nat.add_sub_of_le hvsW).symm
        have htsLe : t s ≤ w s := htLe s (Nat.lt_succ_self s)
        have hLYMs : v s * t s ≤ w s * b s := hLYM s (Nat.lt_succ_self s)
        let D := V * w s - v s * W
        have hSplitD : V * w s = v s * W + D := hSplitV
        calc
          (V * t s + v s * W) * w s
            = (V * w s) * t s + v s * W * w s := by ring
          _ = (v s * W + D) * t s + v s * W * w s := by rw [hSplitD]
          _ = W * (v s * t s) + D * t s + v s * W * w s := by ring
          _ ≤ W * (w s * b s) + D * w s + v s * W * w s := by
              apply Nat.add_le_add_right
              exact Nat.add_le_add (Nat.mul_le_mul_left W hLYMs)
                (Nat.mul_le_mul_left D htsLe)
          _ = W * b s * w s + ((v s * W + D) * w s) := by ring
          _ = W * b s * w s + (V * w s) * w s := by rw [← hSplitD]
          _ = (W * b s + w s * V) * w s := by ring
      rw [hTEqW]
      have hLYMs : v s * t s ≤ w s * b s := hLYM s (Nat.lt_succ_self s)
      calc
        (V + v s) * (W + t s) = V * W + (V * t s + v s * W) + v s * t s := by ring
        _ ≤ V * W + (W * b s + w s * V) + w s * b s :=
            Nat.add_le_add (Nat.add_le_add (le_refl _) hMid) hLYMs
        _ = (W + w s) * (V + b s) := by ring
        _ ≤ (W + w s) * (B + b s) :=
            Nat.mul_le_mul_left _ (Nat.add_le_add_right hVLeB (b s))

/-- The `i`-th colex block of uniformity `u` on `Fin M`: all `u`-subsets containing every element
`≥ M - i` and omitting `M - 1 - i`. -/
private def colexBlock (M u i : ℕ) : Finset (Finset (Fin M)) :=
  ((Finset.univ : Finset (Fin M)).powersetCard u).filter
    (fun E ↦ (∀ x : Fin M, M - i ≤ x.val → x ∈ E) ∧ (∀ x : Fin M, x.val = M - 1 - i → x ∉ E))

private def upperTail (M i : ℕ) : Finset (Fin M) :=
  (Finset.univ : Finset (Fin M)).filter (fun x : Fin M ↦ M - i ≤ x.val)

private def finPrefixEmb {m M : ℕ} (hm : m ≤ M) : Fin m ↪ Fin M :=
  ⟨fun y ↦ ⟨y.val, lt_of_lt_of_le y.isLt hm⟩,
   by
     intro y₁ y₂ h
     exact Fin.ext (Fin.mk.inj h)⟩

@[simp]
private lemma val_finPrefixEmb {m M : ℕ} (hm : m ≤ M) (y : Fin m) :
    (finPrefixEmb hm y).val = y.val := rfl

private lemma card_upperTail {M i : ℕ} (hi : i ≤ M) :
    (upperTail M i).card = i := by
  have hPart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin M))) (fun x : Fin M ↦ x.val < M - i)
  rw [card_filter_val_lt (by omega : M - i ≤ M), Finset.card_fin] at hPart
  have hEq : (Finset.univ : Finset (Fin M)).filter (fun x : Fin M ↦ ¬ x.val < M - i) =
      upperTail M i := by
    ext x
    simp [upperTail]
  rw [hEq] at hPart
  omega

private lemma disjoint_colexBlock {M u i₁ i₂ : ℕ} (hi₁ : i₁ < i₂) (hi₂ : i₂ < M) :
    Disjoint (colexBlock M u i₁) (colexBlock M u i₂) := by
  rw [Finset.disjoint_left]
  intro E hE₁ hE₂
  let w : Fin M := ⟨M - 1 - i₁, by omega⟩
  have hwNot : w ∉ E := (Finset.mem_filter.mp hE₁).2.2 w rfl
  have hwMem : w ∈ E := (Finset.mem_filter.mp hE₂).2.1 w (by dsimp [w]; omega)
  exact hwNot hwMem

private lemma toColex_lt_of_colexBlock {M u i₁ i₂ : ℕ} (hi₁ : i₁ < i₂) (hi₂ : i₂ < M)
    {E₁ E₂ : Finset (Fin M)} (hE₁ : E₁ ∈ colexBlock M u i₁) (hE₂ : E₂ ∈ colexBlock M u i₂) :
    toColex E₁ < toColex E₂ := by
  rw [Finset.Colex.lt_iff_exists_filter_lt]
  let w : Fin M := ⟨M - 1 - i₁, by omega⟩
  have hwNot : w ∉ E₁ := (Finset.mem_filter.mp hE₁).2.2 w rfl
  have hwMem : w ∈ E₂ := (Finset.mem_filter.mp hE₂).2.1 w (by dsimp [w]; omega)
  refine ⟨w, Finset.mem_sdiff.mpr ⟨hwMem, hwNot⟩, ?_⟩
  ext x
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨_, hwx⟩
    have hxlt : M - 1 - i₁ < x.val := hwx
    exact ⟨(Finset.mem_filter.mp hE₂).2.1 x (by omega), hwx⟩
  · rintro ⟨_, hwx⟩
    have hxlt : M - 1 - i₁ < x.val := hwx
    exact ⟨(Finset.mem_filter.mp hE₁).2.1 x (by omega), hwx⟩

private lemma toColex_lt_of_not_mem_colexBlocks {M u s : ℕ} (hsM : s ≤ M)
    {E₀ : Finset (Fin M)}
    (hE₀P : E₀ ∈ (Finset.univ : Finset (Fin M)).powersetCard u)
    (hNotMem : ∀ i < s, E₀ ∉ colexBlock M u i) :
    ∀ i < s, ∀ E₁ ∈ colexBlock M u i, toColex E₁ < toColex E₀ := by
  have hAllIn : ∀ k ≤ s, ∀ j < k, ∀ x : Fin M, x.val = M - 1 - j → x ∈ E₀ := by
    intro k
    induction k with
    | zero =>
      intro _ j hj
      omega
    | succ k ih =>
      intro hks j hjk x hx
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hjk) with hjeq | hjlt
      · subst hjeq
        by_contra hxNot
        apply hNotMem j (by omega)
        refine Finset.mem_filter.mpr ⟨hE₀P, ?_, ?_⟩
        · intro y hy
          let j' := M - 1 - y.val
          have hj'lt : j' < j := by dsimp [j']; omega
          exact ih (by omega) j' hj'lt y (by dsimp [j']; omega)
        · intro y hy
          have hyeq : y = x := Fin.ext (hy.trans hx.symm)
          rwa [hyeq]
      · exact ih (by omega) j hjlt x hx
  intro i his E₁ hE₁
  rw [Finset.Colex.lt_iff_exists_filter_lt]
  let w : Fin M := ⟨M - 1 - i, by omega⟩
  have hwNot : w ∉ E₁ := (Finset.mem_filter.mp hE₁).2.2 w rfl
  have hwMem : w ∈ E₀ := hAllIn s (le_refl s) i his w rfl
  refine ⟨w, Finset.mem_sdiff.mpr ⟨hwMem, hwNot⟩, ?_⟩
  ext x
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨_, hwx⟩
    have hxlt : M - 1 - i < x.val := hwx
    let j := M - 1 - x.val
    exact ⟨hAllIn s (le_refl s) j (by dsimp [j]; omega) x (by dsimp [j]; omega), hwx⟩
  · rintro ⟨_, hwx⟩
    have hxlt : M - 1 - i < x.val := hwx
    exact ⟨(Finset.mem_filter.mp hE₁).2.1 x (by omega), hwx⟩

private def liftToBlock {M i : ℕ} (hi : i < M) (S : Finset (Fin (M - 1 - i))) : Finset (Fin M) :=
  S.map (finPrefixEmb (by omega : M - 1 - i ≤ M)) ∪ upperTail M i

private lemma liftToBlock_injective {M i : ℕ} (hi : i < M) :
    Function.Injective (liftToBlock hi) := by
  intro S₁ S₂ hEq
  ext y
  have hiff := Finset.ext_iff.mp hEq (finPrefixEmb (by omega : M - 1 - i ≤ M) y)
  have hNotTail : finPrefixEmb (by omega : M - 1 - i ≤ M) y ∉ upperTail M i := by
    simp only [upperTail, Finset.mem_filter, Finset.mem_univ, true_and, val_finPrefixEmb, not_le]
    have := y.isLt
    omega
  simpa [liftToBlock, hNotTail] using hiff

private lemma image_liftToBlock_powersetCard {M u i : ℕ} (hiM : i < M) (hiu : i ≤ u) :
    ((Finset.univ : Finset (Fin (M - 1 - i))).powersetCard (u - i)).image (liftToBlock hiM) =
      colexBlock M u i := by
  ext E
  simp only [Finset.mem_image, Finset.mem_powersetCard, Finset.subset_univ, true_and, colexBlock,
    Finset.mem_filter]
  constructor
  · rintro ⟨S, hScard, rfl⟩
    have hDisj : Disjoint (S.map (finPrefixEmb (by omega : M - 1 - i ≤ M))) (upperTail M i) := by
      rw [Finset.disjoint_left]
      intro x hxS hxT
      rcases Finset.mem_map.mp hxS with ⟨y, _, rfl⟩
      have h1 := y.isLt
      have h2 := (Finset.mem_filter.mp hxT).2
      rw [val_finPrefixEmb] at h2
      omega
    refine ⟨?_, ?_, ?_⟩
    · rw [liftToBlock, Finset.card_union_of_disjoint hDisj, Finset.card_map, hScard,
        card_upperTail (by omega)]
      omega
    · intro x hx
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩)
    · intro x hx hMem
      rcases Finset.mem_union.mp hMem with hxS | hxT
      · rcases Finset.mem_map.mp hxS with ⟨y, _, hyx⟩
        have h1 : y.val = x.val := by
          have := congrArg Fin.val hyx
          rwa [val_finPrefixEmb] at this
        have h2 := y.isLt
        omega
      · have h2 := (Finset.mem_filter.mp hxT).2
        omega
  · rintro ⟨hEcard, hTail, hOmit⟩
    let S : Finset (Fin (M - 1 - i)) :=
      (Finset.univ : Finset (Fin (M - 1 - i))).filter
        (fun y ↦ finPrefixEmb (by omega : M - 1 - i ≤ M) y ∈ E)
    have hDisj : Disjoint (S.map (finPrefixEmb (by omega : M - 1 - i ≤ M))) (upperTail M i) := by
      rw [Finset.disjoint_left]
      intro x hxS hxT
      rcases Finset.mem_map.mp hxS with ⟨y, _, rfl⟩
      have h1 := y.isLt
      have h2 := (Finset.mem_filter.mp hxT).2
      rw [val_finPrefixEmb] at h2
      omega
    have hLift : liftToBlock hiM S = E := by
      ext x
      simp only [liftToBlock, S, Finset.mem_union, Finset.mem_map, Finset.mem_filter,
        Finset.mem_univ, true_and, upperTail]
      constructor
      · rintro (⟨y, hyE, rfl⟩ | hxGe)
        · exact hyE
        · exact hTail x hxGe
      · intro hxE
        rcases lt_trichotomy x.val (M - 1 - i) with hlt | heq | hgt
        · let y₀ : Fin (M - 1 - i) := ⟨x.val, hlt⟩
          have hy₀x : finPrefixEmb (by omega : M - 1 - i ≤ M) y₀ = x := Fin.ext rfl
          exact Or.inl ⟨y₀, by rwa [hy₀x], hy₀x⟩
        · exact False.elim (hOmit x heq hxE)
        · exact Or.inr (by omega)
    have hScard : S.card = u - i := by
      have hEqCard : (liftToBlock hiM S).card = E.card := congrArg Finset.card hLift
      rw [liftToBlock, Finset.card_union_of_disjoint hDisj, Finset.card_map,
        card_upperTail (by omega), hEcard] at hEqCard
      omega
    exact ⟨S, hScard, hLift⟩

private lemma card_colexBlock {M u i : ℕ} (hiM : i < M) (hiu : i ≤ u) :
    (colexBlock M u i).card = (M - 1 - i).choose (u - i) := by
  rw [← image_liftToBlock_powersetCard hiM hiu,
    Finset.card_image_of_injective _ (liftToBlock_injective hiM),
    Finset.card_powersetCard, Finset.card_fin]

private lemma sum_choose_pred_sub_eq {M s d : ℕ} (hsM : s ≤ M) :
    ∑ i ∈ Finset.range s, (M - 1 - i).choose d = M.choose (d + 1) - (M - s).choose (d + 1) := by
  have hFlip := Finset.sum_range_reflect (fun j ↦ (M - s + j).choose d) s
  have hCongr : ∑ i ∈ Finset.range s, (M - 1 - i).choose d =
      ∑ j ∈ Finset.range s, (M - s + j).choose d := by
    rw [← hFlip]
    apply Finset.sum_congr rfl
    intro i hi
    have his : i < s := Finset.mem_range.mp hi
    congr 1
    omega
  rw [hCongr]
  have hTel := choose_add_sub_choose_eq_sum (m := M - s) (r := d + 1) (Nat.succ_pos d) s
  have hAdd : M - s + s = M := Nat.sub_add_cancel hsM
  simpa [hAdd] using hTel.symm

/-- Colex iterated-upper-shadow slope inequality on `Fin M` ($M = (s + 1)r - 1$) for
$3 \le r$, $1 \le s$, and $1 \le a \le r - 2$:
$$\left(\binom{M}{r - 1} - \binom{M - s}{r - 1}\right) |F|
  \le \left(\binom{M}{a} - \binom{M - s}{a}\right) |\partial^{+(r - 1 - a)} F|.$$ -/
theorem colex_upShadow_slope_le {r s a M : ℕ} (hr : 3 ≤ r) (hs : 1 ≤ s)
    (ha1 : 1 ≤ a) (har : a ≤ r - 2) (hM : M = (s + 1) * r - 1)
    {F : Finset (Finset (Fin M))} (hUnif : IsUniform F a)
    (hFcard : F.card ≤ M.choose a - (M - s).choose a) :
    (M.choose (r - 1) - (M - s).choose (r - 1)) * F.card ≤
      (M.choose a - (M - s).choose a) * ((Finset.upShadow)^[r - 1 - a] F).card := by
  classical
  let k := r - 1 - a
  let u := M - a
  have hsM : s < M := by
    have : 3 * s ≤ s * r := by
      calc
        3 * s = s * 3 := Nat.mul_comm 3 s
        _ ≤ s * r := Nat.mul_le_mul_left s hr
    have hMul : (s + 1) * r = s * r + r := Nat.succ_mul s r
    omega
  have haM : a ≤ M := by
    have hMul : (s + 1) * r = s * r + r := Nat.succ_mul s r
    have hsr : r ≤ s * r := Nat.le_mul_of_pos_left r hs
    omega
  have hSizedCompl : (F.compls : Set (Finset (Fin M))).Sized u := by
    have hFSize : (F : Set (Finset (Fin M))).Sized a := fun A hA ↦ hUnif A hA
    simpa [u] using hFSize.compls
  have hCardComplLe : F.card ≤ M.choose u := by
    have hSymm : M.choose a = M.choose u := (Nat.choose_symm haM).symm
    omega
  rcases exists_isInitSeg_card_eq M u F.card hCardComplLe with ⟨𝒞, hInit, h𝒞card⟩
  have hKK : ((Finset.shadow)^[k] 𝒞).card ≤ ((Finset.upShadow)^[k] F).card := by
    have hIter := Finset.iterated_kk (k := k) hSizedCompl
      (by rw [Finset.card_compls, h𝒞card]) hInit
    rwa [shadow_iterate_compls, Finset.card_compls] at hIter
  let 𝒟 := (Finset.shadow)^[k] 𝒞
  have hDisjBlocksU : ((Finset.range s : Finset ℕ) : Set ℕ).PairwiseDisjoint (colexBlock M u) := by
    intro i₁ hi₁ i₂ hi₂ hne
    have h1 : i₁ < s := Finset.mem_range.mp hi₁
    have h2 : i₂ < s := Finset.mem_range.mp hi₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact disjoint_colexBlock hlt (lt_trans h2 hsM)
    · exact (disjoint_colexBlock hgt (lt_trans h1 hsM)).symm
  have hDisjBlocksUK :
      ((Finset.range s : Finset ℕ) : Set ℕ).PairwiseDisjoint (colexBlock M (u - k)) := by
    intro i₁ hi₁ i₂ hi₂ hne
    have h1 : i₁ < s := Finset.mem_range.mp hi₁
    have h2 : i₂ < s := Finset.mem_range.mp hi₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact disjoint_colexBlock hlt (lt_trans h2 hsM)
    · exact (disjoint_colexBlock hgt (lt_trans h1 hsM)).symm
  let UBlocks := (Finset.range s).biUnion (colexBlock M u)
  have hUBlocksCard : UBlocks.card = M.choose a - (M - s).choose a := by
    rw [Finset.card_biUnion hDisjBlocksU]
    have hBlockCards : ∀ i ∈ Finset.range s,
        (colexBlock M u i).card = (M - 1 - i).choose (a - 1) := by
      intro i hi
      have his : i < s := Finset.mem_range.mp hi
      have hiM : i < M := lt_trans his hsM
      have hiu : i ≤ u := by
        have hsr : 3 * s ≤ s * r := by
          calc
            3 * s = s * 3 := Nat.mul_comm 3 s
            _ ≤ s * r := Nat.mul_le_mul_left s hr
        have hMul : (s + 1) * r = s * r + r := Nat.succ_mul s r
        dsimp [u]
        omega
      rw [card_colexBlock hiM hiu]
      apply Nat.choose_symm_of_eq_add
      dsimp [u]
      omega
    rw [Finset.sum_congr rfl hBlockCards, sum_choose_pred_sub_eq (le_of_lt hsM)]
    have haEq : a - 1 + 1 = a := by omega
    rw [haEq]
  have h𝒞SubUBlocks : 𝒞 ⊆ UBlocks := by
    intro E hE𝒞
    by_contra hENot
    have hENotEach : ∀ i < s, E ∉ colexBlock M u i := by
      intro i his hMem
      exact hENot (Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr his, hMem⟩)
    have hEP : E ∈ (Finset.univ : Finset (Fin M)).powersetCard u :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ E, hInit.1 hE𝒞⟩
    have hAllLt := toColex_lt_of_not_mem_colexBlocks (le_of_lt hsM) hEP hENotEach
    have hUBlocksSub𝒞 : UBlocks ⊆ 𝒞 := by
      intro E₁ hE₁
      rcases Finset.mem_biUnion.mp hE₁ with ⟨i, hi, hE₁i⟩
      have his : i < s := Finset.mem_range.mp hi
      have hE₁c : E₁.card = u :=
        (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hE₁i).1).2
      exact hInit.2 hE𝒞 ⟨hAllLt i his E₁ hE₁i, hE₁c⟩
    have hStrict : UBlocks.card < 𝒞.card :=
      Finset.card_lt_card ⟨hUBlocksSub𝒞, fun hSub ↦ hENot (hSub hE𝒞)⟩
    omega
  let w : ℕ → ℕ := fun i ↦ (M - 1 - i).choose (a - 1)
  let v : ℕ → ℕ := fun i ↦ (M - 1 - i).choose (r - 2)
  let t : ℕ → ℕ := fun i ↦ (𝒞 ∩ colexBlock M u i).card
  let b : ℕ → ℕ := fun i ↦ (𝒟 ∩ colexBlock M (u - k) i).card
  have hSumW : ∑ i ∈ Finset.range s, w i = M.choose a - (M - s).choose a := by
    have := sum_choose_pred_sub_eq (M := M) (s := s) (d := a - 1) (le_of_lt hsM)
    have haEq : a - 1 + 1 = a := by omega
    rwa [haEq] at this
  have hSumV : ∑ i ∈ Finset.range s, v i = M.choose (r - 1) - (M - s).choose (r - 1) := by
    have := sum_choose_pred_sub_eq (M := M) (s := s) (d := r - 2) (le_of_lt hsM)
    have hrEq : r - 2 + 1 = r - 1 := by omega
    rwa [hrEq] at this
  have hSumT : ∑ i ∈ Finset.range s, t i = F.card := by
    have hDisjInter : ((Finset.range s : Finset ℕ) : Set ℕ).PairwiseDisjoint
        (fun i ↦ 𝒞 ∩ colexBlock M u i) := by
      intro i₁ hi₁ i₂ hi₂ hne
      exact (hDisjBlocksU hi₁ hi₂ hne).mono Finset.inter_subset_right Finset.inter_subset_right
    have hUnion : (Finset.range s).biUnion (fun i ↦ 𝒞 ∩ colexBlock M u i) = 𝒞 := by
      ext E
      simp only [Finset.mem_biUnion, Finset.mem_inter]
      constructor
      · rintro ⟨_, _, hE𝒞, _⟩
        exact hE𝒞
      · intro hE𝒞
        rcases Finset.mem_biUnion.mp (h𝒞SubUBlocks hE𝒞) with ⟨i, hi, hEi⟩
        exact ⟨i, hi, hE𝒞, hEi⟩
    rw [← Finset.card_biUnion hDisjInter, hUnion, h𝒞card]
  have hSumBLe : ∑ i ∈ Finset.range s, b i ≤ 𝒟.card := by
    have hDisjInter : ((Finset.range s : Finset ℕ) : Set ℕ).PairwiseDisjoint
        (fun i ↦ 𝒟 ∩ colexBlock M (u - k) i) := by
      intro i₁ hi₁ i₂ hi₂ hne
      exact (hDisjBlocksUK hi₁ hi₂ hne).mono Finset.inter_subset_right Finset.inter_subset_right
    have hSub : (Finset.range s).biUnion (fun i ↦ 𝒟 ∩ colexBlock M (u - k) i) ⊆ 𝒟 := by
      intro E hE
      rcases Finset.mem_biUnion.mp hE with ⟨_, _, hED⟩
      exact (Finset.mem_inter.mp hED).1
    rw [← Finset.card_biUnion hDisjInter]
    exact Finset.card_le_card hSub
  have hArith : ∀ i < s, r ≤ M - 1 - i := by
    intro i his
    have hsr : 3 * s ≤ s * r := by
      calc
        3 * s = s * 3 := Nat.mul_comm 3 s
        _ ≤ s * r := Nat.mul_le_mul_left s hr
    have hMul : (s + 1) * r = s * r + r := Nat.succ_mul s r
    omega
  have hwPos : ∀ i < s, 0 < w i := by
    intro i his
    have hrm := hArith i his
    exact Nat.choose_pos (by omega)
  have htLe : ∀ i < s, t i ≤ w i := by
    intro i his
    have hrm := hArith i his
    have hiM : i < M := lt_trans his hsM
    have hiu : i ≤ u := by dsimp [u]; omega
    calc
      t i ≤ (colexBlock M u i).card := Finset.card_le_card Finset.inter_subset_right
      _ = (M - 1 - i).choose (u - i) := card_colexBlock hiM hiu
      _ = w i := Nat.choose_symm_of_eq_add (by dsimp [u]; omega)
  have hPref : ∀ i j, i < j → j < s → 0 < t j → t i = w i := by
    intro i j hij hjs htjPos
    rcases Finset.card_pos.mp htjPos with ⟨E₂, hE₂⟩
    rcases Finset.mem_inter.mp hE₂ with ⟨hE₂𝒞, hE₂Block⟩
    have hSubBlock : colexBlock M u i ⊆ 𝒞 := by
      intro E₁ hE₁Block
      have hlt := toColex_lt_of_colexBlock hij (lt_trans hjs hsM) hE₁Block hE₂Block
      have hE₁c : E₁.card = u :=
        (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hE₁Block).1).2
      exact hInit.2 hE₂𝒞 ⟨hlt, hE₁c⟩
    have hInterEq : 𝒞 ∩ colexBlock M u i = colexBlock M u i :=
      Finset.inter_eq_right.mpr hSubBlock
    have hrm := hArith i (lt_trans hij hjs)
    have hiM : i < M := lt_trans (lt_trans hij hjs) hsM
    have hiu : i ≤ u := by dsimp [u]; omega
    dsimp [t, w]
    rw [hInterEq, card_colexBlock hiM hiu]
    exact Nat.choose_symm_of_eq_add (by dsimp [u]; omega)
  have hLYM : ∀ i < s, v i * t i ≤ w i * b i := by
    intro i his
    have hrm := hArith i his
    have hiM : i < M := lt_trans his hsM
    have hiu : i ≤ u := by dsimp [u]; omega
    have hkui : k ≤ u - i := by dsimp [k, u]; omega
    have huim : u - i ≤ M - 1 - i := by dsimp [u]; omega
    let 𝒜_i : Finset (Finset (Fin (M - 1 - i))) :=
      ((Finset.univ : Finset (Fin (M - 1 - i))).powersetCard (u - i)).filter
        (fun S ↦ liftToBlock hiM S ∈ 𝒞)
    have h𝒜Sized : (𝒜_i : Set (Finset (Fin (M - 1 - i)))).Sized (u - i) :=
      fun S hS ↦ (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
    have h𝒜Image : 𝒜_i.image (liftToBlock hiM) = 𝒞 ∩ colexBlock M u i := by
      ext E
      simp only [𝒜_i, Finset.mem_image, Finset.mem_filter, Finset.mem_inter]
      constructor
      · rintro ⟨S, ⟨hSP, hS𝒞⟩, rfl⟩
        refine ⟨hS𝒞, ?_⟩
        rw [← image_liftToBlock_powersetCard hiM hiu]
        exact Finset.mem_image_of_mem _ hSP
      · rintro ⟨hE𝒞, hEBlock⟩
        rw [← image_liftToBlock_powersetCard hiM hiu] at hEBlock
        rcases Finset.mem_image.mp hEBlock with ⟨S, hSP, rfl⟩
        exact ⟨S, ⟨hSP, hE𝒞⟩, rfl⟩
    have h𝒜card : 𝒜_i.card = t i := by
      dsimp [t]
      rw [← h𝒜Image, Finset.card_image_of_injective _ (liftToBlock_injective hiM)]
    have hShadowImageSub :
        ((Finset.shadow)^[k] 𝒜_i).image (liftToBlock hiM) ⊆ 𝒟 ∩ colexBlock M (u - k) i := by
      intro E hE
      rcases Finset.mem_image.mp hE with ⟨T, hTShadow, rfl⟩
      rcases Finset.mem_shadow_iterate_iff_exists_sdiff.mp hTShadow with ⟨S, hS𝒜, hTS, hDiffCard⟩
      have hS𝒞 : liftToBlock hiM S ∈ 𝒞 := (Finset.mem_filter.mp hS𝒜).2
      have hSc : S.card = u - i := h𝒜Sized hS𝒜
      have hTc : T.card = u - k - i := by
        have hAdd := Finset.card_sdiff_add_card_eq_card hTS
        omega
      have hLiftSub : liftToBlock hiM T ⊆ liftToBlock hiM S := by
        intro x hx
        rcases Finset.mem_union.mp hx with hxT | hxTail
        · exact Finset.mem_union_left _ (Finset.map_subset_map.mpr hTS hxT)
        · exact Finset.mem_union_right _ hxTail
      have hLiftDiff : liftToBlock hiM S \ liftToBlock hiM T =
          (S \ T).map (finPrefixEmb (by omega : M - 1 - i ≤ M)) := by
        ext x
        simp only [liftToBlock, Finset.mem_sdiff, Finset.mem_union, Finset.mem_map, upperTail,
          Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨y, hyS, rfl⟩ | hxTail, hNot⟩
          · refine ⟨y, ⟨hyS, ?_⟩, rfl⟩
            intro hyT
            exact hNot (Or.inl ⟨y, hyT, rfl⟩)
          · exact False.elim (hNot (Or.inr hxTail))
        · rintro ⟨y, ⟨hyS, hyNotT⟩, rfl⟩
          refine ⟨Or.inl ⟨y, hyS, rfl⟩, ?_⟩
          rintro (⟨y', hy'T, hy'Eq⟩ | hyGe)
          · have hyeq : y' = y := (finPrefixEmb (by omega : M - 1 - i ≤ M)).injective hy'Eq
            exact hyNotT (hyeq ▸ hy'T)
          · rw [val_finPrefixEmb] at hyGe
            have := y.isLt
            omega
      have hMem𝒟 : liftToBlock hiM T ∈ 𝒟 := by
        refine Finset.mem_shadow_iterate_iff_exists_sdiff.mpr
          ⟨liftToBlock hiM S, hS𝒞, hLiftSub, ?_⟩
        rw [hLiftDiff, Finset.card_map, hDiffCard]
      have hMemBlock : liftToBlock hiM T ∈ colexBlock M (u - k) i := by
        rw [← image_liftToBlock_powersetCard hiM (by omega : i ≤ u - k)]
        exact Finset.mem_image_of_mem _ (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hTc⟩)
      exact Finset.mem_inter.mpr ⟨hMem𝒟, hMemBlock⟩
    have hShadowCardLe : ((Finset.shadow)^[k] 𝒜_i).card ≤ b i := by
      calc
        ((Finset.shadow)^[k] 𝒜_i).card
          = (((Finset.shadow)^[k] 𝒜_i).image (liftToBlock hiM)).card :=
            (Finset.card_image_of_injective _ (liftToBlock_injective hiM)).symm
        _ ≤ b i := Finset.card_le_card hShadowImageSub
    have hIterLYM := choose_mul_card_le_choose_mul_shadow_iterate k (u - i) hkui huim h𝒜Sized
    have hSymmV : (M - 1 - i).choose (u - i - k) = v i :=
      Nat.choose_symm_of_eq_add (by dsimp [u, k]; omega)
    have hSymmW : (M - 1 - i).choose (u - i) = w i :=
      Nat.choose_symm_of_eq_add (by dsimp [u]; omega)
    rw [hSymmV, hSymmW, h𝒜card] at hIterLYM
    exact hIterLYM.trans (Nat.mul_le_mul_left (w i) hShadowCardLe)
  have hSlope : ∀ i j, i ≤ j → j < s → v j * w i ≤ v i * w j := by
    intro i j hij hjs
    have hrm := hArith j hjs
    exact choose_mul_choose_le_of_le (by omega : M - 1 - j ≤ M - 1 - i)
      (by omega : a - 1 ≤ r - 2) (by omega : r - 2 ≤ M - 1 - j)
  have hConcave := piecewise_linear_concave_sum s w v t b hwPos htLe hPref hLYM hSlope
  rw [hSumV, hSumT, hSumW] at hConcave
  calc
    (M.choose (r - 1) - (M - s).choose (r - 1)) * F.card
      ≤ (M.choose a - (M - s).choose a) * ∑ i ∈ Finset.range s, b i := hConcave
    _ ≤ (M.choose a - (M - s).choose a) * 𝒟.card := Nat.mul_le_mul_left _ hSumBLe
    _ ≤ (M.choose a - (M - s).choose a) * ((Finset.upShadow)^[r - 1 - a] F).card :=
        Nat.mul_le_mul_left _ hKK

/-- Refined Colex Shadow Reduction Theorem: `ALBound a r s M` follows from EMC at uniformity `a`
and the `(r - 1)` cross-layer bound in the regime `(complFamily r G).card < (M - s).choose r`. -/
theorem alBound_of_codim_one_lt {r s a M : ℕ} (hr : 3 ≤ r) (hs : 1 ≤ s)
    (ha1 : 1 ≤ a) (har : a ≤ r - 1) (hM : M = (s + 1) * r - 1)
    (hEMC : ∀ F' : Finset (Finset (Fin M)), IsUniform F' a → ¬ HasMatching F' (s + 1) →
      F'.card ≤ max (((s + 1) * a - 1).choose a) (M.choose a - (M - s).choose a))
    (hCodim : ∀ H G : Finset (Finset (Fin M)), IsALPair (r - 1) r s M H G →
      (complFamily r G).card < (M - s).choose r →
      (M - s).choose r * H.card ≤
        (M.choose (r - 1) - (M - s).choose (r - 1)) * (complFamily r G).card) :
    ALBound a r s M := by
  intro F G hFG
  have hFcard := hFG.card_left_le_star_of_emc (by omega) hs ha1 har hM hEMC
  rcases le_or_gt ((M - s).choose r) (complFamily r G).card with hComplGe | hComplLt
  · exact alBound_of_compl_ge hComplGe hFcard
  · rcases eq_or_lt_of_le har with rfl | haLt
    · exact hCodim F G hFG hComplLt
    · let H := (Finset.upShadow)^[r - 1 - a] F
      have hAL_H := hCodim H G (hFG.upShadow_iterate har) hComplLt
      have hSlope := colex_upShadow_slope_le hr hs ha1 (by omega : a ≤ r - 2) hM hFG.unifF hFcard
      have hStarPos : 0 < M.choose (r - 1) - (M - s).choose (r - 1) := by
        have hsM : s < M := by
          have : 3 * s ≤ s * r := by
            calc
              3 * s = s * 3 := Nat.mul_comm 3 s
              _ ≤ s * r := Nat.mul_le_mul_left s hr
          have hMul : (s + 1) * r = s * r + r := Nat.succ_mul s r
          omega
        have hTel := choose_add_sub_choose_eq_sum (m := M - s) (r := r - 1) (by omega) s
        have hAdd : M - s + s = M := Nat.sub_add_cancel (le_of_lt hsM)
        rw [hAdd] at hTel
        rw [hTel]
        have h0Mem : 0 ∈ Finset.range s := Finset.mem_range.mpr hs
        have h0Pos : 0 < (M - s + 0).choose (r - 1 - 1) := by
          apply Nat.choose_pos
          have : 3 * s ≤ s * r := by
            calc
              3 * s = s * 3 := Nat.mul_comm 3 s
              _ ≤ s * r := Nat.mul_le_mul_left s hr
          have hMul : (s + 1) * r = s * r + r := Nat.succ_mul s r
          omega
        exact lt_of_lt_of_le h0Pos
          (Finset.single_le_sum (f := fun j ↦ (M - s + j).choose (r - 1 - 1))
            (fun _ _ ↦ Nat.zero_le _) h0Mem)
      apply Nat.le_of_mul_le_mul_right _ hStarPos
      calc
        ((M - s).choose r * F.card) * (M.choose (r - 1) - (M - s).choose (r - 1))
          = (M - s).choose r * ((M.choose (r - 1) - (M - s).choose (r - 1)) * F.card) := by ring
        _ ≤ (M - s).choose r * ((M.choose a - (M - s).choose a) * H.card) :=
            Nat.mul_le_mul_left _ hSlope
        _ = (M.choose a - (M - s).choose a) * ((M - s).choose r * H.card) := by ring
        _ ≤ (M.choose a - (M - s).choose a) *
              ((M.choose (r - 1) - (M - s).choose (r - 1)) * (complFamily r G).card) :=
            Nat.mul_le_mul_left _ hAL_H
        _ = ((M.choose a - (M - s).choose a) * (complFamily r G).card) *
              (M.choose (r - 1) - (M - s).choose (r - 1)) := by ring

/-- Colex Shadow Reduction Theorem `(△)`: for $3 \le r$, $1 \le s$, $1 \le a \le r - 1$, and
$M = (s + 1)r - 1$, assuming EMC holds at uniformity $a$ and `ALBound (r - 1) r s M` holds,
`ALBound a r s M` holds. -/
theorem alBound_of_codim_one {r s a M : ℕ} (hr : 3 ≤ r) (hs : 1 ≤ s)
    (ha1 : 1 ≤ a) (har : a ≤ r - 1) (hM : M = (s + 1) * r - 1)
    (hEMC : ∀ F' : Finset (Finset (Fin M)), IsUniform F' a → ¬ HasMatching F' (s + 1) →
      F'.card ≤ max (((s + 1) * a - 1).choose a) (M.choose a - (M - s).choose a))
    (hCodim : ALBound (r - 1) r s M) :
    ALBound a r s M :=
  alBound_of_codim_one_lt hr hs ha1 har hM hEMC (fun H G hHG _ ↦ hCodim H G hHG)

end Erdos1020
