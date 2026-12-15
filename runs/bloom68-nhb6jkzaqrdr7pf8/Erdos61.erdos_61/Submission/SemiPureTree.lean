import Submission.Blockade

/-!
# Semi-Pure Blockparty and Monotone Capacity Trees

This file formalizes:
1. One-step capacity peeling (`kappaSet_peel_step`).
2. Order-preserving sub-blockade extraction via the division-free pigeonhole bound
   `A.card ≤ S.card * W + D * W'`.
3. Super-block grouping of a blockade of length `d * m` into `d` contiguous super-blocks.
4. `SEMI-PURE-BLOCKPARTY`: full binary `2^s` capacity amplification from `d`-blockade
   semi-pure pair extraction.
-/

set_option linter.style.openClassical false
set_option linter.unusedSectionVars false

open Classical
open Finset
open SimpleGraph

namespace Erdos61

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Local one-step capacity peeling: if `P ⊆ R` and `R' ⊆ R` form a semi-pure pair `(P, R')`,
then `kappaSet G P + kappaSet G R' ≤ kappaSet G R`. -/
theorem kappaSet_peel_step {G : SimpleGraph V} {R P R' : Finset V}
    (hPR : P ⊆ R) (hR'R : R' ⊆ R) (hsp : IsSemiPure G P R') :
    kappaSet G P + kappaSet G R' ≤ kappaSet G R :=
  (kappaSet_add_le_of_isSemiPure hsp).trans (kappaSet_mono (Finset.union_subset hPR hR'R))

/-- Local binary capacity branching: if `P ⊆ R` and `Q ⊆ R` form a semi-pure pair `(P, Q)`,
and `P' ⊆ P`, `Q' ⊆ Q`, then `kappaSet G P' + kappaSet G Q' ≤ kappaSet G R`. -/
theorem kappaSet_branch_step {G : SimpleGraph V} {R P Q P' Q' : Finset V}
    (hPR : P ⊆ R) (hQR : Q ⊆ R) (hP' : P' ⊆ P) (hQ' : Q' ⊆ Q)
    (hsp : IsSemiPure G P Q) :
    kappaSet G P' + kappaSet G Q' ≤ kappaSet G R :=
  (kappaSet_add_le_of_isSemiPure_subsets hsp hP' hQ').trans
    (kappaSet_mono (Finset.union_subset hPR hQR))

/-- Division-free pigeonhole bound on the number of blocks `B i` (`i : Fin D`) where
`W' ≤ (A ∩ B i).card`: if `A ⊆ ⋃ i, B i` and `(B i).card ≤ W` for all `i`, then
`A.card ≤ (Finset.univ.filter (fun i : Fin D => W' ≤ (A ∩ B i).card)).card * W + D * W'`. -/
theorem card_le_heavy_blocks_mul_add {D W : ℕ} (W' : ℕ) {B : Fin D → Finset V} {A : Finset V}
    (hAB : A ⊆ Finset.univ.biUnion B)
    (hBW : ∀ i : Fin D, (B i).card ≤ W) :
    A.card ≤
      (Finset.univ.filter (fun i : Fin D => W' ≤ (A ∩ B i).card)).card * W + D * W' := by
  have hcov : A ⊆ Finset.univ.biUnion (fun i : Fin D => A ∩ B i) := by
    intro v hv
    obtain ⟨i, _, hvi⟩ := Finset.mem_biUnion.mp (hAB hv)
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_inter.mpr ⟨hv, hvi⟩⟩
  have hpt : ∀ i : Fin D,
      (A ∩ B i).card ≤ (if W' ≤ (A ∩ B i).card then W else 0) + W' := by
    intro i
    split_ifs with h
    · have hle : (A ∩ B i).card ≤ W :=
        (Finset.card_le_card Finset.inter_subset_right).trans (hBW i)
      omega
    · omega
  calc
    A.card
      ≤ (Finset.univ.biUnion (fun i : Fin D => A ∩ B i)).card := Finset.card_le_card hcov
    _ ≤ ∑ i : Fin D, (A ∩ B i).card := Finset.card_biUnion_le
    _ ≤ ∑ i : Fin D, ((if W' ≤ (A ∩ B i).card then W else 0) + W') :=
        Finset.sum_le_sum (fun i _ => hpt i)
    _ = (∑ i : Fin D, if W' ≤ (A ∩ B i).card then W else 0) + ∑ _i : Fin D, W' :=
        Finset.sum_add_distrib
    _ = (Finset.univ.filter (fun i : Fin D => W' ≤ (A ∩ B i).card)).card * W + D * W' := by
        simp [Finset.sum_ite, Finset.sum_const, smul_eq_mul]

/-- Order-preserving sub-blockade extraction:
If `B : Fin D → Finset V` is a blockade in `Ustar` with `(B i).card ≤ W` for all `i`,
`A ⊆ ⋃ i, B i`, `1 ≤ W`, and `(D' - 1) * W + D * W' < A.card`, then there is a strictly
monotone map `e : Fin D' → Fin D` such that `B' j := A ∩ B (e j)` is a `D'`-blockade
of width `W'` contained in `A`, and if `B` is `σ`-rainbow-free (for a constant-sign or
order-invariant pattern), so is `B'`. -/
theorem exists_subblockade_inter_of_card_gt {D D' W W' : ℕ} {Ustar : Finset V}
    {B : Fin D → Finset V} {A : Finset V}
    (hBU : ∀ i : Fin D, B i ⊆ Ustar)
    (hBdisj : ∀ i j : Fin D, i ≠ j → Disjoint (B i) (B j))
    (hBW : ∀ i : Fin D, (B i).card ≤ W)
    (hAB : A ⊆ Finset.univ.biUnion B)
    (hcard : D' * W + D * W' ≤ A.card + (W - 1)) (hWpos : 1 ≤ W) :
    ∃ e : Fin D' ↪o Fin D,
      IsBlockade Ustar (fun j : Fin D' => A ∩ B (e j)) W' ∧
      Finset.univ.biUnion (fun j : Fin D' => A ∩ B (e j)) ⊆ A := by
  set S := Finset.univ.filter (fun i : Fin D => W' ≤ (A ∩ B i).card)
  have hle : A.card ≤ S.card * W + D * W' := card_le_heavy_blocks_mul_add W' hAB hBW
  have hScard : D' ≤ S.card := by
    by_contra hlt
    have hle' : S.card + 1 ≤ D' := by omega
    have hmul : (S.card + 1) * W ≤ D' * W := Nat.mul_le_mul_right W hle'
    have hexp : (S.card + 1) * W = S.card * W + W := by ring
    omega
  obtain ⟨S', hS'S, hS'card⟩ := Finset.exists_subset_card_eq hScard
  let e : Fin D' ↪o Fin D := S'.orderEmbOfFin hS'card
  refine ⟨e, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro j
    exact Finset.inter_subset_right.trans (hBU (e j))
  · intro j₁ j₂ hj
    exact (hBdisj (e j₁) (e j₂) (e.injective.ne hj)).mono
      Finset.inter_subset_right Finset.inter_subset_right
  · intro j
    have hmem : e j ∈ S := hS'S (S'.orderEmbOfFin_mem hS'card j)
    exact (Finset.mem_filter.mp hmem).2
  · intro v hv
    obtain ⟨j, _, hvj⟩ := Finset.mem_biUnion.mp hv
    exact (Finset.mem_inter.mp hvj).1

/-- Any blockade `B : Fin D → Finset V` of width `W` can be trimmed to a blockade `B' : Fin D → Finset V`
with `B' i ⊆ B i` and `(B' i).card = W` for all `i : Fin D`. -/
lemma exists_exact_blockade {D W : ℕ} {Ustar : Finset V} {B : Fin D → Finset V}
    (hB : IsBlockade Ustar B W) :
    ∃ B' : Fin D → Finset V,
      (∀ i : Fin D, B' i ⊆ B i) ∧
      IsBlockade Ustar B' W ∧
      (∀ i : Fin D, (B' i).card = W) := by
  have hex : ∀ i : Fin D, ∃ s ⊆ B i, s.card = W :=
    fun i => Finset.exists_subset_card_eq (hB.2.2 i)
  choose B' hB'sub hB'card using hex
  refine ⟨B', hB'sub, ⟨?_, ?_, ?_⟩, hB'card⟩
  · intro i
    exact (hB'sub i).trans (hB.1 i)
  · intro i j hij
    exact (hB.2.1 i j hij).mono (hB'sub i) (hB'sub j)
  · intro i
    exact (hB'card i).ge

lemma mul_add_lt_mul {d m : ℕ} (h : Fin d) (q : Fin m) :
    h.val * m + q.val < d * m := by
  have h1 : (h.val + 1) * m ≤ d * m := Nat.mul_le_mul_right m h.isLt
  have h2 : (h.val + 1) * m = h.val * m + m := by ring
  have hq : q.val < m := q.isLt
  omega

lemma mul_add_inj {d m : ℕ} {h₁ h₂ : Fin d} {q₁ q₂ : Fin m}
    (heq : h₁.val * m + q₁.val = h₂.val * m + q₂.val) :
    h₁ = h₂ ∧ q₁ = q₂ := by
  have hq₁ : q₁.val < m := q₁.isLt
  have hq₂ : q₂.val < m := q₂.isLt
  have hh : h₁.val = h₂.val := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : (h₁.val + 1) * m ≤ h₂.val * m := Nat.mul_le_mul_right m hlt
      have hexp : (h₁.val + 1) * m = h₁.val * m + m := by ring
      omega
    · have hle : (h₂.val + 1) * m ≤ h₁.val * m := Nat.mul_le_mul_right m hgt
      have hexp : (h₂.val + 1) * m = h₂.val * m + m := by ring
      omega
  have hq : q₁.val = q₂.val := by
    rw [hh] at heq
    omega
  exact ⟨Fin.ext hh, Fin.ext hq⟩

/-- Grouping a `(d * m)`-blockade `B` into `d` contiguous super-blocks of `m` blocks each. -/
def superBlock {d m : ℕ} (B : Fin (d * m) → Finset V) (h : Fin d) : Finset V :=
  Finset.univ.biUnion (fun q : Fin m => B ⟨h.val * m + q.val, mul_add_lt_mul h q⟩)

lemma superBlock_subset_biUnion {d m : ℕ} (B : Fin (d * m) → Finset V) :
    Finset.univ.biUnion (superBlock B) ⊆ Finset.univ.biUnion B := by
  intro v hv
  obtain ⟨h, _, hvh⟩ := Finset.mem_biUnion.mp hv
  obtain ⟨q, _, hvq⟩ := Finset.mem_biUnion.mp hvh
  exact Finset.mem_biUnion.mpr ⟨⟨h.val * m + q.val, mul_add_lt_mul h q⟩, Finset.mem_univ _, hvq⟩

theorem isBlockade_superBlock {d m W : ℕ} {Ustar : Finset V} {B : Fin (d * m) → Finset V}
    (hB : IsBlockade Ustar B W) :
    IsBlockade Ustar (superBlock B) (m * W) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h v hv
    obtain ⟨q, _, hvq⟩ := Finset.mem_biUnion.mp hv
    exact hB.1 _ hvq
  · intro h₁ h₂ hh
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    obtain ⟨q₁, _, hvq₁⟩ := Finset.mem_biUnion.mp hv₁
    obtain ⟨q₂, _, hvq₂⟩ := Finset.mem_biUnion.mp hv₂
    have hne : (⟨h₁.val * m + q₁.val, mul_add_lt_mul h₁ q₁⟩ : Fin (d * m)) ≠
        ⟨h₂.val * m + q₂.val, mul_add_lt_mul h₂ q₂⟩ := by
      intro heq
      have hinj := mul_add_inj (Fin.ext_iff.mp heq)
      exact hh hinj.1
    exact Finset.disjoint_left.mp (hB.2.1 _ _ hne) hvq₁ hvq₂
  · intro h
    unfold superBlock
    have hdisj : ((Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint
        (fun q : Fin m => B ⟨h.val * m + q.val, mul_add_lt_mul h q⟩) := by
      intro q₁ _ q₂ _ hq
      have hne : (⟨h.val * m + q₁.val, mul_add_lt_mul h q₁⟩ : Fin (d * m)) ≠
          ⟨h.val * m + q₂.val, mul_add_lt_mul h q₂⟩ := by
        intro heq
        exact hq (mul_add_inj (Fin.ext_iff.mp heq)).2
      exact hB.2.1 _ _ hne
    rw [Finset.card_biUnion hdisj]
    calc
      m * W = ∑ _q : Fin m, W := by simp [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ q : Fin m, (B ⟨h.val * m + q.val, mul_add_lt_mul h q⟩).card :=
        Finset.sum_le_sum (fun q _ => hB.2.2 _)

/-- Blockade length sequence `blockpartyLen d F s = d * (2 * d * F) ^ s`. -/
def blockpartyLen (d F : ℕ) : ℕ → ℕ
  | 0 => d
  | s + 1 => d * (2 * F * blockpartyLen d F s)

/-- Blockade width sequence `blockpartyWidth d F w s = F * (2 * d * F) ^ s * w`. -/
def blockpartyWidth (d F w : ℕ) : ℕ → ℕ
  | 0 => F * w
  | s + 1 => 2 * d * F * blockpartyWidth d F w s

lemma blockpartyLen_pos {d F : ℕ} (hd : 1 ≤ d) (hF : 1 ≤ F) : ∀ s : ℕ, 1 ≤ blockpartyLen d F s
  | 0 => hd
  | s + 1 => by
    unfold blockpartyLen
    have hs := blockpartyLen_pos hd hF s
    exact Nat.mul_pos hd (Nat.mul_pos (Nat.mul_pos (by omega) hF) hs)

lemma blockpartyWidth_pos {d F w : ℕ} (hd : 1 ≤ d) (hF : 1 ≤ F) (hw : 1 ≤ w) :
    ∀ s : ℕ, 1 ≤ blockpartyWidth d F w s
  | 0 => Nat.mul_pos hF hw
  | s + 1 => by
    unfold blockpartyWidth
    have hs := blockpartyWidth_pos hd hF hw s
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hd) hF) hs

/-- Full Binary `2^(s+1)` Capacity Amplification (`SEMI-PURE-BLOCKPARTY`):
Suppose `Q_free` is a hereditary monotone-sub-blockade-invariant property on blockades
(such as having no rainbow subcopy of a pattern `σ`), such that every `Q_free` blockade of
length `d` and width `F * w'` contains a semi-pure pair `(A₁, A₂)` of width `w'`.
Then for every `s : ℕ` and every `Q_free` blockade `B` of length `blockpartyLen d F s`
and width `blockpartyWidth d F w s` (with `1 ≤ w`), if every subset `X ⊆ Ustar` of size
`w ≤ X.card` has `c ≤ kappaSet G X`, then `2 ^ (s + 1) * c ≤ kappaSet G (⋃ i, B i)`. -/
theorem semiPure_blockparty {d F : ℕ} (hd : 1 ≤ d) (hF : 1 ≤ F) {G : SimpleGraph V}
    {Ustar : Finset V}
    (Q_free : ∀ {D : ℕ}, (Fin D → Finset V) → Prop)
    (hQ_mono : ∀ {D : ℕ} {B B' : Fin D → Finset V},
      (∀ i : Fin D, B' i ⊆ B i) → Q_free B → Q_free B')
    (hQ_emb : ∀ {D D' : ℕ} {B : Fin D → Finset V} (e : Fin D' ↪o Fin D),
      Q_free B → Q_free (fun j : Fin D' => B (e j)))
    (hQ_super : ∀ {m : ℕ} {B : Fin (d * m) → Finset V},
      Q_free B → Q_free (superBlock B))
    (hsp_base : ∀ {B : Fin d → Finset V} {w' : ℕ},
      IsBlockade Ustar B (F * w') → Q_free B →
      ∃ A₁ A₂ : Finset V,
        A₁ ⊆ Finset.univ.biUnion B ∧ A₂ ⊆ Finset.univ.biUnion B ∧
        w' ≤ A₁.card ∧ w' ≤ A₂.card ∧ IsSemiPure G A₁ A₂) :
    ∀ (s : ℕ) {w c : ℕ},
      1 ≤ w →
      (∀ X ⊆ Ustar, w ≤ X.card → c ≤ kappaSet G X) →
      ∀ {B : Fin (blockpartyLen d F s) → Finset V},
      IsBlockade Ustar B (blockpartyWidth d F w s) →
      Q_free B →
      2 ^ (s + 1) * c ≤ kappaSet G (Finset.univ.biUnion B)
  | 0, _, c, _, hcrit, B, hB, hQB => by
    obtain ⟨A₁, A₂, hA₁B, hA₂B, hA₁card, hA₂card, hsp⟩ := hsp_base hB hQB
    have hBU : Finset.univ.biUnion B ⊆ Ustar := by
      intro v hv
      obtain ⟨i, _, hvi⟩ := Finset.mem_biUnion.mp hv
      exact hB.1 i hvi
    have hc₁ : c ≤ kappaSet G A₁ := hcrit A₁ (hA₁B.trans hBU) hA₁card
    have hc₂ : c ≤ kappaSet G A₂ := hcrit A₂ (hA₂B.trans hBU) hA₂card
    have hadd : kappaSet G A₁ + kappaSet G A₂ ≤ kappaSet G (Finset.univ.biUnion B) :=
      kappaSet_peel_step hA₁B hA₂B hsp
    have hpow : 2 ^ (0 + 1) * c = c + c := by ring
    omega
  | s + 1, w, c, hw, hcrit, B, hB, hQB => by
    let D' := blockpartyLen d F s
    let m := 2 * F * D'
    let W := blockpartyWidth d F w (s + 1)
    let W' := blockpartyWidth d F w s
    have hWpos : 1 ≤ W := blockpartyWidth_pos hd hF hw (s + 1)
    obtain ⟨B_ex, hB_ex_sub, hB_ex_blk, hB_ex_card⟩ := exists_exact_blockade hB
    have hQB_ex : Q_free B_ex := hQ_mono hB_ex_sub hQB
    have hsuper_blk : IsBlockade Ustar (superBlock B_ex) (m * W) :=
      isBlockade_superBlock hB_ex_blk
    have hsuper_Q : Q_free (superBlock B_ex) := hQ_super hQB_ex
    have hmW : m * W = F * (2 * D' * W) := by
      dsimp [m]
      ring
    rw [hmW] at hsuper_blk
    obtain ⟨A₁, A₂, hA₁S, hA₂S, hA₁card, hA₂card, hsp⟩ :=
      hsp_base hsuper_blk hsuper_Q
    have hA₁B : A₁ ⊆ Finset.univ.biUnion B_ex :=
      hA₁S.trans (superBlock_subset_biUnion B_ex)
    have hA₂B : A₂ ⊆ Finset.univ.biUnion B_ex :=
      hA₂S.trans (superBlock_subset_biUnion B_ex)
    have hBW : ∀ i : Fin (blockpartyLen d F (s + 1)), (B_ex i).card ≤ W :=
      fun i => (hB_ex_card i).le
    have hDW' : D' * W + blockpartyLen d F (s + 1) * W' = 2 * D' * W := by
      dsimp [W, W', blockpartyLen, blockpartyWidth, D']
      ring
    have hcard₁ : D' * W + blockpartyLen d F (s + 1) * W' ≤ A₁.card + (W - 1) := by
      omega
    have hcard₂ : D' * W + blockpartyLen d F (s + 1) * W' ≤ A₂.card + (W - 1) := by
      omega
    obtain ⟨e₁, hC₁_blk, hC₁_sub⟩ :=
      exists_subblockade_inter_of_card_gt hB_ex_blk.1 hB_ex_blk.2.1 hBW hA₁B hcard₁ hWpos
    obtain ⟨e₂, hC₂_blk, hC₂_sub⟩ :=
      exists_subblockade_inter_of_card_gt hB_ex_blk.1 hB_ex_blk.2.1 hBW hA₂B hcard₂ hWpos
    have hQC₁ : Q_free (fun j : Fin D' => A₁ ∩ B_ex (e₁ j)) :=
      hQ_mono (fun _ => Finset.inter_subset_right) (hQ_emb e₁ hQB_ex)
    have hQC₂ : Q_free (fun j : Fin D' => A₂ ∩ B_ex (e₂ j)) :=
      hQ_mono (fun _ => Finset.inter_subset_right) (hQ_emb e₂ hQB_ex)
    have ih₁ := semiPure_blockparty hd hF Q_free hQ_mono hQ_emb hQ_super hsp_base
      s hw hcrit hC₁_blk hQC₁
    have ih₂ := semiPure_blockparty hd hF Q_free hQ_mono hQ_emb hQ_super hsp_base
      s hw hcrit hC₂_blk hQC₂
    have hbi_sub : Finset.univ.biUnion B_ex ⊆ Finset.univ.biUnion B := by
      intro v hv
      obtain ⟨i, _, hvi⟩ := Finset.mem_biUnion.mp hv
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hB_ex_sub i hvi⟩
    have hbranch := kappaSet_branch_step
      (hA₁B.trans hbi_sub) (hA₂B.trans hbi_sub) hC₁_sub hC₂_sub hsp
    have hpow : 2 ^ (s + 1 + 1) * c = 2 ^ (s + 1) * c + 2 ^ (s + 1) * c := by ring
    omega

/-- A `D`-blockade `B` contains a rainbow subcopy of a pattern `σ : Fin d → Fin d → Bool`
if there is an order-embedding `e : Fin d ↪o Fin D` such that `i ↦ B (e i)` has a rainbow copy of `σ`. -/
def HasRainbowSubcopy (G : SimpleGraph V) {d D : ℕ} (σ : Fin d → Fin d → Bool)
    (B : Fin D → Finset V) : Prop :=
  ∃ e : Fin d ↪o Fin D, HasRainbowCopy G σ (fun i : Fin d => B (e i))

lemma hasRainbowSubcopy_of_hasRainbowCopy {G : SimpleGraph V} {d : ℕ}
    {σ : Fin d → Fin d → Bool} {B : Fin d → Finset V} (h : HasRainbowCopy G σ B) :
    HasRainbowSubcopy G σ B :=
  ⟨RelEmbedding.refl _, h⟩

lemma not_hasRainbowSubcopy_mono {G : SimpleGraph V} {d D : ℕ}
    {σ : Fin d → Fin d → Bool} {B B' : Fin D → Finset V}
    (hsub : ∀ i : Fin D, B' i ⊆ B i) (hfree : ¬HasRainbowSubcopy G σ B) :
    ¬HasRainbowSubcopy G σ B' := by
  rintro ⟨e, f, hfB', hfadj⟩
  exact hfree ⟨e, f, fun i => hsub (e i) (hfB' i), hfadj⟩

lemma not_hasRainbowSubcopy_emb {G : SimpleGraph V} {d D D' : ℕ}
    {σ : Fin d → Fin d → Bool} {B : Fin D → Finset V} (e' : Fin D' ↪o Fin D)
    (hfree : ¬HasRainbowSubcopy G σ B) :
    ¬HasRainbowSubcopy G σ (fun j : Fin D' => B (e' j)) := by
  rintro ⟨e, hrc⟩
  exact hfree ⟨e.trans e', hrc⟩

lemma not_hasRainbowSubcopy_superBlock {G : SimpleGraph V} {d m : ℕ}
    {σ : Fin d → Fin d → Bool} {B : Fin (d * m) → Finset V}
    (hfree : ¬HasRainbowSubcopy G σ B) :
    ¬HasRainbowSubcopy G σ (superBlock B) := by
  rintro ⟨e, f, hfB, hfadj⟩
  have hmem : ∀ i : Fin d, ∃ q : Fin m,
      f i ∈ B ⟨(e i).val * m + q.val, mul_add_lt_mul (e i) q⟩ := by
    intro i
    obtain ⟨q, _, hq⟩ := Finset.mem_biUnion.mp (hfB i)
    exact ⟨q, hq⟩
  choose q hq using hmem
  let g : Fin d → Fin (d * m) := fun i =>
    ⟨(e i).val * m + (q i).val, mul_add_lt_mul (e i) (q i)⟩
  have hg_mono : StrictMono g := by
    intro i j hij
    change (e i).val * m + (q i).val < (e j).val * m + (q j).val
    have heij : (e i).val < (e j).val := e.strictMono hij
    have hle : ((e i).val + 1) * m ≤ (e j).val * m := Nat.mul_le_mul_right m heij
    have hexp : ((e i).val + 1) * m = (e i).val * m + m := by ring
    have hqi : (q i).val < m := (q i).isLt
    omega
  exact hfree ⟨OrderEmbedding.ofStrictMono g hg_mono, f, hq, hfadj⟩

/-- Concrete `SEMI-PURE-BLOCKPARTY` for `¬HasRainbowSubcopy G σ B`:
For any pattern `σ : Fin (r + 2) → Fin (r + 2) → Bool`, let
`F = semiPureFactor (max (alphaSet G Ustar) (omegaSet G Ustar)) r`.
Then any `σ`-rainbow-free blockade `B` in `Ustar` of length `blockpartyLen (r + 2) F s`
and width `blockpartyWidth (r + 2) F w s` satisfies `2 ^ (s + 1) * c ≤ kappaSet G (⋃ i, B i)`. -/
theorem semiPure_blockparty_rainbow {r : ℕ} {G : SimpleGraph V} {Ustar : Finset V}
    (σ : Fin (r + 2) → Fin (r + 2) → Bool) (s : ℕ) {w c : ℕ} (hw : 1 ≤ w)
    (hcrit : ∀ X ⊆ Ustar, w ≤ X.card → c ≤ kappaSet G X)
    {B : Fin (blockpartyLen (r + 2) (semiPureFactor (max (alphaSet G Ustar) (omegaSet G Ustar)) r) s) → Finset V}
    (hB : IsBlockade Ustar B
      (blockpartyWidth (r + 2) (semiPureFactor (max (alphaSet G Ustar) (omegaSet G Ustar)) r) w s))
    (hfree : ¬HasRainbowSubcopy G σ B) :
    2 ^ (s + 1) * c ≤ kappaSet G (Finset.univ.biUnion B) := by
  let F := semiPureFactor (max (alphaSet G Ustar) (omegaSet G Ustar)) r
  have hd : 1 ≤ r + 2 := by omega
  have hF : 1 ≤ F := semiPureFactor_pos _ r
  refine semiPure_blockparty hd hF
    (fun B' => ¬HasRainbowSubcopy G σ B')
    (fun hsub hQ => not_hasRainbowSubcopy_mono hsub hQ)
    (fun e hQ => not_hasRainbowSubcopy_emb e hQ)
    (fun hQ => not_hasRainbowSubcopy_superBlock hQ)
    (fun {B' w'} hB' hQ' => ?_)
    s hw hcrit hB hfree
  exact exists_isSemiPure_of_not_hasRainbowCopy r hB'
    (fun hrc => hQ' (hasRainbowSubcopy_of_hasRainbowCopy hrc)) le_rfl

/-- The Union-Intersection Blockade Lemma:
Given a `σ`-rainbow-free `(r + 1)`-blockade `B`, an index `i₀ : Fin r`, and a subset
`S ⊆ B (Fin.last r)`, if `B' : Fin r → Finset V` satisfies `B' i ⊆ B i.castSucc` for all `i`,
every `v ∈ B' i₀` has a `σ i₀.castSucc (Fin.last r)`-neighbor in `S`, and every `v ∈ B' i` (`i ≠ i₀`)
is `σ i.castSucc (Fin.last r)`-adjacent to all `u ∈ S`, then `B'` has no `σ'`-rainbow copy. -/
theorem not_hasRainbowCopy_union_inter {r : ℕ} {G : SimpleGraph V}
    {σ : Fin (r + 1) → Fin (r + 1) → Bool} {B : Fin (r + 1) → Finset V}
    {B' : Fin r → Finset V} (hfree : ¬HasRainbowCopy G σ B)
    (i₀ : Fin r) {S : Finset V} (hSB : S ⊆ B (Fin.last r))
    (hsub : ∀ i : Fin r, B' i ⊆ B i.castSucc)
    (hi₀ : ∀ v ∈ B' i₀, ∃ u ∈ S, adjSign G (σ i₀.castSucc (Fin.last r)) v u)
    (hother : ∀ i : Fin r, i ≠ i₀ → ∀ v ∈ B' i, ∀ u ∈ S,
      adjSign G (σ i.castSucc (Fin.last r)) v u) :
    ¬HasRainbowCopy G (fun i j => σ i.castSucc j.castSucc) B' := by
  rintro ⟨f, hfB', hfadj⟩
  obtain ⟨u, huS, hu_i₀⟩ := hi₀ (f i₀) (hfB' i₀)
  apply hfree
  refine ⟨Fin.snoc f u, ?_, ?_⟩
  · intro i
    refine Fin.lastCases ?_ ?_ i
    · simpa using hSB huS
    · intro j
      simpa using hsub j (hfB' j)
  · intro i j
    refine Fin.lastCases (fun hij => absurd hij (not_lt_of_ge (Fin.le_last j))) (fun i' => ?_) i
    refine Fin.lastCases (fun _ => ?_) (fun j' hij' => ?_) j
    · simp only [Fin.snoc_castSucc, Fin.snoc_last]
      by_cases heq : i' = i₀
      · subst heq
        exact hu_i₀
      · exact hother i' heq (f i') (hfB' i') u huS
    · simp only [Fin.snoc_castSucc]
      exact hfadj i' j' (Fin.castSucc_lt_castSucc_iff.mp hij')

/-- Bottom-Up Semi-Pure Chain Capacity Amplification (`kappaSet_bottomUp_chain`):
Suppose `R : Fin t → Finset V` is a `t`-blockade in `Ustar` of width `W'` such that for all
`s₁ < s₂` and all `u ∈ R s₁`, `(neighSign G b (R s₂) u).card ≤ Δ`, where
`max (alphaSet G Ustar) (omegaSet G Ustar) * Δ + w ≤ W'`.
If every subset `X ⊆ Ustar` with `w ≤ X.card` satisfies `c ≤ kappaSet G X`, then
`t * c ≤ kappaSet G (Finset.univ.biUnion R)`. -/
theorem kappaSet_bottomUp_chain :
    ∀ (t : ℕ) {G : SimpleGraph V} {Ustar : Finset V} {R : Fin t → Finset V}
      {W' Δ w c : ℕ} (b : Bool),
      IsBlockade Ustar R W' →
      (∀ s₁ s₂ : Fin t, s₁ < s₂ → ∀ u ∈ R s₁, (neighSign G b (R s₂) u).card ≤ Δ) →
      max (alphaSet G Ustar) (omegaSet G Ustar) * Δ + w ≤ W' →
      (∀ X ⊆ Ustar, w ≤ X.card → c ≤ kappaSet G X) →
      t * c ≤ kappaSet G (Finset.univ.biUnion R)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _ => by simp
  | t + 1, G, Ustar, R, W', Δ, w, c, b, hR, hdeg, hbound, hcrit => by
    let R' : Fin t → Finset V := fun i => R i.castSucc
    have hR' : IsBlockade Ustar R' W' := by
      refine ⟨fun i => hR.1 i.castSucc, fun i j hij => ?_, fun i => hR.2.2 i.castSucc⟩
      exact hR.2.1 i.castSucc j.castSucc (Fin.castSucc_inj.not.mpr hij)
    have hdeg' : ∀ s₁ s₂ : Fin t, s₁ < s₂ → ∀ u ∈ R' s₁, (neighSign G b (R' s₂) u).card ≤ Δ := by
      intro s₁ s₂ hs u hu
      exact hdeg s₁.castSucc s₂.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hs) u hu
    have ih : t * c ≤ kappaSet G (Finset.univ.biUnion R') :=
      kappaSet_bottomUp_chain t b hR' hdeg' hbound hcrit
    let U := Finset.univ.biUnion R'
    change t * c ≤ kappaSet G U at ih
    have hUUstar : U ⊆ Ustar := by
      intro v hv
      obtain ⟨i, _, hvi⟩ := Finset.mem_biUnion.mp hv
      exact hR'.1 i hvi
    have hdisj : Disjoint U (R (Fin.last t)) := by
      rw [Finset.disjoint_biUnion_left]
      intro i _
      exact hR.2.1 i.castSucc (Fin.last t) (Fin.castSucc_ne_last i)
    have hdegU : ∀ u ∈ U, (neighSign G b (R (Fin.last t)) u).card ≤ Δ := by
      intro u hu
      obtain ⟨i, _, hui⟩ := Finset.mem_biUnion.mp hu
      exact hdeg i.castSucc (Fin.last t) (Fin.castSucc_lt_last i) u hui
    have hst : stableNumSign G b U * Δ + w ≤ (R (Fin.last t)).card := by
      calc
        stableNumSign G b U * Δ + w
          ≤ max (alphaSet G Ustar) (omegaSet G Ustar) * Δ + w :=
            Nat.add_le_add_right
              (Nat.mul_le_mul_right Δ (stableNumSign_le_max_alpha_omega G hUUstar b)) w
        _ ≤ W' := hbound
        _ ≤ (R (Fin.last t)).card := hR.2.2 (Fin.last t)
    obtain ⟨Q, hQR, hQcard, hsp⟩ :=
      exists_isSemiPure_of_maxDegree_le hdisj b hdegU hst
    have hQU : Q ⊆ Ustar := hQR.trans (hR.1 (Fin.last t))
    have hcQ : c ≤ kappaSet G Q := hcrit Q hQU hQcard
    have hUB : U ⊆ Finset.univ.biUnion R := by
      intro v hv
      obtain ⟨i, _, hvi⟩ := Finset.mem_biUnion.mp hv
      exact Finset.mem_biUnion.mpr ⟨i.castSucc, Finset.mem_univ _, hvi⟩
    have hQB : Q ⊆ Finset.univ.biUnion R :=
      hQR.trans (Finset.subset_biUnion_of_mem R (Finset.mem_univ (Fin.last t)))
    have hpeel : kappaSet G U + kappaSet G Q ≤ kappaSet G (Finset.univ.biUnion R) :=
      kappaSet_peel_step hUB hQB hsp
    have hmul : (t + 1) * c = t * c + c := by ring
    omega

/-- Reversed Bottom-Up Semi-Pure Chain Capacity Amplification (`kappaSet_bottomUp_chain_rev`):
Same as `kappaSet_bottomUp_chain`, except the degree bound holds from later blocks `R s₂`
into earlier blocks `R s₁` (`s₁ < s₂`). -/
theorem kappaSet_bottomUp_chain_rev (t : ℕ) {G : SimpleGraph V} {Ustar : Finset V}
    {R : Fin t → Finset V} {W' Δ w c : ℕ} (b : Bool)
    (hR : IsBlockade Ustar R W')
    (hdeg : ∀ s₁ s₂ : Fin t, s₁ < s₂ → ∀ u ∈ R s₂, (neighSign G b (R s₁) u).card ≤ Δ)
    (hbound : max (alphaSet G Ustar) (omegaSet G Ustar) * Δ + w ≤ W')
    (hcrit : ∀ X ⊆ Ustar, w ≤ X.card → c ≤ kappaSet G X) :
    t * c ≤ kappaSet G (Finset.univ.biUnion R) := by
  let R' : Fin t → Finset V := fun i => R i.rev
  have hR' : IsBlockade Ustar R' W' := by
    refine ⟨fun i => hR.1 i.rev, fun i j hij => ?_, fun i => hR.2.2 i.rev⟩
    exact hR.2.1 i.rev j.rev (Fin.rev_inj.not.mpr hij)
  have hdeg' : ∀ s₁ s₂ : Fin t, s₁ < s₂ → ∀ u ∈ R' s₁, (neighSign G b (R' s₂) u).card ≤ Δ := by
    intro s₁ s₂ hs u hu
    exact hdeg s₂.rev s₁.rev (Fin.rev_lt_rev.mpr hs) u hu
  have hchain := kappaSet_bottomUp_chain t b hR' hdeg' hbound hcrit
  have hbi : Finset.univ.biUnion R' = Finset.univ.biUnion R := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, R']
    exact ⟨fun ⟨i, hv⟩ => ⟨i.rev, hv⟩, fun ⟨i, hv⟩ => ⟨i.rev, by simpa using hv⟩⟩
  rwa [hbi] at hchain

/-- Coordinate-wise lexicographic precedence at coordinate `j`:
`precAt j x y` means `x` and `y` agree on all coordinates `< j` and `x j < y j`. -/
def precAt {n t : ℕ} (j : Fin n) (x y : Fin n → Fin t) : Prop :=
  (∀ i : Fin n, i < j → x i = y i) ∧ x j < y j

/-- Lexicographic strict order on `Fin n → Fin t`. -/
def lexLt {n t : ℕ} (x y : Fin n → Fin t) : Prop :=
  ∃ j : Fin n, precAt j x y

lemma precAt_ne {n t : ℕ} {j : Fin n} {x y : Fin n → Fin t} (h : precAt j x y) :
    x ≠ y := by
  intro heq
  subst heq
  exact lt_irrefl (x j) h.2

lemma precAt_trans_of_lt {n t : ℕ} {j₁ j₂ : Fin n} {x y z : Fin n → Fin t}
    (hj : j₁ < j₂) (hxy : precAt j₁ x z) (hyz : precAt j₂ y z) :
    precAt j₁ x y := by
  refine ⟨fun i hi => ?_, ?_⟩
  · rw [hxy.1 i hi, hyz.1 i (lt_trans hi hj)]
  · rw [hyz.1 j₁ hj]
    exact hxy.2

/-- 5-Line Grid Monochromatic Chain Lemma (`grid_monochromatic_chain`):
For any coloring `c : (Fin n → Fin t) → Fin n` of the `n`-dimensional grid of side `t`
with `n` colors, there exists a coordinate `j : Fin n` and a chain `γ : Fin t → (Fin n → Fin t)`
of color `j` that is strictly increasing at coordinate `j` (`precAt j (γ a₁) (γ a₂)`). -/
theorem grid_monochromatic_chain :
    ∀ (n : ℕ) {t : ℕ} (c : (Fin n → Fin t) → Fin n),
      ∃ (j : Fin n) (γ : Fin t → (Fin n → Fin t)),
        (∀ a : Fin t, c (γ a) = j) ∧
        (∀ a₁ a₂ : Fin t, a₁ < a₂ → precAt j (γ a₁) (γ a₂))
  | 0, _, c => Fin.elim0 (c Fin.elim0)
  | m + 1, t, c => by
    by_cases h0 : ∀ a : Fin t, ∃ x : Fin m → Fin t, c (Fin.cons a x) = 0
    · refine ⟨0, fun a => Fin.cons a (Classical.choose (h0 a)),
        fun a => Classical.choose_spec (h0 a), fun a₁ a₂ hlt => ⟨?_, ?_⟩⟩
      · intro i hi
        exact absurd hi (not_lt_of_ge (Fin.zero_le i))
      · simpa using hlt
    · push Not at h0
      obtain ⟨a₀, ha₀⟩ := h0
      let c' : (Fin m → Fin t) → Fin m := fun x => (c (Fin.cons a₀ x)).pred (ha₀ x)
      obtain ⟨j, γ', hc', hprec'⟩ := grid_monochromatic_chain m c'
      refine ⟨j.succ, fun a => Fin.cons a₀ (γ' a), fun a => ?_, fun a₁ a₂ hlt => ⟨?_, ?_⟩⟩
      · have h := hc' a
        dsimp [c'] at h
        rw [← h, Fin.succ_pred]
      · intro i
        refine Fin.cases ?_ (fun i' => ?_) i
        · intro _
          simp
        · intro hi'
          simp only [Fin.cons_succ]
          exact (hprec' a₁ a₂ hlt).1 i' (Fin.succ_lt_succ_iff.mp hi')
      · simpa using (hprec' a₁ a₂ hlt).2

/-- Division-free pigeonhole lemma for a finset covered by `n` predicates. -/
lemma exists_fin_filter_card_ge {α : Type*} [DecidableEq α] {n W W' : ℕ} (hn : 0 < n)
    (S : Finset α) (P : Fin n → α → Prop) [∀ j, DecidablePred (P j)]
    (hW : W ≤ S.card) (hWW' : n * W' ≤ W)
    (hcov : ∀ u ∈ S, ∃ j : Fin n, P j u) :
    ∃ j : Fin n, W' ≤ (S.filter (P j)).card := by
  by_contra! hlt
  have hsub : S ⊆ Finset.univ.biUnion (fun j : Fin n => S.filter (P j)) := by
    intro u hu
    obtain ⟨j, hj⟩ := hcov u hu
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_filter.mpr ⟨hu, hj⟩⟩
  have hcard : S.card ≤ ∑ j : Fin n, (S.filter (P j)).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hsum : ∑ j : Fin n, ((S.filter (P j)).card + 1) ≤ ∑ _j : Fin n, W' :=
    Finset.sum_le_sum (fun j _ => hlt j)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at hsum
  omega

/-- Grid Blockade Dichotomy Theorem (`grid_blockade_dichotomy`):
Given a pairwise-disjoint family `C : (Fin n → Fin t) → Finset V` in `Ustar` of width `W`
with `n * W' ≤ W` (`0 < n`), and target signs `β : Fin n → Bool`, either:
1. There exist `s`, `u ∈ C s`, and witnesses `w : Fin n → (Fin n → Fin t)` with
   `precAt j (w j) s` and `Δ + 1 ≤ (neighSign G (β j) (C (w j)) u).card` for all `j : Fin n`, or
2. There exist a coordinate `j : Fin n` and a `t`-blockade `R : Fin t → Finset V` in
   `Finset.univ.biUnion C` of width `W'` such that for all `s₁ < s₂` and `u ∈ R s₂`,
   `(neighSign G (β j) (R s₁) u).card ≤ Δ`. -/
theorem grid_blockade_dichotomy {n t W W' Δ : ℕ} (hn : 0 < n)
    {G : SimpleGraph V} {Ustar : Finset V}
    {C : (Fin n → Fin t) → Finset V} (β : Fin n → Bool)
    (hCU : ∀ s, C s ⊆ Ustar)
    (hCdisj : ∀ s₁ s₂, s₁ ≠ s₂ → Disjoint (C s₁) (C s₂))
    (hCcard : ∀ s, W ≤ (C s).card)
    (hWW' : n * W' ≤ W) :
    (∃ (s : Fin n → Fin t) (u : V) (w : Fin n → (Fin n → Fin t)),
      u ∈ C s ∧ (∀ j : Fin n, precAt j (w j) s) ∧
      (∀ j : Fin n, Δ + 1 ≤ (neighSign G (β j) (C (w j)) u).card)) ∨
    (∃ (j : Fin n) (R : Fin t → Finset V),
      IsBlockade Ustar R W' ∧
      (∀ a : Fin t, R a ⊆ Finset.univ.biUnion C) ∧
      (∀ s₁ s₂ : Fin t, s₁ < s₂ → ∀ u ∈ R s₂, (neighSign G (β j) (R s₁) u).card ≤ Δ)) := by
  classical
  by_cases h1 : ∃ (s : Fin n → Fin t) (u : V) (w : Fin n → (Fin n → Fin t)),
      u ∈ C s ∧ (∀ j : Fin n, precAt j (w j) s) ∧
      (∀ j : Fin n, Δ + 1 ≤ (neighSign G (β j) (C (w j)) u).card)
  · exact Or.inl h1
  · right
    let P : (Fin n → Fin t) → Fin n → V → Prop := fun s j u =>
      ∀ x : Fin n → Fin t, precAt j x s → (neighSign G (β j) (C x) u).card ≤ Δ
    have hcov : ∀ (s : Fin n → Fin t) (u : V), u ∈ C s → ∃ j : Fin n, P s j u := by
      intro s u hu
      by_contra! hnot
      dsimp [P] at hnot
      push Not at hnot
      apply h1
      refine ⟨s, u, fun j => Classical.choose (hnot j), hu,
        fun j => (Classical.choose_spec (hnot j)).1,
        fun j => (Classical.choose_spec (hnot j)).2⟩
    have hex : ∀ s : Fin n → Fin t, ∃ j : Fin n, W' ≤ ((C s).filter (P s j)).card :=
      fun s => exists_fin_filter_card_ge hn (C s) (P s) (hCcard s) hWW' (hcov s)
    let c : (Fin n → Fin t) → Fin n := fun s => Classical.choose (hex s)
    obtain ⟨j, γ, hc, hprec⟩ := grid_monochromatic_chain n c
    let R : Fin t → Finset V := fun a => (C (γ a)).filter (P (γ a) j)
    refine ⟨j, R, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · intro a
      exact (Finset.filter_subset _ _).trans (hCU (γ a))
    · intro a₁ a₂ hne
      have hγne : γ a₁ ≠ γ a₂ := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact precAt_ne (hprec a₁ a₂ hlt)
        · exact (precAt_ne (hprec a₂ a₁ hgt)).symm
      exact (hCdisj (γ a₁) (γ a₂) hγne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    · intro a
      have hca : c (γ a) = j := hc a
      have hspec : W' ≤ ((C (γ a)).filter (P (γ a) (c (γ a)))).card :=
        Classical.choose_spec (hex (γ a))
      rwa [hca] at hspec
    · intro a
      exact (Finset.filter_subset _ _).trans (Finset.subset_biUnion_of_mem C (Finset.mem_univ (γ a)))
    · intro s₁ s₂ hs u hu
      have huP : P (γ s₂) j u := (Finset.mem_filter.mp hu).2
      have hdegC : (neighSign G (β j) (C (γ s₁)) u).card ≤ Δ :=
        huP (γ s₁) (hprec s₁ s₂ hs)
      have hsub : neighSign G (β j) (R s₁) u ⊆ neighSign G (β j) (C (γ s₁)) u :=
        Finset.filter_subset_filter _ (Finset.filter_subset _ _)
      exact (Finset.card_le_card hsub).trans hdegC

/-- Combined Grid Blockade & Capacity Amplification Theorem (`grid_blockade_or_kappaSet_ge`):
Under the hypotheses of `grid_blockade_dichotomy`, if `max (alphaSet G Ustar) (omegaSet G Ustar) * Δ + w ≤ W'`
and every `X ⊆ Ustar` with `w ≤ X.card` has `c ≤ kappaSet G X`, then either:
1. There exist `s`, `u ∈ C s`, and `w : Fin n → (Fin n → Fin t)` with `precAt j (w j) s` for all `j`
   such that `B' j := neighSign G (β j) (C (w j)) u` is an `n`-blockade in `Ustar` of width `Δ + 1`, or
2. `t * c ≤ kappaSet G (Finset.univ.biUnion C)`. -/
theorem grid_blockade_or_kappaSet_ge {n t W W' Δ w c : ℕ} (hn : 0 < n)
    {G : SimpleGraph V} {Ustar : Finset V}
    {C : (Fin n → Fin t) → Finset V} (β : Fin n → Bool)
    (hCU : ∀ s, C s ⊆ Ustar)
    (hCdisj : ∀ s₁ s₂, s₁ ≠ s₂ → Disjoint (C s₁) (C s₂))
    (hCcard : ∀ s, W ≤ (C s).card)
    (hWW' : n * W' ≤ W)
    (hbound : max (alphaSet G Ustar) (omegaSet G Ustar) * Δ + w ≤ W')
    (hcrit : ∀ X ⊆ Ustar, w ≤ X.card → c ≤ kappaSet G X) :
    (∃ (s : Fin n → Fin t) (u : V) (w : Fin n → (Fin n → Fin t)),
      u ∈ C s ∧ (∀ j : Fin n, precAt j (w j) s) ∧
      (∀ j₁ j₂ : Fin n, j₁ < j₂ → precAt j₁ (w j₁) (w j₂)) ∧
      IsBlockade Ustar (fun j => neighSign G (β j) (C (w j)) u) (Δ + 1)) ∨
    t * c ≤ kappaSet G (Finset.univ.biUnion C) := by
  rcases grid_blockade_dichotomy hn β hCU hCdisj hCcard hWW' with
    ⟨s, u, w, hu, hprec, hcard⟩ | ⟨j, R, hR, hRC, hdeg⟩
  · left
    have hprec_pair : ∀ j₁ j₂ : Fin n, j₁ < j₂ → precAt j₁ (w j₁) (w j₂) :=
      fun j₁ j₂ hj => precAt_trans_of_lt hj (hprec j₁) (hprec j₂)
    refine ⟨s, u, w, hu, hprec, hprec_pair, ⟨?_, ?_, hcard⟩⟩
    · intro j
      exact (neighSign_subset _ _ _ _).trans (hCU (w j))
    · intro j₁ j₂ hne
      have hwne : w j₁ ≠ w j₂ := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact precAt_ne (hprec_pair j₁ j₂ hlt)
        · exact (precAt_ne (hprec_pair j₂ j₁ hgt)).symm
      exact (hCdisj (w j₁) (w j₂) hwne).mono (neighSign_subset _ _ _ _) (neighSign_subset _ _ _ _)
  · right
    have hchain : t * c ≤ kappaSet G (Finset.univ.biUnion R) :=
      kappaSet_bottomUp_chain_rev t (β j) hR hdeg hbound hcrit
    have hsub : Finset.univ.biUnion R ⊆ Finset.univ.biUnion C := by
      intro v hv
      obtain ⟨a, _, hva⟩ := Finset.mem_biUnion.mp hv
      exact hRC a hva
    exact hchain.trans (kappaSet_mono hsub)

/-- Signed adjacency matrix of a pattern graph `H : SimpleGraph α` under an equivalence `e : Fin k ≃ α`. -/
def adjMatrixOfEquiv {α : Type*} {k : ℕ} (H : SimpleGraph α) [DecidableRel H.Adj]
    (e : Fin k ≃ α) : Fin k → Fin k → Bool :=
  fun i j => decide (H.Adj (e i) (e j))

lemma adjSign_adjMatrixOfEquiv_iff {α : Type*} {k : ℕ} (H : SimpleGraph α) [DecidableRel H.Adj]
    (G : SimpleGraph V) (e : Fin k ≃ α) {i j : Fin k} {u v : V} :
    adjSign G (adjMatrixOfEquiv H e i j) u v ↔ (H.Adj (e i) (e j) ↔ G.Adj u v) := by
  dsimp [adjMatrixOfEquiv, adjSign]
  by_cases h : H.Adj (e i) (e j)
  · simp [h]
  · simp [h]

/-- Bridge Lemma (`not_hasRainbowCopy_of_no_comap`):
If `G` contains no induced copy of `H` (`¬∃ g : α ↪ V, H = G.comap g`), then no pairwise-disjoint
family `B : Fin k → Finset V` can contain a rainbow copy of `adjMatrixOfEquiv H e`. -/
theorem not_hasRainbowCopy_of_no_comap {α : Type*} {k : ℕ} (H : SimpleGraph α) [DecidableRel H.Adj]
    (G : SimpleGraph V) (e : Fin k ≃ α) {B : Fin k → Finset V}
    (hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (B i) (B j))
    (hfree : ¬∃ g : α ↪ V, H = G.comap g) :
    ¬HasRainbowCopy G (adjMatrixOfEquiv H e) B := by
  rintro ⟨f, hfB, hfadj⟩
  have hfinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj i j hne) (hfB i) (hij ▸ hfB j)
  apply hfree
  refine ⟨e.symm.toEmbedding.trans ⟨f, hfinj⟩, ?_⟩
  ext a b
  simp only [SimpleGraph.comap_adj, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
    Function.Embedding.coeFn_mk]
  have ha : e (e.symm a) = a := Equiv.apply_symm_apply e a
  have hb : e (e.symm b) = b := Equiv.apply_symm_apply e b
  rcases lt_trichotomy (e.symm a) (e.symm b) with hij | heq | hji
  · have h := (adjSign_adjMatrixOfEquiv_iff H G e).mp (hfadj (e.symm a) (e.symm b) hij)
    rwa [ha, hb] at h
  · have hab : a = b := by rw [← ha, ← hb, heq]
    subst hab
    simp only [SimpleGraph.irrefl]
  · have h := (adjSign_adjMatrixOfEquiv_iff H G e).mp (hfadj (e.symm b) (e.symm a) hji)
    rw [ha, hb, H.adj_comm, G.adj_comm] at h
    exact h

/-- Bridge Lemma for Subcopies (`not_hasRainbowSubcopy_of_no_comap`):
If `G` contains no induced copy of `H`, then no pairwise-disjoint family `B : Fin N → Finset V`
contains an ordered rainbow subcopy of `adjMatrixOfEquiv H e`. -/
theorem not_hasRainbowSubcopy_of_no_comap {α : Type*} {k N : ℕ} (H : SimpleGraph α)
    [DecidableRel H.Adj] (G : SimpleGraph V) (e : Fin k ≃ α) {B : Fin N → Finset V}
    (hdisj : ∀ i j : Fin N, i ≠ j → Disjoint (B i) (B j))
    (hfree : ¬∃ g : α ↪ V, H = G.comap g) :
    ¬HasRainbowSubcopy G (adjMatrixOfEquiv H e) B := by
  rintro ⟨φ, hcopy⟩
  have hdisj' : ∀ i j : Fin k, i ≠ j → Disjoint (B (φ i)) (B (φ j)) :=
    fun i j hne => hdisj (φ i) (φ j) (φ.injective.ne hne)
  exact not_hasRainbowCopy_of_no_comap H G e hdisj' hfree hcopy

/-- Existence of an `N`-blockade of width `W` in any finset `U` with `N * W ≤ U.card`. -/
theorem exists_isBlockade_of_card_ge :
    ∀ (N : ℕ) {W : ℕ} {U : Finset V},
      N * W ≤ U.card → ∃ B : Fin N → Finset V, IsBlockade U B W
  | 0, _, _, _ => ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | N + 1, W, U, hcard => by
    have hexp : (N + 1) * W = N * W + W := by ring
    have hW : W ≤ U.card := by omega
    obtain ⟨S, hSU, hScard⟩ := Finset.exists_subset_card_eq hW
    have hrem : N * W ≤ (U \ S).card := by
      have hsd : (U \ S).card = U.card - S.card := Finset.card_sdiff_of_subset hSU
      omega
    obtain ⟨B', hB'⟩ := exists_isBlockade_of_card_ge N hrem
    refine ⟨Fin.cons S B', ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases hSU (fun j => (hB'.1 j).trans Finset.sdiff_subset) i
    · intro i j
      refine Fin.cases ?_ (fun i' => ?_) i
      · refine Fin.cases (fun hne => absurd rfl hne) (fun j' _ => ?_) j
        exact disjoint_sdiff_self_right.mono_right (hB'.1 j')
      · refine Fin.cases (fun _ => ?_) (fun j' hne => ?_) j
        · exact (disjoint_sdiff_self_right.mono_right (hB'.1 i')).symm
        · exact hB'.2.1 i' j' (Fin.succ_inj.not.mp hne)
    · intro i
      refine Fin.cases hScard.ge (fun j => hB'.2.2 j) i

/-- Existence of a grid blockade `C : (Fin n → Fin t) → Finset V` of width `W` in any finset `U`
with `t ^ n * W ≤ U.card`. -/
theorem exists_grid_blockade_of_card_ge {n t W : ℕ} {U : Finset V}
    (hcard : t ^ n * W ≤ U.card) :
    ∃ C : (Fin n → Fin t) → Finset V,
      (∀ s, C s ⊆ U) ∧
      (∀ s₁ s₂, s₁ ≠ s₂ → Disjoint (C s₁) (C s₂)) ∧
      (∀ s, W ≤ (C s).card) := by
  obtain ⟨B, hB⟩ := exists_isBlockade_of_card_ge (t ^ n) hcard
  have hc : Fintype.card (Fin n → Fin t) = t ^ n := by simp
  let e : (Fin n → Fin t) ≃ Fin (t ^ n) := (Fintype.equivFin (Fin n → Fin t)).trans (finCongr hc)
  refine ⟨fun s => B (e s), fun s => hB.1 (e s), fun s₁ s₂ hne => ?_, fun s => hB.2.2 (e s)⟩
  exact hB.2.1 (e s₁) (e s₂) (e.injective.ne hne)

/-- Rainbow-Free Grid Subblockade or Capacity Amplification (`grid_subblockade_or_kappaSet_ge`):
Given a pairwise-disjoint grid `C : (Fin n → Fin t) → Finset V` in `Ustar` of width `W` (`0 < n`)
such that no `(n + 1)`-tuple of pairwise-disjoint blocks in `C` has a rainbow copy of `σ`,
either there is a rainbow-`(fun i j => σ i.castSucc j.castSucc)`-free `n`-blockade `B'` in `Ustar`
of width `Δ + 1`, or `t * c ≤ kappaSet G Ustar`. -/
theorem grid_subblockade_or_kappaSet_ge {n t W W' Δ w c : ℕ} (hn : 0 < n)
    {G : SimpleGraph V} {Ustar : Finset V}
    {C : (Fin n → Fin t) → Finset V} (σ : Fin (n + 1) → Fin (n + 1) → Bool)
    (hCU : ∀ s, C s ⊆ Ustar)
    (hCdisj : ∀ s₁ s₂, s₁ ≠ s₂ → Disjoint (C s₁) (C s₂))
    (hCcard : ∀ s, W ≤ (C s).card)
    (hfree : ∀ g : Fin (n + 1) → (Fin n → Fin t),
      Function.Injective g → ¬HasRainbowCopy G σ (fun i => C (g i)))
    (hWW' : n * W' ≤ W)
    (hbound : max (alphaSet G Ustar) (omegaSet G Ustar) * Δ + w ≤ W')
    (hcrit : ∀ X ⊆ Ustar, w ≤ X.card → c ≤ kappaSet G X) :
    (∃ B' : Fin n → Finset V,
      IsBlockade Ustar B' (Δ + 1) ∧
      ¬HasRainbowCopy G (fun i j => σ i.castSucc j.castSucc) B') ∨
    t * c ≤ kappaSet G Ustar := by
  let β : Fin n → Bool := fun j => σ j.castSucc (Fin.last n)
  rcases grid_blockade_or_kappaSet_ge hn β hCU hCdisj hCcard hWW' hbound hcrit with
    ⟨s, u, w_idx, hu, hprec, hprec_pair, hB'⟩ | hchain
  · left
    let g : Fin (n + 1) → (Fin n → Fin t) := Fin.snoc w_idx s
    have hginj : Function.Injective g := by
      intro i₁ i₂
      refine Fin.lastCases ?_ (fun j₁ => ?_) i₁
      · refine Fin.lastCases (fun _ => rfl) (fun j₂ heq => ?_) i₂
        simp only [g, Fin.snoc_last, Fin.snoc_castSucc] at heq
        exact absurd heq.symm (precAt_ne (hprec j₂))
      · refine Fin.lastCases (fun heq => ?_) (fun j₂ heq => ?_) i₂
        · simp only [g, Fin.snoc_last, Fin.snoc_castSucc] at heq
          exact absurd heq (precAt_ne (hprec j₁))
        · simp only [g, Fin.snoc_castSucc] at heq
          by_contra hne
          have hne' : j₁ ≠ j₂ := Fin.castSucc_inj.not.mp hne
          rcases lt_or_gt_of_ne hne' with hlt | hgt
          · exact precAt_ne (hprec_pair j₁ j₂ hlt) heq
          · exact precAt_ne (hprec_pair j₂ j₁ hgt) heq.symm
    have hBfree : ¬HasRainbowCopy G σ (fun i => C (g i)) := hfree g hginj
    have hu_last : u ∈ C (g (Fin.last n)) := by simpa [g] using hu
    let B' : Fin n → Finset V := fun j => neighSign G (β j) (C (w_idx j)) u
    have hsub : ∀ j : Fin n, B' j ⊆ neighSign G (σ j.castSucc (Fin.last n)) (C (g j.castSucc)) u := by
      intro j
      simp [B', g, β]
    exact ⟨B', hB', not_hasRainbowCopy_of_subset_neighSign hBfree hu_last hsub⟩
  · right
    have hsub : Finset.univ.biUnion C ⊆ Ustar := by
      intro v hv
      obtain ⟨s, _, hvs⟩ := Finset.mem_biUnion.mp hv
      exact hCU s hvs
    exact hchain.trans (kappaSet_mono hsub)

/-- Master Unconditional Blockparty Capacity Bound (`kappaSet_ge_of_no_comap_blockparty`):
For any pattern `H : SimpleGraph α` (`e : Fin (r + 2) ≃ α`), any `H`-free graph `G : SimpleGraph V`,
any `Ustar ⊆ V`, and any tree depth `s : ℕ`, if `Ustar.card` is at least
`blockpartyLen (r + 2) F s * blockpartyWidth (r + 2) F w s` (where `F = semiPureFactor K r`),
then `2 ^ (s + 1) * c ≤ kappaSet G Ustar`. -/
theorem kappaSet_ge_of_no_comap_blockparty {α : Type*} {r : ℕ}
    (H : SimpleGraph α) [DecidableRel H.Adj] (e : Fin (r + 2) ≃ α)
    (G : SimpleGraph V) (Ustar : Finset V)
    (hfree : ¬∃ g : α ↪ V, H = G.comap g)
    {w c : ℕ} (hw : 1 ≤ w)
    (hcrit : ∀ X ⊆ Ustar, w ≤ X.card → c ≤ kappaSet G X)
    (s : ℕ)
    (hcard : blockpartyLen (r + 2)
        (semiPureFactor (max (alphaSet G Ustar) (omegaSet G Ustar)) r) s *
      blockpartyWidth (r + 2)
        (semiPureFactor (max (alphaSet G Ustar) (omegaSet G Ustar)) r) w s ≤ Ustar.card) :
    2 ^ (s + 1) * c ≤ kappaSet G Ustar := by
  let K := max (alphaSet G Ustar) (omegaSet G Ustar)
  let F := semiPureFactor K r
  obtain ⟨B, hB⟩ := exists_isBlockade_of_card_ge (blockpartyLen (r + 2) F s) hcard
  have hsubfree : ¬HasRainbowSubcopy G (adjMatrixOfEquiv H e) B :=
    not_hasRainbowSubcopy_of_no_comap H G e hB.2.1 hfree
  have hbp := semiPure_blockparty_rainbow (adjMatrixOfEquiv H e) s hw hcrit hB hsubfree
  have hsub : Finset.univ.biUnion B ⊆ Ustar := by
    intro v hv
    obtain ⟨i, _, hvi⟩ := Finset.mem_biUnion.mp hv
    exact hB.1 i hvi
  exact hbp.trans (kappaSet_mono hsub)

/-- A vertex subset `D` is `(K, Δ, z)`-bi-splittable in `G` if there exist a sign `b : Bool`
and a subset `A ⊆ D` with `z ≤ A.card` and `K * Δ + z ≤ (D \ A).card` such that every
`u ∈ A` has at most `Δ` neighbors of sign `b` in `D \ A`. -/
def IsBiSplittable (G : SimpleGraph V) (K Δ z : ℕ) (D : Finset V) : Prop :=
  ∃ (b : Bool) (A : Finset V), A ⊆ D ∧ z ≤ A.card ∧ K * Δ + z ≤ (D \ A).card ∧
    ∀ u ∈ A, (neighSign G b (D \ A) u).card ≤ Δ

/-- Any `(K, Δ, z)`-bi-splittable subset `D ⊆ Ustar` splits into two disjoint subsets `D₁, D₂ ⊆ D`
of size at least `z` forming a semi-pure pair `IsSemiPure G D₁ D₂` with at most `K * Δ`
discarded vertices (`D.card ≤ D₁.card + D₂.card + K * Δ`). -/
theorem exists_isSemiPure_of_isBiSplittable {G : SimpleGraph V} {Ustar D : Finset V}
    {K Δ z : ℕ} (hDU : D ⊆ Ustar)
    (hK : max (alphaSet G Ustar) (omegaSet G Ustar) ≤ K)
    (hsplit : IsBiSplittable G K Δ z D) :
    ∃ D₁ D₂ : Finset V,
      D₁ ⊆ D ∧ D₂ ⊆ D ∧ Disjoint D₁ D₂ ∧
      z ≤ D₁.card ∧ z ≤ D₂.card ∧
      D₁.card + z ≤ D.card ∧ D₂.card + z ≤ D.card ∧
      D.card ≤ D₁.card + D₂.card + K * Δ ∧
      IsSemiPure G D₁ D₂ := by
  obtain ⟨b, A, hAD, hzA, hBA, hdeg⟩ := hsplit
  set B := D \ A
  have hAB : Disjoint A B := disjoint_sdiff_self_right
  have hAU : A ⊆ Ustar := hAD.trans hDU
  have hst : stableNumSign G b A ≤ K :=
    (stableNumSign_le_max_alpha_omega G hAU b).trans hK
  set m := B.card - K * Δ
  have hm_eq : K * Δ + m = B.card := Nat.add_sub_of_le (by omega)
  have hbound : stableNumSign G b A * Δ + m ≤ B.card := by
    have hmul : stableNumSign G b A * Δ ≤ K * Δ := Nat.mul_le_mul_right Δ hst
    omega
  obtain ⟨D₂, hD₂B, hmD₂, hsp⟩ := exists_isSemiPure_of_maxDegree_le hAB b hdeg hbound
  have hD₂D : D₂ ⊆ D := hD₂B.trans Finset.sdiff_subset
  have hdisj : Disjoint A D₂ := hAB.mono_right hD₂B
  have hcardB : B.card = D.card - A.card := Finset.card_sdiff_of_subset hAD
  have hAD_le : A.card ≤ D.card := Finset.card_le_card hAD
  have hD₂B_le : D₂.card ≤ B.card := Finset.card_le_card hD₂B
  refine ⟨A, D₂, hAD, hD₂D, hdisj, hzA, ?_, ?_, ?_, ?_, hsp⟩ <;> omega

/-- Simultaneous Bi-Unsplittable Decomposition Theorem (`exists_biUnsplittable_leaf`):
For any `D ⊆ Ustar` with `z ≤ D.card` (`1 ≤ z`), there exist a leaf count `k ≥ 1` and a largest
bi-unsplittable leaf `L ⊆ D` such that:
1. `z ≤ L.card` and `¬IsBiSplittable G K Δ z L` (simultaneously unsplittable in `G` and `Gᶜ`),
2. `k * c ≤ kappaSet G D`, and
3. `D.card ≤ k * L.card + (k - 1) * (K * Δ)`. -/
theorem exists_biUnsplittable_leaf {G : SimpleGraph V} {Ustar : Finset V}
    {K Δ z c : ℕ} (hz : 1 ≤ z)
    (hK : max (alphaSet G Ustar) (omegaSet G Ustar) ≤ K)
    (hcrit : ∀ X ⊆ Ustar, z ≤ X.card → c ≤ kappaSet G X) :
    ∀ D : Finset V, D ⊆ Ustar → z ≤ D.card →
      ∃ (k : ℕ) (L : Finset V),
        1 ≤ k ∧ L ⊆ D ∧ z ≤ L.card ∧
        ¬IsBiSplittable G K Δ z L ∧
        k * c ≤ kappaSet G D ∧
        D.card ≤ k * L.card + (k - 1) * (K * Δ) := by
  intro D
  induction' hn : D.card using Nat.strong_induction_on with n ih generalizing D
  subst hn
  intro hDU hzD
  classical
  by_cases hsplit : IsBiSplittable G K Δ z D
  · obtain ⟨D₁, D₂, hD₁D, hD₂D, hdisj, hz₁, hz₂, hlt₁, hlt₂, hsum, hsp⟩ :=
      exists_isSemiPure_of_isBiSplittable hDU hK hsplit
    have h₁ : D₁.card < D.card := by omega
    have h₂ : D₂.card < D.card := by omega
    obtain ⟨k₁, L₁, hk₁, hL₁D₁, hzL₁, huns₁, hkap₁, hcard₁⟩ :=
      ih D₁.card h₁ D₁ rfl (hD₁D.trans hDU) hz₁
    obtain ⟨k₂, L₂, hk₂, hL₂D₂, hzL₂, huns₂, hkap₂, hcard₂⟩ :=
      ih D₂.card h₂ D₂ rfl (hD₂D.trans hDU) hz₂
    let L := if L₁.card ≤ L₂.card then L₂ else L₁
    have hLD : L ⊆ D := by
      dsimp [L]
      split_ifs
      · exact hL₂D₂.trans hD₂D
      · exact hL₁D₁.trans hD₁D
    have hzL : z ≤ L.card := by
      dsimp [L]; split_ifs <;> assumption
    have hunsL : ¬IsBiSplittable G K Δ z L := by
      dsimp [L]; split_ifs <;> assumption
    have hL₁L : L₁.card ≤ L.card := by
      dsimp [L]; split_ifs with h <;> omega
    have hL₂L : L₂.card ≤ L.card := by
      dsimp [L]; split_ifs with h <;> omega
    have hkap : (k₁ + k₂) * c ≤ kappaSet G D := by
      have hpeel := kappaSet_peel_step hD₁D hD₂D hsp
      have hmul : (k₁ + k₂) * c = k₁ * c + k₂ * c := by ring
      omega
    have hmul₁ : k₁ * L₁.card ≤ k₁ * L.card := Nat.mul_le_mul_left k₁ hL₁L
    have hmul₂ : k₂ * L₂.card ≤ k₂ * L.card := Nat.mul_le_mul_left k₂ hL₂L
    have hring : k₁ * L.card + k₂ * L.card +
        ((k₁ - 1) * (K * Δ) + (k₂ - 1) * (K * Δ) + K * Δ) =
        (k₁ + k₂) * L.card + (k₁ + k₂ - 1) * (K * Δ) := by
      have hk12 : k₁ + k₂ - 1 = (k₁ - 1) + (k₂ - 1) + 1 := by omega
      rw [hk12]
      ring
    exact ⟨k₁ + k₂, L, by omega, hLD, hzL, hunsL, hkap, by omega⟩
  · refine ⟨1, D, le_rfl, Finset.Subset.rfl, hzD, hsplit, ?_, ?_⟩
    · simpa using hcrit D hDU hzD
    · omega

/-- In any `(K, Δ, z)`-bi-unsplittable set `L` with `K * Δ + 2 * z ≤ L.card`, for each sign `b : Bool`,
fewer than `z` vertices in `L` can have `b`-degree at most `Δ` in `L`. -/
lemma low_degree_card_lt_of_not_isBiSplittable {G : SimpleGraph V} {K Δ z : ℕ} {L : Finset V}
    (huns : ¬IsBiSplittable G K Δ z L) (hcard : K * Δ + 2 * z ≤ L.card) (b : Bool) :
    (L.filter (fun u => (neighSign G b L u).card ≤ Δ)).card < z := by
  by_contra! hge
  obtain ⟨A, hAS, hAcard⟩ := Finset.exists_subset_card_eq hge
  have hAL : A ⊆ L := hAS.trans (Finset.filter_subset _ _)
  have hLA : K * Δ + z ≤ (L \ A).card := by
    have hsd : (L \ A).card = L.card - A.card := Finset.card_sdiff_of_subset hAL
    omega
  apply huns
  refine ⟨b, A, hAL, hAcard.ge, hLA, fun u hu => ?_⟩
  have huL : (neighSign G b L u).card ≤ Δ := (Finset.mem_filter.mp (hAS hu)).2
  have hsub : neighSign G b (L \ A) u ⊆ neighSign G b L u :=
    Finset.filter_subset_filter _ Finset.sdiff_subset
  exact (Finset.card_le_card hsub).trans huL

/-- Existence of a Two-Sided Bi-Horn Vertex (`exists_biHorn_of_not_isBiSplittable`):
In any `(K, Δ, z)`-bi-unsplittable set `L` with `1 ≤ z` and `K * Δ + 2 * z ≤ L.card`,
there exists a vertex `u ∈ L` such that BOTH `neighSign G true L u` and `neighSign G false L u`
have cardinality at least `Δ + 1` (and are disjoint subsets of `L \ {u}`). -/
theorem exists_biHorn_of_not_isBiSplittable {G : SimpleGraph V} {K Δ z : ℕ} {L : Finset V}
    (huns : ¬IsBiSplittable G K Δ z L) (hcard : K * Δ + 2 * z ≤ L.card) :
    ∃ u ∈ L,
      Δ + 1 ≤ (neighSign G true L u).card ∧
      Δ + 1 ≤ (neighSign G false L u).card := by
  have ht := low_degree_card_lt_of_not_isBiSplittable huns hcard true
  have hf := low_degree_card_lt_of_not_isBiSplittable huns hcard false
  let Bad := L.filter (fun u => (neighSign G true L u).card ≤ Δ) ∪
             L.filter (fun u => (neighSign G false L u).card ≤ Δ)
  have hBad : Bad.card < L.card := by
    have hle : Bad.card ≤
        (L.filter (fun u => (neighSign G true L u).card ≤ Δ)).card +
        (L.filter (fun u => (neighSign G false L u).card ≤ Δ)).card :=
      Finset.card_union_le _ _
    omega
  have hne : (L \ Bad).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : L ⊆ Bad := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hle := Finset.card_le_card hsub
    omega
  obtain ⟨u, hu⟩ := hne
  dsimp [Bad] at hu
  simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter, not_or, not_and, not_le] at hu
  exact ⟨u, hu.1, hu.2.1 hu.1, hu.2.2 hu.1⟩

/-- Unconditional Bi-Unsplittable Leaf Theorem (`exists_biUnsplittable_unconditional`):
For any `D ⊆ Ustar` with `1 ≤ z ≤ D.card`, there unconditionally exists a `(K, Δ, z)`-bi-unsplittable
subset `L ⊆ D` with `z ≤ L.card` and `D.card ≤ kappaSet G D * L.card + (kappaSet G D - 1) * (K * Δ)`. -/
theorem exists_biUnsplittable_unconditional {G : SimpleGraph V} {Ustar D : Finset V}
    {K Δ z : ℕ} (hz : 1 ≤ z) (hDU : D ⊆ Ustar) (hzD : z ≤ D.card)
    (hK : max (alphaSet G Ustar) (omegaSet G Ustar) ≤ K) :
    ∃ L ⊆ D,
      z ≤ L.card ∧
      ¬IsBiSplittable G K Δ z L ∧
      D.card ≤ kappaSet G D * L.card + (kappaSet G D - 1) * (K * Δ) := by
  have hcrit : ∀ X ⊆ Ustar, z ≤ X.card → 1 ≤ kappaSet G X := by
    intro X _ hX
    have hne : X.Nonempty := Finset.card_pos.mp (by omega)
    exact Nat.mul_pos (alphaSet_pos hne) (omegaSet_pos hne)
  obtain ⟨k, L, hk, hLD, hzL, huns, hkap, hcard⟩ :=
    exists_biUnsplittable_leaf hz hK hcrit D hDU hzD
  have hk_le : k ≤ kappaSet G D := by simpa using hkap
  have h1 : k * L.card ≤ kappaSet G D * L.card := Nat.mul_le_mul_right L.card hk_le
  have h2 : (k - 1) * (K * Δ) ≤ (kappaSet G D - 1) * (K * Δ) :=
    Nat.mul_le_mul_right (K * Δ) (Nat.sub_le_sub_right hk_le 1)
  exact ⟨L, hLD, hzL, huns, by omega⟩

/-- The set of `(Δ + 1)`-bi-horn vertices in `L`: vertices `u ∈ L` having at least `Δ + 1`
neighbors AND at least `Δ + 1` non-neighbors inside `L`. -/
noncomputable def biHornSet (G : SimpleGraph V) (Δ : ℕ) (L : Finset V) : Finset V :=
  L.filter (fun u => Δ + 1 ≤ (neighSign G true L u).card ∧ Δ + 1 ≤ (neighSign G false L u).card)

lemma biHornSet_subset (G : SimpleGraph V) (Δ : ℕ) (L : Finset V) :
    biHornSet G Δ L ⊆ L :=
  Finset.filter_subset _ _

/-- In any `(K, Δ, z)`-bi-unsplittable set `L` with `K * Δ + 2 * z ≤ L.card`, all but fewer than
`2 * z` vertices of `L` belong to `biHornSet G Δ L`. -/
theorem card_biHornSet_gt_of_not_isBiSplittable {G : SimpleGraph V} {K Δ z : ℕ} {L : Finset V}
    (huns : ¬IsBiSplittable G K Δ z L) (hcard : K * Δ + 2 * z ≤ L.card) :
    L.card < (biHornSet G Δ L).card + 2 * z := by
  have ht := low_degree_card_lt_of_not_isBiSplittable huns hcard true
  have hf := low_degree_card_lt_of_not_isBiSplittable huns hcard false
  let BadT := L.filter (fun u => (neighSign G true L u).card ≤ Δ)
  let BadF := L.filter (fun u => (neighSign G false L u).card ≤ Δ)
  have hcov : L ⊆ biHornSet G Δ L ∪ (BadT ∪ BadF) := by
    intro u hu
    simp only [biHornSet, BadT, BadF, Finset.mem_union, Finset.mem_filter]
    by_cases h1 : Δ + 1 ≤ (neighSign G true L u).card
    · by_cases h2 : Δ + 1 ≤ (neighSign G false L u).card
      · exact Or.inl ⟨hu, h1, h2⟩
      · exact Or.inr (Or.inr ⟨hu, by omega⟩)
    · exact Or.inr (Or.inl ⟨hu, by omega⟩)
  have hle1 : L.card ≤ (biHornSet G Δ L ∪ (BadT ∪ BadF)).card := Finset.card_le_card hcov
  have hle2 : (biHornSet G Δ L ∪ (BadT ∪ BadF)).card ≤ (biHornSet G Δ L).card + (BadT ∪ BadF).card :=
    Finset.card_union_le _ _
  have hle3 : (BadT ∪ BadF).card ≤ BadT.card + BadF.card := Finset.card_union_le _ _
  change BadT.card < z at ht
  change BadF.card < z at hf
  omega

/-- Bi-Horn or Constant-Fraction Semi-Pure Split Dichotomy (`isSemiPure_or_card_biHornSet_gt`):
For any `D ⊆ Ustar` with `K * Δ + 2 * z ≤ D.card` and `max (alphaSet G Ustar) (omegaSet G Ustar) ≤ K`,
either `D` contains a semi-pure pair `(D₁, D₂)` of width `z`, or `biHornSet G Δ D` contains
more than `D.card - 2 * z` vertices of `D`. -/
theorem isSemiPure_or_card_biHornSet_gt {G : SimpleGraph V} {Ustar D : Finset V}
    {K Δ z : ℕ} (hDU : D ⊆ Ustar)
    (hK : max (alphaSet G Ustar) (omegaSet G Ustar) ≤ K)
    (hcard : K * Δ + 2 * z ≤ D.card) :
    (∃ D₁ D₂ : Finset V, D₁ ⊆ D ∧ D₂ ⊆ D ∧ Disjoint D₁ D₂ ∧
      z ≤ D₁.card ∧ z ≤ D₂.card ∧ IsSemiPure G D₁ D₂) ∨
    D.card < (biHornSet G Δ D).card + 2 * z := by
  by_cases hsplit : IsBiSplittable G K Δ z D
  · left
    obtain ⟨D₁, D₂, hD₁D, hD₂D, hdisj, hz₁, hz₂, _, _, _, hsp⟩ :=
      exists_isSemiPure_of_isBiSplittable hDU hK hsplit
    exact ⟨D₁, D₂, hD₁D, hD₂D, hdisj, hz₁, hz₂, hsp⟩
  · exact Or.inr (card_biHornSet_gt_of_not_isBiSplittable hsplit hcard)

/-- Combined Bi-Horn & Grid Blockade Dichotomy (`grid_biHorn_blockade_or_kappaSet_ge`):
Given a pairwise-disjoint grid `C : (Fin n → Fin t) → Finset V` in `Ustar` of width `W` (`0 < n`),
either:
1. Some block `C s` splits into a semi-pure pair `(D₁, D₂)` of width `z`,
2. There exist `s`, a bi-horn vertex `u ∈ biHornSet G Δ (C s)`, and witnesses `w_idx : Fin n → (Fin n → Fin t)`
   with `precAt j (w_idx j) s` such that `u` has at least `Δ + 1` neighbors AND `Δ + 1` non-neighbors
   in `C s` AND at least `Δ + 1` neighbors of sign `β j` in `C (w_idx j)` for every `j : Fin n`, or
3. `t * c ≤ kappaSet G Ustar`. -/
theorem grid_biHorn_blockade_or_kappaSet_ge {n t W W' Δ z w c : ℕ} (hn : 0 < n)
    {G : SimpleGraph V} {Ustar : Finset V}
    {C : (Fin n → Fin t) → Finset V} (β : Fin n → Bool)
    (hCU : ∀ s, C s ⊆ Ustar)
    (hCdisj : ∀ s₁ s₂, s₁ ≠ s₂ → Disjoint (C s₁) (C s₂))
    (hCcard : ∀ s, W ≤ (C s).card)
    (hbi : max (alphaSet G Ustar) (omegaSet G Ustar) * Δ + 2 * z ≤ W)
    (hWW' : n * W' + 2 * z ≤ W)
    (hbound : max (alphaSet G Ustar) (omegaSet G Ustar) * Δ + w ≤ W')
    (hcrit : ∀ X ⊆ Ustar, w ≤ X.card → c ≤ kappaSet G X) :
    (∃ (s : Fin n → Fin t) (D₁ D₂ : Finset V),
      D₁ ⊆ C s ∧ D₂ ⊆ C s ∧ Disjoint D₁ D₂ ∧
      z ≤ D₁.card ∧ z ≤ D₂.card ∧ IsSemiPure G D₁ D₂) ∨
    (∃ (s : Fin n → Fin t) (u : V) (w_idx : Fin n → (Fin n → Fin t)),
      u ∈ C s ∧
      Δ + 1 ≤ (neighSign G true (C s) u).card ∧
      Δ + 1 ≤ (neighSign G false (C s) u).card ∧
      (∀ j : Fin n, precAt j (w_idx j) s) ∧
      (∀ j₁ j₂ : Fin n, j₁ < j₂ → precAt j₁ (w_idx j₁) (w_idx j₂)) ∧
      (∀ j : Fin n, Δ + 1 ≤ (neighSign G (β j) (C (w_idx j)) u).card)) ∨
    t * c ≤ kappaSet G Ustar := by
  classical
  by_cases hsp_ex : ∃ (s : Fin n → Fin t) (D₁ D₂ : Finset V),
      D₁ ⊆ C s ∧ D₂ ⊆ C s ∧ Disjoint D₁ D₂ ∧
      z ≤ D₁.card ∧ z ≤ D₂.card ∧ IsSemiPure G D₁ D₂
  · exact Or.inl hsp_ex
  · right
    let C' : (Fin n → Fin t) → Finset V := fun s => biHornSet G Δ (C s)
    have hC'U : ∀ s, C' s ⊆ Ustar := fun s => (biHornSet_subset G Δ (C s)).trans (hCU s)
    have hC'disj : ∀ s₁ s₂, s₁ ≠ s₂ → Disjoint (C' s₁) (C' s₂) :=
      fun s₁ s₂ hne => (hCdisj s₁ s₂ hne).mono (biHornSet_subset G Δ (C s₁)) (biHornSet_subset G Δ (C s₂))
    have hC'card : ∀ s, n * W' ≤ (C' s).card := by
      intro s
      have hWs := hCcard s
      have hbi_s : max (alphaSet G Ustar) (omegaSet G Ustar) * Δ + 2 * z ≤ (C s).card := by omega
      rcases isSemiPure_or_card_biHornSet_gt (hCU s) le_rfl hbi_s with ⟨D₁, D₂, h1, h2, h3, h4, h5, h6⟩ | hgt
      · exact absurd ⟨s, D₁, D₂, h1, h2, h3, h4, h5, h6⟩ hsp_ex
      · change (C s).card < (C' s).card + 2 * z at hgt
        omega
    rcases grid_blockade_or_kappaSet_ge hn β hC'U hC'disj hC'card le_rfl hbound hcrit with
      ⟨s, u, w_idx, huC', hprec, hprec_pair, hB'⟩ | hchain
    · left
      have hu_mem : u ∈ biHornSet G Δ (C s) := huC'
      simp only [biHornSet, Finset.mem_filter] at hu_mem
      refine ⟨s, u, w_idx, hu_mem.1, hu_mem.2.1, hu_mem.2.2, hprec, hprec_pair, fun j => ?_⟩
      have hcard_j := hB'.2.2 j
      have hsub_j : neighSign G (β j) (C' (w_idx j)) u ⊆ neighSign G (β j) (C (w_idx j)) u :=
        Finset.filter_subset_filter _ (biHornSet_subset G Δ (C (w_idx j)))
      exact hcard_j.trans (Finset.card_le_card hsub_j)
    · right
      have hsub : Finset.univ.biUnion C' ⊆ Ustar := by
        intro v hv
        obtain ⟨s, _, hvs⟩ := Finset.mem_biUnion.mp hv
        exact hC'U s hvs
      exact hchain.trans (kappaSet_mono hsub)

/-- Polynomial Capacity Bound to Erdős–Hajnal Lower Bound Bridge (`erdos_hajnal_of_poly_bound`):
If for a pattern graph `H : SimpleGraph α` there exist constants `C, M ≥ 1` such that every
`H`-free graph `G : SimpleGraph (Fin n)` satisfies
`n ≤ C * (max (alphaSet G Finset.univ) (omegaSet G Finset.univ)) ^ M`,
then `H` satisfies the Erdős–Hajnal bound with exponent `c = ((C + M : ℕ) : ℝ)⁻¹ > 0` for all `n ≥ C + 1`. -/
theorem erdos_hajnal_of_poly_bound {α : Type*} [Fintype α] [DecidableEq α]
    (H : SimpleGraph α) {C M : ℕ} (hC : 1 ≤ C) (hM : 1 ≤ M)
    (hpoly : ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      (¬∃ g : α ↪ Fin n, H = G.comap g) →
      n ≤ C * (max (alphaSet G Finset.univ) (omegaSet G Finset.univ)) ^ M) :
    ∃ c > (0 : ℝ), ∀ n ≥ C + 1, ∀ G : SimpleGraph (Fin n),
      (¬∃ g : α ↪ Fin n, H = G.comap g) →
      (G.indepNum : ℝ) ≥ (n : ℝ) ^ c ∨ (G.cliqueNum : ℝ) ≥ (n : ℝ) ^ c := by
  let E : ℕ := C + M
  have hE_pos : 0 < E := by omega
  have hE_ne : E ≠ 0 := by omega
  let c : ℝ := (E : ℝ)⁻¹
  have hc_pos : c > (0 : ℝ) := by positivity
  refine ⟨c, hc_pos, fun n hn G hfree => ?_⟩
  let K := max (alphaSet G Finset.univ) (omegaSet G Finset.univ)
  have hbound : n ≤ C * K ^ M := hpoly n G hfree
  have hK2 : 2 ≤ K := by
    by_contra! hlt
    have hK1 : K ≤ 1 := by omega
    have hKM : K ^ M ≤ 1 ^ M := Nat.pow_le_pow_left hK1 M
    simp only [one_pow] at hKM
    have hCK : C * K ^ M ≤ C * 1 := Nat.mul_le_mul_left C hKM
    omega
  have hC_pow : C ≤ K ^ C :=
    (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hK2 C)
  have hn_pow : n ≤ K ^ E := by
    calc
      n ≤ C * K ^ M := hbound
      _ ≤ K ^ C * K ^ M := Nat.mul_le_mul_right (K ^ M) hC_pow
      _ = K ^ (C + M) := (Nat.pow_add K C M).symm
  have hn_real : (n : ℝ) ≤ (K : ℝ) ^ E := by exact_mod_cast hn_pow
  have hrpow : (n : ℝ) ^ c ≤ (K : ℝ) := by
    calc
      (n : ℝ) ^ c ≤ ((K : ℝ) ^ E) ^ ((E : ℝ)⁻¹) :=
        Real.rpow_le_rpow (Nat.cast_nonneg n) hn_real (by positivity)
      _ = (K : ℝ) := Real.pow_rpow_inv_natCast (Nat.cast_nonneg K) hE_ne
  rcases le_max_iff.mp (le_rfl : K ≤ max (alphaSet G Finset.univ) (omegaSet G Finset.univ)) with hA | hO
  · left
    have hle : K ≤ G.indepNum := hA.trans (alphaSet_le_indepNum G Finset.univ)
    exact hrpow.trans (by exact_mod_cast hle)
  · right
    have hle : K ≤ G.cliqueNum := hO.trans (omegaSet_le_cliqueNum G Finset.univ)
    exact hrpow.trans (by exact_mod_cast hle)

lemma card_le_stableNumSign_of_isStableSign {G : SimpleGraph V} {b : Bool} {B : Finset V}
    (h : IsStableSign G b B) : B.card ≤ stableNumSign G b B := by
  cases b
  · exact card_le_omegaSet Finset.Subset.rfl h
  · exact card_le_alphaSet Finset.Subset.rfl h

lemma exists_ne_adjSign_of_card_gt_stableNumSign {G : SimpleGraph V} (b : Bool) {B : Finset V}
    (hgt : stableNumSign G b B < B.card) :
    ∃ u ∈ B, ∃ v ∈ B, u ≠ v ∧ adjSign G b u v := by
  have hnot : ¬IsStableSign G b B :=
    fun h => not_le_of_gt hgt (card_le_stableNumSign_of_isStableSign h)
  cases b
  · simp only [IsStableSign, Bool.false_eq_true, ↓reduceIte, SimpleGraph.isClique_iff,
      Set.Pairwise, Finset.mem_coe] at hnot
    push Not at hnot
    simpa [adjSign] using hnot
  · simp only [IsStableSign, ↓reduceIte, SimpleGraph.isIndepSet_iff,
      Set.Pairwise, Finset.mem_coe] at hnot
    push Not at hnot
    simpa [adjSign] using hnot

lemma adjMatrixOfEquiv_symm {α : Type*} {k : ℕ} (H : SimpleGraph α) [DecidableRel H.Adj]
    (e : Fin k ≃ α) (i j : Fin k) :
    adjMatrixOfEquiv H e i j = adjMatrixOfEquiv H e j i :=
  decide_eq_decide.mpr (H.adj_comm (e i) (e j))

/-- Every 3-vertex graph `H` admits an ordering `e : Fin 3 ≃ α` in which vertex `2` has the
same adjacency sign to vertex `0` and vertex `1`. -/
lemma exists_equiv_fin_three_eq_sign {α : Type*} (H : SimpleGraph α) [DecidableRel H.Adj]
    (e₀ : Fin 3 ≃ α) :
    ∃ e : Fin 3 ≃ α,
      adjMatrixOfEquiv H e 0 2 = adjMatrixOfEquiv H e 1 2 := by
  by_cases h01 : adjMatrixOfEquiv H e₀ 0 2 = adjMatrixOfEquiv H e₀ 1 2
  · exact ⟨e₀, h01⟩
  · by_cases h02 : adjMatrixOfEquiv H e₀ 0 1 = adjMatrixOfEquiv H e₀ 1 2
    · refine ⟨(Equiv.swap (1 : Fin 3) 2).trans e₀, ?_⟩
      change adjMatrixOfEquiv H e₀ 0 1 = adjMatrixOfEquiv H e₀ 2 1
      rw [adjMatrixOfEquiv_symm H e₀ 2 1, h02]
    · refine ⟨(Equiv.swap (0 : Fin 3) 2).trans e₀, ?_⟩
      change adjMatrixOfEquiv H e₀ 2 0 = adjMatrixOfEquiv H e₀ 1 0
      rw [adjMatrixOfEquiv_symm H e₀ 2 0, adjMatrixOfEquiv_symm H e₀ 1 0]
      revert h01 h02
      generalize adjMatrixOfEquiv H e₀ 0 2 = a
      generalize adjMatrixOfEquiv H e₀ 1 2 = b
      generalize adjMatrixOfEquiv H e₀ 0 1 = c
      cases a <;> cases b <;> cases c <;> decide

/-- Polynomial capacity bound `n ≤ 6 * K ^ 4` for any 3-vertex pattern graph `H`. -/
theorem poly_bound_of_card_eq_three {α : Type*} [Fintype α] [DecidableEq α]
    (H : SimpleGraph α) [DecidableRel H.Adj] (hcard : Fintype.card α = 3)
    (n : ℕ) (G : SimpleGraph (Fin n)) (hfree : ¬∃ g : α ↪ Fin n, H = G.comap g) :
    n ≤ 6 * (max (alphaSet G Finset.univ) (omegaSet G Finset.univ)) ^ 4 := by
  obtain ⟨e, he⟩ := exists_equiv_fin_three_eq_sign H (Fintype.equivFinOfCardEq hcard).symm
  let Ustar : Finset (Fin n) := Finset.univ
  let K := max (alphaSet G Ustar) (omegaSet G Ustar)
  let σ := adjMatrixOfEquiv H e
  let b := σ 0 2
  have hb1 : σ 1 2 = b := he.symm
  have hdeg : ∀ u : Fin n, (neighSign G b Ustar u).card ≤ K + 1 := by
    intro u
    have herase : (neighSign G b (Ustar.erase u) u).card ≤ K := by
      by_contra! hgt
      have hst : stableNumSign G (σ 0 1) (neighSign G b (Ustar.erase u) u) ≤ K :=
        stableNumSign_le_max_alpha_omega G (Finset.subset_univ _) (σ 0 1)
      obtain ⟨v₀, hv₀, v₁, hv₁, hne01, hadj01⟩ :=
        exists_ne_adjSign_of_card_gt_stableNumSign (σ 0 1) (hst.trans_lt hgt)
      simp only [neighSign, Finset.mem_filter, Finset.mem_erase] at hv₀ hv₁
      let B : Fin 3 → Finset (Fin n) := ![{v₀}, {v₁}, {u}]
      have hBdisj : ∀ i j : Fin 3, i ≠ j → Disjoint (B i) (B j) := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
        · exact Finset.disjoint_singleton.mpr hne01
        · exact Finset.disjoint_singleton.mpr hv₀.1.1
        · exact Finset.disjoint_singleton.mpr hne01.symm
        · exact Finset.disjoint_singleton.mpr hv₁.1.1
        · exact Finset.disjoint_singleton.mpr hv₀.1.1.symm
        · exact Finset.disjoint_singleton.mpr hv₁.1.1.symm
      apply not_hasRainbowCopy_of_no_comap H G e hBdisj hfree
      refine ⟨![v₀, v₁, u], ?_, ?_⟩
      · intro i
        fin_cases i <;> simp [B]
      · intro i j
        fin_cases i <;> fin_cases j <;> intro hij <;> try exact absurd hij (by decide)
        · exact hadj01
        · exact adjSign_symm hv₀.2
        · change adjSign G (σ 1 2) v₁ u
          rw [hb1]
          exact adjSign_symm hv₁.2
    have hsub : neighSign G b Ustar u ⊆ insert u (neighSign G b (Ustar.erase u) u) := by
      intro v hv
      by_cases hvu : v = u
      · subst hvu
        exact Finset.mem_insert_self v _
      · simp only [neighSign, Finset.mem_insert, Finset.mem_filter, Finset.mem_erase] at hv ⊢
        exact Or.inr ⟨⟨hvu, hv.1⟩, hv.2⟩
    have hcard_ins : (neighSign G b Ustar u).card ≤ (neighSign G b (Ustar.erase u) u).card + 1 :=
      (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    omega
  by_cases hn0 : n = 0
  · omega
  · have hU_ne : Ustar.Nonempty := Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by omega))
    have hK1 : 1 ≤ K := (alphaSet_pos hU_ne).trans (le_max_left _ _)
    let t := kappaSet G Ustar + 1
    let W' := K * (K + 1) + 1
    have hlt_tW : n < t * W' := by
      by_contra! hge
      have hge' : t * W' ≤ Ustar.card := by simpa [Ustar] using hge
      obtain ⟨R, hR⟩ := exists_isBlockade_of_card_ge t hge'
      have hdegR : ∀ s₁ s₂ : Fin t, s₁ < s₂ → ∀ u ∈ R s₁, (neighSign G b (R s₂) u).card ≤ K + 1 := by
        intro s₁ s₂ _ u _
        have hsub : neighSign G b (R s₂) u ⊆ neighSign G b Ustar u :=
          Finset.filter_subset_filter _ (hR.1 s₂)
        exact (Finset.card_le_card hsub).trans (hdeg u)
      have hcrit : ∀ X ⊆ Ustar, 1 ≤ X.card → 1 ≤ kappaSet G X := by
        intro X _ hX
        have hne : X.Nonempty := Finset.card_pos.mp hX
        exact Nat.mul_pos (alphaSet_pos hne) (omegaSet_pos hne)
      have hchain := kappaSet_bottomUp_chain t b hR hdegR le_rfl hcrit
      have hsub : Finset.univ.biUnion R ⊆ Ustar := by
        intro v hv
        obtain ⟨i, _, hvi⟩ := Finset.mem_biUnion.mp hv
        exact hR.1 i hvi
      have hle_kap := hchain.trans (kappaSet_mono hsub)
      dsimp [t] at hle_kap
      omega
    have hkap_le : kappaSet G Ustar ≤ K * K :=
      Nat.mul_le_mul (le_max_left _ _) (le_max_right _ _)
    have ht_le : t ≤ K * K + 1 := by omega
    have hmul : t * W' ≤ (K * K + 1) * (K * (K + 1) + 1) :=
      Nat.mul_le_mul_right W' ht_le
    change n ≤ 6 * K ^ 4
    have h1 : K ≤ K * K := Nat.le_mul_of_pos_left K hK1
    have h2 : K * K + 1 ≤ 2 * (K * K) := by omega
    have h3 : K * (K + 1) + 1 ≤ 3 * (K * K) := by
      have : K * (K + 1) = K * K + K := by ring
      omega
    have hpoly : (K * K + 1) * (K * (K + 1) + 1) ≤ 6 * K ^ 4 := by
      calc
        (K * K + 1) * (K * (K + 1) + 1) ≤ (2 * (K * K)) * (3 * (K * K)) := Nat.mul_le_mul h2 h3
        _ = 6 * K ^ 4 := by ring
    omega

theorem poly_bound_of_card_eq_zero {α : Type*} [Fintype α] [DecidableEq α]
    (H : SimpleGraph α) (hcard : Fintype.card α = 0)
    (n : ℕ) (G : SimpleGraph (Fin n)) (hfree : ¬∃ g : α ↪ Fin n, H = G.comap g) :
    n ≤ 6 * (max (alphaSet G Finset.univ) (omegaSet G Finset.univ)) ^ 4 := by
  have : IsEmpty α := Fintype.card_eq_zero_iff.mp hcard
  exfalso
  apply hfree
  refine ⟨Function.Embedding.ofIsEmpty, ?_⟩
  ext a
  exact isEmptyElim a

theorem poly_bound_of_card_eq_one {α : Type*} [Fintype α] [DecidableEq α]
    (H : SimpleGraph α) (hcard : Fintype.card α = 1)
    (n : ℕ) (G : SimpleGraph (Fin n)) (hfree : ¬∃ g : α ↪ Fin n, H = G.comap g) :
    n ≤ 6 * (max (alphaSet G Finset.univ) (omegaSet G Finset.univ)) ^ 4 := by
  by_cases hn0 : n = 0
  · omega
  · have : Subsingleton α := Fintype.card_le_one_iff_subsingleton.mp hcard.le
    exfalso
    apply hfree
    refine ⟨⟨fun _ => ⟨0, by omega⟩, fun a b _ => Subsingleton.elim a b⟩, ?_⟩
    ext a b
    rcases Subsingleton.elim a b with rfl
    simp [SimpleGraph.irrefl]

theorem poly_bound_of_card_eq_two {α : Type*} [Fintype α] [DecidableEq α]
    (H : SimpleGraph α) [DecidableRel H.Adj] (hcard : Fintype.card α = 2)
    (n : ℕ) (G : SimpleGraph (Fin n)) (hfree : ¬∃ g : α ↪ Fin n, H = G.comap g) :
    n ≤ 6 * (max (alphaSet G Finset.univ) (omegaSet G Finset.univ)) ^ 4 := by
  let e : Fin 2 ≃ α := (Fintype.equivFinOfCardEq hcard).symm
  let Ustar : Finset (Fin n) := Finset.univ
  let K := max (alphaSet G Ustar) (omegaSet G Ustar)
  let σ := adjMatrixOfEquiv H e
  have hnK : n ≤ K := by
    by_contra! hgt
    have hst : stableNumSign G (σ 0 1) Ustar ≤ K :=
      stableNumSign_le_max_alpha_omega G (Finset.subset_univ _) (σ 0 1)
    have hgt' : stableNumSign G (σ 0 1) Ustar < Ustar.card := by
      simpa [Ustar] using hst.trans_lt hgt
    obtain ⟨v₀, _, v₁, _, hne, hadj⟩ :=
      exists_ne_adjSign_of_card_gt_stableNumSign (σ 0 1) hgt'
    let B : Fin 2 → Finset (Fin n) := ![{v₀}, {v₁}]
    have hBdisj : ∀ i j : Fin 2, i ≠ j → Disjoint (B i) (B j) := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
      · exact Finset.disjoint_singleton.mpr hne
      · exact Finset.disjoint_singleton.mpr hne.symm
    apply not_hasRainbowCopy_of_no_comap H G e hBdisj hfree
    refine ⟨![v₀, v₁], ?_, ?_⟩
    · intro i
      fin_cases i <;> simp [B]
    · intro i j
      fin_cases i <;> fin_cases j <;> intro hij <;> try exact absurd hij (by decide)
      exact hadj
  by_cases hn0 : n = 0
  · omega
  · have hU_ne : Ustar.Nonempty := Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by omega))
    have hK1 : 1 ≤ K := (alphaSet_pos hU_ne).trans (le_max_left _ _)
    have hK4 : K ≤ K ^ 4 := Nat.le_self_pow (by omega) K
    change n ≤ 6 * K ^ 4
    omega

theorem poly_bound_of_card_le_three {α : Type*} [Fintype α] [DecidableEq α]
    (H : SimpleGraph α) [DecidableRel H.Adj] (hcard : Fintype.card α ≤ 3)
    (n : ℕ) (G : SimpleGraph (Fin n)) (hfree : ¬∃ g : α ↪ Fin n, H = G.comap g) :
    n ≤ 6 * (max (alphaSet G Finset.univ) (omegaSet G Finset.univ)) ^ 4 := by
  have hcases : Fintype.card α = 0 ∨ Fintype.card α = 1 ∨ Fintype.card α = 2 ∨ Fintype.card α = 3 := by
    omega
  rcases hcases with h0 | h1 | h2 | h3
  · exact poly_bound_of_card_eq_zero H h0 n G hfree
  · exact poly_bound_of_card_eq_one H h1 n G hfree
  · exact poly_bound_of_card_eq_two H h2 n G hfree
  · exact poly_bound_of_card_eq_three H h3 n G hfree

/-- `G` contains an induced copy of `H` inside `U : Finset V`. -/
def HasSubsetCopy {α : Type*} (H : SimpleGraph α) (G : SimpleGraph V) (U : Finset V) : Prop :=
  ∃ g : α ↪ V, (∀ a : α, g a ∈ U) ∧ H = G.comap g

/-- Base case of subset polynomial capacity bound for 1-vertex graphs `SimpleGraph (Fin 1)`. -/
theorem subset_poly_bound_fin_one (H : SimpleGraph (Fin 1)) (G : SimpleGraph V) (U : Finset V)
    (hfree : ¬HasSubsetCopy H G U) :
    U.card ≤ 1 * (max (alphaSet G U) (omegaSet G U)) ^ 1 := by
  by_cases hne : U.Nonempty
  · obtain ⟨u, hu⟩ := hne
    exfalso
    apply hfree
    refine ⟨⟨fun _ => u, fun i j _ => Subsingleton.elim i j⟩, fun _ => hu, ?_⟩
    ext i j
    rcases Subsingleton.elim i j with rfl
    simp [SimpleGraph.irrefl]
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    simp [hne]

/-- Inductive Universal/Isolated Vertex Extension Theorem (`subset_poly_bound_snoc`):
If vertex `Fin.last r` of `H : SimpleGraph (Fin (r + 1))` has the same adjacency sign `b : Bool`
to all `i : Fin r`, and the induced subgraph `H.comap Fin.castSuccEmb` on `Fin r` satisfies a
subset polynomial capacity bound with constants `(C, M)` (`1 ≤ C`, `1 ≤ M`), then `H` satisfies
the subset polynomial capacity bound with constants `(6 * C, M + 3)`. -/
theorem subset_poly_bound_snoc {r C M : ℕ} (hC : 1 ≤ C)
    (H : SimpleGraph (Fin (r + 1))) [DecidableRel H.Adj] (b : Bool)
    (hb : ∀ i : Fin r, decide (H.Adj i.castSucc (Fin.last r)) = b)
    (G : SimpleGraph V)
    (hIH : ∀ U : Finset V, ¬HasSubsetCopy (H.comap Fin.castSuccEmb) G U →
      U.card ≤ C * (max (alphaSet G U) (omegaSet G U)) ^ M)
    (Ustar : Finset V) (hfree : ¬HasSubsetCopy H G Ustar) :
    Ustar.card ≤ (6 * C) * (max (alphaSet G Ustar) (omegaSet G Ustar)) ^ (M + 3) := by
  let K := max (alphaSet G Ustar) (omegaSet G Ustar)
  let Δ := C * K ^ M + 1
  have hdeg : ∀ u ∈ Ustar, (neighSign G b Ustar u).card ≤ Δ := by
    intro u hu
    let U_u := neighSign G b (Ustar.erase u) u
    have hU_u_sub : U_u ⊆ Ustar :=
      (neighSign_subset G b (Ustar.erase u) u).trans (Finset.erase_subset u Ustar)
    have hfree_u : ¬HasSubsetCopy (H.comap Fin.castSuccEmb) G U_u := by
      rintro ⟨g', hg'U, hg'eq⟩
      apply hfree
      let f : Fin (r + 1) → V := Fin.snoc g' u
      have hfinj : Function.Injective f := by
        intro i j
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · refine Fin.lastCases (fun _ => rfl) (fun j' heq => ?_) j
          simp only [f, Fin.snoc_last, Fin.snoc_castSucc] at heq
          have hj_mem := hg'U j'
          simp only [U_u, neighSign, Finset.mem_filter, Finset.mem_erase] at hj_mem
          exact absurd heq.symm hj_mem.1.1
        · refine Fin.lastCases (fun heq => ?_) (fun j' heq => ?_) j
          · simp only [f, Fin.snoc_last, Fin.snoc_castSucc] at heq
            have hi_mem := hg'U i'
            simp only [U_u, neighSign, Finset.mem_filter, Finset.mem_erase] at hi_mem
            exact absurd heq hi_mem.1.1
          · simp only [f, Fin.snoc_castSucc] at heq
            exact congrArg Fin.castSucc (g'.injective heq)
      refine ⟨⟨f, hfinj⟩, ?_, ?_⟩
      · intro i
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · simpa [f] using hu
        · simpa [f] using hU_u_sub (hg'U i')
      · ext i j
        simp only [SimpleGraph.comap_adj, Function.Embedding.coeFn_mk]
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · refine Fin.lastCases ?_ (fun j' => ?_) j
          · simp [SimpleGraph.irrefl]
          · simp only [f, Fin.snoc_last, Fin.snoc_castSucc]
            have hj_mem := hg'U j'
            simp only [U_u, neighSign, Finset.mem_filter] at hj_mem
            have hadj := hj_mem.2
            rw [← hb j'] at hadj
            rw [H.adj_comm]
            by_cases hH : H.Adj j'.castSucc (Fin.last r) <;>
              simp [adjSign, hH] at hadj ⊢ <;> exact hadj
        · refine Fin.lastCases ?_ (fun j' => ?_) j
          · simp only [f, Fin.snoc_last, Fin.snoc_castSucc]
            have hi_mem := hg'U i'
            simp only [U_u, neighSign, Finset.mem_filter] at hi_mem
            have hadj := adjSign_symm hi_mem.2
            rw [← hb i'] at hadj
            by_cases hH : H.Adj i'.castSucc (Fin.last r) <;>
              simp [adjSign, hH] at hadj ⊢ <;> exact hadj
          · simp only [f, Fin.snoc_castSucc]
            have h := SimpleGraph.ext_iff.mp hg'eq
            have hij := congrFun (congrFun h i') j'
            simpa [SimpleGraph.comap_adj] using hij
    have hcard_u : U_u.card ≤ C * (max (alphaSet G U_u) (omegaSet G U_u)) ^ M :=
      hIH U_u hfree_u
    have hK_u : max (alphaSet G U_u) (omegaSet G U_u) ≤ K :=
      max_le_max (alphaSet_mono hU_u_sub) (omegaSet_mono hU_u_sub)
    have hKM : (max (alphaSet G U_u) (omegaSet G U_u)) ^ M ≤ K ^ M :=
      Nat.pow_le_pow_left hK_u M
    have hcard_u' : U_u.card ≤ C * K ^ M :=
      hcard_u.trans (Nat.mul_le_mul_left C hKM)
    have hsub : neighSign G b Ustar u ⊆ insert u U_u := by
      intro v hv
      by_cases hvu : v = u
      · subst hvu
        exact Finset.mem_insert_self v _
      · simp only [U_u, neighSign, Finset.mem_insert, Finset.mem_filter, Finset.mem_erase] at hv ⊢
        exact Or.inr ⟨⟨hvu, hv.1⟩, hv.2⟩
    have hcard_ins : (neighSign G b Ustar u).card ≤ U_u.card + 1 :=
      (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    omega
  by_cases hU_ne : Ustar.Nonempty
  · have hK1 : 1 ≤ K := (alphaSet_pos hU_ne).trans (le_max_left _ _)
    let t := kappaSet G Ustar + 1
    let W' := K * Δ + 1
    have hlt_tW : Ustar.card < t * W' := by
      by_contra! hge
      obtain ⟨R, hR⟩ := exists_isBlockade_of_card_ge t hge
      have hdegR : ∀ s₁ s₂ : Fin t, s₁ < s₂ → ∀ u ∈ R s₁, (neighSign G b (R s₂) u).card ≤ Δ := by
        intro s₁ s₂ _ u hu
        have hsub : neighSign G b (R s₂) u ⊆ neighSign G b Ustar u :=
          Finset.filter_subset_filter _ (hR.1 s₂)
        exact (Finset.card_le_card hsub).trans (hdeg u (hR.1 s₁ hu))
      have hcrit : ∀ X ⊆ Ustar, 1 ≤ X.card → 1 ≤ kappaSet G X := by
        intro X _ hX
        have hne : X.Nonempty := Finset.card_pos.mp hX
        exact Nat.mul_pos (alphaSet_pos hne) (omegaSet_pos hne)
      have hchain := kappaSet_bottomUp_chain t b hR hdegR le_rfl hcrit
      have hsub : Finset.univ.biUnion R ⊆ Ustar := by
        intro v hv
        obtain ⟨i, _, hvi⟩ := Finset.mem_biUnion.mp hv
        exact hR.1 i hvi
      have hle_kap := hchain.trans (kappaSet_mono hsub)
      dsimp [t] at hle_kap
      omega
    have hkap_le : kappaSet G Ustar ≤ K * K :=
      Nat.mul_le_mul (le_max_left _ _) (le_max_right _ _)
    have ht_le : t ≤ K * K + 1 := by omega
    have hmul : t * W' ≤ (K * K + 1) * (K * (C * K ^ M + 1) + 1) :=
      Nat.mul_le_mul_right W' ht_le
    change Ustar.card ≤ (6 * C) * K ^ (M + 3)
    have hKM1 : 1 ≤ K ^ M := Nat.one_le_pow M K hK1
    have hCKM : 1 ≤ C * K ^ M := Nat.mul_pos hC hKM1
    have h1 : K * K + 1 ≤ 2 * (K * K) := by
      have : 1 ≤ K * K := Nat.mul_pos hK1 hK1
      omega
    have h2 : K * (C * K ^ M + 1) + 1 ≤ 3 * C * K ^ (M + 1) := by
      have hexp1 : K ^ (M + 1) = K * K ^ M := by ring
      have hexp2 : K * (C * K ^ M + 1) = C * (K * K ^ M) + K := by ring
      have hK_le : K ≤ C * (K * K ^ M) := by
        calc
          K = 1 * (K * 1) := by ring
          _ ≤ C * (K * K ^ M) := Nat.mul_le_mul hC (Nat.mul_le_mul_left K hKM1)
      have h1_le : 1 ≤ C * (K * K ^ M) := le_trans hK1 hK_le
      have hexp3 : 3 * C * (K * K ^ M) =
          C * (K * K ^ M) + C * (K * K ^ M) + C * (K * K ^ M) := by ring
      rw [hexp1]
      omega
    have hpoly : (K * K + 1) * (K * (C * K ^ M + 1) + 1) ≤ (6 * C) * K ^ (M + 3) := by
      calc
        (K * K + 1) * (K * (C * K ^ M + 1) + 1)
          ≤ (2 * (K * K)) * (3 * C * K ^ (M + 1)) := Nat.mul_le_mul h1 h2
        _ = (6 * C) * K ^ (M + 3) := by ring
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hU_ne
    simp [hU_ne]

/-- Inductive characterization of threshold graphs on `Fin r` (graphs constructible by
iteratively adding isolated or dominating vertices). -/
inductive IsThresholdGraph : ∀ {r : ℕ}, SimpleGraph (Fin r) → Prop
  | zero (H : SimpleGraph (Fin 0)) : IsThresholdGraph H
  | one (H : SimpleGraph (Fin 1)) : IsThresholdGraph H
  | snoc {r : ℕ} (H : SimpleGraph (Fin (r + 1))) [DecidableRel H.Adj] (b : Bool)
      (hb : ∀ i : Fin r, decide (H.Adj i.castSucc (Fin.last r)) = b)
      (hprev : IsThresholdGraph (H.comap Fin.castSuccEmb)) : IsThresholdGraph H

/-- Every threshold graph `H : SimpleGraph (Fin r)` satisfies a subset polynomial capacity bound
`U.card ≤ 6 ^ r * K ^ (3 * r + 1)` on every `H`-free subset `U ⊆ V`. -/
theorem subset_poly_bound_of_isThresholdGraph {r : ℕ} {H : SimpleGraph (Fin r)}
    (hth : IsThresholdGraph H) (G : SimpleGraph V) :
    ∀ U : Finset V, ¬HasSubsetCopy H G U →
      U.card ≤ 6 ^ r * (max (alphaSet G U) (omegaSet G U)) ^ (3 * r + 1) := by
  induction hth with
  | zero H₀ =>
    intro U hfree
    exfalso
    apply hfree
    refine ⟨Function.Embedding.ofIsEmpty, fun i => isEmptyElim i, ?_⟩
    ext i
    exact isEmptyElim i
  | one H₁ =>
    intro U hfree
    by_cases hU : U.Nonempty
    · obtain ⟨u, hu⟩ := hU
      have h1 := subset_poly_bound_fin_one H₁ G U hfree
      have hK1 : 1 ≤ max (alphaSet G U) (omegaSet G U) :=
        (alphaSet_pos ⟨u, hu⟩).trans (le_max_left _ _)
      have hpow : (max (alphaSet G U) (omegaSet G U)) ^ 1 ≤
          (max (alphaSet G U) (omegaSet G U)) ^ (3 * 1 + 1) :=
        Nat.pow_le_pow_right hK1 (by omega)
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hU
      simp [hU]
  | @snoc r' H' _ b hb _ ih =>
    intro U hfree
    have hC : 1 ≤ 6 ^ r' := Nat.one_le_pow r' 6 (by omega)
    have hstep := subset_poly_bound_snoc hC H' b hb G ih U hfree
    have hexpC : 6 * 6 ^ r' = 6 ^ (r' + 1) := by ring
    have hexpM : (3 * r' + 1) + 3 = 3 * (r' + 1) + 1 := by ring
    rwa [hexpC, hexpM] at hstep

/-- Every empty graph `⊥ : SimpleGraph (Fin r)` is a threshold graph. -/
theorem isThresholdGraph_bot : ∀ r : ℕ, IsThresholdGraph (⊥ : SimpleGraph (Fin r))
  | 0 => IsThresholdGraph.zero ⊥
  | r + 1 => IsThresholdGraph.snoc ⊥ false (fun _ => rfl) (isThresholdGraph_bot r)

/-- Every complete graph `⊤ : SimpleGraph (Fin r)` is a threshold graph. -/
theorem isThresholdGraph_top : ∀ r : ℕ, IsThresholdGraph (⊤ : SimpleGraph (Fin r))
  | 0 => IsThresholdGraph.zero ⊤
  | r + 1 => by
    have hcomap : (⊤ : SimpleGraph (Fin (r + 1))).comap Fin.castSuccEmb = ⊤ := by
      ext i j
      simp
    refine IsThresholdGraph.snoc ⊤ true
      (fun i => decide_eq_true (Fin.castSucc_ne_last i)) ?_
    rw [hcomap]
    exact isThresholdGraph_top r

/-- Transfer of `subset_poly_bound_of_isThresholdGraph` along any equivalence `e : Fin r ≃ α`. -/
theorem poly_bound_of_equiv_isThresholdGraph {α : Type*} [Fintype α] [DecidableEq α]
    {r : ℕ} (H : SimpleGraph α) (e : Fin r ≃ α)
    (hth : IsThresholdGraph (H.comap e.toEmbedding))
    (n : ℕ) (G : SimpleGraph (Fin n)) (hfree : ¬∃ g : α ↪ Fin n, H = G.comap g) :
    n ≤ 6 ^ r * (max (alphaSet G Finset.univ) (omegaSet G Finset.univ)) ^ (3 * r + 1) := by
  have hsub : ¬HasSubsetCopy (H.comap e.toEmbedding) G Finset.univ := by
    rintro ⟨g', _, hg'eq⟩
    apply hfree
    refine ⟨e.symm.toEmbedding.trans g', ?_⟩
    ext a b
    have h := SimpleGraph.ext_iff.mp hg'eq
    have hab := congrFun (congrFun h (e.symm a)) (e.symm b)
    simpa [SimpleGraph.comap_adj] using hab
  simpa using subset_poly_bound_of_isThresholdGraph hth G Finset.univ hsub

/-- The induced independence number of `Gᶜ` on `U` equals the induced clique number of `G` on `U`. -/
lemma alphaSet_compl (G : SimpleGraph V) (U : Finset V) :
    alphaSet Gᶜ U = omegaSet G U := by
  unfold alphaSet omegaSet
  simp

/-- The induced clique number of `Gᶜ` on `U` equals the induced independence number of `G` on `U`. -/
lemma omegaSet_compl (G : SimpleGraph V) (U : Finset V) :
    omegaSet Gᶜ U = alphaSet G U := by
  unfold alphaSet omegaSet
  simp

/-- Complement invariance of `max (alphaSet G U) (omegaSet G U)`. -/
lemma max_alphaSet_omegaSet_compl (G : SimpleGraph V) (U : Finset V) :
    max (alphaSet Gᶜ U) (omegaSet Gᶜ U) = max (alphaSet G U) (omegaSet G U) := by
  rw [alphaSet_compl, omegaSet_compl, max_comm]

/-- Complement invariance of polynomial capacity bounds. -/
theorem poly_bound_compl {α : Type*} [Fintype α] [DecidableEq α]
    {H : SimpleGraph α} {C M : ℕ}
    (hpoly : ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      (¬∃ g : α ↪ Fin n, H = G.comap g) →
      n ≤ C * (max (alphaSet G Finset.univ) (omegaSet G Finset.univ)) ^ M)
    (n : ℕ) (G : SimpleGraph (Fin n)) (hfree : ¬∃ g : α ↪ Fin n, Hᶜ = G.comap g) :
    n ≤ C * (max (alphaSet G Finset.univ) (omegaSet G Finset.univ)) ^ M := by
  rw [← max_alphaSet_omegaSet_compl G Finset.univ]
  apply hpoly n Gᶜ
  rintro ⟨g, hg⟩
  apply hfree
  refine ⟨g, ?_⟩
  ext a b
  have h := SimpleGraph.ext_iff.mp hg
  have hab := congrFun (congrFun h a) b
  simp only [SimpleGraph.compl_adj, SimpleGraph.comap_adj, g.injective.ne_iff] at hab ⊢
  rw [hab]
  exact ⟨fun ⟨hne, hnot⟩ => Classical.not_not.mp (fun hG => hnot ⟨hne, hG⟩),
    fun hG => ⟨g.injective.ne_iff.mp (G.ne_of_adj hG), fun ⟨_, hnG⟩ => hnG hG⟩⟩

/-- Hereditary closure of polynomial capacity bounds under induced subgraphs (`H₁ = H₂.comap e`). -/
theorem poly_bound_of_comap {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {H₁ : SimpleGraph α} {H₂ : SimpleGraph β} (e : α ↪ β) (he : H₁ = H₂.comap e)
    {C M : ℕ}
    (hpoly : ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      (¬∃ g : β ↪ Fin n, H₂ = G.comap g) →
      n ≤ C * (max (alphaSet G Finset.univ) (omegaSet G Finset.univ)) ^ M)
    (n : ℕ) (G : SimpleGraph (Fin n)) (hfree : ¬∃ g : α ↪ Fin n, H₁ = G.comap g) :
    n ≤ C * (max (alphaSet G Finset.univ) (omegaSet G Finset.univ)) ^ M := by
  apply hpoly n G
  rintro ⟨g, rfl⟩
  exact hfree ⟨e.trans g, he⟩

/-- The induced 4-cycle graph `C₄` (`K_{2,2}`) on `Fin 4`, with bipartition `{0, 1}` and `{2, 3}`. -/
def cycleFour : SimpleGraph (Fin 4) where
  Adj i j := (i.val < 2 ∧ 2 ≤ j.val) ∨ (j.val < 2 ∧ 2 ≤ i.val)
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun i h => by omega⟩

@[simp]
lemma cycleFour_adj (i j : Fin 4) :
    cycleFour.Adj i j ↔ (i.val < 2 ∧ 2 ≤ j.val) ∨ (j.val < 2 ∧ 2 ≤ i.val) :=
  Iff.rfl

/-- In any `C₄`-free subset `U ⊆ V`, for any two non-adjacent vertices `u ≠ v` in `U`,
their common neighborhood `commonNeigh G U u v` is a clique in `G`. -/
lemma isClique_commonNeigh_of_not_hasSubsetCopy_cycleFour {G : SimpleGraph V} {U : Finset V}
    (hfree : ¬HasSubsetCopy cycleFour G U) {u v : V}
    (huU : u ∈ U) (hvU : v ∈ U) (huv : u ≠ v) (hnuv : ¬G.Adj u v) :
    G.IsClique ((commonNeigh G U u v) : Set V) := by
  intro x hx y hy hxy
  simp only [commonNeigh, Finset.mem_coe, Finset.mem_filter] at hx hy
  rcases hx with ⟨hxU, hxu, hxv⟩
  rcases hy with ⟨hyU, hyu, hyv⟩
  by_contra hnxy
  have hvu : v ≠ u := huv.symm
  have hnvu : ¬G.Adj v u := fun h => hnuv h.symm
  have hyx : y ≠ x := hxy.symm
  have hnyx : ¬G.Adj y x := fun h => hnxy h.symm
  have hux : u ≠ x := (G.ne_of_adj hxu).symm
  have hvx : v ≠ x := (G.ne_of_adj hxv).symm
  have huy : u ≠ y := (G.ne_of_adj hyu).symm
  have hvy : v ≠ y := (G.ne_of_adj hyv).symm
  let f : Fin 4 → V := ![u, v, x, y]
  have hfinj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [f] at hij <;>
      first | rfl | exact absurd hij huv | exact absurd hij hvu |
        exact absurd hij hux | exact absurd hij hvx | exact absurd hij huy |
        exact absurd hij hvy | exact absurd hij hux.symm | exact absurd hij hvx.symm |
        exact absurd hij huy.symm | exact absurd hij hvy.symm |
        exact absurd hij hxy | exact absurd hij hyx
  apply hfree
  refine ⟨⟨f, hfinj⟩, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [f, huU, hvU, hxU, hyU]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [cycleFour, f, SimpleGraph.irrefl, hnuv, hnvu, hnxy, hnyx,
        hxu, hxv, hyu, hyv, hxu.symm, hxv.symm, hyu.symm, hyv.symm]

/-- Subset polynomial capacity bound `U.card ≤ 3 * K ^ 3` for the 4-cycle `cycleFour` (`C₄`). -/
theorem subset_poly_bound_cycleFour (G : SimpleGraph V) (U : Finset V)
    (hfree : ¬HasSubsetCopy cycleFour G U) :
    U.card ≤ 3 * (max (alphaSet G U) (omegaSet G U)) ^ 3 := by
  obtain ⟨I, hIU, hIind, hIcard⟩ := exists_indepSet_card_eq_alphaSet G U
  have hcomm : ∀ u ∈ I, ∀ v ∈ I, u ≠ v → (commonNeigh G U u v).card ≤ omegaSet G U := by
    intro u hu v hv huv
    have hclq := isClique_commonNeigh_of_not_hasSubsetCopy_cycleFour hfree
      (hIU hu) (hIU hv) huv (hIind hu hv huv)
    exact card_le_omegaSet (Finset.filter_subset _ _) hclq
  have hbound := card_le_add_mul_of_commonNeigh_le hIU hIind hIcard hcomm
  let K := max (alphaSet G U) (omegaSet G U)
  have haK : alphaSet G U ≤ K := le_max_left _ _
  have hwK : omegaSet G U ≤ K := le_max_right _ _
  by_cases hU : U.Nonempty
  · have hK1 : 1 ≤ K := (alphaSet_pos hU).trans haK
    have hK2 : K ≤ K ^ 2 := Nat.le_self_pow (by omega) K
    have hK3 : K ^ 2 ≤ K ^ 3 := Nat.pow_le_pow_right hK1 (by omega)
    have hkap : kappaSet G U ≤ K ^ 2 := by
      unfold kappaSet
      rw [sq]
      exact Nat.mul_le_mul haK hwK
    have hmul : (alphaSet G U) ^ 2 * omegaSet G U ≤ K ^ 3 := by
      calc
        (alphaSet G U) ^ 2 * omegaSet G U ≤ K ^ 2 * K :=
          Nat.mul_le_mul (Nat.pow_le_pow_left haK 2) hwK
        _ = K ^ 3 := by ring
    change U.card ≤ 3 * K ^ 3
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hU
    simp [hU]

end Erdos61
