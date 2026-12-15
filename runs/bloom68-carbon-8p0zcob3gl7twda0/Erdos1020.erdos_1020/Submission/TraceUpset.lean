import Submission.HypergraphBridge
import Submission.BinomialBounds
import Submission.Shifting
import Submission.ColexShadow

/-!
# Outer `s`-Induction, Trace Decomposition on `Fin M`, and Master Reduction for Erdős Problem 1020

This file implements the complete outer reduction from the Erdős Matching Conjecture (`Erdos1020`)
to the codimension-one cross-layer bound `ALBound (r - 1) r s ((s + 1) * r - 1)`:

1. **Reduction 1 (`s`-induction via `F_after`)**:
   Given an `r`-uniform family `F_orig` on `Fin n` ($M = (s + 1)r - 1 < n$), for $1 \le q \le s$
   we define `F_after F_orig q` on `Fin (n - q)`:
   - `card_le_add_card_F_after`:
     `F_orig.card ≤ n.choose r - (n - q).choose r + (F_after F_orig q).card`.
   - `card_le_max_of_not_hasMatching_F_after`: if `¬ HasMatching (F_after F_orig q) (s - q + 1)` and
     EMC holds at `(r, s - q + 1, n - q)`, then by `quasiconvex_choose_bound`,
     `F_orig.card ≤ max (M.choose r) (n.choose r - (n - s).choose r)`.

2. **Reduction 2 (Trace Decomposition `T d` on `Fin M`)**:
   For $0 \le d \le r$, `traceFamily M F_orig d` (`T d`) collects the `d`-element traces of edges of
   `F_orig` on `{0, ..., M - 1}`:
   - `traceFamily_zero_eq_empty`: `traceFamily M F_orig 0 = ∅`.
   - `card_le_traceFamily_sum`:
     `F_orig.card ≤ (T r).card + ∑ a ∈ Finset.Ico 1 r, (T a).card * (n - M).choose (r - a)`.
   - `isALPair_traceFamily`: `IsALPair a r s M (T a) (T r)` for every $1 \le a \le r - 1$.
   - `shift_interval_mem_traceFamily_of_hasMatching_after` &
     `card_complFamily_filter_lt_of_hasMatching_after`: bonus consequence of
     `HasMatching (F_after F_orig s) 1` (`{s, ..., s + r - 1} ∈ T r`).

3. **Master Reduction Theorems**:
   - `emc_r_eq_two` (`card_le_max_of_r_eq_two`): Full unconditional Erdős–Gallai / EMC for $r = 2$,
     $0 < k$, $2k - 1 \le n$.
   - `emc_of_alBound_pred` / `emc_of_alBound_pred_lt` / `emc_of_alBound_codim_one`:
     Assuming the codimension-one cross-layer bound `ALBound (r' - 1) r' s' ((s' + 1) * r' - 1)` for
     $3 \le r' \le r$ and $1 \le s'$ (even only when `(complFamily r' G).card < (M' - s').choose r'`),
     EMC holds for all $1 \le r' \le r$, $0 < k$, and $r'k - 1 \le n$.
-/

namespace Erdos1020

/-- Finset upper-bound statement of the Erdős Matching Conjecture at `(r, k, n)`. -/
def EMCBound (r k n : ℕ) : Prop :=
  ∀ F : Finset (Finset (Fin n)), IsUniform F r → ¬ HasMatching F k →
    F.card ≤ max ((r * k - 1).choose r) (n.choose r - (n - k + 1).choose r)

/-
## General multi-element downward shifting helper
-/

/-- In a shifted family `F` on `Fin n`, if `E ∈ F`, `B.card = E.card`, and every element of `B \ E`
is strictly less than every element of `E \ B`, then `B ∈ F`. -/
theorem IsShifted.mem_of_forall_sdiff_lt {n : ℕ} {F : Finset (Finset (Fin n))}
    (hShift : IsShifted F) {E B : Finset (Fin n)} (hEF : E ∈ F) (hCard : B.card = E.card)
    (hLt : ∀ i ∈ B \ E, ∀ j ∈ E \ B, i < j) :
    B ∈ F := by
  suffices hAux : ∀ (m : ℕ) (E₀ : Finset (Fin n)), (E₀ \ B).card = m →
      E₀ ∈ F → B.card = E₀.card → (∀ i ∈ B \ E₀, ∀ j ∈ E₀ \ B, i < j) → B ∈ F from
    hAux (E \ B).card E rfl hEF hCard hLt
  intro m
  induction m with
  | zero =>
    intro E₀ hm hE₀F hCard₀ _
    have hSub : E₀ ⊆ B :=
      Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hm)
    have hEq : E₀ = B := Finset.eq_of_subset_of_card_le hSub (le_of_eq hCard₀)
    exact hEq ▸ hE₀F
  | succ m ih =>
    intro E₀ hm hE₀F hCard₀ hLt₀
    have hBEcard : (B \ E₀).card = m + 1 := by
      have h1 := Finset.card_sdiff_add_card_inter E₀ B
      have h2 := Finset.card_sdiff_add_card_inter B E₀
      rw [Finset.inter_comm B E₀] at h2
      omega
    rcases Finset.card_pos.mp (by omega : 0 < (B \ E₀).card) with ⟨i, hiBE⟩
    rcases Finset.card_pos.mp (by omega : 0 < (E₀ \ B).card) with ⟨j, hjEB⟩
    rcases Finset.mem_sdiff.mp hiBE with ⟨hiB, hiNotE⟩
    rcases Finset.mem_sdiff.mp hjEB with ⟨hjE, hjNotB⟩
    have hij : i < j := hLt₀ i hiBE j hjEB
    let E₁ := E₀.erase j ∪ {i}
    have hE₁F : E₁ ∈ F := hShift hE₀F hij hjE hiNotE
    have hCard₁ : B.card = E₁.card := by
      rw [hCard₀, (card_erase_union_singleton hjE hiNotE).symm]
    have hDiffEq : E₁ \ B = (E₀ \ B).erase j := by
      ext x
      simp only [E₁, Finset.mem_sdiff, Finset.mem_union, Finset.mem_erase, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hxne, hxE₀⟩ | rfl, hxNotB⟩
        · exact ⟨hxne, hxE₀, hxNotB⟩
        · exact False.elim (hxNotB hiB)
      · rintro ⟨hxne, hxE₀, hxNotB⟩
        exact ⟨Or.inl ⟨hxne, hxE₀⟩, hxNotB⟩
    have hm₁ : (E₁ \ B).card = m := by
      rw [hDiffEq]
      have := Finset.card_erase_add_one hjEB
      omega
    have hLt₁ : ∀ i' ∈ B \ E₁, ∀ j' ∈ E₁ \ B, i' < j' := by
      intro i' hi' j' hj'
      rcases Finset.mem_sdiff.mp hi' with ⟨hi'B, hi'NotE₁⟩
      have hi'NotE₀ : i' ∉ E₀ := by
        intro hi'E₀
        apply hi'NotE₁
        have hnej : i' ≠ j := fun h ↦ hjNotB (h ▸ hi'B)
        exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hnej, hi'E₀⟩)
      have hj'EB : j' ∈ E₀ \ B := Finset.mem_of_mem_erase (hDiffEq ▸ hj')
      exact hLt₀ i' (Finset.mem_sdiff.mpr ⟨hi'B, hi'NotE₀⟩) j' hj'EB
    exact ih E₁ hm₁ hE₁F hCard₁ hLt₁

/-
## 1. Reduction 1 (`s`-induction via `F_after`)
-/

/-- Order-preserving shift embedding `Fin (n - q) ↪ Fin n` sending `y ↦ y + q`. -/
def shiftUpEmb (n q : ℕ) : Fin (n - q) ↪ Fin n :=
  ⟨fun y ↦ ⟨y.val + q, by have := y.isLt; omega⟩,
   by
     intro y₁ y₂ h
     have hv : y₁.val + q = y₂.val + q := Fin.mk.inj h
     exact Fin.ext (by omega)⟩

@[simp]
lemma val_shiftUpEmb (n q : ℕ) (y : Fin (n - q)) :
    (shiftUpEmb n q y).val = y.val + q := rfl

/-- Given `F : Finset (Finset (Fin n))` and `q : ℕ`, `F_after F q` is the family of subsets on
`Fin (n - q)` whose `+ q`-shifted image in `{q, ..., n - 1}` belongs to `F`. -/
def F_after {n : ℕ} (F : Finset (Finset (Fin n))) (q : ℕ) : Finset (Finset (Fin (n - q))) :=
  (Finset.univ : Finset (Finset (Fin (n - q)))).filter (fun e ↦ e.map (shiftUpEmb n q) ∈ F)

@[simp]
theorem mem_F_after {n q : ℕ} {F : Finset (Finset (Fin n))} {e : Finset (Fin (n - q))} :
    e ∈ F_after F q ↔ e.map (shiftUpEmb n q) ∈ F := by
  simp [F_after]

theorem IsUniform.f_after {n r : ℕ} {F : Finset (Finset (Fin n))} (hUnif : IsUniform F r) (q : ℕ) :
    IsUniform (F_after F q) r := by
  intro e he
  have heF : e.map (shiftUpEmb n q) ∈ F := mem_F_after.mp he
  simpa using hUnif (e.map (shiftUpEmb n q)) heF

theorem image_F_after_eq_filter {n q : ℕ} (F : Finset (Finset (Fin n))) :
    (F_after F q).image (fun e ↦ e.map (shiftUpEmb n q)) =
      F.filter (fun E ↦ ∀ x ∈ E, q ≤ x.val) := by
  ext E
  simp only [Finset.mem_image, mem_F_after, Finset.mem_filter]
  constructor
  · rintro ⟨e, heF, rfl⟩
    refine ⟨heF, ?_⟩
    intro x hx
    rcases Finset.mem_map.mp hx with ⟨y, _, rfl⟩
    rw [val_shiftUpEmb]
    omega
  · rintro ⟨hEF, hGe⟩
    let e : Finset (Fin (n - q)) :=
      (Finset.univ : Finset (Fin (n - q))).filter (fun y ↦ shiftUpEmb n q y ∈ E)
    have hMap : e.map (shiftUpEmb n q) = E := by
      ext x
      simp only [e, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨y, hyE, rfl⟩
        exact hyE
      · intro hxE
        have hqx : q ≤ x.val := hGe x hxE
        let y₀ : Fin (n - q) := ⟨x.val - q, by omega⟩
        have hy₀x : shiftUpEmb n q y₀ = x := Fin.ext (by
          show (x.val - q) + q = x.val
          omega)
        exact ⟨y₀, by rwa [hy₀x], hy₀x⟩
    exact ⟨e, by rwa [hMap], hMap⟩

/-- Decomposition cardinality bound for `F_after`: for any `r`-uniform family `F` on `Fin n` and
`q ≤ n`, `F.card ≤ n.choose r - (n - q).choose r + (F_after F q).card`. -/
theorem card_le_add_card_F_after {n r q : ℕ} (hqn : q ≤ n) {F : Finset (Finset (Fin n))}
    (hUnif : IsUniform F r) :
    F.card ≤ n.choose r - (n - q).choose r + (F_after F q).card := by
  let U := (Finset.univ : Finset (Fin n)).powersetCard r
  let Vhigh := (Finset.univ : Finset (Fin n)).filter (fun x : Fin n ↦ q ≤ x.val)
  have hVhighCard : Vhigh.card = n - q := by
    have hPart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n))) (fun x : Fin n ↦ x.val < q)
    rw [card_filter_val_lt hqn, Finset.card_fin] at hPart
    have hEq : (Finset.univ : Finset (Fin n)).filter (fun x : Fin n ↦ ¬ x.val < q) = Vhigh := by
      ext x
      simp [Vhigh]
    rw [hEq] at hPart
    omega
  have hUhighEq : U.filter (fun E ↦ ∀ x ∈ E, q ≤ x.val) = Vhigh.powersetCard r := by
    ext E
    simp only [U, Vhigh, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    constructor
    · rintro ⟨hEc, hGe⟩
      exact ⟨fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ x, hGe x hx⟩, hEc⟩
    · rintro ⟨hSub, hEc⟩
      exact ⟨hEc, fun x hx ↦ (Finset.mem_filter.mp (hSub hx)).2⟩
  have hUlowCard : (U.filter (fun E ↦ ¬ ∀ x ∈ E, q ≤ x.val)).card =
      n.choose r - (n - q).choose r := by
    have hPart := Finset.card_filter_add_card_filter_not
      (s := U) (fun E ↦ ∀ x ∈ E, q ≤ x.val)
    rw [hUhighEq, Finset.card_powersetCard, hVhighCard] at hPart
    have hUcard : U.card = n.choose r := by simp [U]
    rw [hUcard] at hPart
    omega
  have hFPart := Finset.card_filter_add_card_filter_not
    (s := F) (fun E ↦ ∀ x ∈ E, q ≤ x.val)
  have hFlowSub : F.filter (fun E ↦ ¬ ∀ x ∈ E, q ≤ x.val) ⊆
      U.filter (fun E ↦ ¬ ∀ x ∈ E, q ≤ x.val) :=
    Finset.filter_subset_filter _ hUnif.subset_powersetCard_univ
  have hFlowCard : (F.filter (fun E ↦ ¬ ∀ x ∈ E, q ≤ x.val)).card ≤
      n.choose r - (n - q).choose r :=
    (Finset.card_le_card hFlowSub).trans (le_of_eq hUlowCard)
  have hMapInj : Function.Injective (fun e : Finset (Fin (n - q)) ↦ e.map (shiftUpEmb n q)) := by
    intro e₁ e₂ hEq
    ext y
    have := Finset.ext_iff.mp hEq (shiftUpEmb n q y)
    simpa using this
  have hFhighCard : (F.filter (fun E ↦ ∀ x ∈ E, q ≤ x.val)).card = (F_after F q).card := by
    rw [← image_F_after_eq_filter, Finset.card_image_of_injective _ hMapInj]
  omega

/-- Reduction 1 (`s`-induction step): if `HasMatching (F_after F_orig q) (s - q + 1)` fails for
some `1 ≤ q ≤ s` and EMC holds at `(r, s - q + 1, n - q)`, then
`F_orig.card ≤ max (((s + 1) * r - 1).choose r) (n.choose r - (n - s).choose r)`. -/
theorem card_le_max_of_not_hasMatching_F_after {n r s q : ℕ}
    (hr : 2 ≤ r) (hq1 : 1 ≤ q) (hqs : q ≤ s) (hn : (s + 1) * r - 1 ≤ n)
    {F_orig : Finset (Finset (Fin n))} (hUnif : IsUniform F_orig r)
    (hFail : ¬ HasMatching (F_after F_orig q) (s - q + 1))
    (hEMC : EMCBound r (s - q + 1) (n - q)) :
    F_orig.card ≤ max (((s + 1) * r - 1).choose r) (n.choose r - (n - s).choose r) := by
  have hsN : s < n := by
    have hsr : (s + 1) * 2 ≤ (s + 1) * r := Nat.mul_le_mul_left (s + 1) hr
    omega
  have hDecomp := card_le_add_card_F_after (by omega : q ≤ n) hUnif
  have hAfterBound := hEMC (F_after F_orig q) (hUnif.f_after q) hFail
  have hSubEq : (n - q) - (s - q + 1) + 1 = n - s := by omega
  have hMulComm : r * (s - q + 1) = (s - q + 1) * r := Nat.mul_comm _ _
  rw [hSubEq, hMulComm] at hAfterBound
  rcases max_choice (((s - q + 1) * r - 1).choose r) ((n - q).choose r - (n - s).choose r) with
      hMaxClique | hMaxStar
  · rw [hMaxClique] at hAfterBound
    have hQuasi := quasiconvex_choose_bound (by omega : 1 ≤ r) hq1 hqs hn
    exact (hDecomp.trans (Nat.add_le_add_left hAfterBound _)).trans hQuasi
  · rw [hMaxStar] at hAfterBound
    have hCh1 : (n - s).choose r ≤ (n - q).choose r := Nat.choose_le_choose r (by omega)
    have hCh2 : (n - q).choose r ≤ n.choose r := Nat.choose_le_choose r (by omega)
    have hStarCollapse : n.choose r - (n - q).choose r + ((n - q).choose r - (n - s).choose r) =
        n.choose r - (n - s).choose r := by omega
    calc
      F_orig.card ≤ n.choose r - (n - q).choose r + ((n - q).choose r - (n - s).choose r) :=
        hDecomp.trans (Nat.add_le_add_left hAfterBound _)
      _ = n.choose r - (n - s).choose r := hStarCollapse
      _ ≤ max (((s + 1) * r - 1).choose r) (n.choose r - (n - s).choose r) := le_max_right _ _

/-
## 2. Reduction 2 (Trace Decomposition `T d` on `Fin M`)
-/

private def prefixEmb {M n : ℕ} (hMn : M ≤ n) : Fin M ↪ Fin n :=
  ⟨fun x ↦ ⟨x.val, lt_of_lt_of_le x.isLt hMn⟩,
   by
     intro x₁ x₂ h
     exact Fin.ext (Fin.mk.inj h)⟩

@[simp]
private lemma val_prefixEmb {M n : ℕ} (hMn : M ≤ n) (x : Fin M) :
    (prefixEmb hMn x).val = x.val := rfl

/-- The trace of an edge `E : Finset (Fin n)` on `{0, ..., M - 1}`, viewed as a subset of
`Fin M`. -/
def traceSet {n : ℕ} (M : ℕ) (E : Finset (Fin n)) : Finset (Fin M) :=
  (Finset.univ : Finset (Fin M)).filter (fun x ↦ ∃ y ∈ E, y.val = x.val)

/-- The `d`-uniform trace family `T d` on `Fin M`: all `d`-element subsets of `Fin M` arising as
`traceSet M E` for some `E ∈ F`. -/
def traceFamily {n : ℕ} (M : ℕ) (F : Finset (Finset (Fin n))) (d : ℕ) :
    Finset (Finset (Fin M)) :=
  (F.image (traceSet M)).filter (fun A ↦ A.card = d)

theorem mem_traceFamily {n M d : ℕ} {F : Finset (Finset (Fin n))} {A : Finset (Fin M)} :
    A ∈ traceFamily M F d ↔ A.card = d ∧ ∃ E ∈ F, traceSet M E = A := by
  simp only [traceFamily, Finset.mem_filter, Finset.mem_image, and_comm]

theorem isUniform_traceFamily {n M d : ℕ} (F : Finset (Finset (Fin n))) :
    IsUniform (traceFamily M F d) d :=
  fun _ hA ↦ (mem_traceFamily.mp hA).1

private lemma mem_traceSet_iff {M n : ℕ} (hMn : M ≤ n) {E : Finset (Fin n)} {x : Fin M} :
    x ∈ traceSet M E ↔ prefixEmb hMn x ∈ E := by
  simp only [traceSet, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨y, hyE, hyx⟩
    have hEq : y = prefixEmb hMn x := Fin.ext hyx
    exact hEq ▸ hyE
  · intro hxE
    exact ⟨prefixEmb hMn x, hxE, rfl⟩

private lemma traceSet_map_prefixEmb {M n : ℕ} (hMn : M ≤ n) (B : Finset (Fin M)) :
    traceSet M (B.map (prefixEmb hMn)) = B := by
  ext x
  rw [mem_traceSet_iff hMn]
  simp

private lemma card_traceSet_eq_card_filter_lt {M n : ℕ} (hMn : M ≤ n) (E : Finset (Fin n)) :
    (traceSet M E).card = (E.filter (fun y ↦ y.val < M)).card := by
  have hMap : (traceSet M E).map (prefixEmb hMn) = E.filter (fun y ↦ y.val < M) := by
    ext y
    simp only [Finset.mem_map, mem_traceSet_iff hMn, Finset.mem_filter]
    constructor
    · rintro ⟨x, hxE, rfl⟩
      exact ⟨hxE, x.isLt⟩
    · rintro ⟨hyE, hylt⟩
      let x₀ : Fin M := ⟨y.val, hylt⟩
      have hx₀y : prefixEmb hMn x₀ = y := Fin.ext rfl
      exact ⟨x₀, by rwa [hx₀y], hx₀y⟩
  rw [← Finset.card_map (prefixEmb hMn), hMap]

theorem isShifted_traceFamily {n M d : ℕ} (hMn : M ≤ n) {F : Finset (Finset (Fin n))}
    (hShift : IsShifted F) :
    IsShifted (traceFamily M F d) := by
  intro A hA i j hij hjA hiA
  rcases mem_traceFamily.mp hA with ⟨hAc, E, hEF, rfl⟩
  have hjE : prefixEmb hMn j ∈ E := (mem_traceSet_iff hMn).mp hjA
  have hiE : prefixEmb hMn i ∉ E := fun h ↦ hiA ((mem_traceSet_iff hMn).mpr h)
  have hij' : prefixEmb hMn i < prefixEmb hMn j := hij
  let E' := E.erase (prefixEmb hMn j) ∪ {prefixEmb hMn i}
  have hE'F : E' ∈ F := hShift hEF hij' hjE hiE
  have hTraceEq : traceSet M E' = (traceSet M E).erase j ∪ {i} := by
    ext x
    simp only [mem_traceSet_iff hMn, E', Finset.mem_union, Finset.mem_erase,
      Finset.mem_singleton, ne_eq, (prefixEmb hMn).injective.eq_iff]
  rw [mem_traceFamily]
  exact ⟨(card_erase_union_singleton hjA hiA).trans hAc, E', hE'F, hTraceEq⟩

/-- `T 0 = ∅`: if `M = (s + 1) * r - 1 < n`, `1 ≤ r`, and `F_orig` is shifted, `r`-uniform, and
has no `(s + 1)`-matching, then no edge of `F_orig` avoids `{0, ..., M - 1}`. -/
theorem traceFamily_zero_eq_empty {n r s M : ℕ} (hr : 1 ≤ r)
    (hM : M = (s + 1) * r - 1) (hMn : M < n)
    {F_orig : Finset (Finset (Fin n))} (hUnif : IsUniform F_orig r) (hShift : IsShifted F_orig)
    (hNoMatch : ¬ HasMatching F_orig (s + 1)) :
    traceFamily M F_orig 0 = ∅ := by
  by_contra hNe
  rcases Finset.nonempty_iff_ne_empty.mpr hNe with ⟨A, hA⟩
  rcases mem_traceFamily.mp hA with ⟨hAc, E₀, hE₀F, hTrace⟩
  have hEmpty : A = ∅ := Finset.card_eq_zero.mp hAc
  rw [hEmpty] at hTrace
  have hE₀GeM : ∀ y ∈ E₀, M ≤ y.val := by
    intro y hy
    by_contra hlt
    rw [not_le] at hlt
    let x : Fin M := ⟨y.val, hlt⟩
    have hxMem : x ∈ traceSet M E₀ :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ x, y, hy, rfl⟩
    rw [hTrace] at hxMem
    exact Finset.notMem_empty x hxMem
  let block : ℕ → Finset (Fin n) := fun idx ↦
    (Finset.univ : Finset (Fin n)).filter (fun y ↦ idx * r ≤ y.val ∧ y.val < (idx + 1) * r)
  have hBlockCard : ∀ idx < s, (block idx).card = r := by
    intro idx hidx
    let A_hi := (Finset.univ : Finset (Fin n)).filter (fun y : Fin n ↦ y.val < (idx + 1) * r)
    let A_lo := (Finset.univ : Finset (Fin n)).filter (fun y : Fin n ↦ y.val < idx * r)
    have hLeHi : (idx + 1) * r ≤ M := by
      have : (idx + 1) * r + r ≤ (s + 1) * r := by
        rw [← Nat.succ_mul]
        exact Nat.mul_le_mul_right r (by omega)
      omega
    have hSub : A_lo ⊆ A_hi := fun y hy ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ y,
        lt_of_lt_of_le (Finset.mem_filter.mp hy).2
          (Nat.mul_le_mul_right r (Nat.le_succ idx))⟩
    have hDiff : A_hi \ A_lo = block idx := by
      ext y
      simp only [A_hi, A_lo, block, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have hLoLeHi : idx * r ≤ (idx + 1) * r := Nat.mul_le_mul_right r (Nat.le_succ idx)
    have hAdd := Finset.card_sdiff_add_card_eq_card hSub
    rw [hDiff, card_filter_val_lt (by omega : (idx + 1) * r ≤ n),
      card_filter_val_lt (by omega : idx * r ≤ n), Nat.succ_mul] at hAdd
    omega
  have hBlockInF : ∀ idx < s, block idx ∈ F_orig := by
    intro idx hidx
    have hLeHi : (idx + 1) * r ≤ M := by
      have : (idx + 1) * r + r ≤ (s + 1) * r := by
        rw [← Nat.succ_mul]
        exact Nat.mul_le_mul_right r (by omega)
      omega
    apply hShift.mem_of_forall_sdiff_lt hE₀F ((hBlockCard idx hidx).trans (hUnif E₀ hE₀F).symm)
    intro y₁ hy₁ y₂ hy₂
    have hy₁lt : y₁.val < (idx + 1) * r :=
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy₁).1).2.2
    have hy₂ge : M ≤ y₂.val := hE₀GeM y₂ (Finset.mem_sdiff.mp hy₂).1
    exact Fin.lt_def.mpr (by omega)
  have hBlockDisj : ∀ idx₁ < s, ∀ idx₂ < s, idx₁ ≠ idx₂ → Disjoint (block idx₁) (block idx₂) := by
    intro idx₁ _ idx₂ _ hne
    rw [Finset.disjoint_left]
    intro y hy₁ hy₂
    have h1 := (Finset.mem_filter.mp hy₁).2
    have h2 := (Finset.mem_filter.mp hy₂).2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (idx₁ + 1) * r ≤ idx₂ * r := Nat.mul_le_mul_right r hlt
      omega
    · have : (idx₂ + 1) * r ≤ idx₁ * r := Nat.mul_le_mul_right r hgt
      omega
  have hBlockInj : Set.InjOn block (Finset.range s : Set ℕ) := by
    intro idx₁ h₁ idx₂ h₂ hEq
    by_contra hne
    have hDisj := hBlockDisj idx₁ (Finset.mem_range.mp h₁) idx₂ (Finset.mem_range.mp h₂) hne
    rw [hEq, Finset.disjoint_self_iff_empty] at hDisj
    have hCard := hBlockCard idx₂ (Finset.mem_range.mp h₂)
    rw [hDisj, Finset.card_empty] at hCard
    omega
  let M' := (Finset.range s).image block
  have hDisjE₀M' : ∀ B ∈ M', Disjoint E₀ B := by
    intro B hB
    rcases Finset.mem_image.mp hB with ⟨idx, hidx, rfl⟩
    have hLeHi : (idx + 1) * r ≤ M := by
      have : (idx + 1) * r + r ≤ (s + 1) * r := by
        rw [← Nat.succ_mul]
        exact Nat.mul_le_mul_right r (by have := Finset.mem_range.mp hidx; omega)
      omega
    rw [Finset.disjoint_left]
    intro y hyE₀ hyB
    have h1 := hE₀GeM y hyE₀
    have h2 := (Finset.mem_filter.mp hyB).2.2
    omega
  have hE₀notM' : E₀ ∉ M' := by
    intro hMem
    have hSelf := hDisjE₀M' E₀ hMem
    rw [Finset.disjoint_self_iff_empty] at hSelf
    have hc := hUnif E₀ hE₀F
    rw [hSelf, Finset.card_empty] at hc
    omega
  apply hNoMatch
  refine ⟨insert E₀ M', ?_, ?_, ?_⟩
  · intro B hB
    rcases Finset.mem_insert.mp hB with rfl | hBM'
    · exact hE₀F
    · rcases Finset.mem_image.mp hBM' with ⟨idx, hidx, rfl⟩
      exact hBlockInF idx (Finset.mem_range.mp hidx)
  · rw [Finset.card_insert_of_notMem hE₀notM', Finset.card_image_of_injOn hBlockInj,
      Finset.card_range, Nat.add_comm]
  · rw [Finset.coe_insert, Set.pairwiseDisjoint_insert]
    refine ⟨?_, fun B hBM' _ ↦ hDisjE₀M' B hBM'⟩
    intro B₁ hB₁ B₂ hB₂ hne
    rcases Finset.mem_image.mp hB₁ with ⟨idx₁, hidx₁, rfl⟩
    rcases Finset.mem_image.mp hB₂ with ⟨idx₂, hidx₂, rfl⟩
    have hneIdx : idx₁ ≠ idx₂ := fun h ↦ hne (congrArg _ h)
    exact hBlockDisj idx₁ (Finset.mem_range.mp hidx₁) idx₂ (Finset.mem_range.mp hidx₂) hneIdx

/-- Fiber decomposition bound on `F_orig.card` in terms of `traceFamily M F_orig` when
`traceFamily M F_orig 0 = ∅`. -/
theorem card_le_traceFamily_sum {n r M : ℕ} (hr : 1 ≤ r) (hMn : M ≤ n)
    {F_orig : Finset (Finset (Fin n))} (hUnif : IsUniform F_orig r)
    (hT0 : traceFamily M F_orig 0 = ∅) :
    F_orig.card ≤ (traceFamily M F_orig r).card +
      ∑ a ∈ Finset.Ico 1 r, (traceFamily M F_orig a).card * (n - M).choose (r - a) := by
  let Vhigh := (Finset.univ : Finset (Fin n)).filter (fun y : Fin n ↦ M ≤ y.val)
  have hVhighCard : Vhigh.card = n - M := by
    have hPart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n))) (fun y : Fin n ↦ y.val < M)
    rw [card_filter_val_lt hMn, Finset.card_fin] at hPart
    have hEq : (Finset.univ : Finset (Fin n)).filter (fun y : Fin n ↦ ¬ y.val < M) = Vhigh := by
      ext y
      simp [Vhigh]
    rw [hEq] at hPart
    omega
  have hMapsTo : ∀ E ∈ F_orig, (traceSet M E).card ∈ Finset.Icc 1 r := by
    intro E hEF
    have hPart := Finset.card_filter_add_card_filter_not (s := E) (fun y : Fin n ↦ y.val < M)
    rw [← card_traceSet_eq_card_filter_lt hMn E, hUnif E hEF] at hPart
    have hPos : 0 < (traceSet M E).card := by
      by_contra hZero
      have hEq0 : (traceSet M E).card = 0 := by omega
      have hMem0 : traceSet M E ∈ traceFamily M F_orig 0 :=
        mem_traceFamily.mpr ⟨hEq0, E, hEF, rfl⟩
      rw [hT0] at hMem0
      exact Finset.notMem_empty _ hMem0
    exact Finset.mem_Icc.mpr ⟨hPos, by omega⟩
  have hFiberBound : ∀ d ∈ Finset.Icc 1 r,
      (F_orig.filter (fun E ↦ (traceSet M E).card = d)).card ≤
        (traceFamily M F_orig d).card * (n - M).choose (r - d) := by
    intro d hd
    let F_d := F_orig.filter (fun E ↦ (traceSet M E).card = d)
    let splitMap : Finset (Fin n) → Finset (Fin M) × Finset (Fin n) :=
      fun E ↦ (traceSet M E, E.filter (fun y ↦ M ≤ y.val))
    have hSplitInj : Set.InjOn splitMap (F_d : Set (Finset (Fin n))) := by
      intro E₁ _ E₂ _ hEq
      have h1 : traceSet M E₁ = traceSet M E₂ := congrArg Prod.fst hEq
      have h2 : E₁.filter (fun y ↦ M ≤ y.val) = E₂.filter (fun y ↦ M ≤ y.val) :=
        congrArg Prod.snd hEq
      ext y
      rcases lt_or_ge y.val M with hlt | hge
      · let x : Fin M := ⟨y.val, hlt⟩
        have hyx : prefixEmb hMn x = y := Fin.ext rfl
        have hiff := Finset.ext_iff.mp h1 x
        rw [mem_traceSet_iff hMn, mem_traceSet_iff hMn, hyx] at hiff
        exact hiff
      · have hiff := Finset.ext_iff.mp h2 y
        simpa [hge] using hiff
    have hImageSub : F_d.image splitMap ⊆
        traceFamily M F_orig d ×ˢ Vhigh.powersetCard (r - d) := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨E, hEFd, rfl⟩
      rcases Finset.mem_filter.mp hEFd with ⟨hEF, hCardD⟩
      rw [Finset.mem_product]
      refine ⟨mem_traceFamily.mpr ⟨hCardD, E, hEF, rfl⟩, ?_⟩
      rw [Finset.mem_powersetCard]
      refine ⟨?_, ?_⟩
      · intro y hy
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, (Finset.mem_filter.mp hy).2⟩
      · dsimp only [splitMap]
        have hPart := Finset.card_filter_add_card_filter_not (s := E) (fun y : Fin n ↦ y.val < M)
        rw [← card_traceSet_eq_card_filter_lt hMn E, hCardD, hUnif E hEF] at hPart
        have hEqFilt : E.filter (fun y ↦ ¬ y.val < M) = E.filter (fun y ↦ M ≤ y.val) := by
          ext y
          simp
        rw [hEqFilt] at hPart
        omega
    calc
      F_d.card = (F_d.image splitMap).card := (Finset.card_image_of_injOn hSplitInj).symm
      _ ≤ (traceFamily M F_orig d ×ˢ Vhigh.powersetCard (r - d)).card :=
          Finset.card_le_card hImageSub
      _ = (traceFamily M F_orig d).card * (n - M).choose (r - d) := by
          rw [Finset.card_product, Finset.card_powersetCard, hVhighCard]
  have hFiberSum : F_orig.card =
      ∑ d ∈ Finset.Icc 1 r, (F_orig.filter (fun E ↦ (traceSet M E).card = d)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext E
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      exact ⟨fun hEF ↦ ⟨(traceSet M E).card, hMapsTo E hEF, hEF, rfl⟩,
        fun ⟨_, _, hEF, _⟩ ↦ hEF⟩
    · intro d₁ _ d₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left, Finset.mem_filter]
      intro E h₁ h₂
      exact hne (h₁.2.symm.trans h₂.2)
  have hIccSplit : Finset.Icc 1 r = insert r (Finset.Ico 1 r) := by
    ext d
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]
    omega
  calc
    F_orig.card
      = ∑ d ∈ Finset.Icc 1 r, (F_orig.filter (fun E ↦ (traceSet M E).card = d)).card := hFiberSum
    _ ≤ ∑ d ∈ Finset.Icc 1 r, (traceFamily M F_orig d).card * (n - M).choose (r - d) :=
        Finset.sum_le_sum hFiberBound
    _ = (traceFamily M F_orig r).card * (n - M).choose (r - r) +
          ∑ a ∈ Finset.Ico 1 r, (traceFamily M F_orig a).card * (n - M).choose (r - a) := by
        rw [hIccSplit, Finset.sum_insert (by simp)]
    _ = (traceFamily M F_orig r).card +
          ∑ a ∈ Finset.Ico 1 r, (traceFamily M F_orig a).card * (n - M).choose (r - a) := by
        simp

/-- Every `B ∈ traceFamily M F_orig r` lifts directly via `prefixEmb` into `F_orig`. -/
private lemma map_prefixEmb_mem_of_mem_traceFamily_top {n r M : ℕ} (hMn : M ≤ n)
    {F_orig : Finset (Finset (Fin n))} (hUnif : IsUniform F_orig r)
    {B : Finset (Fin M)} (hB : B ∈ traceFamily M F_orig r) :
    B.map (prefixEmb hMn) ∈ F_orig := by
  rcases mem_traceFamily.mp hB with ⟨hBc, E, hEF, hTrace⟩
  have hSub : B.map (prefixEmb hMn) ⊆ E := by
    intro y hy
    rcases Finset.mem_map.mp hy with ⟨x, hxB, rfl⟩
    rw [← hTrace] at hxB
    exact (mem_traceSet_iff hMn).mp hxB
  have hEq : B.map (prefixEmb hMn) = E :=
    Finset.eq_of_subset_of_card_le hSub (by rw [Finset.card_map, hBc, hUnif E hEF])
  exact hEq ▸ hEF

/-- Cross-layer property of trace families: for every $1 \le a \le r - 1$,
`(traceFamily M F_orig a, traceFamily M F_orig r)` forms an `IsALPair a r s M`. -/
theorem isALPair_traceFamily {n r s a M : ℕ} (ha1 : 1 ≤ a) (har : a ≤ r - 1)
    (hMn : M ≤ n) {F_orig : Finset (Finset (Fin n))}
    (hUnif : IsUniform F_orig r) (hShift : IsShifted F_orig)
    (hNoMatch : ¬ HasMatching F_orig (s + 1)) :
    IsALPair a r s M (traceFamily M F_orig a) (traceFamily M F_orig r) where
  unifF := isUniform_traceFamily F_orig
  unifG := isUniform_traceFamily F_orig
  shiftedF := isShifted_traceFamily hMn hShift
  shiftedG := isShifted_traceFamily hMn hShift
  upward := by
    intro A B hA hAB hBc
    rcases mem_traceFamily.mp hA with ⟨_, E₀, hE₀F, hTrace⟩
    let B_emb := B.map (prefixEmb hMn)
    have hBembCard : B_emb.card = E₀.card := by
      rw [Finset.card_map, hBc, hUnif E₀ hE₀F]
    have hBembMem : B_emb ∈ F_orig := by
      apply hShift.mem_of_forall_sdiff_lt hE₀F hBembCard
      intro y₁ hy₁ y₂ hy₂
      rcases Finset.mem_map.mp (Finset.mem_sdiff.mp hy₁).1 with ⟨x₁, _, rfl⟩
      have hy₂GeM : M ≤ y₂.val := by
        by_contra hlt
        rw [not_le] at hlt
        let x₂ : Fin M := ⟨y₂.val, hlt⟩
        have hx₂y₂ : prefixEmb hMn x₂ = y₂ := Fin.ext rfl
        have hx₂A : x₂ ∈ A := by
          rw [← hTrace, mem_traceSet_iff hMn, hx₂y₂]
          exact (Finset.mem_sdiff.mp hy₂).1
        have hy₂Bemb : y₂ ∈ B_emb := by
          rw [← hx₂y₂]
          exact Finset.mem_map_of_mem (prefixEmb hMn) (hAB hx₂A)
        exact (Finset.mem_sdiff.mp hy₂).2 hy₂Bemb
      exact Fin.lt_def.mpr (lt_of_lt_of_le x₁.isLt hy₂GeM)
    exact mem_traceFamily.mpr ⟨hBc, B_emb, hBembMem, traceSet_map_prefixEmb hMn B⟩
  noCross := by
    rintro ⟨A₀, hA₀, M', hM'G, hM'card, hM'disj, hDisjA₀⟩
    rcases mem_traceFamily.mp hA₀ with ⟨_, E₀, hE₀F, hTrace₀⟩
    have hLiftInj : Function.Injective (fun B : Finset (Fin M) ↦ B.map (prefixEmb hMn)) := by
      intro B₁ B₂ hEq
      ext x
      have := Finset.ext_iff.mp hEq (prefixEmb hMn x)
      simpa using this
    let M'_emb := M'.image (fun B ↦ B.map (prefixEmb hMn))
    have hDisjE₀ : ∀ B' ∈ M'_emb, Disjoint E₀ B' := by
      intro B' hB'
      rcases Finset.mem_image.mp hB' with ⟨B, hBM', rfl⟩
      rw [Finset.disjoint_left]
      intro y hyE₀ hyB
      rcases Finset.mem_map.mp hyB with ⟨x, hxB, rfl⟩
      have hxA₀ : x ∈ A₀ := by
        rw [← hTrace₀, mem_traceSet_iff hMn]
        exact hyE₀
      exact Finset.disjoint_left.mp (hDisjA₀ B hBM') hxA₀ hxB
    have hE₀notMem : E₀ ∉ M'_emb := by
      intro hMem
      have hSelf := hDisjE₀ E₀ hMem
      rw [Finset.disjoint_self_iff_empty] at hSelf
      have hc := hUnif E₀ hE₀F
      rw [hSelf, Finset.card_empty] at hc
      omega
    apply hNoMatch
    refine ⟨insert E₀ M'_emb, ?_, ?_, ?_⟩
    · intro E hE
      rcases Finset.mem_insert.mp hE with rfl | hEM'
      · exact hE₀F
      · rcases Finset.mem_image.mp hEM' with ⟨B, hBM', rfl⟩
        exact map_prefixEmb_mem_of_mem_traceFamily_top hMn hUnif (hM'G hBM')
    · rw [Finset.card_insert_of_notMem hE₀notMem, Finset.card_image_of_injective _ hLiftInj,
        hM'card, Nat.add_comm]
    · rw [Finset.coe_insert, Set.pairwiseDisjoint_insert]
      refine ⟨?_, fun B' hB' _ ↦ hDisjE₀ B' hB'⟩
      intro B₁' h₁ B₂' h₂ hne
      rcases Finset.mem_image.mp h₁ with ⟨B₁, hB₁, rfl⟩
      rcases Finset.mem_image.mp h₂ with ⟨B₂, hB₂, rfl⟩
      have hneB : B₁ ≠ B₂ := fun h ↦ hne (congrArg _ h)
      exact Finset.disjoint_map (prefixEmb hMn) |>.mpr (hM'disj hB₁ hB₂ hneB)

/-- Bonus structural fact from `q = s`: `HasMatching (F_after F_orig s) 1` implies that the
canonical shifted `r`-interval `{s, s + 1, ..., s + r - 1}` belongs to `traceFamily M F_orig r`. -/
theorem shift_interval_mem_traceFamily_of_hasMatching_after {n r s M : ℕ}
    (hr : 2 ≤ r) (hs : 1 ≤ s) (hM : M = (s + 1) * r - 1) (hMn : M ≤ n)
    {F_orig : Finset (Finset (Fin n))} (hUnif : IsUniform F_orig r) (hShift : IsShifted F_orig)
    (hMatchS : HasMatching (F_after F_orig s) 1) :
    (Finset.univ : Finset (Fin M)).filter (fun x ↦ s ≤ x.val ∧ x.val < s + r) ∈
      traceFamily M F_orig r := by
  rcases hMatchS with ⟨M₀, hM₀, hM₀card, _⟩
  rcases Finset.card_pos.mp (by omega : 0 < M₀.card) with ⟨e₀, he₀M₀⟩
  have he₀After : e₀ ∈ F_after F_orig s := hM₀ he₀M₀
  let E := e₀.map (shiftUpEmb n s)
  have hEF : E ∈ F_orig := mem_F_after.mp he₀After
  have hsrM : s + r ≤ M := by
    have hsr : 2 * s ≤ s * r := by
      calc
        2 * s = s * 2 := Nat.mul_comm 2 s
        _ ≤ s * r := Nat.mul_le_mul_left s hr
    have hMul : (s + 1) * r = s * r + r := Nat.succ_mul s r
    omega
  let B₀ : Finset (Fin M) :=
    (Finset.univ : Finset (Fin M)).filter (fun x ↦ s ≤ x.val ∧ x.val < s + r)
  have hB₀card : B₀.card = r := by
    let A_hi := (Finset.univ : Finset (Fin M)).filter (fun x : Fin M ↦ x.val < s + r)
    let A_lo := (Finset.univ : Finset (Fin M)).filter (fun x : Fin M ↦ x.val < s)
    have hSub : A_lo ⊆ A_hi := fun x hx ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ x,
        lt_of_lt_of_le (Finset.mem_filter.mp hx).2 (Nat.le_add_right s r)⟩
    have hDiff : A_hi \ A_lo = B₀ := by
      ext x
      simp only [A_hi, A_lo, B₀, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have hAdd := Finset.card_sdiff_add_card_eq_card hSub
    rw [hDiff, card_filter_val_lt hsrM, card_filter_val_lt (by omega : s ≤ M)] at hAdd
    omega
  let B₀_emb := B₀.map (prefixEmb hMn)
  have hB₀embMem : B₀_emb ∈ F_orig := by
    apply hShift.mem_of_forall_sdiff_lt hEF
      (by rw [Finset.card_map, hB₀card, hUnif E hEF])
    intro y₁ hy₁ y₂ hy₂
    rcases Finset.mem_map.mp (Finset.mem_sdiff.mp hy₁).1 with ⟨x₁, hx₁B₀, rfl⟩
    have hx₁lt : x₁.val < s + r := (Finset.mem_filter.mp hx₁B₀).2.2
    rcases Finset.mem_map.mp (Finset.mem_sdiff.mp hy₂).1 with ⟨z₂, _, rfl⟩
    have hy₂ge : s + r ≤ (shiftUpEmb n s z₂).val := by
      by_contra hlt
      rw [not_le] at hlt
      let x₂ : Fin M := ⟨z₂.val + s, lt_of_lt_of_le hlt hsrM⟩
      have hx₂B₀ : x₂ ∈ B₀ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ x₂, Nat.le_add_left s z₂.val, hlt⟩
      have hEq : prefixEmb hMn x₂ = shiftUpEmb n s z₂ := Fin.ext rfl
      exact (Finset.mem_sdiff.mp hy₂).2 (hEq ▸ Finset.mem_map_of_mem (prefixEmb hMn) hx₂B₀)
    exact Fin.lt_def.mpr (lt_of_lt_of_le hx₁lt hy₂ge)
  exact mem_traceFamily.mpr ⟨hB₀card, B₀_emb, hB₀embMem, traceSet_map_prefixEmb hMn B₀⟩

/-- Bonus corollary from `q = s`: among `r`-subsets of `{s, ..., M - 1}` in `Fin M`, strictly fewer
than `(M - s).choose r` belong to `complFamily r (traceFamily M F_orig r)`. -/
theorem card_complFamily_filter_lt_of_hasMatching_after {n r s M : ℕ}
    (hr : 2 ≤ r) (hs : 1 ≤ s) (hM : M = (s + 1) * r - 1) (hMn : M ≤ n)
    {F_orig : Finset (Finset (Fin n))} (hUnif : IsUniform F_orig r) (hShift : IsShifted F_orig)
    (hMatchS : HasMatching (F_after F_orig s) 1) :
    ((complFamily r (traceFamily M F_orig r)).filter (fun B ↦ ∀ x ∈ B, s ≤ x.val)).card <
      (M - s).choose r := by
  let Vhigh := (Finset.univ : Finset (Fin M)).filter (fun x : Fin M ↦ s ≤ x.val)
  have hsM : s ≤ M := by
    have hsr : 2 * s ≤ s * r := by
      calc
        2 * s = s * 2 := Nat.mul_comm 2 s
        _ ≤ s * r := Nat.mul_le_mul_left s hr
    have hMul : (s + 1) * r = s * r + r := Nat.succ_mul s r
    omega
  have hVhighCard : Vhigh.card = M - s := by
    have hPart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin M))) (fun x : Fin M ↦ x.val < s)
    rw [card_filter_val_lt hsM, Finset.card_fin] at hPart
    have hEq : (Finset.univ : Finset (Fin M)).filter (fun x : Fin M ↦ ¬ x.val < s) = Vhigh := by
      ext x
      simp [Vhigh]
    rw [hEq] at hPart
    omega
  let B₀ := (Finset.univ : Finset (Fin M)).filter (fun x ↦ s ≤ x.val ∧ x.val < s + r)
  have hB₀MemT := shift_interval_mem_traceFamily_of_hasMatching_after hr hs hM hMn hUnif hShift hMatchS
  have hB₀Pow : B₀ ∈ Vhigh.powersetCard r := by
    rw [Finset.mem_powersetCard]
    refine ⟨?_, isUniform_traceFamily F_orig B₀ hB₀MemT⟩
    intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, (Finset.mem_filter.mp hx).2.1⟩
  have hSub : (complFamily r (traceFamily M F_orig r)).filter (fun B ↦ ∀ x ∈ B, s ≤ x.val) ⊆
      Vhigh.powersetCard r := by
    intro B hB
    rcases Finset.mem_filter.mp hB with ⟨hBC, hGe⟩
    have hBc := (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp hBC).1).2
    exact Finset.mem_powersetCard.mpr
      ⟨fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ x, hGe x hx⟩, hBc⟩
  have hB₀NotFilt : B₀ ∉
      (complFamily r (traceFamily M F_orig r)).filter (fun B ↦ ∀ x ∈ B, s ≤ x.val) := by
    intro hMem
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hMem).1).2 hB₀MemT
  have hStrict : ((complFamily r (traceFamily M F_orig r)).filter (fun B ↦ ∀ x ∈ B, s ≤ x.val)).card <
      (Vhigh.powersetCard r).card :=
    Finset.card_lt_card ⟨hSub, fun hAll ↦ hB₀NotFilt (hAll hB₀Pow)⟩
  rwa [Finset.card_powersetCard, hVhighCard] at hStrict

/-- When `s ≤ (traceFamily M F_orig 1).card` (so `{0}, ..., {s - 1} ∈ T 1`), every `r`-subset of
`Fin M` meeting `{0, ..., s - 1}` belongs to `T r`, hence `HasMatching (F_after F_orig s) 1` implies
unfiltered `(complFamily r (traceFamily M F_orig r)).card < (M - s).choose r`. -/
theorem card_complFamily_lt_of_hasMatching_after_of_card_trace_one {n r s M : ℕ}
    (hr : 2 ≤ r) (hs : 1 ≤ s) (hM : M = (s + 1) * r - 1) (hMn : M ≤ n)
    {F_orig : Finset (Finset (Fin n))} (hUnif : IsUniform F_orig r) (hShift : IsShifted F_orig)
    (hNoMatch : ¬ HasMatching F_orig (s + 1))
    (hMatchS : HasMatching (F_after F_orig s) 1)
    (hT1 : s ≤ (traceFamily M F_orig 1).card) :
    (complFamily r (traceFamily M F_orig r)).card < (M - s).choose r := by
  have hPair1 := isALPair_traceFamily (le_refl 1) (by omega : 1 ≤ r - 1) hMn hUnif hShift hNoMatch
  have hEqFilt : complFamily r (traceFamily M F_orig r) =
      (complFamily r (traceFamily M F_orig r)).filter (fun B ↦ ∀ x ∈ B, s ≤ x.val) := by
    ext B
    simp only [Finset.mem_filter, iff_self_and]
    intro hBC x hxB
    by_contra hlt
    have hxMemT1 : ({x} : Finset (Fin M)) ∈ traceFamily M F_orig 1 :=
      (mem_singleton_iff_of_unif_one_shifted hPair1.unifF hPair1.shiftedF x).mpr (by omega)
    rcases Finset.mem_sdiff.mp hBC with ⟨hBPow, hBNotT⟩
    exact hBNotT (hPair1.upward hxMemT1 (Finset.singleton_subset_iff.mpr hxB)
      (Finset.mem_powersetCard.mp hBPow).2)
  rw [hEqFilt]
  exact card_complFamily_filter_lt_of_hasMatching_after hr hs hM hMn hUnif hShift hMatchS

/-
## 3. Vandermonde Collapse and Master Reduction Theorems
-/

/-- Vandermonde difference identity across `1 ≤ a ≤ r`:
$$\left(\binom{M}{r} - \binom{M - s}{r}\right) +
  \sum_{a=1}^{r-1} \left(\binom{M}{a} - \binom{M - s}{a}\right)\binom{n - M}{r - a}
  = \binom{n}{r} - \binom{n - s}{r}.$$ -/
theorem vandermonde_Ico_diff {n r s M : ℕ} (hr : 2 ≤ r) (hsM : s ≤ M) (hMn : M ≤ n) :
    (M.choose r - (M - s).choose r) +
      ∑ a ∈ Finset.Ico 1 r, (M.choose a - (M - s).choose a) * (n - M).choose (r - a) =
      n.choose r - (n - s).choose r := by
  have hRangeSplit : Finset.range (r + 1) = insert 0 (insert r (Finset.Ico 1 r)) := by
    ext a
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  have hVandN : n.choose r = (n - M).choose r + M.choose r +
      ∑ a ∈ Finset.Ico 1 r, M.choose a * (n - M).choose (r - a) := by
    have hV := vandermonde_range M (n - M) r
    rw [Nat.add_sub_of_le hMn, hRangeSplit,
      Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp)] at hV
    simp only [Nat.choose_zero_right, one_mul, Nat.sub_zero, Nat.sub_self, mul_one] at hV
    omega
  have hVandNS : (n - s).choose r = (n - M).choose r + (M - s).choose r +
      ∑ a ∈ Finset.Ico 1 r, (M - s).choose a * (n - M).choose (r - a) := by
    have hV := vandermonde_range (M - s) (n - M) r
    have hAdd : (M - s) + (n - M) = n - s := by omega
    rw [hAdd, hRangeSplit,
      Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp)] at hV
    simp only [Nat.choose_zero_right, one_mul, Nat.sub_zero, Nat.sub_self, mul_one] at hV
    omega
  have hSumAdd : (∑ a ∈ Finset.Ico 1 r, (M.choose a - (M - s).choose a) * (n - M).choose (r - a)) +
      (∑ a ∈ Finset.Ico 1 r, (M - s).choose a * (n - M).choose (r - a)) =
      ∑ a ∈ Finset.Ico 1 r, M.choose a * (n - M).choose (r - a) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.choose_le_choose a (Nat.sub_le M s))]
  have hRLe : (M - s).choose r ≤ M.choose r := Nat.choose_le_choose r (Nat.sub_le M s)
  omega

/-- Combining the trace fiber bound with `ALBound` across `1 ≤ a ≤ r - 1` yields the full EMC bound
`F_orig.card ≤ max (M.choose r) (n.choose r - (n - s).choose r)`. -/
theorem trace_bound_of_alBound {n r s M : ℕ} (hr : 2 ≤ r) (hs : 1 ≤ s)
    (hM : M = (s + 1) * r - 1) (hMn : M < n)
    {F_orig : Finset (Finset (Fin n))} (hUnif : IsUniform F_orig r) (hShift : IsShifted F_orig)
    (hNoMatch : ¬ HasMatching F_orig (s + 1))
    (hStar_a : ∀ a, 1 ≤ a → a ≤ r - 1 →
      (traceFamily M F_orig a).card ≤ M.choose a - (M - s).choose a)
    (hAL_a : ∀ a, 1 ≤ a → a ≤ r - 1 →
      (complFamily r (traceFamily M F_orig r)).card < (M - s).choose r →
      (M - s).choose r * (traceFamily M F_orig a).card ≤
        (M.choose a - (M - s).choose a) * (complFamily r (traceFamily M F_orig r)).card) :
    F_orig.card ≤ max (M.choose r) (n.choose r - (n - s).choose r) := by
  have hsM : s < M := by
    have hsr : 2 * s ≤ s * r := by
      calc
        2 * s = s * 2 := Nat.mul_comm 2 s
        _ ≤ s * r := Nat.mul_le_mul_left s hr
    have hMul : (s + 1) * r = s * r + r := Nat.succ_mul s r
    omega
  have hT0 := traceFamily_zero_eq_empty (by omega : 1 ≤ r) hM hMn hUnif hShift hNoMatch
  have hFiber := card_le_traceFamily_sum (by omega : 1 ≤ r) (le_of_lt hMn) hUnif hT0
  let C := (complFamily r (traceFamily M F_orig r)).card
  have hTrAdd : C + (traceFamily M F_orig r).card = M.choose r :=
    card_complFamily_add_card (isUniform_traceFamily F_orig)
  have hVand := vandermonde_Ico_diff hr (le_of_lt hsM) (le_of_lt hMn)
  rcases le_or_gt ((M - s).choose r) C with hCGe | hCLt
  · -- Regime `(M - s).choose r ≤ C`: direct termwise bound + Vandermonde
    have hTrLe : (traceFamily M F_orig r).card ≤ M.choose r - (M - s).choose r := by omega
    have hSumLe : ∑ a ∈ Finset.Ico 1 r, (traceFamily M F_orig a).card * (n - M).choose (r - a) ≤
        ∑ a ∈ Finset.Ico 1 r, (M.choose a - (M - s).choose a) * (n - M).choose (r - a) := by
      apply Finset.sum_le_sum
      intro a ha
      rcases Finset.mem_Ico.mp ha with ⟨ha1, haLt⟩
      exact Nat.mul_le_mul_right _ (hStar_a a ha1 (by omega))
    calc
      F_orig.card
        ≤ (M.choose r - (M - s).choose r) +
            ∑ a ∈ Finset.Ico 1 r, (M.choose a - (M - s).choose a) * (n - M).choose (r - a) :=
          hFiber.trans (Nat.add_le_add hTrLe hSumLe)
      _ = n.choose r - (n - s).choose r := hVand
      _ ≤ max (M.choose r) (n.choose r - (n - s).choose r) := le_max_right _ _
  · -- Regime `C < (M - s).choose r`: convex combination of `M.choose r` and `n.choose r - (n - s).choose r`
    have hrMs : r ≤ M - s := by
      have hsr : 2 * s ≤ s * r := by
        calc
          2 * s = s * 2 := Nat.mul_comm 2 s
          _ ≤ s * r := Nat.mul_le_mul_left s hr
      have hMul : (s + 1) * r = s * r + r := Nat.succ_mul s r
      omega
    have hMsPos : 0 < (M - s).choose r := Nat.choose_pos hrMs
    have hMulSum : ∑ a ∈ Finset.Ico 1 r,
        ((M - s).choose r * (traceFamily M F_orig a).card) * (n - M).choose (r - a) ≤
        C * ∑ a ∈ Finset.Ico 1 r, (M.choose a - (M - s).choose a) * (n - M).choose (r - a) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro a ha
      rcases Finset.mem_Ico.mp ha with ⟨ha1, haLt⟩
      have hAL := hAL_a a ha1 (by omega) hCLt
      calc
        ((M - s).choose r * (traceFamily M F_orig a).card) * (n - M).choose (r - a)
          ≤ ((M.choose a - (M - s).choose a) * C) * (n - M).choose (r - a) :=
            Nat.mul_le_mul_right _ hAL
        _ = C * ((M.choose a - (M - s).choose a) * (n - M).choose (r - a)) := by ring
    let S_M := M.choose r - (M - s).choose r
    let S_n := n.choose r - (n - s).choose r
    have hSM_le_Sn : S_M ≤ S_n := choose_sub_choose_mono (le_of_lt hsM) (le_of_lt hMn)
    have hIcoEq : ∑ a ∈ Finset.Ico 1 r, (M.choose a - (M - s).choose a) * (n - M).choose (r - a) =
        S_n - S_M := by
      dsimp [S_M, S_n]
      omega
    rw [hIcoEq] at hMulSum
    let d := (M - s).choose r - C
    have hCd : C + d = (M - s).choose r := by dsimp [d]; omega
    have hMsLeM : (M - s).choose r ≤ M.choose r := Nat.choose_le_choose r (Nat.sub_le M s)
    have hTrEq : (traceFamily M F_orig r).card = S_M + d := by
      dsimp [S_M, d]
      omega
    have hSnEq : S_M + (S_n - S_M) = S_n := Nat.add_sub_of_le hSM_le_Sn
    have hMEq : S_M + (C + d) = M.choose r := by
      rw [hCd]
      dsimp [S_M]
      omega
    apply Nat.le_of_mul_le_mul_left _ hMsPos
    calc
      (M - s).choose r * F_orig.card
        ≤ (M - s).choose r * ((traceFamily M F_orig r).card +
            ∑ a ∈ Finset.Ico 1 r, (traceFamily M F_orig a).card * (n - M).choose (r - a)) :=
          Nat.mul_le_mul_left _ hFiber
      _ = (M - s).choose r * (traceFamily M F_orig r).card +
            ∑ a ∈ Finset.Ico 1 r,
              ((M - s).choose r * (traceFamily M F_orig a).card) * (n - M).choose (r - a) := by
          rw [Nat.mul_add, Finset.mul_sum]
          congr 1
          apply Finset.sum_congr rfl
          intro a _
          ring
      _ ≤ (M - s).choose r * (traceFamily M F_orig r).card + C * (S_n - S_M) :=
          Nat.add_le_add_left hMulSum _
      _ = (C + d) * (S_M + d) + C * (S_n - S_M) := by rw [← hCd, hTrEq]
      _ = C * (S_M + (S_n - S_M)) + d * (S_M + (C + d)) := by ring
      _ = C * S_n + d * M.choose r := by rw [hSnEq, hMEq]
      _ ≤ C * max (M.choose r) S_n + d * max (M.choose r) S_n :=
          Nat.add_le_add
            (Nat.mul_le_mul_left C (le_max_right _ _))
            (Nat.mul_le_mul_left d (le_max_left _ _))
      _ = (C + d) * max (M.choose r) S_n := (Nat.add_mul C d _).symm
      _ = (M - s).choose r * max (M.choose r) S_n := by rw [hCd]

/-- Unconditional finset EMC upper bound for $r = 2$, $0 < k$, $2k - 1 \le n$
(Erdős–Gallai theorem for matchings in graphs). -/
theorem card_le_max_of_r_eq_two {n k : ℕ} (hk : 0 < k) (hrk : 2 * k - 1 ≤ n)
    {F : Finset (Finset (Fin n))} (hUnif : IsUniform F 2) (hNoMatch : ¬ HasMatching F k) :
    F.card ≤ max ((2 * k - 1).choose 2) (n.choose 2 - (n - k + 1).choose 2) := by
  suffices hMain : ∀ (k' n' : ℕ), 0 < k' → 2 * k' - 1 ≤ n' →
      ∀ (F' : Finset (Finset (Fin n'))), IsUniform F' 2 → ¬ HasMatching F' k' →
        F'.card ≤ max ((2 * k' - 1).choose 2) (n'.choose 2 - (n' - k' + 1).choose 2) from
    hMain k n hk hrk F hUnif hNoMatch
  intro k'
  induction k' using Nat.strong_induction_on with
  | h k' ih =>
    intro n' hk' hrk' F' hUnif' hNoMatch'
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk') with hk1 | hkGt1
    · subst hk1
      exact card_le_max_of_k_eq_one (by omega : 0 < 2) F' hNoMatch'
    · rcases eq_or_lt_of_le hrk' with hEqN | hLtN
      · exact card_le_max_of_n_eq hEqN.symm hUnif'
      · let s := k' - 1
        have hs1 : 1 ≤ s := by dsimp [s]; omega
        have hkEq : s + 1 = k' := by dsimp [s]; omega
        let M := (s + 1) * 2 - 1
        have hMEq : M = 2 * k' - 1 := by dsimp [M]; rw [hkEq, Nat.mul_comm]
        have hMn : M < n' := hMEq ▸ hLtN
        have hSubN : n' - s = n' - k' + 1 := by dsimp [s]; omega
        rcases exists_shifted_of_uniform hUnif' hNoMatch' with
          ⟨F_orig, hShift, hUnifOrig, hNoMatchOrig, hCardEq⟩
        rw [← hkEq] at hNoMatchOrig
        have hOrig : F_orig.card ≤ max (M.choose 2) (n'.choose 2 - (n' - s).choose 2) := by
          by_cases hSomeFail : ∃ q, 1 ≤ q ∧ q ≤ s ∧ ¬ HasMatching (F_after F_orig q) (s - q + 1)
          · rcases hSomeFail with ⟨q, hq1, hqs, hFail⟩
            exact card_le_max_of_not_hasMatching_F_after (le_refl 2) hq1 hqs (le_of_lt hMn)
              hUnifOrig hFail
              (fun H hHU hHNM ↦ ih (s - q + 1) (by dsimp [s]; omega) (n' - q) (by omega)
                (by dsimp [s]; omega) H hHU hHNM)
          · have hM1 : M = 1 + s * 2 := by dsimp [M]; omega
            have hAL1 : ALBound 1 2 s M := by
              rw [hM1]
              exact alBound_a_eq_one_lt (le_refl 2) hs1
                (fun s' n'' hs'1 hs'lt hrk'' H hHU hHNM ↦
                  ih s' (by dsimp [s] at hs'lt; omega) n'' hs'1 hrk'' H hHU hHNM)
            refine trace_bound_of_alBound (le_refl 2) hs1 rfl hMn hUnifOrig hShift hNoMatchOrig
              ?_ ?_
            · intro a ha1 har
              have haEq1 : a = 1 := by omega
              subst haEq1
              have hPair := isALPair_traceFamily (le_refl 1) (le_refl 1) (le_of_lt hMn)
                hUnifOrig hShift hNoMatchOrig
              exact hPair.card_left_le_star_of_emc (le_refl 2) hs1 (le_refl 1) (le_refl 1) rfl
                (fun F'' hFU hFNM ↦ by
                  have hB := card_le_max_of_r_eq_one (by omega : 0 < s + 1)
                    (by dsimp [M]; omega) hFU hFNM
                  have hEq1 : 1 * (s + 1) - 1 = (s + 1) * 1 - 1 := by omega
                  have hEq2 : M - (s + 1) + 1 = M - s := by dsimp [M]; omega
                  rwa [hEq1, hEq2] at hB)
            · intro a ha1 har _
              have haEq1 : a = 1 := by omega
              subst haEq1
              exact hAL1 (traceFamily M F_orig 1) (traceFamily M F_orig 2)
                (isALPair_traceFamily (le_refl 1) (le_refl 1) (le_of_lt hMn)
                  hUnifOrig hShift hNoMatchOrig)
        rwa [hCardEq, hMEq, hSubN] at hOrig

/-- Unconditional Erdős Matching Conjecture (`f n 2 k`) for $r = 2$, $0 < k$, $2k - 1 \le n$. -/
theorem emc_r_eq_two {n k : ℕ} (hk : 0 < k) (hrk : 2 * k - 1 ≤ n) :
    sSup (hypergraphEdgeCounts n 2 k) =
      max ((2 * k - 1).choose 2) (n.choose 2 - (n - k + 1).choose 2) :=
  sSup_hypergraphEdgeCounts_eq_max_of_bound (by omega : 0 < 2) hk hrk
    (fun _ hUnif hNoMatch ↦ card_le_max_of_r_eq_two hk hrk hUnif hNoMatch)

/-- Master Reduction Theorem (refined regime `(complFamily r' G).card < (M' - s').choose r'`):
assuming the codimension-one cross-layer bound holds for all $3 \le r' \le r$ and $1 \le s'$ in the
regime `(complFamily r' G).card < (M' - s').choose r'`, `EMCBound r' k n` holds for all
$1 \le r' \le r$, $0 < k$, and $r'k - 1 \le n$. -/
theorem emc_of_alBound_pred_lt {r : ℕ}
    (hAL : ∀ r' s' : ℕ, 3 ≤ r' → r' ≤ r → 1 ≤ s' →
      ∀ H G : Finset (Finset (Fin ((s' + 1) * r' - 1))),
        IsALPair (r' - 1) r' s' ((s' + 1) * r' - 1) H G →
        (complFamily r' G).card < (((s' + 1) * r' - 1) - s').choose r' →
        (((s' + 1) * r' - 1) - s').choose r' * H.card ≤
          (((s' + 1) * r' - 1).choose (r' - 1) -
            (((s' + 1) * r' - 1) - s').choose (r' - 1)) * (complFamily r' G).card) :
    ∀ {r' k n : ℕ}, 1 ≤ r' → r' ≤ r → 0 < k → r' * k - 1 ≤ n → EMCBound r' k n := by
  intro r'
  induction r' using Nat.strong_induction_on with
  | h r' ihR =>
    intro k n hr'1 hr'r hk hrk
    rcases lt_trichotomy r' 2 with hr'Lt2 | rfl | hr'Gt2
    · have hr'Eq1 : r' = 1 := by omega
      subst hr'Eq1
      intro F hUnif hNoMatch
      exact card_le_max_of_r_eq_one hk (by omega) hUnif hNoMatch
    · intro F hUnif hNoMatch
      exact card_le_max_of_r_eq_two hk hrk hUnif hNoMatch
    · have hr'3 : 3 ≤ r' := by omega
      suffices hK : ∀ (k' n' : ℕ), 0 < k' → r' * k' - 1 ≤ n' → EMCBound r' k' n' from
        hK k n hk hrk
      intro k'
      induction k' using Nat.strong_induction_on with
      | h k' ihK =>
        intro n' hk' hrk' F hUnif hNoMatch
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk') with hk1 | hkGt1
        · subst hk1
          exact card_le_max_of_k_eq_one (by omega : 0 < r') F hNoMatch
        · rcases eq_or_lt_of_le hrk' with hEqN | hLtN
          · exact card_le_max_of_n_eq hEqN.symm hUnif
          · let s := k' - 1
            have hs1 : 1 ≤ s := by dsimp [s]; omega
            have hkEq : s + 1 = k' := by dsimp [s]; omega
            let M := (s + 1) * r' - 1
            have hMEq : M = r' * k' - 1 := by dsimp [M]; rw [hkEq, Nat.mul_comm]
            have hMn : M < n' := hMEq ▸ hLtN
            have hSubN : n' - s = n' - k' + 1 := by
              have : 1 * k' ≤ r' * k' := Nat.mul_le_mul_right k' (by omega)
              dsimp [s]
              omega
            rcases exists_shifted_of_uniform hUnif hNoMatch with
              ⟨F_orig, hShift, hUnifOrig, hNoMatchOrig, hCardEq⟩
            rw [← hkEq] at hNoMatchOrig
            have hEMC_lower : ∀ a : ℕ, 1 ≤ a → a ≤ r' - 1 →
                ∀ F' : Finset (Finset (Fin M)), IsUniform F' a → ¬ HasMatching F' (s + 1) →
                  F'.card ≤ max (((s + 1) * a - 1).choose a) (M.choose a - (M - s).choose a) := by
              intro a ha1 har F' hFU hFNM
              have haLt : a < r' := by omega
              have haM : a * (s + 1) - 1 ≤ M := by
                have hMulLe : a * (s + 1) ≤ (s + 1) * r' := by
                  rw [Nat.mul_comm a (s + 1)]
                  exact Nat.mul_le_mul_left (s + 1) (le_of_lt haLt)
                dsimp [M]
                omega
              have hB := ihR a haLt ha1 (by omega) (by omega : 0 < s + 1) haM F' hFU hFNM
              have hEq1 : a * (s + 1) - 1 = (s + 1) * a - 1 := by rw [Nat.mul_comm]
              have hEq2 : M - (s + 1) + 1 = M - s := by
                have hsr : 3 * s ≤ s * r' := by
                  calc
                    3 * s = s * 3 := Nat.mul_comm 3 s
                    _ ≤ s * r' := Nat.mul_le_mul_left s hr'3
                have hMul : (s + 1) * r' = s * r' + r' := Nat.succ_mul s r'
                dsimp [M]
                omega
              rwa [hEq1, hEq2] at hB
            have hOrig : F_orig.card ≤ max (M.choose r') (n'.choose r' - (n' - s).choose r') := by
              by_cases hSomeFail : ∃ q, 1 ≤ q ∧ q ≤ s ∧
                  ¬ HasMatching (F_after F_orig q) (s - q + 1)
              · rcases hSomeFail with ⟨q, hq1, hqs, hFail⟩
                exact card_le_max_of_not_hasMatching_F_after (by omega : 2 ≤ r') hq1 hqs
                  (le_of_lt hMn) hUnifOrig hFail
                  (ihK (s - q + 1) (by dsimp [s]; omega) (n' - q) (by omega) (by
                    have h1 : (s - q + 1) * r' + q * r' = (s + 1) * r' := by
                      rw [← Nat.add_mul]
                      congr 1
                      omega
                    have h2 : q ≤ q * r' := Nat.le_mul_of_pos_right q (by omega)
                    rw [Nat.mul_comm r' (s - q + 1)]
                    dsimp [M] at hMn
                    omega))
              · refine trace_bound_of_alBound (by omega : 2 ≤ r') hs1 rfl hMn
                  hUnifOrig hShift hNoMatchOrig ?_ ?_
                · intro a ha1 har
                  have hPair := isALPair_traceFamily ha1 har (le_of_lt hMn)
                    hUnifOrig hShift hNoMatchOrig
                  exact hPair.card_left_le_star_of_emc (by omega : 2 ≤ r') hs1 ha1 har rfl
                    (hEMC_lower a ha1 har)
                · intro a ha1 har _
                  have hAL_a : ALBound a r' s M :=
                    alBound_of_codim_one_lt hr'3 hs1 ha1 har rfl
                      (hEMC_lower a ha1 har) (hAL r' s hr'3 hr'r hs1)
                  exact hAL_a (traceFamily M F_orig a) (traceFamily M F_orig r')
                    (isALPair_traceFamily ha1 har (le_of_lt hMn) hUnifOrig hShift hNoMatchOrig)
            rwa [hCardEq, hMEq, hSubN] at hOrig

/-- Master Reduction Theorem (`emc_of_alBound_pred`): assuming
`∀ r' s', 3 ≤ r' → r' ≤ r → 1 ≤ s' → ALBound (r' - 1) r' s' ((s' + 1) * r' - 1)`,
EMC holds for all `1 ≤ r' ≤ r`, `0 < k`, and `r' * k - 1 ≤ n`. -/
theorem emc_of_alBound_pred {r : ℕ}
    (hAL : ∀ r' s' : ℕ, 3 ≤ r' → r' ≤ r → 1 ≤ s' →
      ALBound (r' - 1) r' s' ((s' + 1) * r' - 1))
    {r' k n : ℕ} (hr'1 : 1 ≤ r') (hr'r : r' ≤ r) (hk : 0 < k) (hrk : r' * k - 1 ≤ n) :
    sSup (hypergraphEdgeCounts n r' k) =
      max ((r' * k - 1).choose r') (n.choose r' - (n - k + 1).choose r') :=
  sSup_hypergraphEdgeCounts_eq_max_of_bound hr'1 hk hrk
    (emc_of_alBound_pred_lt
      (fun r'' s'' hr3 hrr hs1 H G hHG _ ↦ hAL r'' s'' hr3 hrr hs1 H G hHG)
      hr'1 hr'r hk hrk)

/-- Alias `emc_of_alBound_codim_one` for the Master Reduction Theorem with the refined
`(complFamily r' G).card < (M' - s').choose r'` hypothesis. -/
theorem emc_of_alBound_codim_one {r : ℕ}
    (hAL : ∀ r' s' : ℕ, 3 ≤ r' → r' ≤ r → 1 ≤ s' →
      ∀ H G : Finset (Finset (Fin ((s' + 1) * r' - 1))),
        IsALPair (r' - 1) r' s' ((s' + 1) * r' - 1) H G →
        (complFamily r' G).card < (((s' + 1) * r' - 1) - s').choose r' →
        (((s' + 1) * r' - 1) - s').choose r' * H.card ≤
          (((s' + 1) * r' - 1).choose (r' - 1) -
            (((s' + 1) * r' - 1) - s').choose (r' - 1)) * (complFamily r' G).card)
    {r' k n : ℕ} (hr'1 : 1 ≤ r') (hr'r : r' ≤ r) (hk : 0 < k) (hrk : r' * k - 1 ≤ n) :
    sSup (hypergraphEdgeCounts n r' k) =
      max ((r' * k - 1).choose r') (n.choose r' - (n - k + 1).choose r') :=
  sSup_hypergraphEdgeCounts_eq_max_of_bound hr'1 hk hrk
    (emc_of_alBound_pred_lt hAL hr'1 hr'r hk hrk)

end Erdos1020
