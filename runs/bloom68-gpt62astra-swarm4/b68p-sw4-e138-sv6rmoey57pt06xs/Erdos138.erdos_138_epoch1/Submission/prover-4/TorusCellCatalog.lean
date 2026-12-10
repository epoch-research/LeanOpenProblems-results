import FormalConjecturesUtil
import Submission.TorusCuts

/-!
# Catalogs of coarse one-coordinate torus words

After fixing the observed cell at one time and a slope within `1 / Q` of the
true slope, only two real parameters remain: the position within that cell
and the scaled slope error. Closed affine cuts in these parameters recover
all the residual floors, with ties assigned to the correct half-open cells.
-/

namespace Torus138

noncomputable section

/-- The coarse cell of the circle rotation with intercept `u` and slope `β`,
observed at each of the times `0, …, k - 1`. -/
def cellWord1 (k Q : ℕ) (u β : ℝ) (t : Fin k) : ℤ :=
  ⌊(Q : ℝ) * Int.fract (u + (t.val : ℝ) * β)⌋

private theorem floor_mul_fract_emod (Q : ℕ) (x : ℝ) :
    ⌊(Q : ℝ) * Int.fract x⌋ = ⌊(Q : ℝ) * x⌋ % (Q : ℤ) := by
  rcases eq_zero_or_pos Q with rfl | hQ
  · simp
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hsplit : ⌊(Q : ℝ) * x⌋ = ⌊(Q : ℝ) * Int.fract x⌋ + (Q : ℤ) * ⌊x⌋ := by
    rw [← Int.floor_add_intCast]
    congr 1
    push_cast
    rw [Int.fract]
    ring
  rw [hsplit, Int.add_mul_emod_self_left]
  symm
  apply Int.emod_eq_of_lt
  · exact Int.floor_nonneg.mpr (mul_nonneg hQR.le (Int.fract_nonneg x))
  · apply Int.floor_lt.mpr
    simpa using mul_lt_mul_of_pos_left (Int.fract_lt_one x) hQR

/-- Exact rebasing formula, also for negative time differences. The two floors
in the numerator split the known slope and the bounded residual respectively. -/
theorem cellWord1_rebase (k Q : ℕ) (u β α : ℝ) (t₀ t : Fin k) :
    let v := Int.fract (u + (t₀.val : ℝ) * β)
    let d := (t.val : ℝ) - (t₀.val : ℝ)
    cellWord1 k Q u β t =
      (cellWord1 k Q u β t₀ + ⌊(Q : ℝ) * d * α⌋ +
        ⌊Int.fract ((Q : ℝ) * v) + d * ((Q : ℝ) * (β - α)) +
          Int.fract ((Q : ℝ) * d * α)⌋) % (Q : ℤ) := by
  let v := Int.fract (u + (t₀.val : ℝ) * β)
  let d := (t.val : ℝ) - (t₀.val : ℝ)
  change ⌊(Q : ℝ) * Int.fract (u + (t.val : ℝ) * β)⌋ =
    (⌊(Q : ℝ) * v⌋ + ⌊(Q : ℝ) * d * α⌋ +
      ⌊Int.fract ((Q : ℝ) * v) + d * ((Q : ℝ) * (β - α)) +
        Int.fract ((Q : ℝ) * d * α)⌋) % (Q : ℤ)
  have hstep : Int.fract (u + (t.val : ℝ) * β) = Int.fract (v + d * β) := by
    have heq : v + d * β = u + (t.val : ℝ) * β - ⌊u + (t₀.val : ℝ) * β⌋ := by
      dsimp only [v, d, Int.fract]
      ring
    rw [heq, Int.fract_sub_intCast]
  rw [hstep, floor_mul_fract_emod]
  apply congrArg (fun n : ℤ => n % (Q : ℤ))
  rw [← Int.floor_intCast_add]
  congr 1
  rw [Int.cast_add]
  simp only [Int.fract]
  ring

private abbrev CellCut (k : ℕ) := Fin k × Fin (2 * k + 3)

private def delta {k : ℕ} (t₀ t : Fin k) : ℝ := (t.val : ℝ) - (t₀.val : ℝ)

private def drift {k : ℕ} (Q : ℕ) (t₀ : Fin k) (α : ℝ) (t : Fin k) : ℝ :=
  (Q : ℝ) * delta t₀ t * α

private def level {k : ℕ} (j : Fin (2 * k + 3)) : ℤ := (j.val : ℤ) - (k : ℤ)

private def cellNormals {k : ℕ} (t₀ : Fin k) (i : CellCut k) : Fin 2 → ℝ :=
  ![1, delta t₀ i.1]

private def cellBounds {k : ℕ} (Q : ℕ) (t₀ : Fin k) (α : ℝ) (i : CellCut k) : ℝ :=
  (level i.2 : ℝ) - Int.fract (drift Q t₀ α i.1)

private def readCut {k : ℕ} (s : Finset (CellCut k)) (t : Fin k) : ℤ :=
  (((Finset.univ.filter fun j : Fin (2 * k + 3) => (t, j) ∈ s).sup Fin.val : ℕ) : ℤ) - k

private theorem readCut_spec {k : ℕ} {s : Finset (CellCut k)} {t : Fin k} {n : ℤ}
    (hlo : -(k : ℤ) ≤ n) (hhi : n < (k : ℤ) + 3)
    (hs : ∀ j : Fin (2 * k + 3), (t, j) ∈ s ↔ level j ≤ n) : readCut s t = n := by
  let v : Fin (2 * k + 3) := ⟨(n + k).toNat, by omega⟩
  have hv : (v.val : ℤ) = n + k := by dsimp [v]; omega
  let a := Finset.univ.filter fun j : Fin (2 * k + 3) => (t, j) ∈ s
  have hvm : v ∈ a := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, (hs v).2 (by unfold level; omega)⟩
  have hsup : a.sup Fin.val = v.val := by
    refine le_antisymm (Finset.sup_le ?_) (Finset.le_sup hvm)
    intro j hj
    have hjle := (hs j).1 (Finset.mem_filter.mp hj).2
    unfold level at hjle
    omega
  change ((a.sup Fin.val : ℕ) : ℤ) - k = n
  rw [hsup, hv]
  omega

private theorem readCut_at {k : ℕ} (Q : ℕ) (t₀ : Fin k) (α z θ : ℝ)
    (hz₀ : 0 ≤ z) (hz₁ : z < 1) (hθ : |θ| ≤ 1) (t : Fin k) :
    readCut (Finset.univ.filter fun i : CellCut k => cellBounds Q t₀ α i ≤
      ∑ j, cellNormals t₀ i j * ![z, θ] j) t =
      ⌊z + delta t₀ t * θ + Int.fract (drift Q t₀ α t)⌋ := by
  have ht : (t.val : ℝ) ≤ k := by exact_mod_cast t.isLt.le
  have ht₀ : (t₀.val : ℝ) ≤ k := by exact_mod_cast t₀.isLt.le
  have hd : |delta t₀ t| ≤ k := by
    rw [delta, abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) t.val, Nat.cast_nonneg (α := ℝ) t₀.val]
  have hp : |delta t₀ t * θ| ≤ k := calc
    _ = |delta t₀ t| * |θ| := abs_mul _ _
    _ ≤ |delta t₀ t| * 1 := mul_le_mul_of_nonneg_left hθ (abs_nonneg _)
    _ ≤ k := by simpa using hd
  obtain ⟨hlo, hhi⟩ := abs_le.mp hp
  apply readCut_spec
  · rw [Int.le_floor, Int.cast_neg, Int.cast_natCast]
    linarith [Int.fract_nonneg (drift Q t₀ α t)]
  · rw [Int.floor_lt, Int.cast_add, Int.cast_natCast, Int.cast_ofNat]
    linarith [Int.fract_lt_one (drift Q t₀ α t)]
  · intro j
    simp [cellBounds, cellNormals, Fin.sum_univ_two, Int.le_floor]

private def decodeCell {k : ℕ} (Q : ℕ) (m : ℤ) (t₀ : Fin k) (α : ℝ)
    (s : Finset (CellCut k)) (t : Fin k) : ℤ :=
  (m + ⌊drift Q t₀ α t⌋ + readCut s t) % (Q : ℤ)

/-- Finite catalog through a specified time and cell with an approximating slope `α`.
There is no denominator restriction on `α`. -/
def cellCatalog1 (k Q : ℕ) (m : ℤ) (t₀ : Fin k) (α : ℝ) : Finset (Fin k → ℤ) := by
  classical
  exact ((cutCatalog 2 (cellNormals t₀) (cellBounds Q t₀ α)).image (decodeCell Q m t₀ α)).filter
    fun f => ∃ u β : ℝ, f = cellWord1 k Q u β ∧ f t₀ = m ∧ |(Q : ℝ) * (β - α)| ≤ 1

/-- Every orbit satisfying the specified cell and the scaled slope bound is in the catalog. -/
theorem mem_cellCatalog1 {k Q : ℕ} {m : ℤ} {t₀ : Fin k} {α u β : ℝ}
    (hm : cellWord1 k Q u β t₀ = m) (hβ : |(Q : ℝ) * (β - α)| ≤ 1) :
    cellWord1 k Q u β ∈ cellCatalog1 k Q m t₀ α := by
  classical
  apply Finset.mem_filter.mpr
  refine ⟨?_, u, β, rfl, hm, hβ⟩
  let z := Int.fract ((Q : ℝ) * Int.fract (u + (t₀.val : ℝ) * β))
  let θ := (Q : ℝ) * (β - α)
  apply Finset.mem_image.mpr
  refine ⟨_, mem_cutCatalog 2 (cellNormals t₀) (cellBounds Q t₀ α) ![z, θ], ?_⟩
  funext t
  unfold decodeCell
  rw [readCut_at Q t₀ α z θ (Int.fract_nonneg _) (Int.fract_lt_one _) hβ t, ← hm]
  exact (cellWord1_rebase k Q u β α t₀ t).symm

/-- The catalog contains exactly the words with the indicated realization, not merely a cover. -/
theorem mem_cellCatalog1_iff {k Q : ℕ} {m : ℤ} {t₀ : Fin k} {α : ℝ} {f : Fin k → ℤ} :
    f ∈ cellCatalog1 k Q m t₀ α ↔
      ∃ u β : ℝ, f = cellWord1 k Q u β ∧ f t₀ = m ∧ |(Q : ℝ) * (β - α)| ≤ 1 := by
  classical
  constructor
  · exact fun h => (Finset.mem_filter.mp h).2
  · rintro ⟨u, β, rfl, hm, hβ⟩
    exact mem_cellCatalog1 hm hβ

/-- Count from `k * (2*k + 3)` affine cuts in two real parameters. -/
theorem card_cellCatalog1_le_cuts (k Q : ℕ) (m : ℤ) (t₀ : Fin k) (α : ℝ) :
    (cellCatalog1 k Q m t₀ α).card ≤ (k * (2 * k + 3) + 1) ^ 2 := by
  classical
  apply (Finset.card_filter_le ..).trans
  apply Finset.card_image_le.trans
  simpa only [CellCut, Fintype.card_prod, Fintype.card_fin] using
    card_cutCatalog_le_pow_dim 2 (cellNormals t₀) (cellBounds Q t₀ α)

/-- An absolute polynomial bound independent of `Q`, the anchor cell, and the slope. -/
theorem card_cellCatalog1 (k Q : ℕ) (m : ℤ) (t₀ : Fin k) (α : ℝ) :
    (cellCatalog1 k Q m t₀ α).card ≤ (k + 2) ^ 6 := by
  calc
    _ ≤ (k * (2 * k + 3) + 1) ^ 2 := card_cellCatalog1_le_cuts k Q m t₀ α
    _ ≤ ((k + 2) ^ 3) ^ 2 := by
      apply Nat.pow_le_pow_left
      nlinarith [Nat.zero_le (k ^ 3), Nat.zero_le (k ^ 2)]
    _ = (k + 2) ^ 6 := by rw [← pow_mul]

/-- Reduction of the slope modulo one does not change any observation at integer times. -/
theorem cellWord1_fract_slope (k Q : ℕ) (u β : ℝ) :
    cellWord1 k Q u (Int.fract β) = cellWord1 k Q u β := by
  funext t
  have heq : u + (t.val : ℝ) * Int.fract β =
      u + (t.val : ℝ) * β - (((t.val : ℤ) * ⌊β⌋ : ℤ) : ℝ) := by
    push_cast
    rw [Int.fract]
    ring
  simp only [cellWord1, heq, Int.fract_sub_intCast]

/-- Catalog through one cell, without any slope restriction. For `Q > 0` it is
covered by `Q` approximating slopes `j / Q`; the `Q = 0` case uses just one slope. -/
def cellCatalogAny1 (k Q : ℕ) (m : ℤ) (t₀ : Fin k) : Finset (Fin k → ℤ) := by
  classical
  exact (Finset.range (max 1 Q)).biUnion fun j => cellCatalog1 k Q m t₀ ((j : ℝ) / Q)

/-- Unconditional coverage in the slope variable, still fixing the observed cell at `t₀`. -/
theorem mem_cellCatalogAny1 {k Q : ℕ} {m : ℤ} {t₀ : Fin k} {u β : ℝ}
    (hm : cellWord1 k Q u β t₀ = m) : cellWord1 k Q u β ∈ cellCatalogAny1 k Q m t₀ := by
  classical
  apply Finset.mem_biUnion.mpr
  rcases eq_zero_or_pos Q with rfl | hQ
  · exact ⟨0, by simp, mem_cellCatalog1 hm (by simp)⟩
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ
  let γ := Int.fract β
  let j := ⌊(Q : ℝ) * γ⌋₊
  have hnonneg : 0 ≤ (Q : ℝ) * γ := mul_nonneg hQR.le (Int.fract_nonneg _)
  have hj : j < Q := (Nat.floor_lt hnonneg).2 (by
    simpa using mul_lt_mul_of_pos_left (Int.fract_lt_one β) hQR)
  refine ⟨j, Finset.mem_range.mpr (hj.trans_le (le_max_right 1 Q)), ?_⟩
  rw [← cellWord1_fract_slope k Q u β] at hm ⊢
  apply mem_cellCatalog1 hm
  change |(Q : ℝ) * (γ - (j : ℝ) / Q)| ≤ 1
  have hlo : (j : ℝ) ≤ (Q : ℝ) * γ := Nat.floor_le hnonneg
  have hhi : (Q : ℝ) * γ < (j : ℝ) + 1 := Nat.lt_floor_add_one _
  rw [mul_sub, mul_div_cancel₀ _ hQR.ne', abs_of_nonneg (sub_nonneg.mpr hlo)]
  linarith

theorem mem_cellCatalogAny1_iff {k Q : ℕ} {m : ℤ} {t₀ : Fin k} {f : Fin k → ℤ} :
    f ∈ cellCatalogAny1 k Q m t₀ ↔ ∃ u β : ℝ, f = cellWord1 k Q u β ∧ f t₀ = m := by
  classical
  constructor
  · intro h
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp h
    obtain ⟨u, β, he, hm, _⟩ := mem_cellCatalog1_iff.mp hj
    exact ⟨u, β, he, hm⟩
  · rintro ⟨u, β, rfl, hm⟩
    exact mem_cellCatalogAny1 hm

theorem card_cellCatalogAny1 (k Q : ℕ) (m : ℤ) (t₀ : Fin k) :
    (cellCatalogAny1 k Q m t₀).card ≤ max 1 Q * (k + 2) ^ 6 := by
  classical
  apply Finset.card_biUnion_le.trans
  calc
    _ ≤ ∑ _ ∈ Finset.range (max 1 Q), (k + 2) ^ 6 :=
      Finset.sum_le_sum fun j _ => card_cellCatalog1 k Q m t₀ ((j : ℝ) / Q)
    _ = _ := by simp

theorem card_cellCatalogAny1_of_pos (k Q : ℕ) (m : ℤ) (t₀ : Fin k) (hQ : 0 < Q) :
    (cellCatalogAny1 k Q m t₀).card ≤ Q * (k + 2) ^ 6 := by
  simpa [max_eq_right (Nat.succ_le_of_lt hQ)] using card_cellCatalogAny1 k Q m t₀

end

end Torus138
