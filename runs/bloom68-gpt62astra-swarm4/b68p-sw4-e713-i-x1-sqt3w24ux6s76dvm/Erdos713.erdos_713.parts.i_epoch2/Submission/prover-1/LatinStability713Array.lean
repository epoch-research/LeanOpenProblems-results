import Submission.LatinStability713Metric
import Mathlib.Logic.Equiv.Fintype

/-! # Counting ordered intercalates in a partial Latin array

A missing entry is `none`. Rows, columns and symbols are three (independently
labelled) copies of one finite index type. Only *rows* are completed to
permutations. The column-injectivity condition is retained on original cells.
-/
noncomputable section
namespace LatinStability713
open Equiv Function Finset
open scoped Classical

variable {U V : Type*} [Fintype U] [Fintype V] {ε : ℝ}

structure PartialLatin (U : Type*) where
  cell : U → U → Option U
  row_inj : ∀ {r c d u}, cell r c = some u → cell r d = some u → c = d
  col_inj : ∀ {r s c u}, cell r c = some u → cell s c = some u → r = s

/-- Rows completed to permutations. `orig` marks the cells that were filled
before completion (so there is no column hypothesis on the other cells). -/
structure SampledRows (U : Type*) [Fintype U] (ε : ℝ) where
  row : U → Perm U
  orig : U → U → Prop
  latin : ∀ i j c, orig i c → orig j c → row i c = row j c → i = j
  holes : avg (fun i ↦ prob (fun c ↦ ¬orig i c)) ≤ ε
  relative : avg (fun i ↦ avg (fun j ↦ sqErr ((row j)⁻¹ * row i))) ≤ ε

/-- The input needed from intercalate counting after row normalization. `miss a`
is the fraction of the original cells missing in row `a`. -/
structure AveragedRows (U : Type*) [Fintype U] (ε : ℝ) where
  row : U → Perm U
  miss : U → ℝ
  miss_nonneg : ∀ a, 0 ≤ miss a
  separation : ∀ a b, a ≠ b → 1 - miss a - miss b ≤ hd (row a) (row b)
  few_missing : avg miss ≤ ε
  almost_square : avg (fun a ↦ sqErr (row a)) ≤ ε
  almost_product : avg (fun a ↦ avg (prodErr row a)) ≤ 13*ε

private theorem avg_prod (f : U × V → ℝ) :
    avg f = avg (fun u ↦ avg (fun v ↦ f (u,v))) := by
  simpa only [avg, univ_product_univ] using Finset.expect_product univ univ f

namespace PartialLatin
variable (A : PartialLatin U)

def Filled (r c : U) : Prop := ∃ u, A.cell r c = some u

/-- An ordered intercalate is counted by its *triple* of a first row, a
second row and a first column. A nondegenerate opposite column must exist.
It is unique by row injectivity. -/
def Inter (r s c : U) : Prop := r ≠ s ∧ ∃ d u v, c ≠ d ∧ u ≠ v ∧
  A.cell r c = some u ∧ A.cell s d = some u ∧ A.cell r d = some v ∧ A.cell s c = some v

def intercalateCount : ℕ := (univ.filter (fun x : U × U × U ↦ A.Inter x.1 x.2.1 x.2.2)).card

omit [Fintype U] in
theorem inter_filled {r s c : U} (h : A.Inter r s c) : A.Filled r c := by
  obtain ⟨_, d, u, v, _, _, hc, _⟩ := h; exact ⟨u,hc⟩

theorem complete_row (r : U) : ∃ f : Perm U, ∀ c u, A.cell r c = some u → f c = u := by
  let D := {c // A.Filled r c}
  let sym (x : D) := x.2.choose
  have cell_eq (x : D) : A.cell r x.val = some (sym x) := x.2.choose_spec
  have hinj : Injective sym := by
    intro x y h; apply Subtype.ext; exact A.row_inj (cell_eq x) (h ▸ cell_eq y)
  obtain ⟨f,hf⟩ := Perm.exists_extending_pair (fun x : D ↦ x.val) sym Subtype.val_injective hinj
  refine ⟨f, fun c u h ↦ ?_⟩
  let x : D := ⟨c,u,h⟩
  exact (hf x).trans (Option.some.inj ((cell_eq x).symm.trans h))

theorem failure_rate [Nonempty U] (hcount : (1-ε)*(Fintype.card U : ℝ)^3 ≤ A.intercalateCount) :
    avg (fun i ↦ avg fun j ↦ prob fun c ↦ ¬A.Inter i j c) ≤ ε := by
  let P (x : U × U × U) := A.Inter x.1 x.2.1 x.2.2
  have hp : 1-ε ≤ prob P := by
    rw [prob_eq_card]; apply (le_div_iff₀ (by positivity)).2
    simpa only [P, intercalateCount, Fintype.card_prod, Nat.cast_mul, pow_succ, pow_zero,
      one_mul, mul_assoc] using hcount
  have hb : prob (fun x ↦ ¬P x) ≤ ε := by rw [prob_not]; linarith only [hp]
  unfold prob at hb ⊢
  rw [avg_prod] at hb
  simpa only [avg_prod (U := U) (V := U), P] using hb

omit [Fintype U] in
/-- Every intercalate certifies a fixed point of the square of a relative
row permutation in *any* completion of the rows. -/
theorem inter_fixed (f : U → Perm U) (hf : ∀ i c u, A.cell i c = some u → f i c = u)
    {i j c} (h : A.Inter i j c) : let g := (f j)⁻¹ * f i; (g*g) c = c := by
  obtain ⟨_, d, u, v, _, _, hic,hjd,hid,hjc⟩ := h
  have h₁ : (f j).symm (f i c) = d := by rw [hf _ _ _ hic, ← hf _ _ _ hjd, symm_apply_apply]
  have h₂ : (f j).symm (f i d) = c := by rw [hf _ _ _ hid, ← hf _ _ _ hjc, symm_apply_apply]
  change (f j).symm (f i ((f j).symm (f i c))) = c
  rw [h₁, h₂]

/-- Raw counting reduction: the missing-cell rate and the average relative
square error are each at most the intercalate deficit. -/
def complete [Nonempty U] (hcount : (1-ε)*(Fintype.card U : ℝ)^3 ≤ A.intercalateCount) :
    SampledRows U ε := by
  choose f hf using A.complete_row
  refine ⟨f, A.Filled, ?_, ?_, ?_⟩
  · rintro i j c ⟨u,hu⟩ ⟨v,hv⟩ he
    rw [hf _ _ _ hu, hf _ _ _ hv] at he
    exact A.col_inj (he ▸ hu) hv
  · apply le_trans _ (A.failure_rate hcount); apply avg_mono; intro i
    have h (j : U) : prob (fun c ↦ ¬A.Filled i c) ≤ prob (fun c ↦ ¬A.Inter i j c) :=
      prob_mono fun _ ↦ mt A.inter_filled
    simpa using avg_mono h
  · apply le_trans _ (A.failure_rate hcount); apply avg_mono; intro i; apply avg_mono; intro j
    exact prob_mono (fun c ↦ mt (A.inter_fixed f hf (i := i) (j := j) (c := c)))

end PartialLatin
end LatinStability713
#print axioms LatinStability713.PartialLatin.complete
