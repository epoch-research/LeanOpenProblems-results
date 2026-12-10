import Submission.Preliminaries

/-!
# Finite-prefix compactness for the cubic B₃ problem

This module proves a reduction, not either target theorem.  A single cubic
height constant must work at **every rank** of finite designs of arbitrarily
large length.  Kőnig's lemma then produces an infinite design with that same
constant.  Merely bounding the last element of each finite design is not the
hypothesis of the reduction.
-/

open Set Filter

namespace Erdos41Tools
namespace FiniteDesigns

lemma condition_mono {A B : Set ℕ} {n : ℕ}
    (hA : NtupleCondition A n) (hBA : B ⊆ A) : NtupleCondition B n := by
  intro I J hI hJ hIc hJc heq
  exact hA I J (fun x hx => hBA (hI x hx)) (fun x hx => hBA (hJ x hx)) hIc hJc heq

/-- The bound is imposed separately at each rank, independently of the final
length of the design. -/
def Data (C n : ℕ) := (i : Fin n) → Fin (C * (i.val + 1) ^ 3 + 1)

def values {C n : ℕ} (f : Data C n) (i : Fin n) : ℕ := (f i).val

def Good {C n : ℕ} (f : Data C n) : Prop :=
  StrictMono (values f) ∧ (∀ i, 0 < values f i) ∧
    NtupleCondition (Set.range (values f)) 3

def Design (C n : ℕ) := {f : Data C n // Good f}

instance (C n : ℕ) : Finite (Data C n) := by
  unfold Data
  infer_instance

instance (C n : ℕ) : Finite (Design C n) := by
  unfold Design
  infer_instance

/-- Restrict a design to its first `i` ranks. -/
def restrict {C i j : ℕ} (hij : i ≤ j) (f : Design C j) : Design C i := by
  let g : Data C i := fun k => f.val (k.castLE hij)
  refine ⟨g, ?_, ?_, ?_⟩
  · intro k l hkl
    exact f.property.1 (show k.castLE hij < l.castLE hij from hkl)
  · intro k
    exact f.property.2.1 (k.castLE hij)
  · apply condition_mono f.property.2.2
    rintro x ⟨k, rfl⟩
    exact ⟨k.castLE hij, rfl⟩

lemma restrict_refl {C i : ℕ} (f : Design C i) : restrict le_rfl f = f := by
  apply Subtype.ext
  funext k
  rfl

lemma restrict_trans {C i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k)
    (f : Design C k) : restrict hij (restrict hjk f) = restrict (hij.trans hjk) f := by
  apply Subtype.ext
  funext x
  rfl

/-- An actual infinite design, with one fixed height constant at every rank. -/
def InfiniteDesign (C : ℕ) : Prop :=
  ∃ f : ℕ → ℕ, StrictMono f ∧
    (∀ i, 0 < f i ∧ f i ≤ C * (i + 1) ^ 3) ∧
    NtupleCondition (Set.range f) 3

theorem infinite_of_all_finite (C : ℕ)
    (h : ∀ n, Nonempty (Design C n)) : InfiniteDesign C := by
  classical
  let : ∀ n, Nonempty (Design C n) := h
  obtain ⟨g, hg⟩ := exists_seq_forall_proj_of_forall_finite
    (α := Design C) (@restrict C)
    (by intro i a; exact restrict_refl a)
    (by intro i j k hij hjk a; exact restrict_trans hij hjk a)
    (fun _ _ => Set.toFinite _)
  let f : ℕ → ℕ := fun i => values (g (i + 1)).val ⟨i, Nat.lt_succ_self i⟩
  have hpref : ∀ n i (hi : i < n), f i = values (g n).val ⟨i, hi⟩ := by
    intro n i hi
    have hh := hg (Nat.succ_le_of_lt hi)
    have hv := congrArg (fun d : Design C (i + 1) =>
      values d.val ⟨i, Nat.lt_succ_self i⟩) hh
    exact hv.symm
  refine ⟨f, ?_, ?_, ?_⟩
  · intro i j hij
    rw [hpref (j + 1) i (by omega), hpref (j + 1) j (by omega)]
    exact (g (j + 1)).property.1 hij
  · intro i
    refine ⟨(g (i + 1)).property.2.1 _, ?_⟩
    exact Nat.le_of_lt_succ ((g (i + 1)).val ⟨i, Nat.lt_succ_self i⟩).isLt
  · apply (condition_is_full_B3 _).2
    rintro a ⟨i, rfl⟩ b ⟨j, rfl⟩ c ⟨k, rfl⟩
      d ⟨l, rfl⟩ e ⟨m, rfl⟩ z ⟨p, rfl⟩ heq
    let n := i + j + k + l + m + p + 1
    have hm (r : ℕ) (hr : r < n) : f r ∈ Set.range (values (g n).val) :=
      ⟨⟨r, hr⟩, (hpref n r hr).symm⟩
    exact (condition_is_full_B3 _).1 (g n).property.2.2
      (f i) (hm i (by dsimp [n]; omega))
      (f j) (hm j (by dsimp [n]; omega))
      (f k) (hm k (by dsimp [n]; omega))
      (f l) (hm l (by dsimp [n]; omega))
      (f m) (hm m (by dsimp [n]; omega))
      (f p) (hm p (by dsimp [n]; omega)) heq

theorem all_finite_of_infinite {C : ℕ} (h : InfiniteDesign C) :
    ∀ n, Nonempty (Design C n) := by
  obtain ⟨f, hf, hb, hB⟩ := h
  intro n
  let g : Data C n := fun i => ⟨f i.val, Nat.lt_succ_of_le (hb i.val).2⟩
  refine ⟨⟨g, ?_, ?_, ?_⟩⟩
  · intro i j hij
    exact hf hij
  · intro i
    exact (hb i.val).1
  · apply condition_mono hB
    rintro x ⟨i, rfl⟩
    exact ⟨i.val, rfl⟩

/-- Finite endpoint density alone is not enough: the `Design` predicate retains
all earlier cubic deadlines, using the same constant for every finite length. -/
theorem infinite_iff_all_finite (C : ℕ) :
    InfiniteDesign C ↔ ∀ n, Nonempty (Design C n) :=
  ⟨all_finite_of_infinite, infinite_of_all_finite C⟩

lemma range_count {f : ℕ → ℕ} (hf : StrictMono f) (hp : ∀ i, 0 < f i) (i : ℕ) :
    (Set.range f ∩ Icc 1 (f i)).ncard = i + 1 := by
  have heq : Set.range f ∩ Icc 1 (f i) = f '' Iic i := by
    ext x
    constructor
    · rintro ⟨⟨j, rfl⟩, hlow, hhigh⟩
      exact ⟨j, hf.le_iff_le.mp hhigh, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨⟨j, rfl⟩, hp j, hf.monotone hj⟩
  rw [heq, Set.ncard_image_of_injective _ hf.injective]
  simp

/-- An infinite design would be a genuine counterexample: its normalized
positive-prefix counts have an eventual positive lower bound. -/
theorem positive_liminf_of_infinite {C : ℕ} (h : InfiniteDesign C) :
    ∃ A : Set ℕ, NtupleCondition A 3 ∧ A.Infinite ∧
      atTop.liminf (ratio A) ≠ 0 := by
  obtain ⟨f, hf, hb, hA⟩ := h
  let A := Set.range f
  have hp : ∀ i, 0 < f i := fun i => (hb i).1
  have hInf : A.Infinite := Set.infinite_range_of_injective hf.injective
  refine ⟨A, hA, hInf, (liminf_ne_zero_iff_eventually_positive A hA).2 ?_⟩
  let D : ℝ := 2 * ((C : ℝ) + 1)
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨1 / D, by positivity, f 0, ?_⟩
  intro N hN
  let m := (A ∩ Icc 1 N).ncard
  have hm : 1 ≤ m := by
    have hh := Set.ncard_le_ncard (show A ∩ Icc 1 (f 0) ⊆ A ∩ Icc 1 N from
      fun x hx => ⟨hx.1, hx.2.1, hx.2.2.trans hN⟩) (truncation_finite A N)
    rw [range_count hf hp 0] at hh
    exact hh
  have hfm : N < f m := by
    by_contra! hle
    have hh := Set.ncard_le_ncard (show A ∩ Icc 1 (f m) ⊆ A ∩ Icc 1 N from
      fun x hx => ⟨hx.1, hx.2.1, hx.2.2.trans hle⟩) (truncation_finite A N)
    rw [range_count hf hp m] at hh
    change m + 1 ≤ m at hh
    omega
  have hbound : (N : ℝ) ≤ C * ((m : ℝ) + 1) ^ 3 := by
    exact_mod_cast hfm.le.trans (hb m).2
  have hC : (C : ℝ) ≤ ((C : ℝ) + 1) ^ 3 := by
    nlinarith [sq_nonneg (C : ℝ), pow_nonneg (Nat.cast_nonneg C : (0 : ℝ) ≤ C) 3]
  have hr : (N : ℝ) ^ (1 / 3 : ℝ) ≤ ((C : ℝ) + 1) * ((m : ℝ) + 1) := by
    apply le_of_pow_le_pow_left₀ (by decide : (3 : ℕ) ≠ 0) (by positivity)
    rw [denominator_cube, mul_pow]
    exact hbound.trans (mul_le_mul_of_nonneg_right hC (by positivity))
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hden : 0 < (N : ℝ) ^ (1 / 3 : ℝ) :=
    denominator_pos N ((hp 0).trans_le hN)
  change 1 / D ≤ (m : ℝ) / (N : ℝ) ^ (1 / 3 : ℝ)
  apply (div_le_div_iff₀ hD hden).2
  dsimp [D]
  nlinarith [mul_nonneg (show (0 : ℝ) ≤ C + 1 by positivity) (sub_nonneg.mpr hmR)]

/-- A positive lower cubic density gives an increasing positive enumeration
obeying one natural-number cubic height constant. -/
theorem infinite_of_positive_liminf (A : Set ℕ) (hA : NtupleCondition A 3)
    (hInf : A.Infinite) (hpos : atTop.liminf (ratio A) ≠ 0) :
    ∃ C : ℕ, InfiniteDesign C := by
  classical
  obtain ⟨c, hc, M, hlow⟩ :=
    (liminf_ne_zero_iff_eventually_positive A hA).1 hpos
  let B := A ∩ Ici 1
  have hBInf : B.Infinite := (hInf.sdiff (Set.finite_singleton 0)).mono (by
    intro x hx
    exact ⟨hx.1, Nat.pos_of_ne_zero (by simpa using hx.2)⟩)
  let f : ℕ → ℕ := Nat.nth (fun x => x ∈ B)
  have hpred : (Set.ofPred (fun x => x ∈ B)).Infinite := hBInf
  have hf : StrictMono f := Nat.nth_strictMono hpred
  have hmem : ∀ i, f i ∈ B := Nat.nth_mem_of_infinite hpred
  have hrange : Set.range f = B := Nat.range_nth_of_infinite hpred
  have hp : ∀ i, 0 < f i := fun i => (hmem i).2
  obtain ⟨D, hD⟩ := exists_nat_gt (1 / c ^ 3)
  let C := D + M + 1
  refine ⟨C, f, hf, ?_, ?_⟩
  · intro i
    refine ⟨hp i, ?_⟩
    by_cases hi : f i < M
    · have hC : M ≤ C := by dsimp [C]; omega
      calc
        f i ≤ M := hi.le
        _ ≤ C := hC
        _ ≤ C * (i + 1) ^ 3 := by
          simpa using Nat.mul_le_mul_left C (one_le_pow₀ (by omega : 1 ≤ i + 1))
    · have hiM : M ≤ f i := by omega
      have hcount : (A ∩ Icc 1 (f i)).ncard = i + 1 := by
        have heq : A ∩ Icc 1 (f i) = Set.range f ∩ Icc 1 (f i) := by
          rw [hrange]
          ext x
          simp only [B, mem_inter_iff, mem_Icc, mem_Ici]
          tauto
        rw [heq, range_count hf hp]
      have hh := hlow (f i) hiM
      unfold ratio at hh
      rw [hcount] at hh
      have hmul : c * ((f i : ℕ) : ℝ) ^ (1 / 3 : ℝ) ≤ (i + 1 : ℕ) :=
        (le_div_iff₀ (denominator_pos _ (hp i))).1 hh
      have hcub := pow_le_pow_left₀ (by positivity :
        (0 : ℝ) ≤ c * ((f i : ℕ) : ℝ) ^ (1 / 3 : ℝ)) hmul 3
      rw [mul_pow, denominator_cube] at hcub
      have hdiv : (f i : ℝ) ≤ (1 / c ^ 3) * ((i + 1 : ℕ) : ℝ) ^ 3 := by
        have hh' : (f i : ℝ) ≤ ((i + 1 : ℕ) : ℝ) ^ 3 / c ^ 3 :=
          (le_div_iff₀ (pow_pos hc 3)).2 (by simpa [mul_comm] using hcub)
        simpa [div_eq_mul_inv, mul_comm, mul_left_comm] using hh'
      have hDC : (D : ℝ) ≤ C := by exact_mod_cast (show D ≤ C by dsimp [C]; omega)
      have hfinal : (f i : ℝ) ≤ C * ((i + 1 : ℕ) : ℝ) ^ 3 :=
        hdiv.trans (mul_le_mul_of_nonneg_right (hD.le.trans hDC) (by positivity))
      exact_mod_cast hfinal
  · rw [hrange]
    exact condition_mono hA inter_subset_left

/-- Exact finite formulation of the unresolved alternative.  This theorem
establishes only the equivalence; it proves neither side. -/
theorem counterexample_iff_finite_designs :
    (∃ A : Set ℕ, NtupleCondition A 3 ∧ A.Infinite ∧ atTop.liminf (ratio A) ≠ 0) ↔
      ∃ C : ℕ, ∀ n, Nonempty (Design C n) := by
  constructor
  · rintro ⟨A, hA, hInf, hpos⟩
    obtain ⟨C, hC⟩ := infinite_of_positive_liminf A hA hInf hpos
    exact ⟨C, all_finite_of_infinite hC⟩
  · rintro ⟨C, hC⟩
    exact positive_liminf_of_infinite (infinite_of_all_finite C hC)

/-- The conjecture is equivalent to a finite obstruction for each fixed cubic
height constant.  No such family of obstructions is supplied here. -/
theorem conjecture_iff_finite_obstruction :
    (∀ A : Set ℕ, NtupleCondition A 3 → A.Infinite →
      atTop.liminf (ratio A) = 0) ↔
      ∀ C : ℕ, ∃ n : ℕ, IsEmpty (Design C n) := by
  classical
  rw [← not_iff_not]
  push Not
  simpa only [not_isEmpty_iff] using counterexample_iff_finite_designs

end FiniteDesigns
end Erdos41Tools
