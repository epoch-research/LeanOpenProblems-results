import FormalConjecturesUtil
import Submission.PadeSystem

/-!
# Upper-Triangular Lattice Rounding and Padé Kernel Bounds
-/

namespace Erdos68

lemma A_val_zero (R r : ℕ) :
    A_val R r (fun _ ↦ 0) = 0 := by
  unfold A_val
  simp

lemma A_val_add (R r : ℕ) (b₁ b₂ : ℕ × ℕ × ℕ → ℝ) :
    A_val R r (fun v ↦ b₁ v + b₂ v) = A_val R r b₁ + A_val R r b₂ := by
  unfold A_val
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun v _ ↦ ?_)
  ring

lemma A_val_smul (R r : ℕ) (c : ℝ) (b : ℕ × ℕ × ℕ → ℝ) :
    A_val R r (fun v ↦ c * b v) = c * A_val R r b := by
  unfold A_val
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun v _ ↦ ?_)
  ring

lemma A_val_sum {ι : Type*} (s : Finset ι) (R r : ℕ) (f : ι → ℕ × ℕ × ℕ → ℝ) :
    A_val R r (fun v ↦ ∑ i ∈ s, f i v) = ∑ i ∈ s, A_val R r (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [A_val_zero]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [A_val_add, ih]

lemma rowSum_zero (R j : ℕ) :
    rowSum R j (fun _ ↦ 0) = 0 := by
  unfold rowSum
  simp

lemma rowSum_add (R j : ℕ) (b₁ b₂ : ℕ × ℕ × ℕ → ℝ) :
    rowSum R j (fun v ↦ b₁ v + b₂ v) = rowSum R j b₁ + rowSum R j b₂ := by
  unfold rowSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun v _ ↦ ?_)
  ring

lemma rowSum_smul (R j : ℕ) (c : ℝ) (b : ℕ × ℕ × ℕ → ℝ) :
    rowSum R j (fun v ↦ c * b v) = c * rowSum R j b := by
  unfold rowSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun v _ ↦ ?_)
  ring

lemma rowSum_sum {ι : Type*} (s : Finset ι) (R j : ℕ) (f : ι → ℕ × ℕ × ℕ → ℝ) :
    rowSum R j (fun v ↦ ∑ i ∈ s, f i v) = ∑ i ∈ s, rowSum R j (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rowSum_zero]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [rowSum_add, ih]

lemma isPadeSol_sum {ι : Type*} (s : Finset ι) (R : ℕ) (c : ι → ℝ)
    (g : ι → ℕ × ℕ × ℕ → ℝ) (hg : ∀ i ∈ s, IsPadeSol R (g i)) :
    IsPadeSol R (fun v ↦ ∑ i ∈ s, c i * g i v) := by
  constructor
  · intro r hr
    rw [A_val_sum, A_val_sum]
    refine Finset.sum_congr rfl (fun i hi ↦ ?_)
    rw [A_val_smul, A_val_smul, (hg i hi).sync r hr]
  · intro j hj
    rw [rowSum_sum]
    refine Finset.sum_eq_zero (fun i hi ↦ ?_)
    rw [rowSum_smul, (hg i hi).vanish j hj, mul_zero]

lemma round_nearest_abs_le (x Δ : ℝ) (hΔ : 0 < Δ) :
    ∃ q : ℤ, |x - (q : ℝ) * Δ| ≤ Δ / 2 := by
  use ⌊x / Δ + 1 / 2⌋
  have h1 : (⌊x / Δ + 1 / 2⌋ : ℝ) ≤ x / Δ + 1 / 2 := Int.floor_le (x / Δ + 1 / 2)
  have h2 : x / Δ + 1 / 2 < (⌊x / Δ + 1 / 2⌋ : ℝ) + 1 := Int.lt_floor_add_one (x / Δ + 1 / 2)
  rw [abs_le]
  have h_mul1 : (⌊x / Δ + 1 / 2⌋ : ℝ) * Δ ≤ (x / Δ + 1 / 2) * Δ :=
    mul_le_mul_of_nonneg_right h1 (le_of_lt hΔ)
  have h_mul2 : (x / Δ + 1 / 2) * Δ < ((⌊x / Δ + 1 / 2⌋ : ℝ) + 1) * Δ :=
    mul_lt_mul_of_pos_right h2 hΔ
  have h_div : (x / Δ + 1 / 2) * Δ = x + Δ / 2 := by
    field_simp [ne_of_gt hΔ]
  constructor <;> linarith

/-- Left-to-right upper-triangular integer rounding induction up to stage `m ≤ d`. -/
lemma upper_triangular_rounding_aux {d : ℕ} (hd : 1 ≤ d)
    (g : Fin d → ℕ × ℕ × ℕ → ℝ)
    (w : Fin d → ℕ × ℕ × ℕ → ℝ)
    (Δ : Fin d → ℝ) (hΔ : ∀ i, 0 < Δ i)
    (γ : Fin d → Fin d → ℝ)
    (h_tri : ∀ (i : Fin d) (v : ℕ × ℕ × ℕ),
      g i v = Δ i * w i v + ∑ k ∈ Finset.univ.filter (fun k : Fin d ↦ i < k), γ i k * w k v)
    (m : ℕ) (hm : 1 ≤ m) (hmd : m ≤ d) :
    ∃ (q : Fin d → ℤ) (r : Fin d → ℝ),
      q ⟨0, hd⟩ = 1 ∧
      (∀ i : Fin d, m ≤ i.1 → q i = 0) ∧
      r ⟨0, hd⟩ = Δ ⟨0, hd⟩ ∧
      (∀ i : Fin d, 1 ≤ i.1 → i.1 < m → |r i| ≤ Δ i / 2) ∧
      (∀ v : ℕ × ℕ × ℕ, (∑ i : Fin d, (q i : ℝ) * g i v) = ∑ i : Fin d, r i * w i v) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le hm with h_m0 | h_m_pos
    · -- Base case m + 1 = 1, i.e., m = 0
      have hm0 : m = 0 := by omega
      subst hm0
      let i0 : Fin d := ⟨0, hd⟩
      use (fun i ↦ if i = i0 then 1 else 0)
      use (fun i ↦ if i = i0 then Δ i0 else γ i0 i)
      refine ⟨by simp [i0], ?_, by simp [i0], ?_, ?_⟩
      · intro i hi
        have hne : i ≠ i0 := by
          intro h
          subst h
          dsimp [i0] at hi
          omega
        simp [hne]
      · intro i hi1 hi2
        omega
      · intro v
        simp only [Int.cast_ite, Int.cast_one, Int.cast_zero, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [h_tri i0 v]
        have h_univ : (Finset.univ : Finset (Fin d)) =
            insert i0 (Finset.univ.filter (fun k : Fin d ↦ i0 < k)) := by
          ext k
          simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
          rcases eq_or_lt_of_le (Nat.zero_le k.1) with h_eq | h_lt
          · left
            ext
            exact h_eq.symm
          · right
            exact h_lt
        conv_rhs => rw [h_univ, Finset.sum_insert (by simp)]
        simp only [↓reduceIte]
        congr 1
        refine Finset.sum_congr rfl (fun k hk ↦ ?_)
        rw [Finset.mem_filter] at hk
        have hne : k ≠ i0 := ne_of_gt hk.2
        simp [hne]
    · -- Inductive step from m to m + 1 (where 1 ≤ m < d)
      obtain ⟨q, r, hq0, hq_ge, hr0, hr_le, h_sum⟩ := ih (by omega) (by omega)
      let im : Fin d := ⟨m, hmd⟩
      obtain ⟨qm, hqm⟩ := round_nearest_abs_le (r im) (Δ im) (hΔ im)
      use (fun i ↦ if i = im then -qm else q i)
      use (fun k ↦ r k - (qm : ℝ) * (if k = im then Δ im else if im < k then γ im k else 0))
      have him_ne_zero : im ≠ ⟨0, hd⟩ := by
        intro h
        have : m = 0 := congrArg Fin.val h
        omega
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp [him_ne_zero.symm, hq0]
      · intro i hi
        have hne : i ≠ im := by
          intro h
          subst h
          dsimp [im] at hi
          omega
        simp [hne, hq_ge i (by omega)]
      · have h_not_lt : ¬ (im < ⟨0, hd⟩) := by
          change ¬ (m < 0)
          omega
        simp [him_ne_zero.symm, h_not_lt, hr0]
      · intro i hi1 hi2
        rcases eq_or_lt_of_le (by omega : i.1 ≤ m) with h_eq | h_lt
        · have hi_eq : i = im := Fin.ext h_eq
          subst hi_eq
          simpa using hqm
        · have hne : i ≠ im := by
            intro h
            have : i.1 = m := congrArg Fin.val h
            omega
          have h_not_lt : ¬ (im < i) := by
            change ¬ (m < i.1)
            omega
          simp [hne, h_not_lt, hr_le i hi1 h_lt]
      · intro v
        have h_q_split : (∑ i : Fin d, ((if i = im then -qm else q i : ℤ) : ℝ) * g i v) =
            (∑ i : Fin d, (q i : ℝ) * g i v) - (qm : ℝ) * g im v := by
          have h_q_im : q im = 0 := hq_ge im le_rfl
          have h_congr : ∀ i : Fin d,
              ((if i = im then -qm else q i : ℤ) : ℝ) * g i v =
                (q i : ℝ) * g i v - (if i = im then (qm : ℝ) * g im v else 0) := by
            intro i
            split_ifs with h
            · subst h
              rw [h_q_im]
              push_cast
              ring
            · ring
          simp_rw [h_congr]
          rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ im]
          simp
        rw [h_q_split, h_sum v, h_tri im v]
        have h_tri_sum : Δ im * w im v +
            (∑ k ∈ Finset.univ.filter (fun k : Fin d ↦ im < k), γ im k * w k v) =
            ∑ k : Fin d, (if k = im then Δ im else if im < k then γ im k else 0) * w k v := by
          have h_split : (∑ k : Fin d,
              (if k = im then Δ im else if im < k then γ im k else 0) * w k v) =
              (∑ k : Fin d, if k = im then Δ im * w im v else 0) +
              (∑ k : Fin d, if im < k then γ im k * w k v else 0) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl (fun k _ ↦ ?_)
            by_cases hk : k = im
            · subst hk
              simp
            · simp only [hk, ↓reduceIte, zero_add]
              split_ifs <;> ring
          rw [h_split, Finset.sum_ite_eq' Finset.univ im, ← Finset.sum_filter]
          simp
        rw [h_tri_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun k _ ↦ ?_)
        ring

/-- Zero-Gram-Schmidt Upper-Triangular Rounding Theorem:
Given integer Padé solutions `g_int i` that are upper-triangular with diagonal `Δ i > 0`
in a real basis `w i`, there exists an integer combination `b = ∑ i, q i * g_int i`
whose coordinates `r i` in the `w` basis satisfy `r 0 = Δ 0` and `|r i| ≤ Δ i / 2` for `i ≥ 1`. -/
theorem upper_triangular_rounding {d : ℕ} (hd : 1 ≤ d)
    (g_int : Fin d → ℕ × ℕ × ℕ → ℤ)
    (w : Fin d → ℕ × ℕ × ℕ → ℝ)
    (Δ : Fin d → ℝ) (hΔ : ∀ i, 0 < Δ i)
    (γ : Fin d → Fin d → ℝ)
    (h_tri : ∀ (i : Fin d) (v : ℕ × ℕ × ℕ),
      (g_int i v : ℝ) = Δ i * w i v +
        ∑ k ∈ Finset.univ.filter (fun k : Fin d ↦ i < k), γ i k * w k v) :
    ∃ (b : ℕ × ℕ × ℕ → ℤ) (q : Fin d → ℤ) (r : Fin d → ℝ),
      (∀ v, b v = ∑ i : Fin d, q i * g_int i v) ∧
      r ⟨0, hd⟩ = Δ ⟨0, hd⟩ ∧
      (∀ i : Fin d, 1 ≤ i.1 → |r i| ≤ Δ i / 2) ∧
      (∀ v : ℕ × ℕ × ℕ, (b v : ℝ) = ∑ i : Fin d, r i * w i v) := by
  obtain ⟨q, r, _, _, hr0, hr_le, h_sum⟩ :=
    upper_triangular_rounding_aux hd (fun i v ↦ (g_int i v : ℝ)) w Δ hΔ γ h_tri d hd le_rfl
  refine ⟨fun v ↦ ∑ i : Fin d, q i * g_int i v, q, r, fun _ ↦ rfl, hr0, ?_, ?_⟩
  · intro i hi1
    exact hr_le i hi1 i.2
  · intro v
    push_cast
    exact h_sum v

/-- From an upper-triangular integer Padé basis `g_int` over a real basis `w`, we obtain an integer
Padé solution `b` with explicit triangle-inequality bounds on `∑_v |b v| * varTailBound R v`
and two-sided bounds on `A_val R 1 b`. -/
theorem exists_pade_sol_of_upper_triangular (R : ℕ) {d : ℕ} (hd : 1 ≤ d)
    (g_int : Fin d → ℕ × ℕ × ℕ → ℤ)
    (hg : ∀ i : Fin d, IsPadeSol R (fun v ↦ (g_int i v : ℝ)))
    (w : Fin d → ℕ × ℕ × ℕ → ℝ)
    (Δ : Fin d → ℝ) (hΔ : ∀ i, 0 < Δ i)
    (γ : Fin d → Fin d → ℝ)
    (h_tri : ∀ (i : Fin d) (v : ℕ × ℕ × ℕ),
      (g_int i v : ℝ) = Δ i * w i v +
        ∑ k ∈ Finset.univ.filter (fun k : Fin d ↦ i < k), γ i k * w k v) :
    ∃ b : ℕ × ℕ × ℕ → ℤ,
      IsPadeSol R (fun v ↦ (b v : ℝ)) ∧
      (∑ v ∈ varsFinset R, |(b v : ℝ)| * varTailBound R v) ≤
        (∑ i : Fin d, (if i.1 = 0 then Δ i else Δ i / 2) *
          (∑ v ∈ varsFinset R, |w i v| * varTailBound R v)) ∧
      Δ ⟨0, hd⟩ * A_val R 1 (w ⟨0, hd⟩) -
        (∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ 1 ≤ i.1), (Δ i / 2) * |A_val R 1 (w i)|) ≤
        A_val R 1 (fun v ↦ (b v : ℝ)) ∧
      A_val R 1 (fun v ↦ (b v : ℝ)) ≤
        Δ ⟨0, hd⟩ * A_val R 1 (w ⟨0, hd⟩) +
        (∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ 1 ≤ i.1), (Δ i / 2) * |A_val R 1 (w i)|) := by
  obtain ⟨b, q, r, hb_eq, hr0, hr_le, hb_w⟩ :=
    upper_triangular_rounding hd g_int w Δ hΔ γ h_tri
  use b
  have hb_cast : (fun v ↦ (b v : ℝ)) = (fun v ↦ ∑ i : Fin d, (q i : ℝ) * (g_int i v : ℝ)) := by
    ext v
    rw [hb_eq v]
    push_cast
    rfl
  have hb_pade : IsPadeSol R (fun v ↦ (b v : ℝ)) := by
    rw [hb_cast]
    exact isPadeSol_sum Finset.univ R (fun i ↦ (q i : ℝ)) (fun i v ↦ (g_int i v : ℝ))
      (fun i _ ↦ hg i)
  have hr_bound : ∀ i : Fin d, |r i| ≤ (if i.1 = 0 then Δ i else Δ i / 2) := by
    intro i
    split_ifs with h0
    · have hi0 : i = ⟨0, hd⟩ := Fin.ext h0
      subst hi0
      rw [hr0, abs_of_pos (hΔ ⟨0, hd⟩)]
    · exact hr_le i (by omega)
  refine ⟨hb_pade, ?_, ?_⟩
  · -- Bound on ∑ v, |b v| * varTailBound R v
    have h_ptwise : ∀ v ∈ varsFinset R,
        |(b v : ℝ)| * varTailBound R v ≤
          ∑ i : Fin d, (if i.1 = 0 then Δ i else Δ i / 2) * (|w i v| * varTailBound R v) := by
      intro v _
      have h_vtb_nonneg : 0 ≤ varTailBound R v := by
        unfold varTailBound
        positivity
      rw [hb_w v]
      calc |∑ i : Fin d, r i * w i v| * varTailBound R v
        _ ≤ (∑ i : Fin d, |r i * w i v|) * varTailBound R v :=
          mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) h_vtb_nonneg
        _ = ∑ i : Fin d, |r i| * (|w i v| * varTailBound R v) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun i _ ↦ ?_)
          rw [abs_mul, mul_assoc]
        _ ≤ ∑ i : Fin d, (if i.1 = 0 then Δ i else Δ i / 2) * (|w i v| * varTailBound R v) := by
          refine Finset.sum_le_sum (fun i _ ↦ ?_)
          exact mul_le_mul_of_nonneg_right (hr_bound i) (by positivity)
    calc (∑ v ∈ varsFinset R, |(b v : ℝ)| * varTailBound R v)
      _ ≤ ∑ v ∈ varsFinset R, ∑ i : Fin d,
          (if i.1 = 0 then Δ i else Δ i / 2) * (|w i v| * varTailBound R v) :=
        Finset.sum_le_sum h_ptwise
      _ = ∑ i : Fin d, (if i.1 = 0 then Δ i else Δ i / 2) *
          (∑ v ∈ varsFinset R, |w i v| * varTailBound R v) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun i _ ↦ ?_)
        rw [← Finset.mul_sum]
  · -- Two-sided bound on A_val R 1 b
    have h_A_eq : A_val R 1 (fun v ↦ (b v : ℝ)) = ∑ i : Fin d, r i * A_val R 1 (w i) := by
      have h_fun : (fun v ↦ (b v : ℝ)) = (fun v ↦ ∑ i : Fin d, r i * w i v) := by
        ext v; exact hb_w v
      rw [h_fun, A_val_sum]
      refine Finset.sum_congr rfl (fun i _ ↦ ?_)
      rw [A_val_smul]
    let i0 : Fin d := ⟨0, hd⟩
    have h_univ : (Finset.univ : Finset (Fin d)) =
        insert i0 (Finset.univ.filter (fun i : Fin d ↦ 1 ≤ i.1)) := by
      ext i
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
      rcases eq_or_lt_of_le (Nat.zero_le i.1) with h_eq | h_lt
      · left; exact Fin.ext h_eq.symm
      · right; omega
    have h_not_mem : i0 ∉ Finset.univ.filter (fun i : Fin d ↦ 1 ≤ i.1) := by
      simp [i0]
    have h_sum_split : (∑ i : Fin d, r i * A_val R 1 (w i)) =
        Δ ⟨0, hd⟩ * A_val R 1 (w ⟨0, hd⟩) +
          ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ 1 ≤ i.1), r i * A_val R 1 (w i) := by
      conv_lhs => rw [h_univ]
      rw [Finset.sum_insert h_not_mem, hr0]
    rw [h_A_eq, h_sum_split]
    have h_tail_abs : |∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ 1 ≤ i.1), r i * A_val R 1 (w i)| ≤
        ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ 1 ≤ i.1), (Δ i / 2) * |A_val R 1 (w i)| := by
      calc |∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ 1 ≤ i.1), r i * A_val R 1 (w i)|
        _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ 1 ≤ i.1), |r i * A_val R 1 (w i)| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ 1 ≤ i.1), (Δ i / 2) * |A_val R 1 (w i)| := by
          refine Finset.sum_le_sum (fun i hi ↦ ?_)
          rw [Finset.mem_filter] at hi
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hr_le i hi.2) (abs_nonneg _)
    have h_abs_le := abs_le.mp h_tail_abs
    constructor <;> linarith

/-- Specialization of `exists_pade_sol_of_upper_triangular` when `w i ∈ V_{00}` (`A_val R 1 (w i) = 0`)
for all `i ≥ 1`: the resulting integer Padé solution `b` has `A_val R 1 b = Δ 0 * A_val R 1 (w 0)`
exactly, and satisfies the algebraic domination and upper bound inequalities whenever the
triangle-inequality bound does. -/
theorem exists_algebraic_pade_sol_of_upper_triangular_V00 (R : ℕ) {d : ℕ} (hd : 1 ≤ d)
    (g_int : Fin d → ℕ × ℕ × ℕ → ℤ)
    (hg : ∀ i : Fin d, IsPadeSol R (fun v ↦ (g_int i v : ℝ)))
    (w : Fin d → ℕ × ℕ × ℕ → ℝ)
    (hw_zero : ∀ i : Fin d, 1 ≤ i.1 → A_val R 1 (w i) = 0)
    (Δ : Fin d → ℝ) (hΔ : ∀ i, 0 < Δ i)
    (γ : Fin d → Fin d → ℝ)
    (h_tri : ∀ (i : Fin d) (v : ℕ × ℕ × ℕ),
      (g_int i v : ℝ) = Δ i * w i v +
        ∑ k ∈ Finset.univ.filter (fun k : Fin d ↦ i < k), γ i k * w k v)
    (h_tri_dom : (∑ i : Fin d, (if i.1 = 0 then Δ i else Δ i / 2) *
        (∑ v ∈ varsFinset R, |w i v| * varTailBound R v)) <
      (Δ ⟨0, hd⟩ * A_val R 1 (w ⟨0, hd⟩)) * (1 / ((720 : ℝ) ^ R * 719)))
    (h_tri_up : (45 * (2 : ℝ) ^ (R - 1)) *
      ((Δ ⟨0, hd⟩ * A_val R 1 (w ⟨0, hd⟩)) * (3 / ((720 : ℝ) ^ R * 719))) ≤ (1 / 2 : ℝ) ^ R) :
    ∃ b : ℕ × ℕ × ℕ → ℤ,
      IsPadeSol R (fun v ↦ (b v : ℝ)) ∧
      (∑ v ∈ varsFinset R, |(b v : ℝ)| * varTailBound R v) <
        A_val R 1 (fun v ↦ (b v : ℝ)) * (1 / ((720 : ℝ) ^ R * 719)) ∧
      (45 * (2 : ℝ) ^ (R - 1)) *
        (A_val R 1 (fun v ↦ (b v : ℝ)) * (3 / ((720 : ℝ) ^ R * 719))) ≤ (1 / 2 : ℝ) ^ R := by
  obtain ⟨b, hb_pade, hb_vtb, hb_A_lb, hb_A_ub⟩ :=
    exists_pade_sol_of_upper_triangular R hd g_int hg w Δ hΔ γ h_tri
  have h_err_zero :
      (∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ 1 ≤ i.1), (Δ i / 2) * |A_val R 1 (w i)|) = 0 := by
    refine Finset.sum_eq_zero (fun i hi ↦ ?_)
    rw [Finset.mem_filter] at hi
    rw [hw_zero i hi.2, abs_zero, mul_zero]
  have h_A_eq : A_val R 1 (fun v ↦ (b v : ℝ)) = Δ ⟨0, hd⟩ * A_val R 1 (w ⟨0, hd⟩) := by
    linarith
  refine ⟨b, hb_pade, ?_, ?_⟩
  · rw [h_A_eq]
    exact lt_of_le_of_lt hb_vtb h_tri_dom
  · rw [h_A_eq]
    exact h_tri_up

/-- Auxiliary induction for automatic upper-triangular coordinate decomposition from separating pivots. -/
lemma exists_upper_triangular_coeffs_of_pivots_aux {d : ℕ}
    (V : (ℕ × ℕ × ℕ → ℝ) → Prop)
    (hV_sub : ∀ f g, V f → V g → V (fun v ↦ f v - g v))
    (hV_smul : ∀ (c : ℝ) f, V f → V (fun v ↦ c * f v))
    (piv : Fin d → ℕ × ℕ × ℕ)
    (w : Fin d → ℕ × ℕ × ℕ → ℝ)
    (hw_V : ∀ k, V (w k))
    (hw_zero_lt : ∀ (k j : Fin d), j < k → w k (piv j) = 0)
    (hw_diag : ∀ k : Fin d, w k (piv k) = 1)
    (g : ℕ × ℕ × ℕ → ℝ) (hg_V : V g)
    (i : Fin d) (Δ_i : ℝ)
    (hg_zero_lt : ∀ j : Fin d, j < i → g (piv j) = 0)
    (hg_diag : g (piv i) = Δ_i)
    (m : ℕ) (him : i.1 + 1 ≤ m) (hmd : m ≤ d) :
    ∃ γ : Fin d → ℝ,
      V (fun v ↦ g v - Δ_i * w i v -
        ∑ k ∈ Finset.univ.filter (fun k : Fin d ↦ i < k ∧ k.1 < m), γ k * w k v) ∧
      (∀ j : Fin d, j.1 < m →
        g (piv j) - Δ_i * w i (piv j) -
          (∑ k ∈ Finset.univ.filter (fun k : Fin d ↦ i < k ∧ k.1 < m), γ k * w k (piv j)) = 0) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le him with h_base | h_step
    · -- Base case: m + 1 = i.1 + 1, so m = i.1
      have hm_eq : m = i.1 := by omega
      subst hm_eq
      use (fun _ ↦ 0)
      have h_empty : Finset.univ.filter (fun k : Fin d ↦ i < k ∧ k.1 < i.1 + 1) = ∅ := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        change ¬ (i.1 < k.1 ∧ k.1 < i.1 + 1)
        omega
      simp only [h_empty, Finset.sum_empty, sub_zero]
      refine ⟨hV_sub g (fun v ↦ Δ_i * w i v) hg_V (hV_smul Δ_i (w i) (hw_V i)), ?_⟩
      intro j hj
      rcases eq_or_lt_of_le (by omega : j.1 ≤ i.1) with hj_eq | hj_lt
      · have hji : j = i := Fin.ext hj_eq
        subst hji
        rw [hg_diag, hw_diag j, mul_one, sub_self]
      · have hji_lt : j < i := hj_lt
        rw [hg_zero_lt j hji_lt, hw_zero_lt i j hji_lt, mul_zero, sub_self]
    · -- Inductive step from m to m + 1 (where i.1 + 1 ≤ m < d)
      obtain ⟨γ, h_rem_V, h_rem_zero⟩ := ih (by omega) (by omega)
      let km : Fin d := ⟨m, hmd⟩
      let rem : ℕ × ℕ × ℕ → ℝ := fun v ↦ g v - Δ_i * w i v -
        ∑ k ∈ Finset.univ.filter (fun k : Fin d ↦ i < k ∧ k.1 < m), γ k * w k v
      let c_m : ℝ := rem (piv km)
      use (fun k ↦ if k = km then c_m else γ k)
      have h_filt : Finset.univ.filter (fun k : Fin d ↦ i < k ∧ k.1 < m + 1) =
          insert km (Finset.univ.filter (fun k : Fin d ↦ i < k ∧ k.1 < m)) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨hik, hkm⟩
          rcases eq_or_lt_of_le (by omega : k.1 ≤ m) with h_eq | h_lt
          · left; exact Fin.ext h_eq
          · right; exact ⟨hik, h_lt⟩
        · rintro (rfl | ⟨hik, h_lt⟩)
          · exact ⟨by change i.1 < m; omega, by change m < m + 1; omega⟩
          · exact ⟨hik, by omega⟩
      have h_not_mem : km ∉ Finset.univ.filter (fun k : Fin d ↦ i < k ∧ k.1 < m) := by
        simp [km]
      have h_sum_eq : ∀ v,
          (∑ k ∈ Finset.univ.filter (fun k : Fin d ↦ i < k ∧ k.1 < m + 1),
            (if k = km then c_m else γ k) * w k v) =
          c_m * w km v +
            ∑ k ∈ Finset.univ.filter (fun k : Fin d ↦ i < k ∧ k.1 < m), γ k * w k v := by
        intro v
        rw [h_filt, Finset.sum_insert h_not_mem]
        simp only [↓reduceIte]
        congr 1
        refine Finset.sum_congr rfl (fun k hk ↦ ?_)
        rw [Finset.mem_filter] at hk
        have hne : k ≠ km := by
          intro h
          subst h
          dsimp [km] at hk
          omega
        simp [hne]
      have h_fun_eq : (fun v ↦ g v - Δ_i * w i v -
          ∑ k ∈ Finset.univ.filter (fun k : Fin d ↦ i < k ∧ k.1 < m + 1),
            (if k = km then c_m else γ k) * w k v) =
          (fun v ↦ rem v - c_m * w km v) := by
        ext v
        rw [h_sum_eq v]
        dsimp [rem]
        ring
      rw [h_fun_eq]
      refine ⟨hV_sub rem (fun v ↦ c_m * w km v) h_rem_V (hV_smul c_m (w km) (hw_V km)), ?_⟩
      intro j hj
      rw [h_sum_eq (piv j)]
      have h_sub : g (piv j) - Δ_i * w i (piv j) -
          (c_m * w km (piv j) +
            ∑ k ∈ Finset.univ.filter (fun k : Fin d ↦ i < k ∧ k.1 < m), γ k * w k (piv j)) =
          rem (piv j) - c_m * w km (piv j) := by
        dsimp [rem]
        ring
      rw [h_sub]
      rcases eq_or_lt_of_le (by omega : j.1 ≤ m) with hj_eq | hj_lt
      · have hj_km : j = km := Fin.ext hj_eq
        subst hj_km
        rw [hw_diag km, mul_one]
        dsimp [c_m]
        ring
      · have hj_lt_km : j < km := hj_lt
        dsimp [rem]
        rw [h_rem_zero j hj_lt, hw_zero_lt km j hj_lt_km, mul_zero, sub_zero]

/-- Automatic Upper-Triangular Decomposition Theorem:
If `piv : Fin d → ℕ × ℕ × ℕ` is a separating family of pivot coordinates on a linear subspace `V`,
and `w` is unit upper-triangular while `g` is upper-triangular with diagonal `Δ` on `piv`,
then `g` automatically decomposes as `g i = Δ i * w i + ∑_{k > i} γ i k * w k` everywhere. -/
theorem exists_upper_triangular_coeffs_of_pivots {d : ℕ}
    (V : (ℕ × ℕ × ℕ → ℝ) → Prop)
    (hV_sub : ∀ f g, V f → V g → V (fun v ↦ f v - g v))
    (hV_smul : ∀ (c : ℝ) f, V f → V (fun v ↦ c * f v))
    (piv : Fin d → ℕ × ℕ × ℕ)
    (h_sep : ∀ f, V f → (∀ j : Fin d, f (piv j) = 0) → ∀ v, f v = 0)
    (w : Fin d → ℕ × ℕ × ℕ → ℝ)
    (hw_V : ∀ k, V (w k))
    (hw_zero_lt : ∀ (k j : Fin d), j < k → w k (piv j) = 0)
    (hw_diag : ∀ k : Fin d, w k (piv k) = 1)
    (g : Fin d → ℕ × ℕ × ℕ → ℝ) (hg_V : ∀ i, V (g i))
    (Δ : Fin d → ℝ)
    (hg_zero_lt : ∀ (i j : Fin d), j < i → g i (piv j) = 0)
    (hg_diag : ∀ i : Fin d, g i (piv i) = Δ i) :
    ∃ γ : Fin d → Fin d → ℝ, ∀ (i : Fin d) (v : ℕ × ℕ × ℕ),
      g i v = Δ i * w i v + ∑ k ∈ Finset.univ.filter (fun k : Fin d ↦ i < k), γ i k * w k v := by
  have h_each : ∀ i : Fin d, ∃ γ_i : Fin d → ℝ, ∀ v : ℕ × ℕ × ℕ,
      g i v = Δ i * w i v + ∑ k ∈ Finset.univ.filter (fun k : Fin d ↦ i < k), γ_i k * w k v := by
    intro i
    obtain ⟨γ_i, h_rem_V, h_rem_zero⟩ :=
      exists_upper_triangular_coeffs_of_pivots_aux V hV_sub hV_smul piv w hw_V hw_zero_lt hw_diag
        (g i) (hg_V i) i (Δ i) (hg_zero_lt i) (hg_diag i) d (by omega) le_rfl
    use γ_i
    have h_filt_eq : Finset.univ.filter (fun k : Fin d ↦ i < k ∧ k.1 < d) =
        Finset.univ.filter (fun k : Fin d ↦ i < k) := by
      ext k
      simp
    rw [h_filt_eq] at h_rem_V h_rem_zero
    have h_all_zero := h_sep _ h_rem_V (fun j ↦ h_rem_zero j j.2)
    intro v
    linarith [h_all_zero v]
  choose γ hγ using h_each
  exact ⟨γ, hγ⟩

lemma A_val_sub (R r : ℕ) (b₁ b₂ : ℕ × ℕ × ℕ → ℝ) :
    A_val R r (fun v ↦ b₁ v - b₂ v) = A_val R r b₁ - A_val R r b₂ := by
  unfold A_val
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun v _ ↦ ?_)
  ring

lemma rowSum_sub (R j : ℕ) (b₁ b₂ : ℕ × ℕ × ℕ → ℝ) :
    rowSum R j (fun v ↦ b₁ v - b₂ v) = rowSum R j b₁ - rowSum R j b₂ := by
  unfold rowSum
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun v _ ↦ ?_)
  ring

lemma isPadeSol_sub (R : ℕ) {f g : ℕ × ℕ × ℕ → ℝ} (hf : IsPadeSol R f) (hg : IsPadeSol R g) :
    IsPadeSol R (fun v ↦ f v - g v) := by
  constructor
  · intro r hr
    rw [A_val_sub, A_val_sub, hf.sync r hr, hg.sync r hr]
  · intro j hj
    rw [rowSum_sub, hf.vanish j hj, hg.vanish j hj, sub_zero]

lemma isPadeSol_smul (R : ℕ) (c : ℝ) {f : ℕ × ℕ × ℕ → ℝ} (hf : IsPadeSol R f) :
    IsPadeSol R (fun v ↦ c * f v) := by
  constructor
  · intro r hr
    rw [A_val_smul, A_val_smul, hf.sync r hr]
  · intro j hj
    rw [rowSum_smul, hf.vanish j hj, mul_zero]

/-- Master Pivot-Based Upper-Triangular Rounding Theorem:
Combines `exists_upper_triangular_coeffs_of_pivots` on the hyperplane
`V = {f ∈ ker(M_R) : A_val R 1 f = slope * f (1, 0, 0)}` with
`exists_algebraic_pade_sol_of_upper_triangular_V00`. -/
theorem exists_algebraic_pade_sol_of_pivots_V00 (R : ℕ) {d : ℕ} (hd : 1 ≤ d)
    (slope : ℝ)
    (piv : Fin d → ℕ × ℕ × ℕ)
    (h_sep : ∀ f, IsPadeSol R f → A_val R 1 f = slope * f (1, 0, 0) →
      (∀ j : Fin d, f (piv j) = 0) → ∀ v, f v = 0)
    (w : Fin d → ℕ × ℕ × ℕ → ℝ)
    (hw_pade : ∀ k, IsPadeSol R (w k))
    (hw_slope : ∀ k, A_val R 1 (w k) = slope * w k (1, 0, 0))
    (hw_zero : ∀ i : Fin d, 1 ≤ i.1 → A_val R 1 (w i) = 0)
    (hw_zero_lt : ∀ (k j : Fin d), j < k → w k (piv j) = 0)
    (hw_diag : ∀ k : Fin d, w k (piv k) = 1)
    (g_int : Fin d → ℕ × ℕ × ℕ → ℤ)
    (hg_pade : ∀ i : Fin d, IsPadeSol R (fun v ↦ (g_int i v : ℝ)))
    (hg_slope : ∀ i : Fin d, A_val R 1 (fun v ↦ (g_int i v : ℝ)) = slope * (g_int i (1, 0, 0) : ℝ))
    (Δ : Fin d → ℝ) (hΔ : ∀ i, 0 < Δ i)
    (hg_zero_lt : ∀ (i j : Fin d), j < i → (g_int i (piv j) : ℝ) = 0)
    (hg_diag : ∀ i : Fin d, (g_int i (piv i) : ℝ) = Δ i)
    (h_tri_dom : (∑ i : Fin d, (if i.1 = 0 then Δ i else Δ i / 2) *
        (∑ v ∈ varsFinset R, |w i v| * varTailBound R v)) <
      (Δ ⟨0, hd⟩ * A_val R 1 (w ⟨0, hd⟩)) * (1 / ((720 : ℝ) ^ R * 719)))
    (h_tri_up : (45 * (2 : ℝ) ^ (R - 1)) *
      ((Δ ⟨0, hd⟩ * A_val R 1 (w ⟨0, hd⟩)) * (3 / ((720 : ℝ) ^ R * 719))) ≤ (1 / 2 : ℝ) ^ R) :
    ∃ b : ℕ × ℕ × ℕ → ℤ,
      IsPadeSol R (fun v ↦ (b v : ℝ)) ∧
      (∑ v ∈ varsFinset R, |(b v : ℝ)| * varTailBound R v) <
        A_val R 1 (fun v ↦ (b v : ℝ)) * (1 / ((720 : ℝ) ^ R * 719)) ∧
      (45 * (2 : ℝ) ^ (R - 1)) *
        (A_val R 1 (fun v ↦ (b v : ℝ)) * (3 / ((720 : ℝ) ^ R * 719))) ≤ (1 / 2 : ℝ) ^ R := by
  let V : (ℕ × ℕ × ℕ → ℝ) → Prop := fun f ↦ IsPadeSol R f ∧ A_val R 1 f = slope * f (1, 0, 0)
  have hV_sub : ∀ f g, V f → V g → V (fun v ↦ f v - g v) := by
    intro f g ⟨hf1, hf2⟩ ⟨hg1, hg2⟩
    refine ⟨isPadeSol_sub R hf1 hg1, ?_⟩
    rw [A_val_sub, hf2, hg2]
    ring
  have hV_smul : ∀ (c : ℝ) f, V f → V (fun v ↦ c * f v) := by
    intro c f ⟨hf1, hf2⟩
    refine ⟨isPadeSol_smul R c hf1, ?_⟩
    rw [A_val_smul, hf2]
    ring
  obtain ⟨γ, h_tri⟩ := exists_upper_triangular_coeffs_of_pivots V hV_sub hV_smul piv
    (fun f ⟨hf1, hf2⟩ h_piv ↦ h_sep f hf1 hf2 h_piv)
    w (fun k ↦ ⟨hw_pade k, hw_slope k⟩) hw_zero_lt hw_diag
    (fun i v ↦ (g_int i v : ℝ)) (fun i ↦ ⟨hg_pade i, hg_slope i⟩)
    Δ hg_zero_lt hg_diag
  exact exists_algebraic_pade_sol_of_upper_triangular_V00 R hd g_int hg_pade w hw_zero Δ hΔ γ
    h_tri h_tri_dom h_tri_up

/-- Auxiliary forward-substitution induction for solving `L * x = rhs` when `L` is lower-triangular. -/
lemma exists_lower_triangular_sol_aux {n : ℕ}
    (L : Fin n → Fin n → ℝ)
    (hL_zero : ∀ (i j : Fin n), i < j → L i j = 0)
    (hL_diag : ∀ i : Fin n, L i i ≠ 0)
    (rhs : Fin n → ℝ)
    (m : ℕ) (hmn : m ≤ n) :
    ∃ x : Fin n → ℝ,
      (∀ j : Fin n, m ≤ j.1 → x j = 0) ∧
      (∀ i : Fin n, i.1 < m → (∑ j : Fin n, L i j * x j) = rhs i) := by
  induction m with
  | zero =>
    use (fun _ ↦ 0)
    refine ⟨fun _ _ ↦ rfl, fun i hi ↦ by omega⟩
  | succ m ih =>
    obtain ⟨x, hx_zero, hx_eq⟩ := ih (by omega)
    let im : Fin n := ⟨m, hmn⟩
    let prev_sum : ℝ := ∑ j : Fin n, L im j * x j
    let xm : ℝ := (rhs im - prev_sum) / L im im
    use (fun j ↦ if j = im then xm else x j)
    refine ⟨?_, ?_⟩
    · intro j hj
      have hne : j ≠ im := by
        intro h
        subst h
        dsimp [im] at hj
        omega
      simp [hne, hx_zero j (by omega)]
    · intro i hi
      have h_split : (∑ j : Fin n, L i j * (if j = im then xm else x j)) =
          (∑ j : Fin n, L i j * x j) + L i im * xm := by
        have h_xm_old : x im = 0 := hx_zero im le_rfl
        have h_congr : ∀ j : Fin n,
            L i j * (if j = im then xm else x j) =
              L i j * x j + (if j = im then L i im * xm else 0) := by
          intro j
          split_ifs with h
          · subst h
            rw [h_xm_old, mul_zero, zero_add]
          · ring
        simp_rw [h_congr]
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ im]
        simp
      rw [h_split]
      rcases eq_or_lt_of_le (by omega : i.1 ≤ m) with hi_eq | hi_lt
      · have hi_im : i = im := Fin.ext hi_eq
        subst hi_im
        dsimp [xm, prev_sum]
        have h_nz : L im im ≠ 0 := hL_diag im
        field_simp [h_nz]
        ring
      · have hi_lt_im : i < im := hi_lt
        rw [hx_eq i hi_lt, hL_zero i im hi_lt_im, zero_mul, add_zero]

/-- Any square lower-triangular matrix `L` with non-zero diagonal has a solution `x` to `L * x = rhs`. -/
theorem exists_lower_triangular_sol {n : ℕ}
    (L : Fin n → Fin n → ℝ)
    (hL_zero : ∀ (i j : Fin n), i < j → L i j = 0)
    (hL_diag : ∀ i : Fin n, L i i ≠ 0)
    (rhs : Fin n → ℝ) :
    ∃ x : Fin n → ℝ, ∀ i : Fin n, (∑ j : Fin n, L i j * x j) = rhs i := by
  obtain ⟨x, _, hx_eq⟩ := exists_lower_triangular_sol_aux L hL_zero hL_diag rhs n le_rfl
  exact ⟨x, fun i ↦ hx_eq i i.2⟩

/-- Any vector `x` in the kernel of a square lower-triangular matrix `L` with non-zero diagonal is zero. -/
lemma lower_triangular_eq_zero_of_mul_eq_zero_aux {n : ℕ}
    (L : Fin n → Fin n → ℝ)
    (hL_zero : ∀ (i j : Fin n), i < j → L i j = 0)
    (hL_diag : ∀ i : Fin n, L i i ≠ 0)
    (x : Fin n → ℝ)
    (hx : ∀ i : Fin n, (∑ j : Fin n, L i j * x j) = 0)
    (m : ℕ) :
    ∀ j : Fin n, j.1 < m → x j = 0 := by
  induction m with
  | zero => intro j hj; omega
  | succ m ih =>
    intro i hi
    rcases eq_or_lt_of_le (by omega : i.1 ≤ m) with hi_eq | hi_lt
    · have h_sum := hx i
      have h_eq_diag : (∑ j : Fin n, L i j * x j) = L i i * x i := by
        rw [Finset.sum_eq_single i]
        · intro j _ hne
          rcases lt_trichotomy j.1 i.1 with hj_lt | hj_eq | hj_gt
          · rw [ih j (by omega), mul_zero]
          · exact False.elim (hne (Fin.ext hj_eq))
          · have hi_lt_j : i < j := hj_gt
            rw [hL_zero i j hi_lt_j, zero_mul]
        · simp
      rw [h_eq_diag] at h_sum
      exact (mul_eq_zero.mp h_sum).resolve_left (hL_diag i)
    · exact ih i hi_lt

theorem lower_triangular_eq_zero_of_mul_eq_zero {n : ℕ}
    (L : Fin n → Fin n → ℝ)
    (hL_zero : ∀ (i j : Fin n), i < j → L i j = 0)
    (hL_diag : ∀ i : Fin n, L i i ≠ 0)
    (x : Fin n → ℝ)
    (hx : ∀ i : Fin n, (∑ j : Fin n, L i j * x j) = 0) :
    ∀ j : Fin n, x j = 0 :=
  fun j ↦ lower_triangular_eq_zero_of_mul_eq_zero_aux L hL_zero hL_diag x hx n j j.2

lemma rowCoeff_block1_eq_zero_of_lt (R j t : ℕ) (hjt : j < t + 1) :
    rowCoeff R j (1, 0, t) = 0 := by
  unfold rowCoeff
  refine Finset.sum_eq_zero (fun k hk ↦ ?_)
  rw [Finset.mem_filter] at hk
  have h_idx : rowIdx (1, 0, t) k = t + k + 1 := rfl
  omega

lemma rowCoeff_block1_diag_pos {R t : ℕ} (ht : t < 4 * R) :
    0 < rowCoeff R (t + 1) (1, 0, t) := by
  unfold rowCoeff
  have h_filt : (Finset.range (cutoffK R (1, 0, t))).filter
      (fun k ↦ rowIdx (1, 0, t) k = t + 1) = {0} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    have h_idx : rowIdx (1, 0, t) k = t + k + 1 := rfl
    have h_cut : cutoffK R (1, 0, t) = 4 * R - t := rfl
    rw [h_idx, h_cut]
    omega
  rw [h_filt, Finset.sum_singleton]
  unfold padeTerm
  positivity

lemma rowCoeff_block1_top_eq_zero (R j : ℕ) :
    rowCoeff R j (1, 0, 4 * R) = 0 := by
  unfold rowCoeff
  have h_cut : cutoffK R (1, 0, 4 * R) = 0 := by
    simp [cutoffK, sMax]
  rw [h_cut]
  simp

lemma rowCoeff_block_ge2_eq_zero_of_lt (R j r m t : ℕ) (hr : 2 ≤ r)
    (hjt : j < m + r * (t + 1) - 1) :
    rowCoeff R j (r, m, t) = 0 := by
  unfold rowCoeff
  refine Finset.sum_eq_zero (fun k hk ↦ ?_)
  rw [Finset.mem_filter] at hk
  have hr1 : r ≠ 1 := by omega
  have h_idx : rowIdx (r, m, t) k = m + r * (t + k + 1) - 1 := by
    simp [rowIdx, rowOf, hr1]
  have h_le : m + r * (t + 1) ≤ m + r * (t + k + 1) := by
    have : t + 1 ≤ t + k + 1 := by omega
    exact Nat.add_le_add_left (Nat.mul_le_mul_left r this) m
  omega

lemma rowCoeff_block_ge2_diag_pos {R r m t : ℕ} (hr : 2 ≤ r) (ht : t < sMax R r m) :
    0 < rowCoeff R (m + r * (t + 1) - 1) (r, m, t) := by
  unfold rowCoeff
  have hr1 : r ≠ 1 := by omega
  have h_filt : (Finset.range (cutoffK R (r, m, t))).filter
      (fun k ↦ rowIdx (r, m, t) k = m + r * (t + 1) - 1) = {0} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    have h_idx : rowIdx (r, m, t) k = m + r * (t + k + 1) - 1 := by
      simp [rowIdx, rowOf, hr1]
    have h_cut : cutoffK R (r, m, t) = sMax R r m - t := rfl
    rw [h_idx, h_cut]
    constructor
    · rintro ⟨_, h_eq⟩
      by_contra hk0
      have h_ge : r * (t + 1) + 2 ≤ r * (t + k + 1) := by
        calc r * (t + 1) + 2 ≤ r * (t + 1) + r * k := by
              have : 2 ≤ r * k := by
                calc 2 = 2 * 1 := by ring
                  _ ≤ r * k := Nat.mul_le_mul hr (by omega)
              omega
          _ = r * (t + k + 1) := by ring
      omega
    · rintro rfl
      exact ⟨by omega, by ring⟩
  rw [h_filt, Finset.sum_singleton]
  unfold padeTerm
  positivity

lemma rowCoeff_R23_eq_zero {R : ℕ} (hR : 4 ≤ R) (j : ℕ) :
    rowCoeff R j (R, 2, 3) = 0 := by
  unfold rowCoeff
  have hR1 : R ≠ 1 := by omega
  have h_sMax : sMax R R 2 = 3 := by
    unfold sMax
    rw [if_neg hR1]
    have h_lt : (4 * R + 1 - 2) / R < 4 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
    have h_ge : 3 ≤ (4 * R + 1 - 2) / R := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    omega
  have h_cut : cutoffK R (R, 2, 3) = 0 := by
    unfold cutoffK
    dsimp
    rw [h_sMax]
  rw [h_cut]
  simp

/-- The `(4R - 1) × (4R - 1)` lower-triangular Block-1 Padé matrix `M_low R`. -/
noncomputable def M_low (R : ℕ) (i k : Fin (4 * R - 1)) : ℝ :=
  rowCoeff R (i.1 + 2) (1, 0, k.1 + 1)

lemma M_low_zero_of_lt (R : ℕ) (i k : Fin (4 * R - 1)) (hik : i < k) :
    M_low R i k = 0 := by
  unfold M_low
  exact rowCoeff_block1_eq_zero_of_lt R (i.1 + 2) (k.1 + 1) (by change i.1 < k.1 at hik; omega)

lemma M_low_diag_ne_zero (R : ℕ) (i : Fin (4 * R - 1)) :
    M_low R i i ≠ 0 := by
  unfold M_low
  have h_eq : i.1 + 2 = (i.1 + 1) + 1 := by omega
  rw [h_eq]
  exact ne_of_gt (rowCoeff_block1_diag_pos (by omega : i.1 + 1 < 4 * R))

lemma blockVars_one_eq (R : ℕ) :
    blockVars R 1 = (Finset.Icc 0 (4 * R)).image (fun t ↦ (1, 0, t)) := by
  ext v
  rw [mem_blockVars]
  simp only [tMin, tMax, ↓reduceIte, Finset.mem_image, Finset.mem_Icc]
  rcases v with ⟨r, m, t⟩
  dsimp
  constructor
  · rintro ⟨rfl, hm, ht1, ht2⟩
    have hm0 : m = 0 := by omega
    subst hm0
    exact ⟨t, ⟨ht1, ht2⟩, rfl⟩
  · rintro ⟨t', ⟨ht1, ht2⟩, h_eq⟩
    injection h_eq with hr h_eq2
    injection h_eq2 with hm ht
    subst hr hm ht
    exact ⟨rfl, by omega, ht1, ht2⟩

lemma A_val_one_eq (R : ℕ) (b : ℕ × ℕ × ℕ → ℝ) :
    A_val R 1 b = ∑ t ∈ Finset.Icc 0 (4 * R), b (1, 0, t) / (t.factorial : ℝ) := by
  unfold A_val
  rw [blockVars_one_eq, Finset.sum_image]
  · refine Finset.sum_congr rfl (fun t _ ↦ ?_)
    simp
  · intro t₁ _ t₂ _ h
    injection h with _ h2
    injection h2

lemma sum_Icc_block1_split {R : ℕ} (hR : 1 ≤ R) (f : ℕ → ℝ) :
    (∑ t ∈ Finset.Icc 0 (4 * R), f t) =
      f 0 + (∑ k : Fin (4 * R - 1), f (k.1 + 1)) + f (4 * R) := by
  have h_split1 : Finset.Icc 0 (4 * R) = insert 0 (Finset.Icc 1 (4 * R)) := by
    ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have h_split2 : Finset.Icc 1 (4 * R) = insert (4 * R) (Finset.Icc 1 (4 * R - 1)) := by
    ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [h_split1, Finset.sum_insert (by simp), h_split2, Finset.sum_insert (by simp; omega)]
  have h_bij : (∑ t ∈ Finset.Icc 1 (4 * R - 1), f t) = ∑ k : Fin (4 * R - 1), f (k.1 + 1) := by
    refine Finset.sum_bij (fun t ht ↦ ⟨t - 1, by rw [Finset.mem_Icc] at ht; omega⟩) ?_ ?_ ?_ ?_
    · intro t _; simp
    · intro t₁ ht₁ t₂ ht₂ h
      rw [Finset.mem_Icc] at ht₁ ht₂
      have : t₁ - 1 = t₂ - 1 := congrArg Fin.val h
      omega
    · intro k _
      refine ⟨k.1 + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      ext; simp
    · intro t ht
      rw [Finset.mem_Icc] at ht
      congr 1
      change t = (t - 1) + 1
      omega
  rw [h_bij]
  ring

lemma mem_blockVars_r01 {R r : ℕ} (hr : r ∈ Finset.Icc 2 R) :
    (r, 0, 1) ∈ blockVars R r := by
  rw [Finset.mem_Icc] at hr
  rw [mem_blockVars]
  dsimp
  have hr1 : r ≠ 1 := by omega
  refine ⟨rfl, by omega, ?_, ?_⟩
  · simp [tMin, hr1]
  · unfold tMax
    rw [if_neg hr1]
    split_ifs with hR_eq
    · omega
    · exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)

/-- Given any `(p₀, q₀) ∈ ℝ²`, the lower-triangular Block-1 matrix `M_low R` yields an explicit
Padé solution `b ∈ ker(M_R)` supported on `Block 1 ∪ {(r, 0, 1) : 2 ≤ r ≤ R}` with
`b (1, 0, 0) = p₀` and `A_val R 1 b = q₀`. -/
theorem exists_block1_pade_sol {R : ℕ} (hR : 4 ≤ R) (p₀ q₀ : ℝ) :
    ∃ x : Fin (4 * R - 1) → ℝ,
      (∀ i : Fin (4 * R - 1),
        (∑ k : Fin (4 * R - 1), M_low R i k * x k) =
          -p₀ * rowCoeff R (i.1 + 2) (1, 0, 0) -
            q₀ * ∑ r ∈ Finset.Icc 2 R, rowCoeff R (i.1 + 2) (r, 0, 1)) ∧
      let b : ℕ × ℕ × ℕ → ℝ := fun v ↦
        if v = (1, 0, 0) then p₀
        else if h : v.1 = 1 ∧ v.2.1 = 0 ∧ 1 ≤ v.2.2 ∧ v.2.2 ≤ 4 * R - 1 then
          x ⟨v.2.2 - 1, by omega⟩
        else if v = (1, 0, 4 * R) then
          ((4 * R).factorial : ℝ) *
            (q₀ - p₀ - ∑ k : Fin (4 * R - 1), x k / ((k.1 + 1).factorial : ℝ))
        else if 2 ≤ v.1 ∧ v.1 ≤ R ∧ v.2.1 = 0 ∧ v.2.2 = 1 then q₀
        else 0
      IsPadeSol R b ∧ b (1, 0, 0) = p₀ ∧ A_val R 1 b = q₀ := by
  let rhs : Fin (4 * R - 1) → ℝ := fun i ↦
    -p₀ * rowCoeff R (i.1 + 2) (1, 0, 0) -
      q₀ * ∑ r ∈ Finset.Icc 2 R, rowCoeff R (i.1 + 2) (r, 0, 1)
  obtain ⟨x, hx⟩ := exists_lower_triangular_sol (M_low R) (M_low_zero_of_lt R) (M_low_diag_ne_zero R) rhs
  use x
  refine ⟨hx, ?_⟩
  intro b
  have hb_0 : b (1, 0, 0) = p₀ := by simp [b]
  have hb_mid : ∀ k : Fin (4 * R - 1), b (1, 0, k.1 + 1) = x k := by
    intro k
    have h_cond : (1 : ℕ) = 1 ∧ (0 : ℕ) = 0 ∧ 1 ≤ k.1 + 1 ∧ k.1 + 1 ≤ 4 * R - 1 :=
      ⟨rfl, rfl, by omega, by omega⟩
    dsimp [b]
    rw [if_pos h_cond]
  have hb_top : b (1, 0, 4 * R) =
      ((4 * R).factorial : ℝ) *
        (q₀ - p₀ - ∑ k : Fin (4 * R - 1), x k / ((k.1 + 1).factorial : ℝ)) := by
    have hne0 : ((1 : ℕ), (0 : ℕ), 4 * R) ≠ (1, 0, 0) := by
      intro h; injection h with _ h2; injection h2 with _ h3; omega
    have h_not_mid : ¬ ((1 : ℕ) = 1 ∧ (0 : ℕ) = 0 ∧ 1 ≤ 4 * R ∧ 4 * R ≤ 4 * R - 1) := by omega
    change (if ((1 : ℕ), (0 : ℕ), 4 * R) = (1, 0, 0) then p₀
      else if h : (1 : ℕ) = 1 ∧ (0 : ℕ) = 0 ∧ 1 ≤ 4 * R ∧ 4 * R ≤ 4 * R - 1 then
        x ⟨4 * R - 1, by omega⟩
      else if ((1 : ℕ), (0 : ℕ), 4 * R) = (1, 0, 4 * R) then
        ((4 * R).factorial : ℝ) *
          (q₀ - p₀ - ∑ k : Fin (4 * R - 1), x k / ((k.1 + 1).factorial : ℝ))
      else if 2 ≤ (1 : ℕ) ∧ (1 : ℕ) ≤ R ∧ (0 : ℕ) = 0 ∧ 4 * R = 1 then q₀
      else 0) = _
    rw [if_neg hne0, dif_neg h_not_mid, if_pos rfl]
  have hb_r : ∀ r ∈ Finset.Icc 2 R, ∀ v ∈ blockVars R r,
      b v = if v = (r, 0, 1) then q₀ else 0 := by
    intro r hr v hv
    rw [Finset.mem_Icc] at hr
    rw [mem_blockVars] at hv
    rcases v with ⟨vr, vm, vt⟩
    rcases hv with ⟨rfl, hvm, hvt1, hvt2⟩
    dsimp at hvm hvt1 hvt2
    have hne0 : (vr, vm, vt) ≠ (1, 0, 0) := by
      intro h; injection h with h1 _; omega
    have h_not_mid : ¬ (vr = 1 ∧ vm = 0 ∧ 1 ≤ vt ∧ vt ≤ 4 * R - 1) := by omega
    have hne_top : (vr, vm, vt) ≠ (1, 0, 4 * R) := by
      intro h; injection h with h1 _; omega
    change (if (vr, vm, vt) = (1, 0, 0) then p₀
      else if h : vr = 1 ∧ vm = 0 ∧ 1 ≤ vt ∧ vt ≤ 4 * R - 1 then
        x ⟨vt - 1, by omega⟩
      else if (vr, vm, vt) = (1, 0, 4 * R) then
        ((4 * R).factorial : ℝ) *
          (q₀ - p₀ - ∑ k : Fin (4 * R - 1), x k / ((k.1 + 1).factorial : ℝ))
      else if 2 ≤ vr ∧ vr ≤ R ∧ vm = 0 ∧ vt = 1 then q₀
      else 0) = _
    rw [if_neg hne0, dif_neg h_not_mid, if_neg hne_top]
    have h_iff : (2 ≤ vr ∧ vr ≤ R ∧ vm = 0 ∧ vt = 1) ↔ (vr, vm, vt) = (vr, 0, 1) := by
      simp [hr.1, hr.2]
    by_cases h_eq : (vr, vm, vt) = (vr, 0, 1)
    · rw [if_pos h_eq, if_pos (h_iff.mpr h_eq)]
    · rw [if_neg h_eq, if_neg (mt h_iff.mp h_eq)]
  have hA1 : A_val R 1 b = q₀ := by
    rw [A_val_one_eq, sum_Icc_block1_split (by omega : 1 ≤ R)]
    rw [hb_0, Nat.factorial_zero, Nat.cast_one, div_one]
    have h_sum_mid : (∑ k : Fin (4 * R - 1), b (1, 0, k.1 + 1) / ((k.1 + 1).factorial : ℝ)) =
        ∑ k : Fin (4 * R - 1), x k / ((k.1 + 1).factorial : ℝ) := by
      refine Finset.sum_congr rfl (fun k _ ↦ ?_)
      rw [hb_mid k]
    rw [h_sum_mid, hb_top]
    have h_nz : ((4 * R).factorial : ℝ) ≠ 0 := by positivity
    rw [mul_div_cancel_left₀ _ h_nz]
    ring
  have hAr : ∀ r ∈ Finset.Icc 2 R, A_val R r b = q₀ := by
    intro r hr
    unfold A_val
    have h_congr : ∑ v ∈ blockVars R r, b v / ((v.2.2.factorial : ℝ) ^ v.1) =
        ∑ v ∈ blockVars R r, if v = (r, 0, 1) then q₀ else 0 := by
      refine Finset.sum_congr rfl (fun v hv ↦ ?_)
      rw [hb_r r hr v hv]
      split_ifs with h
      · subst h; simp
      · simp
    rw [h_congr, Finset.sum_ite_eq' (blockVars R r) (r, 0, 1), if_pos (mem_blockVars_r01 hr)]
  refine ⟨⟨fun r hr ↦ by rw [hAr r hr, hA1], ?_⟩, hb_0, hA1⟩
  intro j hj
  rw [Finset.mem_Icc] at hj
  let i : Fin (4 * R - 1) := ⟨j - 2, by omega⟩
  have hj_eq : j = i.1 + 2 := by dsimp [i]; omega
  rw [hj_eq]
  unfold rowSum varsFinset
  rw [Finset.sum_biUnion (disjoint_blockVars R)]
  have h_Icc_split : Finset.Icc 1 R = insert 1 (Finset.Icc 2 R) := by
    ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [h_Icc_split, Finset.sum_insert (by simp)]
  have h_b1_sum : (∑ v ∈ blockVars R 1, b v * rowCoeff R (i.1 + 2) v) =
      p₀ * rowCoeff R (i.1 + 2) (1, 0, 0) +
        ∑ k : Fin (4 * R - 1), M_low R i k * x k := by
    rw [blockVars_one_eq, Finset.sum_image]
    · rw [sum_Icc_block1_split (by omega : 1 ≤ R)]
      rw [hb_0, rowCoeff_block1_top_eq_zero, mul_zero, add_zero]
      congr 1
      refine Finset.sum_congr rfl (fun k _ ↦ ?_)
      rw [hb_mid k]
      unfold M_low
      ring
    · intro t₁ _ t₂ _ h
      injection h with _ h2; injection h2
  have h_br_sum : (∑ r ∈ Finset.Icc 2 R, ∑ v ∈ blockVars R r, b v * rowCoeff R (i.1 + 2) v) =
      q₀ * ∑ r ∈ Finset.Icc 2 R, rowCoeff R (i.1 + 2) (r, 0, 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun r hr ↦ ?_)
    have h_congr : ∑ v ∈ blockVars R r, b v * rowCoeff R (i.1 + 2) v =
        ∑ v ∈ blockVars R r, if v = (r, 0, 1) then q₀ * rowCoeff R (i.1 + 2) (r, 0, 1) else 0 := by
      refine Finset.sum_congr rfl (fun v hv ↦ ?_)
      rw [hb_r r hr v hv]
      split_ifs with h
      · subst h; rfl
      · ring
    rw [h_congr, Finset.sum_ite_eq' (blockVars R r) (r, 0, 1), if_pos (mem_blockVars_r01 hr)]
  rw [h_b1_sum, h_br_sum, hx i]
  dsimp [rhs]
  ring

/-- Explicit closed-form row pivot variable `rowPiv R j` born at Padé row `j ∈ [2, 4R]`. -/
def rowPiv (R j : ℕ) : ℕ × ℕ × ℕ :=
  if j = 2 then (1, 0, 1)
  else if j ≤ 2 * R - 2 then ((j + 1) / 2, (j + 1) % 2, 1)
  else (R, (j + 1) % R, (j + 1) / R - 1)

lemma rowCoeff_rowPiv_eq_zero_of_lt {R i j : ℕ} (hR : 4 ≤ R) (hi : 2 ≤ i) (hij : i < j) :
    rowCoeff R i (rowPiv R j) = 0 := by
  unfold rowPiv
  have hj2 : j ≠ 2 := by omega
  rw [if_neg hj2]
  split_ifs with hj_mid
  · apply rowCoeff_block_ge2_eq_zero_of_lt R i ((j + 1) / 2) ((j + 1) % 2) 1 (by omega)
    have h_div : (j + 1) % 2 + 2 * ((j + 1) / 2) = j + 1 := Nat.mod_add_div (j + 1) 2
    omega
  · apply rowCoeff_block_ge2_eq_zero_of_lt R i R ((j + 1) % R) ((j + 1) / R - 1) (by omega)
    have h_ge2 : 2 ≤ (j + 1) / R := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have h_sub : (j + 1) / R - 1 + 1 = (j + 1) / R := by omega
    have h_div : (j + 1) % R + R * ((j + 1) / R) = j + 1 := Nat.mod_add_div (j + 1) R
    rw [h_sub, h_div]
    omega

lemma rowCoeff_rowPiv_diag_pos {R j : ℕ} (hR : 4 ≤ R) (hj1 : 2 ≤ j) (hj2 : j ≤ 4 * R) :
    0 < rowCoeff R j (rowPiv R j) := by
  unfold rowPiv
  split_ifs with h2 hj_mid
  · subst h2
    exact rowCoeff_block1_diag_pos (by omega : 1 < 4 * R)
  · have h_div : (j + 1) % 2 + 2 * ((j + 1) / 2) = j + 1 := Nat.mod_add_div (j + 1) 2
    have hj_eq : j = (j + 1) % 2 + ((j + 1) / 2) * (1 + 1) - 1 := by omega
    have h_pos : 0 < rowCoeff R ((j + 1) % 2 + ((j + 1) / 2) * (1 + 1) - 1)
        ((j + 1) / 2, (j + 1) % 2, 1) := by
      apply rowCoeff_block_ge2_diag_pos (by omega : 2 ≤ (j + 1) / 2)
      unfold sMax
      have hr1 : (j + 1) / 2 ≠ 1 := by omega
      rw [if_neg hr1]
      exact (Nat.lt_div_iff_mul_lt (by omega)).mpr (by omega)
    rwa [← hj_eq] at h_pos
  · have h_ge2 : 2 ≤ (j + 1) / R := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have h_sub : (j + 1) / R - 1 + 1 = (j + 1) / R := by omega
    have h_div : (j + 1) % R + R * ((j + 1) / R) = j + 1 := Nat.mod_add_div (j + 1) R
    have hj_eq : j = (j + 1) % R + R * ((j + 1) / R - 1 + 1) - 1 := by
      rw [h_sub, h_div]; omega
    have h_pos : 0 < rowCoeff R ((j + 1) % R + R * ((j + 1) / R - 1 + 1) - 1)
        (R, (j + 1) % R, (j + 1) / R - 1) := by
      apply rowCoeff_block_ge2_diag_pos (by omega : 2 ≤ R)
      unfold sMax
      have hR1 : R ≠ 1 := by omega
      rw [if_neg hR1]
      have h_le : (j + 1) / R ≤ (4 * R + 1 - (j + 1) % R) / R := by
        have h_mul : (j + 1) / R * R ≤ 4 * R + 1 - (j + 1) % R := by
          rw [Nat.mul_comm]
          omega
        exact (Nat.le_div_iff_mul_le (by omega)).mpr h_mul
      omega
    rwa [← hj_eq] at h_pos

/-- Standard unit basis vector at coordinate `v₀ : ℕ × ℕ × ℕ`. -/
def stdBasis (v₀ : ℕ × ℕ × ℕ) (v : ℕ × ℕ × ℕ) : ℝ :=
  if v = v₀ then 1 else 0

lemma rowSum_stdBasis (R j : ℕ) {v₀ : ℕ × ℕ × ℕ} (hv₀ : v₀ ∈ varsFinset R) :
    rowSum R j (stdBasis v₀) = rowCoeff R j v₀ := by
  unfold rowSum stdBasis
  have h_congr : ∑ v ∈ varsFinset R, (if v = v₀ then (1 : ℝ) else 0) * rowCoeff R j v =
      ∑ v ∈ varsFinset R, if v = v₀ then rowCoeff R j v₀ else 0 := by
    refine Finset.sum_congr rfl (fun v _ ↦ ?_)
    split_ifs with h
    · subst h; ring
    · ring
  rw [h_congr, Finset.sum_ite_eq' (varsFinset R) v₀, if_pos hv₀]

lemma A_val_stdBasis (R r : ℕ) {v₀ : ℕ × ℕ × ℕ} (hv₀ : v₀ ∈ varsFinset R) :
    A_val R r (stdBasis v₀) =
      if v₀.1 = r then 1 / ((v₀.2.2.factorial : ℝ) ^ r) else 0 := by
  unfold A_val stdBasis
  have h_congr : ∑ v ∈ blockVars R r, (if v = v₀ then (1 : ℝ) else 0) / ((v.2.2.factorial : ℝ) ^ v.1) =
      ∑ v ∈ blockVars R r, if v = v₀ then 1 / ((v₀.2.2.factorial : ℝ) ^ v₀.1) else 0 := by
    refine Finset.sum_congr rfl (fun v _ ↦ ?_)
    split_ifs with h
    · subst h; rfl
    · simp
  rw [h_congr, Finset.sum_ite_eq' (blockVars R r) v₀]
  rw [mem_varsFinset] at hv₀
  by_cases h_mem : v₀ ∈ blockVars R r <;> by_cases hr_eq : v₀.1 = r
  · rw [if_pos h_mem, if_pos hr_eq, hr_eq]
  · rw [mem_blockVars] at h_mem
    exact False.elim (hr_eq h_mem.1)
  · subst hr_eq
    rw [mem_blockVars] at h_mem
    exact False.elim (h_mem ⟨rfl, hv₀.2.2.1, hv₀.2.2.2.1, hv₀.2.2.2.2⟩)
  · rw [if_neg h_mem, if_neg hr_eq]

/-- Sync-balanced pivot vector `tilde_e R j` for Padé row `j ∈ [3, 4R]`.
Pairs `rowPiv R j` with `(2, 0, 2)` (for `r = 2`), `(r, 2, 1)` (for `3 ≤ r < R`),
or `(R, 2, 3)` (for `r = R`) so that `A_val R r (syncRowPivVec R j) = 0` for all `1 ≤ r ≤ R`
while preserving the lower-triangular Padé row structure for `i ≤ j`. -/
def syncRowPivVec (R j : ℕ) (v : ℕ × ℕ × ℕ) : ℝ :=
  if j ≤ 4 then
    stdBasis (rowPiv R j) v - 4 * stdBasis (2, 0, 2) v
  else if j ≤ 2 * R - 2 then
    stdBasis (rowPiv R j) v - stdBasis ((j + 1) / 2, 2, 1) v
  else
    stdBasis (rowPiv R j) v -
      (((6 / ((j + 1) / R - 1).factorial : ℕ) ^ R : ℕ) : ℝ) * stdBasis (R, 2, 3) v

lemma mem_varsFinset_202 {R : ℕ} (hR : 4 ≤ R) : (2, 0, 2) ∈ varsFinset R := by
  rw [mem_varsFinset]
  dsimp
  refine ⟨by omega, by omega, by omega, ?_, ?_⟩
  · simp [tMin]
  · unfold tMax
    rw [if_neg (by omega), if_neg (by omega)]
    omega

lemma mem_varsFinset_r21 {R r : ℕ} (hr1 : 3 ≤ r) (hr2 : r ≤ R - 1) :
    (r, 2, 1) ∈ varsFinset R := by
  rw [mem_varsFinset]
  dsimp
  refine ⟨by omega, by omega, by omega, ?_, ?_⟩
  · unfold tMin; rw [if_neg (by omega)]
  · unfold tMax
    rw [if_neg (by omega), if_neg (by omega)]
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)

lemma mem_varsFinset_R23 {R : ℕ} (hR : 4 ≤ R) : (R, 2, 3) ∈ varsFinset R := by
  rw [mem_varsFinset]
  dsimp
  refine ⟨by omega, le_rfl, by omega, ?_, ?_⟩
  · unfold tMin; rw [if_neg (by omega)]; omega
  · unfold tMax; rw [if_neg (by omega), if_pos rfl]

lemma mem_varsFinset_rowPiv {R j : ℕ} (hR : 4 ≤ R) (hj1 : 2 ≤ j) (hj2 : j ≤ 4 * R) :
    rowPiv R j ∈ varsFinset R := by
  unfold rowPiv
  split_ifs with h2 hj_mid
  · rw [mem_varsFinset]
    dsimp
    refine ⟨le_rfl, by omega, by omega, ?_, ?_⟩
    · simp [tMin]
    · simp [tMax]; omega
  · rw [mem_varsFinset]
    dsimp
    have hr_ge : 2 ≤ (j + 1) / 2 := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have hr_le : (j + 1) / 2 ≤ R - 1 := (Nat.div_le_iff_le_mul_add_pred (by omega)).mpr (by omega)
    refine ⟨by omega, by omega, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hr_ge, ?_, ?_⟩
    · unfold tMin; rw [if_neg (by omega)]
    · unfold tMax
      rw [if_neg (by omega), if_neg (by omega)]
      exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  · rw [mem_varsFinset]
    dsimp
    have h_ge2 : 2 ≤ (j + 1) / R := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have h_le4 : (j + 1) / R ≤ 4 := (Nat.div_le_iff_le_mul_add_pred (by omega)).mpr (by omega)
    refine ⟨by omega, le_rfl, Nat.mod_lt _ (by omega), ?_, ?_⟩
    · unfold tMin; rw [if_neg (by omega)]; omega
    · unfold tMax; rw [if_neg (by omega), if_pos rfl]; omega

lemma rowSum_syncRowPivVec_eq_of_le {R i j : ℕ} (hR : 4 ≤ R)
    (hj1 : 3 ≤ j) (hj2 : j ≤ 4 * R) (hij : i ≤ j) :
    rowSum R i (syncRowPivVec R j) = rowCoeff R i (rowPiv R j) := by
  unfold syncRowPivVec
  have h_piv := mem_varsFinset_rowPiv hR (by omega) hj2
  split_ifs with hj4 hj_mid
  · rw [rowSum_sub, rowSum_smul, rowSum_stdBasis R i h_piv,
      rowSum_stdBasis R i (mem_varsFinset_202 hR)]
    have h_zero : rowCoeff R i (2, 0, 2) = 0 :=
      rowCoeff_block_ge2_eq_zero_of_lt R i 2 0 2 (by omega) (by omega)
    rw [h_zero, mul_zero, sub_zero]
  · have hr1 : 3 ≤ (j + 1) / 2 := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have hr2 : (j + 1) / 2 ≤ R - 1 := (Nat.div_le_iff_le_mul_add_pred (by omega)).mpr (by omega)
    rw [rowSum_sub, rowSum_stdBasis R i h_piv,
      rowSum_stdBasis R i (mem_varsFinset_r21 hr1 hr2)]
    have h_div : (j + 1) % 2 + 2 * ((j + 1) / 2) = j + 1 := Nat.mod_add_div (j + 1) 2
    have h_zero : rowCoeff R i ((j + 1) / 2, 2, 1) = 0 :=
      rowCoeff_block_ge2_eq_zero_of_lt R i ((j + 1) / 2) 2 1 (by omega) (by omega)
    rw [h_zero, sub_zero]
  · rw [rowSum_sub, rowSum_smul, rowSum_stdBasis R i h_piv,
      rowSum_stdBasis R i (mem_varsFinset_R23 hR)]
    rw [rowCoeff_R23_eq_zero hR i, mul_zero, sub_zero]

lemma A_val_syncRowPivVec_eq_zero {R r j : ℕ} (hR : 4 ≤ R)
    (hj1 : 3 ≤ j) (hj2 : j ≤ 4 * R) :
    A_val R r (syncRowPivVec R j) = 0 := by
  unfold syncRowPivVec
  have h_piv := mem_varsFinset_rowPiv hR (by omega) hj2
  split_ifs with hj4 hj_mid
  · rw [A_val_sub, A_val_smul, A_val_stdBasis R r h_piv,
      A_val_stdBasis R r (mem_varsFinset_202 hR)]
    have h_rp : rowPiv R j = (2, (j + 1) % 2, 1) := by
      unfold rowPiv
      rw [if_neg (by omega), if_pos (by omega)]
      have h_div : (j + 1) / 2 = 2 := by omega
      rw [h_div]
    rw [h_rp]
    dsimp
    split_ifs with hr2
    · subst hr2; norm_num
    · ring
  · have hr1 : 3 ≤ (j + 1) / 2 := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have hr2 : (j + 1) / 2 ≤ R - 1 := (Nat.div_le_iff_le_mul_add_pred (by omega)).mpr (by omega)
    rw [A_val_sub, A_val_stdBasis R r h_piv,
      A_val_stdBasis R r (mem_varsFinset_r21 hr1 hr2)]
    have h_rp : rowPiv R j = ((j + 1) / 2, (j + 1) % 2, 1) := by
      unfold rowPiv
      rw [if_neg (by omega), if_pos hj_mid]
    rw [h_rp]
    dsimp
    split_ifs with h_eq
    · ring
    · ring
  · rw [A_val_sub, A_val_smul, A_val_stdBasis R r h_piv,
      A_val_stdBasis R r (mem_varsFinset_R23 hR)]
    have h_rp : rowPiv R j = (R, (j + 1) % R, (j + 1) / R - 1) := by
      unfold rowPiv
      rw [if_neg (by omega), if_neg hj_mid]
    rw [h_rp]
    dsimp
    split_ifs with hrR
    · subst hrR
      have h_ge2 : 2 ≤ (j + 1) / R := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      have h_le4 : (j + 1) / R ≤ 4 := (Nat.div_le_iff_le_mul_add_pred (by omega)).mpr (by omega)
      set t := (j + 1) / R - 1
      have ht_cases : t = 1 ∨ t = 2 ∨ t = 3 := by omega
      rcases ht_cases with h1 | h2 | h3
      · rw [h1]; norm_num
      · rw [h2]
        have h6 : (3 : ℝ) ^ R * ((6 : ℝ) ^ R)⁻¹ = ((2 : ℝ) ^ R)⁻¹ := by
          rw [← inv_pow, ← mul_pow, ← inv_pow]; norm_num
        norm_num [Nat.factorial, h6]
      · rw [h3]; norm_num
    · ring

/-- The `(4R - 2) × (4R - 2)` lower-triangular synchronized Padé matrix `M_sync R`
for rows `3 .. 4R` and columns `syncRowPivVec R (3 .. 4R)`. -/
noncomputable def M_sync (R : ℕ) (i k : Fin (4 * R - 2)) : ℝ :=
  rowSum R (i.1 + 3) (syncRowPivVec R (k.1 + 3))

lemma M_sync_zero_of_lt {R : ℕ} (hR : 4 ≤ R) (i k : Fin (4 * R - 2)) (hik : i < k) :
    M_sync R i k = 0 := by
  unfold M_sync
  have hik_nat : i.1 < k.1 := hik
  rw [rowSum_syncRowPivVec_eq_of_le hR (by omega) (by omega) (by omega)]
  exact rowCoeff_rowPiv_eq_zero_of_lt hR (by omega) (by omega)

lemma M_sync_diag_ne_zero {R : ℕ} (hR : 4 ≤ R) (i : Fin (4 * R - 2)) :
    M_sync R i i ≠ 0 := by
  unfold M_sync
  rw [rowSum_syncRowPivVec_eq_of_le hR (by omega) (by omega) le_rfl]
  exact ne_of_gt (rowCoeff_rowPiv_diag_pos hR (by omega) (by omega))

lemma A_val_sub_sum (R r : ℕ) {ι : Type*} (s : Finset ι) (f₀ : ℕ × ℕ × ℕ → ℝ)
    (y : ι → ℝ) (g : ι → ℕ × ℕ × ℕ → ℝ) :
    A_val R r (fun v ↦ f₀ v - ∑ k ∈ s, y k * g k v) =
      A_val R r f₀ - ∑ k ∈ s, y k * A_val R r (g k) := by
  rw [A_val_sub, A_val_sum]
  congr 1
  refine Finset.sum_congr rfl (fun k _ ↦ ?_)
  rw [A_val_smul]

lemma rowSum_sub_sum (R j : ℕ) {ι : Type*} (s : Finset ι) (f₀ : ℕ × ℕ × ℕ → ℝ)
    (y : ι → ℝ) (g : ι → ℕ × ℕ × ℕ → ℝ) :
    rowSum R j (fun v ↦ f₀ v - ∑ k ∈ s, y k * g k v) =
      rowSum R j f₀ - ∑ k ∈ s, y k * rowSum R j (g k) := by
  rw [rowSum_sub, rowSum_sum]
  congr 1
  refine Finset.sum_congr rfl (fun k _ ↦ ?_)
  rw [rowSum_smul]

/-- Unified Synchronized Lower-Triangular Projection Solver:
For any initial vector `f₀` with `A_val R r f₀ = 0` (`1 ≤ r ≤ R`) and `rowSum R 2 f₀ = 0`,
there exists a unique coefficient vector `y : Fin (4R - 2) → ℝ` such that
`w v = f₀ v - ∑ k, y k * syncRowPivVec R (k.1 + 3) v` lies in `V_{00}`
(`IsPadeSol R w` and `∀ r ∈ Icc 1 R, A_val R r w = 0`), and `y k = 0` for all `k` prior to
the first non-vanishing Padé row of `f₀`. -/
theorem exists_sync_pade_sol {R : ℕ} (hR : 4 ≤ R) (f₀ : ℕ × ℕ × ℕ → ℝ)
    (hf_A : ∀ r ∈ Finset.Icc 1 R, A_val R r f₀ = 0)
    (hf_row2 : rowSum R 2 f₀ = 0) :
    ∃ y : Fin (4 * R - 2) → ℝ,
      (∀ i : Fin (4 * R - 2), (∑ k : Fin (4 * R - 2), M_sync R i k * y k) = rowSum R (i.1 + 3) f₀) ∧
      (∀ m : ℕ, (∀ i : Fin (4 * R - 2), i.1 < m → rowSum R (i.1 + 3) f₀ = 0) →
        ∀ k : Fin (4 * R - 2), k.1 < m → y k = 0) ∧
      let w : ℕ × ℕ × ℕ → ℝ := fun v ↦
        f₀ v - ∑ k : Fin (4 * R - 2), y k * syncRowPivVec R (k.1 + 3) v
      IsPadeSol R w ∧ ∀ r ∈ Finset.Icc 1 R, A_val R r w = 0 := by
  let rhs : Fin (4 * R - 2) → ℝ := fun i ↦ rowSum R (i.1 + 3) f₀
  obtain ⟨y, hy⟩ := exists_lower_triangular_sol (M_sync R) (M_sync_zero_of_lt hR)
    (M_sync_diag_ne_zero hR) rhs
  use y
  refine ⟨hy, ?_, ?_⟩
  · intro m hm
    induction m with
    | zero => intro k hk; omega
    | succ m ih =>
      intro k hk
      rcases eq_or_lt_of_le (by omega : k.1 ≤ m) with hk_eq | hk_lt
      · have h_sum := hy k
        dsimp [rhs] at h_sum
        rw [hm k (by omega)] at h_sum
        have h_eq_diag : (∑ j : Fin (4 * R - 2), M_sync R k j * y j) = M_sync R k k * y k := by
          rw [Finset.sum_eq_single k]
          · intro j _ hne
            rcases lt_trichotomy j.1 k.1 with hj_lt | hj_eq | hj_gt
            · rw [ih (fun i hi ↦ hm i (by omega)) j (by omega), mul_zero]
            · exact False.elim (hne (Fin.ext hj_eq))
            · have hk_lt_j : k < j := hj_gt
              rw [M_sync_zero_of_lt hR k j hk_lt_j, zero_mul]
          · simp
        rw [h_eq_diag] at h_sum
        exact (mul_eq_zero.mp h_sum).resolve_left (M_sync_diag_ne_zero hR k)
      · exact ih (fun i hi ↦ hm i (by omega)) k hk_lt
  · intro w
    have hA_zero : ∀ r ∈ Finset.Icc 1 R, A_val R r w = 0 := by
      intro r hr
      dsimp [w]
      rw [A_val_sub_sum, hf_A r hr]
      have h_sum0 : (∑ k : Fin (4 * R - 2), y k * A_val R r (syncRowPivVec R (k.1 + 3))) = 0 := by
        refine Finset.sum_eq_zero (fun k _ ↦ ?_)
        rw [A_val_syncRowPivVec_eq_zero hR (by omega) (by omega), mul_zero]
      rw [h_sum0, sub_self]
    refine ⟨⟨fun r hr ↦ ?_, fun j hj ↦ ?_⟩, hA_zero⟩
    · rw [Finset.mem_Icc] at hr
      rw [hA_zero r (Finset.mem_Icc.mpr ⟨by omega, hr.2⟩),
        hA_zero 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)]
    · rw [Finset.mem_Icc] at hj
      dsimp [w]
      rw [rowSum_sub_sum]
      rcases eq_or_lt_of_le hj.1 with rfl | hj3
      · rw [hf_row2]
        have h_sum0 : (∑ k : Fin (4 * R - 2), y k * rowSum R 2 (syncRowPivVec R (k.1 + 3))) = 0 := by
          refine Finset.sum_eq_zero (fun k _ ↦ ?_)
          rw [rowSum_syncRowPivVec_eq_of_le hR (by omega) (by omega) (by omega),
            rowCoeff_rowPiv_eq_zero_of_lt hR le_rfl (by omega), mul_zero]
        rw [h_sum0, sub_self]
      · let i : Fin (4 * R - 2) := ⟨j - 3, by omega⟩
        have hj_eq : j = i.1 + 3 := by dsimp [i]; omega
        rw [hj_eq]
        have h_congr : (∑ k : Fin (4 * R - 2), y k * rowSum R (i.1 + 3) (syncRowPivVec R (k.1 + 3))) =
            ∑ k : Fin (4 * R - 2), M_sync R i k * y k := by
          refine Finset.sum_congr rfl (fun k _ ↦ ?_)
          unfold M_sync
          ring
        rw [h_congr, hy i]
        dsimp [rhs]
        ring

/-- Predicate that `f : ℕ × ℕ × ℕ → ℝ` lies in the real linear span of `w : Fin d → ℕ × ℕ × ℕ → ℝ`. -/
def inSpan {d : ℕ} (w : Fin d → ℕ × ℕ × ℕ → ℝ) (f : ℕ × ℕ × ℕ → ℝ) : Prop :=
  ∃ c : Fin d → ℝ, ∀ v, f v = ∑ k : Fin d, c k * w k v

lemma inSpan_sub {d : ℕ} (w : Fin d → ℕ × ℕ × ℕ → ℝ) {f g : ℕ × ℕ × ℕ → ℝ}
    (hf : inSpan w f) (hg : inSpan w g) :
    inSpan w (fun v ↦ f v - g v) := by
  rcases hf with ⟨cf, hcf⟩
  rcases hg with ⟨cg, hcg⟩
  refine ⟨fun k ↦ cf k - cg k, fun v ↦ ?_⟩
  dsimp
  rw [hcf v, hcg v, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun k _ ↦ ?_)
  ring

lemma inSpan_smul {d : ℕ} (w : Fin d → ℕ × ℕ × ℕ → ℝ) (a : ℝ) {f : ℕ × ℕ × ℕ → ℝ}
    (hf : inSpan w f) :
    inSpan w (fun v ↦ a * f v) := by
  rcases hf with ⟨cf, hcf⟩
  refine ⟨fun k ↦ a * cf k, fun v ↦ ?_⟩
  dsimp
  rw [hcf v, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ ↦ ?_)
  ring

lemma inSpan_self {d : ℕ} (w : Fin d → ℕ × ℕ × ℕ → ℝ) (k : Fin d) :
    inSpan w (w k) := by
  refine ⟨fun j ↦ if j = k then 1 else 0, fun v ↦ ?_⟩
  have h_congr : (∑ j : Fin d, (if j = k then (1 : ℝ) else 0) * w j v) =
      ∑ j : Fin d, if j = k then w k v else 0 := by
    refine Finset.sum_congr rfl (fun j _ ↦ ?_)
    split_ifs with h
    · subst h; ring
    · ring
  rw [h_congr, Finset.sum_ite_eq' Finset.univ k, if_pos (Finset.mem_univ k)]

lemma isPadeSol_of_inSpan (R : ℕ) {d : ℕ} {w : Fin d → ℕ × ℕ × ℕ → ℝ}
    (hw : ∀ k : Fin d, IsPadeSol R (w k)) {f : ℕ × ℕ × ℕ → ℝ} (hf : inSpan w f) :
    IsPadeSol R f := by
  rcases hf with ⟨c, hc⟩
  have h_eq : f = fun v ↦ ∑ k : Fin d, c k * w k v := funext hc
  rw [h_eq]
  exact isPadeSol_sum Finset.univ R c w (fun k _ ↦ hw k)

/-- If `w` is unit upper-triangular on `piv`, then `piv` is automatically a separating family
of coordinates on `inSpan w`. -/
lemma inSpan_sep_of_pivots {d : ℕ} (w : Fin d → ℕ × ℕ × ℕ → ℝ) (piv : Fin d → ℕ × ℕ × ℕ)
    (hw_zero_lt : ∀ (k j : Fin d), j < k → w k (piv j) = 0)
    (hw_diag : ∀ k : Fin d, w k (piv k) = 1)
    (f : ℕ × ℕ × ℕ → ℝ) (hf : inSpan w f) (h_piv : ∀ j : Fin d, f (piv j) = 0) :
    ∀ v, f v = 0 := by
  rcases hf with ⟨c, hc⟩
  let L : Fin d → Fin d → ℝ := fun j k ↦ w k (piv j)
  have hL_zero : ∀ (j k : Fin d), j < k → L j k = 0 := fun j k hjk ↦ hw_zero_lt k j hjk
  have hL_diag : ∀ j : Fin d, L j j ≠ 0 := by
    intro j
    dsimp [L]
    rw [hw_diag j]
    norm_num
  have hc_mul : ∀ j : Fin d, (∑ k : Fin d, L j k * c k) = 0 := by
    intro j
    have hj := h_piv j
    rw [hc (piv j)] at hj
    rw [← hj]
    refine Finset.sum_congr rfl (fun k _ ↦ ?_)
    dsimp [L]
    ring
  have hc_zero := lower_triangular_eq_zero_of_mul_eq_zero L hL_zero hL_diag c hc_mul
  intro v
  rw [hc v]
  refine Finset.sum_eq_zero (fun k _ ↦ ?_)
  rw [hc_zero k, zero_mul]

/-- Predicate that `n > 0` is achieved at `piv i` by an integer vector `g` in `inSpan w`
vanishing at `piv j` for all `j < i`. -/
def IsIntDiagWitness {d : ℕ} (w : Fin d → ℕ × ℕ × ℕ → ℝ) (piv : Fin d → ℕ × ℕ × ℕ)
    (i : Fin d) (n : ℕ) : Prop :=
  0 < n ∧ ∃ g : ℕ × ℕ × ℕ → ℤ,
    inSpan w (fun v ↦ (g v : ℝ)) ∧
    (∀ j : Fin d, j < i → g (piv j) = 0) ∧
    g (piv i) = (n : ℤ)

/-- Closure of `IsIntDiagWitness` under `Nat.gcd` via Bézout's identity. -/
lemma isIntDiagWitness_gcd {d : ℕ} (w : Fin d → ℕ × ℕ × ℕ → ℝ) (piv : Fin d → ℕ × ℕ × ℕ)
    (i : Fin d) {n₁ n₂ : ℕ}
    (h₁ : IsIntDiagWitness w piv i n₁) (h₂ : IsIntDiagWitness w piv i n₂) :
    IsIntDiagWitness w piv i (Nat.gcd n₁ n₂) := by
  rcases h₁ with ⟨hn₁, g₁, hg₁_span, hg₁_zero, hg₁_diag⟩
  rcases h₂ with ⟨_, g₂, hg₂_span, hg₂_zero, hg₂_diag⟩
  refine ⟨Nat.gcd_pos_of_pos_left n₂ hn₁, ?_⟩
  let a := Nat.gcdA n₁ n₂
  let b := Nat.gcdB n₁ n₂
  use fun v ↦ a * g₁ v + b * g₂ v
  refine ⟨?_, ?_, ?_⟩
  · have h_eq : (fun v ↦ ((a * g₁ v + b * g₂ v : ℤ) : ℝ)) =
        (fun v ↦ (a : ℝ) * (g₁ v : ℝ) - (-(b : ℝ)) * (g₂ v : ℝ)) := by
      ext v; push_cast; ring
    rw [h_eq]
    exact inSpan_sub w (inSpan_smul w (a : ℝ) hg₁_span) (inSpan_smul w (-(b : ℝ)) hg₂_span)
  · intro j hj
    dsimp
    rw [hg₁_zero j hj, hg₂_zero j hj, mul_zero, mul_zero, add_zero]
  · dsimp
    rw [hg₁_diag, hg₂_diag]
    have h_bez := Nat.gcd_eq_gcd_ab n₁ n₂
    dsimp [a, b]
    linarith

/-- The minimal witness `Nat.find h_ex` divides every witness `n` of `IsIntDiagWitness`. -/
lemma nat_find_dvd_of_isIntDiagWitness {d : ℕ} (w : Fin d → ℕ × ℕ × ℕ → ℝ)
    (piv : Fin d → ℕ × ℕ × ℕ) (i : Fin d)
    [DecidablePred (IsIntDiagWitness w piv i)]
    (h_ex : ∃ n, IsIntDiagWitness w piv i n)
    {n : ℕ} (hn : IsIntDiagWitness w piv i n) :
    Nat.find h_ex ∣ n := by
  set m := Nat.find h_ex
  have hm : IsIntDiagWitness w piv i m := Nat.find_spec h_ex
  have h_gcd : IsIntDiagWitness w piv i (Nat.gcd m n) := isIntDiagWitness_gcd w piv i hm hn
  have h_le : m ≤ Nat.gcd m n := Nat.find_min' h_ex h_gcd
  have h_div_le : Nat.gcd m n ≤ m := Nat.le_of_dvd hm.1 (Nat.gcd_dvd_left m n)
  have h_eq : Nat.gcd m n = m := le_antisymm h_div_le h_le
  rw [← h_eq]
  exact Nat.gcd_dvd_right m n

/-- Master Span-Based Upper-Triangular Rounding Theorem with `Nat.find` Diagonals:
Given a unit upper-triangular basis `w` on `piv` with `w k ∈ V_{00}` for `k ≥ 1`, and
non-emptiness of `IsIntDiagWitness w piv i` for each `i`, the `Nat.find` minimal diagonals `Δ i`
automatically produce an integer Padé solution `b` satisfying the algebraic domination and
upper bound inequalities whenever `h_tri_dom` and `h_tri_up` hold. -/
theorem exists_algebraic_pade_sol_of_span_V00 (R : ℕ) {d : ℕ} (hd : 1 ≤ d)
    (piv : Fin d → ℕ × ℕ × ℕ)
    (w : Fin d → ℕ × ℕ × ℕ → ℝ)
    (hw_pade : ∀ k, IsPadeSol R (w k))
    (hw_zero : ∀ i : Fin d, 1 ≤ i.1 → A_val R 1 (w i) = 0)
    (hw_zero_lt : ∀ (k j : Fin d), j < k → w k (piv j) = 0)
    (hw_diag : ∀ k : Fin d, w k (piv k) = 1)
    [∀ i, DecidablePred (IsIntDiagWitness w piv i)]
    (h_ex : ∀ i : Fin d, ∃ n, IsIntDiagWitness w piv i n)
    (h_tri_dom : (∑ i : Fin d,
        (if i.1 = 0 then (Nat.find (h_ex i) : ℝ) else (Nat.find (h_ex i) : ℝ) / 2) *
        (∑ v ∈ varsFinset R, |w i v| * varTailBound R v)) <
      ((Nat.find (h_ex ⟨0, hd⟩) : ℝ) * A_val R 1 (w ⟨0, hd⟩)) * (1 / ((720 : ℝ) ^ R * 719)))
    (h_tri_up : (45 * (2 : ℝ) ^ (R - 1)) *
      (((Nat.find (h_ex ⟨0, hd⟩) : ℝ) * A_val R 1 (w ⟨0, hd⟩)) * (3 / ((720 : ℝ) ^ R * 719))) ≤
      (1 / 2 : ℝ) ^ R) :
    ∃ b : ℕ × ℕ × ℕ → ℤ,
      IsPadeSol R (fun v ↦ (b v : ℝ)) ∧
      (∑ v ∈ varsFinset R, |(b v : ℝ)| * varTailBound R v) <
        A_val R 1 (fun v ↦ (b v : ℝ)) * (1 / ((720 : ℝ) ^ R * 719)) ∧
      (45 * (2 : ℝ) ^ (R - 1)) *
        (A_val R 1 (fun v ↦ (b v : ℝ)) * (3 / ((720 : ℝ) ^ R * 719))) ≤ (1 / 2 : ℝ) ^ R := by
  let Δ : Fin d → ℝ := fun i ↦ (Nat.find (h_ex i) : ℝ)
  have h_spec : ∀ i : Fin d, IsIntDiagWitness w piv i (Nat.find (h_ex i)) :=
    fun i ↦ Nat.find_spec (h_ex i)
  have hΔ : ∀ i : Fin d, 0 < Δ i := by
    intro i
    dsimp [Δ]
    exact Nat.cast_pos.mpr (h_spec i).1
  choose g_int hg_span hg_zero_lt hg_diag using fun i ↦ (h_spec i).2
  have hg_pade : ∀ i : Fin d, IsPadeSol R (fun v ↦ (g_int i v : ℝ)) :=
    fun i ↦ isPadeSol_of_inSpan R hw_pade (hg_span i)
  obtain ⟨γ, h_tri⟩ := exists_upper_triangular_coeffs_of_pivots (inSpan w)
    (fun _ _ hf hg ↦ inSpan_sub w hf hg)
    (fun c _ hf ↦ inSpan_smul w c hf)
    piv
    (inSpan_sep_of_pivots w piv hw_zero_lt hw_diag)
    w (inSpan_self w) hw_zero_lt hw_diag
    (fun i v ↦ (g_int i v : ℝ)) hg_span Δ
    (fun i j hij ↦ by exact_mod_cast hg_zero_lt i j hij)
    (fun i ↦ by dsimp [Δ]; exact_mod_cast hg_diag i)
  exact exists_algebraic_pade_sol_of_upper_triangular_V00 R hd g_int hg_pade w hw_zero Δ hΔ γ
    h_tri h_tri_dom h_tri_up

lemma mem_varsFinset_10t {R t : ℕ} (hR : 1 ≤ R) (ht : t ≤ 4 * R) :
    (1, 0, t) ∈ varsFinset R := by
  rw [mem_varsFinset]
  dsimp
  refine ⟨le_rfl, hR, by omega, ?_, ?_⟩
  · unfold tMin; simp
  · unfold tMax; simp [ht]

lemma mem_varsFinset_21R {R : ℕ} (hR : 4 ≤ R) :
    (2, 1, R) ∈ varsFinset R := by
  rw [mem_varsFinset]
  dsimp
  refine ⟨by omega, by omega, by omega, ?_, ?_⟩
  · unfold tMin; rw [if_neg (by omega)]; omega
  · unfold tMax
    rw [if_neg (by omega), if_neg (by omega)]
    omega

lemma mem_varsFinset_rmax {R r : ℕ} (hr1 : 3 ≤ r) (hr2 : r ≤ R - 1) :
    (r, r - 1, (2 * R) / r) ∈ varsFinset R := by
  rw [mem_varsFinset]
  dsimp
  refine ⟨by omega, by omega, by omega, ?_, ?_⟩
  · unfold tMin
    rw [if_neg (by omega)]
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  · unfold tMax
    rw [if_neg (by omega), if_neg (by omega)]

lemma A_val_block1_diff_eq_zero {R r t : ℕ} (hR : 1 ≤ R) (ht : t + 1 ≤ 4 * R) :
    A_val R r (fun v ↦ stdBasis (1, 0, t) v - (t + 1 : ℝ) * stdBasis (1, 0, t + 1) v) = 0 := by
  rw [A_val_sub, A_val_smul, A_val_stdBasis R r (mem_varsFinset_10t hR (by omega)),
    A_val_stdBasis R r (mem_varsFinset_10t hR ht)]
  dsimp
  split_ifs with hr1
  · subst hr1
    rw [pow_one, pow_one, Nat.factorial_succ]
    push_cast
    have h_nz : (t.factorial : ℝ) ≠ 0 := by positivity
    have h_nz1 : (t : ℝ) + 1 ≠ 0 := by positivity
    field_simp [h_nz, h_nz1]
    ring
  · ring

lemma rowSum_block1_diff_eq_zero_of_lt {R j t : ℕ} (hR : 1 ≤ R) (ht : t + 1 ≤ 4 * R)
    (hjt : j < t + 1) :
    rowSum R j (fun v ↦ stdBasis (1, 0, t) v - (t + 1 : ℝ) * stdBasis (1, 0, t + 1) v) = 0 := by
  rw [rowSum_sub, rowSum_smul, rowSum_stdBasis R j (mem_varsFinset_10t hR (by omega)),
    rowSum_stdBasis R j (mem_varsFinset_10t hR ht)]
  rw [rowCoeff_block1_eq_zero_of_lt R j t hjt,
    rowCoeff_block1_eq_zero_of_lt R j (t + 1) (by omega)]
  ring

lemma A_val_extra2_diff_eq_zero {R r : ℕ} (hR : 4 ≤ R) :
    A_val R r (fun v ↦ stdBasis (2, 0, 2) v -
      ((R.factorial : ℝ) ^ 2 / 4) * stdBasis (2, 1, R) v) = 0 := by
  rw [A_val_sub, A_val_smul, A_val_stdBasis R r (mem_varsFinset_202 hR),
    A_val_stdBasis R r (mem_varsFinset_21R hR)]
  dsimp
  split_ifs with hr2
  · subst hr2
    have h_nz : (R.factorial : ℝ) ^ 2 ≠ 0 := by positivity
    field_simp [h_nz]
    ring
  · ring

lemma rowSum_extra2_diff_eq_zero_of_lt {R j : ℕ} (hR : 4 ≤ R) (hj : j < 5) :
    rowSum R j (fun v ↦ stdBasis (2, 0, 2) v -
      ((R.factorial : ℝ) ^ 2 / 4) * stdBasis (2, 1, R) v) = 0 := by
  rw [rowSum_sub, rowSum_smul, rowSum_stdBasis R j (mem_varsFinset_202 hR),
    rowSum_stdBasis R j (mem_varsFinset_21R hR)]
  rw [rowCoeff_block_ge2_eq_zero_of_lt R j 2 0 2 (by omega) (by omega),
    rowCoeff_block_ge2_eq_zero_of_lt R j 2 1 R (by omega) (by omega)]
  ring

lemma A_val_extraR_diff_eq_zero {R r r₀ : ℕ} (hr1 : 3 ≤ r₀) (hr2 : r₀ ≤ R - 1) :
    A_val R r (fun v ↦ stdBasis (r₀, 2, 1) v -
      (((2 * R / r₀).factorial : ℝ) ^ r₀) * stdBasis (r₀, r₀ - 1, (2 * R) / r₀) v) = 0 := by
  rw [A_val_sub, A_val_smul, A_val_stdBasis R r (mem_varsFinset_r21 hr1 hr2),
    A_val_stdBasis R r (mem_varsFinset_rmax hr1 hr2)]
  dsimp
  split_ifs with hr_eq
  · subst hr_eq
    have h_nz : (((2 * R / r₀).factorial : ℝ) ^ r₀) ≠ 0 := by positivity
    simp [h_nz]
  · ring

lemma rowSum_extraR_diff_eq_zero_of_lt {R j r₀ : ℕ} (hr1 : 3 ≤ r₀) (hr2 : r₀ ≤ R - 1)
    (hj : j < 2 * r₀ + 1) :
    rowSum R j (fun v ↦ stdBasis (r₀, 2, 1) v -
      (((2 * R / r₀).factorial : ℝ) ^ r₀) * stdBasis (r₀, r₀ - 1, (2 * R) / r₀) v) = 0 := by
  rw [rowSum_sub, rowSum_smul, rowSum_stdBasis R j (mem_varsFinset_r21 hr1 hr2),
    rowSum_stdBasis R j (mem_varsFinset_rmax hr1 hr2)]
  have h_ge : 3 ≤ (2 * R) / r₀ + 1 := by
    have : 2 ≤ (2 * R) / r₀ := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    omega
  have h_mul : 3 * r₀ ≤ r₀ * ((2 * R) / r₀ + 1) := by
    calc 3 * r₀ = r₀ * 3 := by ring
      _ ≤ r₀ * ((2 * R) / r₀ + 1) := Nat.mul_le_mul_left r₀ h_ge
  rw [rowCoeff_block_ge2_eq_zero_of_lt R j r₀ 2 1 (by omega) (by omega),
    rowCoeff_block_ge2_eq_zero_of_lt R j r₀ (r₀ - 1) ((2 * R) / r₀) (by omega) (by omega)]
  ring

/-- Closed-form `m`-th pivot variable (`0 ≤ m < 5R - 4`) of the `V_{00}` subspace sorted by birth row. -/
def pivV00 (R m : ℕ) : ℕ × ℕ × ℕ :=
  if m = 3 then (2, 0, 2)
  else if 6 ≤ m ∧ m ≤ 3 * R - 6 ∧ m % 3 = 0 then (m / 3 + 1, 2, 1)
  else if m ≤ 3 * R - 6 then (1, 0, m - m / 3 + 2)
  else (1, 0, m + 4 - R)

/-- Closed-form birth row `j ∈ [3, 4R]` of `pivV00 R m`. -/
def birthRowV00 (R m : ℕ) : ℕ :=
  if m ≤ 3 * R - 6 then m - m / 3 + 3 else m + 5 - R

lemma birthRowV00_ge_three (R m : ℕ) : 3 ≤ birthRowV00 R m := by
  unfold birthRowV00
  split_ifs <;> omega

lemma birthRowV00_mono (R : ℕ) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    birthRowV00 R m₁ ≤ birthRowV00 R m₂ := by
  unfold birthRowV00
  split_ifs <;> omega

/-- Initial sync-balanced vector `initVecV00 R m` associated to `pivV00 R m`. -/
noncomputable def initVecV00 (R m : ℕ) (v : ℕ × ℕ × ℕ) : ℝ :=
  if m = 3 then
    stdBasis (2, 0, 2) v - ((R.factorial : ℝ) ^ 2 / 4) * stdBasis (2, 1, R) v
  else if 6 ≤ m ∧ m ≤ 3 * R - 6 ∧ m % 3 = 0 then
    let r₀ := m / 3 + 1
    stdBasis (r₀, 2, 1) v -
      (((2 * R / r₀).factorial : ℝ) ^ r₀) * stdBasis (r₀, r₀ - 1, (2 * R) / r₀) v
  else if m ≤ 3 * R - 6 then
    let t := m - m / 3 + 2
    stdBasis (1, 0, t) v - (t + 1 : ℝ) * stdBasis (1, 0, t + 1) v
  else
    let t := m + 4 - R
    stdBasis (1, 0, t) v - (t + 1 : ℝ) * stdBasis (1, 0, t + 1) v

lemma A_val_initVecV00_eq_zero {R r m : ℕ} (hR : 4 ≤ R) (hm : m < 5 * R - 4) :
    A_val R r (initVecV00 R m) = 0 := by
  unfold initVecV00
  split_ifs with h1 h2 h3
  · exact A_val_extra2_diff_eq_zero hR
  · exact A_val_extraR_diff_eq_zero (by omega) (by omega)
  · exact A_val_block1_diff_eq_zero (by omega) (by omega)
  · exact A_val_block1_diff_eq_zero (by omega) (by omega)

lemma rowSum_initVecV00_eq_zero_of_lt {R j m : ℕ} (hR : 4 ≤ R) (hm : m < 5 * R - 4)
    (hj : j < birthRowV00 R m) :
    rowSum R j (initVecV00 R m) = 0 := by
  unfold initVecV00 birthRowV00 at *
  split_ifs with h1 h2 h3
  · rw [if_pos (by omega)] at hj
    exact rowSum_extra2_diff_eq_zero_of_lt hR (by omega)
  · rw [if_pos h2.2.1] at hj
    exact rowSum_extraR_diff_eq_zero_of_lt (by omega) (by omega) (by omega)
  · rw [if_pos h3] at hj
    exact rowSum_block1_diff_eq_zero_of_lt (by omega) (by omega) (by omega)
  · rw [if_neg h3] at hj
    exact rowSum_block1_diff_eq_zero_of_lt (by omega) (by omega) (by omega)

/-- Existence of the `m`-th basis vector `w_m ∈ V_{00}` projecting `initVecV00 R m` via `M_sync R`. -/
theorem exists_w_V00 {R m : ℕ} (hR : 4 ≤ R) (hm : m < 5 * R - 4) :
    ∃ y : Fin (4 * R - 2) → ℝ,
      (∀ k : Fin (4 * R - 2), k.1 + 3 < birthRowV00 R m → y k = 0) ∧
      let w : ℕ × ℕ × ℕ → ℝ := fun v ↦
        initVecV00 R m v - ∑ k : Fin (4 * R - 2), y k * syncRowPivVec R (k.1 + 3) v
      IsPadeSol R w ∧ ∀ r ∈ Finset.Icc 1 R, A_val R r w = 0 := by
  have hf_A : ∀ r ∈ Finset.Icc 1 R, A_val R r (initVecV00 R m) = 0 :=
    fun r _ ↦ A_val_initVecV00_eq_zero hR hm
  have hf_row2 : rowSum R 2 (initVecV00 R m) = 0 :=
    rowSum_initVecV00_eq_zero_of_lt hR hm (by have := birthRowV00_ge_three R m; omega)
  obtain ⟨y, _, hy_zero, hw⟩ := exists_sync_pade_sol hR (initVecV00 R m) hf_A hf_row2
  refine ⟨y, ?_, hw⟩
  intro k hk
  apply hy_zero (birthRowV00 R m - 3)
  · intro i hi
    exact rowSum_initVecV00_eq_zero_of_lt hR hm (by omega)
  · omega

lemma pivV00_fst_lt_R {R m : ℕ} (hR : 4 ≤ R) :
    (pivV00 R m).1 < R := by
  unfold pivV00
  split_ifs <;> dsimp <;> omega

lemma rowPiv_ne_pivV00 {R j m : ℕ} (hR : 4 ≤ R) (hj : 3 ≤ j) :
    rowPiv R j ≠ pivV00 R m := by
  intro h_eq
  unfold rowPiv at h_eq
  rw [if_neg (by omega)] at h_eq
  split_ifs at h_eq with hj_mid
  · unfold pivV00 at h_eq
    split_ifs at h_eq with hm1 hm2 hm3
    · injection h_eq with _ h2; injection h2 with _ h3; omega
    · injection h_eq with _ h2; injection h2 with h_mod _
      have : (j + 1) % 2 < 2 := Nat.mod_lt _ (by omega)
      omega
    · injection h_eq with h1 _; omega
    · injection h_eq with h1 _; omega
  · have h_lt := pivV00_fst_lt_R (m := m) hR
    rw [← h_eq] at h_lt
    dsimp at h_lt
    omega

lemma syncRowPivVec_pivV00_eq_zero_of_ge {R j m : ℕ} (hR : 4 ≤ R)
    (hj : birthRowV00 R m ≤ j) :
    syncRowPivVec R j (pivV00 R m) = 0 := by
  have hj3 : 3 ≤ j := le_trans (birthRowV00_ge_three R m) hj
  have h_piv_ne : pivV00 R m ≠ rowPiv R j := (rowPiv_ne_pivV00 hR hj3).symm
  unfold syncRowPivVec
  split_ifs with hj4 hj_mid
  · unfold stdBasis
    rw [if_neg h_piv_ne]
    have h_ne202 : pivV00 R m ≠ (2, 0, 2) := by
      unfold birthRowV00 at hj
      split_ifs at hj
      · unfold pivV00
        split_ifs with h1 h2
        · subst h1; omega
        · omega
        · intro h; injection h with h_fst _; omega
      · omega
    rw [if_neg h_ne202]
    ring
  · unfold stdBasis
    rw [if_neg h_piv_ne]
    have h_ner21 : pivV00 R m ≠ ((j + 1) / 2, 2, 1) := by
      unfold birthRowV00 at hj
      unfold pivV00
      split_ifs with h1 h2 h3
      · intro h; injection h with _ h_snd; injection h_snd with h_m _; omega
      · intro h; injection h with h_r _
        rw [if_pos h2.2.1] at hj
        omega
      · intro h; injection h with h_fst _; omega
      · intro h; injection h with h_fst _; omega
    rw [if_neg h_ner21]
    ring
  · unfold stdBasis
    rw [if_neg h_piv_ne]
    have h_neR23 : pivV00 R m ≠ (R, 2, 3) := by
      intro h
      have h_lt := pivV00_fst_lt_R (m := m) hR
      rw [h] at h_lt
      dsimp at h_lt
      omega
    rw [if_neg h_neR23]
    ring

lemma initVecV00_pivV00_diag {R m : ℕ} (hR : 4 ≤ R) :
    initVecV00 R m (pivV00 R m) = 1 := by
  unfold initVecV00 pivV00
  split_ifs with h1 h2 h3
  · unfold stdBasis
    dsimp
    ring
  · unfold stdBasis
    dsimp
    rw [if_pos rfl, if_neg (by
      intro h; injection h with _ h_snd; injection h_snd with _ h_t
      have : 2 ≤ (2 * R) / (m / 3 + 1) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      omega)]
    ring
  · unfold stdBasis
    dsimp
    rw [if_pos rfl, if_neg (by intro h; injection h with _ h_snd; injection h_snd; omega)]
    ring
  · unfold stdBasis
    dsimp
    rw [if_pos rfl, if_neg (by intro h; injection h with _ h_snd; injection h_snd; omega)]
    ring

lemma initVecV00_pivV00_zero_of_lt {R m₁ m₂ : ℕ} (hR : 4 ≤ R) (hlt : m₁ < m₂) :
    initVecV00 R m₂ (pivV00 R m₁) = 0 := by
  unfold initVecV00
  split_ifs with h1 h2 h3
  · subst h1
    have h_fst1 : (pivV00 R m₁).1 = 1 := by
      unfold pivV00
      rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    unfold stdBasis
    rw [if_neg (by intro h; rw [h] at h_fst1; dsimp at h_fst1; omega),
      if_neg (by intro h; rw [h] at h_fst1; dsimp at h_fst1; omega)]
    ring
  · unfold stdBasis
    dsimp
    have h_ne1 : pivV00 R m₁ ≠ (m₂ / 3 + 1, 2, 1) := by
      unfold pivV00
      split_ifs with hm1_1 hm1_2 hm1_3
      · intro h; injection h with _ hs; injection hs; omega
      · intro h; injection h with hr _; omega
      · intro h; injection h with h_fst _; omega
      · intro h; injection h with h_fst _; omega
    have h_ne2 : pivV00 R m₁ ≠ (m₂ / 3 + 1, m₂ / 3, (2 * R) / (m₂ / 3 + 1)) := by
      have h_tge : 2 ≤ (2 * R) / (m₂ / 3 + 1) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      unfold pivV00
      split_ifs with hm1_1 hm1_2 hm1_3
      · intro h; injection h with h_fst _; omega
      · intro h; injection h with _ hs; injection hs; omega
      · intro h; injection h with h_fst _; omega
      · intro h; injection h with h_fst _; omega
    rw [if_neg h_ne1, if_neg h_ne2]
    ring
  · unfold stdBasis
    dsimp
    have h_t_lt : ∀ t₁, pivV00 R m₁ = (1, 0, t₁) → t₁ < m₂ - m₂ / 3 + 2 := by
      intro t₁ ht₁
      unfold pivV00 at ht₁
      split_ifs at ht₁ with hm1_1 hm1_2 hm1_3
      · injection ht₁ with h_fst _; omega
      · injection ht₁ with h_fst _; omega
      · injection ht₁ with _ hs; injection hs with _ ht_eq; omega
      · omega
    have h_ne1 : pivV00 R m₁ ≠ (1, 0, m₂ - m₂ / 3 + 2) := by
      intro h; have := h_t_lt _ h; omega
    have h_ne2 : pivV00 R m₁ ≠ (1, 0, m₂ - m₂ / 3 + 2 + 1) := by
      intro h; have := h_t_lt _ h; omega
    rw [if_neg h_ne1, if_neg h_ne2]
    ring
  · unfold stdBasis
    dsimp
    have h_t_lt : ∀ t₁, pivV00 R m₁ = (1, 0, t₁) → t₁ < m₂ + 4 - R := by
      intro t₁ ht₁
      unfold pivV00 at ht₁
      split_ifs at ht₁ with hm1_1 hm1_2 hm1_3
      · injection ht₁ with h_fst _; omega
      · injection ht₁ with h_fst _; omega
      · injection ht₁ with _ hs; injection hs with _ ht_eq; omega
      · injection ht₁ with _ hs; injection hs with _ ht_eq; omega
    have h_ne1 : pivV00 R m₁ ≠ (1, 0, m₂ + 4 - R) := by
      intro h; have := h_t_lt _ h; omega
    have h_ne2 : pivV00 R m₁ ≠ (1, 0, m₂ + 4 - R + 1) := by
      intro h; have := h_t_lt _ h; omega
    rw [if_neg h_ne1, if_neg h_ne2]
    ring

lemma w_V00_pivV00_eq_initVecV00 {R m₁ m₂ : ℕ} (hR : 4 ≤ R) (hm₁ : m₁ ≤ m₂)
    (y : Fin (4 * R - 2) → ℝ)
    (hy_zero : ∀ k : Fin (4 * R - 2), k.1 + 3 < birthRowV00 R m₂ → y k = 0) :
    initVecV00 R m₂ (pivV00 R m₁) -
      (∑ k : Fin (4 * R - 2), y k * syncRowPivVec R (k.1 + 3) (pivV00 R m₁)) =
      initVecV00 R m₂ (pivV00 R m₁) := by
  have h_sum0 : (∑ k : Fin (4 * R - 2), y k * syncRowPivVec R (k.1 + 3) (pivV00 R m₁)) = 0 := by
    refine Finset.sum_eq_zero (fun k _ ↦ ?_)
    by_cases hk : k.1 + 3 < birthRowV00 R m₂
    · rw [hy_zero k hk, zero_mul]
    · have h_ge : birthRowV00 R m₁ ≤ k.1 + 3 :=
        le_trans (birthRowV00_mono R hm₁) (by omega)
      rw [syncRowPivVec_pivV00_eq_zero_of_ge hR h_ge, mul_zero]
  rw [h_sum0, sub_zero]

lemma rowPiv_ne_100 {R j : ℕ} (hR : 4 ≤ R) (hj : 3 ≤ j) :
    rowPiv R j ≠ (1, 0, 0) := by
  unfold rowPiv
  rw [if_neg (by omega)]
  split_ifs with hj_mid
  · intro h; injection h with h_fst _; omega
  · intro h; injection h with h_fst _; omega

lemma syncRowPivVec_100_eq_zero {R j : ℕ} (hR : 4 ≤ R) (hj : 3 ≤ j) :
    syncRowPivVec R j (1, 0, 0) = 0 := by
  have h_piv_ne : (1, 0, 0) ≠ rowPiv R j := (rowPiv_ne_100 hR hj).symm
  unfold syncRowPivVec
  split_ifs with hj4 hj_mid
  · unfold stdBasis
    rw [if_neg h_piv_ne]
    dsimp
    ring
  · unfold stdBasis
    rw [if_neg h_piv_ne, if_neg (by intro h; injection h with h_fst _; omega)]
    ring
  · unfold stdBasis
    rw [if_neg h_piv_ne, if_neg (by intro h; injection h with _ hs; injection hs; omega)]
    ring

lemma initVecV00_100_eq_zero {R m : ℕ} (hR : 4 ≤ R) :
    initVecV00 R m (1, 0, 0) = 0 := by
  unfold initVecV00
  split_ifs with h1 h2 h3
  · unfold stdBasis
    dsimp
    ring
  · unfold stdBasis
    dsimp
    rw [if_neg (by intro h; injection h with h_fst _; omega),
      if_neg (by intro h; injection h with h_fst _; omega)]
    ring
  · unfold stdBasis
    dsimp
    ring
  · unfold stdBasis
    dsimp
    rw [if_neg (by intro h; injection h with _ hs; injection hs; omega)]
    ring

lemma w_V00_100_eq_zero {R m : ℕ} (hR : 4 ≤ R) (y : Fin (4 * R - 2) → ℝ) :
    initVecV00 R m (1, 0, 0) -
      (∑ k : Fin (4 * R - 2), y k * syncRowPivVec R (k.1 + 3) (1, 0, 0)) = 0 := by
  rw [initVecV00_100_eq_zero hR]
  have h_sum0 : (∑ k : Fin (4 * R - 2), y k * syncRowPivVec R (k.1 + 3) (1, 0, 0)) = 0 := by
    refine Finset.sum_eq_zero (fun k _ ↦ ?_)
    rw [syncRowPivVec_100_eq_zero hR (by omega : 3 ≤ k.1 + 3), mul_zero]
  rw [h_sum0, sub_zero]

/-- Full pivot sequence of length `5R - 3`: `(1, 0, 0)` followed by `pivV00 R m` (`0 ≤ m < 5R - 4`). -/
def pivFull (R : ℕ) (i : Fin (5 * R - 3)) : ℕ × ℕ × ℕ :=
  if i.1 = 0 then (1, 0, 0) else pivV00 R (i.1 - 1)

/-- Existence of the full `(5R - 3)`-dimensional unit upper-triangular Padé basis `w` on `pivFull R`. -/
theorem exists_wFull_basis {R : ℕ} (hR : 4 ≤ R) (slope : ℝ) :
    ∃ w : Fin (5 * R - 3) → ℕ × ℕ × ℕ → ℝ,
      (∀ k, IsPadeSol R (w k)) ∧
      A_val R 1 (w ⟨0, by omega⟩) = slope ∧
      (∀ i : Fin (5 * R - 3), 1 ≤ i.1 → A_val R 1 (w i) = 0) ∧
      (∀ (k j : Fin (5 * R - 3)), j < k → w k (pivFull R j) = 0) ∧
      (∀ k : Fin (5 * R - 3), w k (pivFull R k) = 1) := by
  obtain ⟨x0, _, hw0_pade, hw0_100, hw0_A⟩ := exists_block1_pade_sol hR 1 slope
  let w0 : ℕ × ℕ × ℕ → ℝ := fun v ↦
    if v = (1, 0, 0) then 1
    else if h : v.1 = 1 ∧ v.2.1 = 0 ∧ 1 ≤ v.2.2 ∧ v.2.2 ≤ 4 * R - 1 then
      x0 ⟨v.2.2 - 1, by omega⟩
    else if v = (1, 0, 4 * R) then
      ((4 * R).factorial : ℝ) *
        (slope - 1 - ∑ k : Fin (4 * R - 1), x0 k / ((k.1 + 1).factorial : ℝ))
    else if 2 ≤ v.1 ∧ v.1 ≤ R ∧ v.2.1 = 0 ∧ v.2.2 = 1 then slope
    else 0
  have h_v00 : ∀ m : Fin (5 * R - 4), ∃ y : Fin (4 * R - 2) → ℝ,
      (∀ k : Fin (4 * R - 2), k.1 + 3 < birthRowV00 R m.1 → y k = 0) ∧
      let wm : ℕ × ℕ × ℕ → ℝ := fun v ↦
        initVecV00 R m.1 v - ∑ k : Fin (4 * R - 2), y k * syncRowPivVec R (k.1 + 3) v
      IsPadeSol R wm ∧ ∀ r ∈ Finset.Icc 1 R, A_val R r wm = 0 :=
    fun m ↦ exists_w_V00 hR m.2
  choose y hy_zero hwm using h_v00
  let wm : Fin (5 * R - 4) → ℕ × ℕ × ℕ → ℝ := fun m v ↦
    initVecV00 R m.1 v - ∑ k : Fin (4 * R - 2), y m k * syncRowPivVec R (k.1 + 3) v
  let w : Fin (5 * R - 3) → ℕ × ℕ × ℕ → ℝ := fun i ↦
    if hi : i.1 = 0 then w0 else wm ⟨i.1 - 1, by omega⟩
  use w
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k
    dsimp [w]
    split_ifs with hk
    · exact hw0_pade
    · exact (hwm ⟨k.1 - 1, by omega⟩).1
  · dsimp [w]
    exact hw0_A
  · intro i hi
    have hi0 : i.1 ≠ 0 := by omega
    dsimp [w]
    rw [if_neg hi0]
    exact (hwm ⟨i.1 - 1, by omega⟩).2 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
  · intro k j hjk
    have hk0 : k.1 ≠ 0 := by change j.1 < k.1 at hjk; omega
    dsimp [w, wm, pivFull]
    rw [if_neg hk0]
    split_ifs with hj0
    · exact w_V00_100_eq_zero hR (y ⟨k.1 - 1, by omega⟩)
    · have h_lt : j.1 - 1 < k.1 - 1 := by change j.1 < k.1 at hjk; omega
      rw [w_V00_pivV00_eq_initVecV00 hR (le_of_lt h_lt) (y ⟨k.1 - 1, by omega⟩)
        (hy_zero ⟨k.1 - 1, by omega⟩)]
      exact initVecV00_pivV00_zero_of_lt hR h_lt
  · intro k
    dsimp [w, wm, pivFull]
    split_ifs with hk0
    · exact hw0_100
    · dsimp
      rw [w_V00_pivV00_eq_initVecV00 hR le_rfl (y ⟨k.1 - 1, by omega⟩)
        (hy_zero ⟨k.1 - 1, by omega⟩)]
      exact initVecV00_pivV00_diag hR

/-- Witness-based version of `exists_algebraic_pade_sol_of_span_V00`: any family of witnesses
`Δ_nat : Fin d → ℕ` satisfying `IsIntDiagWitness w piv i (Δ_nat i)` produces the required integer
Padé solution `b` whenever `h_tri_dom` and `h_tri_up` hold for `Δ_nat`. -/
theorem exists_algebraic_pade_sol_of_witnesses_V00 (R : ℕ) {d : ℕ} (hd : 1 ≤ d)
    (piv : Fin d → ℕ × ℕ × ℕ)
    (w : Fin d → ℕ × ℕ × ℕ → ℝ)
    (hw_pade : ∀ k, IsPadeSol R (w k))
    (hw_zero : ∀ i : Fin d, 1 ≤ i.1 → A_val R 1 (w i) = 0)
    (hw_zero_lt : ∀ (k j : Fin d), j < k → w k (piv j) = 0)
    (hw_diag : ∀ k : Fin d, w k (piv k) = 1)
    (Δ_nat : Fin d → ℕ)
    (h_wit : ∀ i : Fin d, IsIntDiagWitness w piv i (Δ_nat i))
    (h_tri_dom : (∑ i : Fin d,
        (if i.1 = 0 then (Δ_nat i : ℝ) else (Δ_nat i : ℝ) / 2) *
        (∑ v ∈ varsFinset R, |w i v| * varTailBound R v)) <
      ((Δ_nat ⟨0, hd⟩ : ℝ) * A_val R 1 (w ⟨0, hd⟩)) * (1 / ((720 : ℝ) ^ R * 719)))
    (h_tri_up : (45 * (2 : ℝ) ^ (R - 1)) *
      (((Δ_nat ⟨0, hd⟩ : ℝ) * A_val R 1 (w ⟨0, hd⟩)) * (3 / ((720 : ℝ) ^ R * 719))) ≤
      (1 / 2 : ℝ) ^ R) :
    ∃ b : ℕ × ℕ × ℕ → ℤ,
      IsPadeSol R (fun v ↦ (b v : ℝ)) ∧
      (∑ v ∈ varsFinset R, |(b v : ℝ)| * varTailBound R v) <
        A_val R 1 (fun v ↦ (b v : ℝ)) * (1 / ((720 : ℝ) ^ R * 719)) ∧
      (45 * (2 : ℝ) ^ (R - 1)) *
        (A_val R 1 (fun v ↦ (b v : ℝ)) * (3 / ((720 : ℝ) ^ R * 719))) ≤ (1 / 2 : ℝ) ^ R := by
  let Δ : Fin d → ℝ := fun i ↦ (Δ_nat i : ℝ)
  have hΔ : ∀ i : Fin d, 0 < Δ i := fun i ↦ Nat.cast_pos.mpr (h_wit i).1
  choose g_int hg_span hg_zero_lt hg_diag using fun i ↦ (h_wit i).2
  have hg_pade : ∀ i : Fin d, IsPadeSol R (fun v ↦ (g_int i v : ℝ)) :=
    fun i ↦ isPadeSol_of_inSpan R hw_pade (hg_span i)
  obtain ⟨γ, h_tri⟩ := exists_upper_triangular_coeffs_of_pivots (inSpan w)
    (fun _ _ hf hg ↦ inSpan_sub w hf hg)
    (fun c _ hf ↦ inSpan_smul w c hf)
    piv
    (inSpan_sep_of_pivots w piv hw_zero_lt hw_diag)
    w (inSpan_self w) hw_zero_lt hw_diag
    (fun i v ↦ (g_int i v : ℝ)) hg_span Δ
    (fun i j hij ↦ by exact_mod_cast hg_zero_lt i j hij)
    (fun i ↦ by dsimp [Δ]; exact_mod_cast hg_diag i)
  exact exists_algebraic_pade_sol_of_upper_triangular_V00 R hd g_int hg_pade w hw_zero Δ hΔ γ
    h_tri h_tri_dom h_tri_up

end Erdos68
