import Submission.Rect
import Submission.Reference

/-! Padded blocks and an upper bound for the mass of a periodically filtered rectangle. -/
namespace Erdos66
open Finset Real
noncomputable section

/-- Test the rounded point against either the enlarged or the shrunken block. -/
def pad (a : ℕ) (δ : ℝ) (z : ℤ → ℤ) (plus : Bool) :=
  (halo a (2*δ)).filter fun x => z x ∈ halo a (if plus then δ else -δ)

private lemma move_halo {a : ℕ} {r δ s : ℝ} {x y : ℤ} (hx : x ∈ halo a r)
    (hy : |(y:ℝ) - (x:ℝ)| ≤ δ * exp a) (hrs : r + δ ≤ s) : y ∈ halo a s := by
  obtain ⟨hl, hu⟩ := mem_halo.mp hx
  obtain ⟨hl', hu'⟩ := abs_le.mp hy
  have hs := mul_le_mul_of_nonneg_right hrs (exp_pos (a:ℝ)).le
  rw [mem_halo]
  constructor <;> linarith

theorem pad_iff {a : ℕ} {δ : ℝ} {z : ℤ → ℤ}
    (h : ∀ x : ℤ, |(z x : ℝ) - (x:ℝ)| ≤ δ * exp a) (hδ : 0 ≤ δ) (plus : Bool) (x : ℤ) :
    x ∈ pad a δ z plus ↔ z x ∈ halo a (if plus then δ else -δ) := by
  rw [pad, mem_filter]
  refine ⟨And.right, fun hx ↦ ⟨?_, hx⟩⟩
  apply move_halo hx (δ := δ)
  · rw [abs_sub_comm]; exact h x
  · cases plus <;> simp <;> linarith

theorem pads {a : ℕ} {δ : ℝ} {z : ℤ → ℤ}
    (h : ∀ x : ℤ, |(z x : ℝ) - (x:ℝ)| ≤ δ * exp a) (hδ : 0 ≤ δ) :
    pad a δ z false ⊆ block a ∧ block a ⊆ pad a δ z true ∧ Zone a δ z (block a) ∧
    ∀ plus, Zone a δ z (pad a δ z plus) := by
  have hl : pad a δ z false ⊆ block a := by
    intro x hx
    rw [pad_iff h hδ] at hx
    rw [← halo_zero]
    apply move_halo hx (δ := δ)
    · rw [abs_sub_comm]; exact h x
    · simp
  have hu : block a ⊆ pad a δ z true := by
    intro x hx
    rw [← halo_zero] at hx
    rw [pad_iff h hδ]
    exact move_halo hx (h x) (by simp)
  have hi (plus : Bool) : halo a (-2*δ) ⊆ pad a δ z plus := by
    intro x hx
    rw [pad_iff h hδ]
    apply move_halo hx (h x)
    cases plus <;> simp <;> linarith
  exact ⟨hl, hu, ⟨h, (hi false).trans hl, hu.trans (filter_subset _ _)⟩,
    fun plus ↦ ⟨h, hi plus, filter_subset _ _⟩⟩

theorem rate_bound {a : ℕ} {d : ℝ} {x : ℤ} {δ : ℝ} (hd : 0 < d) (hδ : δ ≤ 1/1000)
    (hx : x ∈ halo a (4*δ)) :
    rate a d x ∈ Set.Icc 0 (2*Real.sqrt a * exp (-(a:ℝ)/2) / d) := by
  have ht : (x:ℝ) ≤ (x.toNat:ℝ) := by exact_mod_cast Int.self_le_toNat x
  have he : exp a ≤ 4 * ((x.toNat:ℝ) + 1) := by
    linarith only [ht, (mem_halo.mp hx).1, exp_pos (a:ℝ),
      mul_le_mul_of_nonneg_right hδ (exp_pos (a:ℝ)).le]
  have hr : refZ x ≤ 2 * exp (-(a:ℝ)/2) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    apply le_of_mul_le_mul_left _ (exp_pos (a:ℝ))
    rw [mul_pow, sq (exp _), ← exp_add, mul_left_comm (exp (a:ℝ)) (2^2), ← exp_add,
      show (a:ℝ) + (-(a:ℝ)/2 + -(a:ℝ)/2) = 0 by ring, exp_zero]
    refine (mul_le_mul_of_nonneg_right he (sq_nonneg _)).trans ?_
    unfold refZ
    linarith only [ref_sq x.toNat]
  unfold rate
  refine ⟨div_nonneg (mul_nonneg (sqrt_nonneg _) (refZ_pos x).le) hd.le, ?_⟩
  rw [mul_assoc 2, mul_left_comm 2]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hr (sqrt_nonneg _)) hd.le

open scoped Classical in
/-- For each shift, every eligible `y` gives a distinct `x = y - i` in `U`.
Counting first by `x` lets us apply the bound over one period. -/
private lemma count_shifts {P : ℕ} {E : ℤ → Prop} {C U : Finset ℤ} {q : ℝ}
    (hP : 0 < P) (hu : ∀ y ∈ C, ∀ i ∈ range P, y - i ∈ U)
    (hc : ∀ x : ℤ, (pcount P E x : ℝ) ≤ q * P) :
    (#(C.filter E):ℝ) ≤ #U * q := by
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hP : 0 < (P:ℝ))
  calc
    _ = ∑ _i ∈ range P, (#(C.filter E):ℝ) := by
      rw [sum_const, nsmul_eq_mul, card_range, mul_comm]
    _ ≤ ∑ i ∈ range P, (#(U.filter fun x ↦ E (x + i)):ℝ) := by
      refine sum_le_sum fun i hi ↦ Nat.cast_le.mpr ?_
      apply card_le_card_of_injOn (fun y : ℤ ↦ y - i)
      · intro y hy
        obtain ⟨hy, hE⟩ := mem_filter.mp hy
        exact mem_filter.mpr ⟨hu y hy i hi, by simpa using hE⟩
      · exact fun _ _ _ _ h ↦ sub_left_inj.mp h
    _ = ∑ x ∈ U, (pcount P E x : ℝ) := by
      simp only [← sum_boole]
      rw [sum_comm]
      refine sum_congr rfl fun x _ ↦ ?_
      rw [sum_boole]
      simp [pcount, filter_image, card_image_of_injective _ Nat.cast_injective]
    _ ≤ ∑ _x ∈ U, q * P := sum_le_sum fun x _ ↦ hc x
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_assoc]

open scoped Classical in
/-- All backward shifts of the halo fit in the integer window `[-P, 4 exp a)`. -/
private lemma count_halo {a P : ℕ} {E : ℤ → Prop} {C : Finset ℤ} {δ q : ℝ}
    (hP : 0 < P) (hδ : δ ≤ 1/1000) (hC : C ⊆ halo a (2*δ)) (hq : 0 ≤ q)
    (hc : ∀ x : ℤ, (pcount P E x : ℝ) ≤ q * P) :
    (#(C.filter E):ℝ) ≤ 5 * (exp a + P) * q := by
  let U := Ico (-(P:ℤ)) ⌈4 * exp a⌉
  have hU : (#U:ℝ) ≤ 5 * (exp a + P) := by
    dsimp [U]
    rw [Int.card_Ico, sub_neg_eq_add, ← Int.cast_natCast,
      Int.toNat_of_nonneg (add_nonneg (Int.ceil_nonneg (by positivity)) (Int.natCast_nonneg P)),
      Int.cast_add, Int.cast_natCast]
    linarith only [Int.ceil_lt_add_one (4 * exp a), one_le_exp (Nat.cast_nonneg a),
      Nat.cast_nonneg (α := ℝ) P]
  refine (count_shifts hP ?_ hc).trans (mul_le_mul_of_nonneg_right hU hq)
  intro y hy i hi
  obtain ⟨hl, hu⟩ := mem_halo.mp (hC hy)
  have hd := mul_le_mul_of_nonneg_right hδ (exp_pos (a:ℝ)).le
  rw [exp_add] at hu
  rw [mem_Ico, Int.lt_ceil, Int.cast_sub, Int.cast_natCast]
  constructor
  · have hy0 : (0:ℝ) ≤ y := by linarith only [hl, hd, exp_pos (a:ℝ)]
    have hy0' : 0 ≤ y := by exact_mod_cast hy0
    have hi' := mem_range.mp hi
    omega
  · linarith only [hu, hd, exp_pos (a:ℝ), Nat.cast_nonneg (α := ℝ) i,
      mul_le_mul_of_nonneg_left exp_one_lt_three.le (exp_pos (a:ℝ)).le]

theorem rect_upper : RectUpper := by
  classical
  intro a b P n S T E z w d f δ A hab hP hδ hsmall hd hf hA hz hw hc
  have hC : cells n S T ⊆ halo a (2*δ) := fun _ hx ↦ hz.outer (mem_cells.mp hx).1
  have hcount := count_halo (E := E) hP hsmall hC (show 0 ≤ A*d*f by positivity)
    (fun x ↦ (hc x).trans_eq (by ring))
  have ho : (ords a b:ℝ) ≤ 2 := by unfold ords; split <;> norm_num
  have hroom : 2*δ + δ ≤ 4*δ := by linarith only [hδ]
  have hsqrt : √(a:ℝ) * √(b:ℝ) ≤ (b:ℝ) :=
    (mul_le_mul_of_nonneg_right (sqrt_le_sqrt (Nat.cast_le.mpr hab))
      (sqrt_nonneg _)).trans_eq (mul_self_sqrt (Nat.cast_nonneg _))
  let R (k : ℕ) (t : ℝ) := 2 * √(k:ℝ) * exp (-(k:ℝ)/2) / t
  calc
    _ ≤ (ords a b:ℝ) * ∑ _x ∈ (cells n S T).filter E, R a d * R b f := by
      unfold rect
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun x hx ↦ ?_) (Nat.cast_nonneg _)
      obtain ⟨hx, hn⟩ := mem_cells.mp (mem_filter.mp hx).1
      have ha := rate_bound hd hsmall (move_halo (hz.outer hx) (hz.close x) hroom)
      have hb := rate_bound hf hsmall (move_halo (hw.outer hn) (hw.close (n-x)) hroom)
      exact mul_le_mul ha.2 hb.2 hb.1 (ha.1.trans ha.2)
    _ ≤ 2 * (5 * (exp a + P) * (A*d*f) * (R a d * R b f)) := by
      rw [sum_const, nsmul_eq_mul]
      dsimp [R]
      exact mul_le_mul ho (mul_le_mul_of_nonneg_right hcount (by positivity))
        (by positivity) (by norm_num)
    _ = 40 * A * (√(a:ℝ) * √(b:ℝ)) * (exp a + P) * exp (-((a:ℝ)+b)/2) := by
      dsimp [R]
      rw [show -((a:ℝ)+b)/2 = -(a:ℝ)/2 + -(b:ℝ)/2 by ring, exp_add]
      field_simp
      ring
    _ ≤ _ := by gcongr; norm_num

end
end Erdos66
