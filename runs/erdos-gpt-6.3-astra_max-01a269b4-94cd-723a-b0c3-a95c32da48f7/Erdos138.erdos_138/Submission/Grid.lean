import Mathlib

/-!
# Counting grid paths on a torus

In one coordinate, scale by `M` and lift to the line. An index `s` minimizing
the fractional part makes every floor difference from `s` a function of the
slope alone. On a bounded slope interval these differences, with signs adjusted,
form a chain: their sum determines them all. This gives a short code even for
slopes exactly at discontinuities of the floor functions.
-/

namespace E138
open Finset

noncomputable def box {D : ℕ} (M : ℕ) (x : Fin D → ℝ) : Fin D → ℤ :=
  fun j => ⌊(M : ℝ) * Int.fract (x j)⌋

noncomputable def gridPath {D : ℕ} (M q : ℕ) (x y : Fin D → ℝ) : Fin q → Fin D → ℤ :=
  fun i => box M (fun j => x j + (i.val : ℝ) * y j)

def nearPeriod {D : ℕ} (M q : ℕ) (y : Fin D → ℝ) : Prop :=
  ∀ j, ∃ z : ℤ, |(q : ℝ) * y j - (z : ℝ)| * (M : ℝ) ≤ 1

namespace Grid

noncomputable section

variable {q M L : ℕ}

/-- Candidate displacement of the lifted floor from time `s` to time `i`. -/
def step (s i : Fin q) (u : ℝ) : ℤ :=
  ⌊((i.val : ℝ) - s.val) * u⌋

/-- Reverse the sign to the left of `s`, so all displacements are increasing. -/
def oriented (s i : Fin q) (u : ℝ) : ℤ :=
  if s.val ≤ i.val then step s i u else -step s i u

theorem oriented_mono (s i : Fin q) : Monotone (oriented s i) := by
  intro u v huv
  unfold oriented step
  split
  · rename_i h
    exact Int.floor_mono (mul_le_mul_of_nonneg_left huv (sub_nonneg.mpr (by exact_mod_cast h)))
  · rename_i h
    exact neg_le_neg (Int.floor_mono (mul_le_mul_of_nonpos_left huv
      (sub_nonpos.mpr (by exact_mod_cast le_of_not_ge h))))

/-- A scalar rank for the vector of signed displacements. -/
def height (s : Fin q) (u : ℝ) : ℤ := ∑ i, oriented s i u

theorem height_mono (s : Fin q) : Monotone (height s) :=
  fun _ _ h => sum_le_sum fun i _ => oriented_mono s i h

theorem step_eq_of_height_eq {s : Fin q} {u v : ℝ} (h : height s u = height s v)
    (i : Fin q) : step s i u = step s i v := by
  have he : oriented s i u = oriented s i v := by
    rcases le_total u v with huv | hvu
    · exact (sum_eq_sum_iff_of_le (s := univ) (fun j _ => oriented_mono s j huv)).mp
        h i (mem_univ i)
    · exact ((sum_eq_sum_iff_of_le (s := univ) (fun j _ => oriented_mono s j hvu)).mp
        h.symm i (mem_univ i)).symm
  by_cases hi : s.val ≤ i.val <;> simpa [oriented, hi] using he

theorem oriented_width (s i : Fin q) (b : ℝ) :
    oriented s i (b + 1) - oriented s i (b - 1) ≤ 2 * q := by
  have h : step s i (b + 1) = step s i (b - 1) + 2 * ((i.val : ℤ) - s.val) := by
    unfold step
    rw [← Int.floor_add_intCast]
    congr 1
    push_cast
    ring
  unfold oriented
  split <;> omega

theorem height_width (s : Fin q) (b : ℝ) :
    height s (b + 1) - height s (b - 1) < (((q+1)^3 : ℕ) : ℤ) := by
  calc
    _ = ∑ i, (oriented s i (b + 1) - oriented s i (b - 1)) :=
      (sum_sub_distrib _ _).symm
    _ ≤ ∑ _i : Fin q, (2 * q : ℤ) := sum_le_sum fun i _ => oriented_width s i b
    _ = (q : ℤ) * (2 * q) := by simp
    _ < _ := by
      push_cast
      nlinarith [show 0 ≤ (q : ℤ) ^ 3 by positivity]

/-- Decode a slope using the height above the left endpoint of `[b-1,b+1]`.
The choice on unused codes does not matter. -/
def slope (s : Fin q) (b : ℝ) (a : Fin ((q+1)^3)) : ℝ :=
  Function.invFun (height s) (height s (b - 1) + a.val)

theorem exists_slope (s : Fin q) {b u : ℝ} (hu : |u - b| ≤ 1) :
    ∃ a : Fin ((q+1)^3), ∀ i, step s i (slope s b a) = step s i u := by
  obtain ⟨h₁, h₂⟩ := abs_le.mp hu
  have hlo := height_mono s (show b - 1 ≤ u by linarith)
  have hhi := height_mono s (show u ≤ b + 1 by linarith)
  have hlt := (sub_le_sub_right hhi (height s (b - 1))).trans_lt (height_width s b)
  let a : Fin ((q+1)^3) := ⟨_, (Int.toNat_lt (sub_nonneg.mpr hlo)).mpr hlt⟩
  have ha : (a.val : ℤ) = height s u - height s (b - 1) :=
    Int.toNat_of_nonneg (sub_nonneg.mpr hlo)
  refine ⟨a, step_eq_of_height_eq ?_⟩
  unfold slope
  rw [ha, add_sub_cancel]
  exact Function.apply_invFun_apply

/-- One coordinate of a box. -/
def cell (M : ℕ) (x : ℝ) : ℤ := ⌊(M : ℝ) * Int.fract x⌋

theorem cell_bounds (hM : 0 < M) (x : ℝ) : 0 ≤ cell M x ∧ cell M x < (M : ℤ) := by
  have h : 0 < (M : ℝ) := by exact_mod_cast hM
  refine ⟨Int.floor_nonneg.mpr (mul_nonneg h.le (Int.fract_nonneg x)), Int.floor_lt.mpr ?_⟩
  push_cast
  exact mul_lt_of_lt_one_right h (Int.fract_lt_one x)

theorem cell_eq_mod (hM : 0 < M) (x : ℝ) : cell M x = ⌊(M : ℝ) * x⌋ % (M : ℤ) := by
  obtain ⟨h₁, h₂⟩ := cell_bounds hM x
  calc
    cell M x = cell M x % (M : ℤ) := (Int.emod_eq_of_lt h₁ h₂).symm
    _ = _ := by
      rw [cell, Int.fract, mul_sub,
        show (M : ℝ) * ⌊x⌋ = (((M : ℤ) * ⌊x⌋ : ℤ) : ℝ) by simp,
        Int.floor_sub_intCast, Int.sub_mul_emod_self_left]

/-- Subtracting an arbitrary integer from the unscaled slope before lifting
has no effect after reduction modulo `M`. -/
theorem cell_lift (hM : 0 < M) (x y : ℝ) (k : ℤ) (i : Fin q) :
    cell M (x + (i.val : ℝ) * y) =
      ⌊(M : ℝ) * x + (i.val : ℝ) * (M * (y - k))⌋ % (M : ℤ) := by
  have he : (M : ℝ) * x + (i.val : ℝ) * (M * (y - k)) =
      (M : ℝ) * (x + (i.val : ℝ) * y) - (((M : ℤ) * (i.val * k) : ℤ) : ℝ) := by
    push_cast
    ring
  rw [cell_eq_mod hM, he, Int.floor_sub_intCast, Int.sub_mul_emod_self_left]

theorem floor_sub_of_fract_le {x y : ℝ} (h : Int.fract x ≤ Int.fract y) :
    ⌊y - x⌋ = ⌊y⌋ - ⌊x⌋ := by
  have hx := Int.fract_nonneg x
  have hy := Int.fract_lt_one y
  unfold Int.fract at h hx hy
  rw [Int.floor_eq_iff, Int.cast_sub]
  constructor <;> linarith

/-- Choosing a point with smallest fractional part removes the unknown intercept
from all the floor differences. -/
theorem exists_origin [Nonempty (Fin q)] (X u : ℝ) :
    ∃ s : Fin q, ∀ i, step s i u = ⌊X + (i.val : ℝ) * u⌋ - ⌊X + (s.val : ℝ) * u⌋ := by
  obtain ⟨s, hs⟩ := Finite.exists_min (fun i : Fin q => Int.fract (X + (i.val : ℝ) * u))
  refine ⟨s, fun i => ?_⟩
  simpa only [step, sub_mul, add_sub_add_left_eq_sub] using floor_sub_of_fract_le (hs i)

/-- The slope `y` is approximated by a rational with denominator `L` to within
one grid cell. We use `L = M` for arbitrary slopes and `L = q` near a period. -/
def Approx (M L : ℕ) (y : ℝ) : Prop :=
  ∃ z : ℤ, |(L : ℝ) * y - z| * M ≤ L

theorem approx_self (M : ℕ) (y : ℝ) : Approx M M y := by
  refine ⟨⌊(M : ℝ) * y⌋, ?_⟩
  rw [Int.self_sub_floor, abs_of_nonneg (Int.fract_nonneg _)]
  simpa using mul_le_mul_of_nonneg_right (Int.fract_lt_one ((M : ℝ) * y)).le
    (Nat.cast_nonneg M)

/-- Reduce the approximating numerator modulo `L`, shifting `y` by an integer. -/
theorem exists_interval (hL : 0 < L) {y : ℝ} (hy : Approx M L y) :
    ∃ (r : Fin L) (k : ℤ), |(M : ℝ) * (y - k) - (M : ℝ) * r.val / L| ≤ 1 := by
  obtain ⟨z, hz⟩ := hy
  have hLz : 0 < (L : ℤ) := by exact_mod_cast hL
  have hLr : 0 < (L : ℝ) := by exact_mod_cast hL
  have h₀ := Int.emod_nonneg z hLz.ne'
  let r : Fin L := ⟨_, (Int.toNat_lt h₀).mpr (Int.emod_lt_of_pos z hLz)⟩
  let k := z / (L : ℤ)
  have hr : (r.val : ℤ) = z % (L : ℤ) := Int.toNat_of_nonneg h₀
  have hzk : (z : ℝ) = (r.val : ℝ) + (L : ℝ) * k := by
    have h : (r.val : ℤ) + (L : ℤ) * k = z := by rw [hr]; exact Int.emod_add_mul_ediv _ _
    exact_mod_cast h.symm
  refine ⟨r, k, le_of_mul_le_mul_right ?_ hLr⟩
  have he : ((M : ℝ) * (y - k) - (M : ℝ) * r.val / L) * L = ((L : ℝ) * y - z) * M := by
    rw [sub_mul, div_mul_cancel₀ _ hLr.ne', hzk]
    ring
  calc
    _ = |((M : ℝ) * (y - k) - (M : ℝ) * r.val / L) * L| := by rw [abs_mul, abs_of_pos hLr]
    _ = |(L : ℝ) * y - z| * M := by rw [he, abs_mul, abs_of_nonneg (show 0 ≤ (M : ℝ) by positivity)]
    _ ≤ 1 * (L : ℝ) := by rwa [one_mul]

/-- Per-coordinate data besides the value at a known point: the numerator,
index of the known point, origin and height offset. -/
abbrev Code (L q : ℕ) := Fin L × Fin q × Fin q × Fin ((q+1)^3)

def decode (M : ℕ) (v : ℤ) (c : Code L q) (i : Fin q) : ℤ :=
  let (r, h, s, a) := c
  let u := slope s ((M : ℝ) * r.val / L) a
  (v + (step s i u - step s h u)) % (M : ℤ)

theorem exists_code (hM : 0 < M) (hL : 0 < L) (x y : ℝ) (hy : Approx M L y) (h : Fin q) :
    ∃ c : Code L q, ∀ i, decode M (cell M (x + (h.val : ℝ) * y)) c i =
      cell M (x + (i.val : ℝ) * y) := by
  let : Nonempty (Fin q) := ⟨h⟩
  obtain ⟨r, k, hk⟩ := exists_interval hL hy
  obtain ⟨s, hs⟩ := exists_origin (q := q) ((M : ℝ) * x) (M * (y - k))
  obtain ⟨a, ha⟩ := exists_slope s hk
  refine ⟨(r, h, s, a), fun i => ?_⟩
  dsimp only [decode]
  rw [ha i, ha h, cell_lift hM x y k h, cell_lift hM x y k i, Int.emod_add_emod, hs i, hs h]
  congr 1
  ring

theorem card_code (L q : ℕ) : Fintype.card (Code L q) ≤ (q+1)^5 * L := by
  simp only [Code, Fintype.card_prod, Fintype.card_fin]
  calc
    _ ≤ L * ((q+1) * ((q+1) * (q+1)^3)) := by gcongr <;> omega
    _ = _ := by ring

/-- Take one code per coordinate and a single known point in the path. The
parameter type `P` indexes the allowed known points. -/
theorem code_family (D q : ℕ) (hM : 0 < M) (hL : 0 < L) {P : Type} [Fintype P]
    (point : P → Fin D → ℤ) :
    ∃ A : Finset (Fin q → Fin D → ℤ), #A ≤ ((q+1)^5 * L)^D * Fintype.card P ∧
      ∀ x y, (∀ j, Approx M L (y j)) →
        (∃ h p, gridPath M q x y h = point p) → gridPath M q x y ∈ A := by
  classical
  let unpack : (Fin D → Code L q) × P → Fin q → Fin D → ℤ :=
    fun c i j => decode M (point c.2 j) (c.1 j) i
  refine ⟨univ.image unpack, ?_, ?_⟩
  · apply card_image_le.trans
    rw [card_univ, Fintype.card_prod, Fintype.card_pi_const]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (card_code L q) D)
  · rintro x y hy ⟨h, p, hp⟩
    choose c hc using fun j => exists_code hM hL (x j) (y j) (hy j) h
    refine mem_image.mpr ⟨(c, p), mem_univ _, ?_⟩
    funext i j
    dsimp only [unpack]
    rw [← hp]
    exact hc j i

theorem box_fin {D : ℕ} (hM : 0 < M) (x : Fin D → ℝ) :
    ∃ v : Fin D → Fin M, box M x = fun j => ((v j).val : ℤ) := by
  have hc : ∀ j, 0 ≤ box M x j ∧ box M x j < (M : ℤ) := fun j => cell_bounds hM (x j)
  refine ⟨fun j => ⟨_, (Int.toNat_lt (hc j).1).mpr (hc j).2⟩, ?_⟩
  exact funext fun j => (Int.toNat_of_nonneg (hc j).1).symm

end
end Grid

open Grid

/-- An arbitrary path can use its initial box as the known point, and take
`M` as the denominator in each coordinate. -/
theorem gridPath_bound (D M q : ℕ) (hM : 0 < M) (hq : 0 < q) :
    ∃ A : Finset (Fin q → Fin D → ℤ), #A ≤ (q+1)^(80*(D+1)) * M^(2*D) ∧
      ∀ x y, gridPath M q x y ∈ A := by
  obtain ⟨A, hA, cover⟩ := code_family D q hM hM
    (fun (v : Fin D → Fin M) j => ((v j).val : ℤ))
  refine ⟨A, ?_, ?_⟩
  · rw [Fintype.card_pi_const, Fintype.card_fin, mul_pow, ← pow_mul, mul_assoc,
      ← pow_add, ← two_mul] at hA
    exact hA.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Nat.succ_pos q) (by omega)))
  · intro x y
    apply cover x y (fun j => approx_self M (y j))
    exact ⟨⟨0, hq⟩, box_fin hM _⟩

/-- When `v` is known and `q` is a near period, neither the known point nor
the slope codes require a factor of `M`. -/
theorem gridPath_near_bound (D M q : ℕ) (hM : 0 < M) (hq : 0 < q) (v : Fin D → ℤ) :
    ∃ A : Finset (Fin q → Fin D → ℤ), #A ≤ (q+1)^(80*(D+1)) ∧
      ∀ x y, nearPeriod M q y → (∃ i, gridPath M q x y i = v) → gridPath M q x y ∈ A := by
  obtain ⟨A, hA, cover⟩ := code_family D q hM hq (fun _ : Unit => v)
  refine ⟨A, ?_, ?_⟩
  · rw [Fintype.card_unit, mul_one] at hA
    calc
      #A ≤ ((q+1)^5 * q)^D := hA
      _ ≤ ((q+1)^5 * (q+1))^D := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.le_succ q)) _
      _ = (q+1)^(6*D) := by rw [← pow_succ, ← pow_mul]
      _ ≤ _ := Nat.pow_le_pow_right (Nat.succ_pos q) (by omega)
  · rintro x y hy ⟨h, hv⟩
    refine cover x y (fun j => ?_) ⟨h, (), hv⟩
    obtain ⟨z, hz⟩ := hy j
    exact ⟨z, hz.trans (by exact_mod_cast Nat.succ_le_of_lt hq)⟩

end E138
