import Submission.Proof.TorusMasks
import Mathlib

/-! # Half-open boxes, literal address traces, and simultaneous approximation -/

namespace Erdos138.GuideDetector

open Finset

/-- The unique index of the half-open interval containing `{x}`. -/
noncomputable def cell {B : ℕ} (hB : 0<B) (x : ℝ) : Fin B :=
  ⟨⌊(B:ℝ)*Int.fract x⌋₊, (Nat.floor_lt (mul_nonneg (Nat.cast_nonneg _) (Int.fract_nonneg _))).mpr
    (by simpa using mul_lt_mul_of_pos_left (Int.fract_lt_one x) (Nat.cast_pos.mpr hB : 0<(B:ℝ)))⟩

abbrev Box (n B : ℕ) := Fin n → Fin B

/-- A trace records addresses, not already colored bits. -/
noncomputable def trace {n B : ℕ} (hB : 0<B) (l : ℕ) (x y : Fin n → ℝ) (j : Fin l) : Box n B :=
  fun i ↦ cell hB (x i + (j.val:ℝ)*y i)

/-- Decode the greatest lower grid threshold, with equality on its right-hand cell. -/
private noncomputable def decode {B : ℕ} (hB : 0<B) (a : Fin B → Ordering) : Fin B :=
  ⟨(univ.sup fun r : Fin B ↦ if a r = .lt then 0 else r.val) % B, Nat.mod_lt _ hB⟩

private theorem decode_eq {B : ℕ} (hB : 0<B) (x : ℝ) :
    decode hB (fun r : Fin B ↦ compare (Int.fract x) ((r.val:ℝ)/B)) = cell hB x := by
  have hR : (0:ℝ)<B := Nat.cast_pos.mpr hB
  let a := fun r : Fin B ↦ compare (Int.fract x) ((r.val:ℝ)/B)
  have h (r : Fin B) : a r ≠ .lt ↔ r.val ≤ (cell hB x).val := by
    rw [show a r ≠ .lt ↔ (r.val:ℝ)/B ≤ Int.fract x from compare_ge_iff_ge,
      div_le_iff₀ hR, mul_comm]
    exact (Nat.le_floor_iff (mul_nonneg hR.le (Int.fract_nonneg _))).symm
  have he : (univ.sup fun r : Fin B ↦ if a r = .lt then 0 else r.val) = (cell hB x).val := by
    apply le_antisymm
    · apply Finset.sup_le; intro r _; split_ifs with hr
      · exact Nat.zero_le _
      · exact (h r).mp hr
    · apply le_sup_of_le (mem_univ (cell hB x)); rw [if_neg ((h _).mpr le_rfl)]
  apply Fin.ext
  change (univ.sup fun r : Fin B ↦ if a r = .lt then 0 else r.val) % B = (cell hB x).val
  rw [he, Nat.mod_eq_of_lt (cell hB x).isLt]

/-- Every box coloring is literally a three-way cut readout in the original torus library. -/
noncomputable def gridReadout {n B : ℕ} (hB : 0<B) (H : Box n B → Fin 2)
    (a : Fin n → Fin B → Ordering) : Fin 2 := H fun i ↦ decode hB (a i)

/-- Uniform skew language of the coloring induced by any grid table, hence also
that of the detector. The phases may depend arbitrarily on coordinates. -/
theorem card_skewMasks_grid {n B k : ℕ} (hB : 0<B) (H : Box n B → Fin 2)
    (α φ : Fin n → ℝ) (w : Fin k → ℕ) :
    (Torus.skewMasks (fun u ↦ H (fun i ↦ cell hB (α i*(u:ℝ)+φ i))) w).card ≤
      (2*k*(k+1)*(B+1)+1)^(2*n) := by
  let cut (_ : Fin n) (r : Fin B) : ℝ := (r.val:ℝ)/B
  have he (u : ℕ) : Torus.rotationGuide α φ cut (gridReadout hB H) u =
      H (fun i ↦ cell hB (α i*(u:ℝ)+φ i)) := by
    apply congrArg H; funext i; exact decode_eq _ _
  rw [←funext he]
  exact Torus.card_skewMasks_rotationGuide ..

/-- Finite library of all **ordered box addresses**, for all starts and steps. -/
theorem trace_library {n B : ℕ} (hB : 0<B) (l : ℕ) :
    ∃ L : Finset (Fin l → Box n B), L.card ≤ (2*l*(l+1)*(B+1)+1)^(2*n) ∧
      ∀ x y : Fin n → ℝ, trace hB l x y ∈ L := by
  classical
  obtain ⟨M,hm,hmem⟩ := Torus.fractional_affine_library (k:=l) (fun _ ↦ 0) (fun r : Fin B ↦ (r.val:ℝ)/B)
  let rd (z : Fin n → Fin l → Fin B → Ordering) (j : Fin l) (i : Fin n) := decode hB (z i j)
  refine ⟨(Fintype.piFinset fun _ : Fin n ↦ M).image rd, card_image_le.trans ?_, fun x y ↦ ?_⟩
  · simp only [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
    exact (Nat.pow_le_pow_left hm n).trans_eq (pow_mul ..).symm
  · let z := fun i (j : Fin l) (r : Fin B) ↦ compare (Int.fract (x i + (j.val:ℝ)*y i)) ((r.val:ℝ)/B)
    refine mem_image.mpr ⟨z, Fintype.mem_piFinset.mpr (fun i ↦ ?_), ?_⟩
    · simpa [z] using hmem (x i) (y i)
    · funext j i; exact decode_eq hB _

/-- Equality of cell names gives strict separation of fractional parts by less than one cell. -/
theorem cell_close {B : ℕ} {hB : 0<B} {u v : ℝ} (he : cell hB u = cell hB v) :
    (B:ℝ)*|Int.fract u - Int.fract v| < 1 := by
  have hR : (0:ℝ)<B := Nat.cast_pos.mpr hB
  have hu := Nat.floor_le (mul_nonneg hR.le (Int.fract_nonneg u))
  have hv := Nat.floor_le (mul_nonneg hR.le (Int.fract_nonneg v))
  have hu' := Nat.lt_floor_add_one ((B:ℝ)*Int.fract u)
  have hv' := Nat.lt_floor_add_one ((B:ℝ)*Int.fract v)
  have e := congrArg Fin.val he
  change ⌊(B:ℝ)*Int.fract u⌋₊ = ⌊(B:ℝ)*Int.fract v⌋₊ at e
  rw [e] at hu hu'
  rw [←abs_of_pos hR, ←abs_mul, abs_lt]; constructor <;> linarith

/-- On any subarc of signed length at most half a turn, a same-cell pair is
separated by strictly less than one mesh in the unwrapped coordinate too. -/
theorem cell_close_unwrapped {B : ℕ} {hB : 0<B} {u v : ℝ} (he : cell hB u = cell hB v)
    (hh : |u-v| ≤ 1/2) : (B:ℝ)*|u-v| < 1 := by
  have hc := cell_close he
  have hn : ‖((u-v : ℝ) : UnitAddCircle)‖ = |u-v| :=
    (AddCircle.norm_coe_eq_abs_iff (1:ℝ) (by norm_num : (1:ℝ) ≠ 0)).mpr (by simpa using hh)
  rw [UnitAddCircle.norm_eq] at hn
  have h := round_le (u-v) (⌊u⌋-⌊v⌋)
  rw [hn] at h
  have hid : u-v-((⌊u⌋-⌊v⌋:ℤ):ℝ) = Int.fract u - Int.fract v := by unfold Int.fract; push_cast; ring
  rw [hid] at h
  exact (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans_lt hc

/-- One moving coordinate suffices. We do not demand the other coordinates
be in general position, or even that they vary. -/
theorem injective_trace {n B l : ℕ} {hB : 0<B} {y : Fin n → ℝ} (i : Fin n)
    (lo : 1 ≤ (B:ℝ)*|y i|) (hi : (l:ℝ)*|y i| ≤ 1/2) (x : Fin n → ℝ) :
    Function.Injective (trace hB l x y) := by
  intro a b hab
  by_contra! hn
  wlog hlt : a < b generalizing a b
  · exact this (a:=b) (b:=a) hab.symm hn.symm (lt_of_le_of_ne (le_of_not_gt hlt) hn.symm)
  have hba : (1:ℝ) ≤ (b.val:ℝ)-a.val := by
    have hh : (a.val:ℝ)+1 ≤ b.val := by exact_mod_cast (show a.val+1 ≤ b.val from hlt)
    linarith
  have hbl : (b.val:ℝ)-(a.val:ℝ) ≤ l := by
    have hbr : (b.val:ℝ) ≤ l := by exact_mod_cast b.isLt.le
    linarith [Nat.cast_nonneg (α:=ℝ) a.val]
  have hid : |(x i+(b.val:ℝ)*y i)-(x i+(a.val:ℝ)*y i)| = ((b.val:ℝ)-(a.val:ℝ))*|y i| := by
    rw [show (x i+(b.val:ℝ)*y i)-(x i+(a.val:ℝ)*y i) = ((b.val:ℝ)-(a.val:ℝ))*y i by ring,
      abs_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤ b.val-a.val)]
  have hs := @cell_close_unwrapped B hB _ _ (congrFun hab.symm i) (by
    rw [hid]
    exact (mul_le_mul_of_nonneg_right hbl (abs_nonneg _)).trans hi)
  rw [hid] at hs
  have hh : |y i| ≤ ((b.val:ℝ)-(a.val:ℝ))*|y i| := by
    simpa using mul_le_mul_of_nonneg_right hba (abs_nonneg (y i))
  exact lo.not_gt ((mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)).trans_lt hs)

/-- Pigeonhole form of simultaneous Dirichlet, with a common denominator and
explicit integer lifts, uniform in every real coordinate. -/
theorem simultaneous {n B : ℕ} (hB : 0<B) (θ : Fin n → ℝ) :
    ∃ q : ℕ, 0<q ∧ q≤B^n ∧ ∃ z : Fin n → ℤ, ∀ i, (B:ℝ)*|(q:ℝ)*θ i - z i| < 1 := by
  classical
  let f (a : Fin (B^n+1)) (i : Fin n) := cell hB ((a.val:ℝ)*θ i)
  obtain ⟨a,b,hab,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  wlog hlt : a < b generalizing a b
  · exact this b a hab.symm he.symm (lt_of_le_of_ne (le_of_not_gt hlt) hab.symm)
  have hn : a.val < b.val := hlt
  refine ⟨b.val-a.val, Nat.sub_pos_of_lt hn, (Nat.sub_le ..).trans (by have := b.isLt; omega),
    fun i ↦ ⌊(b.val:ℝ)*θ i⌋-⌊(a.val:ℝ)*θ i⌋, fun i ↦ ?_⟩
  have hid : ((b.val-a.val:ℕ):ℝ)*θ i - ((⌊(b.val:ℝ)*θ i⌋-⌊(a.val:ℝ)*θ i⌋:ℤ):ℝ) =
      Int.fract ((b.val:ℝ)*θ i) - Int.fract ((a.val:ℝ)*θ i) := by
    rw [Nat.cast_sub hn.le]; unfold Int.fract; push_cast; ring
  rw [hid]
  exact cell_close (congrFun he.symm i)

end Erdos138.GuideDetector
