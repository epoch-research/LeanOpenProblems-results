import Submission.W.Tree

/-! Shifted square grids with two interlaced sequences of scales. -/
noncomputable section
namespace Erdos104.W
open Erdos104 D A M

namespace MeshAux
open Finset

/-- The two origins differ by half a pitch. -/
def shift (s : Bool) : ℝ := if s then 1/2 else 0

def tick (p : ℝ) (s : Bool) (x : ℝ) : ℤ := ⌊x/p + shift s⌋

def offset (n : ℕ) (s : Bool) : ℤ := if s then ↑(n/2) else 0

variable {n : ℕ} {p : ℝ}

/-- For odd subdivision ratios the shift correction is an integer, so
    the parent can be recovered from the child index by integer division. -/
lemma parent (hn : Odd n) (p : ℝ) (s : Bool) (x : ℝ) :
    tick p s x = (tick (p/n) s x + offset n s) / (n : ℤ) := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn.pos
  have hs : shift s + (offset n s : ℝ) = shift s * n := by
    cases s
    · simp [shift, offset]
    · obtain ⟨k,rfl⟩ := hn
      simp only [shift, offset, if_true, show (2*k+1)/2 = k by omega]
      push_cast
      ring
  unfold tick
  rw [← Int.floor_add_intCast, ← Int.floor_div_natCast, div_div_eq_mul_div,
    ← div_mul_eq_mul_div, add_assoc, hs, ← add_mul, mul_div_cancel_right₀ _ hn'.ne']

/-- The possible children of a given index form a translate of `[0,n)`. -/
def children (n : ℕ) (s : Bool) (k : ℤ) : Finset ℤ :=
  let a := k*n - offset n s
  Ico a (a+n)

lemma card_children (n : ℕ) (s : Bool) (k : ℤ) : (children n s k).card = n := by
  simp [children, Int.card_Ico]

lemma mem_children (hn : Odd n) {s : Bool} {x y : ℝ} (h : tick p s y = tick p s x) :
    tick (p/n) s y ∈ children n s (tick p s x) := by
  rw [parent hn p s y] at h
  obtain ⟨hl,hu⟩ := (Int.ediv_eq_iff_of_pos (Int.natCast_pos.mpr hn.pos)).mp h
  simp only [children, mem_Ico]
  omega

abbrev Shifts := Bool × Bool

def label (p : ℝ) (s : Shifts) (x : Pt) : ℤ × ℤ := (tick p s.1 x.1, tick p s.2 x.2)

def square (p : ℝ) (s : Shifts) (x : Pt) : Set Pt := {y | label p s y = label p s x}

lemma square_sub (hn : Odd n) (p : ℝ) (s : Shifts) (x : Pt) :
    square (p/n) s x ⊆ square p s x := by
  intro y hy
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj hy
  simp only [square, Set.mem_ofPred_eq, label, parent hn p, h₁, h₂]

lemma square_bound (hn : Odd n) (p : ℝ) (s : Shifts) (x : Pt) (t : Finset Pt)
    (ht : ∀ y ∈ t, y ∈ square p s x) : (t.image (square (p/n) s)).card ≤ n*n := by
  let a := children n s.1 (tick p s.1 x.1)
  let b := children n s.2 (tick p s.2 x.2)
  calc
    _ ≤ (a ×ˢ b).card := by
      apply card_le_card_of_surjOn (fun k => {z : Pt | label (p/n) s z = k})
      intro c hc
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hc
      obtain ⟨h₁,h₂⟩ := Prod.mk.inj (ht y hy)
      exact ⟨label (p/n) s y, mem_product.mpr ⟨mem_children hn h₁,mem_children hn h₂⟩,rfl⟩
    _ = n*n := by simp only [card_product, a, b, card_children]

/-- At least one origin puts `u` in the middle half of its interval. -/
lemma safe (u : ℝ) : ∃ s : Bool, ∀ v : ℝ, |v-u| ≤ 1/8 → ⌊v + shift s⌋ = ⌊u + shift s⌋ := by
  let k : ℤ := ⌊u + 1/4⌋
  have hl : (k : ℝ) ≤ u + 1/4 := Int.floor_le _
  have hu : u + 1/4 < (k : ℝ) + 1 := Int.lt_floor_add_one _
  obtain ⟨s,h₁,h₂⟩ : ∃ s : Bool, (k : ℝ) + 1/4 ≤ u + shift s ∧ u + shift s ≤ k + 3/4 := by
    rcases le_total ((k : ℝ) + 1/4) u with h|h
    · refine ⟨false, ?_, ?_⟩ <;> norm_num [shift] <;> linarith
    · refine ⟨true, ?_, ?_⟩ <;> norm_num [shift] <;> linarith
  have h (v : ℝ) (hv : |v-u| ≤ 1/8) : ⌊v + shift s⌋ = k := by
    rw [abs_le] at hv
    apply Int.floor_eq_iff.mpr
    constructor <;> linarith only [hv,h₁,h₂]
  exact ⟨s, fun v hv => (h v hv).trans (h u (by norm_num)).symm⟩

lemma cover (hp : 0 < p) (x : Pt) :
    ∃ s : Shifts, Metric.closedBall x (p/8) ⊆ square p s x := by
  obtain ⟨a,ha⟩ := safe (x.1/p)
  obtain ⟨b,hb⟩ := safe (x.2/p)
  have scale {u v : ℝ} (h : |v-u| ≤ p/8) : |v/p-u/p| ≤ 1/8 := by
    rw [← sub_div, abs_div, abs_of_pos hp, div_le_iff₀ hp]
    exact h.trans_eq (by ring)
  refine ⟨(a,b), fun y hy => ?_⟩
  rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq] at hy
  exact Prod.ext (ha _ (scale hy.1)) (hb _ (scale hy.2))

lemma diameter (hp : 0 < p) {s : Shifts} {x y : Pt} (h : y ∈ square p s x) : dist x y ≤ p := by
  have coord {a b : ℝ} {t : Bool} (h : tick p t b = tick p t a) : dist a b ≤ p := by
    unfold tick at h
    have hd := Mosaic.dist_of_floor_eq h.symm
    rw [dist_add_right, Real.dist_eq, ← sub_div, abs_div, abs_of_pos hp, div_le_iff₀ hp,
      one_mul] at hd
    rwa [Real.dist_eq]
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
  rw [Prod.dist_eq]
  exact max_le (coord h₁) (coord h₂)

def pitch (A : ℝ) (B j : ℕ) : ℝ := A / (B:ℝ)^j

lemma next_pitch (A : ℝ) (B i k : ℕ) :
    pitch A B (2*(i+1)+k) = pitch A B (2*i+k) / (↑(B^2 : ℕ) : ℝ) := by
  unfold pitch
  rw [show 2*(i+1)+k = 2*i+k+2 by omega, pow_add, Nat.cast_pow, div_div]

abbrev Code := Fin 2 × Shifts

/-- One tree for each parity and pair of shifts. Successive levels subdivide
    by `B²` on each axis, giving at most `B⁴` distinct children. -/
def grid (A : ℝ) (B : ℕ) (hB : Odd B) (c : Code) : Tree (B^4) where
  atPt i := square (pitch A B (2*i+c.1.val)) c.2
  mem _ _ := rfl
  part i x y hy := by
    change label _ _ y = label _ _ x at hy
    unfold square
    rw [hy]
  sub i x := by
    rw [next_pitch]
    exact square_sub hB.pow _ _ _
  bound i x t ht := by
    rw [next_pitch]
    exact (square_bound hB.pow _ _ x t ht).trans_eq (pow_add B 2 2).symm

/-- Pick a pitch between `8 L r` and `8 L B r`. Two steps later the
    pitch is small enough even after multiplying it by `L`. -/
lemma scale {L R r : ℝ} {B : ℕ} (hL : 0 < L) (hr : 0 < r) (hrR : r ≤ R)
    (hb : 1 < (B : ℝ)) (hB : 8*L^2 ≤ (B : ℝ)) :
    ∃ j : ℕ, 8*L*r ≤ pitch (8*L*R) B j ∧
      L * (pitch (8*L*R) B j / (↑(B^2 : ℕ) : ℝ)) ≤ r := by
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near ((one_le_div hr).mpr hrR) hb
  have hb' := zero_lt_one.trans hb
  refine ⟨j, ?_, ?_⟩
  · unfold pitch
    rw [le_div_iff₀ (pow_pos hb' _)]
    calc
      _ = 8*L*((B:ℝ)^j*r) := by ring
      _ ≤ 8*L*R := mul_le_mul_of_nonneg_left ((le_div_iff₀ hr).mp hj) (by positivity)
  · have hlt : pitch (8*L*R) B j < 8*L*B*r := by
      unfold pitch
      rw [div_lt_iff₀ (pow_pos hb' _)]
      calc
        _ < 8*L*((B:ℝ)^(j+1)*r) := mul_lt_mul_of_pos_left ((div_lt_iff₀ hr).mp hj') (by positivity)
        _ = _ := by rw [pow_succ]; ring
    rw [Nat.cast_pow, ← mul_div_assoc, div_le_iff₀ (pow_pos hb' _)]
    calc
      _ ≤ L*(8*L*B*r) := mul_le_mul_of_nonneg_left hlt.le hL.le
      _ = 8*L^2*(B*r) := by ring
      _ ≤ (B:ℝ)*(B*r) := mul_le_mul_of_nonneg_right hB (by positivity)
      _ = _ := by ring

lemma grid_fits {L r A : ℝ} {B j : ℕ} (hB : Odd B) (hL : 0 < L) (hr : 0 < r)
    (hlo : 8*L*r ≤ pitch A B j) (hhi : L*(pitch A B j / (↑(B^2 : ℕ) : ℝ)) ≤ r)
    (x : Pt) : ∃ c : Code, ∃ i : ℕ, Fits (grid A B hB c) i x r L := by
  have hp : 0 < pitch A B j := lt_of_lt_of_le (by positivity) hlo
  have hp' : 0 < (↑(B^2 : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos hB.pos _)
  obtain ⟨s,hs⟩ := cover hp x
  refine ⟨(⟨j%2, Nat.mod_lt j (by decide)⟩,s), j/2, ?_⟩
  simp only [Fits, grid, next_pitch, Nat.div_add_mod]
  constructor
  · exact (Metric.closedBall_subset_closedBall (by linarith only [hlo])).trans hs
  · intro y _ z hz
    exact (mul_le_mul_of_nonneg_left (diameter (div_pos hp hp') hz) hL.le).trans hhi

end MeshAux

open MeshAux in
theorem mesh (L : ℝ) (hl : 1 ≤ L) : ∃ J I : ℕ, 1 ≤ J ∧
    ∀ R : ℝ, 0 < R → ∃ T : Fin I → Tree J, ∀ x : Pt, ∀ r : ℝ, 0 < r → r ≤ R →
      ∃ c i, Fits (T c) i x r L := by
  have hL := zero_lt_one.trans_le hl
  obtain ⟨k,hk⟩ := exists_nat_gt (8*L^2)
  let B := 2*k+1
  have ho : Odd B := ⟨k,rfl⟩
  have hB : 8*L^2 < (B : ℝ) := hk.trans_le (Nat.cast_le.mpr (by unfold B; omega))
  have hb : 1 < (B : ℝ) := lt_of_le_of_lt (by linarith [one_le_pow₀ (n := 2) hl]) hB
  let e := Fintype.equivFin Code
  refine ⟨B^4, Fintype.card Code, Nat.one_le_pow _ _ ho.pos, fun R _ => ?_⟩
  refine ⟨fun c => grid (8*L*R) B ho (e.symm c), fun x r hr hrR => ?_⟩
  obtain ⟨j,hlo,hhi⟩ := scale hL hr hrR hb hB.le
  obtain ⟨c,i,hfit⟩ := grid_fits ho hL hr hlo hhi x
  refine ⟨e c,i,?_⟩
  simpa only [e.symm_apply_apply] using hfit

end Erdos104.W
