import Submission.Proof.DyadBounds27
import Submission.Proof.DyadOuter27

/-!
# Exact dyadic partition of the frozen signed sums

In high mode the first tag and its cofactor vary with the original product window.
In low mode both tags are fixed, so the two cofactor windows are independent. The
projection and reinsertion maps here are mutually inverse *on each actual fiber*.
No combinatorial weight (including the Möbius sign in each frozen prefactor) is lost.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.Dyad27
open Finset HostFreeze29 Volume27
open scoped Classical
noncomputable section

/-- Joint domain on the two genuinely variable coordinates of an address. -/
def axes (C : Palette) (A B : Arm) (R : ℕ) (b : Rect) (large : Bool) : Finset Pair :=
  let z := shell b
  if large then
    (bins (tagBank C A z.j z.K) (b.h 0) ×ˢ bins (restBank C A z.j z.K (z.X R)) (b.h 1)).filter
      (fun v ↦ Slab A z.j z.K (z.X R) z.E (v.1*v.2))
  else
    clipped (restBank C A z.j z.K (z.X R)) (b.h 0) A z.j z.K (z.X R) z.E (b.a 4) ×ˢ
      clipped (restBank C B z.k z.K (z.X R)) (b.h 1) B z.k z.K (z.X R) z.E' (b.a 5)

def proj (large : Bool) (x : Quad) : Pair := if large then x.1 else (x.1.2,x.2.2)
def fill (b : Rect) (large : Bool) (v : Pair) : Quad :=
  if large then (v,(b.a 5,b.a 6)) else ((b.a 4,v.1),(b.a 5,v.2))

@[simp] theorem proj_fill (b : Rect) (large : Bool) (v : Pair) : proj large (fill b large v) = v := by
  cases large <;> rfl

@[simp] theorem fill_addr_proj (z : Shell) (large : Bool) (x : Quad) :
    fill (addr z large x) large (proj large x) = x := by cases large <;> rfl

/-- In a given high shell the complete second arm and the first pair of dyads determine the address. -/
theorem high_addr_iff (z : Shell) (x y : Quad) : addr z true x = addr z true y ↔
    x.2.1 = y.2.1 ∧ x.2.2 = y.2.2 ∧ Nat.log 2 x.1.1 = Nat.log 2 y.1.1 ∧ Nat.log 2 x.1.2 = Nat.log 2 y.1.2 := by
  constructor
  · intro h
    exact ⟨congrArg (fun b : Rect ↦ b.a 5) h, congrArg (fun b : Rect ↦ b.a 6) h,
      congrArg (fun b : Rect ↦ b.h 0) h, congrArg (fun b : Rect ↦ b.h 1) h⟩
  · rintro ⟨h1,h2,h3,h4⟩; simp [addr,h1,h2,h3,h4]

/-- In low mode the tags and the two cofactor dyads determine the address. -/
theorem low_addr_iff (z : Shell) (x y : Quad) : addr z false x = addr z false y ↔
    x.1.1 = y.1.1 ∧ x.2.1 = y.2.1 ∧ Nat.log 2 x.1.2 = Nat.log 2 y.1.2 ∧ Nat.log 2 x.2.2 = Nat.log 2 y.2.2 := by
  constructor
  · intro h
    exact ⟨congrArg (fun b : Rect ↦ b.a 4) h, congrArg (fun b : Rect ↦ b.a 5) h,
      congrArg (fun b : Rect ↦ b.h 0) h, congrArg (fun b : Rect ↦ b.h 1) h⟩
  · rintro ⟨h1,h2,h3,h4⟩; simp [addr,h1,h2,h3,h4]

/-- Testing membership in the explicit 2-axis domain is equivalent to reinserting a
point in the original product of pair banks, in the *same* address fiber. -/
theorem axes_iff {C : Palette} {A B : Arm} {R : ℕ} {z : Shell} {b : Rect} {large : Bool}
    (hb : b ∈ active C A B R z large) (v : Pair) : v ∈ axes C A B R b large ↔
    fill b large v ∈ quads C A B R z ∧ addr z large (fill b large v) = b := by
  obtain ⟨y,hy,rfl⟩ := active_witness hb
  obtain ⟨⟨hp,_,_⟩,hp',ht,hs'⟩ := mem_quads_iff_banks.mp hy
  cases large with
  | true =>
    rw [high_addr_iff, mem_quads_iff_banks]
    simp only [axes, bins, mem_filter, mem_product, fill, addr, if_true,
      Rect.pack, Matrix.cons_val_zero, Matrix.cons_val_one]
    tauto
  | false =>
    rw [low_addr_iff, mem_quads_iff_banks]
    simp only [axes, clipped, bins, mem_product, mem_filter, fill, addr, Bool.false_eq_true,
      if_false, Rect.pack, Matrix.cons_val_zero, Matrix.cons_val_one]
    tauto

/-- Fiber regrouping with arbitrary additive payloads. -/
theorem sum_axes {M : Type*} [AddCommMonoid M] {C : Palette} {A B : Arm} {R : ℕ} {z : Shell}
    {b : Rect} {large : Bool} (hb : b ∈ active C A B R z large) (F : Quad → M) :
    (∑ x ∈ quads C A B R z with addr z large x = b, F x) =
      ∑ v ∈ axes C A B R b large, F (fill b large v) := by
  apply sum_nbij' (proj large) (fill b large)
  · intro x hx
    obtain ⟨h,e⟩ := mem_filter.mp hx
    apply (axes_iff hb _).mpr
    rw [←e,fill_addr_proj]
    exact ⟨h, rfl⟩
  · intro v hv; exact mem_filter.mpr ((axes_iff hb v).mp hv)
  · intro x hx; rw [←(mem_filter.mp hx).2,fill_addr_proj]
  · intro v _; exact proj_fill b large v
  · intro x hx; rw [←(mem_filter.mp hx).2,fill_addr_proj]

/-- Sum on axes in the exact slab forms used by the single-box estimates. -/
theorem cell_axes (C : Palette) (A B : Arm) (R : ℕ) (b : Rect) (large : Bool) (Z : Quad → ℝ) :
    cell C A B R b large Z = ∑ v ∈ axes C A B R b large, weight v.1 * weight v.2 * Z (fill b large v) := by
  cases large <;> simp [cell,axes,fill,sum_filter,sum_product]

def weighted (Z : Quad → ℝ) (x : Quad) := weight x.1.1 * weight x.1.2 * (weight x.2.1 * weight x.2.2) * Z x

theorem raw_quads (C : Palette) (A B : Arm) (R : ℕ) (z : Shell) (Z : Quad → ℝ) :
    raw C A B R z Z = ∑ x ∈ quads C A B R z, weighted Z x := by
  simp only [raw,pnSum,quads,weighted,sum_product,mul_sum,mul_assoc]

/-- A single signed fiber, with its two frozen coefficients pulled out. -/
theorem fiber_cell {C : Palette} {A B : Arm} {R : ℕ} {z : Shell} {b : Rect} {large : Bool}
    (hb : b ∈ active C A B R z large) (Z : Quad → ℝ) :
    (∑ x ∈ quads C A B R z with addr z large x = b, weighted Z x) =
      axisPref b large * cell C A B R b large Z := by
  rw [sum_axes hb,cell_axes,mul_sum]
  apply sum_congr rfl; intro v _
  cases large <;> simp [weighted,axisPref,fill] <;> ring

/-- Partition the actual two nested `pnSum`s, not an enlarged or unsigned model. -/
theorem raw_cells (C : Palette) (A B : Arm) (R : ℕ) (z : Shell) (large : Bool) (Z : Quad → ℝ) :
    raw C A B R z Z = ∑ b ∈ active C A B R z large, axisPref b large * cell C A B R b large Z := by
  calc _ = ∑ x ∈ quads C A B R z, weighted Z x := raw_quads ..
       _ = ∑ b ∈ active C A B R z large, ∑ x ∈ quads C A B R z with addr z large x = b, weighted Z x :=
          (sum_fiberwise_of_maps_to (fun _ h ↦ mem_image_of_mem _ h) _).symm
       _ = _ := sum_congr rfl (fun _ hb ↦ fiber_cell hb Z)

/-- End-to-end finite identity over all retained layers. Neither mode changes any
original summand, and the mode may depend arbitrarily on all six frozen coordinates. -/
theorem shell_cells (C : Palette) (A B : Arm) (R J L : ℕ) (GR : Finset Pair)
    (mode : Shell → Bool) (D : ℕ → ℝ) :
    (∑ gr ∈ GR, ∑ j ∈ Icc 1 J, ∑ k ∈ Icc 1 L, shellBlock C A B R gr.1 gr.2 j k D) =
      ∑ b ∈ occupied C A B R J L GR mode, shellPref (shell b) * axisPref b (mode (shell b)) *
        cell C A B R b (mode (shell b)) (test C (shell b) D) :=
  sum_shellBlock_eq_sum_occupied C A B R J L GR mode D (fun z ↦ raw_cells C A B R z (mode z) _)

/-- High-mode face in the `L ≤ p*n < H` convention of CRT rectangle estimates.
The two axis banks are independent, and there is just one (possibly empty) product window. -/
theorem high_window {C : Palette} {A B : Arm} {R : ℕ} {b : Rect}
    (hb : b ∈ active C A B R (shell b) true) (Z : Quad → ℝ) :
    let z := shell b
    cell C A B R b true Z = ∑ p ∈ bins (tagBank C A z.j z.K) (b.h 0),
      ∑ n ∈ bins (restBank C A z.j z.K (z.X R)) (b.h 1) with
        slabLo A z.j z.K z.E + 1 ≤ p*n ∧ p*n < slabHi A z.j z.K (z.X R) z.E + 1,
        weight p * weight n * Z ((p,n),(b.a 5,b.a 6)) := by
  dsimp only
  obtain ⟨hg,hr,hE,_,hj,_⟩ := shell_pos_of_mem_active hb
  have hK : 0 < (shell b).K := Nat.mul_pos hg hr
  simp only [cell,if_true,sum_filter,fun v ↦ slab_iff A ((shell b).X R) v hj hK hE,
    Nat.succ_le_iff,Nat.lt_succ_iff]

/-- Low-mode face: for fixed tags there is no extra cross-arm product window. -/
theorem low_product (C : Palette) (A B : Arm) (R : ℕ) (b : Rect) (Z : Quad → ℝ) :
    let z := shell b
    cell C A B R b false Z = ∑ n ∈ clipped (restBank C A z.j z.K (z.X R)) (b.h 0)
      A z.j z.K (z.X R) z.E (b.a 4), ∑ t ∈ clipped (restBank C B z.k z.K (z.X R)) (b.h 1)
      B z.k z.K (z.X R) z.E' (b.a 5), weight n * weight t * Z ((b.a 4,n),(b.a 5,t)) := rfl

/-- Signed, unnormalized summand including every frozen Möbius coefficient, for the
actual kernel on the reconstructed modulus. -/
def bill (C : Palette) (A B : Arm) (R : ℕ) (mode : Shell → Bool) (D : ℕ → ℝ) (b : Rect) : ℝ :=
  shellPref (shell b) * axisPref b (mode (shell b)) * cell C A B R b (mode (shell b)) (test C (shell b) D)

open Filter Real

/-- Actual large/moderate savings ledger. `S` is any subset of the occupied addresses:
there is no pointwise relative-error demand on other branches. In particular, the
complement can be the separately priced small-period/near-arch branch. -/
theorem retained_saving (P H T : ℝ) (hT : 0 ≤ T) : ∀ᶠ Y : ℝ in atTop,
    ∀ (C : Palette) (A B : Arm) (R J L : ℕ) (GR : Finset Pair) (mode : Shell → Bool) (D : ℕ → ℝ),
    (R:ℝ) ≤ √Y*(log Y)^H → (max J L:ℝ) ≤ (log Y)^T →
    ∀ S : Finset Rect, S ⊆ occupied C A B R J L GR mode →
    (∀ b∈S, ‖bill C A B R mode D b‖ ≤ (log Y)^(-(2*H+2*T+20+P))*b.vol) →
    ‖(∑ gr ∈ GR, ∑ j ∈ Icc 1 J, ∑ k ∈ Icc 1 L, shellBlock C A B R gr.1 gr.2 j k D) -
      ∑ b ∈ occupied C A B R J L GR mode \ S, bill C A B R mode D b‖ ≤ Y*(log Y)^(-P) := by
  filter_upwards [Rect.error_saving (E := ℝ) P H T hT] with Y hY
  intro C A B R J L GR mode D hR hJ S hS he
  rw [shell_cells]
  change ‖(∑ b ∈ occupied C A B R J L GR mode, bill C A B R mode D b) - _‖ ≤ _
  rw [sum_sdiff_eq_sub hS,sub_sub_cancel]
  have active' b (hb : b∈S) := (mem_occupied.mp (hS hb)).2
  apply hY R (max J L) hR (by simpa using hJ) S (fun b ↦ mode (shell b)) _
  · exact fun b hb ↦ a_pos_of_mem_active (active' b hb)
  · intro b hb
    have hm := mem_shells.mp (mem_occupied.mp (hS hb)).1
    exact j_le_of_mem_active (active' b hb) ((mem_Icc.mp hm.2.1).2.trans (le_max_left ..))
      ((mem_Icc.mp hm.2.2.1).2.trans (le_max_right ..))
  · exact fun b hb ↦ (parent_bounds_of_mem_active (active' b hb)).1
  · exact fun b hb ↦ (parent_bounds_of_mem_active (active' b hb)).2
  · exact he

end
end Erdos970.Dyad27
