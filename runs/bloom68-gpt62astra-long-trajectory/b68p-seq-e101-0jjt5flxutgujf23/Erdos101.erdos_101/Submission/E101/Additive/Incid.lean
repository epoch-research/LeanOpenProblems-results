import Submission.E101.Additive.IncidStrip
import Mathlib.Algebra.Order.Field.Subfield
import Mathlib.Data.Finset.Sort

/-! # Few offsets in many directions

The primal point `p` gives a dual line whose height at `d` is `p.2 - d*p.1`.
Sort the tested directions `d` as abscissae. In each consecutive strip the
lines have distinct pairs of endpoint heights. A pair in strictly reversed
height order can occur in only one strip. Summing `strip_bound` gives the
linear projection bound, without a general planar graph or incidence theorem.
All geometry works over an arbitrary linearly ordered field.

* `projection_dichotomy`: `m ≤ 72*h` or `m*s ≤ 288*h^2` for `s ≥ 2`.
* `projection_bound_scaled`: the explicit linear bound for real density constants.
* `projection_bound`: the corresponding natural-number budget for finite tables.
* `projection_bound_real`: uniform constants and an integer crop threshold.

For nonplanar vector tables, `E101.Additive.IncidChart` gives a faithful
linear chart and a version taking quotient image sizes directly.
-/

noncomputable section
open Finset Function
open scoped Classical
namespace E101.Incid
variable {k : Type*} [Field k] [LinearOrder k]

/-- Intercept of the line of slope `d` through `p`. -/
def offset (d : k) (p : k × k) : k := p.2 - d*p.1

/-- Height rank in the *set* of offsets; equal heights have the same rank. -/
private def rank (X : Finset (k × k)) (d : k) (p : X) : ℕ :=
  (((X.image (offset d)).orderIsoOfFin rfl).symm ⟨_, mem_image_of_mem (offset d) p.2⟩).val

private theorem rank_lt_iff (X : Finset (k × k)) (d : k) (p q : X) :
    rank X d p < rank X d q ↔ offset d p < offset d q :=
  ((X.image (offset d)).orderIsoOfFin rfl).symm.lt_iff_lt

private theorem rank_lt (X : Finset (k × k)) (d : k) (p : X) :
    rank X d p < (X.image (offset d)).card :=
  (((X.image (offset d)).orderIsoOfFin rfl).symm ⟨_, mem_image_of_mem (offset d) p.2⟩).isLt

private theorem rank_eq (X : Finset (k × k)) (d : k) {p q : X} (eq : rank X d p = rank X d q) :
    offset d p = offset d q := by
  apply le_antisymm <;> apply le_of_not_gt <;> intro h
  · exact (rank_lt_iff X d q p |>.2 h).ne eq.symm
  · exact (rank_lt_iff X d p q |>.2 h).ne eq

private theorem mem_strip {X : Finset (k × k)} {d e : k} {z : X × X} :
    z ∈ inversions (rank X d) (rank X e) ↔
      (offset d z.1 < offset d z.2 ∧ offset e z.2 < offset e z.1) ∨
      (offset d z.2 < offset d z.1 ∧ offset e z.1 < offset e z.2) := by
  simp only [mem_inversions, rank_lt_iff]

variable [IsStrictOrderedRing k]

private theorem offset_pair_injective {d e : k} (h : d ≠ e) :
    Injective fun p : k × k => (offset d p, offset e p) := by
  rintro ⟨a,b⟩ ⟨x,y⟩ eq
  obtain ⟨eq₀,eq₁⟩ := Prod.mk.inj eq
  dsimp [offset] at eq₀ eq₁
  have prod : (d-e)*(a-x) = 0 := by linarith only [eq₀,eq₁]
  have hx := sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_left (sub_ne_zero.mpr h))
  subst x
  exact Prod.ext rfl (by dsimp; linarith only [eq₀])

/-- A strict reversal persists: after overtaking, the line is strictly
above the other at every later abscissa. -/
private theorem stays_above {d e t : k} {p q : k × k} (hde : d < e) (het : e ≤ t)
    (hl : offset d p < offset d q) (hr : offset e q < offset e p) : offset t q < offset t p := by
  dsimp [offset] at *
  have dir : p.1 < q.1 := by
    by_contra! hn
    nlinarith only [hl,hr,mul_nonneg (sub_nonneg.mpr hde.le) (sub_nonneg.mpr hn)]
  nlinarith only [hr,mul_nonneg (sub_nonneg.mpr het) (sub_nonneg.mpr dir.le)]

/-- The ordered inversion pairs from different open strips are disjoint.
This uses only the order of the abscissae and the affine difference law. -/
private theorem disjoint_strips (X : Finset (k × k)) {t : ℕ} (d : Fin (t+1) ↪o k) :
    ((univ : Finset (Fin t)) : Set (Fin t)).PairwiseDisjoint (fun i => inversions (rank X (d i.castSucc)) (rank X (d i.succ))) := by
  have sep {i j : Fin t} (hij : i < j) : Disjoint
      (inversions (rank X (d i.castSucc)) (rank X (d i.succ)))
      (inversions (rank X (d j.castSucc)) (rank X (d j.succ))) := by
    have a := d.strictMono (Fin.castSucc_lt_succ (i := i))
    have b := d.monotone (Fin.succ_le_castSucc_iff.mpr hij)
    have c := b.trans (d.strictMono (Fin.castSucc_lt_succ (i := j))).le
    apply disjoint_left.mpr; intro z hi hj
    rcases mem_strip.mp hi with ⟨hl,hr⟩ | ⟨hl,hr⟩ <;>
      rcases mem_strip.mp hj with ⟨hl',hr'⟩ | ⟨hl',hr'⟩
    · exact (stays_above a b hl hr).asymm hl'
    · exact (stays_above a c hl hr).asymm hr'
    · exact (stays_above a c hl hr).asymm hr'
    · exact (stays_above a b hl hr).asymm hl'
  intro i _ j _ hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact sep h
  · exact (sep h).symm

/-- Quantitative band form of the projection bound. If `2*B+1` directions
are available, use `B` bands for the sums of two height ranks. -/
theorem projection_bands (X : Finset (k × k)) (D : Finset k) {h B w : ℕ}
    (hdir : 2*B+1 ≤ D.card) (hB : 0 < B) (hw : 0 < w) (budget : 2*h ≤ B*w)
    (cover : ∀ d ∈ D, (X.image (offset d)).card ≤ h) :
    X.card ≤ 2*B*(2*w)^2 := by
  let d := D.orderEmbOfCardLe hdir
  let T (i : Fin (2*B)) := inversions (rank X (d i.castSucc)) (rank X (d i.succ))
  have hRank (i : Fin (2*B+1)) (p : X) : rank X (d i) p < h :=
    (rank_lt X (d i) p).trans_le (cover _ (D.orderEmbOfCardLe_mem hdir i))
  have loc (i : Fin (2*B)) : X.card^2 ≤ B*((T i).card + X.card*(2*w)^2) := by
    have inj : Injective (fun p => (rank X (d i.castSucc) p, rank X (d i.succ) p)) := by
      intro p q eq
      obtain ⟨el,er⟩ := Prod.mk.inj eq
      exact Subtype.ext (offset_pair_injective (d.strictMono Fin.castSucc_lt_succ).ne
        (Prod.ext (rank_eq X _ el) (rank_eq X _ er)))
    simpa only [Fintype.card_coe] using strip_bound _ _ inj hw (fun p =>
      (Nat.add_lt_add (hRank i.castSucc p) (hRank i.succ p)).trans_le (by omega : h+h ≤ B*w))
  have total : ∑ i, (T i).card ≤ X.card^2 := by
    rw [← card_biUnion (s := univ) (t := T) (disjoint_strips X d)]
    simpa only [Fintype.card_prod,Fintype.card_coe,sq] using
      card_le_univ (univ.biUnion T)
  have summed := sum_le_sum (s := univ) (fun i _ => loc i)
  simp only [← mul_sum] at summed
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at summed
  have hh : B*(2*X.card^2) ≤ B*(X.card^2 + (2*B)*(X.card*(2*w)^2)) := calc
    B*(2*X.card^2) = (2*B)*X.card^2 := by ring
    _ ≤ _ := summed.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right total _))
  have hc := Nat.le_of_mul_le_mul_left hh hB
  by_cases empty : X.card = 0
  · simp [empty]
  · apply Nat.le_of_mul_le_mul_left (c := X.card) _ (Nat.pos_of_ne_zero empty)
    nlinarith only [hc]

/-- Two tested slopes already give an injective pair of offsets. -/
theorem projection_two (X : Finset (k × k)) (D : Finset k) {h : ℕ} (two : 2 ≤ D.card)
    (cover : ∀ d ∈ D, (X.image (offset d)).card ≤ h) : X.card ≤ h^2 := by
  let d := D.orderEmbOfCardLe two
  have inj := offset_pair_injective (d.strictMono (by decide : (0 : Fin 2) < 1)).ne
  calc X.card ≤ ((X.image (offset (d 0))) ×ˢ (X.image (offset (d 1)))).card :=
         card_le_card_of_injOn _ (fun x hx => mk_mem_product (mem_image_of_mem _ hx) (mem_image_of_mem _ hx)) inj.injOn
       _ ≤ _ := by
         rw [card_product,sq]
         exact Nat.mul_le_mul (cover _ (D.orderEmbOfCardLe_mem two 0)) (cover _ (D.orderEmbOfCardLe_mem two 1))

/-- Finite projection estimate `m = O(h + h²/s)`, in division-free form.
Here `m = X.card`, `s = D.card`, and `h` bounds every offset image. There
is **no upper bound** on the number of directions. -/
theorem projection_dichotomy (X : Finset (k × k)) (D : Finset k) {h : ℕ} (two : 2 ≤ D.card)
    (cover : ∀ d ∈ D, (X.image (offset d)).card ≤ h) :
    X.card ≤ 72*h ∨ X.card*D.card ≤ 288*h^2 := by
  have crude := projection_two X D two cover
  by_cases hz : h = 0
  · left; simpa [hz] using crude
  by_cases few : D.card = 2
  · right; rw [few]; omega
  let B := min h ((D.card-1)/2)
  have Bpos : 0 < B := by dsimp [B]; omega
  have hdir : 2*B+1 ≤ D.card := by dsimp [B]; omega
  let w := 2*h/B + 1
  have fit : 2*h ≤ B*w := (Nat.lt_mul_div_succ (2*h) Bpos).le
  have short : B*w ≤ 3*h := calc
    B*w = B*(2*h/B) + B := by dsimp [w]; ring
    _ ≤ 2*h + h := Nat.add_le_add (Nat.mul_div_le ..) (min_le_left ..)
    _ = 3*h := by omega
  have bound := projection_bands X D hdir Bpos (Nat.succ_pos _ : 0 < w) fit cover
  have scaled : X.card*B ≤ 72*h^2 := calc
    X.card*B ≤ (2*B*(2*w)^2)*B := Nat.mul_le_mul_right _ bound
    _ = 8*(B*w)^2 := by ring
    _ ≤ 8*(3*h)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left short _)
    _ = _ := by ring
  by_cases bh : B = h
  · left; apply Nat.le_of_mul_le_mul_right (c := h) _ (Nat.pos_of_ne_zero hz)
    simpa only [bh,sq,mul_assoc] using scaled
  · right
    have ds : D.card ≤ 4*B := by dsimp [B] at bh ⊢; omega
    calc X.card*D.card ≤ X.card*(4*B) := Nat.mul_le_mul_left _ ds
         _ = 4*(X.card*B) := by ring
         _ ≤ 4*(72*h^2) := Nat.mul_le_mul_left _ scaled
         _ = _ := by ring

/-- Scale-normalized version for integer budgets. `K` is a reciprocal
lower bound for the density of slopes. The threshold is only `2*K`. -/
theorem projection_bound (X : Finset (k × k)) (D : Finset k) {K C n : ℕ}
    (hK : 0 < K) (large : 2*K ≤ n) (many : n ≤ K*D.card)
    (cover : ∀ d ∈ D, (X.image (offset d)).card ≤ C*n) :
    X.card ≤ (72*C + 288*K*C^2)*n := by
  have two : 2 ≤ D.card := Nat.le_of_mul_le_mul_left (by simpa only [mul_comm 2 K] using large.trans many) hK
  rcases projection_dichotomy X D two cover with small | small
  · calc X.card ≤ (72*C)*n := small.trans_eq (by ring)
         _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_right ..)
  · have hn : 0 < n := by omega
    have le : X.card*n ≤ (288*K*C^2*n)*n := calc
      X.card*n ≤ X.card*(K*D.card) := Nat.mul_le_mul_left _ many
      _ = K*(X.card*D.card) := by ring
      _ ≤ K*(288*(C*n)^2) := Nat.mul_le_mul_left _ small
      _ = _ := by ring
    exact (Nat.le_of_mul_le_mul_right le hn).trans (Nat.mul_le_mul_right _ (Nat.le_add_left ..))

/-- Explicit real-constant bound as soon as the direction lower bound exceeds one.
This is the `m = O(n)` consequence used in §1 of `label-audit-direction-exit.md`. -/
theorem projection_bound_scaled (X : Finset (k × k)) (D : Finset k) {n : ℕ} {c C : ℝ}
    (hc : 0 < c) (hC : 0 ≤ C) (large : 1 < c*n) (many : c*n ≤ (D.card : ℝ))
    (cover : ∀ d ∈ D, ((X.image (offset d)).card : ℝ) ≤ C*n) :
    (X.card : ℝ) ≤ max (72*C) (288*C^2/c)*n := by
  have two : 2 ≤ D.card := by exact_mod_cast large.trans_le many
  let h := ⌊C*n⌋₊
  have bound : (h:ℝ) ≤ C*n := Nat.floor_le (mul_nonneg hC (Nat.cast_nonneg n))
  rcases projection_dichotomy X D two (h := h) (fun d hd => Nat.le_floor (cover d hd)) with a | b
  · have a' : (X.card:ℝ) ≤ 72*(h:ℝ) := by exact_mod_cast a
    calc (X.card:ℝ) ≤ 72*h := a'
         _ ≤ 72*(C*n) := by gcongr
         _ = (72*C)*n := (mul_assoc ..).symm
         _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left ..) (Nat.cast_nonneg _)
  · have b' : (X.card:ℝ)*D.card ≤ 288*(h:ℝ)^2 := by exact_mod_cast b
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right ..) (Nat.cast_nonneg _))
    apply le_of_mul_le_mul_right (a := c*n) _ (zero_lt_one.trans large)
    calc (X.card:ℝ)*(c*n) ≤ X.card*(D.card:ℝ) := mul_le_mul_of_nonneg_left many (Nat.cast_nonneg _)
         _ ≤ 288*(h:ℝ)^2 := b'
         _ ≤ 288*(C*n)^2 := by gcongr
         _ = _ := by field_simp

/-- Real density constants, uniform in the crop, with no upper bound on
`D.card`. In particular this applies to any subfield of `ℝ` as `k`. -/
theorem projection_bound_real (c C : ℝ) (hc : 0 < c) :
    ∃ A n₀ : ℕ, ∀ n ≥ n₀, ∀ (X : Finset (k × k)) (D : Finset k),
      c*n ≤ (D.card : ℝ) → (∀ d ∈ D, ((X.image (offset d)).card : ℝ) ≤ C*n) → X.card ≤ A*n := by
  obtain ⟨K,hK⟩ := exists_nat_gt (1/c)
  obtain ⟨M,hM⟩ := exists_nat_gt C
  have pos : 0 < K := Nat.cast_pos.mp ((one_div_pos.mpr hc).trans hK)
  have lower : 1 ≤ (K:ℝ)*c := ((div_lt_iff₀ hc).mp hK).le
  refine ⟨72*M + 288*K*M^2, 2*K, fun n hn X D many cover => projection_bound X D pos hn ?_ ?_⟩
  · have e : (n:ℝ) ≤ K*(D.card:ℝ) := calc
      (n:ℝ) = 1*n := (one_mul _).symm
      _ ≤ (K*c)*n := mul_le_mul_of_nonneg_right lower (Nat.cast_nonneg _)
      _ = K*(c*n) := mul_assoc ..
      _ ≤ _ := mul_le_mul_of_nonneg_left many (Nat.cast_nonneg _)
    exact_mod_cast e
  · intro d hd
    exact_mod_cast (cover d hd).trans (mul_le_mul_of_nonneg_right hM.le (Nat.cast_nonneg n))

end E101.Incid
