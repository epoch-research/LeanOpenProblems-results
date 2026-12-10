import FormalConjecturesUtil

/-!# Coarse-graining finite graphs by nearly equal rows

Finite counting lemmas for the twin-clan quotient. All bounds are deterministic.
-/

namespace Erdos713.Clan
open Finset Fintype
open scoped Classical

section Sample
variable {X Y I J : Type*} [Fintype X] [Fintype Y]

/-- Given any choice of one representative column per clan, choose representative rows
adaptively. The full block error and error in the chosen columns are both controlled by
within-clan `ℓ¹` diameters, *without* any loss by the maximum clan size. -/
theorem sample_reps (W : X → Y → ℝ) (p : X → I) (q : Y → J) (hp : Function.Surjective p)
    (ℓ : J → Y) (hℓ : Function.RightInverse ℓ q) {R S : ℝ}
    (hr : ∀ x x' : X, p x = p x' → (∑ y, |W x y - W x' y|) ≤ R)
    (hs : ∀ y y' : Y, q y = q y' → (∑ x, |W x y - W x y'|) ≤ S) :
    ∃ u : I → X, Function.RightInverse u p ∧
      (∑ x, ∑ y, |W x y - W (u (p x)) (ℓ (q y))|) ≤ Fintype.card X * R + Fintype.card Y * S ∧
      (∑ x, ∑ y, |W x (ℓ (q y)) - W (u (p x)) (ℓ (q y))|) ≤
        Fintype.card X * R + 2 * (Fintype.card Y * S) := by
  classical
  let err x := ∑ y, |W x y - W x (ℓ (q y))|
  have hW : ∑ x, err x ≤ Fintype.card Y * S := by
    unfold err
    rw [Finset.sum_comm]
    simpa using Finset.univ.sum_le_card_nsmul (fun y => ∑ x, |W x y - W x (ℓ (q y))|) S
      fun y _ => hs _ _ (hℓ _).symm
  have hex i : ∃ v, p v = i ∧ ∀ x, p x = i → err v ≤ err x := by
    obtain ⟨w, hw⟩ := hp i
    let s := Finset.univ.filter (fun x => p x = i)
    have hw' : w ∈ s := by simp [s,hw]
    obtain ⟨v, hv, hmin⟩ := s.exists_min_image err ⟨w,hw'⟩
    exact ⟨v, (Finset.mem_filter.mp hv).2, fun x hx => hmin _ (by simp [s,hx])⟩
  choose u hu hmin using hex
  have he : (∑ x, err (u (p x))) ≤ Fintype.card Y * S := by
    exact (Finset.sum_le_sum fun x _ => hmin _ _ rfl).trans hW
  have hR : (∑ x, ∑ y, |W x y - W (u (p x)) y|) ≤ Fintype.card X * R := by
    simpa using Finset.univ.sum_le_card_nsmul (fun x => ∑ y, |W x y - W (u (p x)) y|) R
      fun x _ => hr _ _ (hu _).symm
  have hA : (∑ x, ∑ y, |W x y - W (u (p x)) (ℓ (q y))|) ≤
      Fintype.card X * R + Fintype.card Y * S := by
    calc
      _ ≤ ∑ x, ∑ y, (|W x y - W (u (p x)) y| + |W (u (p x)) y - W (u (p x)) (ℓ (q y))|) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => abs_sub_le ..
      _ ≤ _ := by simp_rw [Finset.sum_add_distrib]; exact add_le_add hR he
  refine ⟨u,hu,hA,?_⟩
  calc
    _ ≤ ∑ x, ∑ y, (|W x y - W x (ℓ (q y))| + |W x y - W (u (p x)) (ℓ (q y))|) := by
      refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
      simpa only [abs_sub_comm (W x (ℓ (q y))) (W x y)] using
        abs_sub_le (W x (ℓ (q y))) (W x y) (W (u (p x)) (ℓ (q y)))
    _ ≤ _ := by simp_rw [Finset.sum_add_distrib]; linarith [show (∑ x, ∑ y, |W x y - W x (ℓ (q y))|) ≤ _ from hW]

/-- Rounding estimate for one block. A block and its representative column must each
be nearly complete in order for it to be retained. -/
theorem round_cell {v a b z τ : ℝ} (ht : 0 ≤ τ) (ht' : τ ≤ 1)
    (ha₀ : 0 ≤ a) (ha : a ≤ v) (hb : b ≤ v) (hz : z = 0 ∨ z = v) :
    τ * a ≤ τ * (if (1-τ)*v ≤ a ∧ (1-τ)*v ≤ b then v else 0) + |a-z| + |b-z| := by
  split_ifs with h
  · linarith [mul_le_mul_of_nonneg_left ha ht, abs_nonneg (a-z), abs_nonneg (b-z)]
  simp only [mul_zero, zero_add]
  rcases hz with rfl | rfl
  · simp only [sub_zero, abs_of_nonneg ha₀]
    linarith [mul_le_mul_of_nonneg_right ht' ha₀, abs_nonneg b]
  · rw [abs_of_nonpos (sub_nonpos.mpr ha), abs_of_nonpos (sub_nonpos.mpr hb)]
    push Not at h
    by_cases h' : (1 - τ) * z ≤ a
    · specialize h h'; nlinarith [mul_le_mul_of_nonneg_left ha ht]
    · nlinarith [mul_le_mul_of_nonneg_left ha ht]

end Sample
section Cells
set_option linter.unusedSectionVars false
variable {X Y I J : Type*} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]

noncomputable def fiber (p : X → I) (i : I) := Finset.univ.filter fun x => p x = i
@[simp] theorem mem_fiber {p : X → I} {x : X} {i : I} : x ∈ fiber p i ↔ p x = i := by simp [fiber]

noncomputable def cellSum (p : X → I) (q : Y → J) (i : I) (j : J) (f : X → Y → ℝ) : ℝ :=
  ∑ x ∈ fiber p i, ∑ y ∈ fiber q j, f x y

noncomputable def volume (p : X → I) (q : Y → J) (i : I) (j : J) : ℝ :=
  ((fiber p i).card : ℝ) * (fiber q j).card

theorem cellSum_const (p : X → I) (q : Y → J) (i : I) (j : J) (z : ℝ) :
    cellSum p q i j (fun _ _ => z) = volume p q i j * z := by simp [cellSum,volume,mul_assoc]

theorem cellSum_mono {p : X → I} {q : Y → J} {i : I} {j : J} {f g : X → Y → ℝ}
    (h : ∀ x ∈ fiber p i, ∀ y ∈ fiber q j, f x y ≤ g x y) : cellSum p q i j f ≤ cellSum p q i j g :=
  Finset.sum_le_sum fun x hx => Finset.sum_le_sum (h x hx)

theorem cellSum_distrib (p : X → I) (q : Y → J) (i : I) (j : J) (f g : X → Y → ℝ) :
    cellSum p q i j (fun x y => f x y - g x y) = cellSum p q i j f - cellSum p q i j g :=
  by simp [cellSum,Finset.sum_sub_distrib]

theorem sum_cells (p : X → I) (q : Y → J) (f : X → Y → ℝ) :
    (∑ i, ∑ j, cellSum p q i j f) = ∑ x, ∑ y, f x y := by
  dsimp only [cellSum]
  have h (i : I) : (∑ j, ∑ x ∈ fiber p i, ∑ y ∈ fiber q j, f x y) = ∑ x ∈ fiber p i, ∑ y, f x y := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_fiberwise Finset.univ q (f x)
  simp_rw [h]; exact Finset.sum_fiberwise Finset.univ p _

theorem abs_cellSum_le (p : X → I) (q : Y → J) (i : I) (j : J) (f : X → Y → ℝ) :
    |cellSum p q i j f| ≤ cellSum p q i j (fun x y => |f x y|) := by
  exact (Finset.abs_sum_le_sum_abs ..).trans <| Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs ..

/-- High full density as well as high density inside the one chosen column. -/
def GoodCell (p : X → I) (q : Y → J) (W : X → Y → ℝ) (ℓ : J → Y) (i : I) (j : J) : Prop :=
  (15/16:ℝ) * volume p q i j ≤ cellSum p q i j W ∧
    (15/16:ℝ) * volume p q i j ≤ cellSum p q i j (fun x _ => W x (ℓ j))

/-- A density bound for the quotient graph: `80` is an absolute constant, independent
of the size of the clans or their number. The column representatives are unrestricted. -/
theorem round_weight (W : X → Y → ℝ) (hbin : ∀ x y, W x y = 0 ∨ W x y = 1)
    (p : X → I) (q : Y → J) (hp : Function.Surjective p)
    (ℓ : J → Y) (hℓ : Function.RightInverse ℓ q) {R S : ℝ}
    (hr : ∀ x x' : X, p x = p x' → (∑ y, |W x y - W x' y|) ≤ R)
    (hs : ∀ y y' : Y, q y = q y' → (∑ x, |W x y - W x y'|) ≤ S) :
    (∑ x, ∑ y, W x y) ≤ (∑ i, ∑ j, if GoodCell p q W ℓ i j then volume p q i j else 0) +
      32 * (Fintype.card X * R) + 48 * (Fintype.card Y * S) := by
  classical
  obtain ⟨u,_,hb,hc⟩ := sample_reps W p q hp ℓ hℓ hr hs
  let B x y := W (u (p x)) (ℓ (q y))
  let WC x y := W x (ℓ (q y))
  have hm : ∀ i j, cellSum p q i j B = volume p q i j * W (u i) (ℓ j) := by
    intro i j; rw [←cellSum_const]; unfold cellSum
    refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
    simp [B,mem_fiber.mp hx,mem_fiber.mp hy]
  have hW1 x y : W x y ≤ 1 := by rcases hbin x y with h|h <;> simp [h]
  have hW0 x y : 0 ≤ W x y := by rcases hbin x y with h|h <;> simp [h]
  have hm' : ∀ i j, cellSum p q i j (fun x _ => W x (ℓ j)) = cellSum p q i j WC := by
    intro i j; apply Finset.sum_congr rfl; intro x hx; apply Finset.sum_congr rfl
    intro y hy; simp [WC,mem_fiber.mp hy]
  have h i j : (1/16:ℝ) * cellSum p q i j W ≤
      (if GoodCell p q W ℓ i j then volume p q i j else 0)/16 +
        cellSum p q i j (fun x y => |W x y - B x y|) + cellSum p q i j (fun x y => |WC x y - B x y|) := by
    have hWn : 0 ≤ cellSum p q i j W := Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => hW0 x y
    have hWb : cellSum p q i j W ≤ volume p q i j := by
      simpa [cellSum_const] using cellSum_mono (p := p) (q := q) (i := i) (j := j)
        (g := fun _ _ => (1:ℝ)) fun x _ y _ => hW1 x y
    have hCb : cellSum p q i j WC ≤ volume p q i j := by
      simpa [cellSum_const] using cellSum_mono (p := p) (q := q) (i := i) (j := j)
        (f := WC) (g := fun _ _ => (1:ℝ)) fun x _ y _ => hW1 x (ℓ (q y))
    have hz : cellSum p q i j B = 0 ∨ cellSum p q i j B = volume p q i j := by
      rw [hm]; rcases hbin (u i) (ℓ j) with hh|hh <;> simp [hh]
    have hround := round_cell (τ := (1/16:ℝ)) (by norm_num) (by norm_num) hWn hWb hCb hz
    norm_num at hround
    have hpred : GoodCell p q W ℓ i j ↔ 15/16*volume p q i j ≤ cellSum p q i j W ∧
        15/16*volume p q i j ≤ cellSum p q i j WC := by rw [GoodCell,hm']
    rw [←cellSum_distrib,←cellSum_distrib] at hround
    rw [hpred]; split_ifs at hround ⊢ <;> linarith [abs_cellSum_le p q i j (fun x y => W x y - B x y),abs_cellSum_le p q i j (fun x y => WC x y - B x y)]
  have H := Finset.sum_le_sum (s:=Finset.univ) fun i _ => Finset.sum_le_sum (s:=Finset.univ) fun j _ => h i j
  simp_rw [Finset.sum_add_distrib,←Finset.sum_div,←Finset.mul_sum,sum_cells] at H
  dsimp only [WC,B] at H
  linarith

end Cells
end Erdos713.Clan
