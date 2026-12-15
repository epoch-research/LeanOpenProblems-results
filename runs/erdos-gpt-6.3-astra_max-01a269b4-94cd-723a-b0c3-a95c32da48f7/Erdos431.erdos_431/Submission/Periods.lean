import Submission.Rectangles
import Mathlib.Combinatorics.Additive.CauchyDavenport

/-!
# Approximate periods and additive energy

If a positive fraction of a residue system has large overlap with its translates,
Cauchy-Davenport lets us control the overlap with *every* translate. In the
critical range this gives a strict gain in the collision inequality for shifts.
-/
namespace Erdos431
open Real Finset
open scoped Pointwise
noncomputable section
variable {p : ℕ}

/-- Intersection with a translate, with the original (unshifted) coordinate. -/
def overlap {G : Type} [Add G] [DecidableEq G] (S : Finset G) (h : G) :=
  S.filter fun x ↦ x+h ∈ S

private theorem overlap_tri {G : Type} [AddGroup G] [DecidableEq G] (S : Finset G) (h k : G) :
    #(overlap S h) + #(overlap S k) ≤ #S + #(overlap S (h+k)) := by
  let T := overlap S h
  have h₁ : #{x ∈ T | x+(h+k) ∈ S} ≤ #(overlap S (h+k)) :=
    card_le_card (filter_subset_filter _ (filter_subset _ _))
  have h₂ : #{x ∈ T | x+(h+k) ∉ S} ≤ #{x ∈ S | x+k ∉ S} := by
    refine card_le_card_of_injOn (· + h) ?_ (add_left_injective h).injOn
    intro x hx
    obtain ⟨ha,hb⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨(mem_filter.mp ha).2,by rwa [add_assoc]⟩
  have he := card_filter_add_card_filter_not (s := T) (fun x ↦ x+(h+k) ∈ S)
  have hf := card_filter_add_card_filter_not (s := S) (fun x ↦ x+k ∈ S)
  change #T + #{x ∈ S | x+k ∈ S} ≤ _
  omega

private theorem overlap_sum {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G]
    (S : Finset G) : ∑ h, #(overlap S h) = #S^2 := by
  have hu (x : G) : ∑ h, (if x+h ∈ S then 1 else 0 : ℕ) = #S := by
    calc
      _ = ∑ y, if y ∈ S then (1:ℕ) else 0 := Equiv.sum_comp (Equiv.addLeft x) (fun y ↦ if y ∈ S then (1:ℕ) else 0)
      _ = _ := by simp
  simp only [overlap,card_filter]
  rw [sum_comm]
  simp [hu,sq]

private theorem periods_small (hp : p.Prime) (hp' : p ≠ 2) (S T : Finset (ZMod p))
    (hs : 49*p ≤ 100*#S) (hs' : 100*#S ≤ 51*p)
    (ht : ∀ t ∈ T, 49*p ≤ 100*#(overlap S t)) : 3*#T ≤ p := by
  have : NeZero p := ⟨hp.ne_zero⟩
  by_contra! h
  have hp2 := hp.two_le
  have h9 : 9 ≤ p := by
    have := hp.odd_of_ne_two hp'
    obtain ⟨i,hi⟩ := this
    by_contra! hlt
    have hlt1 : i < #S := by by_contra!; omega
    have hlt2 : #S < i+1 := by by_contra!; omega
    omega
  have hT := card_pos.mp (show 0 < #T by omega)
  have hU := hT.add hT
  have hl := ZMod.cauchy_davenport hp hT hT
  have hl' := ZMod.cauchy_davenport hp hU hU
  have hall : T+T+(T+T) = univ := by
    apply eq_univ_of_card
    apply le_antisymm (card_le_univ _)
    rw [ZMod.card]; omega
  have h1 (u : ZMod p) (hu : u ∈ T+T) : 47*p ≤ 100*#(overlap S u) := by
    obtain ⟨i,hi,j,hj,rfl⟩ := mem_add.mp hu
    have := ht i hi; have := ht j hj; have := overlap_tri S i j; omega
  have h2 (h : ZMod p) : 43*p ≤ 100*#(overlap S h) := by
    have hh : h ∈ T+T+(T+T) := by rw [hall]; exact mem_univ _
    obtain ⟨i,hi,j,hj,rfl⟩ := mem_add.mp hh
    have := h1 i hi; have := h1 j hj; have := overlap_tri S i j; omega
  have hh := sum_le_sum (s := univ) fun t _ ↦ h2 t
  rw [sum_const,card_univ,ZMod.card,smul_eq_mul,← mul_sum,overlap_sum] at hh
  nlinarith only [hh,Nat.pow_le_pow_left hs' 2,show 0 < p^2 by positivity]

private theorem small_imbalance {V : Finset ℕ} (hp : p.Prime) (h : imbalance V p < 1/2500) :
    49*p ≤ 100*#(residues V p) ∧ 100*#(residues V p) ≤ 51*p := by
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  unfold imbalance at h
  set x : ℝ := 2 * (#(residues V p) : ℝ) / p - 1
  have hl : -(1/50) ≤ x := by nlinarith [sq_nonneg (x+1/50)]
  have hu : x ≤ 1/50 := by nlinarith [sq_nonneg (x-1/50)]
  unfold x at hl hu
  rw [le_sub_iff_add_le,le_div_iff₀ hp'] at hl
  rw [sub_le_iff_le_add,div_le_iff₀ hp'] at hu
  constructor
  · exact_mod_cast (show 49*(p:ℝ) ≤ 100*#(residues V p) by linarith)
  · exact_mod_cast (show 100*(#(residues V p):ℝ) ≤ 51*p by linarith)

theorem collisions_mono {U V : Finset ℕ} (h : U ⊆ V) (p : ℕ) :
    collisions U p ≤ collisions V p := by
  unfold collisions
  refine le_trans (sum_le_sum fun u _ ↦ sum_le_sum_of_subset_of_nonneg h ?_) ?_
  · intros; split <;> norm_num
  · exact sum_le_sum_of_subset_of_nonneg h fun _ _ _ ↦ sum_nonneg fun _ _ ↦ by split <;> norm_num

private theorem residues_overlap (V : Finset ℕ) (p d : ℕ) :
    residues (overlap V d) p ⊆ overlap (residues V p) d := by
  intro x hx
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨hu,hv⟩ := mem_filter.mp hu
  exact mem_filter.mpr ⟨mem_image_of_mem _ hu,mem_image.mpr ⟨_,hv,Nat.cast_add ..⟩⟩

private theorem collisions_nonneg (V : Finset ℕ) (p : ℕ) : 0 ≤ collisions V p := by
  rw [collisions_formula]; exact sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Collision lower bound with coefficient 3, not just 2. The exceptional
residue systems are paid for by their mean-square imbalances. -/
theorem period_collisions (hp : p.Prime) (D V : Finset ℕ) :
    3 * (#D : ℝ)^2 ≤ p * collisions D p + (if p = 2 then 3*(#D:ℝ)^2 else 0) +
      15000*(#D:ℝ) * ∑ d ∈ D, (imbalance V p + imbalance (overlap V d) p) := by
  let L (d : ℕ) := imbalance V p + imbalance (overlap V d) p
  let t (d : ℕ) := L d < 1/2500
  let S := D.filter t
  have hsn (d : ℕ) : 0 ≤ L d := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hbad : (#D : ℝ) - #S ≤ 2500 * ∑ d ∈ D, L d := by
    rw [sub_le_iff_le_add',mul_sum]
    have hd : (#D:ℝ) = ∑ _d ∈ D, (1:ℝ) := by simp
    have hs : (#S:ℝ) = ∑ d ∈ D, if t d then 1 else 0 := by simp [S]
    rw [hd,hs,← sum_add_distrib]
    refine sum_le_sum fun d _ ↦ ?_
    split
    · linarith [hsn d]
    · rename_i h; linarith [le_of_not_gt (show ¬L d < 1/2500 from h)]
  have hgood : 3 * (#S:ℝ)^2 ≤ p * collisions D p + (if p = 2 then 3*(#D:ℝ)^2 else 0) := by
    have hn := mul_nonneg (Nat.cast_nonneg (α := ℝ) p) (collisions_nonneg D p)
    by_cases h2 : p = 2
    · rw [if_pos h2]; refine le_add_of_nonneg_of_le hn ?_
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.pow_le_pow_left (card_filter_le D t) 2)
        (by norm_num)
    rw [if_neg h2,add_zero]
    rcases S.eq_empty_or_nonempty with hs|hs
    · simpa [hs] using hn
    have hlow (d : ℕ) (hd : d ∈ S) : imbalance V p < 1/2500 ∧
        imbalance (overlap V d) p < 1/2500 := by
      have hl : L d < 1/2500 := (mem_filter.mp hd).2
      unfold L at hl
      constructor <;> linarith [show 0 ≤ imbalance V p from sq_nonneg _,
        show 0 ≤ imbalance (overlap V d) p from sq_nonneg _]
    obtain ⟨d,hd⟩ := hs
    obtain ⟨hl,hu⟩ := small_imbalance hp (hlow d hd).1
    have hc : 3*#(residues S p) ≤ p := by
      refine periods_small hp h2 (residues V p) _ hl hu ?_
      intro x hx
      obtain ⟨d,hd,rfl⟩ := mem_image.mp hx
      exact (small_imbalance hp (hlow d hd).2).1.trans
        (Nat.mul_le_mul_left _ (card_le_card (residues_overlap V p d)))
    refine (mul_le_mul_of_nonneg_left (collisions_lower S p) (show (0:ℝ) ≤ 3 by norm_num)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul (by exact_mod_cast hc) (collisions_mono (filter_subset t D) p)
      (collisions_nonneg _ _) (by positivity)
  have ht := mul_le_mul_of_nonneg_left hbad (show (0:ℝ) ≤ 6 * #D by positivity)
  change 3 * (#D:ℝ)^2 ≤ _ + 15000*(#D:ℝ) * ∑ d ∈ D, L d
  linarith only [ht,hgood,sq_nonneg ((#D:ℝ)-#S)]

end
end Erdos431
