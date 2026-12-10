import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Max

/-! An exact two-way exchange for probability vectors having a common maximal
atom `o`. Avoid the diagonal at every other atom, keeping the conditional
atom at `o` maximal after a non-`o` choice on either side. -/
namespace ApexPair
noncomputable section
open Finset
variable {W : Type*} [Fintype W] [DecidableEq W]

def hit (A : Finset W) (x : W) : ℝ := if x ∈ A then 1 else 0

private lemma sum_hit (A : Finset W) : (∑ x, hit A x) = (A.card:ℝ) := by
  simp [hit,sum_ite_mem]

/-- Finite layer cake in conic (non-normalized) coordinates. -/
private lemma cone (o : W) (p : W → ℝ) (nn : ∀ x, 0 ≤ p x) (maxi : ∀ x, p x ≤ p o) :
    ∃ a : Finset W → ℝ, (∀ A, 0 ≤ a A) ∧ ∀ x, (∑ A, a A * hit (insert o A) x) = p x := by
  classical
  -- Keep the DecidableEq for the inserted sets fixed throughout.
  let supp (f : W → ℝ) := univ.filter (fun x => 0 < f x)
  induction h : (supp p).card using Nat.strong_induction_on generalizing p with
  | h n ih =>
    by_cases hs : (supp p).Nonempty
    · obtain ⟨z,hz,hmin⟩ := exists_min_image (supp p) p hs
      have pos (x : W) : x ∈ supp p ↔ 0 < p x := by simp [supp]
      have hz' := (pos z).mp hz
      have ho : o ∈ supp p := (pos o).mpr (hz'.trans_le (maxi z))
      let r (x : W) := p x - p z * hit (supp p) x
      have rn x : 0 ≤ r x := by
        by_cases hx : x ∈ supp p
        · simpa [r,hit,hx] using sub_nonneg.mpr (hmin x hx)
        · simpa [r,hit,hx] using nn x
      have rm x : r x ≤ r o := by
        by_cases hx : x ∈ supp p
        · simpa [r,hit,hx,ho] using maxi x
        · have he : p x = 0 := ((not_lt.mp (fun he => hx ((pos x).mpr he)))).antisymm (nn x)
          simpa [r,hit,hx,he] using (rn o)
      have sub : supp r ⊆ supp p := by
        intro x hx; by_contra hno
        have hrx : 0 < r x := by simpa [supp] using hx
        exact hno ((pos x).mpr (by simpa [r,hit,hno] using hrx))
      have hz0 : z ∉ supp r := by simp [supp,r,hit,show 0 < p z from hz']
      obtain ⟨a,ha,hap⟩ := ih _ ((card_lt_card ((ssubset_iff_of_subset sub).mpr ⟨z,hz,hz0⟩)).trans_eq h) r rn rm rfl
      refine ⟨fun A => a A + if A = supp p then p z else 0, fun A => add_nonneg (ha A) (by split <;> simp [nn]), ?_⟩
      intro x
      simp only [add_mul,sum_add_distrib,hap,ite_mul,zero_mul,Finset.sum_ite_eq',mem_univ,if_true]
      rw [insert_eq_of_mem ho]; simp [r]
    · have h0 (x : W) : p x = 0 := (not_lt.mp (fun hx => hs ⟨x,by simp [supp,hx]⟩)).antisymm (nn x)
      exact ⟨0,by simp,by simp [h0]⟩

/-- Balanced correction to a product of two indicator vectors. -/
private def cell (A B : Finset W) (x y : W) : ℝ :=
  let C := A ∩ B
  let c := (C.card : ℝ)
  let r := (c-1)⁻¹
  hit A x * hit B y + if x ∈ C then hit C y * r - (if y=x then c*r else 0) else 0

omit [Fintype W] in
private lemma cell_sym (A B : Finset W) (x y : W) : cell A B x y = cell B A y x := by
  simp only [cell,inter_comm B A,mul_comm (hit B y) (hit A x)]
  by_cases he : x=y
  · simp [he]
  · by_cases hx : x∈A∩B <;> by_cases hy : y∈A∩B <;> simp [hit,hx,hy,he,Ne.symm he]

private lemma cell_row (A B : Finset W) (x : W) : (∑ y, cell A B x y) = hit A x * B.card := by
  simp only [cell,sum_add_distrib,← mul_sum,sum_hit]
  rw [add_eq_left]
  by_cases hx : x∈A∩B <;> simp [hx,sum_sub_distrib,← sum_mul,sum_hit]

omit [Fintype W] in
private lemma cell_diag (A B : Finset W) (x : W) (hc : (A∩B).card ≠ 1) : cell A B x x = 0 := by
  by_cases h : x∈A∩B
  · have ha := (mem_inter.mp h).1; have hb := (mem_inter.mp h).2
    have hne : ((A∩B).card:ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hc)
    simp [cell,hit,h,ha,hb]; field_simp; ring
  · simp only [cell,if_neg h,add_zero,hit]; split <;> split <;> simp_all

omit [Fintype W] in
private lemma cell_good {o : W} (A B : Finset W) (ha : o∈A) (hb : o∈B) :
    (∀ x y, 0 ≤ cell A B x y) ∧ (∀ x, x ≠ o → cell A B x x = 0) ∧
    ∀ x, x ≠ o → ∀ y, cell A B x y ≤ cell A B x o := by
  have ho : o∈A∩B := mem_inter.mpr ⟨ha,hb⟩
  have hc : 1 ≤ (A∩B).card := card_pos.mpr ⟨o,ho⟩
  have hr : (0:ℝ) ≤ (((A∩B).card:ℝ)-1)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr (by exact_mod_cast hc))
  have nn x y : 0 ≤ cell A B x y := by
    by_cases he : y=x
    · subst y; by_cases h : (A∩B).card = 1
      · simp [cell,h,hit]; split_ifs <;> norm_num
      · rw [cell_diag _ _ _ h]
    · by_cases hx : x∈A <;> by_cases hx' : x∈B <;> by_cases hy : y∈A <;> by_cases hy' : y∈B <;> simp [cell,hit,hx,hx',hy,hy',he] ; linarith only [hr]
  have diag x (hxo : x≠o) : cell A B x x=0 := by
    by_cases hx : x∈A∩B
    · exact cell_diag _ _ _ (one_lt_card.mpr ⟨x,hx,o,ho,hxo⟩).ne'
    · simp only [cell,if_neg hx,add_zero,hit]; split <;> split <;> simp_all
  refine ⟨nn,diag,?_⟩
  intro x hxo y; by_cases he : y=x
  · subst y; rw [diag x hxo]; exact nn _ _
  · by_cases hx : x∈A <;> by_cases hx' : x∈B <;> by_cases hy : y∈A <;> by_cases hy' : y∈B <;> simp [cell,hit,hx,hx',hy,hy',ha,hb,hxo.symm,he] <;> first | exact ⟨o,ho⟩ | linarith only [hr]

/-- Unnormalized joint-mass interface. -/
theorem maximal_pair (o : W) (p q : W → ℝ) (pn : ∀ x, 0 ≤ p x) (qn : ∀ y, 0 ≤ q y)
    (pt : ∑ x, p x=1) (qt : ∑ y, q y=1) (pm : ∀ x, p x ≤ p o) (qm : ∀ y, q y ≤ q o) :
    ∃ c : W → W → ℝ, (∀ x y, 0 ≤ c x y) ∧ (∀ x, ∑ y, c x y = p x) ∧ (∀ y, ∑ x, c x y = q y) ∧
      (∀ x, x ≠ o → c x x = 0) ∧ (∀ x, x≠o → ∀ y, c x y ≤ c x o) ∧ (∀ y, y≠o → ∀ x, c x y ≤ c o y) := by
  obtain ⟨a,an,ap⟩ := cone o p pn pm
  obtain ⟨b,bn,bq⟩ := cone o q qn qm
  let S (A : Finset W) := insert o A
  have card_sum (t : Finset W → ℝ) (r : W → ℝ) (hr : ∀ x, ∑ A, t A * hit (S A) x = r x)
      (tot : ∑ x, r x = 1) : (∑ A, t A * (S A).card) = 1 := by
    calc
      _ = ∑ A, ∑ x, t A * hit (S A) x := by simp only [← mul_sum, sum_hit]
      _ = ∑ x, r x := by rw [sum_comm]; simp_rw [hr]
      _ = 1 := tot
  let E (f : Finset W → Finset W → ℝ) := ∑ A, ∑ B, a A * b B * f A B
  have sumE (f : W → Finset W → Finset W → ℝ) : ∑ z, E (f z) = E (fun A B => ∑ z, f z A B) := by
    simp only [E,mul_sum]; rw [sum_comm (γ := W) (α := Finset W)]; exact sum_congr rfl fun A _ => sum_comm
  have factor (f g : Finset W → ℝ) : E (fun A B => f A * g B) = (∑ A, a A * f A) * ∑ B, b B * g B := by
    rw [Fintype.sum_mul_sum]; apply sum_congr rfl; intro A _; apply sum_congr rfl; intro B _; ring
  have mono {f g : Finset W → Finset W → ℝ} (h : ∀ A B, f A B ≤ g A B) : E f ≤ E g :=
    sum_le_sum fun A _ => sum_le_sum fun B _ => mul_le_mul_of_nonneg_left (h A B) (mul_nonneg (an A) (bn B))
  have good A B := cell_good (S A) (S B) (mem_insert_self o A) (mem_insert_self o B)
  refine ⟨fun x y => E (fun A B => cell (S A) (S B) x y), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y; exact sum_nonneg fun A _ => sum_nonneg fun B _ => mul_nonneg (mul_nonneg (an A) (bn B)) ((good A B).1 x y)
  · intro x; rw [sumE (fun y A B => cell (S A) (S B) x y)]; simp_rw [cell_row]; rw [factor,card_sum b q bq qt,mul_one]; exact ap x
  · intro y; rw [sumE (fun x A B => cell (S A) (S B) x y)]
    simp_rw [cell_sym (S _) (S _) _ y,cell_row,mul_comm (hit _ y)]; rw [factor,card_sum a p ap pt,one_mul]; exact bq y
  · intro x h; simp [E,fun A B => (good A B).2.1 x h]
  · intro x hx y; exact mono fun A B => (good A B).2.2 _ hx _
  · intro y hy x; apply mono; intro A B; rw [cell_sym (S A),cell_sym (S A) (S B) o y]; exact (good B A).2.2 _ hy _

end
end ApexPair
