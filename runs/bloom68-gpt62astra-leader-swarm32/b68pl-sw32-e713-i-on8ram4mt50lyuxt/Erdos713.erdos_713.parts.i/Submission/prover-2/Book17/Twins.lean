import Submission.Book17.Numeric
/-! # Near-twin neighborhoods in a near-optimal book-free graph

Symmetric finset-valued neighborhoods `s` represent the ambient undirected graph.
`p i` consists of `i` and its heavy common-neighborhood partners. An ordered wedge
`x-i-y` is called good if all the common neighbors of `x,y` belong to `p i`.
-/
noncomputable section
open Finset
open scoped BigOperators
namespace Erdos713.BookStability
variable {V : Type*} [Fintype V] [DecidableEq V]
/-- Symmetry of a finite incidence relation. -/
def IsSymmRow (s : V → Finset V) : Prop := ∀ v x, x∈s v ↔ v∈s x
/-- Real-valued codegree. -/
def cod (s : V → Finset V) (v z : V) : ℝ := (s v ∩ s z).card
/-- Closed wing, normalized by putative fiber size `b`. -/
def wingW (s p : V → Finset V) (b : ℝ) (i x : V) : ℝ := ((s x ∩ p i).card : ℝ) / b
/-- Number of bad terminal choices on the oriented edge from center `i` toward `x`. -/
def badW (s p : V → Finset V) (i x : V) : ℝ := ((s i).filter (fun y => ¬ s x ∩ s y ⊆ p i)).card
/-- Sum over ordered wedges including degenerate ones. -/
def wedgeSum (s : V → Finset V) (f : V → V → V → ℝ) : ℝ :=
  ∑ i, ∑ x ∈ s i, ∑ y ∈ s i, f i x y
/-- Good centers when the two terminals have been fixed. -/
def centers (s p : V → Finset V) (x y : V) : Finset V :=
  (s x ∩ s y).filter fun i => s x ∩ s y ⊆ p i
/-- Sum of squared codegrees to the selected partners. -/
def partSq (s p : V → Finset V) := total p (fun i z => (cod s i z)^2)
/-- First moment of codegrees to the partners of `i`. -/
def partM (s p : V → Finset V) (i : V) := ∑ z ∈ p i, cod s i z
/-- Sum of the local defects `c*(d-c)`. -/
def partDef (s p : V → Finset V) (i : V) := ∑ z ∈ p i, cod s i z * (drow s i - cod s i z)
/-- Neighborhood Hamming distance. -/
def ham (s : V → Finset V) (i z : V) : ℝ := ((s i \ s z).card : ℝ) + ((s z \ s i).card : ℝ)

theorem cod_comm (s : V → Finset V) (i z : V) : cod s i z = cod s z i := by simp [cod, inter_comm]
theorem cod_nonneg (s : V → Finset V) (i z : V) : 0 ≤ cod s i z := by dsimp [cod]; positivity
theorem cod_le (s : V → Finset V) (i z : V) : cod s i z ≤ drow s i := by
  dsimp [cod, drow]
  exact_mod_cast card_le_card (show s i ∩ s z ⊆ s i from inter_subset_left)
theorem ham_eq (s : V → Finset V) (i z : V) : ham s i z = drow s i+drow s z-2*cod s i z := by
  dsimp [ham, drow, cod]
  have h1 : ((s i \ s z).card : ℝ) + ((s i ∩ s z).card : ℝ) = (s i).card := by exact_mod_cast card_sdiff_add_card_inter (s i) (s z)
  have h2 : ((s z \ s i).card : ℝ) + ((s z ∩ s i).card : ℝ) = (s z).card := by exact_mod_cast card_sdiff_add_card_inter (s z) (s i)
  rw [inter_comm (s z)] at h2
  linarith

theorem wedgeSwap (s : V → Finset V) (hs : IsSymmRow s) (f : V → V → V → ℝ) :
    wedgeSum s f = ∑ x, ∑ y, ∑ i ∈ s x ∩ s y, f i x y := by
  calc
    _ = ∑ x, ∑ i ∈ s x, ∑ y ∈ s i, f i x y := sum_comm' (fun i x => by simpa using hs i x)
    _ = _ := sum_congr rfl fun x _ => sum_comm' (fun i y => by simp [hs i y])

private theorem cod2_swap (s p : V → Finset V) (hs : IsSymmRow s) :
    partSq s p = wedgeSum s (fun i x y => (((s x ∩ s y) ∩ p i).card : ℝ)) := by
  apply sum_congr rfl
  intro i _
  calc
    ∑ z ∈ p i, (cod s i z)^2 = ∑ z ∈ p i, ∑ x ∈ s i ∩ s z, ∑ _y ∈ s i ∩ s z, (1:ℝ) := by
      simp [cod, sq]
    _ = ∑ x ∈ s i, ∑ z ∈ p i ∩ s x, ∑ _y ∈ s i ∩ s z, (1:ℝ) :=
      sum_comm' (fun z x => by simp only [mem_inter, hs z x]; tauto)
    _ = ∑ x ∈ s i, ∑ y ∈ s i, ∑ _z ∈ (s x ∩ s y) ∩ p i, (1:ℝ) :=
      sum_congr rfl fun x _ => sum_comm' (fun z y => by simp only [mem_inter, hs z y]; tauto)
    _ = _ := by simp

theorem partM_wing (s p : V → Finset V) (hs : IsSymmRow s) (b : ℝ) (hb : 0 < b) (i : V) :
    partM s p i = b * ∑ x ∈ s i, wingW s p b i x := by
  calc
    partM s p i = ∑ z ∈ p i, ∑ _x ∈ s i ∩ s z, (1 : ℝ) := by simp [partM, cod]
    _ = ∑ x ∈ s i, ∑ _z ∈ s x ∩ p i, (1 : ℝ) :=
      sum_comm' (fun z x => by simp only [mem_inter, hs z x]; tauto)
    _ = _ := by simp [wingW, mul_sum, mul_div_cancel₀ _ hb.ne', div_eq_inv_mul, ← mul_assoc, hb.ne']

private theorem center_mass (s p : V → Finset V) (hs : IsSymmRow s) :
    (∑ x, ∑ y, ((centers s p x y).card : ℝ)) + total s (badW s p) = ∑ i, (drow s i)^2 := by
  let f := fun (i x y : V) => if s x ∩ s y ⊆ p i then (1:ℝ) else 0
  have h1 : wedgeSum s f = ∑ x, ∑ y, ((centers s p x y).card : ℝ) := by
    rw [wedgeSwap s hs]
    simp [f, centers]
  rw [← h1]
  simp only [wedgeSum, total, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  calc
    _ = ∑ x ∈ s i, ∑ _y ∈ s i, (1:ℝ) := by
      refine sum_congr rfl (fun x _ => ?_)
      simp only [badW, f, ← sum_boole, ← sum_add_distrib]
      refine sum_congr rfl (fun y _ => ?_)
      split_ifs <;> simp_all
    _ = _ := by simp [drow, sq]

theorem good_mass_energy (s p : V → Finset V) (hs : IsSymmRow s) :
    ((∑ i, (drow s i)^2) - total s (badW s p))^2 ≤ (Fintype.card V : ℝ)^2 * partSq s p := by
  let g := fun x y => ((centers s p x y).card : ℝ)
  have h2 : (∑ x, ∑ y, (g x y)^2) ≤ partSq s p := by
    rw [cod2_swap s p hs, wedgeSwap s hs]
    refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
    let c := s x ∩ s y
    let t := centers s p x y
    have ht : t ⊆ c := filter_subset _ _
    change (t.card : ℝ)^2 ≤ ∑ i ∈ c, ((c ∩ p i).card : ℝ)
    calc
      _ ≤ (t.card : ℝ) * c.card := by
        rw [sq]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast card_le_card ht) (by positivity)
      _ = ∑ _i ∈ t, (c.card : ℝ) := by simp
      _ = ∑ i ∈ t, ((c ∩ p i).card : ℝ) := sum_congr rfl fun i hi => by
        have hh := (mem_filter.mp (show i∈c.filter (fun i => c ⊆ p i) from hi)).2
        rw [inter_eq_left.mpr hh]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg ht fun _ _ _ => by positivity
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (V×V)) (fun _ => (1:ℝ)) (fun xy => g xy.1 xy.2)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, card_univ, Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type] at hcs
  have hg : (∑ i, (drow s i)^2) - total s (badW s p) = ∑ x, ∑ y, g x y := by linarith only [center_mass s p hs]
  rw [hg, sq (Fintype.card V:ℝ)]
  exact hcs.trans <| mul_le_mul_of_nonneg_left h2 (by positivity)

private theorem wedge_recip (s : V → Finset V) (hs : IsSymmRow s) :
    wedgeSum s (fun _ x y => 1 / cod s x y) ≤ (Fintype.card V : ℝ)^2 := by
  rw [wedgeSwap s hs]
  calc
    _ ≤ ∑ _x : V, ∑ _y : V, (1:ℝ) := sum_le_sum fun x _ => sum_le_sum fun y _ => by
      simp only [sum_const, nsmul_eq_mul, cod]
      by_cases h : ((s x ∩ s y).card:ℝ)=0
      · simp [h]
      · simp [h]
    _ = _ := by simp [sq]

theorem reciproc_wing (s p : V → Finset V) (hs : IsSymmRow s) (b : ℝ) (hb : 0 < b)
    (hself : ∀ i, i∈p i) :
    total s (fun i x => drow s i / wingW s p b i x) ≤ b * ((Fintype.card V : ℝ)^2 + total s (badW s p)) := by
  let bad := fun i x y => if s x ∩ s y ⊆ p i then (0:ℝ) else 1
  have hinc (i x y) (hx : x∈s i) (hy : y∈s i) :
      1/wingW s p b i x ≤ b*(1/cod s x y+bad i x y) := by
    have hxn := (hs i x).mp hx
    have hyn := (hs i y).mp hy
    have hw : (0:ℝ) < (s x ∩ p i).card := by exact_mod_cast card_pos.mpr ⟨i, mem_inter.mpr ⟨hxn,hself i⟩⟩
    have hc : 0 < cod s x y := by dsimp [cod]; exact_mod_cast card_pos.mpr ⟨i, mem_inter.mpr ⟨hxn,hyn⟩⟩
    dsimp [wingW, bad]
    split_ifs with h
    · have hj : cod s x y ≤ ((s x ∩ p i).card:ℝ) := by dsimp [cod]; exact_mod_cast card_le_card (subset_inter inter_subset_left h)
      field_simp
      nlinarith [mul_le_mul_of_nonneg_left hj hb.le]
    · have h₀ : (1:ℝ) ≤ (s x ∩ p i).card := by
        exact_mod_cast Nat.succ_le_of_lt (show 0 < (s x ∩ p i).card by exact_mod_cast hw)
      have hz := mul_le_mul_of_nonneg_right h₀ hc.le
      field_simp
      nlinarith [mul_nonneg hb.le hw.le, mul_le_mul_of_nonneg_left hz hb.le]
  have heq : total s (fun i x => drow s i / wingW s p b i x) = wedgeSum s (fun i x _ => 1/wingW s p b i x) := by
    simp [total, wedgeSum, drow, div_eq_mul_inv]
  rw [heq]
  calc
    _ ≤ wedgeSum s (fun i x y => b * (1/cod s x y + bad i x y)) := sum_le_sum fun i _ => sum_le_sum fun x hx => sum_le_sum fun y hy => hinc i x y hx hy
    _ = b * (wedgeSum s (fun _ x y => 1/cod s x y) + total s (badW s p)) := by
      simp only [wedgeSum, total, ← mul_sum, badW, ← sum_boole, sum_add_distrib]
      congr 3 <;> simp only [bad, ite_not]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add_left (wedge_recip s hs) _) hb.le
end Erdos713.BookStability
