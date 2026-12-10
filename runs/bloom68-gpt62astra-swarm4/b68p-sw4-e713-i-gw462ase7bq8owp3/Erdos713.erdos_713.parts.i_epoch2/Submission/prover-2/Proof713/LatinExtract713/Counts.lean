import Submission.Proof713.Twins713.Common

/-! # Weighted wedges and the near-equality estimates for the three pencils

`B = Twins.excess G 1` is **ordered** excess, and diagonals never contribute to it.
`missing G x` includes the diagonal, so that the ordinary relation is irreflexive.
All auxiliary counts are in `ℕ`, with no divisions or asymptotic assumptions. -/

namespace Erdos713.LatinExtract
open Finset SimpleGraph Erdos713.Twins
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]

def nb (G : SimpleGraph V) (x : V) : Finset V := univ.filter (G.Adj x)
@[simp] theorem mem_nb {G : SimpleGraph V} {x y : V} : y ∈ nb G x ↔ G.Adj x y := by simp [nb]

def deg (G : SimpleGraph V) (x : V) : ℕ := #(nb G x)

theorem deg_eq_degree (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    deg G x = G.degree x := by
  rw [deg, ← card_neighborFinset_eq_degree]
  congr 1; ext; simp

@[simp] theorem cg_self (G : SimpleGraph V) (x : V) : cg G x x = deg G x := by
  unfold cg deg; congr 1; ext; simp

theorem sum_deg (G : SimpleGraph V) : ∑ x, deg G x = #(flags G) := by
  simp only [deg, nb, flags, card_filter, Fintype.sum_prod_type]

/-- Ordered wedges with a repeated endpoint allowed. -/
def Q (G : SimpleGraph V) : ℕ := ∑ v, deg G v ^ 2

/-- Common-neighbor excess at an ordered *off-diagonal* pair. -/
def spill (G : SimpleGraph V) (x y : V) : ℕ := if x ≠ y then cg G x y - 1 else 0

theorem sum_spill (G : SimpleGraph V) : ∑ x, ∑ y, spill G x y = excess G 1 := by
  simp only [excess, Fintype.sum_prod_type, spill]

def Ordinary (G : SimpleGraph V) (x y : V) : Prop := x ≠ y ∧ cg G x y = 1

def missing (G : SimpleGraph V) (x : V) : Finset V := univ.filter fun y ↦ ¬ Ordinary G x y

def M (G : SimpleGraph V) := ∑ x, #(missing G x)

/-- Collision budget between the entire pencils at `x,y`; no penalty for `r=s`. -/
def load (G : SimpleGraph V) (x y : V) := ∑ r ∈ nb G x, ∑ s ∈ nb G y, spill G r s

def wedge (G : SimpleGraph V) (h : V) (w : V → V → ℕ) :=
  ∑ x ∈ nb G h, ∑ y ∈ nb G h, w x y

/-- Re-index ordered wedges even with weights depending on the two endpoints. -/
theorem sum_wedge (G : SimpleGraph V) (w : V → V → ℕ) :
    ∑ h, wedge G h w = ∑ x, ∑ y, cg G x y * w x y := by
  have localEq (h : V) : wedge G h w = ∑ x, ∑ y, if h ∈ cn G x y then w x y else 0 := by
    rw [wedge, nb, sum_filter]
    apply sum_congr rfl; intro x _
    by_cases hx : G.Adj h x
    · simp only [hx, if_true, sum_filter]
      apply sum_congr rfl; intro y _; simp [hx.symm, G.adj_comm y h]
    · simp [hx, mem_cn, show ¬G.Adj x h from fun ht ↦ hx ht.symm]
  simp_rw [localEq]
  rw [sum_comm]
  apply sum_congr rfl; intro x _
  rw [sum_comm]
  apply sum_congr rfl; intro y _
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, cg]; simp

theorem sum_cg (G : SimpleGraph V) : (∑ x, ∑ y, cg G x y) = Q G := by
  simpa [Q, wedge, deg, sq] using (sum_wedge G (fun _ _ ↦ 1)).symm

/-- Cauchy--Schwarz lower bound, with no pointwise lower degree bound needed. -/
theorem flags_sq_le (G : SimpleGraph V) : #(flags G) ^ 2 ≤ Fintype.card V * Q G := by
  simpa only [one_mul, one_pow, sum_const, card_univ, smul_eq_mul, mul_one, Q, sum_deg]
    using sum_mul_sq_le_sq_mul_sq (univ : Finset V) (fun _ ↦ 1) (deg G)

/-- Near-maximal edge counts and small excess force all but few pairs to be ordinary. -/
theorem missing_add_Q_le (G : SimpleGraph V) :
    M G + Q G ≤ Fintype.card V ^ 2 + #(flags G) + 2 * excess G 1 := by
  have localLe (x y : V) : (if ¬ Ordinary G x y then 1 else 0) + cg G x y ≤
      1 + (if x = y then deg G x else 0) + 2 * spill G x y := by
    by_cases he : x = y
    · subst y; simp [Ordinary, spill]
    · by_cases hc : cg G x y = 1
      · simp [Ordinary, spill, he, hc]
      · simp [Ordinary, spill, he, hc]; omega
  calc
    _ = ∑ x : V, ∑ y : V, ((if ¬ Ordinary G x y then 1 else 0) + cg G x y) := by
      simp [M, missing, card_filter, sum_add_distrib, sum_cg, ite_not]
    _ ≤ ∑ x : V, ∑ y : V, (1 + (if x = y then deg G x else 0) + 2 * spill G x y) :=
      sum_le_sum fun x _ ↦ sum_le_sum fun y _ ↦ localLe x y
    _ = _ := by simp [sum_add_distrib, ← mul_sum, sum_spill, sum_deg, sq]

/-- Reversibility of one incidence hop. -/
theorem sum_nb_right (G : SimpleGraph V) (f : V → ℕ) :
    ∑ x, ∑ y ∈ nb G x, f y = ∑ y, deg G y * f y := by
  simp only [nb, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl; intro y _
  simp_rw [G.adj_comm _ y]
  rw [← sum_filter]; simp [deg, nb]

/-- The total charge for repeated label pairs is at most `D² B`, not a fourth moment. -/
theorem sum_load_le (G : SimpleGraph V) (D : ℕ) (hd : ∀ x, deg G x ≤ D) :
    (∑ x, ∑ y, load G x y) ≤ D^2 * excess G 1 := by
  calc
    _ = ∑ x, ∑ r ∈ nb G x, ∑ y, ∑ s ∈ nb G y, spill G r s := by
      apply sum_congr rfl; intro x _; unfold load; rw [sum_comm]
    _ = ∑ r, deg G r * ∑ s, deg G s * spill G r s := by simp_rw [sum_nb_right]
    _ ≤ ∑ r, D * ∑ s, D * spill G r s := by
      apply sum_le_sum; intro r _; exact Nat.mul_le_mul (hd r) (sum_le_sum fun s _ ↦ Nat.mul_le_mul_right _ (hd s))
    _ = _ := by simp_rw [← mul_sum, sum_spill, ← mul_assoc, sq]

/-- A nonordinary wedge costs `n`, regardless of how many bad directions co-occur.
An ordinary wedge pays for missed corners and collisions of its two pencils. -/
def cost (G : SimpleGraph V) (x y : V) : ℕ :=
  if Ordinary G x y then #(missing G x) + #(missing G y) + load G x y else Fintype.card V

/-- Total upper bound for the pair costs under the wedge sampling measure. -/
def budget (G : SimpleGraph V) (D : ℕ) : ℕ :=
  Fintype.card V * (#(flags G) + 2 * excess G 1) + 2 * Fintype.card V * M G + D^2 * excess G 1

theorem sum_wedge_cost_le (G : SimpleGraph V) (D : ℕ) (hd : ∀ x, deg G x ≤ D) :
    ∑ h, wedge G h (cost G) ≤ budget G D := by
  let n := Fintype.card V
  have hp (x y : V) : cg G x y * cost G x y ≤
      n*((if x = y then deg G x else 0) + 2 * spill G x y) +
      #(missing G x) + #(missing G y) + load G x y := by
    by_cases ho : Ordinary G x y
    · simp only [cost, ho, if_true, ho.2, one_mul]; omega
    · simp only [cost, ho, if_false]
      suffices cg G x y ≤ (if x = y then deg G x else 0) + 2 * spill G x y by
        calc
          _ = n * cg G x y := Nat.mul_comm _ _
          _ ≤ _ := (Nat.mul_le_mul_left _ this).trans (by omega)
      by_cases h : x = y
      · subst y; simp [spill]
      · have hc : cg G x y ≠ 1 := fun e ↦ ho ⟨h,e⟩
        simp [spill, h]; omega
  rw [sum_wedge]
  apply (sum_le_sum fun x (_ : x ∈ univ) ↦ sum_le_sum fun y (_ : y ∈ univ) ↦ hp x y).trans
  have hsum : (∑ x : V, ∑ y : V,
        (n*((if x = y then deg G x else 0) + 2 * spill G x y) +
        #(missing G x) + #(missing G y) + load G x y)) =
      n*(#(flags G)+2*excess G 1) + n*M G + n*M G + ∑ x, ∑ y, load G x y := by
    simp only [sum_add_distrib, ← mul_sum, sum_ite_eq, mem_univ, if_true, sum_deg, sum_spill,
      sum_const, card_univ, smul_eq_mul, M, n]
  rw [hsum]; dsimp only [budget, n]; rw [Nat.mul_assoc 2]; have := sum_load_le G D hd; omega

end
end Erdos713.LatinExtract
