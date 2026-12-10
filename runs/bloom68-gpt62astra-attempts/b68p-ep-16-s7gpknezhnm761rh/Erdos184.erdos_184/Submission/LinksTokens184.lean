import Submission.Select184

/-! The finite product with two independent uniform token slots. Left and
right tokens use different resources. An untested side has a dummy draw and
contributes no token to the footprint. -/
namespace EG184.Linking
noncomputable section
set_option linter.style.openClassical false
open scoped Classical
open Finset

abbrev Slots (n : ℕ) := Fin n × Fin n
abbrev Resource (E X : Type*) (n : ℕ) := E ⊕ (Bool × X × Fin n)
def slotAt {n : ℕ} (b : Bool) (q : Slots n) : Fin n := if b then q.2 else q.1

def footprint {E X : Type*} {n : ℕ} (edges : Finset E) (test : Bool → Prop)
    (port : Bool → X) (q : Slots n) : Finset (Resource E X n) :=
  edges.image Sum.inl ∪ (univ.filter test).image (fun b => .inr (b, port b, slotAt b q))

variable {E X : Type*} {n : ℕ}

@[simp] theorem physical_mem (edges : Finset E) (test : Bool → Prop) (port : Bool → X) (q : Slots n) (e : E) :
    Sum.inl e ∈ footprint edges test port q ↔ e ∈ edges := by simp [footprint]

@[simp] theorem token_mem (edges : Finset E) (test : Bool → Prop) (port : Bool → X) (q : Slots n)
    (b : Bool) (x : X) (s : Fin n) :
    Sum.inr (b,x,s) ∈ footprint edges test port q ↔ test b ∧ port b = x ∧ slotAt b q = s := by
  cases b <;> simp [footprint]

theorem footprint_card (edges : Finset E) (he : edges.card ≤ 2) (test : Bool → Prop) (port : Bool → X)
    (q : Slots n) : (footprint edges test port q).card ≤ 4 := by
  have h : (univ.filter test).card ≤ 2 := (card_filter_le ..).trans_eq (by simp)
  exact (card_union_le ..).trans (Nat.add_le_add (card_image_le.trans he) (card_image_le.trans h))

/-- The mass of one pair of slots over a base option of probability `p`. -/
def splitProb (n : ℕ) (p : ℝ) : ℝ := p / n / n

private theorem sum_slots (hn : 0 < n) (p : ℝ) : (∑ _q : Slots n, splitProb n p) = p := by
  have h : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  simp [splitProb, Fintype.card_prod, field]

private theorem sum_one_slot (hn : 0 < n) (b : Bool) (s : Fin n) (p : ℝ) :
    (∑ q : Slots n, if slotAt b q = s then splitProb n p else 0) = p / n := by
  have h : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  cases b with
  | false => rw [Fintype.sum_prod_type, sum_comm]; simp [slotAt, splitProb, field]
  | true => rw [Fintype.sum_prod_type]; simp [slotAt, splitProb, field]

variable {A : Type*} [Fintype A] (p : A → ℝ)

theorem split_total (hn : 0 < n) : (∑ z : A × Slots n, splitProb n (p z.1)) = ∑ a, p a := by
  rw [Fintype.sum_prod_type]; simp only [sum_slots hn]

variable [DecidableEq E] [DecidableEq X]
variable (edges : A → Finset E) (test : Bool → Prop) (port : A → Bool → X)

theorem split_edge (hn : 0 < n) (e : E) :
    (∑ z : A × Slots n with .inl e ∈ footprint (edges z.1) test (port z.1) z.2, splitProb n (p z.1)) =
      ∑ a with e ∈ edges a, p a := by
  rw [sum_filter, Fintype.sum_prod_type, sum_filter]
  apply sum_congr rfl; intro a _
  by_cases h : e ∈ edges a <;> simp [h, sum_slots hn]

theorem split_token (hn : 0 < n) (b : Bool) (x : X) (s : Fin n) :
    (∑ z : A × Slots n with .inr (b,x,s) ∈ footprint (edges z.1) test (port z.1) z.2, splitProb n (p z.1)) =
      (∑ a with test b ∧ port a b = x, p a) / n := by
  rw [sum_filter, Fintype.sum_prod_type, sum_filter, sum_div]
  apply sum_congr rfl; intro a _
  by_cases h : test b ∧ port a b = x
  · simp [h.1, h.2, sum_one_slot hn]
  · simp [← and_assoc, h]

end
end EG184.Linking
