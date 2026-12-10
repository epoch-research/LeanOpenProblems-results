import Submission.HeavyTagPeak713

/-! Counting oriented finite relations by their indicator functions. -/
namespace HeavyTag713.Core
open SimpleGraph Finset
open scoped Classical

noncomputable def bit (p : Prop) : ℕ := if p then 1 else 0

@[simp] theorem bit_true : bit True = 1 := by simp [bit]
@[simp] theorem bit_false : bit False = 0 := by simp [bit]

theorem bit_and (p q : Prop) : bit (p ∧ q) = bit p * bit q := by
  by_cases h : p <;> simp [bit,h]

theorem bit_le {p q : Prop} (h : p → q) : bit p ≤ bit q := by
  by_cases hp : p <;> simp_all [bit]

theorem bit_or_le (p q : Prop) : bit (p ∨ q) ≤ bit p + bit q := by
  by_cases hp : p <;> simp [bit,hp]

variable {V : Type*} [Fintype V]

theorem sum_bit (p : V → Prop) : ∑ x, bit (p x) = (univ.filter p).card := by
  classical simp [bit]

theorem sum_bit_mem (s : Finset V) : ∑ x : V, bit (x ∈ s) = s.card := by
  simp [sum_bit]

/-- The total size of a binary relation, with the first argument as rows. -/
noncomputable def mass {W : Type*} [Fintype W] (p : V → W → Prop) := ∑ x, ∑ y, bit (p x y)

theorem mass_swap {W : Type*} [Fintype W] (p : V → W → Prop) :
    mass (fun y x => p x y) = mass p := Finset.sum_comm

theorem mass_mono {W : Type*} [Fintype W] {p q : V → W → Prop}
    (h : ∀ x y, p x y → q x y) : mass p ≤ mass q := by
  apply Finset.sum_le_sum; intro x _; apply Finset.sum_le_sum; intro y _; exact bit_le (h x y)

theorem mass_or_le {W : Type*} [Fintype W] (p q : V → W → Prop) :
    mass (fun x y => p x y ∨ q x y) ≤ mass p + mass q := by
  simp only [mass, ← Finset.sum_add_distrib]
  exact sum_le_sum fun x _ => sum_le_sum fun y _ => bit_or_le _ _

theorem mass_prod {W : Type*} [Fintype W] (p : V → Prop) (q : W → Prop) :
    mass (fun x y => p x ∧ q y) = (∑ x, bit (p x)) * ∑ y, bit (q y) := by
  simp only [mass, bit_and, ← Finset.mul_sum, ← Finset.sum_mul]

theorem bit_degree (G : SimpleGraph V) (x : V) : ∑ y, bit (G.Adj x y) = G.degree x := by
  rw [sum_bit, ← G.neighborFinset_eq_filter, card_neighborFinset_eq_degree]

theorem mass_adj (G : SimpleGraph V) : mass G.Adj = 2 * G.edgeFinset.card := by
  simp only [mass,bit_degree,sum_degrees_eq_twice_card_edges]

end HeavyTag713.Core
