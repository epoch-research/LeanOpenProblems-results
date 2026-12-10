import Submission.E713.PrismCutDefs

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Directed-edge form of the distinct two-step endpoint bound. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos713Partial.Prism.PFL
variable {V : Type} (S : Finset V)

private def row (E : Finset (V × V)) (x : V) := S.filter fun y ↦ (x,y) ∈ E

private theorem row_sum {E : Finset (V × V)} (hE : E ⊆ S ×ˢ S)
    {M : Type*} [AddCommMonoid M] (f : V → V → M) :
    ∑ p ∈ E, f p.1 p.2 = ∑ x ∈ S, ∑ y ∈ row S E x, f x y := by
  apply sum_finset_product'
  intro p
  exact ⟨fun hp ↦ ⟨(mem_product.mp (hE hp)).1, mem_filter.mpr ⟨(mem_product.mp (hE hp)).2,hp⟩⟩,
    fun h ↦ (mem_filter.mp h.2).2⟩

private theorem ratio_two {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 2 ≤ a/b + b/a := by
  field_simp
  nlinarith [sq_nonneg (a-b)]

/-- If every pair of distinct endpoints of a two-edge path in `H` is in `R`,
then the number of darts of `H` is at most the number of reserved darts plus `|S|`.
For an arc `xz`, `d(z) ≤ 1+r(x)`. Charge it `d(z)/d(x)`: reverse arcs have
combined charge at least two, and the total charge at `x` is at most `1+r(x)`. -/
theorem residual_bound (H R : Finset (V × V)) (hH : H ⊆ S ×ˢ S) (hR : R ⊆ S ×ˢ S)
    (hsym : ∀ {x z}, (x,z) ∈ H → (z,x) ∈ H)
    (hpath : ∀ {x y z}, (x,z) ∈ H → (z,y) ∈ H → x ≠ y → (x,y) ∈ R) :
    H.card ≤ R.card + S.card := by
  let d (x : V) := (row S H x).card
  let r (x : V) := (row S R x).card
  have positive {x z : V} (hx : (x,z) ∈ H) : 0 < (d x : ℝ) := by
    exact_mod_cast card_pos.mpr ⟨z, mem_filter.mpr ⟨(mem_product.mp (hH hx)).2,hx⟩⟩
  have hd {x z : V} (hx : (x,z) ∈ H) : d z ≤ r x + 1 := by
    apply (card_le_card (t := insert x (row S R x)) ?_).trans (card_insert_le ..)
    intro y hy
    obtain ⟨hyS,hzy⟩ := mem_filter.mp hy
    by_cases hxy : x = y
    · simp [hxy]
    · exact mem_insert_of_mem (mem_filter.mpr ⟨hyS,hpath hx hzy hxy⟩)
  let cost (x z : V) := (d z : ℝ) / d x
  have swap : ∑ p ∈ H, cost p.2 p.1 = ∑ p ∈ H, cost p.1 p.2 := by
    apply sum_equiv (Equiv.prodComm V V)
    · exact fun p ↦ ⟨fun h ↦ hsym h, fun h ↦ hsym h⟩
    · intro p hp; rfl
  have hlo : (H.card : ℝ) ≤ ∑ p ∈ H, cost p.1 p.2 := by
    have point (p : V × V) (hp : p ∈ H) : 2 ≤ cost p.1 p.2 + cost p.2 p.1 :=
      ratio_two (positive (x := p.2) (z := p.1) (hsym hp)) (positive (x := p.1) (z := p.2) hp)
    have hh := sum_le_sum point
    rw [sum_add_distrib, swap] at hh
    simp only [sum_const, nsmul_eq_mul] at hh
    linarith
  have hu (x : V) : ∑ z ∈ row S H x, cost x z ≤ (r x : ℝ) + 1 := by
    by_cases hx : d x = 0
    · simp [cost,hx]; positivity
    · calc
        _ ≤ ∑ _ ∈ row S H x, ((r x : ℝ)+1) / d x := by
          apply sum_le_sum; intro z hz
          exact div_le_div_of_nonneg_right (by exact_mod_cast hd (mem_filter.mp hz).2) (by positivity)
        _ = _ := by
          rw [sum_const, nsmul_eq_mul]
          change (d x : ℝ) * (((r x : ℝ)+1) / d x) = _
          field_simp [hx]
  have hr : (R.card : ℝ) = ∑ x ∈ S, (r x : ℝ) := by
    simpa [r] using row_sum S hR (fun _ _ ↦ (1:ℝ))
  have total := hlo.trans ((row_sum S hH cost).le.trans (sum_le_sum fun x _ ↦ hu x))
  rw [sum_add_distrib, ← hr] at total
  exact_mod_cast (show (H.card : ℝ) ≤ (R.card : ℝ) + S.card by simpa using total)

end Erdos713Partial.Prism.PFL
