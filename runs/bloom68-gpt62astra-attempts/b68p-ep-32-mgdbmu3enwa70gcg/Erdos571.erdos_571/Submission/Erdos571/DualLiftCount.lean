import Submission.Erdos571.DualPath
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-! Counting simultaneous extensions of bounded local prescriptions. -/
namespace E571Work.Dual.Lift
open Finset Function
noncomputable section
open scoped Classical

/-- Exact extension count for a genuinely partial assignment, with no
nonemptiness assumption on its domain, complement, or palette. -/
theorem card_partial_extensions {A T : Type*} [Fintype A] [Fintype T] (D : Finset A) (a : D → T) :
    (univ.filter (fun g : A → T ↦ ∀ x, ∀ hx : x ∈ D, g x = a ⟨x,hx⟩)).card =
      Fintype.card T ^ (Fintype.card A - D.card) := by
  let t (x : A) : Finset T := if h : x ∈ D then {a ⟨x,h⟩} else univ
  have he : univ.filter (fun g : A → T ↦ ∀ x, ∀ hx : x ∈ D, g x = a ⟨x,hx⟩) = Fintype.piFinset t := by
    ext g; simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h x; by_cases hx : x ∈ D <;> simp [t,hx,h]
    · intro h x hx; simpa [t,hx] using h x
  rw [he,Fintype.card_piFinset]
  have hc (x : A) : (t x).card = if x ∈ D then 1 else Fintype.card T := by
    by_cases hx : x ∈ D <;> simp [t,hx]
  simp_rw [hc]; rw [prod_ite]; simp [← sdiff_eq_filter, ← compl_eq_univ_sdiff, card_compl]

/-- Convenient form when prescribed values are given by restricting a map. -/
theorem card_extensions {A T : Type*} [Fintype A] [Fintype T] (D : Finset A) (a : A → T) :
    (univ.filter (fun g : A → T ↦ ∀ x ∈ D, g x = a x)).card =
      Fintype.card T ^ (Fintype.card A - D.card) := card_partial_extensions D (fun x ↦ a x.val)

/-- Among finitely many tests, each implied by a prescription on at most `m`
coordinates, a single assignment passes a fraction at least `1 / |T|^m`. -/
theorem exists_slots {I A T : Type*} [Fintype A] [Fintype T] [Nonempty T]
    (X : Finset I) (m : ℕ) (ok : I → (A → T) → Prop)
    (local_test : ∀ p ∈ X, ∃ (D : Finset A) (a : A → T), D.card ≤ m ∧
      ∀ g, (∀ x ∈ D, g x = a x) → ok p g) :
    ∃ (g : A → T) (Y : Finset I), Y ⊆ X ∧ X.card ≤ Fintype.card T ^ m * Y.card ∧
      ∀ p ∈ Y, ok p g := by
  let k := Fintype.card T
  let n := Fintype.card A
  have hk : 0 < k := Fintype.card_pos
  let passed (g : A → T) := X.filter (fun p ↦ ok p g)
  obtain ⟨g,_,hmax⟩ := univ.exists_max_image (fun g ↦ (passed g).card) univ_nonempty
  refine ⟨g,passed g,filter_subset ..,?_,fun _ hp ↦ (mem_filter.mp hp).2⟩
  have row (p) (hp : p ∈ X) : k^(n-m) ≤ (univ.bipartiteAbove ok p).card := by
    obtain ⟨D,a,hd,ha⟩ := local_test p hp
    calc k^(n-m) ≤ k^(n-D.card) := Nat.pow_le_pow_right hk (by omega)
         _ = _ := (card_extensions D a).symm
         _ ≤ _ := card_le_card (fun g hg ↦ mem_filter.mpr ⟨mem_univ _, ha g (mem_filter.mp hg).2⟩)
  have hd := card_nsmul_le_card_nsmul (R := ℕ) ok row (fun g' hg' ↦ hmax g' hg')
  simp only [nsmul_eq_mul,card_univ,Fintype.card_fun] at hd
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hk (n-m))
  calc X.card * k^(n-m) ≤ k^n * (passed g).card := hd
       _ ≤ k^(m+(n-m)) * (passed g).card := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hk (by omega))
       _ = _ := by rw [pow_add]; ac_rfl

end
end E571Work.Dual.Lift
