import Mathlib

/-! A positive density of distinct ordered pairs supplies many intervals
passing through *one* reading. Ties in readings are allowed. -/
namespace E101
open Finset
noncomputable section
open scoped Classical

/-- In a single left fiber at least half the pairs of right ends are in
nondecreasing order. Each lower end can serve as a test on the higher one. -/
private theorem sum_card_atMost {X α : Type*} [LinearOrder α] (B : Finset X) (f : X → α) :
    B.card^2 ≤ 2 * ∑ z ∈ B, (B.filter fun s => f s ≤ f z).card := by
  have h (z s : X) : (1 : ℕ) ≤ (if f s ≤ f z then 1 else 0) + (if f z ≤ f s then 1 else 0) := by
    rcases le_total (f s) (f z) with h | h <;> simp [h]
  calc
    B.card^2 = ∑ z ∈ B, ∑ s ∈ B, (1:ℕ) := by simp [sq]
    _ ≤ ∑ z ∈ B, ∑ s ∈ B, ((if f s ≤ f z then 1 else 0) + (if f z ≤ f s then 1 else 0)) :=
      sum_le_sum fun z _ => sum_le_sum fun s _ => h z s
    _ = 2 * ∑ z ∈ B, (B.filter fun s => f s ≤ f z).card := by
      simp_rw [sum_add_distrib]
      rw [sum_comm (f := fun z s => if f z ≤ f s then (1:ℕ) else 0), two_mul]
      simp [sum_boole]

/-- Sample a common test level from the *label* readings, not an arbitrary
real grid. The number of rows crossing it is at least `m²/(2 n²)`. -/
theorem exists_interval_cut {W R α : Type*} [Fintype W] [Nonempty W] [LinearOrder α]
    (A : Finset R) (l h : R → W) (v : W → α) (ord : ∀ r ∈ A, v (l r) ≤ v (h r))
    (inj : Set.InjOn (fun r => (l r, h r)) A) :
    ∃ p : α, A.card^2 ≤ 2*(Fintype.card W)^2*(A.filter fun r => p ∈ Set.Icc (v (l r)) (v (h r))).card := by
  let F (a : W) := A.filter fun r => l r = a
  let C (r : R) := univ.filter fun a => v a ∈ Set.Icc (v (l r)) (v (h r))
  have one (a : W) : (F a).card^2 ≤ 2 * ∑ r ∈ F a, (C r).card := by
    apply (sum_card_atMost (F a) (v ∘ h)).trans
    apply Nat.mul_le_mul_left _ (sum_le_sum ?_)
    intro r hr
    have er := (mem_filter.mp hr).2
    apply card_le_card_of_injOn h
    · intro s hs
      obtain ⟨hs, hh⟩ := mem_filter.mp hs
      obtain ⟨hm, es⟩ := mem_filter.mp hs
      exact mem_filter.mpr ⟨mem_univ _, (er.trans es.symm) ▸ ord s hm, hh⟩
    · intro x hx y hy e
      obtain ⟨hx,_⟩ := mem_filter.mp hx
      obtain ⟨hy,_⟩ := mem_filter.mp hy
      obtain ⟨hx,ex⟩ := mem_filter.mp hx
      obtain ⟨hy,ey⟩ := mem_filter.mp hy
      exact inj hx hy (Prod.ext (ex.trans ey.symm) e)
  have maps : Set.MapsTo l (A : Set R) (univ : Finset W) := fun _ _ => mem_univ _
  have eqcard : A.card = ∑ a, (F a).card := card_eq_sum_card_fiberwise maps
  have lower : A.card ^ 2 ≤ Fintype.card W * (2 * ∑ r ∈ A, (C r).card) := calc
    _ = (∑ a, (F a).card)^2 := congrArg (· ^ 2) eqcard
    _ ≤ _ := sq_sum_le_card_mul_sum_sq
    _ ≤ univ.card * ∑ a, (2 * ∑ r ∈ F a, (C r).card) := Nat.mul_le_mul_left _ (sum_le_sum fun a _ => one a)
    _ = _ := by simp only [F, ← mul_sum, sum_fiberwise_of_maps_to maps, card_univ]
  let pass (w : W) := (A.filter fun r => v w ∈ Set.Icc (v (l r)) (v (h r))).card
  have swap : ∑ r ∈ A, (C r).card = ∑ w, pass w := by
    simp only [C,pass,card_filter]; rw [sum_comm]
  obtain ⟨w,_,hw⟩ := univ.exists_max_image pass univ_nonempty
  have top : ∑ i, pass i ≤ Fintype.card W * pass w := by
    simpa using sum_le_sum (s := univ) (g := fun _ => pass w) hw
  refine ⟨v w, ?_⟩
  change A.card^2 ≤ 2*(Fintype.card W)^2*pass w
  rw [swap] at lower
  calc
    _ ≤ _ := lower
    _ ≤ Fintype.card W * (2 * (Fintype.card W * pass w)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ top)
    _ = _ := by ring

end
end E101
