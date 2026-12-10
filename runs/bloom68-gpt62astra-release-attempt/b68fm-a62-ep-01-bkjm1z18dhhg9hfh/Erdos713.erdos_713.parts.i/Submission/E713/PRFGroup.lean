import Submission.E713.UAvg

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! The two tests in the reflection disjunction concern independent group coordinates. -/

namespace Erdos713Partial.Prism.PRF

variable {K : Type*} [AddCommGroup K] [Finite K]

def Allowed (g : K) (p : K × K) : Prop := 2 • (p.1 - p.2) = 0 ∨ 3 • p.1 = g

/-- A nonconstant multiplication map has all its fibers of density at most one half:
translate a fiber to a disjoint set of the same size. This also covers empty fibers. -/
private lemma half_miss (m : ℕ) (g b : K) (hb : m • b ≠ 0) :
    1/2 ≤ rate (fun x : K ↦ m • x ≠ g) := by
  let P (x : K) := m • x = g
  have hd (x : K) (hx : P (Equiv.addRight b x)) (h0 : P x) : False := by
    change m • (x + b) = g at hx
    change m • x = g at h0
    apply hb
    simpa [nsmul_add, h0] using hx
  have h := rate_mono (p := fun x ↦ P (Equiv.addRight b x)) (q := fun x ↦ ¬P x) hd
  rw [rate_comp_equiv (Equiv.addRight b) P] at h
  change (1:ℝ)/2 ≤ rate (fun x ↦ ¬P x)
  rw [rate_not] at h ⊢
  linarith

private lemma pow_card_of_killed (p : ℕ) [Fact p.Prime] (h : ∀ x : K, p • x = 0) :
    ∃ a : ℕ, Nat.card K = p ^ a := by
  have hP : IsPGroup p (Multiplicative K) := by
    apply isPGroup_iff_pow_pow_eq_one.mpr
    intro x
    refine ⟨1, ?_⟩
    apply Multiplicative.toAdd.injective
    simp [h]
  exact (IsPGroup.iff_card (G := Multiplicative K) (p := p)).mp hP

/-- Below failure rate `1/4`, one of the two primes annihilates the whole group. -/
theorem killed_of_rate (g : K) (h : rate (fun p ↦ ¬Allowed g p) < 1/4) :
    (∀ x : K, 2 • x = 0) ∨ ∀ x : K, 3 • x = 0 := by
  by_contra! hn
  obtain ⟨⟨b,hb⟩,c,hc⟩ := hn
  let e := Equiv.prodCongrRight (fun x : K ↦ Equiv.subLeft x)
  let A (x : K) := 3 • x ≠ g
  let B (y : K) := 2 • y ≠ 0
  have he : rate (fun p ↦ ¬Allowed g p) = rate A * rate B := calc
    rate (fun p ↦ ¬Allowed g p) = rate (fun p : K × K ↦ A (e p).1 ∧ B (e p).2) :=
      rate_congr (p := fun p ↦ ¬Allowed g p) (q := fun p ↦ A (e p).1 ∧ B (e p).2)
        (fun _ ↦ not_or.trans and_comm)
    _ = rate (fun p : K × K ↦ A p.1 ∧ B p.2) := rate_comp_equiv e (fun p ↦ A p.1 ∧ B p.2)
    _ = _ := rate_prod_and A B
  have hA : (1:ℝ)/2 ≤ rate A := half_miss 3 g c hc
  have hB : (1:ℝ)/2 ≤ rate B := half_miss 2 0 b hb
  rw [he] at h
  linarith [mul_le_mul hA hB (by norm_num) (rate_nonneg A)]

theorem pow_card_of_rate (g : K) (h : rate (fun p ↦ ¬Allowed g p) < 1/4) :
    (∃ a : ℕ, Nat.card K = 2^a) ∨ ∃ b : ℕ, Nat.card K = 3^b :=
  (killed_of_rate g h).imp (pow_card_of_killed 2) (pow_card_of_killed 3)

end Erdos713Partial.Prism.PRF
