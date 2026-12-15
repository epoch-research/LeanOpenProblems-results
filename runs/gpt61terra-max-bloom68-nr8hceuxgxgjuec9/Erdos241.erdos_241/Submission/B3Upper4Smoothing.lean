import Submission.B3Upper4Correlation
import Mathlib.Combinatorics.Additive.Energy

/-!
# Discrete smoothing for B₃ sets

The central object is `r A H x`, the number of representations `x=a+b+h`
with `a,b ∈ A` and `0 ≤ h < H`.  Its energy is counted both by value-fibres
and by shift-difference fibres.  No positivity assumption on `H` is needed
for the finite inequality.
-/

open Finset

namespace B3Upper4
set_option maxHeartbeats 4000000

/-- The ordered triples to be smoothed. -/
def triples (A : Finset ℕ) (H : ℕ) : Finset ((ℕ × ℕ) × ℕ) :=
  (A ×ˢ A) ×ˢ range H

/-- Value represented by a triple `(a,b,h)`. -/
def tripleValue (z : (ℕ × ℕ) × ℕ) : ℕ := z.1.1 + z.1.2 + z.2

/-- The finite smoothing function. -/
def r (A : Finset ℕ) (H x : ℕ) : ℕ :=
  ((triples A H).filter fun z => tripleValue z = x).card

/-- Pairs of smoothed triples with equal values. -/
def equalValuePairs (A : Finset ℕ) (H : ℕ) :
    Finset (((ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × ℕ)) :=
  ((triples A H) ×ˢ (triples A H)).filter fun z =>
    tripleValue z.1 = tripleValue z.2

/-- The discrete energy `∑ r(x)^2`. -/
def smoothEnergy (A : Finset ℕ) (H : ℕ) : ℕ := (equalValuePairs A H).card

/-- Pairs of smoothing shifts. -/
def shifts (H : ℕ) : Finset (ℕ × ℕ) := range H ×ˢ range H

/-- The signed difference of a pair of smoothing shifts. -/
def shiftDifference (p : ℕ × ℕ) : ℤ := (p.2 : ℤ) - (p.1 : ℤ)

lemma tripleValue_mem_range {A : Finset ℕ} {N H : ℕ} (hsub : A ⊆ Icc 1 N)
    {z : (ℕ × ℕ) × ℕ} (hz : z ∈ triples A H) :
    tripleValue z ∈ range (2*N+H) := by
  rcases z with ⟨⟨a,b⟩,s⟩
  simp only [triples, mem_product, mem_range] at hz
  rcases hz with ⟨⟨ha,hb⟩,hs⟩
  have haN := (mem_Icc.mp (hsub ha)).2
  have hbN := (mem_Icc.mp (hsub hb)).2
  simp only [tripleValue, mem_range]
  omega

/-- Total mass of the smoothing function. -/
theorem r_sum {A : Finset ℕ} {N H : ℕ} (hsub : A ⊆ Icc 1 N) :
    (∑ x ∈ range (2*N+H), r A H x) = A.card^2 * H := by
  have hm : Set.MapsTo tripleValue (triples A H) (range (2*N+H)) := by
    intro z hz
    exact tripleValue_mem_range hsub hz
  have hcard := card_eq_sum_card_fiberwise hm
  simpa [r, triples, pow_two, mul_assoc] using hcard.symm

/-- The sum of squared representation counts is the equal-value energy. -/
theorem r_sum_sq {A : Finset ℕ} {N H : ℕ} (hsub : A ⊆ Icc 1 N) :
    (∑ x ∈ range (2*N+H), (r A H x)^2) = smoothEnergy A H := by
  let U := equalValuePairs A H
  let S := range (2*N+H)
  have hm : Set.MapsTo (fun (z : (((ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × ℕ))) => tripleValue z.1) U S := by
    intro z hz
    change z ∈ equalValuePairs A H at hz
    have hz' := (mem_filter.mp hz).1
    exact tripleValue_mem_range hsub (mem_product.mp hz').1
  have hf (x : ℕ) :
      (U.filter fun z => tripleValue z.1 = x) =
      ((triples A H).filter fun z => tripleValue z = x) ×ˢ
        ((triples A H).filter fun z => tripleValue z = x) := by
    ext ⟨z,w⟩
    simp only [U, equalValuePairs, mem_filter, mem_product]
    constructor
    · rintro ⟨⟨⟨hz,hw⟩,heq⟩,hx⟩
      exact ⟨⟨hz,hx⟩,⟨hw,heq.symm.trans hx⟩⟩
    · rintro ⟨⟨hz,hx⟩,⟨hw,hwx⟩⟩
      exact ⟨⟨⟨hz,hw⟩,hx.trans hwx.symm⟩,hx⟩
  have hcard := card_eq_sum_card_fiberwise hm
  calc
    (∑ x ∈ S, (r A H x)^2) =
        ∑ x ∈ S, (U.filter fun z => tripleValue z.1 = x).card := by
          apply sum_congr rfl
          intro x hx
          rw [hf, card_product]
          simp only [r, pow_two]
    _ = smoothEnergy A H := by simpa [U, smoothEnergy] using hcard.symm

/-- Energy can instead be grouped by the two smoothing shifts. -/
theorem smoothEnergy_eq_sum_rho (A : Finset ℕ) (H : ℕ) :
    smoothEnergy A H = ∑ p ∈ shifts H, rho A (shiftDifference p) := by
  let U := equalValuePairs A H
  let S := shifts H
  let g : (((ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × ℕ)) → ℕ × ℕ := fun z => (z.1.2,z.2.2)
  have hm : Set.MapsTo g U S := by
    intro z hz
    change z ∈ equalValuePairs A H at hz
    simp only [equalValuePairs, triples, mem_filter, mem_product, mem_range] at hz
    change g z ∈ shifts H
    simp only [g, shifts, mem_product, mem_range]
    exact ⟨hz.1.1.2,hz.1.2.2⟩
  have hf (p : ℕ × ℕ) (hp : p ∈ S) :
      (U.filter fun z => g z = p).card = rho A (shiftDifference p) := by
    rcases p with ⟨s,t⟩
    change (s,t) ∈ shifts H at hp
    simp only [shifts, mem_product, mem_range] at hp
    unfold rho
    apply card_bij (fun z _ => (z.1.1,z.2.1))
    · rintro ⟨⟨⟨a,b⟩,s'⟩,⟨⟨c,d⟩,t'⟩⟩ hz
      rcases mem_filter.mp hz with ⟨hz0,hg⟩
      change (((a,b),s'),((c,d),t')) ∈
        ((triples A H) ×ˢ (triples A H)).filter
          (fun z => tripleValue z.1 = tripleValue z.2) at hz0
      rcases mem_filter.mp hz0 with ⟨hz0,he⟩
      rcases mem_product.mp hz0 with ⟨hzL,hzR⟩
      change ((a,b),s') ∈ (A ×ˢ A) ×ˢ range H at hzL
      change ((c,d),t') ∈ (A ×ˢ A) ×ˢ range H at hzR
      rcases mem_product.mp hzL with ⟨hab,hs⟩
      rcases mem_product.mp hzR with ⟨hcd,ht⟩
      rcases mem_product.mp hab with ⟨ha,hb⟩
      rcases mem_product.mp hcd with ⟨hc,hd⟩
      simp only [g, Prod.mk.injEq] at hg
      rcases hg with ⟨hs',ht'⟩
      subst s'; subst t'
      change a+b+s = c+d+t at he
      change ((a,b),(c,d)) ∈ rhoQuad A (shiftDifference (s,t))
      apply mem_filter.mpr
      refine ⟨mem_product.mpr ⟨mem_product.mpr ⟨ha,hb⟩,
        mem_product.mpr ⟨hc,hd⟩⟩, ?_⟩
      change (a:ℤ)+b-c-d = (t:ℤ)-s
      omega
    · rintro ⟨⟨⟨a,b⟩,s₁⟩,⟨⟨c,d⟩,t₁⟩⟩ hz₁
        ⟨⟨⟨a',b'⟩,s₂⟩,⟨⟨c',d'⟩,t₂⟩⟩ hz₂ heq
      have hg₁ := (mem_filter.mp hz₁).2
      have hg₂ := (mem_filter.mp hz₂).2
      simp only [g, Prod.mk.injEq] at hg₁ hg₂
      simp only [Prod.mk.injEq] at heq ⊢
      rcases heq with ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩
      omega
    · rintro ⟨⟨a,b⟩,c,d⟩ hq
      change ((a,b),(c,d)) ∈
        ((A ×ˢ A) ×ˢ (A ×ˢ A)).filter
          (fun p => (p.1.1 : ℤ) + p.1.2 - p.2.1 - p.2.2 = (t:ℤ)-s) at hq
      rcases mem_filter.mp hq with ⟨habcd,he⟩
      change (a : ℤ) + b - c - d = (t : ℤ) - s at he
      rcases mem_product.mp habcd with ⟨hab,hcd⟩
      rcases mem_product.mp hab with ⟨ha,hb⟩
      rcases mem_product.mp hcd with ⟨hc,hd⟩
      refine ⟨(((a,b),s),((c,d),t)), ?_, rfl⟩
      apply mem_filter.mpr
      constructor
      · change (((a,b),s),((c,d),t)) ∈
          ((triples A H) ×ˢ (triples A H)).filter
            (fun z => tripleValue z.1 = tripleValue z.2)
        apply mem_filter.mpr
        constructor
        · apply mem_product.mpr
          constructor
          · change ((a,b),s) ∈ (A ×ˢ A) ×ˢ range H
            exact mem_product.mpr ⟨mem_product.mpr ⟨ha,hb⟩, mem_range.mpr hp.1⟩
          · change ((c,d),t) ∈ (A ×ˢ A) ×ˢ range H
            exact mem_product.mpr ⟨mem_product.mpr ⟨hc,hd⟩, mem_range.mpr hp.2⟩
        · change a+b+s = c+d+t
          omega
      · rfl
  have hcard := card_eq_sum_card_fiberwise hm
  calc
    smoothEnergy A H = U.card := rfl
    _ = ∑ p ∈ S, (U.filter fun z => g z = p).card := hcard
    _ = ∑ p ∈ S, rho A (shiftDifference p) := by
      apply sum_congr rfl
      intro p hp
      exact hf p hp

#print axioms r_sum
#print axioms r_sum_sq
#print axioms smoothEnergy_eq_sum_rho

end B3Upper4
