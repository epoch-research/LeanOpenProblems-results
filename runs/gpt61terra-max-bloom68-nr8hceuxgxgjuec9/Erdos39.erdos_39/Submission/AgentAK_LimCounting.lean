import Submission.AgentAK_LimMixedStages
import Submission.AgentAK_LimTailProbability

/-!
# Counting candidate mixed-stage collisions

A nontrivial mixed collision has nearby *integer products*.  Because the
prime bands are disjoint, the product of a high and a low prime uniquely
identifies the ordered pair.  Consequently, for each first product there
are only `O(window)` possible second products, without any distribution
assumption on primes.  This file proves the resulting finite bound and
constructs a parameter-independent finite set containing every actual
mixed collision.
-/

open AgentAK

namespace AgentAKLim

noncomputable section

/-- An integer window dominating `128 Qⱼ Qᵢ / Tᵢ`, even if the exponent
would otherwise be negative. -/
def mixedWindow (i j : ℕ) : ℕ :=
  2^(7 + primeExponent j + primeExponent i - precisionExponent i)

/-- Only stages failing the product-resolution inequality can conflict. -/
def eligibleStages (i j : ℕ) : Prop :=
  i < j ∧ realPrecision i < 128*primeTop j*primeTop i

/-- The two products of the first and second high-low label pairs lie in
one fixed interval.  The second high label is required to be distinct. -/
noncomputable def nearbySecond (i j p r : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact ((realLogLabels j).product (realLogLabels i)).filter (fun qr =>
    p ≠ qr.1 ∧ p*r ≤ qr.1*qr.2 + mixedWindow i j ∧
      qr.1*qr.2 ≤ p*r + mixedWindow i j)

/-- All label quadruples that could give a nontrivial mixed collision.
The set is independent of the random slope. -/
noncomputable def mixedCandidates (i j : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) := by
  classical
  exact if eligibleStages i j then
    ((realLogLabels j).product (realLogLabels i)).biUnion (fun pr =>
      (nearbySecond i j pr.1 pr.2).image (fun qr => (pr,qr)))
    else ∅

theorem mixedWindow_pos (i j : ℕ) : 0 < mixedWindow i j := by
  unfold mixedWindow
  positivity

/-- The window really dominates the real product-gap threshold. -/
theorem mixedWindow_dominates (i j : ℕ) :
    128*primeTop j*primeTop i ≤ realPrecision i * mixedWindow i j := by
  rw [primeTop_eq_pow, primeTop_eq_pow]
  unfold realPrecision mixedWindow
  change 2^7 * 2^(primeExponent j) * 2^(primeExponent i) ≤
    2^(precisionExponent i) *
      2^(7+primeExponent j+primeExponent i-precisionExponent i)
  rw [← pow_add, ← pow_add, ← pow_add]
  apply Nat.pow_le_pow_right (by norm_num)
  omega

/-- The product of a high-band prime and a lower-band prime is injective
on ordered pairs of labels. -/
theorem primeBand_product_injOn (i j : ℕ) (hij : i < j) :
    Set.InjOn (fun qr : ℕ × ℕ => qr.1 * qr.2)
      (((realLogLabels j).product (realLogLabels i)) : Set (ℕ × ℕ)) := by
  intro a ha b hb hab
  obtain ⟨haH, haL⟩ := Finset.mem_product.mp ha
  obtain ⟨hbH, hbL⟩ := Finset.mem_product.mp hb
  change a.1*a.2 = b.1*b.2 at hab
  have haP := (realLogLabels_spec j a.1 haH).2.1
  have hbP := (realLogLabels_spec j b.1 hbH).2.1
  have hbLP := (realLogLabels_spec i b.2 hbL).2.1
  have hdiv : a.1 ∣ b.1*b.2 := hab ▸ dvd_mul_right a.1 a.2
  have heq : a.1 = b.1 := by
    rcases haP.dvd_mul.mp hdiv with hh | hh
    · exact (Nat.prime_dvd_prime_iff_eq haP hbP).mp hh
    · have he := (Nat.prime_dvd_prime_iff_eq haP hbLP).mp hh
      have haLow : a.1 ∈ realLogLabels i := by simpa [he] using hbL
      exact False.elim ((Finset.disjoint_left.mp (realLogLabels_pairwise_disjoint i j hij))
        haLow haH)
  have hsecond : a.2 = b.2 := by
    rw [heq] at hab
    exact Nat.mul_left_cancel hbP.pos hab
  exact Prod.ext heq hsecond

/-- For a fixed first product, at most `2W+1` second pairs are eligible.
This is an exact finite argument using only unique prime factorization. -/
theorem nearbySecond_card (i j p r : ℕ) (hij : i < j) :
    (nearbySecond i j p r).card ≤ 2*mixedWindow i j + 1 := by
  classical
  let c := p*r
  let W := mixedWindow i j
  have hcard : (nearbySecond i j p r).card ≤ (Finset.Icc (c-W) (c+W)).card := by
    apply Finset.card_le_card_of_injOn (fun qr : ℕ × ℕ => qr.1*qr.2)
    · intro qr hqr
      have hh := (Finset.mem_filter.mp hqr).2
      change p ≠ qr.1 ∧ c ≤ qr.1*qr.2+W ∧ qr.1*qr.2 ≤ c+W at hh
      apply Finset.mem_Icc.mpr
      change c-W ≤ qr.1*qr.2 ∧ qr.1*qr.2 ≤ c+W
      omega
    · intro a ha b hb hab
      apply primeBand_product_injOn i j hij
      · exact (Finset.mem_filter.mp ha).1
      · exact (Finset.mem_filter.mp hb).1
      · exact hab
  rw [Nat.card_Icc] at hcard
  omega

/-- A prime band contains at most its upper endpoint. -/
theorem realLogLabels_card_le_top (i : ℕ) :
    (realLogLabels i).card ≤ primeTop i := by
  have hs : realLogLabels i ⊆ Finset.Icc 1 (primeTop i) := by
    intro p hp
    have h := realLogLabels_spec i p hp
    exact Finset.mem_Icc.mpr ⟨h.2.1.pos, h.2.2.1⟩
  have hh := Finset.card_le_card hs
  simpa [Nat.card_Icc] using hh

/-- Uniform bound for the entire fixed-stage candidate family. -/
theorem mixedCandidates_card (i j : ℕ) :
    (mixedCandidates i j).card ≤
      primeTop j * primeTop i * (3*mixedWindow i j) := by
  classical
  by_cases h : eligibleStages i j
  · have hb : (mixedCandidates i j).card ≤
        ((realLogLabels j).product (realLogLabels i)).card * (2*mixedWindow i j+1) := by
      unfold mixedCandidates
      rw [if_pos h]
      apply Finset.card_biUnion_le_card_mul
      intro pr hpr
      exact Finset.card_image_le.trans (nearbySecond_card i j pr.1 pr.2 h.1)
    have hprod : ((realLogLabels j).product (realLogLabels i)).card ≤
        primeTop j*primeTop i := by
      have hc := Nat.mul_le_mul (realLogLabels_card_le_top j) (realLogLabels_card_le_top i)
      exact (Finset.card_product (realLogLabels j) (realLogLabels i)).le.trans hc
    have hW := mixedWindow_pos i j
    calc
      _ ≤ ((realLogLabels j).product (realLogLabels i)).card * (2*mixedWindow i j+1) := hb
      _ ≤ (primeTop j*primeTop i)*(2*mixedWindow i j+1) := Nat.mul_le_mul_right _ hprod
      _ ≤ primeTop j*primeTop i * (3*mixedWindow i j) := by
        apply Nat.mul_le_mul_left
        omega
  · simp [mixedCandidates, h]

/-- A convenient membership characterization of the candidate family. -/
theorem mem_mixedCandidates (i j p q r s : ℕ) :
    ((p,r),(q,s)) ∈ mixedCandidates i j ↔
      eligibleStages i j ∧ p ∈ realLogLabels j ∧ r ∈ realLogLabels i ∧
      q ∈ realLogLabels j ∧ s ∈ realLogLabels i ∧ p ≠ q ∧
      p*r ≤ q*s + mixedWindow i j ∧ q*s ≤ p*r + mixedWindow i j := by
  classical
  by_cases h : eligibleStages i j
  · simp [mixedCandidates, h, nearbySecond, Finset.mem_biUnion, Finset.mem_image,
      Finset.mem_product, and_assoc]
  · simp [mixedCandidates, h]

/-- Every actual nontrivial collision is in the finite, slope-independent
candidate set. -/
theorem mixedEvent_mem_candidates
    (α : Slope) (i j p q r s : ℕ) (hij : i < j)
    (hp : p ∈ realLogLabels j) (hq : q ∈ realLogLabels j)
    (hr : r ∈ realLogLabels i) (hs : s ∈ realLogLabels i)
    (hpq : p ≠ q) (heq : α ∈ mixedEvent i j p q r s) :
    ((p,r),(q,s)) ∈ mixedCandidates i j := by
  have hgood : eligibleStages i j := ⟨hij,
    realLog_mixed_collision_is_eligible α.1 i j p q r s hij hp hq hr hs
      α.2.1 α.2.2 hpq heq⟩
  have hgap := realLog_mixed_collision_product_gap α.1 i j p q r s hij hp hq hr hs
    α.2.1 α.2.2 heq
  have hprec : (0 : ℝ) < realPrecision i := by unfold realPrecision; positivity
  have hwinN := mixedWindow_dominates i j
  have hwin : (128 : ℝ)*(primeTop j : ℝ)*(primeTop i : ℝ) ≤
      (realPrecision i : ℝ)*(mixedWindow i j : ℝ) := by exact_mod_cast hwinN
  have hfrac : (128 : ℝ)*((primeTop j : ℝ)*(primeTop i : ℝ))/(realPrecision i : ℝ) ≤
      mixedWindow i j := by
    apply (div_le_iff₀ hprec).2
    nlinarith only [hwin]
  have habs : |((p*r : ℕ) : ℝ)-((q*s : ℕ) : ℝ)| ≤ mixedWindow i j := le_trans hgap.le hfrac
  have habs' := abs_le.mp habs
  have h1 : p*r ≤ q*s + mixedWindow i j := by exact_mod_cast (show
    ((p*r : ℕ) : ℝ) ≤ ((q*s : ℕ) : ℝ) + (mixedWindow i j : ℝ) by linarith [habs'.2])
  have h2 : q*s ≤ p*r + mixedWindow i j := by exact_mod_cast (show
    ((q*s : ℕ) : ℝ) ≤ ((p*r : ℕ) : ℝ) + (mixedWindow i j : ℝ) by linarith [habs'.1])
  exact (mem_mixedCandidates i j p q r s).2 ⟨hgood,hp,hr,hq,hs,hpq,h1,h2⟩

#print axioms mixedWindow_dominates
#print axioms primeBand_product_injOn
#print axioms nearbySecond_card
#print axioms realLogLabels_card_le_top
#print axioms mixedCandidates_card
#print axioms mem_mixedCandidates
#print axioms mixedEvent_mem_candidates

end

end AgentAKLim
