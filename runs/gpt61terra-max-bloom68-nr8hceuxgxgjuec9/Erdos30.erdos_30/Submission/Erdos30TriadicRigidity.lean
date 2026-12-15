import FormalConjecturesUtil

/-!
# A finite triadic rigidity lemma

This file does not import `Submission.Spec`.  It proves a finite deletion
bound, not an asymptotic improvement for the Erdos 30 problem.

For a Sidon set `A` and a point `b ∉ A`, a witness is an unordered pair of
endpoints `a ≤ c` and a third point `y`, all in `A`, satisfying
`a + c = b + y`.  The repeated endpoint case `a = c` is included.
-/

namespace Erdos30TriadicRigidity

/-- A Sidon set has at most one ordered representation of a nonzero difference. -/
lemma sidon_difference_unique {A : Finset ℤ} (hA : IsSidon (A : Set ℤ))
    {a b c d : ℤ} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (hab : a ≠ b) (heq : a + d = c + b) : a = c ∧ b = d := by
  rcases hA a ha c hc d hd b hb heq with h | h
  · exact ⟨h.1, h.2.symm⟩
  · exact (hab h.1).elim

/-- The exact family of unordered-endpoint witnesses, including doubles. -/
def witnesses (A : Finset ℤ) (b : ℤ) : Finset ((ℤ × ℤ) × ℤ) :=
  (((A ×ˢ A) ×ˢ A).filter fun z =>
    z.1.1 ≤ z.1.2 ∧ z.1.1 + z.1.2 = b + z.2)

lemma witnesses_mem {A : Finset ℤ} {b a c y : ℤ} :
    ((a, c), y) ∈ witnesses A b ↔
      a ∈ A ∧ c ∈ A ∧ y ∈ A ∧ a ≤ c ∧ a + c = b + y := by
  simp [witnesses, and_assoc]

/-- A fixed third point determines the unordered endpoint pair. -/
lemma witness_eq_of_third_eq {A : Finset ℤ} (hA : IsSidon (A : Set ℤ))
    {b a c y a' c' y' : ℤ}
    (h : ((a, c), y) ∈ witnesses A b)
    (h' : ((a', c'), y') ∈ witnesses A b)
    (hy : y = y') : ((a, c), y) = ((a', c'), y') := by
  rcases witnesses_mem.mp h with ⟨ha, hc, hyA, hac, heq⟩
  rcases witnesses_mem.mp h' with ⟨ha', hc', hyA', hac', heq'⟩
  have hsum : a + c = a' + c' := by omega
  rcases hA a ha a' ha' c hc c' hc' hsum with hpair | hpair
  · simp only [Prod.mk.injEq]
    omega
  · simp only [Prod.mk.injEq]
    omega

/-- If `x` is a common endpoint, the other endpoint and the third point agree. -/
lemma common_endpoint_aux {A : Finset ℤ} (hA : IsSidon (A : Set ℤ))
    {b x u y u' y' : ℤ} (hb : b ∉ A)
    (hx : x ∈ A) (hu : u ∈ A) (hy : y ∈ A) (hu' : u' ∈ A) (hy' : y' ∈ A)
    (h : x + u = b + y) (h' : x + u' = b + y') : u = u' ∧ y = y' := by
  have hne : u ≠ y := by
    intro he
    have : x = b := by omega
    exact hb (this ▸ hx)
  apply sidon_difference_unique hA hu hy hu' hy' hne
  omega

/-- Two witnesses sharing either endpoint are equal. -/
lemma witness_eq_of_common_endpoint {A : Finset ℤ} (hA : IsSidon (A : Set ℤ))
    {b a c y a' c' y' : ℤ} (hb : b ∉ A)
    (h : ((a, c), y) ∈ witnesses A b)
    (h' : ((a', c'), y') ∈ witnesses A b)
    (he : a = a' ∨ a = c' ∨ c = a' ∨ c = c') :
    ((a, c), y) = ((a', c'), y') := by
  rcases witnesses_mem.mp h with ⟨ha, hc, hyA, hac, heq⟩
  rcases witnesses_mem.mp h' with ⟨ha', hc', hyA', hac', heq'⟩
  rcases he with h1 | h2 | h3 | h4
  · have h'': a + c' = b + y' := by omega
    have hu := common_endpoint_aux hA hb ha hc hyA hc' hyA' heq h''
    simp only [Prod.mk.injEq]
    omega
  · have h'': a + a' = b + y' := by omega
    have hu := common_endpoint_aux hA hb ha hc hyA ha' hyA' heq h''
    simp only [Prod.mk.injEq]
    omega
  · have h'' : c + a = b + y := by omega
    have h''' : c + c' = b + y' := by omega
    have hu := common_endpoint_aux hA hb hc ha hyA hc' hyA' h'' h'''
    simp only [Prod.mk.injEq]
    omega
  · have h'' : c + a = b + y := by omega
    have h''' : c + a' = b + y' := by omega
    have hu := common_endpoint_aux hA hb hc ha hyA ha' hyA' h'' h'''
    simp only [Prod.mk.injEq]
    omega

/-- A witness cannot be fully retained by a Sidon set that contains `b`. -/
lemma witness_has_deletion {A S : Finset ℤ} (hS : IsSidon (S : Set ℤ))
    {b a c y : ℤ} (hbS : b ∈ S) (hbA : b ∉ A)
    (hw : ((a, c), y) ∈ witnesses A b) :
    y ∉ S ∨ a ∉ S ∨ c ∉ S := by
  rcases witnesses_mem.mp hw with ⟨ha, hc, hy, hac, heq⟩
  by_contra hn
  have hmem : y ∈ S ∧ a ∈ S ∧ c ∈ S := by simpa using hn
  rcases hS a hmem.2.1 b hbS c hmem.2.2 y hmem.1 heq with ht | ht
  · exact hbA (ht.1 ▸ ha)
  · exact hbA (ht.2 ▸ hc)

/-- Assign each witness to a deleted point, with a role bit. -/
def deletionKey (S : Finset ℤ) (z : (ℤ × ℤ) × ℤ) : ℤ × Bool :=
  if z.2 ∉ S then (z.2, false)
  else if z.1.1 ∉ S then (z.1.1, true) else (z.1.2, true)

/-- Each deleted mark can cover at most two witnesses, even with repeated endpoints. -/
theorem witness_deletion_bound
    (A S : Finset ℤ) (hA : IsSidon (A : Set ℤ)) (hS : IsSidon (S : Set ℤ))
    {b : ℤ} (hbS : b ∈ S) (hbA : b ∉ A) :
    (witnesses A b).card ≤ 2 * (A \ S).card := by
  classical
  have hbound : (witnesses A b).card ≤ ((A \ S) ×ˢ (Finset.univ : Finset Bool)).card := by
    apply Finset.card_le_card_of_injOn (deletionKey S)
    · intro z hz
      rcases z with ⟨⟨a, c⟩, y⟩
      have hw := witnesses_mem.mp hz
      have hd := witness_has_deletion hS hbS hbA hz
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ,
        and_true]
      by_cases hyS : y ∈ S
      · by_cases haS : a ∈ S
        · have hcS : c ∉ S := by simpa [hyS, haS] using hd
          simpa [deletionKey, hyS, haS] using (show c ∈ A ∧ c ∉ S from ⟨hw.2.1, hcS⟩)
        · simpa [deletionKey, hyS, haS] using (show a ∈ A ∧ a ∉ S from ⟨hw.1, haS⟩)
      · simpa [deletionKey, hyS] using (show y ∈ A ∧ y ∉ S from ⟨hw.2.2.1, hyS⟩)
    · intro z hz z' hz' he
      rcases z with ⟨⟨a, c⟩, y⟩
      rcases z' with ⟨⟨a', c'⟩, y'⟩
      by_cases hyS : y ∈ S
      · by_cases hyS' : y' ∈ S
        · apply witness_eq_of_common_endpoint hA hbA hz hz'
          by_cases haS : a ∈ S <;> by_cases haS' : a' ∈ S <;>
            simp [deletionKey, hyS, hyS', haS, haS'] at he
          · exact Or.inr (Or.inr (Or.inr he))
          · exact Or.inr (Or.inr (Or.inl he))
          · exact Or.inr (Or.inl he)
          · exact Or.inl he
        · by_cases haS : a ∈ S <;> simp [deletionKey, hyS, hyS', haS] at he
      · by_cases hyS' : y' ∈ S
        · by_cases haS' : a' ∈ S <;> simp [deletionKey, hyS, hyS', haS'] at he
        · apply witness_eq_of_third_eq hA hz hz'
          simpa [deletionKey, hyS, hyS'] using he
  simpa [Finset.card_product, Nat.mul_comm] using hbound

/-- The corresponding ordered triple convolution at `b`. -/
def orderedWitnesses (A : Finset ℤ) (b : ℤ) : Finset ((ℤ × ℤ) × ℤ) :=
  (((A ×ˢ A) ×ˢ A).filter fun z => z.1.1 + z.1.2 = b + z.2)

lemma orderedWitnesses_mem {A : Finset ℤ} {b a c y : ℤ} :
    ((a, c), y) ∈ orderedWitnesses A b ↔
      a ∈ A ∧ c ∈ A ∧ y ∈ A ∧ a + c = b + y := by
  simp [orderedWitnesses, and_assoc]

/-- Sort the endpoints and record their original ordering. -/
def orderingKey (z : (ℤ × ℤ) × ℤ) : ((ℤ × ℤ) × ℤ) × Bool :=
  if z.1.1 ≤ z.1.2 then (z, true) else (((z.1.2, z.1.1), z.2), false)

/-- An ordered witness contributes to at most two orderings of an unordered one. -/
theorem ordered_witness_bound (A : Finset ℤ) (b : ℤ) :
    (orderedWitnesses A b).card ≤ 2 * (witnesses A b).card := by
  classical
  have hbound : (orderedWitnesses A b).card ≤
      ((witnesses A b) ×ˢ (Finset.univ : Finset Bool)).card := by
    apply Finset.card_le_card_of_injOn orderingKey
    · intro z hz
      rcases z with ⟨⟨a, c⟩, y⟩
      rcases orderedWitnesses_mem.mp hz with ⟨ha, hc, hy, heq⟩
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, and_true]
      by_cases hac : a ≤ c
      · simp [orderingKey, hac, witnesses_mem, ha, hc, hy, heq]
      · have hca : c ≤ a := by omega
        have heq' : c + a = b + y := by omega
        simp [orderingKey, hac, witnesses_mem, ha, hc, hy, hca, heq']
    · intro z hz z' hz' he
      rcases z with ⟨⟨a, c⟩, y⟩
      rcases z' with ⟨⟨a', c'⟩, y'⟩
      by_cases hac : a ≤ c <;> by_cases hac' : a' ≤ c' <;>
        simp [orderingKey, hac, hac'] at he
      · simp only [Prod.mk.injEq]
        tauto
      · simp only [Prod.mk.injEq]
        tauto
  simpa [Finset.card_product, Nat.mul_comm] using hbound

/-- Ordered triples force at least one deletion per four witnesses. -/
theorem ordered_witness_deletion_bound
    (A S : Finset ℤ) (hA : IsSidon (A : Set ℤ)) (hS : IsSidon (S : Set ℤ))
    {b : ℤ} (hbS : b ∈ S) (hbA : b ∉ A) :
    (orderedWitnesses A b).card ≤ 4 * (A \ S).card := by
  have h1 := ordered_witness_bound A b
  have h2 := witness_deletion_bound A S hA hS hbS hbA
  omega

/-- In an interval of width `2v`, a residue and a sign determine the integer. -/
lemma eq_of_mod_eq_and_same_sign {x y v : ℤ} (_hv : 0 < v)
    (hx : -v < x ∧ x < v) (hy : -v < y ∧ y < v)
    (hm : x % v = y % v) (hs : (x < 0 ↔ y < 0)) : x = y := by
  by_cases hxneg : x < 0
  · have hyneg : y < 0 := hs.mp hxneg
    have hxmod : (x + v) % v = x + v := Int.emod_eq_of_lt (by omega) (by omega)
    have hymod : (y + v) % v = y + v := Int.emod_eq_of_lt (by omega) (by omega)
    have hxadd : (x + v) % v = x % v := by simp
    have hyadd : (y + v) % v = y % v := by simp
    omega
  · have hyneg : ¬ y < 0 := fun hy' => hxneg (hs.mpr hy')
    have hxmod : x % v = x := Int.emod_eq_of_lt (by omega) (by omega)
    have hymod : y % v = y := Int.emod_eq_of_lt (by omega) (by omega)
    omega

/-- Cross pairs whose difference has residue in a prescribed hole set. -/
def holePairs (A B H : Finset ℤ) (v : ℤ) : Finset (ℤ × ℤ) :=
  (B ×ˢ A).filter fun z => (z.1 - z.2) % v ∈ H

/-- A residue plus a sign provides two possible slots for each hole. -/
def holeKey (v : ℤ) (z : ℤ × ℤ) : ℤ × Bool :=
  ((z.1 - z.2) % v, decide (z.1 < z.2))

/-- In a Sidon union inside one period, each hole receives at most two cross pairs. -/
theorem modular_hole_capacity (A B H : Finset ℤ) (v : ℤ) (hv : 0 < v)
    (hA : ∀ a ∈ A, 0 ≤ a ∧ a < v) (hB : ∀ b ∈ B, 0 ≤ b ∧ b < v)
    (hdisj : Disjoint A B) (hSidon : IsSidon ((A ∪ B : Finset ℤ) : Set ℤ)) :
    (holePairs A B H v).card ≤ 2 * H.card := by
  classical
  have hbound : (holePairs A B H v).card ≤ (H ×ˢ (Finset.univ : Finset Bool)).card := by
    apply Finset.card_le_card_of_injOn (holeKey v)
    · intro z hz
      rcases z with ⟨b, a⟩
      simp only [Finset.mem_coe, holePairs, Finset.mem_filter, Finset.mem_product] at hz
      simp [holeKey, hz.2]
      omega
    · intro z hz z' hz' he
      rcases z with ⟨b, a⟩
      rcases z' with ⟨b', a'⟩
      simp only [Finset.mem_coe, holePairs, Finset.mem_filter, Finset.mem_product] at hz hz'
      have ha := hA a hz.1.2
      have hb := hB b hz.1.1
      have ha' := hA a' hz'.1.2
      have hb' := hB b' hz'.1.1
      have hr : (b - a) % v = (b' - a') % v := by
        exact congrArg Prod.fst he
      have hs : (b < a ↔ b' < a') := by
        have h := congrArg Prod.snd he
        simpa [holeKey, decide_eq_decide] using h
      have hd : b - a = b' - a' := by
        apply eq_of_mod_eq_and_same_sign hv (by omega) (by omega) hr
        omega
      have hba : b ≠ a := by
        intro hab
        have : b ∈ A := hab.symm ▸ hz.1.2
        exact (Finset.disjoint_left.mp hdisj this) hz.1.1
      have hbU : b ∈ A ∪ B := Finset.mem_union.mpr (.inr hz.1.1)
      have haU : a ∈ A ∪ B := Finset.mem_union.mpr (.inl hz.1.2)
      have hbU' : b' ∈ A ∪ B := Finset.mem_union.mpr (.inr hz'.1.1)
      have haU' : a' ∈ A ∪ B := Finset.mem_union.mpr (.inl hz'.1.2)
      have heq : b + a' = b' + a := by omega
      have huv := sidon_difference_unique hSidon hbU haU hbU' haU' hba heq
      simp only [Prod.mk.injEq]
      exact huv
  simpa [Finset.card_product, Nat.mul_comm] using hbound

#print axioms witness_deletion_bound
#print axioms ordered_witness_deletion_bound
#print axioms modular_hole_capacity

end Erdos30TriadicRigidity
