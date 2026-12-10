import FormalConjecturesUtil

/-!
# Approximate closure of a nearly commuting, partially Latin family of permutations

The product selector is obtained from *one* reference column. Complete that column to a
permutation `σ`, and label `F a * F b` by `σ.symm (F a (σ b))`. For fixed `a` this label is
bijective in `b`, even on the holes. This lets us count the three commutation failures and
three hole events in the comparison rectangle without any pointwise degree hypothesis.
-/

namespace Plane713.PermClosure
open Finset
open scoped BigOperators Classical

variable {d : ℕ} (F : Fin d → Equiv.Perm (Fin d)) (S : Finset (Fin d × Fin d))

/-- Ordered triples `(a,b,x)` on which the two orders of application disagree. -/
def commErrors : Finset (Fin d × Fin d × Fin d) :=
  univ.filter fun p ↦ F p.1 (F p.2.1 p.2.2) ≠ F p.2.1 (F p.1 p.2.2)

private def miss (p : Prop) [Decidable p] : ℕ := if ¬p then 1 else 0

private theorem miss_eq_zero {p : Prop} [Decidable p] : miss p = 0 ↔ p := by
  by_cases h : p <;> simp [miss, h]

private theorem miss_le_of_zero {p : Prop} [Decidable p] {n : ℕ} (h : n = 0 → p) : miss p ≤ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact le_of_eq (miss_eq_zero.mpr (h rfl))
  · unfold miss
    split <;> omega

private noncomputable def holesAt (z : Fin d) : ℕ := ∑ i, miss ((i,z) ∈ S)

private noncomputable def badAt (a z : Fin d) : ℕ :=
  ∑ e, miss (F a (F e z) = F e (F a z))

private theorem sum_holesAt : ∑ z, holesAt S z = #(Sᶜ) := by
  calc
    _ = ∑ iz : Fin d × Fin d, miss (iz ∈ S) := by
      rw [Fintype.sum_prod_type]; exact Finset.sum_comm
    _ = _ := by
      simp only [miss, sum_boole, Nat.cast_id]
      congr 1; ext; simp

private theorem sum_badAt : ∑ z, ∑ a, badAt F a z = #(commErrors F) := by
  have hc : #(commErrors F) = ∑ p : Fin d × Fin d × Fin d,
      miss (F p.1 (F p.2.1 p.2.2) = F p.2.1 (F p.1 p.2.2)) := by
    simp only [miss, sum_boole, Nat.cast_id, commErrors, ne_eq]
  rw [hc, Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Fintype.sum_prod_type]
  exact Finset.sum_comm

private theorem complete_column
    (hLatin : ∀ ⦃a b x⦄, (a,x) ∈ S → (b,x) ∈ S → F a x = F b x → a = b)
    (z : Fin d) : ∃ σ : Equiv.Perm (Fin d), ∀ i, (i,z) ∈ S → σ i = F i z := by
  let A := {i : Fin d // (i,z) ∈ S}
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair (fun i : A ↦ i.val)
    (fun i : A ↦ F i.val z) Subtype.val_injective
    (fun {i j} h ↦ Subtype.ext (hLatin i.prop j.prop h))
  exact ⟨σ,fun i hi ↦ hσ ⟨i,hi⟩⟩

/-- Move the comparison point from `σ e` to `z`, use the label there, and move back. -/
private theorem compare_at_column (z : Fin d) (σ : Equiv.Perm (Fin d))
    (hσ : ∀ i, (i,z) ∈ S → σ i = F i z) (a b c : Fin d) (hc : σ c = F a (σ b)) :
    hammingDist ⇑(F a * F b) ⇑(F c) ≤
      holesAt S z + d * miss ((b,z) ∈ S) + d * miss ((c,z) ∈ S) +
      badAt F b z + badAt F a (σ b) + badAt F c z := by
  have hp (e : Fin d) : miss (F a (F b (σ e)) = F c (σ e)) ≤
      miss ((e,z) ∈ S) + miss ((b,z) ∈ S) + miss ((c,z) ∈ S) +
      miss (F b (F e z) = F e (F b z)) + miss (F a (F e (σ b)) = F e (F a (σ b))) +
      miss (F c (F e z) = F e (F c z)) := by
    apply miss_le_of_zero
    simp only [Nat.add_eq_zero_iff, miss_eq_zero, and_assoc]
    rintro ⟨he,hb,hcz,hbe,hae,hce⟩
    calc
      _ = F a (F e (F b z)) := by rw [hσ e he, hbe]
      _ = F e (F a (σ b)) := by rw [← hσ b hb, hae]
      _ = F e (F c z) := by rw [← hc, hσ c hcz]
      _ = F c (σ e) := by rw [hσ e he, hce]
  calc
    _ = ∑ x, miss (F a (F b x) = F c x) := by
      simp only [hammingDist, Equiv.Perm.mul_apply, miss, sum_boole, Nat.cast_id, ne_eq]
      congr 1
    _ = ∑ e, miss (F a (F b (σ e)) = F c (σ e)) := (Equiv.sum_comp σ _).symm
    _ ≤ _ := Finset.sum_le_sum fun e _ ↦ hp e
    _ = _ := by
      simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id,
        holesAt, badAt]

private theorem column_bound (z : Fin d) (σ : Equiv.Perm (Fin d))
    (hσ : ∀ i, (i,z) ∈ S → σ i = F i z) :
    (∑ a, ∑ b, hammingDist ⇑(F a * F b) ⇑(F (σ.symm (F a (σ b))))) ≤
      d * (3*d*holesAt S z + 2 * ∑ i, badAt F i z) + #(commErrors F) := by
  let R (a : Fin d) := (σ.trans (F a)).trans σ.symm
  have hR a b : σ (R a b) = F a (σ b) := by simp [R]
  have hrow a : (∑ b, hammingDist ⇑(F a * F b) ⇑(F (R a b))) ≤
      3*d*holesAt S z + 2 * (∑ i, badAt F i z) + ∑ y, badAt F a y := by
    calc
      _ ≤ _ := Finset.sum_le_sum fun b _ ↦ compare_at_column F S z σ hσ a b (R a b) (hR a b)
      _ = _ := by
        simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id,
          ← Finset.mul_sum]
        rw [Equiv.sum_comp (R a) (fun i ↦ miss ((i,z) ∈ S)), Equiv.sum_comp σ (badAt F a),
          Equiv.sum_comp (R a) (fun i ↦ badAt F i z)]
        unfold holesAt
        ring
  calc
    _ ≤ _ := Finset.sum_le_sum fun a _ ↦ hrow a
    _ = _ := by
      rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id,
        Finset.sum_comm (f := fun a y ↦ badAt F a y), sum_badAt]

/-- One relabeling `σ` gives a product selector whose total Hamming loss is at most three times
the number of bad commutation triples plus `3*d` times the number of holes. For each `a`, its selected label
`σ.symm (F a (σ b))` is a permutation of `b`. No assumption `0 < d` is needed. -/
theorem exists_product_selector
    (hLatin : ∀ ⦃a b x⦄, (a,x) ∈ S → (b,x) ∈ S → F a x = F b x → a = b) :
    ∃ σ : Equiv.Perm (Fin d),
      (∑ a, ∑ b, hammingDist ⇑(F a * F b) ⇑(F (σ.symm (F a (σ b))))) ≤
      3 * #(commErrors F) + 3*d*#(Sᶜ) := by
  by_cases hd : d = 0
  · subst d; exact ⟨Equiv.refl _, by simp⟩
  let _ : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd⟩⟩
  let score z := 3*d*holesAt S z + 2 * ∑ a, badAt F a z
  have havg : (∑ z, d * score z) ≤ ∑ _ : Fin d, (3*d*#(Sᶜ) + 2 * #(commErrors F)) := by
    simp only [← Finset.mul_sum, score, sum_add_distrib, sum_holesAt, sum_badAt, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
    exact le_of_eq (by ring)
  obtain ⟨z,-,hz⟩ := Finset.exists_le_of_sum_le univ_nonempty havg
  obtain ⟨σ,hσ⟩ := complete_column F S hLatin z
  refine ⟨σ, (column_bound F S z σ hσ).trans ?_⟩
  change d * score z + _ ≤ _
  omega

/-- Finite counting form; the infimum is the nearest-label Hamming distance. -/
theorem sum_min_hammingDist_le
    (hLatin : ∀ ⦃a b x⦄, (a,x) ∈ S → (b,x) ∈ S → F a x = F b x → a = b) :
    (∑ a, ∑ b, ⨅ c : Fin d, hammingDist ⇑(F a * F b) ⇑(F c)) ≤
    3 * #(commErrors F) + 3*d*#(Sᶜ) := by
  obtain ⟨σ,hσ⟩ := exists_product_selector F S hLatin
  exact le_trans (Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦
    ciInf_le' (fun c ↦ hammingDist ⇑(F a * F b) ⇑(F c)) (σ.symm (F a (σ b)))) hσ

/-- A `δ` fraction of bad triples and a `δ` fraction of holes give at most `6*δ*d^3`
total nearest-label Hamming loss. -/
theorem sum_min_hammingDist_le_delta
    (hLatin : ∀ ⦃a b x⦄, (a,x) ∈ S → (b,x) ∈ S → F a x = F b x → a = b)
    {δ : ℝ} (hF : (#(commErrors F) : ℝ) ≤ δ * (d : ℝ)^3)
    (hS : (#(Sᶜ) : ℝ) ≤ δ * (d : ℝ)^2) :
    ((∑ a, ∑ b, ⨅ c : Fin d, hammingDist ⇑(F a * F b) ⇑(F c) : ℕ) : ℝ) ≤
    6 * δ * (d : ℝ)^3 := by
  calc
    _ ≤ ((3 * #(commErrors F) + 3*d*#(Sᶜ) : ℕ) : ℝ) :=
      Nat.cast_le.mpr (sum_min_hammingDist_le F S hLatin)
    _ ≤ _ := by
      push_cast
      nlinarith only [hF, mul_le_mul_of_nonneg_left hS (by positivity : 0 ≤ 3*(d : ℝ))]

#print axioms exists_product_selector
#print axioms sum_min_hammingDist_le
#print axioms sum_min_hammingDist_le_delta

end Plane713.PermClosure
