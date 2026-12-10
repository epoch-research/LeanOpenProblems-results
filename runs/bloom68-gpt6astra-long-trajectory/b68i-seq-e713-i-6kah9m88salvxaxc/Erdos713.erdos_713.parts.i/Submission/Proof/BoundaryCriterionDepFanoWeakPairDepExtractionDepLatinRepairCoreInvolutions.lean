import Submission.Proof.BoundaryCriterionDepFanoWeakPairDepExtractionDepLatinRepairCoreCounting

/-!
# The strict three-quarters involution threshold

An exact finite-group theorem. We use a four-translates intersection proof
instead of centralizer-coset counting: density greater than three quarters
forces commutativity, after which density greater than one half forces every
square to be one. No approximate-action or rank-dependent theorem is used.
-/
noncomputable section
namespace LatinRepairCore
attribute [local instance] Classical.propDecidable

section FiniteGroup
variable {G : Type*} [Group G] [Fintype G]

lemma mass_left_translate (g : G) (P : G → Prop) :
    mass (fun x => P (g * x)) = mass P := mass_perm (Equiv.mulLeft g) P

/-- Two overlapping dense subsets of a finite group have a common element. -/
lemma exists_in_two_translates (P : G → Prop) (hP : (1 : ℝ) / 2 < mass P) (g : G) :
    ∃ t, P t ∧ P (g * t) := by
  apply exists_of_mass_pos
  have h := mass_and_ge P (fun t => P (g * t))
  rw [mass_left_translate] at h
  linarith

lemma exists_in_four_translates (P : G → Prop) (hP : (3 : ℝ) / 4 < mass P)
    (g h : G) : ∃ t, P t ∧ P (g * t) ∧ P (h * t) ∧ P ((g * h) * t) := by
  have h1 := mass_and_ge P (fun t => P (g * t))
  have h2 := mass_and_ge (fun t => P (h * t)) (fun t => P ((g * h) * t))
  have h3 := mass_and_ge (fun t => P t ∧ P (g * t))
    (fun t => P (h * t) ∧ P ((g * h) * t))
  rw [mass_left_translate] at h1
  rw [mass_left_translate, mass_left_translate] at h2
  have hpos : 0 < mass (fun t => (P t ∧ P (g * t)) ∧ (P (h * t) ∧ P ((g * h) * t))) := by
    linarith
  obtain ⟨t, ht⟩ := exists_of_mass_pos hpos
  exact ⟨t, ht.1.1, ht.1.2, ht.2.1, ht.2.2⟩

omit [Fintype G] in
lemma sandwich_eq_inv {g t : G} (hgt : (g * t) * (g * t) = 1) : t * g * t = g⁻¹ := by
  apply mul_left_cancel (a := g)
  simpa only [mul_assoc, mul_inv_cancel] using hgt

/-- More than three quarters of the elements having square one forces
commutativity, even before deducing that all elements have square one. -/
lemma commutative_of_involution_mass
    (hS : (3 : ℝ) / 4 < mass (fun x : G => x * x = 1)) :
    ∀ g h : G, g * h = h * g := by
  intro g h
  obtain ⟨t, ht, hgt, hht, hght⟩ :=
    exists_in_four_translates (fun x : G => x * x = 1) hS g h
  have hc : (t * g * t) * (t * h * t) = t * (g * h) * t := by
    calc
      _ = t * g * (t * t) * h * t := by group
      _ = _ := by rw [ht]; group
  rw [sandwich_eq_inv hgt, sandwich_eq_inv hht, sandwich_eq_inv hght, mul_inv_rev] at hc
  have hi := congrArg (fun z : G => z⁻¹) hc
  simpa only [mul_inv_rev, inv_inv] using hi.symm

/-- The strict `> 3/4` involution theorem, including the identity in the count. -/
theorem all_square_eq_one_of_mass
    (hS : (3 : ℝ) / 4 < mass (fun x : G => x * x = 1)) :
    ∀ g : G, g * g = 1 := by
  have hc := commutative_of_involution_mass hS
  intro g
  obtain ⟨t, ht, hgt⟩ := exists_in_two_translates (fun x : G => x * x = 1)
    (by linarith : (1 : ℝ) / 2 < mass (fun x : G => x * x = 1)) g
  calc
    g * g = g * g * (t * t) := by rw [ht, mul_one]
    _ = (g * t) * (g * t) := by
      calc
        _ = g * (g * t) * t := by group
        _ = g * (t * g) * t := by rw [hc g t]
        _ = _ := by group
    _ = 1 := hgt

/-- Integer-cardinality form of the strict involution threshold. -/
theorem all_square_eq_one_of_card
    (hS : 3 * Fintype.card G < 4 * Fintype.card {x : G // x * x = 1}) :
    ∀ g : G, g * g = 1 := by
  apply all_square_eq_one_of_mass
  have h := mass_mul_card (fun x : G => x * x = 1)
  have hq := card_pos_real (X := G)
  have hS' : (3 : ℝ) * Fintype.card G <
      4 * Fintype.card {x : G // x * x = 1} := by exact_mod_cast hS
  nlinarith

omit [Fintype G] in
/-- Every group of exponent dividing two is commutative. -/
lemma commutative_of_squares (hsq : ∀ g : G, g * g = 1) : ∀ g h : G, g * h = h * g := by
  have hi : ∀ g : G, g⁻¹ = g := fun g => inv_eq_of_mul_eq_one_left (hsq g)
  intro g h
  calc
    g * h = (g * h)⁻¹ := (hi _).symm
    _ = h⁻¹ * g⁻¹ := mul_inv_rev _ _
    _ = h * g := by rw [hi, hi]

/-- A finite group of exponent dividing two has power-of-two cardinality,
including `2^0 = 1`. The proof uses the proved finite p-group cardinality theorem. -/
theorem card_power_two_of_squares (hsq : ∀ g : G, g * g = 1) :
    ∃ k : ℕ, Fintype.card G = 2 ^ k := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hp : IsPGroup 2 G := fun g => ⟨1, by simpa only [pow_one, pow_two] using hsq g⟩
  simpa only [Nat.card_eq_fintype_card] using hp.exists_card_eq

/-- Reusable exact finite-group conclusion, with a real-valued density assumption. -/
theorem boolean_group_of_involution_mass
    (hS : (3 : ℝ) / 4 < mass (fun x : G => x * x = 1)) :
    (∀ g : G, g * g = 1) ∧ (∀ g h : G, g * h = h * g) ∧
      ∃ k : ℕ, Fintype.card G = 2 ^ k := by
  have hs := all_square_eq_one_of_mass hS
  exact ⟨hs, commutative_of_squares hs, card_power_two_of_squares hs⟩

end FiniteGroup
end LatinRepairCore
