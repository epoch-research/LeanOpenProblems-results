import Submission.TauCeti.FieldTheory.FunctionField.RiemannRoch.Genus
import Mathlib

/-! RRSwitch16. -/


set_option maxHeartbeats 400000

namespace Erdos101.RRSwitch16

open TauCeti TauCeti.AlgebraicGeometry

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

noncomputable def mass (D : Divisor k F) : ℤ := Divisor.degree |D|

theorem mass_add_le (D E : Divisor k F) : mass (D + E) ≤ mass D + mass E := by
  simpa [mass] using Divisor.degree_le_of_le (abs_add_le D E)

@[simp] theorem mass_neg (D : Divisor k F) : mass (-D) = mass D := by simp [mass]

theorem mass_sub_le (D E : Divisor k F) : mass (D - E) ≤ mass D + mass E := by
  simpa [sub_eq_add_neg] using mass_add_le D (-E)

theorem abs_degree_le_mass (D : Divisor k F) : |Divisor.degree D| ≤ mass D := by
  have h₁ := Divisor.degree_le_of_le (le_abs_self D)
  have h₂ := Divisor.degree_le_of_le (neg_le_abs D)
  rw [map_neg] at h₂
  exact abs_le.mpr ⟨by dsimp [mass]; omega, h₁⟩

@[simp] theorem mass_of_nonneg {D : Divisor k F} (hD : 0 ≤ D) : mass D = Divisor.degree D := by
  simp [mass, abs_of_nonneg hD]

theorem mass_zsmul_ofPoint (P : Place k F) (z : ℤ) :
    mass (z • WeilDivisor.ofPoint P) = |z| * P.degree := by
  have hp := WeilDivisor.isEffective_iff_zero_le.mp (WeilDivisor.isEffective_ofPoint P)
  rcases le_total 0 z with hz | hz
  · simp [mass, abs_of_nonneg hz, abs_of_nonneg (zsmul_nonneg hp hz)]
  · have hn : z • WeilDivisor.ofPoint P ≤ 0 := neg_nonneg.mp (by
      rw [← neg_zsmul]; exact zsmul_nonneg hp (neg_nonneg.mpr hz))
    simp [mass, abs_of_nonpos hz, abs_of_nonpos hn]

theorem exists_rescale (hF : IsFunctionField k F) (P : Place k F) (hP : P.degree = 1)
    (m : Divisor k F) : ∃ s : Fˣ, 0 ≤ Divisor.principal hF s + m +
      ((genus k F : ℤ) - Divisor.degree m) • WeilDivisor.ofPoint P := by
  let D := m + ((genus k F : ℤ) - Divisor.degree m) • WeilDivisor.ofPoint P
  have hd : Divisor.degree D = genus k F := by simp [D, hP]
  have hdim := Divisor.degree_add_one_sub_genus_le_dim hF D
  rw [hd] at hdim
  have hne := (Divisor.one_le_dim_iff_riemannRochSpace_ne_bot hF D).mp (by omega)
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp hne
  have hx' : 0 ≤ Divisor.principal hF (Units.mk0 x hx0) + D :=
    (mem_riemannRochSpace_units_iff hF (z := Units.mk0 x hx0)).mp hx
  exact ⟨Units.mk0 x hx0, by simpa [D, add_assoc] using hx'⟩

theorem mass_principal (hF : IsFunctionField k F) (a : Fˣ) :
    mass (Divisor.principal hF a) = 2 * Divisor.degree (Divisor.poles hF a) := by
  have hsum := congrArg Divisor.degree (posPart_add_negPart (Divisor.principal hF a))
  have hdiff := congrArg Divisor.degree (Divisor.zeros_sub_poles hF a)
  rw [map_sub, Divisor.degree_principal] at hdiff
  change Divisor.degree (Divisor.zeros hF a + Divisor.poles hF a) = mass _ at hsum
  rw [map_add] at hsum
  omega

theorem simultaneous_switch (hF : IsFunctionField k F) (P : Place k F) (hP : P.degree = 1)
    {ι : Type*} (m : ι → Divisor k F) : ∃ s : ι → Fˣ, ∀ (i j : ι) (a : Fˣ),
      Divisor.degree (Divisor.poles hF (s i * a / s j)) ≤
        (genus k F : ℤ) + mass (m i - m j - Divisor.principal hF a) := by
  classical
  choose s hs using fun i ↦ exists_rescale hF P hP (m i)
  refine ⟨s, fun i j a ↦ ?_⟩
  let E := fun i ↦ Divisor.principal hF (s i) + m i +
    ((genus k F : ℤ) - Divisor.degree (m i)) • WeilDivisor.ofPoint P
  have hE (i) : mass (E i) = (genus k F : ℤ) := by
    rw [mass_of_nonneg (hs i)]; simp [hP, Divisor.degree_principal]
  let D := m i - m j - Divisor.principal hF a
  have hd : Divisor.degree D = Divisor.degree (m i) - Divisor.degree (m j) := by
    simp only [D, map_sub, Divisor.degree_principal, sub_zero]
  have hid : Divisor.principal hF (s i * a / s j) =
      -D + (E i - E j) + (Divisor.degree D) • WeilDivisor.ofPoint P := by
    rw [Divisor.principal_div, Divisor.principal_mul, hd]
    simp only [D, E, sub_zsmul]; abel
  have hbound : mass (Divisor.principal hF (s i * a / s j)) ≤
      mass D + (mass (E i) + mass (E j)) + |Divisor.degree D| := calc
    _ = _ := congrArg mass hid
    _ ≤ (mass (-D) + mass (E i - E j)) + mass ((Divisor.degree D) • WeilDivisor.ofPoint P) :=
      (mass_add_le _ _).trans (add_le_add_left (mass_add_le _ _) _)
    _ ≤ _ := by
      rw [mass_neg, mass_zsmul_ofPoint, hP, Nat.cast_one, mul_one]
      exact add_le_add_left (add_le_add_right (mass_sub_le (E i) (E j)) _) _
  rw [mass_principal, hE i, hE j] at hbound
  have := abs_degree_le_mass D
  change _ ≤ _ + mass D
  omega

theorem simultaneous_switch_closed [IsAlgClosed k] (hF : IsFunctionField k F)
    {ι : Type*} (m : ι → Divisor k F) : ∃ s : ι → Fˣ, ∀ (i j : ι) (a : Fˣ),
      Divisor.degree (Divisor.poles hF (s i * a / s j)) ≤
        (genus k F : ℤ) + mass (m i - m j - Divisor.principal hF a) := by
  obtain ⟨P⟩ := Place.nonempty hF
  exact simultaneous_switch hF P (P.degree_eq_one_of_isAlgClosed_of_isFunctionField hF) m

theorem one_pole_denominator (hF : IsFunctionField k F) (P : Place k F) (hP : P.degree = 1)
    {ι : Type*} (S : Finset ι) (a : ι → Fˣ) :
    let H : ℤ := (genus k F : ℤ) + ∑ i ∈ S, Divisor.degree (Divisor.poles hF (a i))
    ∃ q : Fˣ, (q : F) ∈ riemannRochSpace (H • WeilDivisor.ofPoint P) ∧
      ∀ i ∈ S, (a i : F) * q ∈ riemannRochSpace (H • WeilDivisor.ofPoint P) := by
  classical
  let T : Divisor k F := ∑ i ∈ S, Divisor.poles hF (a i)
  let H : ℤ := (genus k F : ℤ) + Divisor.degree T
  let D : Divisor k F := H • WeilDivisor.ofPoint P - T
  have hd : Divisor.degree D = genus k F := by
    dsimp only [D]; rw [map_sub, Divisor.degree_zsmul, Divisor.degree_ofPoint, hP, Nat.cast_one, mul_one]
    dsimp [H]; omega
  have hdim := Divisor.degree_add_one_sub_genus_le_dim hF D
  rw [hd] at hdim
  have hne := (Divisor.one_le_dim_iff_riemannRochSpace_ne_bot hF D).mp (by omega)
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp hne
  let q := Units.mk0 x hx0
  have hq : 0 ≤ Divisor.principal hF q + D := (mem_riemannRochSpace_units_iff hF).mp hx
  have hp0 (i) : 0 ≤ Divisor.poles hF (a i) :=
    WeilDivisor.isEffective_iff_zero_le.mp (Divisor.isEffective_poles hF _)
  have ht0 : 0 ≤ T := Finset.sum_nonneg fun i _ ↦ hp0 i
  have hpole (i) (hi : i ∈ S) : Divisor.poles hF (a i) ≤ T :=
    Finset.single_le_sum (fun j _ ↦ hp0 j) hi
  have heq : (genus k F : ℤ) + ∑ i ∈ S, Divisor.degree (Divisor.poles hF (a i)) = H := by
    dsimp only [H, T]; rw [map_sum]
  dsimp only; rw [heq]
  refine ⟨q, (mem_riemannRochSpace_units_iff hF).mpr ?_, fun i hi ↦ ?_⟩
  · exact le_trans hq (add_le_add_right (sub_le_self _ ht0) _)
  · change ((a i * q : Fˣ) : F) ∈ _
    rw [mem_riemannRochSpace_units_iff hF, Divisor.principal_mul,
      ← Divisor.zeros_sub_poles hF (a i)]
    have hz : 0 ≤ Divisor.zeros hF (a i) :=
      WeilDivisor.isEffective_iff_zero_le.mp (Divisor.isEffective_zeros hF _)
    have hh := add_nonneg (add_nonneg hz (sub_nonneg.mpr (hpole i hi))) hq
    dsimp only [D] at hh
    have he : Divisor.zeros hF (a i) + (T - Divisor.poles hF (a i)) +
        (Divisor.principal hF q + (H • WeilDivisor.ofPoint P - T)) =
        Divisor.zeros hF (a i) - Divisor.poles hF (a i) + Divisor.principal hF q +
        H • WeilDivisor.ofPoint P := by abel
    rw [he] at hh
    exact hh

end Erdos101.RRSwitch16


