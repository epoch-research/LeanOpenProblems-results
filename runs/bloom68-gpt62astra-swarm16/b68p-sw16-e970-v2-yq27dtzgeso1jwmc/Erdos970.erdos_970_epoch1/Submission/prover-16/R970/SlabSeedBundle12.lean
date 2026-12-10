import Submission.R970.SlabSeedBase12

/-! # Harmonic mass over distinct seeded product rows -/
namespace Slab12.Seeding
open Finset Real MarkedBox12 Forced12 Flow6 LowerFlow12
open scoped Classical
noncomputable section

/-- The complete integer products above one seed. -/
def seedFibre (e : Forced12.Pair) (R : Finset ℕ) := R.image (fun r => e.1*e.2*r)

def family (k : ℝ) (R : Forced12.Pair → Finset ℕ) :=
  (seeds k).biUnion fun e => seedFibre e (R e)

def seedWeight (e : Forced12.Pair) : ℝ := (1/(e.1:ℝ))*(1/(e.2:ℝ))

lemma seedFibre_mass (e : Forced12.Pair) (R : Finset ℕ) (he : 0 < e.1*e.2) :
    MarkedBox12.harmonic (seedFibre e R) = seedWeight e * MarkedBox12.harmonic R := by
  rw [MarkedBox12.harmonic, seedFibre, sum_image]
  · simp only [Nat.cast_mul, seedWeight, MarkedBox12.harmonic, one_div, mul_inv_rev, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  · exact fun _ _ _ _ hh => Nat.eq_of_mul_eq_mul_left he hh

/-- No collisions between different rows: read positions zero and one of the
sorted factor list of the putative common product. -/
lemma seedFibre_disjoint {e f : Forced12.Pair} {R S : Finset ℕ} (hne : e ≠ f)
    (he : ∀ r∈R, (e.1*e.2*r).primeFactorsList = e.1::e.2::r.primeFactorsList)
    (hf : ∀ r∈S, (f.1*f.2*r).primeFactorsList = f.1::f.2::r.primeFactorsList) :
    Disjoint (seedFibre e R) (seedFibre f S) := by
  apply disjoint_left.mpr
  intro d hd hd'
  obtain ⟨r,hr,h₁⟩ := mem_image.mp hd
  obtain ⟨s,hs,h₂⟩ := mem_image.mp hd'
  have hl := (he r hr).symm.trans ((congrArg Nat.primeFactorsList (h₁.trans h₂.symm)).trans (hf s hs))
  exact hne (Prod.ext (List.cons.inj hl).1 (List.cons.inj (List.cons.inj hl).2).1)

lemma family_mass {k : ℝ} (R : Forced12.Pair → Finset ℕ)
    (hdec : ∀ e∈seeds k, ∀ r∈R e, (e.1*e.2*r).primeFactorsList = e.1::e.2::r.primeFactorsList) :
    MarkedBox12.harmonic (family k R) = ∑ e ∈ seeds k, seedWeight e * MarkedBox12.harmonic (R e) := by
  rw [MarkedBox12.harmonic, family, sum_biUnion (fun e he f hf hne => seedFibre_disjoint hne (hdec e he) (hdec f hf))]
  apply sum_congr rfl
  intro e he
  obtain ⟨hp,hq⟩ := mem_product.mp he
  exact seedFibre_mass e (R e) (Nat.mul_pos (mem_band.mp hp).1.pos (mem_band.mp hq).1.pos)

lemma sum_seedWeight (k : ℝ) :
    ∑ e ∈ seeds k, seedWeight e = MarkedBox12.harmonic (firstBand k)*MarkedBox12.harmonic (secondBand k) := by
  rw [seeds, sum_product, MarkedBox12.harmonic, MarkedBox12.harmonic, sum_mul]
  simp only [seedWeight, mul_sum]

lemma family_floor {k M : ℝ} (hk : ReadySeed k) (hM : 0 ≤ M) (R : Forced12.Pair → Finset ℕ)
    (hm : ∀ e∈seeds k, M ≤ MarkedBox12.harmonic (R e))
    (hdec : ∀ e∈seeds k, ∀ r∈R e, (e.1*e.2*r).primeFactorsList = e.1::e.2::r.primeFactorsList) :
    ((1/250:ℝ)*(1/250))*M ≤ MarkedBox12.harmonic (family k R) := by
  obtain ⟨h₁,h₂⟩ := seed_masses hk
  calc ((1/250:ℝ)*(1/250))*M ≤ (MarkedBox12.harmonic (firstBand k)*MarkedBox12.harmonic (secondBand k))*M :=
           mul_le_mul_of_nonneg_right (mul_le_mul h₁ h₂ (by norm_num) (by linarith only [h₁])) hM
       _ = ∑ e ∈ seeds k, seedWeight e * M := by rw [←sum_seedWeight, sum_mul]
       _ ≤ ∑ e ∈ seeds k, seedWeight e * MarkedBox12.harmonic (R e) := by
           apply sum_le_sum
           intro e he
           exact mul_le_mul_of_nonneg_left (hm e he) (by unfold seedWeight; positivity)
       _ = MarkedBox12.harmonic (family k R) := (family_mass R hdec).symm

end
end Slab12.Seeding
