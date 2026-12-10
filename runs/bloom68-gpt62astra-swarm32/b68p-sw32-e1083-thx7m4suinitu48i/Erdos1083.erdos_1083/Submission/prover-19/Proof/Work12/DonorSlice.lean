import Submission.Proof.Work12.DonorCounts
import Submission.Proof.Work.PolarCanonical5

/-! # Pricing one intermediate rank of original donor spans -/

namespace Erdos1083.Pad12.Donor
open PolarClaims5 QuadraticMap Finset
open Module (finrank)

/-- The loss of red budget in a rank promotion is exactly the normalizing factor. -/
private theorem scale_price {e t P b R : ℕ} (het : e < t) (ht : t < P) (hR : 1 ≤ R) (ε : ℝ) :
    ((R ^ (t-e) : ℕ) : ℝ) * price (P-t) b R ε = price (P-e) b R ε := by
  have hex : (t-e) + ((P-t)+b-1) = (P-e)+b-1 := by omega
  have hpos : 0 < (R : ℝ) := by exact_mod_cast hR
  unfold price
  rw [← hex, Nat.cast_add, add_assoc, Real.rpow_add hpos ((t-e : ℕ) : ℝ),
    Real.rpow_natCast, Nat.cast_pow]

open Classical in
/-- The normalized weighted amount counts the original donor incidences divided by
`H`, including when different blocks have exactly the same span. -/
private theorem unnormalize {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    (I : Finset ι) (F : ι → Finset (Space (Dual V))) (Y : Finset (Space V))
    (H : ℕ) (hH : 0 < H) :
    ((∑ i ∈ I, (F i).card * (Y.filter (Annihilates ((F i).sup id))).card : ℕ) : ℝ) =
      (H : ℝ) * WeightPrice13.amount (I.image fun i => (F i).sup id) Y
        (fun T => (mass I F T : ℝ) / H) (fun _ => 1)
        (fun T S => if Annihilates T S then 1 else 0) := by
  classical
  let b (T : Space (Dual V)) := (Y.filter (Annihilates T)).card
  change ((∑ i ∈ I, (F i).card * b ((F i).sup id) : ℕ) : ℝ) = _
  rw [← sum_mass_mul I F b, Nat.cast_sum, WeightPrice13.amount, mul_sum]
  apply sum_congr rfl
  intro T _
  simp only [b, Nat.cast_mul, one_mul, sum_boole]
  field_simp

open Classical in
/-- Uniform bill for disjoint blocks whose original spans all have rank `t+1`.
The higher-order terminal claim is applied on precisely those spans, in the same
ambient space and in the original mode. -/
theorem slice_price {m : Mode} {P B e t f : ℕ} {ε : ℝ} (het : e < t) (ht : t < P)
    (hf : f < B) (h : TermClaim RealCanon m P B t f ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
      (Q : QuadraticForm ℝ V), finrank ℝ V = P+B+1 → ∀ (R : ℕ), 1 ≤ R →
      ∀ (X : Finset (Space (Dual V))) (Y : Finset (Space V)), Good LinearCarrier P e R X →
      Good (RealCanon (associated Q)) B f R Y → Admissible m P B Q X →
      ∀ {ι : Type*} (I : Finset ι) (F : ι → Finset (Space (Dual V))),
      (∀ i ∈ I, F i ⊆ X) → (∀ i ∈ I, 1 ≤ (F i).card) → (I : Set ι).PairwiseDisjoint F →
      (∀ i ∈ I, LinearCarrier t ((F i).sup id)) →
      ((∑ i ∈ I, (F i).card * (Y.filter (Annihilates ((F i).sup id))).card : ℕ) : ℝ) ≤
        K * price (P-e) (B-f) R ε := by
  classical
  obtain ⟨K, hK, bill⟩ := WeightPrice13.weighted_term ht hf h 1 P 1 (B-f)
  refine ⟨K, hK, ?_⟩
  intro V _ _ _ Q hdim R hR X Y hX hY hA ι I F hsub hpop hd hr
  let Z := I.image fun i => (F i).sup id
  have ha : Admissible m P B Q Z := by
    apply admissible_above hA
    intro T hT
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hT
    obtain ⟨U, hu⟩ := card_pos.mp (hpop i hi)
    exact ⟨U, hsub i hi hu, Finset.le_sup (f := id) hu⟩
  let H : ℕ := R^(t-e)
  let p (T : Space (Dual V)) : ℝ := (mass I F T : ℝ) / H
  have hpay := bill V Q hdim R hR Z Y p (fun _ => 1)
    (weighted_spans het ht hR hX I F hsub hpop hd hr) (WeightPrice13.of_good hY) ha
  rw [unnormalize I F Y H (pow_pos hR _)]
  calc
    _ ≤ (H : ℝ) * (K * price (P-t) (B-f) R ε) :=
      mul_le_mul_of_nonneg_left hpay (Nat.cast_nonneg _)
    _ = _ := by rw [mul_left_comm, scale_price het ht hR ε]

end Erdos1083.Pad12.Donor
