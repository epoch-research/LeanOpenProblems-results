import Submission.Proof.CriticalCap
import Submission.Proof.OrdinaryTuple27

/-!
# Repair cells on a signed interval

A multiple of the prefix primorial can represent any digit at a prime above
`x`. Subtracting that multiple turns the digit test into divisibility without
changing any of the prefix tests. The sharp row cap then applies at the same
level `X` for each label, whether or not the original cells overlap.
-/

namespace Erdos970.Research.RepairCells30

open Finset Brun Brun.Edge.Buffer.Joint.PrivateIndices27

/-- Sites of `A` hit by at least one of the signed digits indexed by `F`. -/
def served (A : Finset ℤ) (F : Finset ℕ) (v : ℕ → ℤ) : Finset ℤ :=
  A.filter fun t => ∃ q ∈ F, Int.ModEq q t (v q)

/-- Subtraction of a primorial multiple embeds a digit cell into a divisibility row. -/
private theorem cell_le_row {A : Finset ℤ} {l : ℤ} {m x q : ℕ}
    (hA : A ⊆ Ico l (l + m)) (havoid : ∀ t ∈ A, ∀ r ∈ Nat.primesLE x, ¬ (r : ℤ) ∣ t)
    (hq : q.Prime) (hxq : x < q) (v : ℕ → ℤ) :
    ∃ a : ℤ, (A.filter fun t => Int.ModEq q t (v q)).card ≤
      (liv (Nat.primesLE x) q a m).card := by
  let P := primorial x
  have hP : q.Coprime P := hq.coprime_iff_not_dvd.mpr fun hd =>
    hxq.not_ge (hq.dvd_primorial_iff.mp hd)
  let b : ℤ := (P : ℤ) * pulled v P q
  have hb : Int.ModEq q b (v q) := (physical_modEq_iff hP.symm v _).mpr .rfl
  refine ⟨l - b, card_le_card_of_injOn (· - b) ?_ sub_left_injective.injOn⟩
  intro t ht
  obtain ⟨htA, he⟩ := mem_filter.mp ht
  obtain ⟨hlo, hhi⟩ := mem_Ico.mp (hA htA)
  change t - b ∈ liv (Nat.primesLE x) q (l - b) m
  refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩,
    Int.natCast_dvd.mp (hb.trans he.symm).dvd, ?_⟩
  intro r hr hrt
  have hrP : r ∣ P := (Nat.prime_of_mem_primesLE hr).dvd_primorial_iff.mpr (Nat.le_of_mem_primesLE hr)
  have hrb : (r : ℤ) ∣ b := dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hrP) _
  exact havoid t htA r hr ((dvd_sub_left hrb).mp (Int.natCast_dvd.mpr hrt))

/-- A common-level upper bound for all served sites. Each high label pays one
boundary term, and contributes its reciprocal to the main term. -/
theorem served_cap {A : Finset ℤ} {F : Finset ℕ} {l : ℤ} {m x : ℕ} {X : ℝ}
    (hA : A ⊆ Ico l (l + m)) (havoid : ∀ t ∈ A, ∀ q ∈ Nat.primesLE x, ¬ (q : ℤ) ∣ t)
    (hF : ∀ q ∈ F, q.Prime ∧ x < q) (hX : 1 < X) (hx : ⌊Real.sqrt X⌋₊ ≤ x) (v : ℕ → ℤ) :
    ((served A F v).card : ℝ) ≤ (2 * (m : ℝ) / Real.log X) * (∑ q ∈ F, (q : ℝ)⁻¹) +
      F.card * (256 * X / (Real.log X)^2) := by
  let cell (q : ℕ) := A.filter fun t => Int.ModEq q t (v q)
  have cover : served A F v ⊆ F.biUnion cell := by
    intro t ht
    obtain ⟨htA, q, hq, he⟩ := mem_filter.mp ht
    exact mem_biUnion.mpr ⟨q, hq, mem_filter.mpr ⟨htA, he⟩⟩
  have count : (served A F v).card ≤ ∑ q ∈ F, (cell q).card :=
    (card_le_card cover).trans card_biUnion_le
  have row (q : ℕ) (hq : q ∈ F) : ((cell q).card : ℝ) ≤
      (2 * (m : ℝ) / Real.log X) * (q : ℝ)⁻¹ + 256 * X / (Real.log X)^2 := by
    obtain ⟨hq', hxq⟩ := hF q hq
    obtain ⟨a, ha⟩ := cell_le_row hA havoid hq' hxq v
    have hc (r : ℕ) (hr : r ∈ Nat.primesLE x) : q.Coprime r :=
      (Nat.coprime_primes hq' (Nat.prime_of_mem_primesLE hr)).mpr
        ((Nat.le_of_mem_primesLE hr).trans_lt hxq).ne'
    calc
      _ ≤ ((liv (Nat.primesLE x) q a m).card : ℝ) := by exact_mod_cast ha
      _ ≤ _ := (Sharp.sharp_row_cap (fun _ => Nat.prime_of_mem_primesLE) hX
        (Nat.primesLE_mono hx) hq'.pos hc a m).trans_eq (by ring)
  calc
    _ ≤ ∑ q ∈ F, ((cell q).card : ℝ) := by exact_mod_cast count
    _ ≤ _ := (sum_le_sum row).trans_eq (by rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul])

/-- On the physical row `t ↦ p*t`, a single signed table pulls back all the
high-prime cells. The equivalence holds for every index, independently of `A`. -/
theorem served_phys {F : Finset ℕ} {p x : ℕ} (hp : p.Prime) (hpx : p ≤ x)
    (hF : ∀ q ∈ F, q.Prime ∧ x < q) (w : ℕ → ℤ) :
    ∃ v : ℕ → ℤ, ∀ q ∈ F, ∀ t : ℤ,
      Int.ModEq q ((p : ℤ) * t) (w q) ↔ Int.ModEq q t (v q) := by
  refine ⟨pulled w p, fun q hq t => physical_modEq_iff ?_ w t⟩
  exact (Nat.coprime_primes hp (hF q hq).1).mpr (hpx.trans_lt (hF q hq).2).ne


end Erdos970.Research.RepairCells30
