import Submission.Proof.RepairCells30
import Submission.Proof.CommonTable27
import Submission.Proof.FiberAverage

/-!
# Repair cells at arbitrary prime labels

On a fixed digit cell, the signed site `t` is determined by the quotient of
`t - l` by `q`: the remainder is already fixed by the digit. All prefix primes
other than `q` exclude a class of these quotients. At `q` we can exclude a
least occupied class at the cost of at most half the cell. A single CRT shift
then puts the retained quotients in an ordinary sifted interval.
-/

namespace Erdos970.Research.LowRepair30

open Finset Brun Brun.Edge.Buffer.Joint.PrivateIndices27

/-- Even at the prime `2`, banning one class of the index costs at most half. -/
private theorem exists_half_digit {α : Type*} (C : Finset α) (i : α → ℤ) {q : ℕ}
    (hq : q.Prime) : ∃ b : ℤ, (C.card : ℝ) ≤
      2 * ((C.filter fun t => ¬ Int.ModEq q (i t) b).card : ℝ) := by
  obtain ⟨b, -, -, hb⟩ := CommonTable27.exists_least_cell ({q} : Finset ℕ)
    (fun _ => C) (fun _ => 1) (fun _ => i) hq.pos
  let hit (t : α) := Int.ModEq q (i t) b
  have hcost : ((C.filter hit).card : ℝ) ≤ (C.card : ℝ) / q := by
    simpa [hit, CommonTable27.pooledMass, CommonTable27.cell] using hb
  have hhalf := hcost.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _)
    (by norm_num : (0 : ℝ) < 2) (Nat.ofNat_le_cast.mpr hq.two_le))
  have hpart : ((C.filter hit).card : ℝ) + (C.filter fun t => ¬ hit t).card = C.card := by
    exact_mod_cast card_filter_add_card_filter_not (s := C) hit
  refine ⟨b, ?_⟩
  change (C.card : ℝ) ≤ 2 * ((C.filter fun t => ¬ hit t).card : ℝ)
  linarith only [hhalf, hpart]

/-- Quotient coordinates relative to the left endpoint. No sign condition on
`l` or the digit is needed, and the length bound works also when `m < q`. -/
private theorem index_bounds {l t : ℤ} {m q : ℕ} (ht : t ∈ Ico l (l + m)) (hq : 0 < q) :
    0 ≤ (t - l) / (q : ℤ) ∧ (t - l) / (q : ℤ) < (m / q + 1 : ℕ) := by
  obtain ⟨hlo, hhi⟩ := mem_Ico.mp ht
  have hu := Int.ediv_le_ediv (Int.natCast_pos.mpr hq) (show t - l ≤ (m : ℤ) by omega)
  rw [Nat.cast_add, Nat.cast_one, Int.natCast_ediv]
  exact ⟨Int.ediv_nonneg (sub_nonneg.mpr hlo) (Int.natCast_nonneg q), by omega⟩

/-- A translated unit row of length `m / q + 1` contains an injective image
of at least half the cell. Only the test at `q` can cost any sites. -/
private theorem cell_le_twice_row {A : Finset ℤ} {l : ℤ} {m x q : ℕ}
    (hA : A ⊆ Ico l (l + m)) (havoid : ∀ t ∈ A, ∀ r ∈ Nat.primesLE x, ¬ (r : ℤ) ∣ t)
    (hq : q.Prime) (z : ℤ) : ∃ a : ℤ, ((A.filter fun t => Int.ModEq q t z).card : ℝ) ≤
      2 * ((liv (Nat.primesLE x) 1 a (m / q + 1)).card : ℝ) := by
  let C := A.filter fun t => Int.ModEq q t z
  let i (t : ℤ) := (t - l) / (q : ℤ)
  let c := l + (z - l) % (q : ℤ)
  have recover {t : ℤ} (ht : t ∈ C) : c + (q : ℤ) * i t = t := by
    have he := ((mem_filter.mp ht).2.sub_right l).eq
    dsimp only [c, i]
    rw [← he, add_assoc, Int.emod_add_mul_ediv]
    omega
  obtain ⟨b, hhalf⟩ := exists_half_digit C i hq
  let K := C.filter fun t => ¬ Int.ModEq q (i t) b
  let ban (r : ℕ) : ℤ := if r = q then b else pulled (fun _ => -c) q r
  have miss {t : ℤ} (ht : t ∈ K) (r : ℕ) (hr : r ∈ Nat.primesLE x) :
      ¬ Int.ModEq r (i t) (ban r) := by
    obtain ⟨htC, hgood⟩ := mem_filter.mp ht
    by_cases he : r = q
    · subst r
      simpa only [ban, if_pos rfl] using hgood
    · have hcop := (Nat.coprime_primes hq (Nat.prime_of_mem_primesLE hr)).mpr (Ne.symm he)
      intro h
      have hphys := (physical_modEq_iff hcop (fun _ => -c) (i t)).mpr
        (by simpa only [ban, if_neg he] using h)
      apply havoid t (mem_filter.mp htC).1 r hr
      exact Int.modEq_zero_iff_dvd.mp
        (by simpa only [recover htC, add_neg_cancel] using hphys.add_left c)
  obtain ⟨a, ⟨-, ha⟩, -⟩ := Sharp.existsUnique_liftShift (u := Nat.primesLE x)
    (fun _ => Nat.prime_of_mem_primesLE) ban
  have embed : K.card ≤ (liv (Nat.primesLE x) 1 a (m / q + 1)).card := by
    apply card_le_card_of_injOn (fun t => i t + (a : ℤ))
    · intro t ht
      have htC : t ∈ C := (mem_filter.mp ht).1
      obtain ⟨hlo, hhi⟩ := index_bounds (hA (mem_filter.mp htC).1) hq.pos
      change 0 ≤ i t at hlo
      change i t < (m / q + 1 : ℕ) at hhi
      change i t + (a : ℤ) ∈ liv (Nat.primesLE x) 1 a (m / q + 1)
      refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, one_dvd _, ?_⟩
      intro r hr hd
      exact miss ht r hr (((Sharp.lift_dvd_iff_modEq r a (i t)).mp hd).trans (ha r hr))
    · intro t ht u hu he
      have hi : i t = i u := add_right_cancel he
      calc
        t = c + (q : ℤ) * i t := (recover (mem_filter.mp ht).1).symm
        _ = c + (q : ℤ) * i u := by rw [hi]
        _ = u := recover (mem_filter.mp hu).1
  refine ⟨a, hhalf.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))⟩
  exact_mod_cast embed

/-- A cap at the common level `X` for one signed repair digit, including a
label in the sieving prefix. -/
theorem cell_cap {A : Finset ℤ} {l : ℤ} {m x q : ℕ} {X : ℝ}
    (hA : A ⊆ Ico l (l + m)) (havoid : ∀ t ∈ A, ∀ r ∈ Nat.primesLE x, ¬ (r : ℤ) ∣ t)
    (hq : q.Prime) (hX : 1 < X) (hx : ⌊Real.sqrt X⌋₊ ≤ x) (hlog : 1 ≤ Real.log X) (z : ℤ) :
    ((A.filter fun t => Int.ModEq q t z).card : ℝ) ≤
      (4 * (m : ℝ) / Real.log X) * (q : ℝ)⁻¹ + 520 * X / (Real.log X) ^ 2 := by
  obtain ⟨a, ha⟩ := cell_le_twice_row hA havoid hq z
  have row := Sharp.sharp_row_cap (fun _ => Nat.prime_of_mem_primesLE) hX (Nat.primesLE_mono hx)
    (d := 1) one_pos (fun p _ => Nat.coprime_one_left p) a (m / q + 1)
  simp only [Nat.cast_one, div_one] at row
  have hlen : ((m / q + 1 : ℕ) : ℝ) ≤ (m : ℝ) / q + 1 := by
    rw [Nat.cast_add, Nat.cast_one]
    exact add_le_add Nat.cast_div_le le_rfl
  have hL := zero_lt_one.trans_le hlog
  have hround : 4 / Real.log X ≤ 8 * X / (Real.log X) ^ 2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hL)).mpr
    rw [sq, ← mul_assoc, div_mul_cancel₀ _ hL.ne']
    linarith only [Real.log_le_self (zero_le_one.trans hX.le), hX]
  calc
    _ ≤ 2 * (2 * ((m / q + 1 : ℕ) : ℝ) / Real.log X + 256 * X / (Real.log X) ^ 2) :=
      ha.trans (mul_le_mul_of_nonneg_left row (by norm_num))
    _ ≤ 2 * (2 * ((m : ℝ) / q + 1) / Real.log X + 256 * X / (Real.log X) ^ 2) := by gcongr
    _ = (4 * (m : ℝ) / Real.log X) * (q : ℝ)⁻¹ +
        (4 / Real.log X + 512 * X / (Real.log X) ^ 2) := by ring
    _ ≤ _ := by
      apply add_le_add le_rfl
      calc
        _ ≤ 8 * X / (Real.log X) ^ 2 + 512 * X / (Real.log X) ^ 2 := add_le_add hround le_rfl
        _ = _ := by ring

/-- A uniform repair cap for any finite set of prime labels. Cells need not be
disjoint and labels may lie on either side of `x`. -/
theorem served_cap {A : Finset ℤ} {F : Finset ℕ} {l : ℤ} {m x : ℕ} {X : ℝ}
    (hA : A ⊆ Ico l (l + m)) (havoid : ∀ t ∈ A, ∀ r ∈ Nat.primesLE x, ¬ (r : ℤ) ∣ t)
    (hF : ∀ q ∈ F, q.Prime) (hX : 1 < X) (hx : ⌊Real.sqrt X⌋₊ ≤ x)
    (hlog : 1 ≤ Real.log X) (v : ℕ → ℤ) :
    ((RepairCells30.served A F v).card : ℝ) ≤
      (4 * (m : ℝ) / Real.log X) * (∑ q ∈ F, (q : ℝ)⁻¹) +
        F.card * (520 * X / (Real.log X) ^ 2) := by
  let cell (q : ℕ) := A.filter fun t => Int.ModEq q t (v q)
  have cover : RepairCells30.served A F v ⊆ F.biUnion cell := by
    intro t ht
    obtain ⟨htA, q, hq, he⟩ := mem_filter.mp ht
    exact mem_biUnion.mpr ⟨q, hq, mem_filter.mpr ⟨htA, he⟩⟩
  have count : (RepairCells30.served A F v).card ≤ ∑ q ∈ F, (cell q).card :=
    (card_le_card cover).trans card_biUnion_le
  calc
    _ ≤ ∑ q ∈ F, ((cell q).card : ℝ) := by exact_mod_cast count
    _ ≤ _ := (sum_le_sum fun q hq => cell_cap hA havoid (hF q hq) hX hx hlog (v q)).trans_eq
      (by rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul])


end Erdos970.Research.LowRepair30
