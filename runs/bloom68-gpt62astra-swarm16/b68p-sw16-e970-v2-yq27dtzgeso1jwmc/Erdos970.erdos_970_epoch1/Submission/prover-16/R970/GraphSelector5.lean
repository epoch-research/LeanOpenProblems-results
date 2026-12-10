import Submission.R970.GraphPrimeSide5
import Submission.R970.GraphMarkMass5
import Submission.R970.AnnularEuler10

/-! # Selecting the actual cofactor-sieve inputs on the mark annulus

All sets and predicates use the actual inner and mark intervals. For a reduced
rational `a/b` and the full label function `c`, the same finite choices serve
the signed-area cofactor count and every per-cofactor prime row. In particular
there is a *single* positive absolute mass constant in both mark cases.
-/
namespace Erdos970.GraphSelector5
open Finset Filter GraphPrimeSide5 GraphEuler5 GraphCylinder5 Annulus
noncomputable section
attribute [local instance] Classical.propDecidable

def aligned (a : ℤ) (b : ℕ) (c : ℕ → ℕ) (I : Finset ℕ) := I.filter (Aligned a b c)

@[simp] theorem mem_aligned {a : ℤ} {b p : ℕ} {c : ℕ → ℕ} {I : Finset ℕ} :
    p ∈ aligned a b c I ↔ p ∈ I ∧ Aligned a b c p := mem_filter

def core (Q : ℝ) (a : ℤ) (b : ℕ) (c : ℕ → ℕ) := b.primeFactors ∪ aligned a b c (inner Q)

def evenFactor (a : ℤ) (b : ℕ) (c : ℕ → ℕ) : ℕ :=
  if Unaligned a b (phase c) 2 ∧ ¬ 2 ∣ b then 2 else 1

def markSet (Q : ℝ) (a : ℤ) (b : ℕ) (c : ℕ → ℕ) :=
  if tau185/3 ≤ mass (unaligned a b (phase c) (marks Q)) then {1} else aligned a b c (marks Q)

theorem inner_spec {Q : ℝ} (hQ : 0 ≤ Q) :
    ∀p∈inner Q, p.Prime ∧ (p:ℝ) ≤ (2*Q)^(1/3:ℝ) := fun _ hp =>
  ((mem_primes (by positivity)).mp hp).symm

theorem mark_spec {Q : ℝ} (hQ : 0 ≤ Q) : ∀p∈marks Q, p.Prime ∧ InMarkWindow Q p := by
  intro p hp
  obtain ⟨hhi,hlo⟩ := mem_sdiff.mp hp
  obtain ⟨hsize,hp⟩ := (mem_primes (Real.rpow_nonneg hQ _)).mp hhi
  exact ⟨hp,lt_of_not_ge fun hs => hlo ((mem_primes (Real.rpow_nonneg hQ _)).mpr ⟨hs,hp⟩),hsize⟩

theorem product_split (a : ℤ) (b : ℕ) (c : ℕ → ℕ) (I : Finset ℕ) :
    V (aligned a b c I) * V (unaligned a b (phase c) I) = V I :=
  prod_filter_mul_prod_filter_not I (Aligned a b c) _

theorem sum_split (a : ℤ) (b : ℕ) (c : ℕ → ℕ) (I : Finset ℕ) :
    mass (aligned a b c I) + mass (unaligned a b (phase c) I) = mass I :=
  sum_filter_add_sum_filter_not I (Aligned a b c) _

theorem den_disjoint {Q : ℝ} {a : ℤ} {b : ℕ} (c : ℕ → ℕ) (ha : a.natAbs.Coprime b) :
    Disjoint b.primeFactors (aligned a b c (inner Q)) := by
  apply disjoint_left.mpr; intro p hp hin
  exact unaligned_of_dvd ha (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
    (r:=phase c) (mem_aligned.mp hin).2

theorem totient_ratio {b : ℕ} (hb : 0 < b) : V b.primeFactors = (b.totient:ℝ)/b := by
  have h := congr_arg (fun x : ℚ => (x : ℝ)) (Nat.totient_eq_mul_prod_factors b)
  push_cast at h
  apply (eq_div_iff (Nat.cast_ne_zero.mpr hb.ne')).mpr
  simpa only [V,one_div,mul_comm] using h.symm

theorem core_product {Q : ℝ} {a : ℤ} {b : ℕ} (c : ℕ → ℕ) (ha : a.natAbs.Coprime b)
    (hb : 0<b) : V (core Q a b c) = ((b.totient:ℝ)/b) * V (aligned a b c (inner Q)) := by
  change (∏ p ∈ b.primeFactors ∪ aligned a b c (inner Q), _) = _
  rw [prod_union (den_disjoint c ha), ←totient_ratio hb]; rfl

/-- Cofactor-side area, Euler balance, and the prime-side case split. -/
structure Selection (w Q : ℝ) (a : ℤ) (b : ℕ) (c : ℕ → ℕ) : Prop where
  core_primes : ∀p ∈ core Q a b c, p.Prime ∧ (p≤b ∨ (p:ℝ) ≤ (2*Q)^(1/3:ℝ))
  factor : evenFactor a b c = 1 ∨ evenFactor a b c = 2
  core_factor : ∀p∈core Q a b c, ¬p ∣ evenFactor a b c
  mark_set : markSet Q a b c = {1} ∨ ∀s ∈ markSet Q a b c, s.Prime ∧ InMarkWindow Q s
  mark_core : ∀s∈markSet Q a b c, ∀p∈core Q a b c, ¬p ∣ s
  mark_mass : tau185/3 ≤ mass (markSet Q a b c)
  prime_inputs : ∀ m : ℤ, (∀ p ∈ aligned a b c (inner Q), ¬p ∣ m.natAbs) →
    evenFactor a b c ∣ m.natAbs → (∃ s ∈ markSet Q a b c, evenFactor a b c * s ∣ m.natAbs) →
    TwoOK a b m (phase c) ∧ Avoids a b c (inner Q) m ∧ MarkCase a b c (marks Q) m
  euler_balance : w ≤ Real.log Q * V (aligned a b c (inner Q)) * V (unaligned a b (phase c) (inner Q))

theorem eventually_selection : ∃ w > (0:ℝ), ∀ᶠ Q : ℝ in atTop, ∀ (a : ℤ) (b : ℕ) (c : ℕ → ℕ),
    0 < b → a.natAbs.Coprime b → Selection w Q a b c := by
  obtain ⟨w,hw,heul⟩ := uniform_euler_lower
  refine ⟨w,hw,?_⟩
  have htau : tau185 ≤ 1/15 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : 0 < (16/15:ℝ))
    norm_num at this; exact this
  filter_upwards [eventually_ge_atTop (2:ℝ), Annulus.eventually_inner_sub,
    Annulus.eventually_inner_le_marksLo, GraphMarkMass5.eventually_mark_recip_twentieth]
    with Q hQ hsub hsep hmass
  have h0 : 0 ≤ Q := by linarith
  have hLg : 0 < Real.log Q := Real.log_pos (by linarith)
  intro a b c hb ha
  let AI := aligned a b c (inner Q)
  let U := unaligned a b (phase c) (marks Q)
  have hF (p : ℕ) (hp : p ∈ core Q a b c) : p.Prime ∧ (p≤b ∨ (p:ℝ) ≤ (2*Q)^(1/3:ℝ)) := by
    rcases mem_union.mp hp with h | h
    · exact ⟨Nat.prime_of_mem_primeFactors h, Or.inl (Nat.le_of_dvd hb (Nat.dvd_of_mem_primeFactors h))⟩
    · obtain ⟨hpr,hle⟩ := inner_spec h0 p (mem_aligned.mp h).1
      exact ⟨hpr,Or.inr hle⟩
  have hcore (p : ℕ) (hp : p ∈ core Q a b c) : ¬p ∣ evenFactor a b c := by
    by_cases hneed : Unaligned a b (phase c) 2 ∧ ¬2 ∣ b
    · rw [evenFactor,if_pos hneed]
      intro h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq (hF p hp).1 Nat.prime_two).mp h
      rcases mem_union.mp hp with h | h
      · exact hneed.2 (Nat.dvd_of_mem_primeFactors h)
      · exact hneed.1 (mem_aligned.mp h).2
    · rw [evenFactor,if_neg hneed]; exact (hF p hp).1.not_dvd_one
  have he : evenFactor a b c = 1 ∨ evenFactor a b c = 2 := by unfold evenFactor; split <;> simp
  have hSC (s p : ℕ) (hs : s ∈ aligned a b c (marks Q)) (hp : p ∈ core Q a b c) : ¬p∣s := by
    intro hd
    have hmark := mark_spec h0 s (mem_aligned.mp hs).1
    obtain rfl := (Nat.prime_dvd_prime_iff_eq (hF p hp).1 hmark.1).mp hd
    rcases mem_union.mp hp with h | h
    · exact unaligned_of_dvd ha hmark.1 (Nat.dvd_of_mem_primeFactors h) (r:=phase c) (mem_aligned.mp hs).2
    · exact hmark.2.1.not_ge ((inner_spec h0 _ (mem_aligned.mp h).1).2.trans hsep)
  have hbal := (div_le_iff₀ hLg).mp (heul hQ (inner Q) (subset_union_left.trans hsub))
  change w ≤ V (inner Q) * Real.log Q at hbal
  have hbalance : w ≤ Real.log Q * V AI * V (unaligned a b (phase c) (inner Q)) := by
    simpa only [mul_assoc,AI,product_split] using (hbal.trans_eq (mul_comm ..))
  have hparity (m : ℤ) (hfac : evenFactor a b c ∣ m.natAbs) : TwoOK a b m (phase c) := by
    intro hu hb2
    have hh : Unaligned a b (phase c) 2 ∧ ¬ 2 ∣ b := ⟨hu,hb2⟩
    exact Int.natCast_dvd.mpr (by simpa only [evenFactor,if_pos hh] using hfac)
  have hsum := sum_split a b c (marks Q)
  by_cases hU : tau185/3 ≤ mass U
  · have hS : markSet Q a b c = {1} := if_pos hU
    refine ⟨hF,he,hcore,Or.inl hS,fun s hs p hp => ?_,?_,?_,hbalance⟩
    · obtain rfl := mem_singleton.mp (hS ▸ hs); exact (hF p hp).1.not_dvd_one
    · rw [hS]; simp only [mass,sum_singleton,Nat.cast_one,div_one]; linarith
    · intro m hclear hfac _
      refine ⟨hparity m hfac,
        fun p hp hA hD => hclear p (mem_aligned.mpr ⟨hp,hA⟩) (Int.natCast_dvd.mp hD),Or.inr hU⟩
  · have hS : markSet Q a b c = aligned a b c (marks Q) := if_neg hU
    refine ⟨hF,he,hcore,Or.inr (fun s hs => mark_spec h0 s (mem_aligned.mp (hS ▸ hs)).1),
      fun s hs p hp => hSC s p (hS ▸ hs) hp,?_,?_,hbalance⟩
    · rw [hS]; change (1:ℝ)/20 ≤ mass (marks Q) at hmass
      dsimp [U] at hU; linarith
    · intro m hclear hfac htrig
      obtain ⟨s,hs,hd⟩ := htrig
      have hal := mem_aligned.mp (hS ▸ hs)
      refine ⟨hparity m hfac,
        fun p hp hA hD => hclear p (mem_aligned.mpr ⟨hp,hA⟩) (Int.natCast_dvd.mp hD),
        Or.inl ⟨s,hal.1,hal.2,Int.natCast_dvd.mpr (dvd_trans (dvd_mul_left ..) hd)⟩⟩

end
end Erdos970.GraphSelector5
