import Submission.Proof.MateGateSelect
import Submission.Proof.MateGateDegrees
import Submission.Proof.MateGateComplex
import Submission.Proof.MateGateDomains

/-! # The static arbitrary-mate estimate and rational gate

Only the counting conclusions require `PacketPower`. The list bound, literal
Cartesian chart identities, numerical degree bound, and complex-fiber
uniqueness are unconditional at the given frame. -/
namespace MateGate
noncomputable section
open MesoPack SeedAmplify Finset
open PacketBlock.Seven (coefficient scalePower)
open scoped Classical

/-- A parent packet cap also applies to subcollections with its OLD numeric
budget. To pay at the child's OWN scale, use uniform `PacketPower`. -/
theorem cap_restrict {T : Table} {N : ℕ} (cap : PacketCap T N) (Z : Finset ℂ) (hZ : Z ⊆ T.sites) :
    PacketCap (T.restrict Z hZ) N := by
  intro E hl hr c h inj matchings labels
  have hn := card_le_card (T.used_subset hZ)
  exact cap E (hl.trans hn) (hr.trans hn) c h inj matchings (fun e i => ⟨hZ (labels e i).1,(labels e i).2⟩)

theorem max_restrict (T : Table) (Z : Finset ℂ) (hZ : Z ⊆ T.sites) (p : ℂ) :
    maxMates (T.restrict Z hZ) p ≤ maxMates T p := by
  let q := maximizer (T.restrict Z hZ) p
  apply le_trans _ (le_maxMates T p q (maximizer_ne (T.restrict Z hZ) p)); apply card_le_card
  exact filter_subset_filter _ (filter_subset_filter _ hZ)

/-- Integer power form for the SUM of the row maxima, including coincidences. -/
theorem maximal_mates_power {k C N : ℕ} (hk : 0<k) (T : Table) (hn : 0<T.pins.card) (cap : PacketCap T N)
    (rate : N^k ≤ C*T.pins.card^(2*k-1)) :
    (∑ p ∈ T.pins, maxMates T p)^(scalePower k) ≤ (5*(coefficient 24 k C+1))^(scalePower k)*T.pins.card^(2*scalePower k-14) := by
  let n := T.pins.card; let H := scalePower k; let A := coefficient 24 k C
  obtain ⟨s,hs,hh⟩ := arbitrary_mates hk T hn cap rate (maximizer T)
  change (∑ p ∈ T.pins, maxMates T p) ≤ 3*s+2*n at hs
  have up : (∑ p ∈ T.pins, maxMates T p) ≤ 5*max s n := by omega
  have base : H ≤ 2*H-14 := by dsimp [H,scalePower]; omega
  have both : (max s n)^H ≤ (A+1)^H*n^(2*H-14) := by
    rcases le_total s n with e | e
    · rw [max_eq_right e]; exact (Nat.pow_le_pow_right hn base).trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega)))
    · rw [max_eq_left e]; exact hh.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ _) _))
  calc _ ≤ (5*max s n)^H := Nat.pow_le_pow_left up H
       _ = 5^H*(max s n)^H := mul_pow ..
       _ ≤ 5^H*((A+1)^H*n^(2*H-14)) := Nat.mul_le_mul_left _ both
       _ = _ := by rw [← mul_assoc,← mul_pow]

/-- Any finite collection of unary false candidates, at a single pivot. -/
theorem candidate_lists (T : Table) (p : ℂ) (D : Finset ℂ) (hp : p ∉ D) :
    (D.biUnion (compatible T p)).card ≤ D.card*(maxMates T p+2) :=
  card_biUnion_le_card_mul _ _ _ (fun _ h => compatible_card T (fun eq => hp (eq ▸ h)))

def menu : Menu := charts.image PChart.chart

/-- The entire adaptive third list at ANY two disjoint starting pairs.
A surviving third has both singleton identification and a rational rule. -/
theorem rational_gate {T : Table} {p h i : ℂ} (hh : h ∈ star T p) (hi : i ∈ star T p) (apart : Apart T.w p h i) :
    ∃ L ⊆ star T p, (star T p).card ≤ L.card+7*(maxMates T p+2)+8 ∧ ∀ j ∈ L, Third menu T.w p h i j := by
  let L := (star T p).filter fun j => Identifies T.w p h i j
  refine ⟨L,filter_subset ..,?_,?_⟩
  · have eq := card_filter_add_card_filter_not (s := star T p) (Identifies T.w p h i)
    have hu := unresolved_le hh hi apart
    calc _ = L.card + _ := eq.symm
         _ ≤ _ := (Nat.add_le_add_left hu _).trans_eq (Nat.add_assoc ..).symm
  · intro j hj; have id := (mem_filter.mp hj).2
    obtain ⟨g,hg,hv⟩ := singleton_chart id.2.2
    exact ⟨id,g.chart,mem_image_of_mem _ hg,PChart.maps hv⟩

/-- Direct interface to the SeedAmplify recursion on full tables and their
physical table children. No gate, seed, readiness or mate estimate is assumed. -/
theorem few_bad {k C : ℕ} (hk : 0<k) (power : PacketPower k C) : FewBad menu :=
  clean_of_charts charts (few_unresolved hk power) charts_for

theorem seed_readout {k C : ℕ} (hk : 0<k) (power : PacketPower k C) (d : ℝ) (hd : 0<d) (r : ℕ) (hr : 0<r) :
    ∃ A ≥ (0:ℝ), ∃ D : ℕ, ∀ T : Table, Dense T d → let V := T.pins \ exceptional menu T d
      ∃ S ⊆ V, (S.card:ℝ) ≤ A*vol T^((r:ℝ)⁻¹) ∧ ∀ p ∈ V, Readout S D p :=
  read_from_charts charts (few_unresolved hk power) charts_for d hd r hr
end
end MateGate
