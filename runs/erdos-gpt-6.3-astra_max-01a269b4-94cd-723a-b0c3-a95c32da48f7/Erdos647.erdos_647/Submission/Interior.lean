import Submission.Nearest
import Submission.DSecond
import Submission.Primes

/-! # Interiors of nearest-predecessor edges

The union of the open intervals `(m,n)` over these edges makes sense
without assuming an infinite path. The integers not in this union are
the vertices of the maximal paths, separated by the cuts satisfying `Fits`.
-/

namespace Erdos647
open Finset

def Skipped (x : ℕ) : Prop := ∃ m n, Close m n ∧ m < x ∧ x < n

variable {x m n H K D : ℕ}

theorem Active.not_skipped (h : Active x) : ¬Skipped x := by
  rintro ⟨m,n,hc,hm,hn⟩
  exact hc.skip hm hn h

theorem skipped_iff_missing (h : Active 24) (hx : 24 ≤ x) :
    Skipped x ↔ x ∉ Set.range Nearest.orbit := by
  constructor
  · rintro hs ⟨i,rfl⟩
    exact (Nearest.active_orbit h i).not_skipped hs
  · intro hmiss
    have he : ∃ i, x ≤ Nearest.orbit i := ⟨x,(Nearest.path h).mono.id_le x⟩
    have hu := (Nat.find_spec he).lt_of_ne (fun e ↦ hmiss ⟨_,e.symm⟩)
    cases hi : Nat.find he with
    | zero => rw [hi,Nearest.orbit] at hu; omega
    | succ i =>
      rw [hi] at hu
      exact ⟨_,_,Nearest.close_orbit h i,lt_of_not_ge (Nat.find_min he (by omega : i < _)),hu⟩

/-- The last vertex before a fitting cut is both unskipped and childless. -/
theorem fits_succ_iff : Fits (x+1) ↔ ¬Skipped x ∧ x.divisors.card ≤ 3 := by
  constructor
  · intro h
    constructor
    · rintro ⟨m,n,⟨⟨hp,_,ht⟩,_⟩,hm,hn⟩
      exact not_fits_iff_crossing.mpr ⟨m,hp,by omega,by omega⟩ h
    · by_cases hx : x = 0
      · simp [hx]
      simpa using h 1 (by decide) (by omega)
  · rintro ⟨hs,ht⟩
    by_contra hh
    obtain ⟨j,hj⟩ := not_fits_iff_crossing.mp hh
    obtain ⟨m,_,hm⟩ := hj.close
    have hm' := hm.1.2.1
    rcases (show m ≤ x by omega).eq_or_lt with he | hl
    · subst m; have := hm.1.2.2; omega
    · exact hs ⟨m,x+1,hm,hl,by omega⟩

namespace Interior
noncomputable section


open Classical in
def gaps (H : ℕ) : Finset ℕ := (Icc 1 H).filter Skipped

private def small (H K : ℕ) : Finset ℕ :=
  ((2*H).primesLE ∪ ((range ((2*H).sqrt+1)).image fun t ↦ t^2)).biUnion
    fun p ↦ Ico (p+1-2*K) (p+1)

open Classical in
private def targets (H K : ℕ) : Finset ℕ :=
  (range (2*H)).filter fun n ↦ 2*K < n ∧ Interval.Short K n

private def medium (H K D : ℕ) : Finset ℕ :=
  (targets H K).biUnion fun n ↦ Ico (n-D) n

private def large (H D : ℕ) : Finset ℕ :=
  ((Icc 1 H).filter fun m : ℕ ↦ D < m.divisors.card).biUnion
    fun m ↦ Ico m (m + m.divisors.card)

private lemma cover : gaps H ⊆ (small H K ∪ medium H K D) ∪ large H D := by
  classical
  intro x hx
  obtain ⟨h, m,n,hc,hm,hn⟩ := mem_filter.mp hx
  have hH := (mem_Icc.mp h).2
  obtain ⟨hp,_,ht⟩ := hc.1
  have hl : n < 2*H := by have := Nat.card_divisors_le_self m; omega
  by_cases hK : n-m ≤ 2*K
  · have ht' : (n-1).divisors.card ≤ 3 := by
      by_contra! he
      exact hc.2 (n-1) (by omega) (by omega) ⟨by omega,by omega,by omega⟩
    apply mem_union_left
    apply mem_union_left
    refine mem_biUnion.mpr ⟨n-1,?_,mem_Ico.mpr ⟨by omega,by omega⟩⟩
    by_cases hp' : Nat.Prime (n-1)
    · exact mem_union_left _ (Nat.mem_primesLE.mpr ⟨by omega,hp'⟩)
    obtain ⟨t,he⟩ := (Fits.card_of_composite (by omega : 1 < n-1) hp').2.resolve_left (by omega)
    have hh := Nat.le_sqrt'.mpr (show t^2 ≤ 2*H by omega)
    exact mem_union_right _ (mem_image.mpr ⟨t,mem_range.mpr (by omega),he.symm⟩)
  by_cases hd : n-m ≤ D
  · apply mem_union_left
    apply mem_union_right
    exact mem_biUnion.mpr ⟨n,mem_filter.mpr ⟨mem_range.mpr hl,by omega,hc.short (by omega)⟩,
      mem_Ico.mpr ⟨by omega,hn⟩⟩
  exact mem_union_right _ (mem_biUnion.mpr ⟨m,mem_filter.mpr
    ⟨mem_Icc.mpr ⟨hp,by omega⟩,by omega⟩,mem_Ico.mpr ⟨hm.le,by omega⟩⟩)

private lemma small_bound : (small H K).card ≤
    ((2*H).primeCounting + ((2*H).sqrt+1)) * (2*K) := by
  unfold small
  refine (card_biUnion_le_card_mul _ _ (2*K) ?_).trans ?_
  · intro p _; rw [Nat.card_Ico]; omega
  · apply Nat.mul_le_mul_right
    refine (card_union_le _ _).trans ?_
    rw [Nat.primesLE_card_eq_primeCounting]
    exact Nat.add_le_add_left (card_image_le.trans (card_range _).le) _

private lemma medium_bound {s : ℕ} (hs : 14 ≤ s) (hh : 2^((2^s)^7) ≤ H) :
    (medium H (2^s) D).card * 2^(2^s) ≤ 2*H*D := by
  classical
  have ht : (targets H (2^s)).card * 2^(2^s) ≤ 2*H := by
    apply Interval.power_bound_short (b := 0) hs (by omega) (filter_subset _ _)
    intro n hn
    rw [zero_add]
    exact (mem_filter.mp hn).2
  have hc : (medium H (2^s) D).card ≤ (targets H (2^s)).card * D :=
    card_biUnion_le_card_mul _ _ D (by intro n _; rw [Nat.card_Ico]; omega)
  refine (Nat.mul_le_mul_right _ hc).trans ?_
  rw [mul_right_comm]
  exact Nat.mul_le_mul_right _ ht

private lemma large_bound : ((large H D).card:ℝ)*D ≤ H * (harmonic H:ℝ)^3 := by
  refine le_trans ?_ (divisor_moment H)
  let S := (Icc 1 H).filter fun m : ℕ ↦ D < m.divisors.card
  have hc : (large H D).card ≤ ∑ m ∈ S, m.divisors.card := by
    apply card_biUnion_le.trans
    exact sum_le_sum fun m _ ↦ by simp [Nat.card_Ico]
  have h' : ((large H D).card:ℝ) ≤ ∑ m ∈ S, (m.divisors.card:ℝ) := by exact_mod_cast hc
  refine (mul_le_mul_of_nonneg_right h' (by positivity : (0:ℝ) ≤ D)).trans ?_
  rw [sum_mul]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (s := S) (filter_subset _ _)
    (fun i _ _ ↦ by positivity))
  apply sum_le_sum
  intro m hm
  rw [sq]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast (mem_filter.mp hm).2.le) (by positivity)

/-- Quantitative bound valid whether or not the path from 24 is infinite. -/
theorem bound {s : ℕ} (hs : 14 ≤ s) (hh : 2^((2^s)^7) ≤ H) (hd : 0 < D) :
    ((gaps H).card:ℝ) ≤
      ((2*H).primeCounting + ((2*H).sqrt:ℝ) + 1) * (2*2^s) +
      2*(H:ℝ)*D / 2^(2^s) + H*(harmonic H:ℝ)^3/D := by
  have hc := (card_le_card (cover (H := H) (K := 2^s) (D := D))).trans
    ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  apply le_trans (Nat.cast_le (α := ℝ) |>.mpr hc)
  rw [Nat.cast_add,Nat.cast_add]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · rw [add_assoc]
    exact_mod_cast (small_bound (H := H) (K := 2^s))
  · rw [le_div_iff₀ (by positivity)]
    exact_mod_cast medium_bound (D := D) hs hh
  · rw [le_div_iff₀ (by positivity)]
    exact large_bound

end
end Interior
end Erdos647
