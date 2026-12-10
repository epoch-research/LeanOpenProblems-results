import Submission.EGPortCore
import Submission.EGPortOrient

/-! # Selecting oriented ports with large directed outdegree on both shores -/

namespace EG.Port

open Finset

variable {I V : Type*} [DecidableEq I] [DecidableEq V]

private theorem cubic_bound {t : ℕ} (h : 16 ≤ t) : 64*t^3 ≤ 4^t := by
  induction t, h using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ]
    refine le_trans ?_ (Nat.mul_le_mul_right 4 ih)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    ring_nf
    omega

/-- The quantitative hypotheses used for pruning, orientation, and the final
length estimate. `t` is the common target outdegree. -/
theorem parameters (d K : ℕ) (hK : 1 ≤ K) (hd : 4096*K^2 ≤ d) :
    let t := d/(16*K)
    0 < t ∧ t + 8*t*K < d ∧ 4*(8*t*(2*d)) ≤ 4^t ∧ d ≤ 32*K*t := by
  let t := d/(16*K)
  change 0 < t ∧ t + 8*t*K < d ∧ 4*(8*t*(2*d)) ≤ 4^t ∧ d ≤ 32*K*t
  have hpos : 0 < 16*K := by positivity
  have hbig : 256*K ≤ t := (Nat.le_div_iff_mul_le hpos).mpr (by nlinarith)
  have ht : 0 < t := by omega
  have hfloor : t * (16*K) ≤ d := Nat.div_mul_le_self ..
  have hKt := Nat.le_mul_of_pos_left t (show 0 < K by omega)
  have hstrict : t + 8*t*K < d := by nlinarith
  have hceil : d < 16*K*(t+1) := Nat.lt_mul_div_succ _ hpos
  have hweak : d ≤ 32*K*t := by nlinarith [Nat.mul_le_mul_left (16*K) (show 1 ≤ t by omega)]
  have hsquare : d ≤ t*t := hweak.trans (Nat.mul_le_mul_right t (by omega))
  have hc := cubic_bound (show 16 ≤ t by omega)
  exact ⟨ht, hstrict, le_trans (by nlinarith [Nat.mul_le_mul_left (64*t) hsquare]) hc, hweak⟩

/-- From large lists and a path/hub size ratio, select a nonempty induced
system and independently orient its paths, with minimum outdegree `d/(16*K)`
on *both* shores of the directed incidence graph. `swap p` is the start end. -/
theorem select (P : Finset I) (B : Finset V) (U : I → Bool → Finset V) (d K : ℕ)
    (hB : B.Nonempty) (hK : 1 ≤ K) (hd : 4096*K^2 ≤ d) (hratio : B.card ≤ K*P.card)
    (hU : ∀ p ∈ P, ∀ e, U p e ⊆ B ∧ d ≤ (U p e).card) :
    ∃ Q ⊆ P, ∃ C ⊆ B, ∃ swap : I → Bool, Q.Nonempty ∧
      (∀ p ∈ Q, d/(16*K) ≤ (U p (!(swap p)) ∩ C).card) ∧
      ∀ h ∈ C, d/(16*K) ≤ (Q.filter fun p ↦ h ∈ U p (swap p)).card := by
  classical
  let t := d/(16*K)
  obtain ⟨ht, hprice, hnum, _⟩ := parameters d K hK hd
  change 0 < t at ht
  change t + 8*t*K < d at hprice
  have hP : 0 < P.card := by
    have := card_pos.mpr hB
    by_contra! hz
    have hh : B.card ≤ 0 := hratio.trans (by simp [Nat.eq_zero_of_le_zero hz])
    omega
  have cut (p : I) (e : Bool) : ∃ s ⊆ U p e, p ∈ P → s.card = d := by
    by_cases hp : p ∈ P
    · obtain ⟨s, hs, hc⟩ := exists_subset_card_eq (hU p hp e).2
      exact ⟨s, hs, fun _ ↦ hc⟩
    · exact ⟨∅, empty_subset _, fun h ↦ (hp h).elim⟩
  choose L hLU hL using cut
  have hwidth (p : I) (hp : p ∈ P) : width L B p = d := by
    have hLe (e : Bool) := (hLU p e).trans (hU p hp e).1
    simp [width, inter_eq_left.mpr (hLe false), inter_eq_left.mpr (hLe true), hL p _ hp]
  have hsur : t * P.card + (8*t) * B.card < ∑ p ∈ P, width L B p := calc
    _ ≤ t * P.card + (8*t) * (K*P.card) := Nat.add_le_add_left (Nat.mul_le_mul_left _ hratio) _
    _ = (t+8*t*K)*P.card := by ring
    _ < d * P.card := Nat.mul_lt_mul_of_pos_right hprice hP
    _ = ∑ p ∈ P, width L B p := by rw [sum_const_nat hwidth, Nat.mul_comm]
  obtain ⟨Q, hQP, C, hCB, hQ, ends, inc⟩ := core L t (8*t) P B hsur
  have wit (h : V) : ∃ w ⊆ incident L Q h, h ∈ C → w.card = 8*t := by
    by_cases hh : h ∈ C
    · obtain ⟨w, hw, hc⟩ := exists_subset_card_eq (inc h hh)
      exact ⟨w, hw, fun _ ↦ hc⟩
    · exact ⟨∅, empty_subset _, fun hh' ↦ (hh hh').elim⟩
  choose W hWi hWc using wit
  let A := fun h ↦ Q.filter (fun p ↦ h ∈ L p true)
  have hW (h : V) : W h ⊆ Q := (hWi h).trans (filter_subset ..)
  have hfreq (p : I) (hp : p ∈ Q) : (C.filter (fun h ↦ p ∈ W h)).card ≤ 2*d := calc
    _ ≤ (L p false ∪ L p true).card := card_le_card (by
      intro h hh; exact (mem_filter.mp (hWi h (mem_filter.mp hh).2)).2)
    _ ≤ (L p false).card + (L p true).card := card_union_le ..
    _ = 2*d := by rw [hL p false (hQP hp), hL p true (hQP hp)]; omega
  obtain ⟨z, _, hz⟩ := orient Q C W A t (2*d) ht (by omega) hnum
    (fun h _ ↦ hW h) hWc hfreq
  let swap := fun p ↦ decide (p ∈ z)
  refine ⟨Q, hQP, C, hCB, swap, hQ, ?_, ?_⟩
  · intro p hp
    exact (ends p hp (!(swap p))).trans (card_le_card (inter_subset_inter_right (hLU _ _)))
  · intro h hh
    refine (hz h hh).trans (card_le_card ?_)
    intro p hp
    obtain ⟨hpw, hbit⟩ := mem_filter.mp hp
    have hpQ := hW h hpw
    have hinter := (mem_filter.mp (hWi h hpw)).2
    refine mem_filter.mpr ⟨hpQ, hLU _ _ ?_⟩
    by_cases hbit' : p ∈ z
    · simpa [swap, hbit'] using (mem_filter.mp (hbit.mp hbit')).2
    · have hnot : h ∉ L p true := fun hi ↦ hbit' (hbit.mpr (mem_filter.mpr ⟨hpQ, hi⟩))
      simpa [swap, hbit'] using (mem_union.mp hinter).resolve_right hnot

end EG.Port
