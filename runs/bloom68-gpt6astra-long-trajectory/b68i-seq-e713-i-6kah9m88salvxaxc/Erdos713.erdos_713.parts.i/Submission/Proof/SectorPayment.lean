import Submission.Proof.SectorRoots
import Submission.Proof.SectorWitness

/-! Finite reference-load sector payment. The subpack is on a spanning J≤G,
and all margins, beta and mass on the right are those of the ORIGINAL w on G.
No acyclicity, square-cover property, or physical adjacency of pair edges. -/
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
namespace Sector713
open Finset SimpleGraph
universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable
noncomputable section

/-- One direction, and exactly one, for every edge of an arbitrary pair graph. -/
structure PairOrientation (B : SimpleGraph V) where
  out : V → Finset V
  covers : ∀ x z, B.Adj x z ↔ z ∈ out x ∨ x ∈ out z
  unique : ∀ x z, z ∈ out x → x ∉ out z

theorem PairOrientation.no_self {B : SimpleGraph V} (O : PairOrientation B) (x : V) :
    x ∉ O.out x := fun h => B.irrefl ((O.covers x x).mpr (Or.inl h))

/-- Oriented pairs count once. The reverse term cannot be silently discarded. -/
theorem sum_oriented {B : SimpleGraph V} (O : PairOrientation B) (f : Sym2 V → ℝ) :
    (∑ x, ∑ z ∈ O.out x, f s(x,z)) = ∑ p ∈ B.edgeFinset, f p := by
  classical
  let g : Sym2 V → ℝ := fun p => if p ∈ B.edgeFinset then f p else 0
  have hg : ∀ x, g s(x,x) = 0 := by intro x; simp [g]
  have hp (x z : V) : g s(x,z) =
      (if z ∈ O.out x then f s(x,z) else 0) +
      (if x ∈ O.out z then f s(z,x) else 0) := by
    by_cases hx : z ∈ O.out x
    · have hz := O.unique x z hx
      have hb := (O.covers x z).mpr (Or.inl hx)
      simp [g,hx,hz,hb]
    · by_cases hz : x ∈ O.out z
      · have hb := (O.covers x z).mpr (Or.inr hz)
        simp [g,hx,hz,hb,Sym2.eq_swap]
      · have hb : ¬B.Adj x z := by simpa only [O.covers, hx,hz,or_self] using (not_false : ¬False)
        simp [g,hx,hz,hb]
  have h := sum_sym2_twice g hg
  simp_rw [hp] at h
  simp only [sum_add_distrib] at h
  have hr : (∑ x, ∑ z, if x ∈ O.out z then f s(z,x) else 0) =
      ∑ x, ∑ z, if z ∈ O.out x then f s(x,z) else 0 := sum_comm
  rw [hr] at h
  have hl : (∑ x, ∑ z, if z ∈ O.out x then f s(x,z) else 0) =
      ∑ x, ∑ z ∈ O.out x, f s(x,z) := by
    apply sum_congr rfl; intro x _
    exact sum_mask_subset univ _ (subset_univ _) _
  have hg' : (∑ p, g p) = ∑ p ∈ B.edgeFinset, f p :=
    sum_mask_subset univ _ (subset_univ _) _
  rw [hl,hg'] at h
  linarith

theorem sum_unoriented (B : SimpleGraph V) (f : Sym2 V → ℝ) :
    (∑ x, ∑ z ∈ B.neighborFinset x, f s(x,z)) = 2 * ∑ p ∈ B.edgeFinset, f p := by
  classical
  have h := sum_sym2_twice (fun p => if p ∈ B.edgeFinset then f p else 0)
    (by intro x; simp)
  rw [sum_mask_subset univ B.edgeFinset (subset_univ _) f] at h
  simpa only [mem_edgeFinset, mem_edgeSet, ← sum_filter, neighborFinset_eq_filter] using h

namespace SquareWeight
variable {G J : SimpleGraph V} (w : SquareWeight G) (u : SquareWeight J)

/-- Pointwise domination only on actual current squares suffices. -/
theorem q_host_mono (hJG : J ≤ G)
    (huw : ∀ q ∈ squares J, u.weight q ≤ w.weight q) (p : Sym2 V) (v : V) :
    u.q p v ≤ w.q p v := by
  apply sum_le_sum
  intro z _
  by_cases h : s(p,s(v,z)) ∈ squares J
  · have hG := squares_mono hJG h
    simpa only [matrix,if_pos h,if_pos hG] using huw _ h
  · rw [u.matrix_off h]
    exact w.matrix_nonneg _ _

theorem total_directed_load : (∑ x, ∑ v, w.edgeLoad s(x,v)) = 8*w.mass := by
  simp_rw [show ∀ x v, w.edgeLoad s(x,v) = w.load (x,v) from fun x v => w.edgeLoad_mk (x,v)]
  rw [← Fintype.sum_prod_type]
  exact w.total_load

/-- Actual rooted sum at one ordered physical incidence. -/
def outgoingRoot (O : V → Finset V) (x v : V) : ℝ :=
  ∑ z ∈ localPartners J O x v, u.q s(x,z) v

theorem outgoingRoot_nonneg (O : V → Finset V) (x v : V) : 0 ≤ u.outgoingRoot O x v :=
  sum_nonneg (fun _z _ => u.q_nonneg _ _)

theorem outgoingRoot_le_load (O : V → Finset V) (x v : V) :
    u.outgoingRoot O x v ≤ u.edgeLoad s(x,v) := by
  rw [← u.one_incidence]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun z _ _ => u.q_nonneg _ _)

theorem outgoingRoot_zero (O : V → Finset V) (x v : V) (h : ¬J.Adj x v) :
    u.outgoingRoot O x v = 0 := by
  apply sum_eq_zero
  intro z _
  exact u.q_off (by simp [isWedge_mk,h])

/-- Two actual roots per diagonal, one selected outgoing endpoint. -/
theorem outgoingRoot_total (O : V → Finset V) :
    (∑ x, ∑ v, u.outgoingRoot O x v) = 2 * ∑ x, ∑ z ∈ O x, u.demand s(x,z) := by
  simp only [outgoingRoot,localPartners,sum_filter]
  have hh (x z v : V) : (if J.Adj v z then u.q s(x,z) v else 0) = u.q s(x,z) v := by
    by_cases h : J.Adj v z
    · simp [h]
    · rw [if_neg h, u.q_off (by simp [isWedge_mk, J.adj_comm z v, h])]
  simp_rw [hh]
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  rw [sum_comm,mul_sum]
  exact sum_congr rfl (fun z _ => u.total_q s(x,z))

/-- The weighted exceptional bill, before replacing original loads by a cap. -/
theorem outgoing_reference_bill (hJG : J ≤ G)
    (huw : ∀ q ∈ squares J, u.weight q ≤ w.weight q)
    (O : V → Finset V) (k : ℕ) {beta : ℝ} (hb : 0 ≤ beta)
    (hq : ∀ x z v, w.q s(x,z) v ≤ beta * w.edgeLoad s(x,v)) :
    (∑ x, ∑ z ∈ O x, u.demand s(x,z)) ≤
      4*(k-1:ℕ)*beta*w.mass +
        (∑ r ∈ exceptional J O k, w.edgeLoad s(r.1,r.2))/2 := by
  classical
  have hpoint (x v : V) : u.outgoingRoot O x v ≤
      (k-1:ℕ)*beta*w.edgeLoad s(x,v) +
        (if (x,v) ∈ exceptional J O k then w.edgeLoad s(x,v) else 0) := by
    have hn : 0 ≤ (k-1:ℕ)*beta*w.edgeLoad s(x,v) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hb) (w.edgeLoad_nonneg _)
    by_cases he : (x,v) ∈ exceptional J O k
    · rw [if_pos he]
      have hm : u.edgeLoad s(x,v) ≤ w.edgeLoad s(x,v) := by
        rw [← u.one_incidence, ← w.one_incidence]
        exact sum_le_sum (fun z _ => w.q_host_mono u hJG huw _ _)
      exact (u.outgoingRoot_le_load O x v).trans (hm.trans (le_add_of_nonneg_left hn))
    · rw [if_neg he,add_zero]
      by_cases hax : J.Adj x v
      · have hcard : (localPartners J O x v).card ≤ k-1 := by
          have hh : ¬k ≤ (localPartners J O x v).card := by
            intro hk; exact he (by simp [exceptional,badRoots,hax,hk])
          omega
        calc
          _ ≤ ∑ _z ∈ localPartners J O x v, beta*w.edgeLoad s(x,v) :=
            sum_le_sum (fun z _ => (w.q_host_mono u hJG huw _ _).trans (hq x z v))
          _ = (localPartners J O x v).card * (beta*w.edgeLoad s(x,v)) := by simp
          _ ≤ (k-1:ℕ) * (beta*w.edgeLoad s(x,v)) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (mul_nonneg hb (w.edgeLoad_nonneg _))
          _ = _ := by ring
      · rw [u.outgoingRoot_zero O x v hax]; exact hn
  have hsum := sum_le_sum (s := (univ : Finset V)) (fun x _ =>
    sum_le_sum (s := (univ : Finset V)) (fun v _ => hpoint x v))
  rw [u.outgoingRoot_total] at hsum
  simp only [sum_add_distrib, ← mul_sum] at hsum
  rw [w.total_directed_load] at hsum
  have hex : (∑ x, ∑ v, if (x,v) ∈ exceptional J O k then w.edgeLoad s(x,v) else 0) =
      ∑ r ∈ exceptional J O k, w.edgeLoad s(r.1,r.2) := by
    simpa only [Fintype.sum_prod_type] using
      (sum_mask_subset univ (exceptional J O k) (subset_univ _) (fun r => w.edgeLoad s(r.1,r.2)))
  rw [hex] at hsum
  linarith

theorem outgoing_payment (hJG : J ≤ G)
    (huw : ∀ q ∈ squares J, u.weight q ≤ w.weight q)
    (O : V → Finset V) (hO : ∀ x, x ∉ O x) {k t : ℕ}
    (hfree : ¬Nonempty (Copy (Biclique (k+1) t) J))
    {beta L : ℝ} (hb : 0 ≤ beta) (hL : 0 ≤ L)
    (hq : ∀ x z v, w.q s(x,z) v ≤ beta*w.edgeLoad s(x,v))
    (hload : ∀ e, w.edgeLoad e ≤ L) :
    (∑ x, ∑ z ∈ O x, u.demand s(x,z)) ≤
      4*(k-1:ℕ)*beta*w.mass + L*(t-1:ℕ)/2 * ∑ x, ((O x).card.choose k : ℝ) := by
  have hex : (∑ r ∈ exceptional J O k, w.edgeLoad s(r.1,r.2)) ≤
      L*(t-1:ℕ)* ∑ x, ((O x).card.choose k : ℝ) := by
    calc
      _ ≤ ∑ _r ∈ exceptional J O k, L := sum_le_sum (fun r _ => hload _)
      _ = L * (exceptional J O k).card := by simp [mul_comm]
      _ ≤ L * ((t-1:ℕ) * ∑ x, ((O x).card.choose k : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ hL
        exact_mod_cast exceptional_bound J O hO hfree
      _ = _ := by ring
  have h := w.outgoing_reference_bill u hJG huw O k hb hq
  linarith

/-- Counts a square once for EACH B diagonal (possibly twice). -/
def sectorDemand (B : SimpleGraph V) : ℝ := ∑ p ∈ B.edgeFinset, u.demand p

/-- Counts an actual square once if EITHER diagonal belongs to B. -/
def sectorMass (B : SimpleGraph V) : ℝ :=
  ∑ q ∈ squares J, if ∃ p ∈ q, p ∈ B.edgeFinset then u.weight q else 0

theorem sectorMass_le_demand (B : SimpleGraph V) : u.sectorMass B ≤ u.sectorDemand B := by
  classical
  unfold sectorDemand demand
  rw [sum_comm]
  apply sum_le_sum
  intro q _
  by_cases h : ∃ p ∈ q, p ∈ B.edgeFinset
  · rw [if_pos h]
    obtain ⟨p,hpq,hpB⟩ := h
    simpa only [if_pos hpq] using
      (single_le_sum (f := fun p => if p ∈ q then u.weight q else 0)
        (fun p _ => by split_ifs <;> first | exact u.nonneg q | exact le_rfl) hpB)
  · rw [if_neg h]
    exact sum_nonneg (fun p _ => by split_ifs <;> first | exact u.nonneg q | exact le_rfl)

/-- R111, general orientation, no degree cap needed. k=s-1. -/
theorem oriented_sector_payment (hJG : J ≤ G)
    (huw : ∀ q ∈ squares J, u.weight q ≤ w.weight q)
    {B : SimpleGraph V} (O : PairOrientation B) {k t : ℕ}
    (hfree : ¬Nonempty (Copy (Biclique (k+1) t) J))
    {beta L : ℝ} (hb : 0 ≤ beta) (hL : 0 ≤ L)
    (hq : ∀ x z v, w.q s(x,z) v ≤ beta*w.edgeLoad s(x,v))
    (hload : ∀ e, w.edgeLoad e ≤ L) :
    u.sectorDemand B ≤ 4*(k-1:ℕ)*beta*w.mass +
      L*(t-1:ℕ)/2 * ∑ x, ((O.out x).card.choose k : ℝ) := by
  rw [sectorDemand, ← sum_oriented O]
  exact w.outgoing_payment u hJG huw O.out O.no_self hfree hb hL hq hload

/-- R109, retaining BOTH endpoints gives half the orientation coefficients. -/
theorem unoriented_sector_payment (hJG : J ≤ G)
    (huw : ∀ q ∈ squares J, u.weight q ≤ w.weight q)
    (B : SimpleGraph V) {k t : ℕ}
    (hfree : ¬Nonempty (Copy (Biclique (k+1) t) J))
    {beta L : ℝ} (hb : 0 ≤ beta) (hL : 0 ≤ L)
    (hq : ∀ x z v, w.q s(x,z) v ≤ beta*w.edgeLoad s(x,v))
    (hload : ∀ e, w.edgeLoad e ≤ L) :
    u.sectorDemand B ≤ 2*(k-1:ℕ)*beta*w.mass +
      L*(t-1:ℕ)/4 * ∑ x, ((B.degree x).choose k : ℝ) := by
  classical
  have h := w.outgoing_payment u hJG huw (fun x => B.neighborFinset x)
    (by intro x; simp) hfree hb hL hq hload
  rw [sum_unoriented] at h
  simp only [card_neighborFinset_eq_degree] at h
  unfold sectorDemand
  linarith

end SquareWeight
end
end Sector713
