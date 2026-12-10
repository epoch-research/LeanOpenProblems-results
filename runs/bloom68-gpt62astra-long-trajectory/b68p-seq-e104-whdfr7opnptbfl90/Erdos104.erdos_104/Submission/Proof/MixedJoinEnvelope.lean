import Submission.Proof.MixedJoinPlace

/-! A single envelope, at the physical size of the cut. Use a finite maximum
of *realizable site counts*, including all fields/places of the given
universes. Zero is the default for an empty maximum; small lists do not
need to satisfy any asymptotic estimate. -/
namespace MixedJoin
noncomputable section
open Finset Audit104.Height PlaceOrder SecantZoom
open scoped Classical
universe u v

def Realizes (n m : ℕ) : Prop := ∃ (T : Table), T.sites.card = m ∧ T.pins.card ≤ n ∧
  ∃ (k : Type v) (_ : Field k) (_ : CharZero k) (K : Type u) (_ : Field K) (_ : Algebra k K)
    (P : Place k K) (B : Bars (K:=K) T), ∀ h∈T.sites, Nonconstant (B.order (PlaceEqual.placeClock P) h)

def counts (n : ℕ) := (range (n^2+1)).filter (Realizes.{u,v} n)
def envelope (n : ℕ) : ℝ := ((counts.{u,v} n).sup id : ℕ)

theorem le_envelope {n m : ℕ} (H : Realizes.{u,v} n m) : (m:ℝ) ≤ envelope.{u,v} n := by
  have bd : m < n^2+1 := by
    obtain ⟨T,rfl,sz,_⟩ := H
    exact Nat.lt_succ_of_le (T.sites_le.trans (Nat.pow_le_pow_left sz 2))
  have hm : m ∈ counts.{u,v} n := mem_filter.mpr ⟨mem_range.mpr bd,H⟩
  exact Nat.cast_le.mpr (le_sup (f:=id) hm)

theorem envelope_nonneg (n : ℕ) : 0 ≤ envelope.{u,v} n := Nat.cast_nonneg _

/-- Exact (epsilon,threshold) API used by `FollowForce.fixed_density`. -/
def Tail (f : ℕ → ℝ) : Prop := ∀ ε : ℝ, 0<ε → ∃ N : ℕ, ∀ n ≥ N, f n ≤ ε*(n:ℝ)^2

theorem envelope_tail_of_inputs (order : DedicatedInput) (anti : PlaceAnti.PairInput) :
    Tail envelope.{u,v} := by
  intro ε he; obtain ⟨N,cap⟩ := mixed_square.{u,v} order anti ε he
  refine ⟨N,fun n hn ↦ ?_⟩
  apply le_trans _ (Nat.floor_le (show 0 ≤ ε*(n:ℝ)^2 by positivity))
  apply Nat.cast_le.mpr; apply Finset.sup_le
  intro m hm
  obtain ⟨T,rfl,sz,k,instk,cz,K,instK,alg,P,B,mix⟩ := (mem_filter.mp hm).2
  exact Nat.le_floor (cap n hn P T B sz mix)

open Filter Asymptotics in
theorem envelope_littleO_of_tail (tail : Tail envelope.{u,v}) :
    envelope.{u,v} =o[atTop] (fun n : ℕ ↦ (n:ℝ)^2) := by
  apply isLittleO_iff.mpr; intro ε he; obtain ⟨N,cap⟩ := tail ε he
  filter_upwards [eventually_ge_atTop N] with n hn
  simpa only [Real.norm_eq_abs,abs_of_nonneg (envelope_nonneg n),abs_of_nonneg (sq_nonneg (n:ℝ))]
    using cap n hn

end
end MixedJoin
