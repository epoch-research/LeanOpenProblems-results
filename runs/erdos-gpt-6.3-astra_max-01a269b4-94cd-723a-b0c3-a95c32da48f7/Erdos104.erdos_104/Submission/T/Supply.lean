import Submission.T.Base

noncomputable section
namespace Erdos104.T
open Erdos104 D A M W Filter Topology
variable {s : Stream}

namespace SupplyAux
open Finset

/-- A nonnegative cost may depend on a choice of potential. -/
abbrev Cost := ℕ → (Pair → ℝ) → Pair → ℝ

def Small (s : Stream) (r : Cost) : Prop := ∀ δ : ℝ, 0 < δ → ∃ L : ℝ, 0 < L ∧
  ∀ᶠ i in s.U, ∃ b : Pair → ℝ, (∀ p ∈ (s i).P, |b p| ≤ L) ∧ (s i).avg (r i b) ≤ δ

/-- Charge a single cost at precision ε, spending at most δ even on bad indices. -/
lemma toll (r : Cost) (hr : ∀ i b p, 0 ≤ r i b p) (hs : Small s r)
    (ε δ : ℝ) (he : 0 < ε) (hd : 0 < δ) :
    ∃ D : Pay, (∀ i p, 0 ≤ D i p) ∧ (∀ i, (s i).avg (D i) ≤ δ) ∧
      ∃ L : ℝ, 0 < L ∧ ∀ᶠ i in s.U, ∃ b : Pair → ℝ, ∀ p ∈ (s i).P,
        |b p| ≤ L ∧ r i b p ≤ ε * D i p := by
  obtain ⟨L,hL,ht⟩ := hs (δ * ε) (mul_pos hd he)
  let good (i : ℕ) := ∃ b : Pair → ℝ, (∀ p ∈ (s i).P, |b p| ≤ L) ∧
    (s i).avg (r i b) ≤ δ * ε
  have aux (i : ℕ) : ∃ d : Pair → ℝ, (∀ p, 0 ≤ d p) ∧ (s i).avg d ≤ δ ∧
      (good i → ∃ b : Pair → ℝ, ∀ p ∈ (s i).P, |b p| ≤ L ∧ r i b p ≤ ε * d p) := by
    by_cases hi : good i
    · obtain ⟨b,hb,ha⟩ := hi
      refine ⟨fun p => r i b p / ε, fun p => div_nonneg (hr i b p) he.le, ?_,
        fun _ => ⟨b, fun p hp => ⟨hb p hp, (div_le_iff₀' he).mp le_rfl⟩⟩⟩
      rw [Clock.avg, ← sum_div, div_right_comm]
      exact (div_le_iff₀ he).mpr ha
    · exact ⟨fun _ => 0, fun _ => le_rfl, by simpa [Clock.avg] using hd.le,
        fun h => (hi h).elim⟩
  choose D hD ha hb using aux
  exact ⟨D,hD,ha,L,hL,ht.mono fun i hi => hb i hi⟩

/-- Enumerate all cost/precision pairs, giving pair number k a geometric allowance.
At time i we only need to include the first i+1 charges. -/
lemma bundle {α : Type} [Countable α] [Nonempty α] (h : Limited s) (r : α → Cost)
    (hr : ∀ a i b p, 0 ≤ r a i b p) (hs : ∀ a, Small s (r a)) :
    ∃ C : Pay, Budget s C ∧ ∀ a, ∀ ε : ℝ, 0 < ε → ∃ L : ℝ, 0 < L ∧
      ∀ᶠ i in s.U, ∃ b : Pair → ℝ, ∀ p ∈ (s i).P, |b p| ≤ L ∧ r a i b p ≤ ε * C i p := by
  obtain ⟨e,he⟩ := exists_surjective_nat (α × ℕ)
  choose D hD ha L hL ht using fun k => toll _ (hr (e k).1) (hs (e k).1)
    (1 / ((e k).2 + 1 : ℝ)) ((1 / 2) ^ k) (by positivity) (by positivity)
  let C : Pay := fun i p => 1 + ∑ k ∈ range (i+1), D k i p
  refine ⟨C, ?_, ?_⟩
  · obtain ⟨B,hB,hcard⟩ := h
    refine ⟨B+2, by linarith, ?_⟩
    filter_upwards [hcard] with i hi
    refine ⟨?_, fun p _ => le_add_of_nonneg_right (sum_nonneg fun k _ => hD k i p)⟩
    unfold C Clock.avg
    rw [sum_add_distrib, add_div, sum_const, nsmul_eq_mul, mul_one, sum_comm, sum_div]
    refine add_le_add ((div_le_iff₀ (s i).pos).mpr hi) (le_trans ?_ (sum_geometric_two_le (i+1)))
    exact sum_le_sum fun k _ => ha k i
  · intro a ε hε
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt hε
    obtain ⟨k,hk⟩ := he (a,n)
    refine ⟨L k,hL k,?_⟩
    have hk' := ht k
    rw [hk] at hk'
    filter_upwards [hk', (eventually_ge_atTop k).filter_mono s.Utop] with i hi hik
    obtain ⟨b,hb⟩ := hi
    refine ⟨b, fun p hp => ⟨(hb p hp).1, (hb p hp).2.trans ?_⟩⟩
    have hle : D k i p ≤ C i p := by
      refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
      exact single_le_sum (f := fun j => D j i p) (fun j _ => hD j i p)
        (mem_range.mpr (Nat.lt_succ_of_le hik))
    exact mul_le_mul hn.le hle (hD k i p) hε.le

end SupplyAux

open SupplyAux

theorem supply {ι κ : Type} [Countable ι] [Countable κ] {g : ι → Pay} {f : κ → Pay} (h : Limited s)
    (hc : ∀ j, Cheap s (g j)) (hs : ∀ j, Tendsto (fun i => (s i).avg fun p => |f j i p|) s.U (𝓝 0)) :
    ∃ C : Pay, Budget s C ∧ (∀ j, Capped s C (g j)) ∧
      (∀ j, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in s.U, ∀ p ∈ (s i).P, |f j i p| ≤ ε*C i p) := by
  -- The dummy zero cost allows both index types to be empty.
  let r : Option (ι ⊕ κ) → Cost
    | none => fun _ _ _ => 0
    | some (.inl j) => fun i b p => max (g j i p - (b p - b ((s i).step p))) 0
    | some (.inr j) => fun i _ p => |f j i p|
  have hr : ∀ a i b p, 0 ≤ r a i b p := by
    rintro (_ | (j | j)) i b p
    · exact le_rfl
    · exact le_max_right _ _
    · exact abs_nonneg _
  have hsmall : ∀ a, Small s (r a) := by
    rintro (_ | (j | j)) δ hd
    · refine ⟨1,zero_lt_one,Eventually.of_forall fun i => ⟨fun _ => 0, by simp, ?_⟩⟩
      simpa [r, Clock.avg] using hd.le
    · exact hc j δ hd
    · refine ⟨1,zero_lt_one,?_⟩
      filter_upwards [(hs j).eventually_le_const hd] with i hi
      exact ⟨fun _ => 0, by simp, hi⟩
  obtain ⟨C,hC,hpay⟩ := bundle h r hr hsmall
  refine ⟨C,hC,?_,?_⟩
  · intro j ε he
    obtain ⟨L,hL,ht⟩ := hpay (some (.inl j)) ε he
    refine ⟨L,hL,?_⟩
    filter_upwards [ht] with i hi
    obtain ⟨b,hb⟩ := hi
    refine ⟨b,fun p hp => ⟨(hb p hp).1, ?_⟩⟩
    exact sub_le_iff_le_add'.mp ((le_max_left _ _).trans (hb p hp).2)
  · intro j ε he
    obtain ⟨_,_,ht⟩ := hpay (some (.inr j)) ε he
    filter_upwards [ht] with i hi
    obtain ⟨b,hb⟩ := hi
    exact fun p hp => (hb p hp).2

end Erdos104.T
