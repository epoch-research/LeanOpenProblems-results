import Submission.Trident.ReserveB

/-!
# Trident reserve selection: finite interface for §2 A and B

`reserveA_ready` and `reserveB_ready` select red labels and a common blue pool from the
weighted tail and the above-capacity pair count, respectively. `reserve_of_excess` splits
at a fixed cutoff depending only on density, degree scale, and label budget and returns one
of the two reserves. No hypothesis about forbidden subgraphs enters the selection.
-/

namespace Trident.Reserve
open SimpleGraph Finset

variable {V : Type*} [Fintype V]

open Classical in
/-- The elementary averaging bound for a fresh center. `F` is a forbidden set of line labels;
no bipartition or bound on the codegree of individual pairs is assumed. -/
theorem exists_fresh_trace (G : SimpleGraph V) (x : V) (T F : Finset V) (B D t : ℕ)
    (hdeg : G.degree x ≤ D) (hpool : ∀ u ∈ T, B ≤ w G x u)
    (hslack : t*D < (B-F.card)*T.card) :
    ∃ l ∈ G.neighborFinset x, l ∉ F ∧ t < (T.filter (G.Adj l)).card := by
  classical
  by_contra h
  let N := G.neighborFinset x
  let trace := fun l => (T.filter (G.Adj l)).card
  have hsmall (l : V) (hl : l ∈ N \ F) : trace l ≤ t :=
    le_of_not_gt fun hh => h ⟨l, (mem_sdiff.mp hl).1, (mem_sdiff.mp hl).2, hh⟩
  have hleft : ∑ l ∈ N ∩ F, trace l ≤ F.card*T.card := by
    apply (sum_le_card_nsmul _ _ _ fun _ _ => card_filter_le T _).trans
    exact Nat.mul_le_mul_right _ (card_le_card inter_subset_right)
  have hright : ∑ l ∈ N \ F, trace l ≤ t*D := by
    apply (sum_le_card_nsmul _ _ t hsmall).trans
    rw [nsmul_eq_mul, mul_comm]
    exact Nat.mul_le_mul_left t ((card_le_card sdiff_subset).trans hdeg)
  have hcnt : B*T.card ≤ F.card*T.card + t*D := by
    calc
      _ ≤ ∑ u ∈ T, w G x u := by simpa [mul_comm] using sum_le_sum hpool
      _ = ∑ l ∈ N, trace l := sum_w_eq_sum_trace G x T
      _ = _ := (sum_inter_add_sum_sdiff N F trace).symm
      _ ≤ _ := Nat.add_le_add hleft hright
  rw [Nat.sub_mul] at hslack
  omega

open Classical in
/-- With the slack supplied by `reserveA_ready`, up to `M` point exclusions *and* `M` line
exclusions still leave a fresh center with more than `M` eligible neighbors. -/
theorem MasterReserve.fresh_trace {G : SimpleGraph V} {r B P K D M : ℕ} {x : V}
    {f : Fin r ↪ V} {U : Finset V} (h : MasterReserve G B P K D x f U)
    (hdeg : ∀ v, G.degree v ≤ D) (hs : M*D < (B-M)*(U.card-M))
    (i : Fin r) (A F : Finset V) (hA : A.card ≤ M) (hF : F.card ≤ M) :
    ∃ l ∈ G.neighborFinset (f i), l ∉ F ∧ M < ((U \ A).filter (G.Adj l)).card := by
  classical
  apply exists_fresh_trace G (f i) (U \ A) F B D M (hdeg _) (fun u hu => (h.cross i u (mem_sdiff.mp hu).1).2)
  exact hs.trans_le (Nat.mul_le_mul (Nat.sub_le_sub_left hF B)
    ((Nat.sub_le_sub_left hA U.card).trans (le_card_sdiff A U)))

/-- The bounded part contributes at most `B` times the number of ordered above-capacity pairs. -/
theorem excess_le_split (G : SimpleGraph V) (k B : ℕ) :
    excess k G ≤ tailMass G B + B * (heavyPairs G (k+1) univ).card := by
  classical
  rw [excess, tailMass_eq_sum, card_heavyPairs_eq_sum]
  simp only [mul_sum, ← sum_add_distrib]
  apply sum_le_sum; intro x _; apply sum_le_sum; intro y _
  by_cases hxy : x = y
  · simp [hxy]
  · by_cases hb : B ≤ w G x y <;> by_cases hk : k+1 ≤ w G x y <;> simp [hxy,hb,hk] <;> omega

/-- The two alternatives, expressed just in counts. -/
theorem tail_or_many (G : SimpleGraph V) (k B P : ℕ)
    (he : Fintype.card V^2 ≤ P * excess k G) :
    Fintype.card V^2 ≤ (2*P) * tailMass G B ∨
    Fintype.card V^2 ≤ (2*P*B) * (heavyPairs G (k+1) univ).card := by
  have hh := he.trans (Nat.mul_le_mul_left P (excess_le_split G k B))
  by_contra! h
  nlinarith only [hh, h.1, h.2]

/-- Fixed weighted-tail cutoff to use when starting with `n² ≤ P Eₖ` and a budget `M`. -/
def excessCutoff (k r P K M : ℕ) : ℕ := max (k+1) (thresholdA r (2*P) K M)

/-- Sufficient order in the finite dichotomy (independent of the host). -/
def excessOrder (k r P K M : ℕ) : ℕ :=
  max (readyOrderA r (2*P) K M) (readyOrderB r (2*P*excessCutoff k r P K M) K M)

open Classical in
/-- Starting directly with positive normalized excess, select either the master reserve at
a sufficiently large *fixed* `B` (A) or the clean linear reserve at precisely `k+1` (B).
For the explicit trident one can set `k=25`, `r=29`; `M` is any fixed further label budget. -/
theorem reserve_of_excess (G : SimpleGraph V) (k r P K D M : ℕ) (hP : 0 < P) (hK : 0 < K)
    (hdeg : ∀ v, G.degree v ≤ D) (hcap : D^2 ≤ K^2 * Fintype.card V)
    (hn : excessOrder k r P K M ≤ Fintype.card V) (he : Fintype.card V^2 ≤ P * excess k G) :
    let B := excessCutoff k r P K M
    let Q := 2*P*B
    (∃ (x : V) (f : Fin r ↪ V) (U : Finset V), MasterReserve G B (2*P) K D x f U ∧
      2*M < U.card ∧ M*D < (B-M)*(U.card-M)) ∨
    (∃ (f : Fin r ↪ V) (U : Finset V), CleanReserve G (k+1) (codegB r Q K) f U ∧
      Fintype.card V ≤ factorB r Q * U.card ∧ M*(D+1) < U.card) := by
  classical
  let B := excessCutoff k r P K M
  obtain ha | hb := tail_or_many G k B P he
  · exact Or.inl (reserveA_ready G r B (2*P) K D M (by positivity) hdeg hcap
      ((le_max_left ..).trans hn) (le_max_right ..) ha)
  · have hB : 0 < B := (Nat.succ_pos k).trans_le (le_max_left ..)
    exact Or.inr (reserveB_ready G r (k+1) (2*P*B) K D M (by positivity) hK hdeg hcap
      ((le_max_right ..).trans hn) hb)

end Trident.Reserve
