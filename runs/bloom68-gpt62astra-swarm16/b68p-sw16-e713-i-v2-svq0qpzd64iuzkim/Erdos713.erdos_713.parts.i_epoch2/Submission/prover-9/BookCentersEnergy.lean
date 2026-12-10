import Submission.BookStabDefs

/-!
# Energy of compatible length-two walks

All sums are ordered and count backtracks. The exceptional-endpoint cover
bounds *every* failure of common-neighbor containment, even if the codegree
is smaller than the capacity. No adjacent-codegree bound is needed here.
-/

open Finset Fintype SimpleGraph
open scoped Classical
noncomputable section
namespace MarkStab.CenterProof

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- On a walk `x-y-u` the capacity is taken on the dart from `y` to `x`. -/
def Compatible (L : ℕ) (y x u : V) : Prop :=
  u ≠ x ∧ Book713.common G x u ⊆ pocket G L y x

private def nonbackMiss (L : ℕ) (y x : V) : Finset V :=
  (G.neighborFinset y).filter fun u ↦ u ≠ x ∧ ¬ Book713.common G x u ⊆ pocket G L y x

private theorem light_witness {L : ℕ} {y x u : V} (hu : u ∈ nonbackMiss G L y x) :
    ∃ w, Book713.Page G x y w u ∧ Book713.codeg G y w < L := by
  classical
  obtain ⟨hyu, hux, hnot⟩ := mem_filter.mp hu
  obtain ⟨w, hw, hout⟩ := Finset.not_subset.mp hnot
  change w ∉ insert y (Book713.fatPartners G L y x) at hout
  have hwy : w ≠ y := fun h ↦ hout (mem_insert.mpr (.inl h))
  obtain ⟨hxw, huw⟩ := (Book713.mem_common G).mp hw
  refine ⟨w, ⟨hwy, hux, hxw, huw.symm, ((G.mem_neighborFinset y u).mp hyu).symm⟩, ?_⟩
  exact lt_of_not_ge fun h ↦ hout (mem_insert_of_mem ((Book713.mem_fatPartners G).mpr ⟨hxw, hwy, h⟩))

private theorem nonbackMiss_card_le {t L : ℕ} {y x : V} (hbook : Book713.IsBookFree G t)
    (hyx : G.Adj y x) : (nonbackMiss G L y x).card ≤ 2*(t-1)*L := by
  classical
  rcases (nonbackMiss G L y x).eq_empty_or_nonempty with h | ⟨u₀, hu₀⟩
  · simp [h]
  obtain ⟨w₀, _, h₀⟩ := light_witness G hu₀
  have hL : 0 < L := (Nat.zero_le _).trans_lt h₀
  obtain ⟨B, hB, hhit⟩ := Book713.exists_path_cover G hbook hyx.symm
  let A (w : V) : Finset V :=
    if Book713.codeg G y w < L then insert w (Book713.common G y w) else {w}
  have hwA (w : V) : w ∈ A w := by by_cases h : Book713.codeg G y w < L <;> simp [A, h]
  have hA (w : V) : (A w).card ≤ L := by
    by_cases h : Book713.codeg G y w < L
    · simp only [A, if_pos h]
      exact (card_insert_le w (Book713.common G y w)).trans h
    · simp only [A, if_neg h, card_singleton]; omega
  have hsub : nonbackMiss G L y x ⊆ B.biUnion A := by
    intro u hu
    obtain ⟨w, hp, hlt⟩ := light_witness G hu
    rcases hhit w u hp with hw | huB
    · refine mem_biUnion.mpr ⟨w, hw, ?_⟩
      simp only [A, if_pos hlt]
      exact mem_insert_of_mem ((Book713.mem_common G).mpr ⟨hp.2.2.2.2.symm, hp.2.2.2.1⟩)
    · exact mem_biUnion.mpr ⟨u, huB, hwA u⟩
  calc
    _ ≤ (B.biUnion A).card := card_le_card hsub
    _ ≤ ∑ w ∈ B, (A w).card := card_biUnion_le
    _ ≤ ∑ _w ∈ B, L := sum_le_sum fun w _ ↦ hA w
    _ = B.card * L := by simp
    _ ≤ 2*(t-1)*L := Nat.mul_le_mul_right L hB

/-- Local exceptional endpoints, including the single possible backtrack. -/
theorem incompatible_card_le {t L : ℕ} {y x : V} (hbook : Book713.IsBookFree G t)
    (hyx : G.Adj y x) :
    ((G.neighborFinset y).filter fun u ↦ ¬ Compatible G L y x u).card ≤ 2*(t-1)*L+1 := by
  classical
  have hsub : (G.neighborFinset y).filter (fun u ↦ ¬ Compatible G L y x u) ⊆
      insert x (nonbackMiss G L y x) := by
    intro u hu
    obtain ⟨hyu, hbad⟩ := mem_filter.mp hu
    by_cases h : u = x
    · exact mem_insert.mpr (.inl h)
    · exact mem_insert_of_mem (mem_filter.mpr ⟨hyu, h, fun hs ↦ hbad ⟨h, hs⟩⟩)
  exact (card_le_card hsub).trans ((card_insert_le ..).trans
    (Nat.add_le_add_right (nonbackMiss_card_le G hbook hyx) 1))

/-- Sum over the two neighbors *independently*, keeping the center first. -/
def walkSum (f : V → V → V → ℝ) : ℝ :=
  ∑ y, ∑ x ∈ G.neighborFinset y, ∑ u ∈ G.neighborFinset y, f y x u

theorem walkSum_mono {f g : V → V → V → ℝ}
    (h : ∀ y x u, G.Adj y x → G.Adj y u → f y x u ≤ g y x u) :
    walkSum G f ≤ walkSum G g :=
  sum_le_sum fun y _ ↦ sum_le_sum fun x hx ↦ sum_le_sum fun u hu ↦
    h y x u ((G.mem_neighborFinset y x).mp hx) ((G.mem_neighborFinset y u).mp hu)

def miss (L : ℕ) (y x u : V) : ℝ := if Compatible G L y x u then 0 else 1

theorem miss_nonneg (L : ℕ) (y x u : V) : 0 ≤ miss G L y x u := by
  unfold miss; split_ifs <;> norm_num

private theorem miss_sum_eq (L : ℕ) (y x : V) :
    (∑ u ∈ G.neighborFinset y, miss G L y x u) =
    (((G.neighborFinset y).filter fun u ↦ ¬ Compatible G L y x u).card : ℝ) := by
  rw [Finset.card_filter]
  push_cast
  apply Finset.sum_congr rfl
  intro u _
  by_cases h : Compatible G L y x u <;> simp [miss, h]

/-- Incompatible walks have total count at most the small term in `hparam`. -/
theorem miss_le {t L : ℕ} {e : ℝ} (hbook : Book713.IsBookFree G t)
    (hparam : 8*((t:ℝ)+1)*((L:ℝ)+1)*S G ≤ e*(nR V)^2) :
    walkSum G (miss G L) ≤ e*(nR V)^2 := by
  classical
  have hK : 2*(t-1)*L+1 ≤ 8*(t+1)*(L+1) := calc
    _ ≤ 2*(t+1)*L+1 := by gcongr; omega
    _ ≤ _ := by nlinarith
  have hc := Book713.sum_directed_edges_le G _ fun y x h ↦ (incompatible_card_le G hbook h).trans hK
  simp only [walkSum, miss_sum_eq]
  apply le_trans _ hparam
  rw [show 8*((t:ℝ)+1)*((L:ℝ)+1)*S G = 2*G.edgeFinset.card*(8*((t:ℝ)+1)*((L:ℝ)+1)) by unfold S; ring]
  exact_mod_cast hc

theorem one_le_cap (L : ℕ) (y x : V) : 1 ≤ cap G L y x := by
  simp [cap, Book713.s]

theorem co_pos {y x u : V} (hyx : G.Adj y x) (hyu : G.Adj y u) : 0 < co G x u := by
  have hy : y ∈ Book713.common G x u := (Book713.mem_common G).mpr ⟨hyx.symm, hyu.symm⟩
  exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨y, hy⟩)

theorem co_le_cap {L : ℕ} {y x u : V} (h : Compatible G L y x u) : co G x u ≤ cap G L y x := by
  have hZ : (pocket G L y x).card ≤ Book713.s G L y x := by
    simpa only [pocket, Book713.s, Nat.add_comm 1] using card_insert_le y (Book713.fatPartners G L y x)
  exact Nat.cast_le.mpr ((card_le_card h.2).trans hZ)

/-- Reciprocal excess, truncated by *containment*, not just by the sign of the excess. -/
def gap (L : ℕ) (y x u : V) : ℝ :=
  if Compatible G L y x u then 1/co G x u - 1/cap G L y x else 0

theorem gap_nonneg {L : ℕ} {y x u : V} (hyx : G.Adj y x) (hyu : G.Adj y u) :
    0 ≤ gap G L y x u := by
  unfold gap
  split_ifs with h
  · exact sub_nonneg.mpr (one_div_le_one_div_of_le (co_pos G hyx hyu) (co_le_cap G h))
  · exact le_rfl

/-- Fubini by ordered endpoints: each pair with positive codegree contributes precisely one. -/
theorem walkSum_inv_co_le : walkSum G (fun _ x u ↦ 1/co G x u) ≤ (nR V)^2 := calc
  _ = ∑ x, ∑ y ∈ G.neighborFinset x, ∑ u ∈ G.neighborFinset y, 1/co G x u :=
    sum_comm' (by simp [adj_comm])
  _ = ∑ x, ∑ u, ∑ _y ∈ Book713.common G x u, 1/co G x u := by
    refine sum_congr rfl fun x _ ↦ ?_
    exact sum_comm' (by simp [adj_comm])
  _ ≤ ∑ _x : V, ∑ _u : V, (1:ℝ) := by
    refine sum_le_sum fun x _ ↦ sum_le_sum fun u _ ↦ ?_
    simp only [sum_const, nsmul_eq_mul, one_div]
    exact mul_inv_le_one
  _ = _ := by simp [nR, pow_two]

/-- The orientation in `W` matches the center as the first capacity argument. -/
theorem walkSum_inv_cap (L : ℕ) : walkSum G (fun y x _ ↦ 1/cap G L y x) = W G L := by
  simp only [walkSum, W, dartsum, sum_const, nsmul_eq_mul, card_neighborFinset_eq_degree,
    div_eq_mul_inv, one_mul, degR]

/-- Energy available to pay for too-small codegrees on compatible walks. -/
theorem energy_le {t L : ℕ} {e ε : ℝ} (hbook : Book713.IsBookFree G t)
    (hparam : 8*((t:ℝ)+1)*((L:ℝ)+1)*S G ≤ e*(nR V)^2)
    (hcostlow : (1-ε)*(nR V)^2 ≤ W G L) :
    walkSum G (gap G L) ≤ (e+ε)*(nR V)^2 := by
  have hp (y x u : V) : 1/cap G L y x + gap G L y x u ≤ 1/co G x u + miss G L y x u := by
    by_cases h : Compatible G L y x u
    · simp only [gap, miss, if_pos h]; ring_nf; rfl
    · simp only [gap, miss, if_neg h, add_zero]
      have hc : 1/cap G L y x ≤ 1 := (div_le_one (zero_lt_one.trans_le (one_le_cap G L y x))).mpr
        (one_le_cap G L y x)
      have hco : 0 ≤ 1/co G x u := by unfold co; positivity
      linarith only [hc, hco]
  have hs := walkSum_mono G (fun y x u _ _ ↦ hp y x u)
  simp only [walkSum, sum_add_distrib] at hs
  change walkSum G (fun y x _ ↦ 1/cap G L y x) + walkSum G (gap G L) ≤
      walkSum G (fun _ x u ↦ 1/co G x u) + walkSum G (miss G L) at hs
  rw [walkSum_inv_cap] at hs
  nlinarith only [hs, walkSum_inv_co_le G, miss_le G hbook hparam, hcostlow]

end MarkStab.CenterProof
