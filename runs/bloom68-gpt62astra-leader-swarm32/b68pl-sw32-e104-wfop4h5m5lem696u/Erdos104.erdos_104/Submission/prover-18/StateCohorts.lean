import Submission.CompressedNet

/-!
# Dyadic state cohorts for a finite complex sample

A point outside the sparse pivot sample has a positive distance to the sample. We
bin this distance (not the distance to a thinned net) in dyadic levels and assign
a pivot of the net at its level. Each resulting state has a cover by a bounded
number of balls whose centers belong to the state itself.
-/

noncomputable section

namespace Erdos104.StateCohorts
open Finset Metric CompressedNet

/-- The points assigned to one pivot at one level. The order of the tests is that
of the single-state capacity hypothesis in `RunChunks.exists_partition`. -/
def cohort (U : Finset ℂ) (level : ℂ → ℕ) (pivot : ℂ → ℂ) (j : ℕ) (p : ℂ) : Finset ℂ :=
  U.filter fun x => pivot x = p ∧ level x = j

@[simp] theorem mem_cohort {U : Finset ℂ} {level : ℂ → ℕ} {pivot : ℂ → ℂ} {j : ℕ} {p x : ℂ} :
    x ∈ cohort U level pivot j p ↔ x ∈ U ∧ pivot x = p ∧ level x = j := mem_filter

/-- Net and point assignment, before choosing the within-state ball centers. -/
structure Assignment (C S : Finset ℂ) (b : ℝ) (k : ℕ) where
  d : ℂ → ℝ
  r : ℝ
  m : ℕ
  N : ℕ → Finset ℂ
  level : ℂ → ℕ
  pivot : ℂ → ℂ
  hSC : S ⊆ C
  hS : S.Nonempty
  hr : 0 < r
  d_eq : ∀ x, d x = infDist x (S : Set ℂ)
  d_pos : ∀ x ∈ C \ S, 0 < d x
  sparse : ∀ x ∈ C \ S, (fiber C x (d x / 3)).card < k
  net_subset : ∀ j, N j ⊆ S
  nested : Antitone N
  net_cover : ∀ j, ∀ s ∈ S, ∃ q ∈ N j, dist s q ≤ 2 * scale r j
  net_sep : ∀ j p, p ∈ N j → ∀ q ∈ N j, p ≠ q → scale r j < dist p q
  level_lt : ∀ x ∈ C \ S, level x < m
  lower : ∀ x ∈ C \ S, b * scale r (level x) ≤ d x
  upper : ∀ x ∈ C \ S, d x < 2 * b * scale r (level x)
  active : ∀ x ∈ C \ S, pivot x ∈ N (level x)
  near : ∀ x ∈ C \ S, dist x (pivot x) ≤ 3 * b * scale r (level x)

/-- Full state data. `ball_card` bounds the *whole* unsampled population in the
ball, not just the members of the given state. All state bounds are valid even
at unoccupied levels, without requiring `p ∈ S` or `j < m`. -/
structure Data (C S : Finset ℂ) (b : ℝ) (k A : ℕ) extends Assignment C S b k where
  Q : ℕ → ℂ → Finset ℂ
  Q_subset : ∀ j p, Q j p ⊆ cohort (C \ S) level pivot j p
  Q_cover : ∀ j p, ∀ x ∈ cohort (C \ S) level pivot j p, ∃ q ∈ Q j p, dist x q ≤ scale r j
  Q_sep : ∀ j p, ∀ q ∈ Q j p, ∀ z ∈ Q j p, q ≠ z → scale r j < dist q z
  Q_card : ∀ j p, (Q j p).card ≤ A
  ball_card : ∀ j p, ∀ q ∈ Q j p, (fiber (C \ S) q (scale r j)).card < k
  cap : ∀ p j, ((C \ S).filter fun x => pivot x = p ∧ level x = j).card ≤ A * k

/-- A common origin for all level indices. The empty unsampled set needs no levels. -/
private theorem dyadic_levels (U : Finset ℂ) (d : ℂ → ℝ) {b : ℝ} (hb : 0 < b)
    (hd : ∀ x ∈ U, 0 < d x) :
    ∃ r > 0, ∃ (m : ℕ) (level : ℂ → ℕ), (∀ x ∈ U, level x < m) ∧
      ∀ x ∈ U, b * scale r (level x) ≤ d x ∧ d x < 2 * b * scale r (level x) := by
  classical
  by_cases hU : U.Nonempty
  · obtain ⟨a, ha, hmin⟩ := U.exists_min_image d hU
    let r := d a / b
    have hr : 0 < r := div_pos (hd a ha) hb
    have hbr : b * r = d a := mul_div_cancel₀ _ hb.ne'
    have hbrpos : 0 < b * r := mul_pos hb hr
    have bins (x : ℂ) (hx : x ∈ U) : ∃ j : ℕ, b * scale r j ≤ d x ∧ d x < 2 * b * scale r j := by
      have h₁ : 1 ≤ d x / (b * r) := (le_div_iff₀ hbrpos).mpr (by simpa [hbr] using hmin x hx)
      obtain ⟨j, hlo, hhi⟩ := exists_nat_pow_near h₁ (by norm_num : (1 : ℝ) < 2)
      rw [pow_succ] at hhi
      exact ⟨j, by simpa only [scale, mul_comm, mul_left_comm, mul_assoc] using (le_div_iff₀ hbrpos).mp hlo,
        by simpa only [scale, mul_comm, mul_left_comm, mul_assoc] using (div_lt_iff₀ hbrpos).mp hhi⟩
    choose! level hlo hhi using bins
    exact ⟨r, hr, U.sup level + 1, level, fun _ hx => Nat.lt_succ_of_le (Finset.le_sup hx),
      fun x hx => ⟨hlo x hx, hhi x hx⟩⟩
  · obtain rfl := not_nonempty_iff_eq_empty.mp hU
    exact ⟨1, zero_lt_one, 0, fun _ => 0, by simp, by simp⟩

/-- Construct the dyadic assignment from the nearest-witness certificate returned
by `CompressedNet.sparse_pivots`. Its level radius is controlled by the true
nearest-sample distance at every unsampled point. -/
theorem assignment_of_sparse (C S : Finset ℂ) {b : ℝ} {k : ℕ} (hb : 10 ≤ b)
    (hSC : S ⊆ C) (hS : S.Nonempty)
    (hsparse : ∀ x ∈ C, x ∉ S → ∃ p ∈ S, (∀ s ∈ S, dist x p ≤ dist x s) ∧
      (fiber C x (dist x p / 3)).card < k) : Nonempty (Assignment C S b k) := by
  classical
  let U := C \ S
  let d (x : ℂ) := infDist x (S : Set ℂ)
  have dpos (x : ℂ) (hx : x ∈ U) : 0 < d x :=
    (S.finite_toSet.isClosed.notMem_iff_infDist_pos hS.to_set).mp (mem_sdiff.mp hx).2
  have sparse (x : ℂ) (hx : x ∈ U) : (fiber C x (d x / 3)).card < k := by
    obtain ⟨s, hs, hmin, hsmall⟩ := hsparse x (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2
    have he : d x = dist x s := le_antisymm (infDist_le_dist_of_mem hs)
      ((le_infDist hS.to_set).mpr fun y hy => hmin y hy)
    rwa [he]
  obtain ⟨r, hr, m, level, hlevel, hband⟩ := dyadic_levels U d (by linarith : 0 < b) dpos
  obtain ⟨N, hN₀, nested, hcov, hsep⟩ := dyadic_net S r hr
  have rep (x : ℂ) (hx : x ∈ U) : ∃ p ∈ N (level x), dist x p ≤ 3 * b * scale r (level x) := by
    obtain ⟨s, hs, hds⟩ := S.finite_toSet.isCompact.exists_infDist_eq_dist hS.to_set x
    obtain ⟨p, hp, hd⟩ := hcov (level x) s hs
    change d x = dist x s at hds
    change dist s p ≤ 2 * scale r (level x) at hd
    have h₂ := mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ b) (scale_pos hr (level x)).le
    exact ⟨p, hp, by linarith only [dist_triangle x s p, hds, (hband x hx).2, hd, h₂]⟩
  choose! pivot active near using rep
  exact ⟨{ d := d, r := r, m := m, N := N, level := level, pivot := pivot,
           hSC := hSC, hS := hS, hr := hr, d_eq := fun _ => rfl, d_pos := dpos, sparse := sparse,
           net_subset := fun j => (nested (Nat.zero_le j)).trans hN₀, nested := nested,
           net_cover := hcov, net_sep := hsep, level_lt := hlevel, lower := fun x hx => (hband x hx).1,
           upper := fun x hx => (hband x hx).2, active := active, near := near }⟩

/-- A separate net inside each state: its centers lie in that state, hence inherit
both the bound on distance to its pivot and the sparse-ball estimate. -/
theorem data_of_assignment {C S : Finset ℂ} {b : ℝ} {k A : ℕ} (V : Assignment C S b k)
    (hb : 10 ≤ b) (pack : Packs ℂ (3 * b) A) : Nonempty (Data C S b k A) := by
  classical
  let U := C \ S
  let T := cohort U V.level V.pivot
  choose Q hsub hcov hsep using fun (j : ℕ) (p : ℂ) =>
    net (T j p) (t := scale V.r j) (scale_pos V.hr j).le
  have num (j : ℕ) (p : ℂ) : (Q j p).card ≤ A := by
    refine pack p _ (scale_pos V.hr j) _ (fun q hq => ?_) (hsep j p)
    obtain ⟨hqU, hqp, hqj⟩ := mem_cohort.mp (hsub j p hq)
    simpa only [hqp, hqj] using V.near q hqU
  have ball (j : ℕ) (p q : ℂ) (hq : q ∈ Q j p) : (fiber U q (scale V.r j)).card < k := by
    obtain ⟨hqU, _, hqj⟩ := mem_cohort.mp (hsub j p hq)
    have hlo : b * scale V.r j ≤ V.d q := by simpa only [hqj] using V.lower q hqU
    have h₃ := (mul_le_mul_of_nonneg_right (by linarith : (3 : ℝ) ≤ b) (scale_pos V.hr j).le).trans hlo
    refine (card_le_card ?_).trans_lt (V.sparse q hqU)
    intro x hx
    obtain ⟨hxU, hd⟩ := mem_fiber.mp hx
    exact mem_fiber.mpr ⟨(mem_sdiff.mp hxU).1, by linarith only [hd, h₃]⟩
  have cap (p : ℂ) (j : ℕ) : (T j p).card ≤ A * k := by
    let F := fun q => fiber U q (scale V.r j)
    have cover : T j p ⊆ (Q j p).biUnion F := by
      intro x hx
      obtain ⟨q, hq, hd⟩ := hcov j p x hx
      exact mem_biUnion.mpr ⟨q, hq, mem_fiber.mpr ⟨(mem_cohort.mp hx).1, by rwa [dist_comm]⟩⟩
    calc (T j p).card ≤ ((Q j p).biUnion F).card := card_le_card cover
         _ ≤ ∑ q ∈ Q j p, (F q).card := card_biUnion_le
         _ ≤ ∑ _ ∈ Q j p, k := sum_le_sum fun q hq => (ball j p q hq).le
         _ = (Q j p).card * k := by simp
         _ ≤ A * k := Nat.mul_le_mul_right k (num j p)
  exact ⟨{ toAssignment := V, Q := Q, Q_subset := hsub, Q_cover := hcov, Q_sep := hsep,
           Q_card := num, ball_card := ball, cap := cap }⟩

/-- Build all state data keeping the given sparse sample `S` and packing constant `A`.
The unsampled set `C \ S` is allowed to be empty. -/
theorem data_of_sparse (C S : Finset ℂ) {b : ℝ} {k A : ℕ} (hb : 10 ≤ b)
    (hSC : S ⊆ C) (hS : S.Nonempty)
    (hsparse : ∀ x ∈ C, x ∉ S → ∃ p ∈ S, (∀ s ∈ S, dist x p ≤ dist x s) ∧
      (fiber C x (dist x p / 3)).card < k) (pack : Packs ℂ (3 * b) A) :
    Nonempty (Data C S b k A) := by
  obtain ⟨V⟩ := assignment_of_sparse C S hb hSC hS hsparse
  exact data_of_assignment V hb pack

/-- Choose sparse pivots and build their dyadic assignment and bounded state covers. -/
theorem exists_data (C : Finset ℂ) {b : ℝ} {k A : ℕ} (hb : 10 ≤ b) (hk : 0 < k)
    (hkC : k ≤ C.card) (pack : Packs ℂ (3 * b) A) :
    ∃ S : Finset ℂ, k * S.card ≤ C.card ∧ Nonempty (Data C S b k A) := by
  obtain ⟨S, hSC, hcard, hS, hsparse⟩ := sparse_pivots C hk hkC
  exact ⟨S, hcard, data_of_sparse C S hb hSC hS hsparse pack⟩

/-- In particular, the packing constant can be chosen *before* the sample and `k`. -/
theorem exists_uniform_data (b : ℝ) (hb : 10 ≤ b) :
    ∃ A : ℕ, Packs ℂ (3 * b) A ∧ ∀ (C : Finset ℂ) (k : ℕ), 0 < k → k ≤ C.card →
      ∃ S : Finset ℂ, k * S.card ≤ C.card ∧ Nonempty (Data C S b k A) := by
  obtain ⟨A, pack⟩ := complex_packing (3 * b)
  exact ⟨A, pack, fun C _ hk hkC => exists_data C hb hk hkC pack⟩

namespace Data
variable {C S : Finset ℂ} {b : ℝ} {k A : ℕ} (D : Data C S b k A)

/-- The chosen distance admits a nearest-point witness, at arbitrary queries. -/
theorem nearest (x : ℂ) : ∃ s ∈ S, D.d x = dist x s := by
  rw [D.d_eq]
  exact S.finite_toSet.isCompact.exists_infDist_eq_dist D.hS.to_set x

theorem d_le_dist (x s : ℂ) (hs : s ∈ S) : D.d x ≤ dist x s := by
  rw [D.d_eq]
  exact infDist_le_dist_of_mem hs

theorem pivot_mem (x : ℂ) (hx : x ∈ C \ S) : D.pivot x ∈ S :=
  D.net_subset (D.level x) (D.active x hx)

theorem d_le_pivot (x : ℂ) (hx : x ∈ C \ S) : D.d x ≤ dist x (D.pivot x) :=
  D.d_le_dist x _ (D.pivot_mem x hx)

/-- The inclusive band on the sample distance needed for ball ply. -/
theorem sample_band (x : ℂ) (hx : x ∈ C \ S) : infDist x (S : Set ℂ) ∈
    Set.Icc (b * scale D.r (D.level x)) (3 * b * scale D.r (D.level x)) := by
  rw [← D.d_eq]
  exact ⟨D.lower x hx, (D.d_le_pivot x hx).trans (D.near x hx)⟩

/-- All small-ball centers, recorded by the center point itself. No multiplicities
are lost: a center cannot belong to two different states. -/
def centers : Finset ℂ := (C \ S).filter fun q => q ∈ D.Q (D.level q) (D.pivot q)

@[simp] theorem mem_centers {q : ℂ} : q ∈ D.centers ↔ q ∈ C \ S ∧ q ∈ D.Q (D.level q) (D.pivot q) :=
  mem_filter

theorem centers_subset : D.centers ⊆ C \ S := filter_subset _ _

theorem mem_centers_of_mem_Q {j : ℕ} {p q : ℂ} (hq : q ∈ D.Q j p) : q ∈ D.centers := by
  obtain ⟨hqU, hqp, hqj⟩ := mem_cohort.mp (D.Q_subset j p hq)
  exact (D.mem_centers).mpr ⟨hqU, by simpa only [hqp, hqj] using hq⟩

/-- The fiber of the global set of centers over a state is exactly `Q j p`. -/
theorem centers_filter (j : ℕ) (p : ℂ) : (D.centers.filter fun q => D.level q = j ∧ D.pivot q = p) = D.Q j p := by
  ext q
  constructor
  · intro hx
    obtain ⟨hq, hj, hp⟩ := mem_filter.mp hx
    simpa only [hj, hp] using (D.mem_centers.mp hq).2
  · intro hq
    obtain ⟨_, hp, hj⟩ := mem_cohort.mp (D.Q_subset j p hq)
    exact mem_filter.mpr ⟨D.mem_centers_of_mem_Q hq, hj, hp⟩

/-- Any subcollection of centers (for example, just those at crowded states)
satisfies the center multiplicity cap for `IsolatedPly.crowded_ball_ply`. -/
theorem center_cap {V : Finset ℂ} (hV : V ⊆ D.centers) (j : ℕ) (p : ℂ) :
    (V.filter fun q => D.level q = j ∧ D.pivot q = p).card ≤ A := by
  refine (card_le_card (filter_subset_filter _ hV)).trans ?_
  rw [D.centers_filter]
  exact D.Q_card j p

end Data
end Erdos104.StateCohorts
