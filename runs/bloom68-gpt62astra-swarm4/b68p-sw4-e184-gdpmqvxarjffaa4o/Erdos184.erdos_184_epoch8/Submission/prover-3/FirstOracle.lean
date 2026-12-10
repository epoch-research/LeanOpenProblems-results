import Submission.PoolRoutes
import Submission.OuterNumbers

/-! Cut-dense cluster routes for the first boundary step. -/
namespace EG.FirstOracle
open Finset OuterNumbers

variable {V C : Type*}

/-- The pointwise small-path assertion. This is definitionally `EG.RouteMany.Oracle`;
it is stated here so that the cut argument is independent of the simultaneous router. -/
abbrev LocalPaths (G : SimpleGraph V) (X : Finset V) (K : C → Finset V) (len D0 h : ℕ) : Prop :=
  ∀ c, ∀ x ∈ K c, ∀ y ∈ K c, ∀ (Z : Finset V) (H : SimpleGraph V) [DecidableRel H.Adj],
    (∀ v ∈ X, degreeOn H X v ≤ D0) → Z.card + 2 * D0 < h →
    ∃ p : G.Walk x y, p.IsPath ∧ p.length ≤ len ∧
      (∀ v ∈ p.support, v ≠ x → v ≠ y → v ∈ K c ∧ v ∉ Z) ∧ Disjoint p.edgeSet H.edgeSet

variable [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {X : Finset V}

/-- Any integer threshold works if all deletion costs strictly below it fit in each
nontrivial cluster. For coincident endpoints the empty walk always works. -/
theorem of_cutDense (K : C → Finset V) {d : ℝ} {len D0 h : ℕ}
    (hsub : ∀ c, K c ⊆ X) (hcut : ∀ c, CutDense G (K c) d)
    (hd : 0 < d) (hd1 : d ≤ 1) (hlen : 2 * ⌈8 / d⌉₊ + 2 ≤ len)
    (room : ∀ c, 2 ≤ (K c).card → h ≤ ⌈d^2 * (K c).card / 4⌉₊) :
    LocalPaths G X K len D0 h := by
  intro c x hx y hy Z H instH hdeg hspace
  by_cases hxy : x = y
  · subst y
    exact ⟨.nil, by simp, by simp, by simp, by simp⟩
  have hs : 2 ≤ (K c).card := one_lt_card.mpr ⟨x, hx, y, hy, hxy⟩
  have hlocal (v : V) (hv : v ∈ K c) : degreeOn H (K c) v ≤ D0 :=
    (card_le_card (filter_subset_filter (H.Adj v) (hsub c))).trans (hdeg v (hsub c hv))
  obtain ⟨p, hp, hl, hi, he⟩ := cutDense_shortPath G (K c) d (hcut c) hd hd1 hs
    Z H D0 hlocal (Nat.lt_ceil.mp (hspace.trans_le (room c hs))) x hx y hy
  exact ⟨p, hp, hl.trans hlen, hi, he⟩

/-- The successor makes the router's strict test equivalent to a weak bound on
its total deletion cost. No extra unit of *real* cut-density room is needed. -/
def threshold (n z : ℕ) := Zcap n z + 2 * Dcap n z + 1

/-- Part-indexed regions, with any threshold up to the outer numerical cap. -/
theorem of_partition (P : Finpartition X) (K : C → Finset V) {n z m D0 h : ℕ} {d : ℝ}
    (hnum : Hyp n z m) (hmem : ∀ c, K c ∈ P.parts) (horder : ∀ c, n ≤ 2*z*(K c).card)
    (hcut : ∀ c, CutDense G (K c) d) (hd : dMin z ≤ d)
    (room : h ≤ threshold n z) : LocalPaths G X K (L z) D0 h := by
  refine of_cutDense K (fun c ↦ P.subset (hmem c)) ?_ hnum.dMin_pos hnum.dMin_le_one
    (hnum.oracle_length le_rfl) ?_
  · intro c A hA
    exact le_trans (by gcongr) (hcut c A hA)
  · intro c _
    exact room.trans (Nat.succ_le_of_lt (Nat.lt_ceil.mpr (hnum.oracle_room (horder c) le_rfl)))

/-- Literal partition labels and density from `FirstStep`; no artificial labels
or nonemptiness assumptions on the partition are required. -/
theorem first (P : Finpartition X) {n z m D0 : ℕ} (hnum : Hyp n z m)
    (horder : ∀ A ∈ P.parts, n ≤ 2*z*A.card)
    (hcut : ∀ A ∈ P.parts, CutDense G A (1 / (2*z : ℝ))) :
    LocalPaths G X (fun c : P.parts ↦ c.val) (L z) D0 (threshold n z) := by
  have hd : dMin z ≤ partDensity z := by
    linarith only [hnum.dMin_pos, hnum.dMin_le_half_partDensity]
  exact of_partition P (fun c : P.parts ↦ c.val) hnum (fun c ↦ c.property)
    (fun c ↦ horder c.val c.property)
    (fun c ↦ hcut c.val c.property) hd le_rfl

/-- Sharp room test used by `EarPlan.execute`, with the plan's actual job count. -/
theorem execute_room {n z m M D0 : ℕ} (hnum : Hyp n z m) (hM : M ≤ m+n)
    (hD : D0 ≤ Dcap n z) :
    3*R n z + M*L z/Λ n z + R n z*(L z+1) + 2*D0 < threshold n z := by
  have h := hnum.route_cap (H := 0) (Nat.zero_le _) (by simp : 3*R n z ≤ 0+3*R n z) hM le_rfl
  exact Nat.lt_succ_of_le (Nat.add_le_add h (Nat.mul_le_mul_left 2 hD))

/-- The original `RouteMany.route_finset` charges `L+1` per job, even for
saturation. The unused second phase of `Dcap` pays for that extra charge. -/
theorem route_room {n z m H T M b D0 : ℕ} (hnum : Hyp n z m) (hH : H ≤ m/R n z)
    (hT : T ≤ H + 3*R n z) (hM : M ≤ m+n) (hb : b ≤ R n z) (hD : D0 ≤ 2*Λ n z + R n z) :
    T + M*(L z+1)/Λ n z + b*(L z+1) + 2*D0 < threshold n z := by
  have hper : M / Λ n z ≤ R n z := calc
    _ ≤ (m+n)*L z/Λ n z := Nat.div_le_div_right (hM.trans (Nat.le_mul_of_pos_right _ (pow_pos hnum.z_pos 4)))
    _ ≤ 6 * unit n z 19 := hnum.saturation
    _ ≤ z * unit n z 19 := Nat.mul_le_mul_right _ ((by decide : 6 ≤ 10000).trans hnum.large)
    _ = unit n z 20 := by unfold unit; rw [pow_succ z 19]; ac_rfl
    _ ≤ unit n z 175 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hnum.z_pos (by decide))
    _ ≤ R n z := hnum.div_lower (b := 25) rfl
  have hround : M*(L z+1)/Λ n z ≤ M*L z/Λ n z + R n z + 1 := by
    rw [Nat.mul_succ, Nat.add_div hnum.Λ_pos]
    split <;> omega
  have hbase := hnum.route_cap hH hT hM hb
  have hΛ := hnum.Λ_pos
  unfold threshold Dcap
  omega

end EG.FirstOracle
