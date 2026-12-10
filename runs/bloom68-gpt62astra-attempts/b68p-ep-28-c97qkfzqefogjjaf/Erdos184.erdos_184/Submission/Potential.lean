import Submission.Basic
import Submission.PotentialAuxWeight

/-! # From local retirement and rotation to a uniform linear partition bound

The descent inducts on the number of vertices plus the number of edges. We
charge retirements to permanently deleted vertices. For a rotation certificate,
write `S = A ∪ N(A)`. If `|S| ≤ 6|H|`, where `H` consists of the vertices of
`A` above the local degree threshold, we apply retirement in the induced graph
on `S`. Otherwise `|S| ≤ 6|A ∖ H|`; each of these low vertices loses marginal
credit at least `1/|S|` when the certified cycle is removed. Thus six times the
degree potential pays for the cycle at *all* sizes of `S`.

The two combinatorial inputs below are hypotheses, not axioms. The same
`uniformPartConstant K` works in every vertex type and every universe.
-/

namespace EG

universe u

/-- Local retirement with the fixed absolute cost coefficient `K`. Only the
vertices of `X` are required to have large degree. -/
abbrev LocalRetirement (K : ℕ) (V : Type*) [DecidableEq V] : Prop :=
  ∀ (U : Finset V) (E : ES V) (X : Finset V), Good U E → X ⊆ U →
    (∀ v ∈ X, (U.card : ℝ) ^ (999/1000 : ℝ) ≤ deg E v) →
    ∃ F ⊆ E, Part F (K * U.card) ∧ ∀ a b : V, s(a,b) ∈ E \ F → a ∉ X ∧ b ∉ X

/-- Rotation provides a single cycle through `A` and a small closed neighborhood. -/
abbrev RotationCertificate (V : Type*) [DecidableEq V] : Prop :=
  ∀ (U : Finset V) (E : ES V), U.Nonempty → Good U E →
    (∀ v ∈ U, 2 ≤ (nb U E v).card) →
    ∃ (A : Finset V) (w : List V), A.Nonempty ∧ A ⊆ w.toFinset ∧ w.Nodup ∧ 3 ≤ w.length ∧
      (ring w).toFinset ⊆ E ∧ (A ∪ A.biUnion (nb U E)).card ≤ 3*A.card

/-- An absolute coefficient depending only on the local retirement coefficient. -/
noncomputable def uniformPartConstant (K : ℕ) : ℕ := (6*K + 1) + ⌈6 * Potential.series⌉₊

namespace Potential

variable {V : Type u} [DecidableEq V] {K : ℕ}

/-- One paid move and its strictly smaller residual problem. -/
private structure Step (B : ℕ) (U : Finset V) (E : ES V) where
  nextU : Finset V
  taken : ES V
  cost : ℕ
  sub : taken ⊆ E
  good : Good nextU (E \ taken)
  part : Part taken cost
  smaller : nextU.card + (E \ taken).card < U.card + E.card
  paid : (cost : ℝ) + budget B nextU (E \ taken) ≤ budget B U E

private theorem retirement_step {U X : Finset V} {E F : ES V} {B k : ℕ}
    (hX : X ⊆ U) (hne : X.Nonempty) (hF : F ⊆ E) (hg : Good (U \ X) (E \ F))
    (hp : Part F k) (hc : k ≤ B * X.card) : Nonempty (Step B U E) := by
  refine ⟨⟨U \ X, F, k, hF, hg, hp, ?_, budget_retire hX hc⟩⟩
  exact Nat.add_lt_add_of_lt_of_le (Finset.card_lt_card (Finset.sdiff_ssubset hX hne))
    (Finset.card_le_card Finset.sdiff_subset)

section

variable (hret : LocalRetirement K V) (hrot : RotationCertificate V)

include hret hrot

private theorem paid_step {U : Finset V} {E : ES V} (hG : Good U E) (hne : E.Nonempty) :
    Nonempty (Step (6*K+1) U E) := by
  by_cases hleaf : ∃ v ∈ U, deg E v ≤ 1
  · obtain ⟨v, hv, hd⟩ := hleaf
    obtain ⟨F, hF, hp, hg⟩ := retire_one hG v
    exact retirement_step (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v) hF
      hg hp (by simpa using hd.trans (show 1 ≤ 6*K+1 by omega))
  have hm (v : V) (hv : v ∈ U) : 2 ≤ (nb U E v).card := by
    rw [card_nb hG]
    have h : ¬deg E v ≤ 1 := fun hd => hleaf ⟨v, hv, hd⟩
    omega
  obtain ⟨A, w, ha, haw, hn, hl, hw, hsize⟩ := hrot U E (vertices_nonempty hG hne) hG hm
  let S := closedNb U E A
  let H := A.filter fun v => (S.card : ℝ) ^ (999/1000 : ℝ) ≤ deg E v
  have hHA : H ⊆ A := Finset.filter_subset ..
  have hAS : A ⊆ S := subset_closedNb
  have hspos : 0 < S.card := (ha.mono hAS).card_pos
  change S.card ≤ 3*A.card at hsize
  by_cases hmany : S.card ≤ 6*H.card
  · -- Every incident edge at H survives restriction to S, so the degree
    -- test and the retirement certificate both transfer without loss.
    have hdeg (v : V) (hv : v ∈ H) : (S.card : ℝ) ^ (999/1000 : ℝ) ≤ deg (inside E S) v := by
      rw [deg_inside hG (hHA hv)]
      exact (Finset.mem_filter.mp hv).2
    obtain ⟨F, hF, hp, hoff⟩ := hret S (inside E S) H (good_inside hG S) (hHA.trans hAS) hdeg
    apply retirement_step (hHA.trans (haw.trans (ring_supported hG hw)))
      (Finset.card_pos.mp (by omega)) (hF.trans (inside_subset E S)) (good_after_local hG hHA hoff) hp
    calc
      K * S.card ≤ K * (6*H.card) := Nat.mul_le_mul_left _ hmany
      _ = (6*K) * H.card := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_succ _)
  · -- The complementary low vertices all lie on the *same* certified cycle.
    let L := A \ H
    have hc : L.card + H.card = A.card := Finset.card_sdiff_add_card_eq_card hHA
    have hL : L ⊆ w.toFinset := Finset.sdiff_subset.trans haw
    have hlow (v : V) (hv : v ∈ L) : (deg E v : ℝ) ≤ (S.card : ℝ) ^ (999/1000 : ℝ) := by
      obtain ⟨hva, hvh⟩ := Finset.mem_sdiff.mp hv
      exact le_of_not_ge (fun h => hvh (Finset.mem_filter.mpr ⟨hva, h⟩))
    obtain ⟨a, ham⟩ := ha
    obtain ⟨x, hx⟩ := ring_incident (haw ham)
    have hlt := Finset.card_lt_card (Finset.sdiff_ssubset hw ⟨s(a,x), hx⟩)
    exact ⟨⟨U, (ring w).toFinset, 1, hw, good_sdiff hG _, Part.cycle w hn hl,
      Nat.add_lt_add_left hlt _, by
        simpa only [Nat.cast_one] using budget_cycle (6*K+1) hG hw hL hspos (by omega) hlow⟩⟩

/-- The inductive invariant uses a natural piece count bounded by a real
budget. No rounding is needed when combining two disjoint partitions. -/
theorem part_under_budget (U : Finset V) (E : ES V) (hG : Good U E) :
    ∃ k : ℕ, Part E k ∧ (k : ℝ) ≤ budget (6*K+1) U E := by
  induction hn : U.card + E.card using Nat.strong_induction_on generalizing U E with
  | h n ih =>
    by_cases he : E = ∅
    · subst E
      exact ⟨0, Part.empty, by simpa only [Nat.cast_zero] using budget_nonneg (6*K+1) U ∅⟩
    obtain ⟨s⟩ := paid_step hret hrot hG (Finset.nonempty_iff_ne_empty.mpr he)
    obtain ⟨k, hp, hk⟩ := ih _ (s.smaller.trans_eq hn) s.nextU (E \ s.taken) s.good rfl
    refine ⟨s.cost + k, part_glue s.sub s.part hp, ?_⟩
    rw [Nat.cast_add]
    exact (add_le_add (le_refl (s.cost : ℝ)) hk).trans s.paid

end

end Potential

section

variable {V : Type u} [DecidableEq V] {K : ℕ}
variable (hret : LocalRetirement K V) (hrot : RotationCertificate V)

include hret hrot in
/-- Fixed-`K` version: the output coefficient is explicit and has no vertex-type parameter. -/
theorem part_of_local_retirement_and_rotation (U : Finset V) (E : ES V) (hG : Good U E) :
    Part E (uniformPartConstant K * U.card) := by
  obtain ⟨k, hp, hk⟩ := Potential.part_under_budget hret hrot U E hG
  apply hp.weaken
  have h : (k : ℝ) ≤ ((uniformPartConstant K * U.card : ℕ) : ℝ) := by
    rw [Nat.cast_mul]
    exact hk.trans (Potential.budget_le (6*K+1) U E)
  exact_mod_cast h

end

/-- Uniform version: one local `K` across all vertex types gives one `C`
across all vertex types. No `Fintype V` assumption is necessary. -/
theorem uniform_part_of_local_retirement_and_rotation
    (hret : ∃ K : ℕ, ∀ {V : Type u} [DecidableEq V], LocalRetirement K V)
    (hrot : ∀ {V : Type u} [DecidableEq V], RotationCertificate V) :
    ∃ C : ℕ, ∀ {V : Type u} [DecidableEq V] (U : Finset V) (E : ES V),
      Good U E → Part E (C * U.card) := by
  obtain ⟨K, hK⟩ := hret
  refine ⟨uniformPartConstant K, ?_⟩
  intro V inst U E hG
  exact part_of_local_retirement_and_rotation (hK (V := V)) (hrot (V := V)) U E hG

end EG
