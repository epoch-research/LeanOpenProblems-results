import Submission.E184.JoinSparse
import Submission.E184.JoinDense
import Submission.E184.Sparse
import Submission.E184.Lift

/-!
# Assembly of the linear cycle-and-edge bound

`exists_planData` uses a local dense theorem on large supports; sparse and small
supports require no hypotheses. The second induction, in `cost_of_plans`, spends
such a plan, pays for the crossing edges, and recurses only on the exceptional
vertices. `cost_of_dense` combines the two inductions. The ambient vertex type
need not be finite.
-/

namespace Erdos184.EG

open scoped Classical

universe u

/-- The local theorem needed on a large domain with a minimum-degree core.
All recursive calls use the same `N`, `C`, `H` and ambient vertex type. -/
def DenseAtLarge (V : Type u) [DecidableEq V] (N C H : ℕ) : Prop :=
  ∀ (E : ESet V) (U : Finset V), On E U → N ≤ U.card →
    (∃ Q : Finset V, Q.Nonempty ∧ Q ⊆ U ∧
      ∀ v ∈ Q, Scales.delta U.card ≤ (Q.filter fun w ↦ s(v,w) ∈ E).card) →
    Nonempty (DenseOut E U (Scales.rankNat U.card) (Scales.retireMin U.card) C H)

variable {V : Type u}

private lemma on_within_of_subset {E S : ESet V} {U : Finset V}
    (hEU : On E U) (hs : S ⊆ E) (W : Finset V) : On (within S W) W := fun e he ↦
  ⟨(hEU e (hs (mem_within.mp he).1)).1, (mem_within.mp he).2⟩

variable [DecidableEq V] {N C K H : ℕ}
variable (hN : Scales.cutoff ≤ N) (hDense : DenseAtLarge V N C H)

include hN hDense in
/-- Build a plan, stopping below `N` and paying at most `max C N` per vertex
there. A dense child omits the nonempty retired zone; a sparse child has at
most half the vertices of its large parent. -/
theorem exists_planData (E : ESet V) (U : Finset V) (hEU : On E U) :
    Nonempty (PlanData E U (max C N) H) := by
  classical
  induction U using (measure (Finset.card (α := V))).wf.induction generalizing E with
  | h U ih =>
    by_cases ht : N ≤ U.card
    · have hcut := hN.trans ht
      by_cases hcore : ∃ Q : Finset V, Q.Nonempty ∧ Q ⊆ U ∧
          ∀ v ∈ Q, Scales.delta U.card ≤ (Q.filter fun w ↦ s(v,w) ∈ E).card
      · obtain ⟨s⟩ := hDense E U hEU ht hcore
        have hlt : s.R.card < U.card := by
          have hsum := Finset.card_le_card (Finset.union_subset s.x_sub s.r_sub)
          rw [Finset.card_union_of_disjoint s.sep_xr] at hsum
          have hpos := (Scales.retireMin_pos _).trans_le s.floor_le
          omega
        exact (ih s.R hlt _ (on_within_of_subset hEU (Finset.Subset.refl E) s.R)).map
          (PlanData.ofDense s hcut (le_max_left C N))
      · obtain ⟨s⟩ := exists_sparseOut E U hEU hcut hcore
        have htwo := Scales.two_le_cutoff.trans hcut
        apply PlanData.ofSparse s htwo
        intro W hW
        have hhalf := s.half W hW
        exact ih W (show W.card < U.card by omega) _
          (on_within_of_subset hEU Finset.sdiff_subset W)
    · refine ⟨PlanData.ofSmall hEU (hEU.card_le_sq.trans ?_)⟩
      rw [pow_two]
      exact Nat.mul_le_mul_right _ ((Nat.le_of_not_ge ht).trans (le_max_right C N))

variable (plans : ∀ (E : ESet V) (U : Finset V), On E U → Nonempty (PlanData E U K H))
variable (bip : ∀ {X : Type u} [Fintype X] [DecidableEq X] (G : SimpleGraph X),
  G.IsBipartite → Cost G.edgeFinset (2 * Fintype.card X))
variable (bipOn : ∀ {E : ESet V} {U : Finset V}, On E U → (b : V → Bool) →
  (∀ a c, s(a,c) ∈ E → b a ≠ b c) → Cost E (2 * U.card))

include bip in
/-- Pay the plan and the simultaneous bank lift. The lift stays inside the
protected pool and consumes every spoke, so every remaining edge hits `Z`. -/
private theorem PlanData.spend {E : ESet V} {U : Finset V} (p : PlanData E U K H) :
    ∃ S : ESet V, S ⊆ E ∧ Cost S (p.bill + 4 * U.card) ∧ ∀ e ∈ E \ S, Hits e p.Z := by
  classical
  obtain ⟨F, hspokes, hpool, hF⟩ := Lift.lift_of_universal_bipartite_cost (φ := p.phase)
    ⟨p.zone, p.reserve_on, p.zone_level, p.row_level⟩ p.rows_sub bip
  have hF4 : Cost F (4 * U.card) := hF.mono (by have := p.level_sum; omega)
  have hd : Disjoint p.paid F :=
    ((Finset.disjoint_biUnion_right ..).mpr p.no_reserved).mono_right hpool
  have hFE : F ⊆ E := hpool.trans (Finset.biUnion_subset.mpr p.available)
  refine ⟨p.paid ∪ F, Finset.union_subset p.paid_sub hFE, p.cost.union hF4 hd, ?_⟩
  intro e he
  obtain ⟨heE, hn⟩ := Finset.mem_sdiff.mp he
  rw [Finset.mem_union, not_or] at hn
  exact p.cover e heE hn.1 fun b hb hsp ↦ hn.2 (hspokes (Finset.mem_biUnion.mpr ⟨b, hb, hsp⟩))

include bipOn in
/-- Split off the internal edges. Each other edge has one endpoint in `Z`
(it hits `Z`) and not two (it is not internal). -/
private theorem cost_of_hits {R : ESet V} {U Z : Finset V} {k : ℕ} (hR : On R U)
    (hhit : ∀ e ∈ R, Hits e Z) (internal : Cost (within R Z) k) : Cost R (k + 2 * U.card) := by
  have hon : On (R \ within R Z) U := fun e he ↦ hR e (Finset.sdiff_subset he)
  have cross := bipOn hon (fun v ↦ decide (v ∈ Z)) (by
    intro a c he heq
    have hiff := decide_eq_decide.mp heq
    obtain ⟨heR, hout⟩ := Finset.mem_sdiff.mp he
    apply hout (mem_within.mpr ⟨heR, Sym2.ball.mpr ?_⟩)
    obtain ⟨v, hv, hZ⟩ := hhit _ heR
    rcases Sym2.mem_iff.mp hv with rfl | rfl
    · exact ⟨hZ, hiff.mp hZ⟩
    · exact ⟨hiff.mpr hZ, hZ⟩)
  have hsub : within R Z ⊆ R := fun _ he ↦ (mem_within.mp he).1
  simpa only [Finset.union_sdiff_of_subset hsub] using internal.union cross Finset.disjoint_sdiff

/-- Eliminate the real potential: the bill is linear, and the vertices
removed before the next call control the entire current support. -/
private theorem PlanData.estimates {E : ESet V} {U : Finset V}
    (p : PlanData E U K H) : p.bill ≤ (K + 1) * U.card ∧
      U.card ≤ 2 * (H + 1) * (U.card - p.Z.card) := by
  have hP := Scales.P_le_self U.card
  constructor
  · exact_mod_cast (show (p.bill : ℝ) ≤ (K + 1 : ℝ) * U.card by linarith only [p.bill_le, hP])
  · have hr : (U.card : ℝ) ≤ 2 * (H + 1 : ℝ) * (U.card - p.Z.card : ℝ) := by
      linarith only [p.shrink, hP]
    rw [← Nat.cast_sub (Finset.card_le_card p.z_sub)] at hr
    exact_mod_cast hr

include plans bip bipOn in
/-- Given a plan on every supported edge set, assemble exact disjoint packings
by strong induction on the support size. Only edges wholly inside the new,
strictly smaller exception set are passed to the induction hypothesis. -/
theorem cost_of_plans (E : ESet V) (U : Finset V) (hEU : On E U) :
    Cost E ((K + 7) * 2 * (H + 1) * U.card) := by
  classical
  let A := (K + 7) * 2 * (H + 1)
  change Cost E (A * U.card)
  induction U using (measure (Finset.card (α := V))).wf.induction generalizing E with
  | h U ih =>
    by_cases ht : U.card = 0
    · exact (Cost.of_loopless fun e he ↦ (hEU e he).1).mono (by simpa [ht] using hEU.card_le_sq)
    obtain ⟨p⟩ := plans E U hEU
    obtain ⟨hbill, hshrink⟩ := p.estimates
    have hlt : p.Z.card < U.card := lt_of_not_ge fun hz ↦
      ht (by simpa [Nat.sub_eq_zero_of_le hz] using hshrink)
    obtain ⟨S, hSE, hpay, hhit⟩ := p.spend bip
    have internal := ih p.Z hlt (within (E \ S) p.Z)
      (on_within_of_subset hEU Finset.sdiff_subset p.Z)
    have hR : On (E \ S) U := fun e he ↦ hEU e (Finset.sdiff_subset he)
    have hc := hpay.union (cost_of_hits bipOn hR hhit internal) Finset.disjoint_sdiff
    rw [Finset.union_sdiff_of_subset hSE] at hc
    apply hc.mono
    -- Charge this round's `(K + 7) * U.card` only to the vertices being removed.
    have halloc : (K + 7) * U.card ≤ A * (U.card - p.Z.card) := by
      simpa only [A, Nat.mul_assoc] using Nat.mul_le_mul_left (K + 7) hshrink
    calc
      _ ≤ (K + 1) * U.card + 4 * U.card + (A * p.Z.card + 2 * U.card) := by gcongr
      _ = (K + 7) * U.card + A * p.Z.card := by ring
      _ ≤ A * (U.card - p.Z.card) + A * p.Z.card := Nat.add_le_add_right halloc _
      _ = A * U.card := by rw [← Nat.mul_add, Nat.sub_add_cancel (Finset.card_le_card p.z_sub)]

include hN hDense bip bipOn in
/-- Generic Erdős–Gallai bound from the large dense step and the two bipartite
bounds. There are no requirements on the size of the input domain. -/
theorem cost_of_dense (E : ESet V) (U : Finset V) (hEU : On E U) :
    Cost E ((max C N + 7) * 2 * (H + 1) * U.card) :=
  cost_of_plans (exists_planData hN hDense) bip bipOn E U hEU

include hN hDense bip bipOn in
/-- Specialization to the full edge set of a finite simple graph. -/
theorem cost_edgeFinset_of_dense [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet] :
    Cost G.edgeFinset ((max C N + 7) * 2 * (H + 1) * Fintype.card V) := by
  have hon : On G.edgeFinset (Finset.univ : Finset V) := fun _ he ↦
    ⟨G.not_isDiag_of_mem_edgeFinset he, fun v _ ↦ Finset.mem_univ v⟩
  simpa only [Finset.card_univ] using cost_of_dense hN hDense bip bipOn _ _ hon

end Erdos184.EG
