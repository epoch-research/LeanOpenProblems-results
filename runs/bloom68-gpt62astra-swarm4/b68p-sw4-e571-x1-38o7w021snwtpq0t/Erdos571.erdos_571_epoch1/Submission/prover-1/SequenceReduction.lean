import Submission.FinalReduction
import Submission.CounterHost
import Submission.PathRefinement
import Submission.SpineStrip
import Submission.StripContain
import Submission.Tower

/-!
# From path forcing on host sequences to the anchored extremal estimate

The slope is the one in `AnchoredUpper`, and the graph found in a host must be the
power of that very anchored pattern. A refinement inherits its parent's forbidden
graph, orders and degree scales. Stabilizing the active lengths before taking their
minimum makes the least active length available on *every* subsequent dense refinement.

`anchoredUpper_of_inactive_active` only asks for a copy in each path case.
`anchoredUpper_of_path_forces` and `erdos_571_of_path_forces` split the active case:
`2*j ≤ k` gives a direct copy; otherwise even `k` uses one same-shore row, odd `k,j`
one switching row, and odd `k` with even `j` a two-row transition back to the same shore.
`Submission.Tower` does the iteration; none of the force inputs assumes a tower.
-/

namespace Erdos571

open SimpleGraph Filter Finset Asymptotics

namespace SequenceReduction

/-- `e` shadow edges and `n+1` shadow nonterminals, with links of length `k`. -/
noncomputable abbrev ratio (k n e : ℕ) : ℝ := (e : ℝ) / ((k : ℝ) * e + ((n+1 : ℕ) : ℝ))

/-- Subdivide each shadow edge into `m+1` edges before taking the power. -/
noncomputable abbrev target {n e : ℕ} (hne : n+1 ≤ e) (m t : ℕ) :=
  ((Pattern.ratCaterpillar hne).anchored m).power t

theorem ratio_pos (k : ℕ) {n e : ℕ} (hne : n+1 ≤ e) : 0 < ratio k n e := by
  have he : 0 < (e : ℝ) := by exact_mod_cast (by omega : 0 < e)
  exact div_pos he (by positivity)

theorem ratio_lt_one {k : ℕ} (hk : 0 < k) (n e : ℕ) : ratio k n e < 1 := by
  have hke : (e : ℝ) ≤ (k : ℝ) * e :=
    le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast hk)
  exact (div_lt_one (by positivity)).2 (hke.trans_lt (lt_add_of_pos_right _ (by positivity)))

/-- Common quantifiers of the force modules. The coloring and its properness are
part of `S`; the degree bound concerns `S.G`, not a separate regular supergraph. -/
abbrev ForHosts (P : (n e : ℕ) → n+1 ≤ e → ℕ → ℕ → HostSeq → Prop) : Prop :=
  ∀ (n e : ℕ) (hne : n+1 ≤ e) (m : ℕ), 0 < m → ∀ t : ℕ, 0 < t →
    ∀ S : HostSeq, S.Bounded → S.Dense → S.Grows (ratio (m+1) n e) →
      Tendsto S.n atTop atTop → Tendsto S.D atTop atTop → P n e hne m t S

/-- Persistence on every dense refinement, including the identity on a dense host.
Membership of `j` in `[2,k]` is passed separately to the force modules. -/
abbrev LeastOnRefs (S : HostSeq) (j : ℕ) : Prop :=
  ∀ F : S.Ref, F.out.Active j ∧ ∀ l ∈ Ico 2 j, F.out.Inactive l

theorem LeastOnRefs.refine {S : HostSeq} {j : ℕ} (h : LeastOnRefs S j) (F : S.Ref) :
    LeastOnRefs F.out j := fun T => h (F.comp T)

/-- Empty active set, or its genuine minimum, with all shorter lengths inactive.
Only activity at the chosen length needs stability; shorter inactivity is hereditary
under even an arbitrary edge restriction. -/
theorem inactive_or_leastOnRefs {S : HostSeq} {k : ℕ} (h : S.Stable k) :
    (∀ l ∈ Icc 2 k, S.Inactive l) ∨ ∃ j ∈ Icc 2 k, LeastOnRefs S j := by
  classical
  let L := S.activeIndices k
  by_cases hL : L.Nonempty
  · right
    let j := L.min' hL
    obtain ⟨hjk, ha⟩ := HostSeq.mem_activeIndices.mp (show j ∈ L from L.min'_mem hL)
    refine ⟨j, hjk, fun F => ⟨(h.active_iff F hjk).2 ha, fun l hl => F.val.inactive ?_⟩⟩
    have hlk := mem_Icc.mpr ⟨(mem_Ico.mp hl).1, (mem_Ico.mp hl).2.le.trans (mem_Icc.mp hjk).2⟩
    by_contra hal
    exact (not_le.mpr (mem_Ico.mp hl).2) (L.min'_le l (HostSeq.mem_activeIndices.mpr ⟨hlk, hal⟩))
  · exact Or.inl fun l hl => Classical.byContradiction fun ha =>
      hL ⟨l, HostSeq.mem_activeIndices.mpr ⟨hl, ha⟩⟩

/-- The no-active-length counting theorem needed on a single host sequence. -/
abbrev InactiveCase : Prop := ForHosts fun _ _ hne m t S =>
  (∀ l ∈ Icc 2 (m+1), S.Inactive l) → ∃ i, target hne m t ⊑ S.G i

/-- Least-active force modules receive the same host hypotheses as `InactiveCase`. -/
abbrev OnLeast (P : (n e : ℕ) → n+1 ≤ e → ℕ → ℕ → HostSeq → ℕ → Prop) : Prop :=
  ForHosts fun n e hne m t S => ∀ j ∈ Icc 2 (m+1), LeastOnRefs S j → P n e hne m t S j

/-- A copy at some index is sufficient. There is no prescribed index or shore. -/
abbrev ActiveCase : Prop := OnLeast fun _ _ hne m t S _ => ∃ i, target hne m t ⊑ S.G i

end SequenceReduction

open SequenceReduction

/-- Failure of `AnchoredUpper` gives an actual counterhost at the intended positive
slope. Either path force contradicts freeness on its stable dense refinement. -/
theorem anchoredUpper_of_inactive_active (inactive : InactiveCase) (active : ActiveCase) :
    AnchoredUpper := by
  intro n e hne m hm t ht
  let x := ratio (m+1) n e
  let H := target hne m t
  change (fun N : ℕ => (extremalNumber N H : ℝ)) =O[atTop] (fun N : ℕ => (N : ℝ) ^ (1 + x))
  by_contra hfail
  obtain ⟨S, hb, hd, hg, hn, hD, hf⟩ :=
    exists_counterHost H x (ratio_pos _ hne) (ratio_lt_one (Nat.succ_pos m) n e) hfail
  obtain ⟨F, hs⟩ := S.exists_stable_ref (m+1) hd
  obtain ⟨hb', hg', hn', hD', hf'⟩ := F.subherit hb hg hn hD hf
  have copy : ∃ i, H ⊑ F.out.G i := by
    rcases inactive_or_leastOnRefs hs with hi | ⟨j, hj, hj'⟩
    · exact inactive n e hne m hm t ht F.out hb' F.dense hg' hn' hD' hi
    · exact active n e hne m hm t ht F.out hb' F.dense hg' hn' hD' j hj hj'
  obtain ⟨i, hi⟩ := copy
  exact hf' i hi

namespace SequenceReduction

/-- Some finite force lemmas require nonempty vertex types at *all* stages.
Drop early indices without changing any graph on the chosen subsequence. -/
theorem exists_positive_ref {S : HostSeq} (hd : S.Dense) (hn : Tendsto S.n atTop atTop) :
    ∃ F : S.Ref, ∀ i, 0 < F.out.n i := by
  obtain ⟨s, hs, hpos⟩ := extraction_of_eventually_atTop (hn.eventually_gt_atTop 0)
  exact ⟨HostSeq.Ref.subseq S s hs hd, hpos⟩

/-- A copy found under the all-stage nonemptiness convention is a copy at the
corresponding original index, not just in an untracked isomorphic host. -/
theorem exists_copy_of_positive_ref {S : HostSeq} {V : Type*} {H : SimpleGraph V}
    (hd : S.Dense) (hn : Tendsto S.n atTop atTop)
    (force : ∀ F : S.Ref, (∀ i, 0 < F.out.n i) → ∃ i, H ⊑ F.out.G i) : ∃ i, H ⊑ S.G i := by
  obtain ⟨F, hpos⟩ := exists_positive_ref hd hn
  obtain ⟨i, hi⟩ := force F hpos
  exact ⟨F.val.index i, hi.mono_right (F.val.le i)⟩

open scoped Classical in
/-- Consume the eventual form of the inactive counting theorem. It is enough to
apply its dense-subgraph estimate to the whole stage graph at a single positive
reciprocal density. No fixed lower bound on the orders or density is postulated. -/
theorem InactiveCase.of_eventual_dense (force : ForHosts fun _ _ hne m t S =>
    (∀ i, 0 < S.n i) → (∀ l ∈ Icc 2 (m+1), S.Inactive l) →
    ∀ Q : ℕ, 0 < Q → ∀ᶠ i in atTop, S.n i * S.D i ≤ Q * (S.G i).edgeFinset.card →
      target hne m t ⊑ S.G i) : InactiveCase := by
  intro n e hne m hm t ht S hb hd hg hn hD hI
  apply exists_copy_of_positive_ref hd hn
  intro F hpos
  obtain ⟨C, hC⟩ := F.dense
  have h := force n e hne m hm t ht F.out (F.val.bounded hb) F.dense (F.val.grows hg)
    (F.val.tendsto_n hn) (F.val.tendsto_D hD) hpos (fun l hl => F.val.inactive (hI l hl))
    (C+1) (Nat.succ_pos _)
  suffices ∀ᶠ i in atTop, target hne m t ⊑ F.out.G i from this.exists
  filter_upwards [hC, h] with i hi force_i
  exact force_i (hi.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)))

/-- Read the arithmetic pattern using its actual `Fin (e-n)` terminals. The last
state in a strip has no terminal arms, so `n+1` *arm-bearing* rows are required. -/
theorem target_isContained_of_strip {V : Type*} {G : SimpleGraph V} {n e m r c t : ℕ}
    (hne : n+1 ≤ e) (P : Spine.Strip G (m+1) r c t) (hrows : n+1 ≤ r) (htips : e-n ≤ c) :
    target hne m t ⊑ G := by
  obtain ⟨lab, parent, h⟩ := Pattern.ratCaterpillar_presentation hne
  unfold target
  rw [h]
  exact P.contains_caterpillar lab parent hrows (by simpa only [Fintype.card_fin] using htips)

/-- One dense restriction gives the transition on *some* shade, which may depend
on the host. Do not ask the local estimate for a globally fixed shade. -/
abbrev AcquireSame (S : HostSeq) (k r c t : ℕ) : Prop :=
  ∃ A : S.Ref, ∃ b : Bool, Spine.Delivers A.val b b k r c t

/-- For a switching transition the input shade is prescribed *before* the
refinement is chosen; the two requested shades may use different refinements. -/
abbrev AcquireSwitch (S : HostSeq) (k c t : ℕ) : Prop :=
  ∀ b : Bool, ∃ A : S.Ref, Spine.Delivers A.val b (!b) k 1 c t

/-- Pointwise specialization of the active case. The hypotheses here are exactly
the downstream tower inputs on all dense refinements. No growth exponent, degree
bound, or path count is used a second time in assembling the copy. -/
theorem contains_of_path_forces {S : HostSeq} {n e m t j : ℕ} (hne : n+1 ≤ e)
    (hd : S.Dense) (hn : Tendsto S.n atTop atTop) (hD : Tendsto S.D atTop atTop)
    (wide : 2*j ≤ m+1 → ∃ i, target hne m t ⊑ S.G i)
    (evenStep : m+1 < 2*j → Even (m+1) → ∀ F : S.Ref, AcquireSame F.out (m+1) 1 (e-n) t)
    (switch : m+1 < 2*j → Odd (m+1) → Odd j → ∀ F : S.Ref, AcquireSwitch F.out (m+1) (e-n) t)
    (twoStep : m+1 < 2*j → Odd (m+1) → Even j → ∀ F : S.Ref, AcquireSame F.out (m+1) 2 (e-n) t) :
    ∃ i, target hne m t ⊑ S.G i := by
  by_cases hw : 2*j ≤ m+1
  · exact wide hw
  have hnarrow := lt_of_not_ge hw
  have read {r : ℕ} (hr : n+1 ≤ r) (hs : ∃ i, Nonempty (Spine.Strip (S.G i) (m+1) r (e-n) t)) :
      ∃ i, target hne m t ⊑ S.G i := by
    obtain ⟨i, ⟨P⟩⟩ := hs
    exact ⟨i, target_isContained_of_strip hne P hr le_rfl⟩
  rcases Nat.even_or_odd (m+1) with he | ho
  · exact read (by simp : n+1 ≤ (n+1)*1)
      (Spine.exists_strip_same hd hD hn (evenStep hnarrow he) (n+1))
  rcases Nat.even_or_odd j with hej | hoj
  · exact read (by omega : n+1 ≤ (n+1)*2)
      (Spine.exists_strip_same hd hD hn (twoStep hnarrow ho hej) (n+1))
  · exact read (by simp : n+1 ≤ (n+1)*1)
      (Spine.exists_strip_switching hd hD hn (switch hnarrow ho hoj) (n+1))

/-- A force module quantified over individual hosts is automatically available
at every dense refinement, with the same target, slope and path length. -/
theorem OnLeast.on_refs {P : (n e : ℕ) → n+1 ≤ e → ℕ → ℕ → HostSeq → ℕ → Prop} (h : OnLeast P) :
    OnLeast (fun n e hne m t S j => ∀ F : S.Ref, P n e hne m t F.out j) := by
  intro n e hne m hm t ht S hb hd hg hn hD j hj least F
  exact h n e hne m hm t ht F.out (F.val.bounded hb) F.dense (F.val.grows hg)
    (F.val.tendsto_n hn) (F.val.tendsto_D hD) j hj (least.refine F)

/-- Wide links: the peer force returns the whole copy directly, including at `k = 2*j`. -/
abbrev WideCase : Prop := OnLeast fun _ _ hne m t S j =>
  2*j ≤ m+1 → ∃ i, target hne m t ⊑ S.G i

/-- Narrow, even `k`: a one-row transition on an unspecified shore. -/
abbrev EvenStepCase : Prop := OnLeast fun n e _ m t S j =>
  m+1 < 2*j → Even (m+1) → AcquireSame S (m+1) 1 (e-n) t

/-- Narrow, odd `k` and odd `j`: a one-row transition switching the requested shore. -/
abbrev SwitchCase : Prop := OnLeast fun n e _ m t S j =>
  m+1 < 2*j → Odd (m+1) → Odd j → AcquireSwitch S (m+1) (e-n) t

/-- Narrow, odd `k` and even `j`: a two-row transition returning to its initial shore. -/
abbrev TwoStepCase : Prop := OnLeast fun n e _ m t S j =>
  m+1 < 2*j → Odd (m+1) → Even j → AcquireSame S (m+1) 2 (e-n) t

/-- Only the individual local acquisition theorems are needed. The universal
availability required by `contains_of_path_forces` follows by applying them again
to each dense refinement, not by imposing a stronger color or density hypothesis. -/
theorem activeCase_of_path_forces (wide : WideCase) (evenStep : EvenStepCase) (switch : SwitchCase)
    (twoStep : TwoStepCase) : ActiveCase := by
  intro n e hne m hm t ht S hb hd hg hn hD j hj least
  apply contains_of_path_forces (j := j) hne hd hn hD (wide n e hne m hm t ht S hb hd hg hn hD j hj least)
  · intro hnarrow he F
    exact OnLeast.on_refs evenStep n e hne m hm t ht S hb hd hg hn hD j hj least F hnarrow he
  · intro hnarrow ho hoj F
    exact OnLeast.on_refs switch n e hne m hm t ht S hb hd hg hn hD j hj least F hnarrow ho hoj
  · intro hnarrow ho hej F
    exact OnLeast.on_refs twoStep n e hne m hm t ht S hb hd hg hn hD j hj least F hnarrow ho hej

end SequenceReduction

/-- The only unfilled inputs are the inactive and wide copy estimates and the
three local transition estimates. No counterhost or strip is supplied by the caller. -/
theorem anchoredUpper_of_path_forces (inactive : InactiveCase) (wide : WideCase)
    (evenStep : EvenStepCase) (switch : SwitchCase) (twoStep : TwoStepCase) : AnchoredUpper :=
  anchoredUpper_of_inactive_active inactive (activeCase_of_path_forces wide evenStep switch twoStep)

/-- The original rational-exponent statement, conditional only on the five
concrete path forces. The lower and upper estimates concern the same graph. -/
theorem erdos_571_of_path_forces (inactive : InactiveCase) (wide : WideCase)
    (evenStep : EvenStepCase) (switch : SwitchCase) (twoStep : TwoStepCase) :
    ∀ α : ℚ, 1 ≤ α → α < 2 →
      ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
        IsTheta atTop (fun N : ℕ => (extremalNumber N G : ℝ))
          (fun N : ℕ => (N : ℝ) ^ (α : ℝ)) :=
  erdos_571_of_anchoredUpper (anchoredUpper_of_path_forces inactive wide evenStep switch twoStep)

end Erdos571
