import Submission.Hierarchy
import Submission.Random
import Submission.Lift

/-! # Protected edge pools for the dense reduction

One fair coloring of `Sym2 V` is tested for red on the parent and for blue on
all predetermined children. Only the order of `S` enters the union bound.
-/
namespace EG
noncomputable section
open Finset Hierarchy
variable {V : Type*} [DecidableEq V]

namespace Protection

/-- Absolute order threshold, using the hierarchy's log-room estimate. -/
def threshold : ℕ := (Filter.eventually_atTop.mp eventually_log_room).choose

/-- Nonempty disjoint children pay for their own tests, inside `S`, regardless
of how large the ambient vertex type is. -/
private theorem kids_card_le {E : Edges V} {S : Finset V} {L : ℝ} (w : Cluster E S L)
    (hpos : 0 < cutoff S.card L) : w.kids.card ≤ S.card := calc
  w.kids.card = ∑ _K ∈ w.kids, 1 := by simp
  _ ≤ ∑ K ∈ w.kids, (id K).card := by
    apply sum_le_sum; intro K hK
    exact Nat.cast_pos.mp (hpos.trans_le (w.child_large K hK) : (0 : ℝ) < K.card)
  _ = (w.kids.biUnion id).card := (card_biUnion w.disj).symm
  _ ≤ S.card := card_le_card (w.union_sub.trans w.parent_sub)

/-- Specialize the simultaneous edge-cut bound to singleton fair colors.
Indices can name the same region with different colors. -/
private theorem exists_fair_slices [Fintype V] {I : Type*} (E : Edges V) (J : Finset I)
    (A : I → Finset V) (col : I → Fin 2) (t : I → ℝ) {n : ℕ} {α : ℝ}
    (hn : 2 ≤ n) (hj : J.card < (2*n)^20) (hα : α ≤ 1)
    (h : ∀ i ∈ J, (A i).card ≤ n ∧ 1344*logOrder n ≤ t i ∧ Cut E (A i) α (t i)) :
    ∃ ω : Sym2 V → Fin 2, ∀ i ∈ J, Cut (Random.sample E {col i} ω) (A i) α (t i/4) := by
  have half (i : I) : Random.density {col i} = (1/2 : ℝ) := by simp
  have quarter (i : I) : Random.density {col i} * t i / 2 = t i / 4 := by rw [half]; ring
  have hp := Random.prob_all_edgeCuts_ge J (fun _ => E) A (fun i => {col i}) (fun _ => α) t hn (by
    intro i hi; obtain ⟨ha,ht,hcut⟩ := h i hi
    refine ⟨ha,hα,?_,hcut⟩
    rw [half]; change 672*logOrder n ≤ (1/2)*t i
    linarith only [ht])
  simp_rw [quarter] at hp
  apply Random.exists_of_prob_not_lt_one
  rw [Random.prob_not]
  linarith only [hp, Random.card_mul_failBound_lt_one hn hj]

/-- A single coloring on all unordered ambient edges, with the quarter-scale
red parent cut and quarter-scale blue cuts on every child. -/
theorem choose_labels [Fintype V] {E : Edges V} {S : Finset V} (w : Cluster E S (logOrder S.card))
    (hn : threshold ≤ S.card) :
    ∃ ω : Sym2 V → Fin 2,
      Cut (Random.sample E {0} ω) w.C (kappa (logOrder S.card)) ((w.s : ℝ)/4) ∧
      ∀ K ∈ w.kids, Cut (Random.sample E {1} ω) K (kappa (logOrder S.card)) ((w.s : ℝ)^20/4) := by
  let L := logOrder S.card
  obtain ⟨hn₂,h100,_,_⟩ := (Filter.eventually_atTop.mp eventually_log_room).choose_spec S.card hn
  change 100 ≤ L at h100
  have hL : 1 ≤ L := by linarith only [h100]
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hκ : kappa L ≤ 1 := (div_le_one (pow_pos hL₀ 50)).mpr (one_le_pow₀ hL)
  have hs : 1344*L ≤ (w.s : ℝ) := calc
    1344*L ≤ L^2 * L := mul_le_mul_of_nonneg_right
      ((by norm_num : (1344 : ℝ) ≤ 100^2).trans (pow_le_pow_left₀ (by norm_num) h100 2)) hL₀.le
    _ = L^3 := by ring
    _ ≤ (w.s : ℝ) := (pow_le_pow_right₀ hL (show 3 ≤ 3000 by decide)).trans w.scale_lo
  have hs₁ : (1 : ℝ) ≤ w.s := (one_le_pow₀ hL).trans w.scale_lo
  have hs' : 1344*L ≤ (w.s : ℝ)^20 := hs.trans (le_self_pow₀ hs₁ (by decide))
  have hn₀ : 0 < S.card := by omega
  have hk := kids_card_le w (div_pos (Nat.cast_pos.mpr hn₀) (pow_pos hL₀ 12))
  -- `none` names the red test; `some K` names a blue test even when `K = w.C`.
  have hj : w.kids.insertNone.card < (2*S.card)^20 := calc
    _ = w.kids.card + 1 := card_insertNone _
    _ < 2*S.card := by omega
    _ ≤ _ := Nat.le_self_pow (by decide) _
  let A (j : Option (Finset V)) := j.getD w.C
  let col (j : Option (Finset V)) : Fin 2 := j.elim 0 (fun _ => 1)
  let t (j : Option (Finset V)) : ℝ := j.elim w.s (fun _ => (w.s : ℝ)^20)
  obtain ⟨ω,hω⟩ := exists_fair_slices E w.kids.insertNone A col t hn₂ hj hκ (by
    rintro (_ | K) hj
    · exact ⟨card_le_card w.parent_sub,hs,w.parent_cut⟩
    · have hK := some_mem_insertNone.mp hj
      exact ⟨card_le_card ((w.child_sub _ hK).trans w.parent_sub),hs',w.child_cut _ hK⟩)
  exact ⟨ω,forall_mem_insertNone.mp hω⟩

/-- On a fixed cluster it suffices to enlarge each internal directed row:
`Cut` counts their intersections with the very same cut-test target. -/
theorem cut_mono_rows {G F : Edges V} {C : Finset V} {α t : ℝ}
    (rows : ∀ x ∈ C, nb G C x ⊆ nb F C x) (hc : Cut G C α t) : Cut F C α t := by
  intro X hX W hW hne hhalf hsmall
  apply (hc X hX W hW hne hhalf hsmall).trans_le
  unfold ElementaryBucketSampling.countTo
  exact sum_le_sum fun x hx => size_mono (inter_subset_inter (rows x (hX hx)) Subset.rfl)

/-- An internal red edge is held and cannot be spent from a disjoint blue pool. -/
theorem internal_mem_unpaid {E red blue U : Edges V} {C Y : Finset V} {e : Sym2 V}
    (hr : red ⊆ E) (hd : Disjoint red blue) (hu : U ⊆ blue) (he : e ∈ red)
    (hi : Lift.Internal C e) : e ∈ Lift.held E C Y \ U :=
  mem_sdiff.mpr ⟨Lift.internal_held (hr he) hi, fun h => disjoint_left.mp hd he (hu h)⟩

/-- The residual cut even permits arbitrary blue deletions. We do not need
`red ⊆ held E C Y`: only rows with both ends in `C` matter. -/
theorem cut_held_sdiff_of_subset {E red blue U : Edges V} {C Y : Finset V} {α t : ℝ}
    (hr : red ⊆ E) (hd : Disjoint red blue) (hc : Cut red C α t) (hu : U ⊆ blue) :
    Cut (Lift.held E C Y \ U) C α t := by
  refine cut_mono_rows ?_ hc
  intro x hx y hy
  obtain ⟨hyC,he⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨hyC, internal_mem_unpaid hr hd hu he (Lift.internal_mk.mpr ⟨hx,hyC⟩)⟩

end Protection

/-- The exact footprint supplied by a lift preserves the reserved cut,
without needing any hypotheses on the bucket family. -/
theorem Lift.Borrowed.unpaid_cut {E red blue U : Edges V} {C Y : Finset V} {B : Finset (Finset V)}
    {α t : ℝ} (hu : Lift.Borrowed blue B U) (hr : red ⊆ E) (hd : Disjoint red blue)
    (hc : Cut red C α t) : Cut (Lift.held E C Y \ U) C α t :=
  Protection.cut_held_sdiff_of_subset hr hd hc (fun _ he => (hu _ he).1)

/-- **Protected red and blue edge pools.** Reserve red for the parent, and
use blue in every child. The last conclusion applies to *any subsequent*
choice of buckets and borrowed edges. No ambient-order or `On` assumption. -/
theorem exists_protected [Fintype V] {E : Edges V} {S : Finset V} (w : Cluster E S (logOrder S.card))
    (hn : Protection.threshold ≤ S.card) :
    ∃ red blue : Edges V, red ⊆ E ∧ blue ⊆ E ∧ Disjoint red blue ∧
      Cut red w.C (kappa (logOrder S.card)) ((w.s : ℝ)/4) ∧
      (∀ K ∈ w.kids, Cut blue K (kappa (logOrder S.card)) ((w.s : ℝ)^20/4)) ∧
      ∀ {B : Finset (Finset V)} (U : Edges V), Lift.Borrowed blue B U →
        Cut (Lift.held E w.C w.Y \ U) w.C (kappa (logOrder S.card)) ((w.s : ℝ)/4) := by
  obtain ⟨ω,hparent,hkids⟩ := Protection.choose_labels w hn
  let red := Random.sample E {0} ω
  let blue := Random.sample E {1} ω
  have hr : red ⊆ E := Random.sample_subset ..
  have hd : Disjoint red blue := by
    apply disjoint_left.mpr; intro e h₀ h₁
    have r : ω e = 0 := mem_singleton.mp (Random.mem_sample.mp h₀).2
    have b : ω e = 1 := mem_singleton.mp (Random.mem_sample.mp h₁).2
    exact (by decide : (0 : Fin 2) ≠ 1) (r.symm.trans b)
  exact ⟨red,blue,hr,Random.sample_subset ..,hd,hparent,hkids,fun {_} _ hu => hu.unpaid_cut hr hd hparent⟩

end
end EG
