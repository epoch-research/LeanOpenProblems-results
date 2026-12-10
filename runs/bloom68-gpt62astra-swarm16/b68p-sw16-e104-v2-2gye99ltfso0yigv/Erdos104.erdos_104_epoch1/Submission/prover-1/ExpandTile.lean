import Mathlib

/-!
# Expanding site blocks in a finite tile

A mark is counted once, regardless of its number of sites. Cheap cuts are made
in the *site* set, not in the mark set. All tests on a child use the original
marks whose entire support is in that child. The difference of the quadratic
potentials at a split pays for the crossing marks; the hereditary cap pays for
the marks in discarded small sets. No finiteness of either ambient type is needed.

* `decompose` gives expanding blocks above a real size threshold and a bound
  on the actual finset of lost marks. `Blocks.card_le` bounds the piece count.
* `Blocks.stays_iff` tracks a shared incidence. `Expands.min_degree`,
  `Expands.color_cut`, and `Expands.min_degree_pure` apply to original marks.
* `Blocks.bottom_piece` finds many participating bottom sites in one block.
* `decompose_rankTiles` supplies the blocks and a global bill for valid rank
  tiles only, using integer quotients on both inclusive rank axes.
-/

noncomputable section

namespace Erdos104.ExpandTile

open Finset
open scoped Classical

variable {E V : Type*}

/-- Original marks wholly supported in `U`. -/
def internal (H : Finset E) (supp : E → Finset V) (U : Finset V) : Finset E :=
  H.filter fun e => supp e ⊆ U

/-- Internal marks with at least one site on each side of the cut. -/
def crossing (H : Finset E) (supp : E → Finset V) (U A : Finset V) : Finset E :=
  (internal H supp U).filter fun e =>
    (∃ v ∈ supp e, v ∈ A) ∧ ∃ w ∈ supp e, w ∈ U \ A

/-- Expansion with respect to the original marks in the tile. -/
def Expands (H : Finset E) (supp : E → Finset V) (α : ℝ) (U : Finset V) : Prop :=
  ∀ A ⊆ U, α * A.card * (U \ A).card ≤ (crossing H supp U A).card

/-- Marks of `H` not wholly supported in any retained block. -/
def lost (H : Finset E) (supp : E → Finset V) (P : Finset (Finset V)) : Finset E :=
  H.filter fun e => ¬∃ U ∈ P, supp e ⊆ U

/-- The only density assumption used in the decomposition. -/
def Cap (H : Finset E) (supp : E → Finset V) (T : Finset V) (K : ℝ) : Prop :=
  ∀ U ⊆ T, ((internal H supp U).card : ℝ) ≤ K * U.card ^ 2

/-- A packing, not necessarily a covering: small sets can be discarded. -/
structure Blocks (H : Finset E) (supp : E → Finset V) (T : Finset V)
    (α b : ℝ) (P : Finset (Finset V)) : Prop where
  sub : ∀ U ∈ P, U ⊆ T
  disj : (P : Set (Finset V)).PairwiseDisjoint id
  nonempty : ∀ U ∈ P, U.Nonempty
  large : ∀ U ∈ P, b ≤ (U.card : ℝ)
  expands : ∀ U ∈ P, Expands H supp α U

@[simp] lemma mem_internal {H : Finset E} {supp : E → Finset V} {U : Finset V} {e : E} :
    e ∈ internal H supp U ↔ e ∈ H ∧ supp e ⊆ U := mem_filter

@[simp] lemma mem_lost {H : Finset E} {supp : E → Finset V} {P : Finset (Finset V)} {e : E} :
    e ∈ lost H supp P ↔ e ∈ H ∧ ¬∃ U ∈ P, supp e ⊆ U := mem_filter

private lemma loss_split (H : Finset E) (supp : E → Finset V) (T A : Finset V)
    (P Q : Finset (Finset V)) :
    (lost (internal H supp T) supp (P ∪ Q)).card ≤
      (lost (internal H supp A) supp P).card +
      (lost (internal H supp (T \ A)) supp Q).card + (crossing H supp T A).card := by
  let X := lost (internal H supp A) supp P
  let Y := lost (internal H supp (T \ A)) supp Q
  let Z := crossing H supp T A
  have incl : lost (internal H supp T) supp (P ∪ Q) ⊆ (X ∪ Y) ∪ Z := by
    intro e he
    obtain ⟨het,hno⟩ := mem_lost.mp he
    obtain ⟨hH,hT⟩ := mem_internal.mp het
    by_cases hA : supp e ⊆ A
    · exact mem_union_left _ (mem_union_left _ (mem_lost.mpr
        ⟨mem_internal.mpr ⟨hH,hA⟩, fun ⟨u,hu,hs⟩ => hno ⟨u,mem_union_left _ hu,hs⟩⟩))
    by_cases hB : supp e ⊆ T \ A
    · exact mem_union_left _ (mem_union_right _ (mem_lost.mpr
        ⟨mem_internal.mpr ⟨hH,hB⟩, fun ⟨u,hu,hs⟩ => hno ⟨u,mem_union_right _ hu,hs⟩⟩))
    obtain ⟨v,hv,hnv⟩ := not_subset.mp hB
    obtain ⟨w,hw,hnw⟩ := not_subset.mp hA
    exact mem_union_right _ (mem_filter.mpr ⟨het, ⟨v,hv,by
      by_contra h
      exact hnv (mem_sdiff.mpr ⟨hT hv,h⟩)⟩, ⟨w,hw,mem_sdiff.mpr ⟨hT hw,hnw⟩⟩⟩)
  exact (card_le_card incl).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le X Y) Z.card))

private lemma blocks_split {H : Finset E} {supp : E → Finset V} {T A : Finset V}
    {P Q : Finset (Finset V)} {α b : ℝ} (hAT : A ⊆ T)
    (p : Blocks H supp A α b P) (q : Blocks H supp (T \ A) α b Q) :
    Blocks H supp T α b (P ∪ Q) where
  sub U hU := (mem_union.mp hU).elim (fun h => (p.sub U h).trans hAT)
    (fun h => (q.sub U h).trans sdiff_subset)
  disj := by
    rw [coe_union]
    exact p.disj.union q.disj fun i hi j hj _ =>
      Disjoint.mono (p.sub i hi) (q.sub j hj) disjoint_sdiff
  nonempty U hU := (mem_union.mp hU).elim (p.nonempty U) (q.nonempty U)
  large U hU := (mem_union.mp hU).elim (p.large U) (q.large U)
  expands U hU := (mem_union.mp hU).elim (p.expands U) (q.expands U)

private theorem decompose_internal (H : Finset E) (supp : E → Finset V) (T : Finset V)
    {α b K : ℝ} (hα : 0 ≤ α) (hb : 0 ≤ b) (hK : 0 ≤ K) (cap : Cap H supp T K) :
    ∃ P, Blocks H supp T α b P ∧ ((lost (internal H supp T) supp P).card : ℝ) ≤
      α / 2 * T.card ^ 2 + K * b * T.card := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases small : (T.card : ℝ) < b ∨ T = ∅
    · have hsize : (T.card : ℝ) ≤ b := small.elim le_of_lt (fun h => by simpa [h] using hb)
      refine ⟨∅, ⟨by simp, by simp, by simp, by simp, by simp⟩, ?_⟩
      rw [show lost (internal H supp T) supp ∅ = internal H supp T from by simp [lost]]
      calc
        _ ≤ K * T.card ^ 2 := (cap T Subset.rfl)
        _ = K * T.card * T.card := by ring
        _ ≤ K * b * T.card := by gcongr
        _ ≤ _ := le_add_of_nonneg_left (by positivity : 0 ≤ α / 2 * (T.card : ℝ) ^ 2)
    have hnT : T.Nonempty := nonempty_iff_ne_empty.mpr (fun h => small (Or.inr h))
    have hbig : b ≤ (T.card : ℝ) := le_of_not_gt (fun h => small (Or.inl h))
    by_cases ok : Expands H supp α T
    · refine ⟨{T}, ⟨by simp, by simp, by simpa using hnT, by simpa using hbig,
          by simpa using ok⟩, ?_⟩
      have hzero : lost (internal H supp T) supp {T} = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro e he
        obtain ⟨het,hno⟩ := mem_lost.mp he
        exact hno ⟨T,mem_singleton_self T,(mem_internal.mp het).2⟩
      rw [hzero, card_empty, Nat.cast_zero]; positivity
    unfold Expands at ok
    push Not at ok
    obtain ⟨A,hAT,cheap⟩ := ok
    let B := T \ A
    have hadd : B.card + A.card = T.card := card_sdiff_add_card_eq_card hAT
    have hAc : 0 < A.card := by
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h] at cheap
      norm_num at cheap
      exact cheap.not_ge (Nat.cast_nonneg _)
    have hBc : 0 < B.card := by
      change (_ : ℝ) < α * A.card * B.card at cheap
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h] at cheap
      norm_num at cheap
      exact cheap.not_ge (Nat.cast_nonneg _)
    have hAB : (A.card : ℝ) + B.card = T.card := by exact_mod_cast (by omega : A.card + B.card = T.card)
    have hAs : A ⊂ T := Finset.ssubset_iff_subset_ne.mpr ⟨hAT, fun h => by rw [h] at hadd; omega⟩
    have hBT : B ⊆ T := sdiff_subset
    have hBs : B ⊂ T := Finset.ssubset_iff_subset_ne.mpr ⟨hBT, fun h => by rw [h] at hadd; omega⟩
    obtain ⟨P,hP,lP⟩ := ih A hAs (fun U hu => cap U (hu.trans hAT))
    obtain ⟨Q,hQ,lQ⟩ := ih B hBs (fun U hu => cap U (hu.trans hBT))
    refine ⟨P ∪ Q,blocks_split hAT hP hQ,?_⟩
    -- The two linear small-block allowances add exactly. The drop in
    -- quadratic potential is α|A||B|, strictly more than the cost of this cut.
    have split := loss_split H supp T A P Q
    calc
      _ ≤ ((lost (internal H supp A) supp P).card : ℝ) +
          (lost (internal H supp B) supp Q).card + (crossing H supp T A).card := by exact_mod_cast split
      _ ≤ (α / 2 * A.card ^ 2 + K * b * A.card) + (α / 2 * B.card ^ 2 + K * b * B.card) +
          α * A.card * B.card := add_le_add (add_le_add lP lQ) cheap.le
      _ = _ := by rw [← hAB]; ring

/-- Finite recursive cheap-cut decomposition. The thresholds are real; no
rounding, minimum block cardinality convention, or positivity of `α` is needed. -/
theorem decompose (H : Finset E) (supp : E → Finset V) (T : Finset V) {α b K : ℝ}
    (hα : 0 ≤ α) (hb : 0 ≤ b) (hK : 0 ≤ K) (within : ∀ e ∈ H, supp e ⊆ T)
    (cap : Cap H supp T K) : ∃ P, Blocks H supp T α b P ∧
      ((lost H supp P).card : ℝ) ≤ α / 2 * T.card ^ 2 + K * b * T.card := by
  obtain ⟨P,hP,h⟩ := decompose_internal H supp T hα hb hK cap
  rw [show internal H supp T = H from filter_true_of_mem within] at h
  exact ⟨P,hP,h⟩

variable {H : Finset E} {supp : E → Finset V} {T U W : Finset V}
    {α b K : ℝ} {P : Finset (Finset V)}

/-- Total size of the retained blocks, with no site counted twice. -/
lemma Blocks.sum_card (p : Blocks H supp T α b P) : ∑ U ∈ P, U.card ≤ T.card := calc
  _ = (P.biUnion id).card := (card_biUnion p.disj).symm
  _ ≤ _ := card_le_card (biUnion_subset_iff_forall_subset.mpr p.sub)

/-- Packing bound without division, including `b = 0`. -/
lemma Blocks.card_mul (p : Blocks H supp T α b P) : (P.card : ℝ) * b ≤ T.card := calc
  _ = ∑ _U ∈ P, b := by simp
  _ ≤ ∑ U ∈ P, (U.card : ℝ) := sum_le_sum p.large
  _ ≤ _ := by exact_mod_cast p.sum_card

lemma Blocks.card_le (p : Blocks H supp T α b P) (hb : 0 < b) : (P.card : ℝ) ≤ T.card / b :=
  (le_div_iff₀ hb).mpr p.card_mul

/-- Pass a global cap to a tile fiber or any smaller family and site set. -/
lemma Cap.mono (cap : Cap H supp T K) {G : Finset E} {S : Finset V} (hG : G ⊆ H) (hS : S ⊆ T) :
    Cap G supp S K := by
  intro U hU
  have sub : internal G supp U ⊆ internal H supp U := by
    intro e he
    exact mem_internal.mpr ⟨hG (mem_internal.mp he).1,(mem_internal.mp he).2⟩
  exact (show ((internal G supp U).card : ℝ) ≤ (internal H supp U).card by
    exact_mod_cast card_le_card sub).trans (cap U (hU.trans hS))

/-- A separate nonempty-support hypothesis is unnecessary under the cap at `∅`. -/
lemma Cap.support_nonempty (cap : Cap H supp T K) {e : E} (he : e ∈ H) : (supp e).Nonempty := by
  by_contra hs
  have hi : e ∈ internal H supp ∅ := mem_internal.mpr ⟨he,(not_nonempty_iff_eq_empty.mp hs).le⟩
  have h := cap ∅ (empty_subset _)
  simp only [card_empty, Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), mul_zero] at h
  exact h.not_gt (by exact_mod_cast card_pos.mpr ⟨e,hi⟩)

lemma Blocks.eq_of_common_site (p : Blocks H supp T α b P) (hU : U ∈ P) (hW : W ∈ P)
    {v : V} (hv : v ∈ U) (hw : v ∈ W) : U = W := by
  by_contra h
  exact disjoint_left.mp (p.disj hU hW h) hv hw

/-- A non-lost mark incident to an old site of `U` stays entirely in `U`. -/
theorem Blocks.stays_iff (p : Blocks H supp T α b P) (hU : U ∈ P)
    {e : E} (he : e ∈ H) {v : V} (hv : v ∈ U) (hve : v ∈ supp e) :
    e ∉ lost H supp P ↔ supp e ⊆ U := by
  have iff' : e ∉ lost H supp P ↔ ∃ W ∈ P, supp e ⊆ W := by simp [he]
  rw [iff']
  constructor
  · rintro ⟨W,hW,hs⟩
    rwa [p.eq_of_common_site hW hU (hs hve) hv] at hs
  · exact fun hs => ⟨U,hU,hs⟩

lemma Blocks.unique_home (p : Blocks H supp T α b P) {e : E} (he : e ∈ H)
    (hs : (supp e).Nonempty) (keep : e ∉ lost H supp P) : ∃! U, U ∈ P ∧ supp e ⊆ U := by
  obtain ⟨v,hv⟩ := hs
  obtain ⟨U,hU,hu⟩ : ∃ U ∈ P, supp e ⊆ U := by simpa [he] using keep
  exact ⟨U,⟨hU,hu⟩,fun W ⟨hW,hw⟩ => p.eq_of_common_site hW hU (hw hv) (hu hv)⟩

/-- The internal marks incident to a fixed site. -/
def incident (H : Finset E) (supp : E → Finset V) (U : Finset V) (v : V) : Finset E :=
  (internal H supp U).filter fun e => v ∈ supp e

lemma Expands.min_degree (exp : Expands H supp α U) {v : V} (hv : v ∈ U) :
    α * ((U.card : ℝ) - 1) ≤ (incident H supp U v).card := by
  have h := exp {v} (singleton_subset_iff.mpr hv)
  rw [card_singleton, Nat.cast_one, mul_one, sdiff_singleton_eq_erase, cast_card_erase_of_mem hv] at h
  have sub : crossing H supp U {v} ⊆ incident H supp U v := by
    intro e he
    obtain ⟨hI,⟨w,hw,hwv⟩,_⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨hI, mem_singleton.mp hwv ▸ hw⟩
  exact h.trans (by exact_mod_cast card_le_card sub)

/-- For `b = γR ≥ 2`, each site has original internal degree at least `αγR/2`. -/
lemma Blocks.min_degree_half (p : Blocks H supp T α b P) (hα : 0 ≤ α) (hb : 2 ≤ b)
    (hU : U ∈ P) {v : V} (hv : v ∈ U) : α * b / 2 ≤ (incident H supp U v).card := calc
  _ = α * (b / 2) := by ring
  _ ≤ α * ((U.card : ℝ) - 1) := mul_le_mul_of_nonneg_left (by linarith [p.large U hU]) hα
  _ ≤ _ := (p.expands U hU).min_degree hv

/-- Both signs of any site predicate occur on the same mark. -/
def mixed (H : Finset E) (supp : E → Finset V) (C : V → Prop) : Finset E :=
  H.filter fun e => (∃ v ∈ supp e, C v) ∧ ∃ w ∈ supp e, ¬C w

@[simp] lemma mem_mixed {C : V → Prop} {e : E} : e ∈ mixed H supp C ↔
    e ∈ H ∧ (∃ v ∈ supp e, C v) ∧ ∃ w ∈ supp e, ¬C w := mem_filter

/-- The expansion test on a field-membership cut, or any other predicate. -/
lemma Expands.color_cut (exp : Expands H supp α U) (C : V → Prop) [DecidablePred C] :
    α * (U.filter C).card * (U.filter fun v => ¬C v).card ≤
      (mixed (internal H supp U) supp C).card := by
  have h := exp (U.filter C) (filter_subset ..)
  have hside : U \ U.filter C = U.filter (fun v => ¬C v) := by
    ext w; by_cases hw : w ∈ U <;> simp [hw]
  rw [hside] at h
  have sub : crossing H supp U (U.filter C) ⊆ mixed (internal H supp U) supp C := by
    intro e he
    obtain ⟨hi,⟨v,hv,hv'⟩,w,hw,hw'⟩ := mem_filter.mp he
    rw [hside] at hw'
    exact mem_mixed.mpr ⟨hi,⟨v,hv,(mem_filter.mp hv').2⟩,w,hw,(mem_filter.mp hw').2⟩
  exact h.trans (by exact_mod_cast card_le_card sub)

/-- Codegrees count marks (including coincident supports), not support sets. -/
def pairMarks (H : Finset E) (supp : E → Finset V) (v w : V) :=
  H.filter fun e => v ∈ supp e ∧ w ∈ supp e

/-- With a fixed pair cap, each outside site costs at most `D` incident marks
at this particular pin. Take `C` or its negation to retain either sign. -/
lemma Expands.min_degree_pure (exp : Expands H supp α U) (C : V → Prop) [DecidablePred C]
    {v : V} (hv : v ∈ U) (hc : C v) {D : ℝ}
    (pairs : ∀ w ∈ U, w ≠ v → ((pairMarks H supp v w).card : ℝ) ≤ D) :
    α * ((U.card : ℝ) - 1) - D * (U.filter fun w => ¬C w).card ≤
      (incident H supp (U.filter C) v).card := by
  let S := U.filter fun w => ¬C w
  let pureMarks := incident H supp (U.filter C) v
  let links := pairMarks H supp v
  have sub : incident H supp U v ⊆ pureMarks ∪ S.biUnion links := by
    intro e he
    obtain ⟨hi,hv'⟩ := mem_filter.mp he
    obtain ⟨hH,hU⟩ := mem_internal.mp hi
    by_cases hs : supp e ⊆ U.filter C
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_internal.mpr ⟨hH,hs⟩,hv'⟩)
    obtain ⟨w,hw,hno⟩ := not_subset.mp hs
    have hcw : ¬C w := fun h => hno (mem_filter.mpr ⟨hU hw,h⟩)
    exact mem_union_right _ (mem_biUnion.mpr
      ⟨w,mem_filter.mpr ⟨hU hw,hcw⟩,mem_filter.mpr ⟨hH,hv',hw⟩⟩)
  have linkCount : (S.biUnion links).card ≤ ∑ w ∈ S, (links w).card := card_biUnion_le
  have hcount := (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left linkCount _))
  have hcost : ∑ w ∈ S, ((links w).card : ℝ) ≤ S.card * D := by
    simpa only [nsmul_eq_mul] using S.sum_le_card_nsmul (fun w => ((links w).card : ℝ)) D
      (fun w hw => pairs w (mem_filter.mp hw).1 (fun h => (mem_filter.mp hw).2 (h ▸ hc)))
  have hcount' : ((incident H supp U v).card : ℝ) ≤ pureMarks.card + ∑ w ∈ S, ((links w).card : ℝ) :=
    by exact_mod_cast hcount
  change _ - D * S.card ≤ pureMarks.card
  linarith [exp.min_degree hv]

/-- The hereditary cap follows from a pair cap if each mark has two distinct sites.
`K` may be real; no bound on the full support size is required. -/
theorem cap_of_pairs (H : Finset E) (supp : E → Finset V) (T : Finset V) {K : ℝ}
    (hK : 0 ≤ K) (two : ∀ e ∈ H, ∃ v ∈ supp e, ∃ w ∈ supp e, v ≠ w)
    (pairs : ∀ v ∈ T, ∀ w ∈ T, v ≠ w → ((pairMarks H supp v w).card : ℝ) ≤ K) :
    Cap H supp T K := by
  intro U hU
  let f := fun z : V × V => pairMarks H supp z.1 z.2
  have sub : internal H supp U ⊆ U.offDiag.biUnion f := by
    intro e he
    obtain ⟨he,hI⟩ := mem_internal.mp he
    obtain ⟨v,hv,w,hw,hvw⟩ := two e he
    exact mem_biUnion.mpr ⟨(v,w),mem_offDiag.mpr ⟨hI hv,hI hw,hvw⟩,mem_filter.mpr ⟨he,hv,hw⟩⟩
  have hcount : (internal H supp U).card ≤ ∑ z ∈ U.offDiag, (f z).card :=
    (card_le_card sub).trans card_biUnion_le
  have hsize : (U.offDiag.card : ℝ) ≤ (U.card : ℝ)^2 := by
    exact_mod_cast (by rw [offDiag_card, sq]; exact Nat.sub_le .. : U.offDiag.card ≤ U.card ^ 2)
  calc
    ((internal H supp U).card : ℝ) ≤ ∑ z ∈ U.offDiag, ((f z).card : ℝ) := by exact_mod_cast hcount
    _ ≤ U.offDiag.card * K := by
      simpa only [nsmul_eq_mul] using U.offDiag.sum_le_card_nsmul (fun z => ((f z).card : ℝ)) K
        (fun z hz => pairs z.1 (hU (mem_offDiag.mp hz).1) z.2 (hU (mem_offDiag.mp hz).2.1) (mem_offDiag.mp hz).2.2)
    _ ≤ _ := by rw [mul_comm]; gcongr

variable {B : Finset E}

/-- Count retained marks, without assigning an owner or counting a mark twice. -/
def kept (H : Finset E) (supp : E → Finset V) (P : Finset (Finset V)) :=
  P.biUnion (internal H supp)

lemma kept_eq_sdiff_lost [DecidableEq E] (H : Finset E) (supp : E → Finset V) (P : Finset (Finset V)) :
    kept H supp P = H \ lost H supp P := by
  ext e
  by_cases he : e ∈ H <;> simp [kept,he]

/-- Cap evaluated just on the sites participating in a subfamily of marks. -/
lemma Cap.participants [DecidableEq V] (cap : Cap H supp T K) (sub : B ⊆ H) (within : ∀ e ∈ B, supp e ⊆ T) :
    (B.card : ℝ) ≤ K * (B.biUnion supp).card ^ 2 := by
  refine le_trans ?_ (cap _ (biUnion_subset_iff_forall_subset.mpr within))
  exact_mod_cast card_le_card (show B ⊆ internal H supp (B.biUnion supp) from fun e he =>
    mem_internal.mpr ⟨sub he, fun _ hw => mem_biUnion.mpr ⟨e,he,hw⟩⟩)

/-- If `m` bottom marks (real lower bound) are retained in this tile, one
single large block carries at least `m γ / L` of these very marks. Its indicated
sites participate in those marks, not just elsewhere in the large block. -/
theorem Blocks.bottom_piece [DecidableEq V] (B : Finset E) {L R γ m : ℝ} (p : Blocks H supp T α (γ * R) P)
    (sub : B ⊆ H) (cap : Cap H supp T K) (load : (T.card : ℝ) ≤ L * R)
    (hR : 0 < R) (hγ : 0 ≤ γ) (hL : 0 < L) (hK : 0 < K)
    (hm : 0 < m) (mass : m ≤ (kept B supp P).card) : ∃ U ∈ P,
      m * γ / L ≤ (internal B supp U).card ∧
      Real.sqrt (m * γ / (K * L)) ≤ ((internal B supp U).biUnion supp).card := by
  have hP : P.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h] at mass
    simp [kept] at mass
    exact hm.not_ge mass
  let f := fun U => (internal B supp U).card
  obtain ⟨U,hU,hmax⟩ := exists_max_image P f hP
  have hcount : (kept B supp P).card ≤ P.card * f U :=
    card_biUnion_le_card_mul P (internal B supp) (f U) hmax
  have hpack : (P.card : ℝ) * γ ≤ L := by
    apply le_of_mul_le_mul_right (a := R) _ hR
    rw [mul_assoc]
    exact p.card_mul.trans load
  have hmγ : m * γ ≤ (f U : ℝ) * L := calc
    _ ≤ ((P.card : ℝ) * f U) * γ :=
      mul_le_mul_of_nonneg_right (mass.trans (by exact_mod_cast hcount)) hγ
    _ = ((P.card : ℝ) * γ) * f U := by ring
    _ ≤ L * f U := mul_le_mul_of_nonneg_right hpack (Nat.cast_nonneg _)
    _ = _ := mul_comm ..
  have hpart : (f U : ℝ) ≤ K * ((internal B supp U).biUnion supp).card ^ 2 :=
    cap.participants (fun _ he => sub (mem_internal.mp he).1) (fun _ he => (mem_internal.mp he).2.trans (p.sub U hU))
  refine ⟨U,hU,(div_le_iff₀ hL).mpr hmγ, Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _,?_⟩⟩
  apply (div_le_iff₀ (mul_pos hK hL)).mpr
  calc
    _ ≤ _ := hmγ
    _ ≤ (K * ((internal B supp U).biUnion supp).card ^ 2) * L := mul_le_mul_of_nonneg_right hpart hL.le
    _ = _ := by ring

variable {I : Type*}

/-- Union of losses in the specified valid tiles ONLY. In particular other
(typically overloaded) tiles do not contribute any bad mark. -/
def topBad (valid : Finset I) (H : I → Finset E) (supp : E → Finset V)
    (P : I → Finset (Finset V)) := valid.biUnion fun i => lost (H i) supp (P i)

/-- On a valid tile, a mark outside `topBad` that hits an old block stays there. -/
lemma stays_of_not_topBad {valid : Finset I} {fam : I → Finset E} {i : I} (hi : i ∈ valid)
    {pieces : I → Finset (Finset V)} (p : Blocks (fam i) supp T α b (pieces i)) (hU : U ∈ pieces i)
    {e : E} (he : e ∈ fam i) (good : e ∉ topBad valid fam supp pieces)
    {v : V} (hv : v ∈ U) (hve : v ∈ supp e) : supp e ⊆ U :=
  (p.stays_iff hU he hv hve).mp (fun h => good (mem_biUnion.mpr ⟨i,hi,h⟩))

/-- Sum the loss bill over valid tiles. Even overlapping lists of tile marks
suffice for this upper bound; rank fibers below give an actual partition. -/
theorem topBad_bound (valid : Finset I) (H : I → Finset E) (supp : E → Finset V)
    (T : I → Finset V) (P : I → Finset (Finset V)) {α b K L R n : ℝ}
    (hα : 0 ≤ α) (hb : 0 ≤ b) (hK : 0 ≤ K) (hL : 0 ≤ L) (hR : 0 < R)
    (tiles : (valid.card : ℝ) ≤ (n / R + 1)^2)
    (load : ∀ i ∈ valid, ((T i).card : ℝ) ≤ L * R)
    (bill : ∀ i ∈ valid, ((lost (H i) supp (P i)).card : ℝ) ≤
        α / 2 * (T i).card ^ 2 + K * b * (T i).card) :
    ((topBad valid H supp P).card : ℝ) ≤ (α * L^2 / 2 + K * b / R * L) * (n + R)^2 := by
  let C := α * L^2 / 2 + K * b / R * L
  have cost : ∀ i ∈ valid, ((lost (H i) supp (P i)).card : ℝ) ≤ C * R^2 := by
    intro i hi
    calc
      _ ≤ _ := bill i hi
      _ ≤ α / 2 * (L * R)^2 + K * b * (L * R) := by gcongr <;> exact load i hi
      _ = C * R^2 := by dsimp [C]; field_simp
  have hsum : (topBad valid H supp P).card ≤ ∑ i ∈ valid, (lost (H i) supp (P i)).card := card_biUnion_le
  have hC : 0 ≤ C := by dsimp [C]; positivity
  calc
    ((topBad valid H supp P).card : ℝ) ≤ ∑ i ∈ valid, ((lost (H i) supp (P i)).card : ℝ) := by exact_mod_cast hsum
    _ ≤ valid.card * (C * R^2) := by simpa only [nsmul_eq_mul] using valid.sum_le_card_nsmul _ _ cost
    _ ≤ (n / R + 1)^2 * (C * R^2) := mul_le_mul_of_nonneg_right tiles (by positivity)
    _ = C * (n + R)^2 := by field_simp

/-- Actual integer quotient tile of a rank pair. -/
def tileId (R : ℕ) (p : ℕ × ℕ) : ℕ × ℕ := (p.1 / R, p.2 / R)

/-- Tile indices in the inclusive rank grid `[0,n]²`; includes the last boundary tile. -/
def rankTiles (n R : ℕ) := range (n / R + 1) ×ˢ range (n / R + 1)

/-- The disjoint mark fiber for a tile id. -/
def fiber (H : Finset E) (loc : E → ℕ × ℕ) (R : ℕ) (i : ℕ × ℕ) :=
  H.filter fun e => tileId R (loc e) = i

/-- The global bad-mark test is exactly the local lost-mark test in the
mark's own valid fiber (and is false in invalid fibers). -/
@[simp] lemma mem_topBad_fiber {loc : E → ℕ × ℕ} {R : ℕ} {valid : Finset (ℕ × ℕ)}
    {pieces : ℕ × ℕ → Finset (Finset V)} {e : E} :
    e ∈ topBad valid (fiber H loc R) supp pieces ↔ e ∈ H ∧ tileId R (loc e) ∈ valid ∧
      ¬∃ U ∈ pieces (tileId R (loc e)), supp e ⊆ U := by
  constructor
  · intro h
    obtain ⟨i,hi,hl⟩ := mem_biUnion.mp h
    obtain ⟨hf,hno⟩ := mem_lost.mp hl
    obtain ⟨hH,heq⟩ := mem_filter.mp hf
    exact ⟨hH,heq ▸ hi,heq ▸ hno⟩
  · rintro ⟨hH,hi,hno⟩
    exact mem_biUnion.mpr ⟨_,hi,mem_lost.mpr ⟨mem_filter.mpr ⟨hH,rfl⟩,hno⟩⟩

lemma tileId_mem {p : ℕ × ℕ} {n : ℕ} (R : ℕ) (hx : p.1 ≤ n) (hy : p.2 ≤ n) :
    tileId R p ∈ rankTiles n R := by
  simp only [tileId,rankTiles,mem_product,mem_range,Nat.lt_succ_iff]
  exact ⟨Nat.div_le_div_right hx, Nat.div_le_div_right hy⟩

lemma fiber_disjoint (H : Finset E) (loc : E → ℕ × ℕ) (R : ℕ) {i j : ℕ × ℕ} (h : i ≠ j) :
    Disjoint (fiber H loc R i) (fiber H loc R j) :=
  disjoint_left.mpr fun _ hi hj => h ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)

lemma rankTiles_cover (H : Finset E) (loc : E → ℕ × ℕ) {n R : ℕ}
    (bounded : ∀ e ∈ H, (loc e).1 ≤ n ∧ (loc e).2 ≤ n) :
    (rankTiles n R).biUnion (fiber H loc R) = H := by
  apply Subset.antisymm
  · exact biUnion_subset_iff_forall_subset.mpr fun _ _ => filter_subset ..
  · intro e he
    exact mem_biUnion.mpr ⟨_,tileId_mem R (bounded e he).1 (bounded e he).2,mem_filter.mpr ⟨he,rfl⟩⟩

lemma card_rankTiles (n R : ℕ) : (rankTiles n R).card = (n / R + 1)^2 := by simp [rankTiles,sq]

/-- Decompose each valid rank tile and total the loss in just those tiles. `b`
is the absolute site threshold: for `b = γR` the second coefficient is `KγL`.
`T i` can include unmarked path labels if the calling chart counts them. -/
theorem decompose_rankTiles (H : Finset E) (supp : E → Finset V) (loc : E → ℕ × ℕ)
    (valid : Finset (ℕ × ℕ)) (T : ℕ × ℕ → Finset V) {n R : ℕ} {α b K L : ℝ}
    (hα : 0 ≤ α) (hb : 0 ≤ b) (hK : 0 ≤ K) (hL : 0 ≤ L) (hR : 0 < R)
    (ids : valid ⊆ rankTiles n R) (load : ∀ i ∈ valid, ((T i).card : ℝ) ≤ L * R)
    (within : ∀ i ∈ valid, ∀ e ∈ fiber H loc R i, supp e ⊆ T i)
    (cap : ∀ i ∈ valid, Cap (fiber H loc R i) supp (T i) K) :
    ∃ P : ℕ × ℕ → Finset (Finset V),
      (∀ i ∈ valid, Blocks (fiber H loc R i) supp (T i) α b (P i) ∧
        ((lost (fiber H loc R i) supp (P i)).card : ℝ) ≤ α / 2 * (T i).card ^ 2 + K * b * (T i).card) ∧
      ((topBad valid (fiber H loc R) supp P).card : ℝ) ≤
        (α * L^2 / 2 + K * b / R * L) * (n + (R : ℝ))^2 := by
  have hex : ∀ i, ∃ P, i ∈ valid → Blocks (fiber H loc R i) supp (T i) α b P ∧
      ((lost (fiber H loc R i) supp P).card : ℝ) ≤ α / 2 * (T i).card ^ 2 + K * b * (T i).card := by
    intro i
    by_cases hi : i ∈ valid
    · obtain ⟨P,hP⟩ := decompose _ supp (T i) hα hb hK (within i hi) (cap i hi)
      exact ⟨P,fun _ => hP⟩
    · exact ⟨∅,fun h => (hi h).elim⟩
  choose P hP using hex
  refine ⟨P,hP,topBad_bound valid _ supp T P hα hb hK hL (by exact_mod_cast hR) ?_ load
    (fun i hi => (hP i hi).2)⟩
  calc
    (valid.card : ℝ) ≤ ((rankTiles n R).card : ℝ) := by exact_mod_cast card_le_card ids
    _ = ((↑(n / R) : ℝ) + 1)^2 := by rw [card_rankTiles]; push_cast; rfl
    _ ≤ _ := by gcongr; exact Nat.cast_div_le

end Erdos104.ExpandTile
