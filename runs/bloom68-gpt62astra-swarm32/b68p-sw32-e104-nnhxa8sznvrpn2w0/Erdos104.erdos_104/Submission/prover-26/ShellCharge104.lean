import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Pairwise
import Mathlib.Data.Real.Basic

/-!
# Finite charges for a shell of labels

`L` and `B` are the defective labels and the bad tokens of **one** ball. No metric
on either type is required. Marks are counted as marks, not as components or tokens.

* `charge_of_relation` uses label degrees; `charge_of_witness_map` uses fibers of a
  map on witness pairs. Both give constant `J` when the load bounds all uses.
* `charge_defects` turns a shortage of radial predecessors among distinct candidate
  marks into sibling charges. A token may also be a length witness; disjointness of
  the length families costs just one additional use of the token.
* `MinReps` records the true minimum radius and its attaining component.
  `MinReps.few_component_marks` transfers a true-label predecessor shortage to that
  component, with distinctness required only within each individual star.
-/

namespace ShellCharge104

variable {Label Token Mark Component : Type*}

/-- Candidate marks which fail the supplied radial predecessor test. -/
def failedMarks (A : Finset Mark) (P : Mark → Prop) [DecidablePred P] : Finset Mark :=
  A.filter fun w => ¬ P w

@[simp] theorem mem_failedMarks {A : Finset Mark} {P : Mark → Prop} [DecidablePred P] {w : Mark} :
    w ∈ failedMarks A P ↔ w ∈ A ∧ ¬ P w := Finset.mem_filter

/-- The strict shortage actually leaves *more* than `K` failing marks. -/
theorem lt_card_failedMarks {K : ℕ} {A : Finset Mark} {P : Mark → Prop} [DecidablePred P]
    (hmany : 2 * K ≤ A.card) (hfew : (A.filter P).card < K) :
    K < (failedMarks A P).card := by
  have h := Finset.card_filter_add_card_filter_not (s := A) P
  unfold failedMarks
  omega

/-- A finite set of exactly `K` distinct failed witnesses, if a subsequent construction
wants to choose witnesses rather than charge the whole complement. -/
theorem exists_failed_witnesses {K : ℕ} {A : Finset Mark} {P : Mark → Prop} [DecidablePred P]
    (hmany : 2 * K ≤ A.card) (hfew : (A.filter P).card < K) :
    ∃ F ⊆ A, F.card = K ∧ ∀ w ∈ F, ¬ P w := by
  obtain ⟨F, hF, hcard⟩ := Finset.exists_subset_card_eq (lt_card_failedMarks hmany hfew).le
  exact ⟨F, fun _ hw => (mem_failedMarks.mp (hF hw)).1, hcard,
    fun _ hw => (mem_failedMarks.mp (hF hw)).2⟩

/-- Sibling tokens actually assigned to failed candidate marks (one label at a time). -/
def siblingTokens [DecidableEq Token] (A : Finset Mark) (P : Mark → Prop) [DecidablePred P]
    (Φ : Mark → Token) : Finset Token := (failedMarks A P).image Φ

@[simp] theorem mem_siblingTokens [DecidableEq Token] {A : Finset Mark} {P : Mark → Prop}
    [DecidablePred P] {Φ : Mark → Token}
    {b : Token} : b ∈ siblingTokens A P Φ ↔ ∃ w ∈ A, ¬ P w ∧ Φ w = b := by
  simp [siblingTokens, and_assoc]

/-- Injectivity is local: it is needed only on the failed marks of this one label. -/
theorem le_card_siblingTokens [DecidableEq Token] {K : ℕ} {A : Finset Mark} {P : Mark → Prop}
    [DecidablePred P] {Φ : Mark → Token}
    (hmany : 2 * K ≤ A.card) (hfew : (A.filter P).card < K)
    (hinj : Set.InjOn Φ (failedMarks A P)) : K ≤ (siblingTokens A P Φ).card := by
  rw [siblingTokens, Finset.card_image_of_injOn hinj]
  exact (lt_card_failedMarks hmany hfew).le

/-- Double count label-token incidences restricted to `L` and `B`. The load `J` in
this version is for *all* charges together. -/
theorem charge_of_relation {L : Finset Label} {B : Finset Token} {K J : ℕ}
    (R : Label → Token → Prop) [∀ l b, Decidable (R l b)]
    (hleft : ∀ l ∈ L, K ≤ (B.filter (R l)).card)
    (hright : ∀ b ∈ B, (L.filter (fun l => R l b)).card ≤ J) :
    K * L.card ≤ J * B.card := by
  simpa only [Nat.mul_comm L.card K, Nat.mul_comm B.card J] using
    Finset.card_mul_le_card_mul R hleft hright

/-- Multigraph form: if the bound `J` is on *witness pairs* per token rather than
labels per token, different marks of one label may even map to the same token. -/
theorem charge_of_witness_map [DecidableEq Token] {L : Finset Label} {B : Finset Token}
    {K J : ℕ} (W : Label → Finset Mark) (Φ : Label → Mark → Token)
    (hmany : ∀ l ∈ L, K ≤ (W l).card)
    (hB : ∀ l ∈ L, ∀ w ∈ W l, Φ l w ∈ B)
    (hload : ∀ b ∈ B, ((L.sigma W).filter (fun lw => Φ lw.1 lw.2 = b)).card ≤ J) :
    K * L.card ≤ J * B.card := by
  calc
    K * L.card = ∑ _l ∈ L, K := by simp [Nat.mul_comm]
    _ ≤ ∑ l ∈ L, (W l).card := Finset.sum_le_sum hmany
    _ = (L.sigma W).card := (Finset.card_sigma L W).symm
    _ ≤ J * B.card := by
      apply Finset.card_le_mul_card_image_of_maps_to (f := fun lw => Φ lw.1 lw.2) ?_ J hload
      intro lw hlw
      exact hB _ (Finset.mem_sigma.mp hlw).1 _ (Finset.mem_sigma.mp hlw).2

/-- A disjoint length family and a sibling family of load `J`. Only the family used
for the lower bound at a label has to lie in `B`. The two families do *not* have to be
mutually disjoint. -/
theorem charge_length_or_sibling [DecidableEq Token] {L : Finset Label} {B : Finset Token} {K J : ℕ}
    (len sib : Label → Finset Token) (hdisj : (L : Set Label).PairwiseDisjoint len)
    (hcase : ∀ l ∈ L, (K ≤ (len l).card ∧ len l ⊆ B) ∨ (K ≤ (sib l).card ∧ sib l ⊆ B))
    (hload : ∀ b ∈ B, (L.filter (fun l => b ∈ sib l)).card ≤ J) :
    K * L.card ≤ (J + 1) * B.card := by
  classical
  apply charge_of_relation (fun l b => b ∈ len l ∨ b ∈ sib l)
  · intro l hl
    rcases hcase l hl with ⟨hK, hB⟩ | ⟨hK, hB⟩
    · exact hK.trans (Finset.card_le_card fun b hb => Finset.mem_filter.mpr ⟨hB hb, Or.inl hb⟩)
    · exact hK.trans (Finset.card_le_card fun b hb => Finset.mem_filter.mpr ⟨hB hb, Or.inr hb⟩)
  · intro b hb
    have hone : (L.filter (fun l => b ∈ len l)).card ≤ 1 := by
      apply Finset.card_le_one_iff.mpr
      intro i j hi hj
      obtain ⟨hiL, hiB⟩ := Finset.mem_filter.mp hi
      obtain ⟨hjL, hjB⟩ := Finset.mem_filter.mp hj
      exact hdisj.elim_finset hiL hjL b hiB hjB
    rw [Finset.filter_or]
    exact (Finset.card_union_le _ _).trans ((Nat.add_le_add hone (hload b hb)).trans_eq
      (Nat.add_comm 1 J))

/-- Main shell-charge interface. A length-defective label supplies its length tokens.
Otherwise at least `2*K` distinct marks are expected, fewer than `K` pass `pred`, and
each failed mark has a bad sibling token in the *same* `B`. No injectivity across
labels, length/sibling exclusivity, or positivity of the constants is assumed.

The last hypothesis counts the labels assigning a given token. Use `marks l = ∅`
on a length label with no sibling assignments. For a bound given on pairs `(l,w)`
instead, use `label_load_le_pair_load` with the failed marks. -/
theorem charge_defects [DecidableEq Token] {L : Finset Label} {B : Finset Token} {K J : ℕ}
    (len : Label → Finset Token) (marks : Label → Finset Mark)
    (pred : Label → Mark → Prop) [∀ l, DecidablePred (pred l)] (Φ : Label → Mark → Token)
    (hdisj : (L : Set Label).PairwiseDisjoint len)
    (hcase : ∀ l ∈ L, (K ≤ (len l).card ∧ len l ⊆ B) ∨
      (2 * K ≤ (marks l).card ∧ ((marks l).filter (pred l)).card < K ∧
        Set.InjOn (Φ l) (failedMarks (marks l) (pred l)) ∧
        ∀ w ∈ marks l, ¬ pred l w → Φ l w ∈ B))
    (hload : ∀ b ∈ B,
      (L.filter (fun l => b ∈ siblingTokens (marks l) (pred l) (Φ l))).card ≤ J) :
    K * L.card ≤ (J + 1) * B.card := by
  apply charge_length_or_sibling len (fun l => siblingTokens (marks l) (pred l) (Φ l)) hdisj _ hload
  intro l hl
  rcases hcase l hl with hlen | ⟨hmany, hfew, hinj, hB⟩
  · exact Or.inl hlen
  · refine Or.inr ⟨le_card_siblingTokens hmany hfew hinj, ?_⟩
    intro b hb
    obtain ⟨w, hw, hfail, rfl⟩ := mem_siblingTokens.mp hb
    exact hB w hw hfail

/-- Global pair multiplicity dominates label multiplicity: project the fiber over `b`
to its first coordinate. No injectivity, even within a label, is needed for this lemma. -/
theorem label_load_le_pair_load [DecidableEq Token] (L : Finset Label) (W : Label → Finset Mark)
    (Φ : Label → Mark → Token) (b : Token) :
    (L.filter (fun l => b ∈ (W l).image (Φ l))).card ≤
    ((L.sigma W).filter (fun lw => Φ lw.1 lw.2 = b)).card := by
  classical
  let E := (L.sigma W).filter (fun lw => Φ lw.1 lw.2 = b)
  have hsub : L.filter (fun l => b ∈ (W l).image (Φ l)) ⊆ E.image Sigma.fst := by
    intro l hl
    obtain ⟨hlL, hmem⟩ := Finset.mem_filter.mp hl
    obtain ⟨w, hw, hb⟩ := Finset.mem_image.mp hmem
    exact Finset.mem_image.mpr ⟨⟨l, w⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_sigma.mpr ⟨hlL, hw⟩, hb⟩, rfl⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-! ## From components to true labels -/

/-- `m l` attains the minimum radius in the fiber of `l`. This is a predicate on the
*given* maps, so any construction of radii and representatives can supply it. -/
structure MinReps (trueId : Component → Label) (rL : Label → ℝ) (rC : Component → ℝ)
    (m : Label → Component) : Prop where
  id_rep : ∀ l, trueId (m l) = l
  radius_rep : ∀ l, rC (m l) = rL l
  radius_le : ∀ c, rL (trueId c) ≤ rC c

/-- Construct minimizing representatives from explicit nonempty finite fibers. The
total collection of labels/components need not be finite, and ties are allowed. -/
theorem exists_minReps_of_fibers (trueId : Component → Label) (rC : Component → ℝ)
    (fiber : Label → Finset Component) (hmem : ∀ l c, c ∈ fiber l ↔ trueId c = l)
    (hne : ∀ l, (fiber l).Nonempty) :
    ∃ (m : Label → Component) (rL : Label → ℝ), MinReps trueId rL rC m := by
  choose m hm hmin using fun l => (fiber l).exists_min_image rC (hne l)
  exact ⟨m, fun l => rC (m l), ⟨fun l => (hmem l _).mp (hm l), fun _ => rfl,
    fun c => hmin (trueId c) c ((hmem _ _).mpr rfl)⟩⟩

/-- Convenient in particular when `Component` is the subtype of a finite set. -/
theorem exists_minReps_of_finite [Finite Component] (trueId : Component → Label)
    (rC : Component → ℝ) (hsurj : Function.Surjective trueId) :
    ∃ (m : Label → Component) (rL : Label → ℝ), MinReps trueId rL rC m := by
  classical
  let := Fintype.ofFinite Component
  apply exists_minReps_of_fibers trueId rC (fun l => Finset.univ.filter (trueId · = l))
  · simp
  · intro l
    obtain ⟨c, hc⟩ := hsurj l
    exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩⟩

/-- A radial test `R siblingRadius rootRadius` that survives decreasing the sibling
radius. Examples: `s < t`, `s ≤ t`, and `s ≤ t - δ`. No monotonicity in the root is
needed: its radius stays *equal* at the minimizing representative. -/
def DownwardRadius (R : ℝ → ℝ → Prop) : Prop :=
  ∀ ⦃a b t⦄, a ≤ b → R b t → R a t

/-- The given siblings of a rooted star which pass a radial test. -/
def predecessorSiblings {ι : Type*} (R : ℝ → ℝ → Prop) [DecidableRel R]
    (r : ι → ℝ) (root : ι) (S : Finset ι) : Finset ι := S.filter fun c => R (r c) (r root)

/-- Marks whose star has enough distinct predecessor siblings. Use `need := fun _ => 2`
for a mark requiring both of its two siblings to precede the root. -/
def predecessorMarks {ι : Type*} (R : ℝ → ℝ → Prop) [DecidableRel R] (r : ι → ℝ) (root : ι)
    (A : Finset Mark) (sib : Mark → Finset ι) (need : Mark → ℕ) : Finset Mark :=
  A.filter fun w => need w ≤ (predecessorSiblings R r root (sib w)).card

namespace MinReps

variable {trueId : Component → Label} {rL : Label → ℝ} {rC : Component → ℝ}
  {m : Label → Component} (h : MinReps trueId rL rC m)
include h

/-- Distinct true labels have distinct minimizing components. -/
theorem rep_injective : Function.Injective m := Function.LeftInverse.injective h.id_rep

/-- A count on defective components bounds a count on true labels, once their
minimizers have been shown defective. -/
theorem card_le_components {L : Finset Label} {D : Finset Component}
    (hD : ∀ l ∈ L, m l ∈ D) : L.card ≤ D.card :=
  Finset.card_le_card_of_injOn m (fun _ hl => hD _ hl) h.rep_injective.injOn

/-- Length witnesses in the single component `m l` are automatically disjoint across
labels, assuming each token has a well-defined component. -/
theorem length_pairwiseDisjoint {L : Finset Label} (len : Label → Finset Token)
    (owner : Token → Component) (hown : ∀ l ∈ L, ∀ b ∈ len l, owner b = m l) :
    (L : Set Label).PairwiseDisjoint len := by
  intro i hi j hj hij
  apply Finset.disjoint_left.mpr
  intro b hbi hbj
  exact hij (h.rep_injective ((hown i hi b hbi).symm.trans (hown j hj b hbj)))

/-- Each component predecessor of the minimizer projects to a true predecessor. The
converse need not hold: only the root was required to be minimizing. -/
theorem predecessor {R : ℝ → ℝ → Prop} (hdown : DownwardRadius R) {l : Label} {c : Component}
    (hc : R (rC c) (rC (m l))) : R (rL (trueId c)) (rL l) := by
  rw [h.radius_rep] at hc
  exact hdown (h.radius_le c) hc

/-- Strict radial predecessor, with no abstract test to instantiate. -/
theorem predecessor_lt {l : Label} {c : Component} (hc : rC c < rC (m l)) :
    rL (trueId c) < rL l :=
  h.predecessor (R := (· < ·)) (fun _ _ _ hab hbt => lt_of_le_of_lt hab hbt) hc

/-- If the whole star has distinct true ids, its sibling set projects without
collisions and still excludes the true root. No distinctness across stars is needed. -/
theorem star_image [DecidableEq Label] {l : Label} {S : Finset Component}
    (hroot : m l ∉ S) (hids : Set.InjOn trueId (insert (m l) (S : Set Component))) :
    (S.image trueId).card = S.card ∧ l ∉ S.image trueId := by
  obtain ⟨hinj, hnot⟩ := (Set.injOn_insert hroot).mp hids
  refine ⟨Finset.card_image_of_injOn hinj, ?_⟩
  rwa [← h.id_rep l, ← Finset.mem_coe, Finset.coe_image]

/-- In a single star, count predecessor siblings by *distinct true ids*, not with
multiplicity. Injectivity need only hold inside this star. -/
theorem predecessorSiblings_card_le [DecidableEq Label] (R : ℝ → ℝ → Prop) [DecidableRel R]
    (hdown : DownwardRadius R) (l : Label) (S : Finset Component) (hids : Set.InjOn trueId S) :
    (predecessorSiblings R rC (m l) S).card ≤
    (predecessorSiblings R rL l (S.image trueId)).card := by
  apply Finset.card_le_card_of_injOn trueId
  · intro c hc
    obtain ⟨hcS, htest⟩ := Finset.mem_filter.mp hc
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hcS, h.predecessor hdown htest⟩
  · exact hids.mono (Finset.filter_subset _ _)

/-- Projection retains every successful component mark as the *same* true-label
mark. Two different marks may have identical stars. -/
theorem predecessorMarks_subset [DecidableEq Label] (R : ℝ → ℝ → Prop) [DecidableRel R]
    (hdown : DownwardRadius R) (l : Label) (A : Finset Mark) (sib : Mark → Finset Component)
    (need : Mark → ℕ) (hids : ∀ w ∈ A, Set.InjOn trueId (sib w)) :
    predecessorMarks R rC (m l) A sib need ⊆
    predecessorMarks R rL l A (fun w => (sib w).image trueId) need := by
  apply Finset.monotone_filter_right
  intro w hw hgood
  exact hgood.trans (h.predecessorSiblings_card_le R hdown l (sib w) (hids w hw))

/-- Thus a true-label shortage implies a shortage on the minimizing component, in
the direction required by `charge_defects`. -/
theorem few_component_marks [DecidableEq Label] {R : ℝ → ℝ → Prop} [DecidableRel R]
    (hdown : DownwardRadius R) {l : Label} {A : Finset Mark} (sib : Mark → Finset Component)
    {need : Mark → ℕ} (hids : ∀ w ∈ A, Set.InjOn trueId (sib w)) {K : ℕ}
    (hfew : (predecessorMarks R rL l A (fun w => (sib w).image trueId) need).card < K) :
    (predecessorMarks R rC (m l) A sib need).card < K :=
  (Finset.card_le_card (h.predecessorMarks_subset R hdown l A sib need hids)).trans_lt hfew

end MinReps

end ShellCharge104
