import Submission.PrimaryMarks27
import Submission.JumpClock27

namespace Erdos101.RankLaw27
open MeasureTheory Filter Set Topology
open StationaryLimit27 PrimaryMarks27 JumpClock27
open scoped ENNReal
noncomputable section

/-! A concrete finite rank-chart adapter. `D` indexes the distinguished oriented links (e.g.
`Fin 4 × Bool` forward and backward). `K` indexes the raw scalar coordinates at each site.
Payloads `A` can carry other local data such as normalized successor arcs. -/

variable {A D K : Type*}
structure Chart (A D K : Type*) (n : ℕ) where
  tag : Torus n → A
  hot : Torus n → Fin 2
  edge : Torus n → D → Option Rank
  raw : Torus n → K → ℝ

abbrev Meta (A D : Type*) := A × Fin 2 × (D → Stamp)
abbrev World (A D K : Type*) := Space (Meta A D) K

def Chart.aux {n : ℕ} (c : Chart A D K n) (z : Torus n) : Meta A D :=
  (c.tag z, c.hot z, fun i => stamp (c.hot z) (c.edge z i))

def tagHot (ω : World A D K) (g : Rank) := (ω g).1.2.1
def ptr (ω : World A D K) (g : Rank) (i : D) : Stamp := (ω g).1.2.2 i

lemma quotient_zero (n : ℕ) : quotient n 0 = 0 := by ext <;> simp [quotient]

section Prob
variable [TopologicalSpace A] [T2Space A] [SecondCountableTopology A] [MeasurableSpace A] [CompactSpace A] [BorelSpace A]
  [Countable D] [Countable K]

local instance bs : BorelSpace Stamp := inferInstance
local instance bsd : BorelSpace (D → Stamp) := Pi.borelSpace
local instance bs2 : BorelSpace (Fin 2 × (D → Stamp)) := Prod.borelSpace
local instance bsA : BorelSpace (Meta A D) := Prod.borelSpace
local instance polycnt : Countable (PrimaryMarks27.Poly K) :=
  (AddMonoidAlgebra.coeff_injective (R:=ℚ) (M:=(Rank × K) →₀ ℕ)).countable
local instance scs : SecondCountableTopology Stamp := inferInstance
local instance scD : SecondCountableTopology (D → Stamp) := inferInstance
local instance sc2 : SecondCountableTopology (Fin 2 × (D → Stamp)) := inferInstance
local instance sca : SecondCountableTopology (Meta A D) := inferInstance
local instance scm : SecondCountableTopology (Mark (Meta A D) K) := inferInstance
local instance scw : SecondCountableTopology (World A D K) := inferInstance
local instance ts3 : T3Space (Meta A D) := inferInstance
local instance tsP : T3Space (Mark (Meta A D) K) := inferInstance
local instance tw : T3Space (World A D K) := inferInstance
local instance met : TopologicalSpace.MetrizableSpace (World A D K) := inferInstance
local instance bsP : BorelSpace (Mark (Meta A D) K) := Prod.borelSpace
local instance bsW : BorelSpace (World A D K) := Pi.borelSpace

set_option linter.unusedSectionVars false

variable (side : ℕ → ℕ) (c : (j : ℕ) → Chart A D K (side j))

def μ : ProbabilityMeasure (World A D K) := model side (fun j => (c j).aux) (fun j => (c j).raw)

theorem invariant (g : Rank) : MeasurePreserving (shift g) (μ side c : Measure (World A D K)) (μ side c : Measure (World A D K)) :=
  model_preserves _ _ _ _

lemma ptr_cont (g : Rank) (i : D) : Continuous (fun ω : World A D K => ptr ω g i) :=
  (continuous_apply i).comp <| continuous_snd.comp <| continuous_snd.comp <| continuous_fst.comp (continuous_apply g)
lemma hot_cont (g : Rank) : Continuous (fun ω : World A D K => tagHot ω g) :=
  continuous_fst.comp <| continuous_snd.comp <| continuous_fst.comp (continuous_apply g)

abbrev states (j : ℕ) (z : Torus (side j)) := periodic (enrich (c j).aux (c j).raw) z
lemma ptr_states (j z g i) : ptr (states side c j z) g i =
    stamp ((c j).hot (z+quotient _ g)) ((c j).edge (z+quotient _ g) i) := rfl
lemma tagHot_states (j z g) : tagHot (states side c j z) g = (c j).hot (z+quotient _ g) := rfl

/-- Universal closed local laws, required only outside a fixed collar for sufficiently large
finite arrays, all pass to almost every state at once. The family need not be countable. -/
theorem safe_laws (hs : Tendsto side atTop atTop) :
    ∀ᵐ ω ∂(μ side c : Measure (World A D K)), ∀ P : Set (World A D K), IsClosed P →
      (∃ r N : ℕ, ∀ j ≥ N, ∀ z, z ∉ collar (side j) r → states side c j z ∈ P) → ω ∈ P := by
  filter_upwards [ae_local_realizable side hs (fun j => enrich (c j).aux (c j).raw)] with ω hω P hP h
  obtain ⟨r,N,h⟩ := h
  by_contra hn
  obtain ⟨j,hj,z,hz,hg⟩ := hω r N Pᶜ (hP.isOpen_compl.mem_nhds hn)
  exact hg (h j hj z hz)

/-- The genuinely realized finite polynomial sign oracle, with the exact transport law. -/
theorem primary (hs : Tendsto side atTop atTop) :
    ∀ᵐ ω ∂(μ side c : Measure (World A D K)),
      (∀ (g : Rank) (p : PrimaryMarks27.Poly K), test (g,p) ω = test (0,MvPolynomial.rename (move g) p) ω) ∧
      (∀ P : Finset (PrimaryMarks27.Poly K), ∃ x : Rank × K → ℝ, ∀ p ∈ P,
        encodeSign (MvPolynomial.aeval x p) = test (0,p) ω) := model_primary _ _ _ hs

/-- Incoming positive density of *actual* events is retained at the root. -/
theorem intensity {δ : ℝ≥0∞} (h : ∀ᶠ j in atTop, δ ≤
    (Nat.card {z // (c j).hot z = 1} : ℝ≥0∞) / Fintype.card (Torus (side j))) :
    δ ≤ (μ side c : Measure (World A D K)) {ω | tagHot ω 0 = 1} := by
  apply limitLaw_closed (fun j => law (states side c j)) (isClosed_eq (hot_cont _) continuous_const)
  filter_upwards [h] with j hj
  rw [law_apply _ _ ((isClosed_eq (hot_cont _) continuous_const).measurableSet)]
  simpa only [mem_ofPred_eq, tagHot_states, quotient_zero, add_zero] using hj

/-- Every hot node has all of its finite displacements and the exact displayed cost. -/
theorem genuine_steps (hmiss : ∀ i : D, Tendsto (fun j =>
    (Nat.card {z // (c j).hot z = 1 ∧ (c j).edge z i = none} : ℝ≥0∞) / Fintype.card (Torus (side j))) atTop (𝓝 0))
    (C : ℕ) (htot : ∀ j (i : D), ∑ z, value ((c j).edge z i) ≤ C * Fintype.card (Torus (side j))) :
    (∀ i : D, ∫⁻ ω, (ptr ω 0 i).2.1 ∂(μ side c : Measure (World A D K)) ≤ (C:ℝ≥0∞)) ∧
    ∀ᵐ ω ∂(μ side c : Measure (World A D K)), ∀ (g : Rank) (i : D), tagHot ω g = 1 →
      (∃! a, (ptr ω g i).2.2 a = 1) ∧ ∀ a, (ptr ω g i).2.2 a = 1 → (ptr ω g i).2.1 = cost a := by
  have hroot (i : D) := links (states side c) (fun ω => ptr ω 0 i) (ptr_cont 0 i) (fun j => (c j).hot)
    (fun j z => (c j).edge z i) (fun j z => by rw [ptr_states,quotient_zero,add_zero]) (hmiss i) C (fun j => htot j i)
  refine ⟨fun i => (hroot i).1, ?_⟩
  -- A mixed configuration could encode different presence stamps in the two fields;
  -- this never happens in the weak limit, since the identity is clopen in every finite array.
  have hsame (i : D) : ∀ᵐ ω ∂(μ side c : Measure (World A D K)), (ptr ω 0 i).1 = tagHot ω 0 := by
    have hn := fun j => law_apply (states side c j) {ω | (ptr ω 0 i).1 ≠ tagHot ω 0}
      ((isClosed_eq (continuous_fst.comp (ptr_cont 0 i)) (hot_cont _)).isOpen_compl.measurableSet)
    have hZ (j : ℕ) : (law (states side c j) : Measure (World A D K)) {ω | (ptr ω 0 i).1 ≠ tagHot ω 0} = 0 := by
      rw [hn]
      have : IsEmpty {z // states side c j z ∈ {ω | (ptr ω 0 i).1 ≠ tagHot ω 0}} :=
        ⟨fun ⟨_, hh⟩ => hh rfl⟩
      rw [Nat.card_of_isEmpty, Nat.cast_zero, ENNReal.zero_div]
    rw [ae_iff]
    exact bot_unique (limitLaw_open (fun j => law (states side c j)) (isClosed_eq (continuous_fst.comp (ptr_cont 0 i)) (hot_cont _)).isOpen_compl
      (Eventually.of_forall fun j => (hZ j).le))
  apply ae_all_iff.mpr
  intro g
  apply ae_all_iff.mpr
  intro i
  have hz := ((hroot i).2).and (hsame i)
  have hg := (invariant side c g).quasiMeasurePreserving.ae hz
  filter_upwards [hg] with ω ⟨hw,hh⟩ ho
  simpa [ptr, shift] using hw (hh.trans <| by simpa [tagHot, shift] using ho)

lemma bit_cont (g : Rank) (i : D) (a : Rank) : Continuous (fun ω : World A D K => (ptr ω g i).2.2 a) :=
  (continuous_apply a).comp (continuous_snd.comp (continuous_snd.comp (ptr_cont _ _)))

/-- A successor link and its reverse meet at the same occupied cell in the limit. -/
theorem reciprocal (hs : Tendsto side atTop atTop) (rev : D → D)
    (hr : ∀ j z i a, (c j).edge z i = some a → (c j).hot (z+quotient _ a) = 1 ∧
      (c j).edge (z+quotient _ a) (rev i) = some (-a)) :
    ∀ᵐ ω ∂(μ side c : Measure (World A D K)), ∀ g i a, (ptr ω g i).2.2 a = 1 →
      tagHot ω (g+a) = 1 ∧ (ptr ω (g+a) (rev i)).2.2 (-a) = 1 := by
  classical
  filter_upwards [safe_laws side c hs] with ω hω g i a hq
  let P : Set (World A D K) := {x | (ptr x g i).2.2 a ≠ 1 ∨
    tagHot x (g+a) = 1 ∧ (ptr x (g+a) (rev i)).2.2 (-a) = 1}
  have hp : IsClosed P :=
    (((isClosed_discrete ({1}ᶜ : Set (Fin 2))).preimage (bit_cont g i a))).union
      ((isClosed_eq (hot_cont _) continuous_const).inter (isClosed_eq (bit_cont _ _ _) continuous_const))
  have h := hω P hp ⟨0,0, fun j _ z _ => by
    by_cases h : (ptr (states side c j z) g i).2.2 a = 1
    · right
      rw [ptr_states,step_bit] at h
      obtain ⟨hh,hv⟩ := hr j _ i a h.symm
      simpa only [tagHot_states,ptr_states,step_bit,quotient_add,add_assoc] using And.intro hh hv.symm
    · left; exact h⟩
  exact h.resolve_left (not_not_intro hq)

/-- All raw chart scalars copied along a finite marked row are identified by the limiting
polynomial relation: the equality is exact, even when raw real values themselves escape. -/
theorem carries (hs : Tendsto side atTop atTop) (same : D → K → Prop)
    (hr : ∀ j z i a k, (c j).edge z i = some a → same i k →
        (c j).raw z k = (c j).raw (z + quotient _ a) k) :
    ∀ᵐ ω ∂(μ side c : Measure (World A D K)), ∀ g i a k, (ptr ω g i).2.2 a = 1 → same i k →
        test (g, (MvPolynomial.X (0,k) - .X (a,k))) ω = 0 := by
  classical
  filter_upwards [safe_laws side c hs] with ω hω g i a k hq hk
  let p : PrimaryMarks27.Poly K := MvPolynomial.X (0,k) - MvPolynomial.X (a,k)
  let P : Set (World A D K) := {x | (ptr x g i).2.2 a ≠ 1 ∨ test (g,p) x = 0}
  have hp : IsClosed P := (((isClosed_discrete ({1}ᶜ : Set (Fin 2))).preimage (bit_cont g i a))).union
    (isClosed_eq (test_cont _) continuous_const)
  have h := hω P hp ⟨0,0, fun j _ z _ => by
    by_cases h : (ptr (states side c j z) g i).2.2 a = 1
    · right
      rw [ptr_states,step_bit] at h
      have hz := hr j _ i a k h.symm hk
      change encodeSign (MvPolynomial.aeval (rooted (c j).raw (z+quotient _ g)) p) = 0
      simp [p,rooted,quotient_zero,hz]
    · left; exact h⟩
  exact h.resolve_left (not_not_intro hq)

/-- A globally defined measurable successor *offset*, set to zero on empty cells. -/
def go (ω : World A D K) (g : Rank) (i : D) : Rank := if tagHot ω g = 1 then decode (ptr ω g i) else 0
lemma go_measurable (g : Rank) (i : D) : Measurable fun ω : World A D K => go ω g i :=
  Measurable.ite ((hot_cont g).measurable (measurableSet_singleton 1)) (measurable_decode.comp (ptr_cont g i).measurable) measurable_const

lemma go_shift (ω : World A D K) (g h : Rank) (i : D) : go (shift g ω) h i = go ω (g+h) i := rfl

/-- Explicit simultaneous predecessor/successor returns everywhere in almost every sampled
diagram, hence usable on the occupied Palm law. On empty cells the total offset vanishes. -/
theorem decoded_reciprocal (hs : Tendsto side atTop atTop) (rev : D → D)
    (hr : ∀ j z i a, (c j).edge z i = some a → (c j).hot (z+quotient _ a) = 1 ∧
      (c j).edge (z+quotient _ a) (rev i) = some (-a))
    (hmiss : ∀ i : D, Tendsto (fun j =>
      (Nat.card {z // (c j).hot z = 1 ∧ (c j).edge z i = none} : ℝ≥0∞) / Fintype.card (Torus (side j))) atTop (𝓝 0))
    (C : ℕ) (htot : ∀ j (i : D), ∑ z, value ((c j).edge z i) ≤ C * Fintype.card (Torus (side j))) :
    (∀ i : D, ∫⁻ ω, (cost (go ω 0 i) : ℝ≥0∞) ∂(μ side c : Measure (World A D K)) ≤ (C:ℝ≥0∞)) ∧
    ∀ᵐ ω ∂(μ side c : Measure (World A D K)), ∀ g i, tagHot ω g = 1 →
      tagHot ω (g + go ω g i) = 1 ∧ go ω (g + go ω g i) (rev i) = -go ω g i := by
  obtain ⟨hcl, hv⟩ := genuine_steps side c hmiss C htot
  have hj {ω : World A D K} {g} {i} (ho : tagHot ω g = 1) (hu : ∃! a, (ptr ω g i).2.2 a = 1) : (ptr ω g i).2.2 (go ω g i) = 1 := by
    obtain ⟨a,ha⟩ := hu.exists
    simpa only [go, if_pos ho, decode_correct (s := ptr ω g i) (a := a) hu ha] using ha
  constructor
  · intro i
    refine (lintegral_mono_ae (f := fun ω => (cost (go ω 0 i) : ℝ≥0∞)) ?_).trans (hcl i)
    filter_upwards [hv] with ω h
    by_cases ho : tagHot ω 0 = 1
    · have ⟨hu,hd⟩ := h 0 i ho
      exact (hd _ (hj ho hu)).symm.le
    · simp [go,ho,cost]
  · filter_upwards [hv, reciprocal side c hs rev hr] with ω hv hr g i hhot
    have hu := (hv g i hhot).1
    obtain ⟨ho, hb⟩ := hr g i _ (hj hhot hu)
    exact ⟨ho, by rw [go,if_pos ho,(decode_correct (hv _ _ ho).1 hb)]⟩

end Prob
end
end Erdos101.RankLaw27
#print axioms Erdos101.RankLaw27.primary
#print axioms Erdos101.RankLaw27.intensity
#print axioms Erdos101.RankLaw27.decoded_reciprocal
#print axioms Erdos101.RankLaw27.carries
#print axioms Erdos101.RankLaw27.go_measurable
#print axioms Erdos101.RankLaw27.safe_laws
#print axioms Erdos101.RankLaw27.invariant
