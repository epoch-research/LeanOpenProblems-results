import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Order.Partition.Finpartition
import Mathlib.Tactic

/-!
# A cut-dense partition from one extremal choice

Maximize the sum, over the parts `A`, of the number of ordered adjacency pairs
in `A` minus `d * |A|²`. Splitting a part tests its cuts; moving one vertex
compares its degrees into different parts. Comparison to the one-part
partition bounds the total number of edges lost across the partition. Thus
small parts together contain few vertices, and the one-vertex comparison
then rules out small parts altogether.

This substitutes for the repeated splitting/degree bookkeeping in the
cut-dense partition lemma of Conlon, Fox and Sudakov (arXiv:1310.0632).
-/

namespace Erdos184.CutDense

open scoped BigOperators
open Finset

variable {V : Type*}

open scoped Classical in
/-- Number of neighbors of `v` in `s`. The vertex `v` need not be in `s`. -/
noncomputable def degreeIn (G : SimpleGraph V) (s : Finset V) (v : V) : ℕ :=
  (s.filter (G.Adj v)).card

/-- Count edges from `a` to `b`. For disjoint sets this counts each crossing
edge once; for `a = b` it counts each internal edge twice. -/
noncomputable def crossEdges (G : SimpleGraph V) (a b : Finset V) : ℕ :=
  ∑ v ∈ a, degreeIn G b v

/-- Every cut of the graph induced on `s` has density at least `d`. -/
def IsCutDense [DecidableEq V] (G : SimpleGraph V) (d : ℝ) (s : Finset V) : Prop :=
  ∀ a ⊆ s, d * (a.card : ℝ) * ((s \ a).card : ℝ) ≤ (crossEdges G a (s \ a) : ℝ)

lemma degreeIn_le_card (G : SimpleGraph V) (s : Finset V) (v : V) :
    degreeIn G s v ≤ s.card := by
  classical
  exact Finset.card_filter_le _ _

lemma degreeIn_mono (G : SimpleGraph V) {a b : Finset V} (h : a ⊆ b) (v : V) :
    degreeIn G a v ≤ degreeIn G b v := by
  classical
  exact Finset.card_le_card (Finset.filter_subset_filter _ h)

@[simp] lemma degreeIn_univ [Fintype V] (G : SimpleGraph V) (v : V)
    [Fintype (G.neighborSet v)] : degreeIn G univ v = G.degree v := by
  unfold degreeIn SimpleGraph.degree
  congr 1
  ext w
  simp

/-- `degreeIn` is the ordinary degree in the induced graph on the part. -/
lemma induce_degree_eq_degreeIn (G : SimpleGraph V) (s : Finset V) (v : s)
    [Fintype ((G.induce (s : Set V)).neighborSet v)] :
    (G.induce (s : Set V)).degree v = degreeIn G s v := by
  classical
  let f : s ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have h : ((G.induce (s : Set V)).neighborFinset v).map f = s.filter (G.Adj v.val) := by
    ext w
    simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, Finset.mem_filter]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z.property, hz⟩
    · rintro ⟨hw, hz⟩
      exact ⟨⟨w, hw⟩, hz, rfl⟩
  rw [degreeIn, ← h, Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree]

@[simp] lemma crossEdges_empty_left (G : SimpleGraph V) (b : Finset V) :
    crossEdges G ∅ b = 0 := by simp [crossEdges]

@[simp] lemma crossEdges_empty_right (G : SimpleGraph V) (a : Finset V) :
    crossEdges G a ∅ = 0 := by simp [crossEdges, degreeIn]

@[simp] lemma crossEdges_singleton_left (G : SimpleGraph V) (v : V) (b : Finset V) :
    crossEdges G {v} b = degreeIn G b v := by simp [crossEdges]

open scoped Classical in
private lemma degreeIn_cast (G : SimpleGraph V) (s : Finset V) (v : V) :
    (degreeIn G s v : ℝ) = ∑ w ∈ s, if G.Adj v w then (1 : ℝ) else 0 := by
  simp [degreeIn]

lemma crossEdges_comm (G : SimpleGraph V) (a b : Finset V) :
    crossEdges G a b = crossEdges G b a := by
  have h : (crossEdges G a b : ℝ) = (crossEdges G b a : ℝ) := by
    simp only [crossEdges, Nat.cast_sum, degreeIn_cast]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun x _ ↦ Finset.sum_congr rfl (fun y _ ↦ by rw [G.adj_comm]))
  exact_mod_cast h

lemma crossEdges_union_left [DecidableEq V] (G : SimpleGraph V) {a b : Finset V}
    (hab : Disjoint a b) (t : Finset V) :
    crossEdges G (a ∪ b) t = crossEdges G a t + crossEdges G b t :=
  Finset.sum_union hab

lemma crossEdges_union_right [DecidableEq V] (G : SimpleGraph V) (t : Finset V)
    {a b : Finset V} (hab : Disjoint a b) :
    crossEdges G t (a ∪ b) = crossEdges G t a + crossEdges G t b := by
  rw [crossEdges_comm G t, crossEdges_union_left G hab, crossEdges_comm G a, crossEdges_comm G b]

private noncomputable def weight (G : SimpleGraph V) (d : ℝ) (a b : Finset V) : ℝ :=
  (crossEdges G a b : ℝ) - d * (a.card : ℝ) * (b.card : ℝ)

private lemma weight_comm (G : SimpleGraph V) (d : ℝ) (a b : Finset V) :
    weight G d a b = weight G d b a := by
  unfold weight
  rw [crossEdges_comm G a b]
  ring

private lemma weight_union_left [DecidableEq V] (G : SimpleGraph V) (d : ℝ)
    {a b : Finset V} (hab : Disjoint a b) (t : Finset V) :
    weight G d (a ∪ b) t = weight G d a t + weight G d b t := by
  simp only [weight, crossEdges_union_left G hab, Finset.card_union_of_disjoint hab, Nat.cast_add]
  ring

private lemma weight_union_right [DecidableEq V] (G : SimpleGraph V) (d : ℝ)
    (t : Finset V) {a b : Finset V} (hab : Disjoint a b) :
    weight G d t (a ∪ b) = weight G d t a + weight G d t b := by
  rw [weight_comm G d t, weight_union_left G d hab, weight_comm G d a, weight_comm G d b]

private lemma weight_union_self [DecidableEq V] (G : SimpleGraph V) (d : ℝ)
    {a b : Finset V} (hab : Disjoint a b) :
    weight G d (a ∪ b) (a ∪ b) = weight G d a a + weight G d b b + 2 * weight G d a b := by
  rw [weight_union_left G d hab, weight_union_right G d a hab, weight_union_right G d b hab,
    weight_comm G d b a]
  ring

private noncomputable def score [DecidableEq V] (G : SimpleGraph V) (d : ℝ)
    {s : Finset V} (P : Finpartition s) : ℝ := ∑ a ∈ P.parts, weight G d a a

/-- The scoring formula for the two-block partition, also when one side is empty. -/
private lemma exists_two_parts [DecidableEq V] (G : SimpleGraph V) (d : ℝ)
    (a b : Finset V) (hab : Disjoint a b) :
    ∃ Q : Finpartition (a ∪ b), score G d Q = weight G d a a + weight G d b b := by
  by_cases he : a = b
  · subst b
    have ha : a = ∅ := disjoint_self.mp hab
    subst a
    exact ⟨(Finpartition.empty (Finset V)).copy (by simp), by simp [score, weight]⟩
  · have hp := ((Finset.supIndep_pair (f := id) he).mpr hab).pairwiseDisjoint
    let Q := Finpartition.ofPairwiseDisjoint {a, b} hp
    have hQ : ({a, b} : Finset (Finset V)).sup id = a ∪ b := by simp
    refine ⟨Q.copy hQ, ?_⟩
    change (∑ p ∈ Q.parts, weight G d p p) = _
    rw [Finpartition.sum_ofPairwiseDisjoint_eq_sum hp (by simp [weight])]
    simp [he]

/-- At a maximum, the contribution of any collection of parts cannot
increase if we repartition just their union. -/
private lemma score_replacement [DecidableEq V] (G : SimpleGraph V) (d : ℝ)
    {s : Finset V} {P : Finpartition s} (hmax : ∀ R : Finpartition s, score G d R ≤ score G d P)
    {T : Finset (Finset V)} (hT : T ⊆ P.parts) (Q : Finpartition (T.sup id)) :
    score G d Q ≤ ∑ a ∈ T, weight G d a a := by
  let U := P.parts \ T
  have hU : U ⊆ P.parts := Finset.sdiff_subset
  have hUT : U ∪ T = P.parts := Finset.sdiff_union_of_subset hT
  have hdisj (a : Finset V) (ha : a ∈ U) (b : Finset V) (hb : b ∈ Q.parts) :
      Disjoint a b := (P.supIndep hT (hU ha) (Finset.mem_sdiff.mp ha).2).mono_right (Q.le hb)
  have hp : ((U ∪ Q.parts : Finset (Finset V)) : Set (Finset V)).PairwiseDisjoint id := by
    rw [Finset.coe_union]
    exact (P.disjoint.subset hU).union Q.disjoint (fun a ha b hb _ ↦ hdisj a ha b hb)
  have hR : (U ∪ Q.parts).sup id = s := by
    rw [Finset.sup_union, Q.sup_parts, ← Finset.sup_union, hUT, P.sup_parts]
  let R := (Finpartition.ofPairwiseDisjoint _ hp).copy hR
  have hplus : Disjoint U Q.parts := Finset.disjoint_left.mpr fun a ha hb ↦
    Q.ne_bot hb (disjoint_self.mp (hdisj a ha a hb))
  have hscoreR : score G d R = (∑ a ∈ U, weight G d a a) + score G d Q := by
    change (∑ a ∈ (Finpartition.ofPairwiseDisjoint _ hp).parts, weight G d a a) = _
    rw [Finpartition.sum_ofPairwiseDisjoint_eq_sum hp (by simp [weight]), Finset.sum_union hplus]
    rfl
  have hscoreP : score G d P = (∑ a ∈ U, weight G d a a) + ∑ a ∈ T, weight G d a a := by
    unfold score
    rw [← Finset.sum_union (show Disjoint U T from Finset.disjoint_sdiff.symm), hUT]
  have h := hmax R
  rw [hscoreR, hscoreP] at h
  exact le_of_add_le_add_left h

private lemma max_isCutDense [DecidableEq V] (G : SimpleGraph V) (d : ℝ)
    {s : Finset V} {P : Finpartition s} (hmax : ∀ R : Finpartition s, score G d R ≤ score G d P)
    {a : Finset V} (ha : a ∈ P.parts) : IsCutDense G d a := by
  intro b hb
  have hbd : Disjoint b (a \ b) := disjoint_sdiff_self_right
  have hba : b ∪ (a \ b) = a := Finset.union_sdiff_of_subset hb
  obtain ⟨Q, hQ⟩ := exists_two_parts G d b (a \ b) hbd
  let Q' : Finpartition (({a} : Finset (Finset V)).sup id) := Q.copy (by simpa using hba)
  have h := score_replacement G d hmax (Finset.singleton_subset_iff.mpr ha) Q'
  change score G d Q ≤ ∑ p ∈ ({a} : Finset (Finset V)), weight G d p p at h
  have he := (congrArg (fun t ↦ weight G d t t) hba).symm.trans (weight_union_self G d hbd)
  rw [Finset.sum_singleton, hQ, he] at h
  have hw : 0 ≤ weight G d b (a \ b) := by linarith only [h]
  simpa only [weight, sub_nonneg] using hw

private lemma max_vertex_move [DecidableEq V] (G : SimpleGraph V) {d : ℝ} (hd : 0 ≤ d)
    {s : Finset V} {P : Finpartition s} (hmax : ∀ R : Finpartition s, score G d R ≤ score G d P)
    {a b : Finset V} (ha : a ∈ P.parts) (hb : b ∈ P.parts) {v : V} (hv : v ∈ a) :
    (degreeIn G b v : ℝ) ≤ (degreeIn G a v : ℝ) + d * (b.card : ℝ) := by
  by_cases he : a = b
  · subst b
    exact le_add_of_nonneg_right (by positivity)
  have hab : Disjoint a b := P.disjoint ha hb he
  have hvb : v ∉ b := fun h ↦ Finset.disjoint_left.mp hab hv h
  have hvab : Disjoint (a.erase v) (insert v b) := by
    rw [Finset.disjoint_left]
    intro w hw hw'
    rcases Finset.mem_insert.mp hw' with rfl | hw'
    · exact (Finset.notMem_erase _ _) hw
    · exact Finset.disjoint_left.mp hab (Finset.mem_of_mem_erase hw) hw'
  have hnew : a.erase v ∪ insert v b = a ∪ b := by
    rw [← Finset.singleton_union, ← Finset.union_assoc, Finset.union_comm (a.erase v),
      Finset.singleton_union, Finset.insert_erase hv]
  obtain ⟨Q, hQ⟩ := exists_two_parts G d (a.erase v) (insert v b) hvab
  let Q' : Finpartition (({a, b} : Finset (Finset V)).sup id) := Q.copy (by simpa using hnew)
  have hT : ({a, b} : Finset (Finset V)) ⊆ P.parts :=
    Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hb⟩
  have h := score_replacement G d hmax hT Q'
  change score G d Q ≤ ∑ p ∈ ({a, b} : Finset (Finset V)), weight G d p p at h
  rw [hQ, Finset.sum_insert (Finset.notMem_singleton.mpr he), Finset.sum_singleton] at h
  have hwa := weight_union_self G d (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase v a))
  rw [Finset.singleton_union, Finset.insert_erase hv] at hwa
  have hwb := weight_union_self G d (Finset.disjoint_singleton_left.mpr hvb)
  rw [Finset.singleton_union] at hwb
  have hw : weight G d {v} b ≤ weight G d {v} (a.erase v) := by linarith only [h, hwa, hwb]
  simp only [weight, crossEdges_singleton_left, Finset.card_singleton, Nat.cast_one, mul_one] at hw
  have hm : (degreeIn G (a.erase v) v : ℝ) ≤ (degreeIn G a v : ℝ) := by
    exact_mod_cast degreeIn_mono G (Finset.erase_subset _ _) v
  have hn : 0 ≤ d * ((a.erase v).card : ℝ) := by positivity
  linarith only [hw, hm, hn]

private lemma crossEdges_parts_left [DecidableEq V] (G : SimpleGraph V) {s : Finset V}
    (P : Finpartition s) (t : Finset V) :
    ∑ a ∈ P.parts, crossEdges G a t = crossEdges G s t := by
  simp only [crossEdges]
  have h := Finset.sum_biUnion (f := degreeIn G t) P.disjoint
  rw [P.biUnion_parts] at h
  exact h.symm

private lemma degreeIn_parts [DecidableEq V] (G : SimpleGraph V) {s : Finset V}
    (P : Finpartition s) (v : V) : ∑ a ∈ P.parts, degreeIn G a v = degreeIn G s v := by
  simpa only [← crossEdges_singleton_left G v, crossEdges_comm G {v}]
    using crossEdges_parts_left G P {v}

/-- The partition loses at most `d * |s|²` ordered adjacency pairs. -/
private lemma max_cross_loss [DecidableEq V] (G : SimpleGraph V) {d : ℝ} (hd : 0 ≤ d)
    {s : Finset V} (hs : s.Nonempty) {P : Finpartition s}
    (hmax : ∀ R : Finpartition s, score G d R ≤ score G d P) :
    (∑ a ∈ P.parts, (crossEdges G a (s \ a) : ℝ)) ≤ d * (s.card : ℝ) ^ 2 := by
  have h := hmax (Finpartition.indiscrete hs.ne_empty)
  simp only [score, Finpartition.indiscrete_parts, Finset.sum_singleton, weight, Finset.sum_sub_distrib] at h
  have hn : 0 ≤ ∑ a ∈ P.parts, d * (a.card : ℝ) * (a.card : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  have he (a : Finset V) (ha : a ∈ P.parts) :
      (crossEdges G a (s \ a) : ℝ) = (crossEdges G a s : ℝ) - (crossEdges G a a : ℝ) := by
    have hu := crossEdges_union_right G a (disjoint_sdiff_self_right : Disjoint a (s \ a))
    rw [Finset.union_sdiff_of_subset (P.subset ha)] at hu
    have huR : (crossEdges G a s : ℝ) = (crossEdges G a a : ℝ) + (crossEdges G a (s \ a) : ℝ) := by
      exact_mod_cast hu
    linarith only [huR]
  have htotal : ∑ a ∈ P.parts, (crossEdges G a s : ℝ) = (crossEdges G s s : ℝ) := by
    exact_mod_cast crossEdges_parts_left G P s
  rw [Finset.sum_congr rfl he, Finset.sum_sub_distrib, htotal]
  linarith only [h, hn, (show d * (s.card : ℝ) ^ 2 = d * (s.card : ℝ) * (s.card : ℝ) by ring)]

lemma degreeIn_union [DecidableEq V] (G : SimpleGraph V) {a b : Finset V}
    (hab : Disjoint a b) (v : V) :
    degreeIn G (a ∪ b) v = degreeIn G a v + degreeIn G b v := by
  simpa only [crossEdges_singleton_left] using crossEdges_union_right G {v} hab

private lemma max_sizes_and_degrees [DecidableEq V] (G : SimpleGraph V) {c d : ℝ}
    (hc : 0 < c) (hc1 : c ≤ 1) (hd : 0 ≤ d) (hdmax : d ≤ c ^ 3 / 16)
    {s : Finset V} (hs : s.Nonempty)
    (hdeg : ∀ v ∈ s, c * (s.card : ℝ) ≤ (degreeIn G s v : ℝ))
    {P : Finpartition s} (hmax : ∀ R : Finpartition s, score G d R ≤ score G d P) :
    (P.parts.card : ℝ) * c ≤ 2 ∧
      ∀ a ∈ P.parts, c * (s.card : ℝ) / 2 ≤ (a.card : ℝ) ∧
        ∀ v ∈ a, c ^ 2 * (s.card : ℝ) / 4 ≤ (degreeIn G a v : ℝ) := by
  classical
  let n : ℝ := s.card
  have hn : 0 < n := by
    change (0 : ℝ) < (s.card : ℝ)
    exact_mod_cast hs.card_pos
  let big (a : Finset V) : Prop := c * n / 2 ≤ (a.card : ℝ)
  let L := P.parts.filter big
  let S := P.parts.filter (fun a ↦ ¬ big a)
  let M : ℝ := ∑ a ∈ S, (a.card : ℝ)
  have hLS : L ⊆ P.parts := Finset.filter_subset _ _
  have hSS : S ⊆ P.parts := Finset.filter_subset _ _
  have hLsum : (∑ a ∈ L, (a.card : ℝ)) ≤ n := by
    have htotal : (∑ a ∈ P.parts, (a.card : ℝ)) = n := by
      change (∑ a ∈ P.parts, (a.card : ℝ)) = (s.card : ℝ)
      exact_mod_cast P.sum_card_parts
    rw [← htotal]
    exact Finset.sum_le_sum_of_subset_of_nonneg hLS (fun _ _ _ ↦ by positivity)
  have hLc : (L.card : ℝ) * c ≤ 2 := by
    have h : (L.card : ℝ) * (c * n / 2) ≤ n := by
      calc
        _ = ∑ _a ∈ L, c * n / 2 := by simp [nsmul_eq_mul]
        _ ≤ _ := (Finset.sum_le_sum (fun a ha ↦ (Finset.mem_filter.mp ha).2)).trans hLsum
    apply le_of_mul_le_mul_left _ hn
    nlinarith only [h]
  -- Bound the total mass of parts below half the original minimum degree.
  have hmass : M ≤ c ^ 2 * n / 8 := by
    have hsmall (a : Finset V) (ha : a ∈ S) :
        c * n / 2 * (a.card : ℝ) ≤ (crossEdges G a (s \ a) : ℝ) := by
      have ha' : (a.card : ℝ) < c * n / 2 := lt_of_not_ge (Finset.mem_filter.mp ha).2
      calc
        _ = ∑ _v ∈ a, c * n / 2 := by simp [nsmul_eq_mul, mul_comm]
        _ ≤ _ := by
          rw [crossEdges, Nat.cast_sum]
          refine Finset.sum_le_sum fun v hv ↦ ?_
          have hv' := hdeg v (P.subset (hSS ha) hv)
          have hcard : (degreeIn G a v : ℝ) ≤ (a.card : ℝ) := by
            exact_mod_cast degreeIn_le_card G a v
          have hu := degreeIn_union G (disjoint_sdiff_self_right : Disjoint a (s \ a)) v
          rw [Finset.union_sdiff_of_subset (P.subset (hSS ha))] at hu
          have huR : (degreeIn G s v : ℝ) = (degreeIn G a v : ℝ) + (degreeIn G (s \ a) v : ℝ) := by
            exact_mod_cast hu
          change c * n ≤ (degreeIn G s v : ℝ) at hv'
          linarith only [huR, hcard, hv', ha']
    apply le_of_mul_le_mul_left _ (show 0 < c * n / 2 by positivity)
    calc
      c * n / 2 * M = ∑ a ∈ S, c * n / 2 * (a.card : ℝ) := Finset.mul_sum ..
      _ ≤ ∑ a ∈ S, (crossEdges G a (s \ a) : ℝ) := Finset.sum_le_sum hsmall
      _ ≤ ∑ a ∈ P.parts, (crossEdges G a (s \ a) : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hSS (fun _ _ _ ↦ by positivity)
      _ ≤ d * n ^ 2 := max_cross_loss G hd hs hmax
      _ ≤ c ^ 3 / 16 * n ^ 2 := mul_le_mul_of_nonneg_right hdmax (by positivity)
      _ = c * n / 2 * (c ^ 2 * n / 8) := by ring
  have hcpow : c ^ 3 ≤ c := by
    calc
      c ^ 3 = c * (c * c) := by ring
      _ ≤ c * (1 * 1) := by gcongr
      _ = c := by ring
  have hd' : d ≤ c / 16 := hdmax.trans (div_le_div_of_nonneg_right hcpow (by norm_num))
  have hInternal (a : Finset V) (ha : a ∈ P.parts) (v : V) (hv : v ∈ a) :
      c ^ 2 * n / 4 ≤ (degreeIn G a v : ℝ) := by
    let D : ℝ := degreeIn G a v
    change c ^ 2 * n / 4 ≤ D
    have hD : 0 ≤ D := by dsimp [D]; positivity
    have hsumL : (∑ b ∈ L, (degreeIn G b v : ℝ)) ≤ (L.card : ℝ) * D + d * n := by
      calc
        _ ≤ ∑ b ∈ L, (D + d * (b.card : ℝ)) :=
          Finset.sum_le_sum (fun _ hb ↦ max_vertex_move G hd hmax ha (hLS hb) hv)
        _ = (L.card : ℝ) * D + d * (∑ b ∈ L, (b.card : ℝ)) :=
          by simp [Finset.sum_add_distrib, Finset.mul_sum, nsmul_eq_mul]
        _ ≤ _ := add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hLsum hd)
    have hsumS : (∑ b ∈ S, (degreeIn G b v : ℝ)) ≤ M :=
      Finset.sum_le_sum (fun b _ ↦ by exact_mod_cast degreeIn_le_card G b v)
    have hsumAll : (∑ b ∈ L, (degreeIn G b v : ℝ)) + (∑ b ∈ S, (degreeIn G b v : ℝ)) =
        (degreeIn G s v : ℝ) := (Finset.sum_filter_add_sum_filter_not P.parts big _).trans
          (by exact_mod_cast degreeIn_parts G P v)
    have hv' : c * n ≤ (degreeIn G s v : ℝ) := hdeg v (P.subset ha hv)
    have hbound : c * n ≤ (L.card : ℝ) * D + d * n + M := by
      linarith only [hsumL, hsumS, hsumAll, hv']
    have h1 : c * ((L.card : ℝ) * D) ≤ 2 * D := by
      calc
        _ = ((L.card : ℝ) * c) * D := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hLc hD
    have h2 : c * (d * n) ≤ c ^ 2 * n / 16 := by
      calc
        _ ≤ c * ((c / 16) * n) := by gcongr
        _ = _ := by ring
    have hM : 0 ≤ M := Finset.sum_nonneg (fun _ _ ↦ by positivity)
    have h3 : c * M ≤ c ^ 2 * n / 8 :=
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hc1 hM : c * M ≤ M).trans hmass
    have h4 := mul_le_mul_of_nonneg_left hbound hc.le
    have h5 : 0 ≤ c ^ 2 * n := by positivity
    nlinarith only [h1, h2, h3, h4, h5]
  have hbig : ∀ a ∈ P.parts, big a := by
    intro a ha
    by_contra hna
    have haS : a ∈ S := Finset.mem_filter.mpr ⟨ha, hna⟩
    have haM : (a.card : ℝ) ≤ M :=
      Finset.single_le_sum (f := fun b : Finset V ↦ (b.card : ℝ)) (fun _ _ ↦ by positivity) haS
    obtain ⟨v, hv⟩ := P.nonempty_of_mem_parts ha
    have hI := hInternal a ha v hv
    have hcard : (degreeIn G a v : ℝ) ≤ (a.card : ℝ) := by exact_mod_cast degreeIn_le_card G a v
    have hpositive : 0 < c ^ 2 * n := by positivity
    linarith only [hmass, haM, hI, hcard, hpositive]
  have hL : L = P.parts := Finset.filter_eq_self.mpr hbig
  exact ⟨hL ▸ hLc, fun a ha ↦ ⟨hbig a ha, hInternal a ha⟩⟩

/-- Suppose each vertex of `s` has at least `c * |s|` neighbors in `s`.
For `0 ≤ d ≤ c³/16` there is a partition into at most `2/c` parts, each
of size at least `c * |s|/2`, of internal minimum degree at least
`c² * |s|/4`, and `d`-cut dense. The final loss across parts, counted
from each end of each interpart edge, is at most `d * |s|²`. -/
theorem exists_partition_on [DecidableEq V] (G : SimpleGraph V) (s : Finset V) {c d : ℝ}
    (hc : 0 < c) (hc1 : c ≤ 1) (hd : 0 ≤ d) (hdmax : d ≤ c ^ 3 / 16)
    (hdeg : ∀ v ∈ s, c * (s.card : ℝ) ≤ (degreeIn G s v : ℝ)) :
    ∃ P : Finpartition s,
      (P.parts.card : ℝ) * c ≤ 2 ∧
      (∑ a ∈ P.parts, (crossEdges G a (s \ a) : ℝ)) ≤ d * (s.card : ℝ) ^ 2 ∧
      ∀ a ∈ P.parts, c * (s.card : ℝ) / 2 ≤ (a.card : ℝ) ∧
        (∀ v ∈ a, c ^ 2 * (s.card : ℝ) / 4 ≤ (degreeIn G a v : ℝ)) ∧
        IsCutDense G d a := by
  by_cases hs : s.Nonempty
  · obtain ⟨P, _, hP⟩ := Finset.exists_max_image Finset.univ (score G d (s := s)) Finset.univ_nonempty
    have hmax (R : Finpartition s) := hP R (Finset.mem_univ R)
    obtain ⟨hcard, hparts⟩ := max_sizes_and_degrees G hc hc1 hd hdmax hs hdeg hmax
    refine ⟨P, hcard, max_cross_loss G hd hs hmax, fun a ha ↦ ?_⟩
    exact ⟨(hparts a ha).1, (hparts a ha).2, max_isCutDense G d hmax ha⟩
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
    exact ⟨Finpartition.empty _, by simp [Finpartition.empty]⟩

open scoped Classical in
/-- The whole-graph form of `exists_partition_on`, with the input expressed
using Mathlib's ordinary graph degrees. -/
theorem exists_partition [Fintype V] [DecidableEq V] (G : SimpleGraph V) {c d : ℝ}
    (hc : 0 < c) (hc1 : c ≤ 1) (hd : 0 ≤ d) (hdmax : d ≤ c ^ 3 / 16)
    (hdeg : ∀ v, c * (Fintype.card V : ℝ) ≤ (G.degree v : ℝ)) :
    ∃ P : Finpartition (Finset.univ : Finset V),
      (P.parts.card : ℝ) * c ≤ 2 ∧
      (∑ a ∈ P.parts, (crossEdges G a (Finset.univ \ a) : ℝ)) ≤ d * (Fintype.card V : ℝ) ^ 2 ∧
      ∀ a ∈ P.parts, c * (Fintype.card V : ℝ) / 2 ≤ (a.card : ℝ) ∧
        (∀ v ∈ a, c ^ 2 * (Fintype.card V : ℝ) / 4 ≤ (degreeIn G a v : ℝ)) ∧
        IsCutDense G d a := by
  simpa only [Finset.card_univ] using
    exists_partition_on G Finset.univ hc hc1 hd hdmax (fun v _ ↦ by simpa using hdeg v)


/-- Deleting edges splits any restricted degree into the surviving and deleted degrees. -/
lemma degreeIn_subgraph_add_sdiff {G H : SimpleGraph V} (hHG : H ≤ G) (s : Finset V) (v : V) :
    degreeIn H s v + degreeIn (G \ H) s v = degreeIn G s v := by
  classical
  have h : (degreeIn H s v : ℝ) + (degreeIn (G \ H) s v : ℝ) = (degreeIn G s v : ℝ) := by
    simp only [degreeIn_cast, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases hh : H.Adj v w
    · simp [hh, hHG hh, SimpleGraph.sdiff_adj]
    · by_cases hg : G.Adj v w <;> simp [hh, hg, SimpleGraph.sdiff_adj]
  exact_mod_cast h

/-- A cut-dense cluster stays cut dense after vertex and edge deletion. The
local loss budget for a surviving vertex is its deleted degree in the original
cluster plus the number of forbidden vertices. Apply the bound on the smaller
side of a cut; a separate total-edge bound is unnecessary. -/
theorem IsCutDense.restrict_of_loss [DecidableEq V] {G H : SimpleGraph V}
    {d : ℝ} {s t : Finset V} (hdense : IsCutDense G d s) (hd : 0 ≤ d) (hHG : H ≤ G)
    (ht : t ⊆ s)
    (hloss : ∀ v ∈ t, (degreeIn (G \ H) s v : ℝ) + ((s \ t).card : ℝ) ≤ d * (t.card : ℝ) / 4) :
    IsCutDense H (d / 2) t := by
  have hsmall (a : Finset V) (ha : a ⊆ t) (hle : a.card ≤ (t \ a).card) :
      d / 2 * (a.card : ℝ) * ((t \ a).card : ℝ) ≤ (crossEdges H a (t \ a) : ℝ) := by
    let b := t \ a
    let f := s \ t
    have hf : Disjoint f b := (disjoint_sdiff_self_left : Disjoint f t).mono_right Finset.sdiff_subset
    have hsb : f ∪ b = s \ a := Finset.sdiff_union_sdiff_cancel ht ha
    have hb : b ⊆ s \ a := fun v hv ↦ by
      obtain ⟨hvt, hva⟩ := Finset.mem_sdiff.mp hv
      exact Finset.mem_sdiff.mpr ⟨ht hvt, hva⟩
    have htb : (t.card : ℝ) ≤ 2 * (b.card : ℝ) := by
      have hba : (b.card : ℝ) + (a.card : ℝ) = (t.card : ℝ) := by
        exact_mod_cast Finset.card_sdiff_add_card_eq_card ha
      have hle' : (a.card : ℝ) ≤ (b.card : ℝ) := by exact_mod_cast hle
      linarith only [hba, hle']
    have hbudget : d * (t.card : ℝ) / 4 ≤ (d / 2) * (b.card : ℝ) := by
      calc
        _ ≤ d * (2 * (b.card : ℝ)) / 4 := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left htb hd) (by norm_num)
        _ = _ := by ring
    have hdeg (v : V) (hv : v ∈ a) :
        (degreeIn G (s \ a) v : ℝ) ≤ (degreeIn H b v : ℝ) + d / 2 * (b.card : ℝ) := by
      have hg : (degreeIn G (s \ a) v : ℝ) = (degreeIn G f v : ℝ) + (degreeIn G b v : ℝ) := by
        rw [← hsb, degreeIn_union G hf v, Nat.cast_add]
      have hH : (degreeIn H b v : ℝ) + (degreeIn (G \ H) b v : ℝ) = (degreeIn G b v : ℝ) := by
        exact_mod_cast degreeIn_subgraph_add_sdiff hHG b v
      have hdel : (degreeIn (G \ H) b v : ℝ) ≤ (degreeIn (G \ H) s v : ℝ) := by
        exact_mod_cast degreeIn_mono (G \ H) (Finset.sdiff_subset.trans ht : b ⊆ s) v
      have hF : (degreeIn G f v : ℝ) ≤ (f.card : ℝ) := by exact_mod_cast degreeIn_le_card G f v
      linarith only [hg, hH, hdel, hF, hloss v (ha hv), hbudget]
    have hcross : (crossEdges G a (s \ a) : ℝ) ≤
        (crossEdges H a b : ℝ) + (a.card : ℝ) * (d / 2 * (b.card : ℝ)) := by
      simp only [crossEdges, Nat.cast_sum]
      calc
        _ ≤ ∑ v ∈ a, ((degreeIn H b v : ℝ) + d / 2 * (b.card : ℝ)) := Finset.sum_le_sum hdeg
        _ = _ := by simp [Finset.sum_add_distrib, nsmul_eq_mul]
    have hdAB : d * (a.card : ℝ) * (b.card : ℝ) ≤ (crossEdges G a (s \ a) : ℝ) := by
      have hcard : (b.card : ℝ) ≤ ((s \ a).card : ℝ) := by exact_mod_cast Finset.card_le_card hb
      exact (mul_le_mul_of_nonneg_left hcard (by positivity)).trans (hdense a (ha.trans ht))
    change d / 2 * (a.card : ℝ) * (b.card : ℝ) ≤ (crossEdges H a b : ℝ)
    nlinarith only [hcross, hdAB]
  intro a ha
  by_cases hle : a.card ≤ (t \ a).card
  · exact hsmall a ha hle
  · have hb : t \ (t \ a) = a := Finset.sdiff_sdiff_eq_self ha
    have hle' : (t \ a).card ≤ (t \ (t \ a)).card := by
      rw [hb]
      exact (lt_of_not_ge hle).le
    have h := hsmall (t \ a) Finset.sdiff_subset hle'
    rw [hb, crossEdges_comm H (t \ a) a] at h
    convert h using 1; ring


/-- In a `d`-cut dense cluster, every nonempty `a` has at least
`(d/2) * |s \ a|` outside vertices with at least `(d/2) * |a|` neighbors
in `a`. Iteration, starting at a target's neighborhood, supplies the
large lists for deterministic short routing. -/
theorem IsCutDense.exists_growth_step [DecidableEq V] {G : SimpleGraph V}
    {d : ℝ} {s a : Finset V} (hdense : IsCutDense G d s) (hd : 0 ≤ d)
    (ha : a ⊆ s) (ha' : a.Nonempty) :
    ∃ t ⊆ s \ a, d / 2 * ((s \ a).card : ℝ) ≤ (t.card : ℝ) ∧
      ∀ v ∈ t, d / 2 * (a.card : ℝ) ≤ (degreeIn G a v : ℝ) := by
  let b := s \ a
  let good (v : V) : Prop := d / 2 * (a.card : ℝ) ≤ (degreeIn G a v : ℝ)
  let t := b.filter good
  let u := b.filter (fun v ↦ ¬ good v)
  have htd : (∑ v ∈ t, (degreeIn G a v : ℝ)) ≤ (t.card : ℝ) * (a.card : ℝ) := by
    calc
      _ ≤ ∑ _v ∈ t, (a.card : ℝ) := Finset.sum_le_sum fun v _ ↦ by
        exact_mod_cast degreeIn_le_card G a v
      _ = _ := by simp [nsmul_eq_mul]
  have hud : (∑ v ∈ u, (degreeIn G a v : ℝ)) ≤ (s \ a).card * (d / 2 * (a.card : ℝ)) := by
    calc
      _ ≤ ∑ _v ∈ u, d / 2 * (a.card : ℝ) := Finset.sum_le_sum fun _ hv ↦
        (lt_of_not_ge (Finset.mem_filter.mp hv).2).le
      _ = (u.card : ℝ) * (d / 2 * (a.card : ℝ)) := by simp [nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le b (fun v ↦ ¬ good v))
        (by positivity)
  have htud : (∑ v ∈ t, (degreeIn G a v : ℝ)) + (∑ v ∈ u, (degreeIn G a v : ℝ)) =
      (crossEdges G b a : ℝ) := by
    simpa only [crossEdges, Nat.cast_sum] using Finset.sum_filter_add_sum_filter_not b good
      (fun v ↦ (degreeIn G a v : ℝ))
  have hc := hdense a ha
  change d * (a.card : ℝ) * (b.card : ℝ) ≤ (crossEdges G a b : ℝ) at hc
  rw [crossEdges_comm G a b] at hc
  refine ⟨t, Finset.filter_subset _ _, ?_, fun _ hv ↦ (Finset.mem_filter.mp hv).2⟩
  have han : 0 < (a.card : ℝ) := by exact_mod_cast ha'.card_pos
  apply le_of_mul_le_mul_right _ han
  change d / 2 * (b.card : ℝ) * (a.card : ℝ) ≤ (t.card : ℝ) * (a.card : ℝ)
  change (∑ v ∈ u, (degreeIn G a v : ℝ)) ≤ (b.card : ℝ) * (d / 2 * (a.card : ℝ)) at hud
  nlinarith only [htd, hud, htud, hc]

end Erdos184.CutDense
