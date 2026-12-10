import FormalConjecturesUtil

/-! # Mixed vertex/edge separators in a finite simple graph

An intolerant induced part admits a split into two nonempty shores, with at
most `b` vertices removed and only edges of a degree-`b` witness crossing.
We re-test in the **original induced graphs**, not with those edges spent.
The stage invariant counts splits globally, not just along a branch.
-/

open SimpleGraph
open scoped Classical

namespace EG184Work.Tolerant184

variable {V : Type*} [Fintype V]

/-- Neighbors in `P`, with their original labels. -/
noncomputable def neighborsIn (G : SimpleGraph V) (P : Finset V) (v : V) : Finset V :=
  G.neighborFinset v ∩ P

@[simp] theorem mem_neighborsIn {G : SimpleGraph V} {P : Finset V} {v w : V} :
    w ∈ neighborsIn G P v ↔ G.Adj v w ∧ w ∈ P := by simp [neighborsIn]

/-- Internal degree, on ambient vertex labels (also defined for a vertex outside `P`). -/
noncomputable def degreeInto (G : SimpleGraph V) (P : Finset V) (v : V) : ℕ :=
  (neighborsIn G P v).card

theorem degreeInto_eq_induce (G : SimpleGraph V) (P : Finset V) (v : (P : Set V)) :
    degreeInto G P v = (G.induce (P : Set V)).degree v := by
  simpa only [degreeInto, neighborsIn, Finset.card_map, Finset.toFinset_coe, card_neighborFinset_eq_degree,
    ← card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard]
    using (congrArg Finset.card (map_neighborFinset_induce (G := G) v)).symm

/-- No two nonempty surviving sides are separated. This makes sense even for
zero or one surviving vertex. The forbidden set may include vertices outside the part. -/
def MixedTolerant (G : SimpleGraph V) (P : Finset V) (b : ℕ) : Prop :=
  ∀ D : SimpleGraph V, D ≤ G → D.maxDegree ≤ b → ∀ F : Finset V, F.card ≤ b →
    ((G \ D).induce (↑(P \ F) : Set V)).Preconnected

/-- A certificate of a single mixed split. The edge witness is *not* deleted
from any future graph: it just contains all original cross-shore edges. -/
structure MixedCut (G : SimpleGraph V) (P : Finset V) (b : ℕ) where
  removed : Finset V
  removed_subset : removed ⊆ P
  removed_le : removed.card ≤ b
  edges : SimpleGraph V
  edges_le : edges ≤ G
  maxDegree_le : edges.maxDegree ≤ b
  left : Finset V
  right : Finset V
  left_nonempty : left.Nonempty
  right_nonempty : right.Nonempty
  disjoint : Disjoint left right
  shores : left ∪ right = P \ removed
  cross : ∀ x ∈ left, ∀ y ∈ right, G.Adj x y → edges.Adj x y

/-- Split off one reachable class after both adversarial deletions. -/
theorem mixedCut_of_not_tolerant {G : SimpleGraph V} {P : Finset V} {b : ℕ}
    (h : ¬ MixedTolerant G P b) : Nonempty (MixedCut G P b) := by
  classical
  unfold MixedTolerant at h
  push Not at h
  obtain ⟨D, hDG, hD, F, hF, hn⟩ := h
  let R := P \ F
  let K := (G \ D).induce (R : Set V)
  change ¬ ∀ x y, K.Reachable x y at hn
  push Not at hn
  obtain ⟨u, v, huv⟩ := hn
  let A := R.filter fun z ↦ ∃ hz : z ∈ R, K.Reachable u ⟨z, hz⟩
  have hAR : A ⊆ R := Finset.filter_subset _ _
  have hu : u.val ∈ A := Finset.mem_filter.mpr ⟨u.prop, u.prop, .rfl⟩
  have hv : v.val ∉ A := fun hv ↦ huv (Finset.mem_filter.mp hv).2.choose_spec
  refine ⟨⟨P ∩ F, Finset.inter_subset_left, (Finset.card_le_card Finset.inter_subset_right).trans hF,
    D, hDG, hD, A, R \ A, ⟨_, hu⟩, ⟨_, Finset.mem_sdiff.mpr ⟨v.prop, hv⟩⟩,
    Finset.disjoint_sdiff, ?_, ?_⟩⟩
  · rw [Finset.union_sdiff_of_subset hAR]
    ext z; simp [R]
  · intro x hx y hy hxy
    by_contra he
    obtain ⟨hyR, hny⟩ := Finset.mem_sdiff.mp hy
    obtain ⟨_, hxR, hr⟩ := Finset.mem_filter.mp hx
    have ha : K.Adj ⟨x, hxR⟩ ⟨y, hyR⟩ := ⟨hxy, he⟩
    exact hny (Finset.mem_filter.mpr ⟨hyR, hyR, hr.trans ha.reachable⟩)

/-- Charge each old neighbor to a retained neighbor, a forbidden vertex, or
an edge of `D` incident to `v`. This also gives the degree estimate during routing. -/
theorem degreeInto_delete_le (G D : SimpleGraph V) (P F : Finset V) (v : V) :
    degreeInto G P v ≤ degreeInto (G \ D) (P \ F) v + F.card + D.degree v := by
  classical
  let N := neighborsIn (G \ D) (P \ F) v
  have hsub : neighborsIn G P v ⊆ (N ∪ F) ∪ D.neighborFinset v := by
    intro w hw
    obtain ⟨hG, hP⟩ := mem_neighborsIn.mp hw
    by_cases he : D.Adj v w
    · exact Finset.mem_union_right _ ((D.mem_neighborFinset ..).mpr he)
    by_cases hf : w ∈ F
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hf)
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (mem_neighborsIn.mpr
      ⟨⟨hG, he⟩,
        Finset.mem_sdiff.mpr ⟨hP, hf⟩⟩))
  calc
    _ ≤ ((N ∪ F) ∪ D.neighborFinset v).card := Finset.card_le_card hsub
    _ ≤ (N ∪ F).card + (D.neighborFinset v).card := Finset.card_union_le ..
    _ ≤ _ := by rw [card_neighborFinset_eq_degree]; exact Nat.add_le_add_right (Finset.card_union_le N F) _

namespace MixedCut

variable {G : SimpleGraph V} {P : Finset V} {b : ℕ} (c : MixedCut G P b)

theorem left_subset : c.left ⊆ P := fun _ hx ↦ Finset.sdiff_subset
  (c.shores ▸ Finset.mem_union_left c.right hx)

theorem right_subset : c.right ⊆ P := fun _ hx ↦ Finset.sdiff_subset
  (c.shores ▸ Finset.mem_union_right c.left hx)

/-- The degree loss bound holds in each **original** induced child. -/
theorem loss {Q : Finset V} (hQ : Q = c.left ∨ Q = c.right) {v : V} (hv : v ∈ Q) :
    degreeInto G P v ≤ degreeInto G Q v + 2 * b := by
  classical
  have hsub : neighborsIn (G \ c.edges) (P \ c.removed) v ⊆ neighborsIn G Q v := by
    intro w hw
    obtain ⟨⟨hG, hE⟩, hwR⟩ := mem_neighborsIn.mp hw
    refine mem_neighborsIn.mpr ⟨hG, ?_⟩
    rw [← c.shores] at hwR
    rcases hQ with rfl | rfl
    · exact (Finset.mem_union.mp hwR).resolve_right fun hw ↦ hE (c.cross v hv w hw hG)
    · exact (Finset.mem_union.mp hwR).resolve_left fun hw ↦ hE (c.cross w hw v hv hG.symm).symm
  have hn : degreeInto (G \ c.edges) (P \ c.removed) v ≤ degreeInto G Q v :=
    Finset.card_le_card hsub
  have he := (c.edges.degree_le_maxDegree v).trans c.maxDegree_le
  have hf := c.removed_le
  have h := degreeInto_delete_le G c.edges P c.removed v
  omega

end MixedCut

/-- `SplitHistory G b j C` certifies that `C` is obtainable in exactly `j`
legal mixed splits from the whole vertex set (no parts for the empty host).
Each node keeps the very same host `G`; only its vertex set is refined. -/
inductive SplitHistory (G : SimpleGraph V) (b : ℕ) : ℕ → Finset (Finset V) → Prop where
  | empty (h : IsEmpty V) : SplitHistory G b 0 ∅
  | root (h : Nonempty V) : SplitHistory G b 0 {Finset.univ}
  | split {j : ℕ} {C : Finset (Finset V)} {P : Finset V}
      (before : SplitHistory G b j C) (hP : P ∈ C) (c : MixedCut G P b) :
      SplitHistory G b (j + 1) (insert c.left (insert c.right (C.erase P)))

/-- Information after `j` splits, before testing for tolerance. -/
private structure Stage (G : SimpleGraph V) (a b j : ℕ) (C : Finset (Finset V)) : Prop where
  disjoint : (C : Set (Finset V)).PairwiseDisjoint id
  nonempty : ∀ P ∈ C, P.Nonempty
  size : C.card = j + 1
  loss : ∀ P ∈ C, ∀ v ∈ P, a ≤ degreeInto G P v + (2 * j) * b
  omitted : (C.biUnion id)ᶜ.card ≤ j * b
  history : SplitHistory G b j C

private theorem stage_succ {G : SimpleGraph V} {a b j : ℕ} {C : Finset (Finset V)}
    (s : Stage G a b j C) {P : Finset V} (hP : P ∈ C) (c : MixedCut G P b) :
    ∃ C', Stage G a b (j+1) C' := by
  classical
  let E := C.erase P
  let C' := insert c.left (insert c.right E)
  have hd0 : (E : Set (Finset V)).PairwiseDisjoint id := fun _ h _ h' hne ↦
    s.disjoint (Finset.mem_erase.mp h).2 (Finset.mem_erase.mp h').2 hne
  have hdP (Q) (hQ : Q ∈ E) : Disjoint P Q :=
    s.disjoint hP (Finset.mem_erase.mp hQ).2 (Finset.mem_erase.mp hQ).1.symm
  have hdL (Q) (hQ : Q ∈ E) : Disjoint c.left Q := (hdP Q hQ).mono_left c.left_subset
  have hdR (Q) (hQ : Q ∈ E) : Disjoint c.right Q := (hdP Q hQ).mono_left c.right_subset
  have hR : c.right ∉ E := fun h ↦ c.right_nonempty.ne_empty (disjoint_self.mp (hdR _ h))
  have hL : c.left ∉ insert c.right E := by
    rw [Finset.mem_insert, not_or]
    exact ⟨fun h ↦ c.left_nonempty.ne_empty (disjoint_self.mp (h ▸ c.disjoint)),
      fun h ↦ c.left_nonempty.ne_empty (disjoint_self.mp (hdL _ h))⟩
  refine ⟨C', ?_, ?_, ?_, ?_, ?_, s.history.split hP c⟩
  · simp only [C', Finset.coe_insert, Set.pairwiseDisjoint_insert, id_eq]
    refine ⟨⟨hd0, fun Q hQ _ ↦ hdR Q hQ⟩, ?_⟩
    intro Q hQ _
    rcases hQ with rfl | hQ
    · exact c.disjoint
    · exact hdL Q hQ
  · intro Q hQ
    rcases Finset.mem_insert.mp hQ with rfl | hQ
    · exact c.left_nonempty
    rcases Finset.mem_insert.mp hQ with rfl | hQ
    · exact c.right_nonempty
    exact s.nonempty Q (Finset.mem_erase.mp hQ).2
  · change (insert c.left (insert c.right E)).card = _
    rw [Finset.card_insert_of_notMem hL, Finset.card_insert_of_notMem hR]
    exact congrArg (· + 1) ((Finset.card_erase_add_one hP).trans s.size)
  · intro Q hQ v hv
    have hinc : 2 * (j+1) * b = 2 * j * b + 2 * b := by ring
    rw [hinc]
    by_cases hside : Q = c.left ∨ Q = c.right
    · have h₁ := c.loss hside hv
      have hvP : v ∈ P := hside.elim (fun h ↦ c.left_subset (h ▸ hv))
        (fun h ↦ c.right_subset (h ▸ hv))
      have h₂ := s.loss P hP v hvP
      omega
    · have hQE : Q ∈ E := by simpa [C', not_or.mp hside |>.1, not_or.mp hside |>.2] using hQ
      have h := s.loss Q (Finset.mem_erase.mp hQE).2 v hv
      omega
  · have hsub : (C'.biUnion id)ᶜ ⊆ (C.biUnion id)ᶜ ∪ c.removed := by
      intro v hv
      by_cases hr : v ∈ c.removed
      · exact Finset.mem_union_right _ hr
      apply Finset.mem_union_left _ (Finset.mem_compl.mpr ?_)
      intro h
      obtain ⟨Q, hQC, hvQ⟩ := Finset.mem_biUnion.mp h
      apply Finset.mem_compl.mp hv
      by_cases hQP : Q = P
      · subst Q
        have hh : v ∈ c.left ∪ c.right := c.shores ▸ Finset.mem_sdiff.mpr ⟨hvQ, hr⟩
        rcases Finset.mem_union.mp hh with h | h
        · exact Finset.mem_biUnion.mpr ⟨c.left, by simp [C'], h⟩
        · exact Finset.mem_biUnion.mpr ⟨c.right, by simp [C'], h⟩
      · exact Finset.mem_biUnion.mpr ⟨Q, by simp [C', E, hQP, hQC], hvQ⟩
    calc
      _ ≤ _ := Finset.card_le_card hsub
      _ ≤ (C.biUnion id)ᶜ.card + c.removed.card := Finset.card_union_le ..
      _ ≤ j * b + b := Nat.add_le_add s.omitted c.removed_le
      _ = _ := (Nat.succ_mul ..).symm

/-- At any stage still under the split cap, the cumulative per-vertex loss
`2*j*b` is at most `a/25`, without a rounding assumption on `a`. -/
private theorem stage_budget {h a b j : ℕ} (ha : 0 < a) (hb : 100 * h * b ≤ a^2)
    (hj : j ≤ 2 * h / a) : 50 * (j * b) ≤ a := by
  apply Nat.le_of_mul_le_mul_right _ ha
  calc
    50 * (j * b) * a = (j * a) * (50 * b) := by ring
    _ ≤ (2 * h) * (50 * b) := Nat.mul_le_mul_right _ ((Nat.le_div_iff_mul_le ha).mp hj)
    _ = 100 * h * b := by ring
    _ ≤ a * a := by simpa [pow_two] using hb

private theorem stage_dense {G : SimpleGraph V} {a b j : ℕ} {C : Finset (Finset V)}
    (s : Stage G a b j C) (ha : 0 < a) (hb : 100 * Fintype.card V * b ≤ a^2)
    (hj : j ≤ 2 * Fintype.card V / a) {P : Finset V} (hP : P ∈ C) {v : V} (hv : v ∈ P) :
    24 * a ≤ 25 * degreeInto G P v := by
  have h₁ := stage_budget ha hb hj
  have h₂ := s.loss P hP v hv
  rw [Nat.mul_assoc] at h₂
  omega

private theorem stage_count {G : SimpleGraph V} {a b j : ℕ} {C : Finset (Finset V)}
    (s : Stage G a b j C) (ha : 0 < a) (hb : 100 * Fintype.card V * b ≤ a^2)
    (hj : j ≤ 2 * Fintype.card V / a) : C.card ≤ 2 * Fintype.card V / a := by
  apply (Nat.le_div_iff_mul_le ha).mpr
  have hsize (P) (hP : P ∈ C) : a ≤ 2 * P.card := by
    obtain ⟨v, hv⟩ := s.nonempty P hP
    have h := stage_dense s ha hb hj hP hv
    have h' : degreeInto G P v ≤ P.card := Finset.card_le_card Finset.inter_subset_right
    omega
  calc
    C.card * a = ∑ _P ∈ C, a := by simp
    _ ≤ ∑ P ∈ C, 2 * P.card := Finset.sum_le_sum hsize
    _ = 2 * (C.biUnion id).card := by rw [Finset.card_biUnion s.disjoint, Finset.mul_sum]; rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (Finset.card_le_univ _)

private theorem stage_zero [Nonempty V] {G : SimpleGraph V} {a b : ℕ}
    (hd : ∀ v, a ≤ G.degree v) : Stage G a b 0 {Finset.univ} := by
  constructor
  · simp
  · simp
  · simp
  · simpa [degreeInto, neighborsIn] using hd
  · simp
  · exact .root inferInstance

/-- A certificate for the separator, before extracting short paths. `S` is
exactly the omitted set. Both size bounds use natural (floor) division.
`private_degree` is the audit's stronger 96% estimate; `history` witnesses
the actual sequence of legal mixed cuts giving the family. -/
structure Separator (G : SimpleGraph V) (a b : ℕ) (S : Finset V) (parts : Finset (Finset V)) : Prop where
  pairwise_disjoint : (parts : Set (Finset V)).PairwiseDisjoint id
  parts_nonempty : ∀ P ∈ parts, P.Nonempty
  cover : parts.biUnion id = Sᶜ
  count_le : parts.card ≤ 2 * Fintype.card V / a
  omitted_per_split : S.card ≤ (parts.card - 1) * b
  omitted_le : S.card ≤ (2 * Fintype.card V / a) * b
  private_degree : ∀ P ∈ parts, 24 * a ≤ 25 * (G.induce (P : Set V)).minDegree
  tolerant : ∀ P ∈ parts, MixedTolerant G P b
  history : SplitHistory G b (parts.card - 1) parts

theorem Separator.half_degree {G : SimpleGraph V} {a b : ℕ} {S : Finset V}
    {parts : Finset (Finset V)} (s : Separator G a b S parts) {P : Finset V} (hP : P ∈ parts) :
    a ≤ 2 * (G.induce (P : Set V)).minDegree := by
  have h := s.private_degree P hP
  omega

/-- Deterministic mixed separator lemma. Maximize the number of splits subject
to the cap. At such a stage *one more split* fits numerically by `stage_count`
(the current part count is the prospective split count). Therefore there can be
no intolerant part. No lower bound on `b` is needed, and the empty host is allowed. -/
theorem exists_separator (G : SimpleGraph V) {a b : ℕ} (ha : 0 < a)
    (hd : ∀ v, a ≤ G.degree v) (hb : 100 * Fintype.card V * b ≤ a^2) :
    ∃ S parts, Separator G a b S parts := by
  classical
  cases isEmpty_or_nonempty V with
  | inl hempty =>
    refine ⟨∅, ∅, ?_⟩
    constructor <;> simp [SplitHistory.empty hempty]
  | inr hne =>
    let k := 2 * Fintype.card V / a
    let ok (j : ℕ) := ∃ C, Stage G a b j C
    let j := Nat.findGreatest ok k
    have hzero : ok 0 := ⟨_, stage_zero hd⟩
    obtain ⟨C, s⟩ : ok j := Nat.findGreatest_spec (Nat.zero_le k) hzero
    have hj : j ≤ k := Nat.findGreatest_le k
    have hc := stage_count s ha hb hj
    refine ⟨(C.biUnion id)ᶜ, C, s.disjoint, s.nonempty, by rw [compl_compl], hc, ?_,
      s.omitted.trans (Nat.mul_le_mul_right b hj), ?_, ?_, by simpa [s.size] using s.history⟩
    · simpa [s.size] using s.omitted
    · intro P hP
      have : Nonempty (P : Set V) := (s.nonempty P hP).to_subtype
      obtain ⟨v, hv⟩ := (G.induce (P : Set V)).exists_minimal_degree_vertex
      rw [hv, ← degreeInto_eq_induce]
      exact stage_dense s ha hb hj hP v.prop
    · intro P hP
      by_contra hi
      obtain ⟨c⟩ := mixedCut_of_not_tolerant hi
      have hnext : ok (j+1) := stage_succ s hP c
      have hfit : j+1 ≤ k := s.size ▸ hc
      have himp : j+1 ≤ j := Nat.le_findGreatest hfit hnext
      omega

end EG184Work.Tolerant184
