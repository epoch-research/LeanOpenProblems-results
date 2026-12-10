import Submission.Core

/-! # Splitting dense graphs at one fault rank

All degrees and all three parts of a cut are taken on the original vertex type.
The forest records losses since the beginning of the hierarchy, not since the
beginning of the current rank.
-/

open Finset SimpleGraph
open scoped Classical

namespace EGSolve.Hierarchy

variable {V : Type*}

/-- Number of neighbors of `v` in the specified set of physical vertices. -/
noncomputable def degreeTo (G : SimpleGraph V) (B : Finset V) (v : V) : ℕ :=
  (B.filter (G.Adj v)).card

/-- Union of all blocks of a family. -/
noncomputable def cover (P : Finset (Finset V)) : Finset V := P.biUnion id

@[simp] theorem mem_cover {P : Finset (Finset V)} {v : V} :
    v ∈ cover P ↔ ∃ B ∈ P, v ∈ B := mem_biUnion

/-- Two exclusive, nonempty shores in `B` separated by at most `K` deleted
vertices. No condition is imposed on edges to the deleted vertices. -/
structure Shores (B A C : Finset V) (K : ℕ) : Prop where
  left_nonempty : A.Nonempty
  right_nonempty : C.Nonempty
  disjoint : Disjoint A C
  sub : A ∪ C ⊆ B
  deleted : (B \ (A ∪ C)).card ≤ K

/-- Robustness against simultaneous vertex and maximum-degree edge faults. -/
def Robust (G : SimpleGraph V) (B : Finset V) (K D : ℕ) : Prop :=
  ∀ A C, Shores B A C K →
    (∃ v ∈ A, D < degreeTo G C v) ∨ (∃ v ∈ C, D < degreeTo G A v)

theorem degreeTo_mono {G : SimpleGraph V} {A B : Finset V} (h : A ⊆ B) (v : V) :
    degreeTo G A v ≤ degreeTo G B v := card_le_card (filter_subset_filter _ h)

theorem degreeTo_le_card (G : SimpleGraph V) (A : Finset V) (v : V) :
    degreeTo G A v ≤ A.card := card_filter_le ..

theorem degreeTo_univ [Fintype V] (G : SimpleGraph V) (v : V) :
    degreeTo G univ v = G.degree v := by
  classical
  change #(univ.filter (G.Adj v)) = #(G.neighborFinset v)
  congr 1
  ext y
  simp

private theorem degreeTo_union_le (G : SimpleGraph V) (A B : Finset V) (v : V) :
    degreeTo G (A ∪ B) v ≤ degreeTo G A v + degreeTo G B v := by
  classical
  simp only [degreeTo, filter_union]
  apply card_union_le

/-- Every new block is contained in some old block. -/
def Refines (R P : Finset (Finset V)) : Prop := ∀ b ∈ R, ∃ B ∈ P, b ⊆ B

theorem Refines.refl (P : Finset (Finset V)) : Refines P P := fun B h => ⟨B,h,Subset.rfl⟩

theorem Refines.trans {R P S : Finset (Finset V)} (h : Refines R P) (g : Refines P S) :
    Refines R S := by
  intro r hr
  obtain ⟨p,hp,hrp⟩ := h r hr
  obtain ⟨s,hs,hps⟩ := g p hp
  exact ⟨s,hs,hrp.trans hps⟩

theorem Refines.cover_subset {R P : Finset (Finset V)} (h : Refines R P) : cover R ⊆ cover P := by
  intro x hx
  obtain ⟨b,hb,hx⟩ := mem_cover.mp hx
  obtain ⟨B,hB,hs⟩ := h b hb
  exact mem_cover.mpr ⟨B,hB,hs hx⟩

variable [Fintype V]

/-- Accounting after `s` binary splits, at a rank of edge threshold `D`.
`M` bounds thresholds across *all* ranks. -/
structure Forest (G : SimpleGraph V) (d K M D s : ℕ) (P : Finset (Finset V)) : Prop where
  pairwise : (P : Set (Finset V)).PairwiseDisjoint id
  nonempty : ∀ B ∈ P, B.Nonempty
  count : P.card = s + 1
  lost : (univ \ cover P).card ≤ s * K
  degree : ∀ B ∈ P, ∀ v ∈ B, d ≤ degreeTo G B v + s * (K + M)
  cross : ∀ B ∈ P, ∀ v ∈ B, degreeTo G (cover P \ B) v ≤ s * D

variable {G : SimpleGraph V} {q d K M D s : ℕ} {P : Finset (Finset V)}

theorem Forest.start (hn : 0 < Fintype.card V) (hdeg : ∀ v, d ≤ G.degree v) :
    Forest G d K M D 0 {univ} := by
  classical
  have hu : (univ : Finset V).Nonempty := card_pos.mp (by simpa using hn)
  constructor
  · simp
  · simpa using hu
  · simp
  · simp [cover]
  · simpa [degreeTo_univ] using hdeg
  · simp [cover, degreeTo]

theorem Forest.raise {D' : ℕ} (h : Forest G d K M D s P) (hle : D ≤ D') :
    Forest G d K M D' s P :=
  { h with cross := fun B hB v hv => (h.cross B hB v hv).trans (Nat.mul_le_mul_left s hle) }

/-- As long as at most `2*q` splits have occurred, every block is large and
retains at least half of the starting minimum degree. -/
theorem Forest.local_bounds (h : Forest G d K M D s P) (hs : s ≤ 2*q)
    (hd : Fintype.card V ≤ q*d) (hslack : 2*(2*q*(K+M)) ≤ d) {B : Finset V} (hB : B ∈ P) :
    Fintype.card V ≤ (2*q)*B.card ∧ ∀ v ∈ B, d ≤ 2*degreeTo G B v := by
  have ht := Nat.mul_le_mul_right (K+M) hs
  have hi v (hv : v ∈ B) := h.degree B hB v hv
  have hmin (v) (hv : v ∈ B) : d ≤ 2 * degreeTo G B v := by have := hi v hv; omega
  refine ⟨?_,hmin⟩
  obtain ⟨v,hv⟩ := h.nonempty B hB
  calc Fintype.card V ≤ q*d := hd
       _ ≤ q*(2 * B.card) := Nat.mul_le_mul_left _ ((hmin v hv).trans
         (Nat.mul_le_mul_left _ (degreeTo_le_card G B v)))
       _ = _ := by ring

theorem Forest.count_bound (h : Forest G d K M D s P) (hs : s ≤ 2*q)
    (hn : 0 < Fintype.card V) (hd : Fintype.card V ≤ q*d) (hslack : 2*(2*q*(K+M)) ≤ d) :
    P.card ≤ 2*q := by
  classical
  have hi := sum_le_sum fun B hB => (h.local_bounds hs hd hslack hB).1
  rw [sum_const, nsmul_eq_mul, ← mul_sum] at hi
  have he : (cover P).card = ∑ B ∈ P, B.card := card_biUnion h.pairwise
  rw [← he] at hi
  exact Nat.le_of_mul_le_mul_right (hi.trans (Nat.mul_le_mul_left _ (card_le_univ _))) hn

omit [Fintype V] in
private theorem Shores.swap {A B C : Finset V} (h : Shores B A C K) : Shores B C A K := by
  exact ⟨h.right_nonempty,h.left_nonempty,h.disjoint.symm,by simpa [union_comm] using h.sub,
    by simpa [union_comm] using h.deleted⟩

omit [Fintype V] in
private theorem Shores.degree_child {A B C : Finset V} (h : Shores B A C K) {v : V}
    (hc : degreeTo G C v ≤ D) : degreeTo G B v ≤ degreeTo G A v + (K + D) := by
  classical
  let Z := B \ (A ∪ C)
  have he : B = (A ∪ C) ∪ Z := (union_sdiff_of_subset h.sub).symm
  calc degreeTo G B v = degreeTo G ((A ∪ C) ∪ Z) v := congrArg (fun t => degreeTo G t v) he
       _ ≤ degreeTo G (A ∪ C) v + degreeTo G Z v := degreeTo_union_le ..
       _ ≤ (degreeTo G A v + degreeTo G C v) + Z.card :=
         Nat.add_le_add (degreeTo_union_le ..) (degreeTo_le_card ..)
       _ ≤ _ := by have hz : Z.card ≤ K := h.deleted; omega

omit [Fintype V] in
theorem eq_of_common_vertex {P : Finset (Finset V)}
    (hp : (P : Set (Finset V)).PairwiseDisjoint id) {a b : Finset V} (ha : a ∈ P) (hb : b ∈ P)
    {x : V} (hx : x ∈ a) (hy : x ∈ b) : a = b := by
  by_contra hn
  exact disjoint_left.mp (hp ha hb hn) hx hy

/-- One bad cut increases the split counter by exactly one. In particular,
only the bounded crossing edges (not the discarded separator) are charged to
future interblock degree. -/
private theorem Forest.split (h : Forest G d K M D s P) (hDM : D ≤ M)
    {B A C : Finset V} (hB : B ∈ P) (cut : Shores B A C K)
    (hAC : ∀ v ∈ A, degreeTo G C v ≤ D) (hCA : ∀ v ∈ C, degreeTo G A v ≤ D) :
    ∃ R, Refines R P ∧ Forest G d K M D (s+1) R := by
  classical
  let E := P.erase B
  let R := insert A (insert C E)
  have hA : A ⊆ B := subset_union_left.trans cut.sub
  have hC : C ⊆ B := subset_union_right.trans cut.sub
  have hj {b : Finset V} (hb : b ∈ E) : Disjoint B b :=
    h.pairwise hB (mem_erase.mp hb).2 (mem_erase.mp hb).1.symm
  have hjA {b : Finset V} (hb : b ∈ E) : Disjoint A b := (hj hb).mono_left hA
  have hjC {b : Finset V} (hb : b ∈ E) : Disjoint C b := (hj hb).mono_left hC
  have off {a : Finset V} (ha : a.Nonempty) (hj' : ∀ b ∈ E, Disjoint a b) : a ∉ E := by
    intro hm
    obtain ⟨x,hx⟩ := ha
    exact disjoint_left.mp (hj' a hm) hx hx
  have hne : A ≠ C := by
    intro he
    obtain ⟨x,hx⟩ := cut.left_nonempty
    exact disjoint_left.mp cut.disjoint hx (he ▸ hx)
  have hm {b : Finset V} : b ∈ R ↔ b = A ∨ b = C ∨ b ∈ E := by simp [R]
  have hr : Refines R P := by
    intro b hb
    rcases hm.mp hb with rfl | rfl | he
    · exact ⟨B,hB,hA⟩
    · exact ⟨B,hB,hC⟩
    · exact ⟨b,mem_of_mem_erase he,Subset.rfl⟩
  have he (b : Finset V) (hb : b ∈ E) : b ∈ R := hm.mpr (Or.inr (Or.inr hb))
  have hcovA : A ⊆ cover R := fun _ hx => mem_cover.mpr ⟨A,hm.mpr (Or.inl rfl),hx⟩
  have hcovC : C ⊆ cover R := fun _ hx => mem_cover.mpr ⟨C,hm.mpr (Or.inr (Or.inl rfl)),hx⟩
  have hin {x : V} (hx : x ∈ cover R) (hb : x ∈ B) : x ∈ A ∨ x ∈ C := by
    obtain ⟨b,hm',hx'⟩ := mem_cover.mp hx
    rcases hm.mp hm' with rfl | rfl | he'
    · exact Or.inl hx'
    · exact Or.inr hx'
    · exact (disjoint_left.mp (hj he') hb hx').elim
  refine ⟨R,hr,?_⟩
  constructor
  · have hjE : (E : Set (Finset V)).PairwiseDisjoint id := fun _ ha _ hb hn => h.pairwise (mem_of_mem_erase ha) (mem_of_mem_erase hb) hn
    simp only [R, coe_insert, Set.pairwiseDisjoint_insert]
    exact ⟨⟨hjE,fun b hb _ => hjC hb⟩,fun b hb _ => by
      rcases Set.mem_insert_iff.mp hb with rfl | hb
      · exact cut.disjoint
      · exact hjA hb⟩
  · intro b hb
    rcases hm.mp hb with rfl | rfl | he'
    · exact cut.left_nonempty
    · exact cut.right_nonempty
    · exact h.nonempty b (mem_of_mem_erase he')
  · have hcE := off cut.right_nonempty (fun _ hb => hjC hb)
    have haE := off cut.left_nonempty (fun _ hb => hjA hb)
    have ha' : A ∉ insert C E := by simp [hne,haE]
    change (insert A (insert C E)).card = _
    rw [card_insert_of_notMem ha',card_insert_of_notMem hcE]
    simp only [E,card_erase_of_mem hB,h.count]
    omega
  · have hsub : univ \ cover R ⊆ (univ \ cover P) ∪ (B \ (A ∪ C)) := by
      intro x hx
      have hx' := (mem_sdiff.mp hx).2
      by_cases hp : x ∈ cover P
      · obtain ⟨b,hb,hxb⟩ := mem_cover.mp hp
        have hb' : b = B := by
          by_contra hne'
          exact hx' (mem_cover.mpr ⟨b,he b (mem_erase.mpr ⟨hne',hb⟩),hxb⟩)
        exact mem_union_right _ (mem_sdiff.mpr ⟨hb' ▸ hxb,fun hu => (mem_union.mp hu).elim
          (fun ha => hx' (hcovA ha)) (fun hc => hx' (hcovC hc))⟩)
      · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_univ _,hp⟩)
    calc _ ≤ _ := card_le_card hsub
         _ ≤ _ := card_union_le ..
         _ ≤ s*K + K := Nat.add_le_add h.lost cut.deleted
         _ = _ := by ring
  · intro b hb v hv
    rw [Nat.add_mul,one_mul]
    rcases hm.mp hb with rfl | rfl | he'
    · have := h.degree B hB v (hA hv)
      have := cut.degree_child (hAC v hv)
      omega
    · have := h.degree B hB v (hC hv)
      have := cut.swap.degree_child (hCA v hv)
      omega
    · have := h.degree b (mem_of_mem_erase he') v hv
      omega
  · intro b hb v hv
    rw [Nat.add_mul,one_mul]
    have child (a c : Finset V) (har : a ⊆ B) (hv' : v ∈ a) (hc : degreeTo G c v ≤ D)
        (hi : ∀ x ∈ cover R, x ∈ B → x ∈ a ∨ x ∈ c) :
        degreeTo G (cover R \ a) v ≤ s*D + D := by
      have ht : cover R \ a ⊆ (cover P \ B) ∪ c := by
        intro x hx
        obtain ⟨hr',ha'⟩ := mem_sdiff.mp hx
        by_cases hb' : x ∈ B
        · exact mem_union_right _ ((hi x hr' hb').resolve_left ha')
        · exact mem_union_left _ (mem_sdiff.mpr ⟨hr.cover_subset hr', hb'⟩)
      exact (degreeTo_mono ht _).trans ((degreeTo_union_le ..).trans
        (Nat.add_le_add (h.cross B hB v (har hv')) hc))
    rcases hm.mp hb with rfl | rfl | he'
    · exact child _ _ hA hv (hAC v hv) (fun _ hx hb' => hin hx hb')
    · exact child _ _ hC hv (hCA v hv) (fun _ hx hb' => (hin hx hb').symm)
    · exact (degreeTo_mono (sdiff_subset_sdiff_left b hr.cover_subset) v).trans
        ((h.cross b (mem_of_mem_erase he') v hv).trans (Nat.le_add_right ..))

/-- Completely refine one rank. The global cap on splits is proved during
refinement; no minimum degree is assumed after an unbounded sequence of cuts. -/
theorem refine_rank (hn : 0 < Fintype.card V) (hd : Fintype.card V ≤ q*d)
    (hslack : 2*(2*q*(K+M)) ≤ d) (hDM : D ≤ M) (h : Forest G d K M D s P) (hs : s ≤ 2*q) :
    ∃ t R, Refines R P ∧ Forest G d K M D t R ∧ t ≤ 2*q ∧ ∀ B ∈ R, Robust G B K D := by
  classical
  induction bound : 2*q - s using Nat.strong_induction_on generalizing s P with
  | h bound ih =>
    by_cases hg : ∀ B ∈ P, Robust G B K D
    · exact ⟨s,P,.refl P,h,hs,hg⟩
    · simp only [Robust, not_forall, not_or, not_exists, not_and, not_lt] at hg
      obtain ⟨B,hB,A,C,cut,ha,hc⟩ := hg
      obtain ⟨R,hr,hR⟩ := h.split hDM hB cut ha hc
      have hc' := h.count_bound hs hn hd hslack
      rw [h.count] at hc'
      obtain ⟨t,S,hSR,ht,ht',hall⟩ := ih (2*q-(s+1)) (by omega) hR hc' rfl
      exact ⟨t,S,hSR.trans hr,ht,ht',hall⟩

end EGSolve.Hierarchy
