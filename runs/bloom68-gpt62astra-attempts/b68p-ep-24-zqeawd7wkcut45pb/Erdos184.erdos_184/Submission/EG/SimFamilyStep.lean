import Submission.EG.One
import Submission.EG.Cores

/-! # Replacing the current contacts of one core in a shell

`incident F B` includes *every* edge of the current shell meeting `B`.
`Move` is a witness extracted from `Simulation`, retaining its universal
lift.  Only the exterior part `away F B` is kept during this move. -/

namespace EG.SimFamily
open Cores

/-- The part of the current graph meeting `B`, not just the original contacts. -/
noncomputable def incident (F : Edges) (B : VSet) : Edges :=
  open Classical in F.filter fun e => ∃ x ∈ e, x ∈ B

/-- The part of the current graph that does not meet `B`. -/
noncomputable def away (F : Edges) (B : VSet) : Edges := F \ incident F B

@[simp] theorem mem_incident {F : Edges} {B : VSet} {x y : ℕ} :
    s(x,y) ∈ incident F B ↔ s(x,y) ∈ F ∧ (x ∈ B ∨ y ∈ B) := by
  classical simp [incident]

@[simp] theorem mem_away {F : Edges} {B : VSet} {x y : ℕ} :
    s(x,y) ∈ away F B ↔ s(x,y) ∈ F ∧ x ∉ B ∧ y ∉ B := by
  simp only [away, Finset.mem_sdiff, mem_incident]; tauto

theorem incident_subset (F : Edges) (B : VSet) : incident F B ⊆ F := by
  classical exact Finset.filter_subset ..

theorem away_union_incident (F : Edges) (B : VSet) : away F B ∪ incident F B = F :=
  Finset.sdiff_union_of_subset (incident_subset F B)

theorem on_away {S B : VSet} {F : Edges} (hg : On S F) : On (S \ B) (away F B) := by
  intro x y he
  obtain ⟨hf, hx, hy⟩ := mem_away.mp he
  obtain ⟨hxs, hys, hn⟩ := hg hf
  exact ⟨Finset.mem_sdiff.mpr ⟨hxs, hx⟩, Finset.mem_sdiff.mpr ⟨hys, hy⟩, hn⟩

/-- State of the forward pass, for the family `R` still to process. -/
structure Shell (R : Finset VSet) (S : VSet) (F : Edges) : Prop where
  graph : On S F
  contains : ∀ B ∈ R, B ⊆ S
  free : ∀ B ∈ R, ∀ ⦃x y : ℕ⦄, s(x,y) ∈ F → x ∈ B → y ∉ B

/-- Thus the entire incident part of an unprocessed core is a crossing graph. -/
theorem Shell.across {R S F B} (g : Shell R S F) (hb : B ∈ R) :
    Across (S \ B) B (incident F B) := by
  intro x y he
  obtain ⟨he, hx | hy⟩ := mem_incident.mp he
  · exact .inr ⟨Finset.mem_sdiff.mpr ⟨(g.graph he).2.1, g.free B hb he hx⟩, hx⟩
  · exact .inl ⟨Finset.mem_sdiff.mpr ⟨(g.graph he).1, fun hx => g.free B hb he hx hy⟩, hy⟩

/-- Fixed witnesses of a local simulation of the current contacts. The exterior
side in `crossing` can be weakened to all of `S \ B` *after* choosing `J`. -/
structure Move (S B : VSet) (F E : Edges) (proxies fee left : ℝ) (P : VSet) (J : Edges) : Prop where
  sub : P ⊆ B
  crossing : Across (S \ B) P J
  size : J.card ≤ (incident F B).card
  order : (P.card : ℝ) ≤ proxies
  lift : ∀ (T : VSet) (W : Edges), Disjoint T B → On T W →
    ∀ b : ℝ, Cover (W ∪ J) b → ∃ U ⊆ E, Expands (E \ U) B left ∧ Cover ((W ∪ incident F B) ∪ U) (b+fee)

/-- Keep the tighter exterior-side certificate for a possible client invariant. -/
theorem move_of_simulation {S B L : VSet} {F E : Edges} {p f h : ℝ}
    (hs : L ⊆ S \ B) (sim : Simulation B L E (incident F B) p f h) :
    ∃ P J, Across L P J ∧ Move S B F E p f h P J := by
  obtain ⟨P, J, hP, ac, hc, hp, lift⟩ := sim
  refine ⟨P, J, ac, hP, ?_, hc, hp, lift⟩
  intro x y he
  exact (ac he).imp (fun v => ⟨hs v.1, v.2⟩) (fun v => ⟨hs v.1, v.2⟩)

variable {S B P : VSet} {F E J : Edges} {p f h : ℝ}

theorem Move.vertices_subset (m : Move S B F E p f h P J) (hB : B ⊆ S) :
    (S \ B) ∪ P ⊆ S := Finset.union_subset Finset.sdiff_subset (m.sub.trans hB)

theorem Move.edges_le (m : Move S B F E p f h P J) : (away F B ∪ J).card ≤ F.card :=
  (Finset.card_union_le ..).trans ((Nat.add_le_add_left m.size _).trans_eq
    (Finset.card_sdiff_add_card_eq_card (incident_subset F B)))

/-- The replacement changes no edge whose two endpoints are off this core. -/
theorem Move.off (m : Move S B F E p f h P J) {x y : ℕ} (hx : x ∉ B) (hy : y ∉ B) :
    s(x,y) ∈ away F B ∪ J ↔ s(x,y) ∈ F := by
  constructor
  · intro he
    rcases Finset.mem_union.mp he with he | he
    · exact (mem_away.mp he).1
    · exact ((m.crossing he).elim (fun z => hy (m.sub z.2)) (fun z => hx (m.sub z.2))).elim
  · exact fun he => Finset.mem_union_left _ (mem_away.mpr ⟨he, hx, hy⟩)

/-- There are no edges internal even to the just-processed core. -/
theorem Move.free_self (m : Move S B F E p f h P J) {x y : ℕ} (he : s(x,y) ∈ away F B ∪ J)
    (hx : x ∈ B) (hy : y ∈ B) : False := by
  rcases Finset.mem_union.mp he with he | he
  · exact (mem_away.mp he).2.1 hx
  · exact (m.crossing he).elim (fun z => (Finset.mem_sdiff.mp z.1).2 hx)
      (fun z => (Finset.mem_sdiff.mp z.1).2 hy)

theorem Move.graph (m : Move S B F E p f h P J) (hg : On S F) :
    On ((S \ B) ∪ P) (away F B ∪ J) := by
  intro x y he
  rcases Finset.mem_union.mp he with he | he
  · obtain ⟨hx, hy, hn⟩ := on_away hg he
    exact ⟨Finset.mem_union_left _ hx, Finset.mem_union_left _ hy, hn⟩
  · rcases m.crossing he with ⟨hx, hy⟩ | ⟨hy, hx⟩
    · exact ⟨Finset.mem_union_left _ hx, Finset.mem_union_right _ hy,
        fun e => (Finset.mem_sdiff.mp hx).2 (e ▸ m.sub hy)⟩
    · exact ⟨Finset.mem_union_right _ hx, Finset.mem_union_left _ hy,
        fun e => (Finset.mem_sdiff.mp hy).2 (e ▸ m.sub hx)⟩

/-- Nothing here bounds the *incidence degree* at another core. One endpoint
of every new edge is in `B`, which suffices to exclude new internal edges. -/
theorem Move.shell {R : Finset VSet} (m : Move S B F E p f h P J)
    (g : Shell (insert B R) S F) (hd : ∀ A ∈ R, Disjoint A B) :
    Shell R ((S \ B) ∪ P) (away F B ∪ J) := by
  refine ⟨m.graph g.graph, ?_, ?_⟩
  · intro A ha x hx
    exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr
      ⟨g.contains A (Finset.mem_insert_of_mem ha) hx, Finset.disjoint_left.mp (hd A ha) hx⟩)
  · intro A ha x y he hx hy
    exact g.free A (Finset.mem_insert_of_mem ha) ((m.off (Finset.disjoint_left.mp (hd A ha) hx)
      (Finset.disjoint_left.mp (hd A ha) hy)).mp he) hx hy

end EG.SimFamily
