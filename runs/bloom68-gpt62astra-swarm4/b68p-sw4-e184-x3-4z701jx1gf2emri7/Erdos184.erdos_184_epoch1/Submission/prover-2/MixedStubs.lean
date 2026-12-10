import Submission.MixedCells

/-! The stubs consist precisely of the outside graph, the actual-actual cell and the
unpaired edges returned by the wings. Removing them commutes with the cell tiling. -/
namespace E184.Mixed

noncomputable def stubs (D : Nodes) (cs : List Nodes) (E rest : Edges) (odd : Nodes → Edges) : Edges :=
  (rest ∪ cut E D D) ∪ Union (cs.map odd)

def leftover (odd : Nodes → Edges) : Cell → Edges
  | .wing c => odd c
  | .pair _ _ => ∅

variable {v T : Nodes} {cs : List Nodes} {E rest : Edges} {odd : Nodes → Edges}
local notation "D" => actual v T cs
local notation "src" => source D T E
local notation "stub" => stubs D cs E rest odd

theorem mem_stubs {e : Edge} : e ∈ stub ↔ e ∈ rest ∨ e ∈ cut E D D ∨ ∃ c ∈ cs, e ∈ odd c := by
  simp [stubs]

theorem stub_bounds (sub : ∀ c ∈ cs, odd c ⊆ src (.wing c)) :
    rest ⊆ stub ∧ stub ⊆ rest ∪ E := by
  refine ⟨fun _ h => mem_stubs.mpr (Or.inl h), ?_⟩
  intro e he
  rcases mem_stubs.mp he with hr | h | ⟨c, hc, ho⟩
  · exact Finset.mem_union_left _ hr
  · exact Finset.mem_union_right _ (cut_subset _ _ _ h)
  · exact Finset.mem_union_right _ (source_sub _ _ _ _ (sub c hc ho))

private theorem rest_actual (hr : IsGraph (v \ carriers cs) rest) {e : Edge}
    (her : e ∈ rest) (he : e ∈ E) : e ∈ cut E D D := by
  induction e using Sym2.inductionOn with
  | _ x y =>
    exact Local.mem_internal.mpr
      ⟨he, Finset.mem_union_left _ (hr her).1, Finset.mem_union_left _ (hr her).2.1⟩

namespace Layout
variable (H : Layout v T cs E) (hr : IsGraph (v \ carriers cs) rest)
    (sub : ∀ c ∈ cs, odd c ⊆ source (actual v T cs) T E (.wing c))
include H hr sub

/-- Looking inside a cell, no other cell's odd edges or actual-actual edges are visible. -/
theorem stub_in_cell {i : Cell} (hi : i ∈ cells cs) {e : Edge} (he : e ∈ src i) :
    e ∈ stub ↔ e ∈ leftover odd i := by
  constructor
  · intro h
    rcases mem_stubs.mp h with h | h | ⟨c, hc, ho⟩
    · exact (Finset.disjoint_left.mp (H.disjoint_actual hi)
        (rest_actual hr h (source_sub _ _ _ _ he)) he).elim
    · exact (Finset.disjoint_left.mp (H.disjoint_actual hi) h he).elim
    · have eq := H.unique_source hi (wing_mem.mpr hc) he (sub c hc ho)
      subst i; exact ho
  · cases i with
    | wing c => exact fun h => mem_stubs.mpr (Or.inr (Or.inr ⟨c, wing_mem.mp hi, h⟩))
    | pair _ _ => exact fun h => (Finset.notMem_empty _ h).elim

theorem kept_tiles : Tiles ((cells cs).map (fun i => src i \ leftover odd i)) ((rest ∪ E) \ stub) := by
  have ht := H.tiles.tail.sdiff stub
  simp only [List.map_map, Function.comp_def] at ht
  have per (i : Cell) (hi : i ∈ cells cs) : src i \ stub = src i \ leftover odd i := by
    ext e
    simp only [Finset.mem_sdiff]
    exact and_congr_right (fun he => not_congr (H.stub_in_cell hr sub hi he))
  rw [List.map_congr_left per] at ht
  have eq : (E \ cut E D D) \ stub = (rest ∪ E) \ stub := by
    ext e
    simp only [Finset.mem_sdiff, Finset.mem_union, mem_stubs]
    tauto
  exact eq ▸ ht

end Layout

private theorem stub_ends (hr : IsGraph (v \ carriers cs) rest) (sub : ∀ c ∈ cs, odd c ⊆ src (.wing c))
    {x y : ℕ} (he : s(x,y) ∈ stub) :
    (x ∈ D ∧ y ∈ D) ∨ ∃ c ∈ cs, s(x,y) ∈ odd c ∧
      ((x ∈ c \ T ∧ y ∈ D \ c) ∨ (y ∈ c \ T ∧ x ∈ D \ c)) := by
  rcases mem_stubs.mp he with h | h | ⟨c, hc, ho⟩
  · exact Or.inl ⟨Finset.mem_union_left _ (hr h).1, Finset.mem_union_left _ (hr h).2.1⟩
  · exact Or.inl (Local.mem_internal.mp h).2
  · exact Or.inr ⟨c, hc, ho, (mem_cut_pair.mp (sub c hc ho)).2⟩

theorem no_stub_light_light (hr : IsGraph (v \ carriers cs) rest) (sub : ∀ c ∈ cs, odd c ⊆ src (.wing c)) :
    cut stub (carriers cs \ T) (carriers cs \ T) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro e he
  obtain ⟨hs, x, hx, y, hy, rfl⟩ := mem_cut.mp he
  rcases stub_ends hr sub hs with h | ⟨_, _, _, ⟨_, h⟩ | ⟨_, h⟩⟩
  · exact light_not_actual hx h.1
  · exact light_not_actual hy (Finset.mem_sdiff.mp h).1
  · exact light_not_actual hx (Finset.mem_sdiff.mp h).1

/-- All stub neighbors in a fixed light fiber come from that very wing, at an outsider
of the core (not merely an outsider of the light fiber). -/
theorem stub_singles (hd : cs.Pairwise Disjoint) (hr : IsGraph (v \ carriers cs) rest)
    (sub : ∀ c ∈ cs, odd c ⊆ src (.wing c))
    (one : ∀ c ∈ cs, ∀ y ∈ D \ c, (nbrs (c \ T) (odd c) y).card ≤ 1)
    (c : Nodes) (hc : c ∈ cs) (y : ℕ) : (nbrs (c \ T) stub y).card ≤ 1 := by
  have from_odd {x : ℕ} (hx : x ∈ nbrs (c \ T) stub y) : x ∈ nbrs (c \ T) (odd c) y ∧ y ∈ D \ c := by
    obtain ⟨hxc, he⟩ := mem_nbrs.mp hx
    have hnot : x ∉ D := light_not_actual (light_mem hc hxc)
    rcases stub_ends hr sub he with h | ⟨d, hdm, ho, ⟨_, hxD⟩ | ⟨hxd, hyD⟩⟩
    · exact (hnot h.2).elim
    · exact (hnot (Finset.mem_sdiff.mp hxD).1).elim
    · have eq := Option.some.inj ((label_light hd hc hxc).symm.trans (label_light hd hdm hxd))
      subst d; exact ⟨mem_nbrs.mpr ⟨hxc, ho⟩, hyD⟩
  apply Finset.card_le_one.mpr
  intro x hx z hz
  exact Finset.card_le_one.mp (one c hc y (from_odd hx).2) x (from_odd hx).1 z (from_odd hz).1

end E184.Mixed
