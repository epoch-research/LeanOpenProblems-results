import Submission.LocalCores

/-! Edge ownership in the mixed pass. An actual vertex has label `none`; a light vertex
has the label of its unique core. The unordered pair of endpoint labels identifies the cell. -/
namespace E184.Mixed

abbrev actual (v T : Nodes) (cs : List Nodes) := (v \ carriers cs) ∪ T

/-- The actual-actual remainder is kept separately; these are the cells that get frames. -/
inductive Cell where
  | wing (c : Nodes)
  | pair (c d : Nodes)
  deriving DecidableEq

/-- An arbitrary strict order on the core names serves only to orient an unordered pair. -/
def pairs (cs : List Nodes) : Finset (Nodes × Nodes) :=
  (cs.toFinset ×ˢ cs.toFinset).filter (fun p => Encodable.encode p.1 < Encodable.encode p.2)

noncomputable def cells (cs : List Nodes) : List Cell :=
  cs.map Cell.wing ++ (pairs cs).toList.map (fun p => Cell.pair p.1 p.2)

@[simp] theorem wing_mem {c : Nodes} {cs : List Nodes} : Cell.wing c ∈ cells cs ↔ c ∈ cs := by
  simp [cells]

@[simp] theorem pair_mem {c d : Nodes} {cs : List Nodes} :
    Cell.pair c d ∈ cells cs ↔ c ∈ cs ∧ d ∈ cs ∧ Encodable.encode c < Encodable.encode d := by
  simp [cells, pairs, and_assoc]

/-- Only a wing pays for the cardinality of its core. -/
def Cell.coreMass : Cell → ℕ
  | .wing c => c.card
  | .pair _ _ => 0

theorem sum_coreMass {cs : List Nodes} (hd : cs.Pairwise Disjoint) :
    ((cells cs).map Cell.coreMass).sum = (carriers cs).card := by
  simp [cells, List.map_map, Function.comp_def, Cell.coreMass, Local.sum_card_carriers hd]

theorem length_cells (cs : List Nodes) : (cells cs).length ≤ cs.length * cs.length + cs.length := by
  have h : (pairs cs).card ≤ cs.toFinset.card * cs.toFinset.card := by
    rw [← Finset.card_product]; exact Finset.card_le_card (Finset.filter_subset ..)
  have h' := h.trans (Nat.mul_le_mul cs.toFinset_card_le cs.toFinset_card_le)
  simp only [cells, List.length_append, List.length_map, Finset.length_toList]; omega

noncomputable def source (D T : Nodes) (E : Edges) : Cell → Edges
  | .wing c => cut E (c \ T) (D \ c)
  | .pair c d => cut E (c \ T) (d \ T)

theorem source_sub (D T : Nodes) (E : Edges) (i : Cell) : source D T E i ⊆ E := by
  cases i <;> exact cut_subset ..

structure Layout (v T : Nodes) (cs : List Nodes) (E : Edges) : Prop where
  graph : IsGraph v E
  sep : cs.Pairwise Disjoint
  cores : ∀ c ∈ cs, c ⊆ v ∧ c.Nonempty
  heavy : T ⊆ carriers cs
  noInner : inner E cs = ∅

variable {v T : Nodes} {cs : List Nodes} {E : Edges}

namespace Layout
variable (H : Layout v T cs E)
include H

theorem actual_sub : actual v T cs ⊆ v := by
  intro x hx
  rcases Finset.mem_union.mp hx with h | h
  · exact (Finset.mem_sdiff.mp h).1
  · obtain ⟨c, hc, hxc⟩ := Enrich.mem_carriers.mp (H.heavy h)
    exact (H.cores _ hc).1 hxc

theorem cells_nodup : (cells cs).Nodup := by
  have hn : cs.Nodup := H.sep.imp_of_mem (fun {c d} hc _ hcd eq => by
    obtain ⟨x, hx⟩ := (H.cores c hc).2
    exact Finset.disjoint_left.mp hcd hx (eq ▸ hx))
  apply List.nodup_append.mpr
  refine ⟨hn.map (fun _ _ => Cell.wing.inj), (pairs cs).nodup_toList.map ?_, ?_⟩
  · intro p q h
    exact Prod.ext (Cell.pair.inj h).1 (Cell.pair.inj h).2
  · intro i hi j hj
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hi
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hj
    simp

/-- In particular, a light-actual link from `c` cannot end in `T ∩ c`. -/
theorem not_same {c : Nodes} (hc : c ∈ cs) {x y : ℕ} (he : s(x,y) ∈ E) (hx : x ∈ c) : y ∉ c := by
  intro hy
  have h : s(x,y) ∈ inner E cs := Enrich.mem_inner.mpr
    ⟨c, hc, Local.mem_internal.mpr ⟨he, hx, hy⟩⟩
  rw [H.noInner] at h
  exact Finset.notMem_empty _ h

end Layout

theorem light_mem {c : Nodes} {x : ℕ} (hc : c ∈ cs) (hx : x ∈ c \ T) : x ∈ carriers cs \ T :=
  Finset.mem_sdiff.mpr ⟨Local.sub_carrier hc (Finset.mem_sdiff.mp hx).1, (Finset.mem_sdiff.mp hx).2⟩

theorem light_not_actual {x : ℕ} (hx : x ∈ carriers cs \ T) : x ∉ actual v T cs := by
  intro ha
  obtain ⟨hs, ht⟩ := Finset.mem_sdiff.mp hx
  exact (Finset.mem_union.mp ha).elim (fun h => (Finset.mem_sdiff.mp h).2 hs) ht

private theorem vertex_cases {x : ℕ} (hx : x ∈ v) :
    x ∈ actual v T cs ∨ ∃ c ∈ cs, x ∈ c \ T := by
  by_cases hs : x ∈ carriers cs
  · by_cases ht : x ∈ T
    · exact Or.inl (Finset.mem_union_right _ ht)
    · obtain ⟨c, hc, h⟩ := Enrich.mem_carriers.mp hs
      exact Or.inr ⟨c, hc, Finset.mem_sdiff.mpr ⟨h, ht⟩⟩
  · exact Or.inl (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hs⟩))

noncomputable def label (cs : List Nodes) (T : Nodes) (x : ℕ) : Option Nodes :=
  if h : x ∈ carriers cs \ T then some (Enrich.mem_carriers.mp (Finset.mem_sdiff.mp h).1).choose
  else none

theorem label_actual {x : ℕ} (hx : x ∈ actual v T cs) : label cs T x = none := by
  exact dif_neg (fun h => light_not_actual h hx)

theorem label_light (hd : cs.Pairwise Disjoint) {c : Nodes} {x : ℕ} (hc : c ∈ cs) (hx : x ∈ c \ T) :
    label cs T x = some c := by
  have h := light_mem hc hx
  let ex := Enrich.mem_carriers.mp (Finset.mem_sdiff.mp h).1
  have eq : ex.choose = c := by
    by_contra ne
    exact Finset.disjoint_left.mp (hd.set_pairwise ex.choose_spec.1 hc ne)
      ex.choose_spec.2 (Finset.mem_sdiff.mp hx).1
  simpa only [label, dif_pos h, Option.some.injEq] using eq

def Cell.key : Cell → Sym2 (Option Nodes)
  | .wing c => s(some c, none)
  | .pair c d => s(some c, some d)

private theorem key_inj {i j : Cell} (hi : i ∈ cells cs) (hj : j ∈ cells cs)
    (h : i.key = j.key) : i = j := by
  cases i <;> cases j <;> simp_all [Cell.key]
  grind

private theorem key_ne_actual (i : Cell) : i.key ≠ s(none, none) := by
  cases i <;> simp [Cell.key]

namespace Layout
variable (H : Layout v T cs E)
include H
local notation "D" => actual v T cs
local notation "src" => source D T E

theorem image_source {i : Cell} (hi : i ∈ cells cs) {e : Edge} (he : e ∈ src i) :
    Sym2.map (label cs T) e = i.key := by
  cases i with
  | wing c =>
    obtain ⟨_, x, hx, y, hy, rfl⟩ := mem_cut.mp he
    rw [Sym2.map_mk, label_light H.sep (wing_mem.mp hi) hx, label_actual (Finset.mem_sdiff.mp hy).1]
    rfl
  | pair c d =>
    obtain ⟨_, x, hx, y, hy, rfl⟩ := mem_cut.mp he
    rw [Sym2.map_mk, label_light H.sep (pair_mem.mp hi).1 hx, label_light H.sep (pair_mem.mp hi).2.1 hy]
    rfl

theorem unique_source {i j : Cell} (hi : i ∈ cells cs) (hj : j ∈ cells cs) {e : Edge}
    (he : e ∈ src i) (he' : e ∈ src j) : i = j :=
  key_inj hi hj ((H.image_source hi he).symm.trans (H.image_source hj he'))

theorem disjoint_actual {i : Cell} (hi : i ∈ cells cs) : Disjoint (cut E D D) (src i) := by
  apply Finset.disjoint_left.mpr
  intro e h he
  obtain ⟨_, x, hx, y, hy, rfl⟩ := mem_cut.mp h
  have eq := H.image_source hi he
  rw [Sym2.map_mk, label_actual hx, label_actual hy] at eq
  exact key_ne_actual i eq.symm

private theorem cover {e : Edge} (he : e ∈ E) : e ∈ cut E D D ∨ ∃ i ∈ cells cs, e ∈ src i := by
  induction e using Sym2.inductionOn with
  | _ x y =>
    rcases vertex_cases (T := T) (cs := cs) (H.graph he).1 with hx | ⟨c, hc, hx⟩ <;>
      rcases vertex_cases (T := T) (cs := cs) (H.graph he).2.1 with hy | ⟨d, hd, hy⟩
    · exact Or.inl (Local.mem_internal.mpr ⟨he, hx, hy⟩)
    · have hn : x ∉ d := fun h => H.not_same hd he h (Finset.mem_sdiff.mp hy).1
      exact Or.inr ⟨.wing d, wing_mem.mpr hd, mem_cut_pair.mpr
        ⟨he, Or.inr ⟨hy, Finset.mem_sdiff.mpr ⟨hx, hn⟩⟩⟩⟩
    · have hn := H.not_same hc he (Finset.mem_sdiff.mp hx).1
      exact Or.inr ⟨.wing c, wing_mem.mpr hc, mem_cut_pair.mpr
        ⟨he, Or.inl ⟨hx, Finset.mem_sdiff.mpr ⟨hy, hn⟩⟩⟩⟩
    · have ne : Encodable.encode c ≠ Encodable.encode d := by
        intro eq; obtain rfl := Encodable.encode_injective eq
        exact H.not_same hc he (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hy).1
      rcases lt_or_gt_of_ne ne with h | h
      · exact Or.inr ⟨.pair c d, pair_mem.mpr ⟨hc, hd, h⟩, mem_cut_pair.mpr ⟨he, Or.inl ⟨hx, hy⟩⟩⟩
      · exact Or.inr ⟨.pair d c, pair_mem.mpr ⟨hd, hc, h⟩, mem_cut_pair.mpr ⟨he, Or.inr ⟨hy, hx⟩⟩⟩

/-- A partition of all active edges, even when some fibers and cells are empty. -/
theorem tiles : Tiles (cut E D D :: (cells cs).map src) E := by
  constructor
  · apply List.pairwise_cons.mpr
    refine ⟨?_, List.pairwise_map.mpr (H.cells_nodup.imp_of_mem ?_)⟩
    · intro f hf
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hf
      exact H.disjoint_actual hi
    · intro i j hi hj ne
      exact Finset.disjoint_left.mpr (fun _ he he' => ne (H.unique_source hi hj he he'))
  · ext e
    simp only [union_cons, Finset.mem_union, mem_union_iff, List.mem_map, exists_exists_and_eq_and]
    exact ⟨fun h => h.elim (fun he => cut_subset _ _ _ he) (fun ⟨i, _, hi⟩ => source_sub _ _ _ i hi), H.cover⟩

end Layout
end E184.Mixed
