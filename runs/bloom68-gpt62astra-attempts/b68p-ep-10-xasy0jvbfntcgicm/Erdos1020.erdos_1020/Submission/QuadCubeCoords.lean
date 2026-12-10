import Submission.CubeDefs

/-! Coordinate charts for a packet with four ordinary blocks. A selection takes one
vertex from each of a list of distinct columns. At full width relative to the edge
size, the columns hit by the edge recover precisely such a selection. -/
namespace Erdos1020.Blocks.Cube
open Finset Shift

/-- The block labels can be arbitrary, but the levels inside each block must be ordered. -/
structure Frame {m : ℕ} (B : Family m) where
  label : Fin 4 ≃ B
  level (i : Fin 4) : Fin 4 ≃o (label i).val
  apart : (B : Set (Finset (Fin m))).PairwiseDisjoint id

namespace Frame
variable {m : ℕ} {L C B : Family m} {W : Finset (Fin m)}

noncomputable def ofPackets (hl : Layers 4 4 L C) (hp : Packets 4 4 L C B W) : Frame B :=
  let b := (equivFinOfCardEq hp.size).symm
  ⟨b, fun i => (b i).val.orderIsoOfFin (hl.coreSize _ (hp.old (b i).property)), hp.apart⟩

variable (d : Frame B)

def block (i : Fin 4) : Finset (Fin m) := (d.label i).val
def pt (i u : Fin 4) : Fin m := (d.level i u).val

lemma block_mem (i : Fin 4) : d.block i ∈ B := (d.label i).property
lemma block_inj : Function.Injective d.block := Subtype.val_injective.comp d.label.injective
lemma exists_block {b : Finset (Fin m)} (h : b ∈ B) : ∃ i, d.block i = b :=
  ⟨d.label.symm ⟨b,h⟩, congrArg Subtype.val (d.label.apply_symm_apply _)⟩
lemma block_disj {i j : Fin 4} (h : i ≠ j) : Disjoint (d.block i) (d.block j) :=
  d.apart (d.block_mem i) (d.block_mem j) (d.block_inj.ne h)
lemma pt_mem (i u : Fin 4) : d.pt i u ∈ d.block i := (d.level i u).property
lemma exists_level {i : Fin 4} {p : Fin m} (h : p ∈ d.block i) : ∃ u, d.pt i u = p :=
  ⟨(d.level i).symm ⟨p,h⟩, congrArg Subtype.val ((d.level i).apply_symm_apply _)⟩
lemma pt_mono (i : Fin 4) : Monotone (d.pt i) := fun _ _ h => (d.level i).monotone h
@[simp] lemma pt_mem_block {i u j : Fin 4} : d.pt i u ∈ d.block j ↔ i = j := by
  constructor
  · intro h; by_contra hn
    exact disjoint_left.mp (d.block_disj hn) (d.pt_mem i u) h
  · rintro rfl; exact d.pt_mem _ _
@[simp] lemma pt_eq {i u j v : Fin 4} : d.pt i u = d.pt j v ↔ i = j ∧ u = v := by
  constructor
  · intro h
    obtain rfl := d.pt_mem_block.mp (h ▸ d.pt_mem j v : d.pt i u ∈ d.block j)
    exact ⟨rfl, (d.level i).injective (Subtype.ext h)⟩
  · rintro ⟨rfl,rfl⟩; rfl

/-- Choose one point in each of distinct columns `f`. -/
def sel {k : ℕ} (f : Fin k ↪ Fin 4) (a : Fin k → Fin 4) : Finset (Fin m) :=
  univ.image (fun t => d.pt (f t) (a t))

variable {k : ℕ} (f : Fin k ↪ Fin 4)

lemma mem_sel {a : Fin k → Fin 4} {p : Fin m} : p ∈ d.sel f a ↔ ∃ t, d.pt (f t) (a t) = p := by
  simp [sel]
lemma sel_mem (a : Fin k → Fin 4) (t : Fin k) : d.pt (f t) (a t) ∈ d.sel f a :=
  (d.mem_sel f).mpr ⟨t,rfl⟩
@[simp] lemma pt_mem_sel_col {t : Fin k} {u : Fin 4} {a : Fin k → Fin 4} :
    d.pt (f t) u ∈ d.sel f a ↔ u = a t := by
  rw [d.mem_sel]; simp [eq_comm]
@[simp] lemma sel_card (a : Fin k → Fin 4) : (d.sel f a).card = k := by
  have inj : Function.Injective (fun t => d.pt (f t) (a t)) := fun _ _ h => f.injective (d.pt_eq.mp h).1
  simp [sel, card_image_of_injective _ inj]
lemma sel_inj : Function.Injective (d.sel f) := by
  intro a b h; funext t
  exact (d.pt_mem_sel_col f).mp (h ▸ d.sel_mem f a t : d.pt (f t) (a t) ∈ d.sel f b)

/-- Index set of the blocks that meet `e`. -/
def hits (e : Finset (Fin m)) : Finset (Fin 4) := univ.filter (fun i => ¬Disjoint (d.block i) e)

lemma mem_hits {e : Finset (Fin m)} {i : Fin 4} : i ∈ d.hits e ↔ ¬Disjoint (d.block i) e := by
  simp [hits]
lemma hits_iff {e : Finset (Fin m)} {i : Fin 4} : i ∈ d.hits e ↔ ∃ u, d.pt i u ∈ e := by
  rw [d.mem_hits,not_disjoint_iff]
  constructor
  · rintro ⟨p,hp,he⟩; obtain ⟨u,rfl⟩ := d.exists_level hp; exact ⟨u,he⟩
  · rintro ⟨u,he⟩; exact ⟨_,d.pt_mem _ _,he⟩
lemma card_hits (e : Finset (Fin m)) : (d.hits e).card = width B e := by
  unfold width
  apply card_bij (fun i _ => d.block i)
  · exact fun i hi => mem_filter.mpr ⟨d.block_mem i, d.mem_hits.mp hi⟩
  · exact fun _ _ _ _ h => d.block_inj h
  · intro b hb; obtain ⟨hm,h⟩ := mem_filter.mp hb
    obtain ⟨i,rfl⟩ := d.exists_block hm; exact ⟨i,d.mem_hits.mpr h,rfl⟩
lemma hits_sel {a : Fin k → Fin 4} {i : Fin 4} : i ∈ d.hits (d.sel f a) ↔ ∃ t, f t = i := by
  simp only [d.hits_iff, d.mem_sel, d.pt_eq]
  constructor
  · rintro ⟨_,t,ht,_⟩; exact ⟨_,ht⟩
  · rintro ⟨t,rfl⟩; exact ⟨a t,t,rfl,rfl⟩
lemma width_sel (a : Fin k → Fin 4) : width B (d.sel f a) = k := by
  rw [← d.card_hits]
  have h : d.hits (d.sel f a) = univ.image f := by ext; simp [d.hits_sel]
  simp [h,card_image_of_injective _ f.injective]

/-- At width equal to the size there is no room for any vertex besides one
representative in each hit block. -/
lemma exists_sel {e : Finset (Fin m)} (he : e.card = k) (h : ∀ t, f t ∈ d.hits e) :
    ∃ a, d.sel f a = e := by
  choose a ha using fun t => d.hits_iff.mp (h t)
  refine ⟨a,eq_of_subset_of_card_le ?_ (by simp [he])⟩
  intro p hp; obtain ⟨t,rfl⟩ := (d.mem_sel f).mp hp; exact ha t

abbrev quad (x : Cell) := d.sel (.refl _) x
abbrev tri (i : Fin 4) (a : Tail) := d.sel i.succAboveEmb a

lemma hits_tri {i j : Fin 4} {a : Tail} : j ∈ d.hits (d.tri i a) ↔ j ≠ i := by
  simp [tri,d.hits_sel]
lemma exists_quad {e : Finset (Fin m)} (he : e.card = 4) (hw : width B e = 4) : ∃ x, d.quad x = e := by
  apply d.exists_sel _ he
  have eq := (d.hits e).card_eq_iff_eq_univ.mp ((d.card_hits e).trans hw : (d.hits e).card = 4)
  simp [eq]
lemma exists_tri {e : Finset (Fin m)} (he : e.card = 3) (hw : width B e = 3) : ∃ i a, d.tri i a = e := by
  have h : (d.hits e)ᶜ.card = 1 := by rw [card_compl,d.card_hits,hw]; decide
  obtain ⟨i,hi⟩ := card_eq_one.mp h
  refine ⟨i,d.exists_sel _ he ?_⟩
  intro t; by_contra hn
  have hh := mem_compl.mpr hn
  rw [hi,mem_singleton] at hh; exact i.succAbove_ne t hh

/-- Missing full-width quads in level coordinates. -/
def gapCells (C : Family m) : Finset Cell := univ.filter (fun x => d.quad x ∉ C)
/-- Present three-block links indexed by their unique omitted block. -/
def linkTails (L : Family m) (i : Fin 4) : Finset Tail := univ.filter (fun a => d.tri i a ∈ L)

@[simp] lemma mem_gapCells {x : Cell} : x ∈ d.gapCells C ↔ d.quad x ∉ C := by simp [gapCells]
@[simp] lemma mem_linkTails {i : Fin 4} {a : Tail} : a ∈ d.linkTails L i ↔ d.tri i a ∈ L := by simp [linkTails]

lemma gap_count (C : Family m) : (d.gapCells C).card = count (gaps 4 C) B 4 := by
  unfold count
  apply card_bij (fun x _ => d.quad x)
  · intro x hx
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨Trace.mem_layer.mpr (d.sel_card _ _),d.mem_gapCells.mp hx⟩,
      d.width_sel _ _⟩
  · exact fun _ _ _ _ h => d.sel_inj _ h
  · intro e he; obtain ⟨he,hw⟩ := mem_filter.mp he; obtain ⟨hs,hm⟩ := mem_sdiff.mp he
    obtain ⟨x,rfl⟩ := d.exists_quad (Trace.mem_layer.mp hs) hw
    exact ⟨x, d.mem_gapCells.mpr hm, rfl⟩

lemma link_count (hl : Layers 4 4 L C) : (∑ i, (d.linkTails L i).card) = count L B 3 := by
  rw [← card_sigma]; unfold count
  apply card_bij (fun v _ => d.tri v.1 v.2)
  · intro v hv; exact mem_filter.mpr ⟨d.mem_linkTails.mp (mem_sigma.mp hv).2, d.width_sel _ _⟩
  · rintro ⟨i,a⟩ _ ⟨j,b⟩ _ (h : d.tri i a = d.tri j b)
    have hij : i = j := by
      by_contra hn
      have hm : i ∈ d.hits (d.tri j b) := d.hits_tri.mpr hn
      rw [← h,d.hits_tri] at hm; exact hm rfl
    subst j; obtain rfl := d.sel_inj _ h; rfl
  · intro e he; obtain ⟨hm,hw⟩ := mem_filter.mp he
    obtain ⟨i,a,rfl⟩ := d.exists_tri (hl.linkSize _ hm) hw
    exact ⟨⟨i,a⟩,mem_sigma.mpr ⟨mem_univ _,d.mem_linkTails.mpr hm⟩,rfl⟩

end Frame
end Erdos1020.Blocks.Cube
