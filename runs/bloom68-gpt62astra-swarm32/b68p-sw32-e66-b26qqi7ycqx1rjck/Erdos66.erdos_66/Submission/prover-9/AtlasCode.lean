import Submission.TileData
import Submission.PencilRoots

/-! # Encoding a disjoint finite family of coloured subsets as a tile -/

namespace Erdos66.AtlasCode

open Finset
open Erdos66.Pencil (cnt)
open Erdos66.Roll (Tile)

variable {p s h : ℕ} {ι : Type*} [Fintype ι]

abbrev Space (p : ℕ) := Fin p × Fin p

/-- Numeric representation of the pair (raw index, colour); its quotient is the index. -/
noncomputable def label (f : ι → Space p → Fin h) (i : ι) (x : Space p) : ℕ :=
  h * (Fintype.equivFin ι i : ℕ) + (f i x : ℕ)

noncomputable def tagging (C : ι → Finset (Space p)) (f : ι → Space p → Fin h)
    (x : Space p) : Option ℕ := by
  classical
  exact if hx : ∃ i, x ∈ C i then some (label f hx.choose x) else none

/-- Unique raw index at admitted points. -/
def Sep (C : ι → Finset (Space p)) : Prop :=
  ∀ {i j : ι} {x}, x ∈ C i → x ∈ C j → i = j

variable (C : ι → Finset (Space p)) (f : ι → Space p → Fin h)

theorem tag_of_mem (hd : Sep C) {i x} (hx : x ∈ C i) :
    tagging C f x = some (label f i x) := by
  have he : ∃ i, x ∈ C i := ⟨i, hx⟩
  simp only [tagging, dif_pos he, hd he.choose_spec hx]

theorem tag_cases {x v} (h : tagging C f x = some v) : ∃ i, x ∈ C i ∧ label f i x = v := by
  classical
  unfold tagging at h
  split at h
  next h' => exact ⟨h'.choose, h'.choose_spec, Option.some.inj h⟩
  next _ => contradiction

@[simp] theorem label_div (hh : 0 < h) (i x) : label f i x / h = (Fintype.equivFin ι i : ℕ) := by
  simp [label, Nat.mul_add_div hh, Nat.div_eq_of_lt (f i x).isLt]

@[simp] theorem label_mod (i x) : label f i x % h = (f i x : ℕ) := by
  simp [label, Nat.mod_eq_of_lt (f i x).isLt]

omit C in
theorem label_lt (i x) : label f i x < Fintype.card ι * h := by
  calc
    label f i x < h * (Fintype.equivFin ι i : ℕ) + h :=
      Nat.add_lt_add_left (f i x).isLt _
    _ = ((Fintype.equivFin ι i : ℕ) + 1) * h := by ring
    _ ≤ Fintype.card ι * h := Nat.mul_le_mul_right h (Fintype.equivFin ι i).isLt

noncomputable abbrev tile (hp : 2 ≤ p) (hs : 2 ≤ s) (hh : 0 < h) : Tile where
  p := p
  s := s
  H := Fintype.card ι * h
  K := Fintype.card ι
  hp := hp
  hs := hs
  tag := tagging C f
  raw v := v / h
  tag_lt x v hv := by obtain ⟨i, _, rfl⟩ := tag_cases C f hv; exact label_lt f i x
  raw_lt _ hl := (Nat.div_lt_iff_lt_mul hh).mpr hl

variable (hp : 2 ≤ p) (hs : 2 ≤ s) (hh : 0 < h)
local notation "τ" => tile C f hp hs hh

theorem mem_points {x : Space p} : x ∈ (τ).points ↔ ∃ i, x ∈ C i := by
  classical
  rw [Tile.points, mem_filter_univ]
  change (tagging C f x).isSome = true ↔ _
  by_cases hx : ∃ i, x ∈ C i <;> simp [tagging, hx]

@[simp] theorem points_eq : (τ).points = univ.biUnion C := by
  classical
  ext x
  simp [mem_points C f hp hs hh]

theorem rawAt_of_mem (hd : Sep C) {x i} (hx : x ∈ C i) :
    (τ).rawAt x = (Fintype.equivFin ι i : ℕ) := by
  simp only [Tile.rawAt, tag_of_mem C f hd hx, Option.getD_some, label_div f hh]

theorem mem_raw (hd : Sep C) {x v} : x ∈ (τ).rawSet v ↔
    ∃ i, x ∈ C i ∧ (Fintype.equivFin ι i : ℕ) = v := by
  rw [Tile.rawSet, mem_filter, mem_points]
  constructor
  · rintro ⟨⟨i, hi⟩, he⟩
    exact ⟨i, hi, (rawAt_of_mem C f hp hs hh hd hi).symm.trans he⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨⟨i, hi⟩, rawAt_of_mem C f hp hs hh hd hi⟩

theorem mem_refine (hd : Sep C) {x : Space p} {v} : x ∈ (τ).refineSet v ↔
    ∃ i, x ∈ C i ∧ label f i x = v := by
  change x ∈ univ.filter (fun x => tagging C f x = some v) ↔ _
  rw [mem_filter_univ]
  exact ⟨tag_cases C f, fun ⟨i,hi,he⟩ => (tag_of_mem C f hd hi).trans (congrArg some he)⟩

theorem rawSet_eq (hd : Sep C) (i : ι) : (τ).rawSet (Fintype.equivFin ι i : ℕ) = C i := by
  ext x
  rw [mem_raw C f hp hs hh hd]
  constructor
  · rintro ⟨j,hj,hji⟩
    exact (Fintype.equivFin ι).injective (Fin.ext hji) ▸ hj
  · exact fun hx => ⟨i, hx, rfl⟩

theorem rawSet_empty (hd : Sep C) {u} (hu : Fintype.card ι ≤ u) : (τ).rawSet u = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨i, _, hi⟩ := (mem_raw C f hp hs hh hd).mp hx
  have := (Fintype.equivFin ι i).isLt
  omega

theorem raw_cases (hd : Sep C) (u) : (τ).rawSet u = ∅ ∨ ∃ i,
    (Fintype.equivFin ι i : ℕ) = u ∧ (τ).rawSet u = C i := by
  by_cases hu : u < Fintype.card ι
  · let i := (Fintype.equivFin ι).symm ⟨u,hu⟩
    have he : (Fintype.equivFin ι i : ℕ) = u := by simp [i]
    exact Or.inr ⟨i, he, he ▸ rawSet_eq C f hp hs hh hd i⟩
  · exact Or.inl (rawSet_empty C f hp hs hh hd (by omega))

theorem refine_cases (hd : Sep C) (v) : (τ).refineSet v = ∅ ∨ ∃ i a,
    (Fintype.equivFin ι i : ℕ) = (τ).raw v ∧ (τ).refineSet v = (C i).filter (fun x => f i x = a) := by
  classical
  by_cases hv : ((τ).refineSet v).Nonempty
  · obtain ⟨y, hy⟩ := hv
    obtain ⟨i, _, e⟩ := (mem_refine C f hp hs hh hd).mp hy
    have he : (Fintype.equivFin ι i : ℕ) = (τ).raw v := by rw [← e]; exact (label_div f hh i y).symm
    refine Or.inr ⟨i, f i y, he, ?_⟩
    ext x
    rw [mem_refine C f hp hs hh hd, mem_filter]
    constructor
    · rintro ⟨j, hj, hje⟩
      have hji := congrArg (· / h) (hje.trans e.symm)
      simp only [label_div f hh] at hji
      have hji' := (Fintype.equivFin ι).injective (Fin.ext hji)
      subst j
      refine ⟨hj, Fin.ext ?_⟩
      simpa only [label_mod] using congrArg (· % h) (hje.trans e.symm)
    · rintro ⟨hi, hc⟩
      exact ⟨i, hi, (by simp only [label, hc] : label f i x = label f i y).trans e⟩
  · exact Or.inl (not_nonempty_iff_eq_empty.mp hv)

theorem equalRaw_le (hd : Sep C) (n : Space p) :
    (τ).equalRawMass n ≤ ∑ i : ι, cnt (C i) (C i) n := by
  classical
  refine le_trans (Finset.card_le_card (t := univ.biUnion fun i : ι =>
    (C i).filter fun x => n-x ∈ C i) ?_) card_biUnion_le
  intro x hx
  obtain ⟨hx,hy,he⟩ := mem_filter.mp hx
  obtain ⟨i,hi⟩ := (mem_points C f hp hs hh).mp hx
  obtain ⟨j,hj⟩ := (mem_points C f hp hs hh).mp hy
  rw [rawAt_of_mem C f hp hs hh hd hi, rawAt_of_mem C f hp hs hh hd hj] at he
  have := (Fintype.equivFin ι).injective (Fin.ext he)
  subst j
  exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hi,hj⟩⟩

/-- Count estimates on the disjoint raw cells and their colours suffice for the canonical `Good`.
No parameters of the colouring enter the density or same-raw estimate. -/
theorem tile_good (hd : Sep C) (err : ℝ)
    (hc : p ≤ (univ.biUnion C).card)
    (hf : ∀ n, |(cnt (univ.biUnion C) (univ.biUnion C) n : ℝ) -
      ((univ.biUnion C).card : ℝ)^2/(p:ℝ)^2| ≤ err * (((univ.biUnion C).card : ℝ)^2/(p:ℝ)^2))
    (hm : ∀ n, ((∑ i : ι, cnt (C i) (C i) n : ℕ) : ℝ) ≤ err * (((univ.biUnion C).card : ℝ)^2/(p:ℝ)^2))
    (hr : ∀ i j n, cnt (C i) (C j) n ≤ 2)
    (hl : ∀ i j, i ≠ j → ∀ a b n, cnt ((C i).filter fun x => f i x = a)
      ((C j).filter fun x => f j x = b) n ≤ 1)
    (hy : ∀ i (y : Fin p), ((C i).filter fun x => x.2=y).card ≤ 2) : (τ).Good err := by
  classical
  have hmean : (τ).mean = ((univ.biUnion C).card : ℝ)^2/(p:ℝ)^2 := by simp [Tile.mean]
  refine ⟨(points_eq C f hp hs hh).symm ▸ hc, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    rw [hmean, points_eq]
    exact hf n
  · intro n
    rw [hmean]
    exact le_trans (by exact_mod_cast equalRaw_le C f hp hs hh hd n) (hm n)
  · intro n i j
    rcases raw_cases C f hp hs hh hd i with hi|⟨i,_,hi⟩ <;> rw [hi]
    · simp [Tile.pairs]
    rcases raw_cases C f hp hs hh hd j with hj|⟨j,_,hj⟩ <;> rw [hj]
    · simp [Tile.pairs]
    exact hr i j n
  · intro n a b hab
    rcases refine_cases C f hp hs hh hd a with ha|⟨i, a', hia, ha⟩ <;> rw [ha]
    · simp [Tile.pairs]
    rcases refine_cases C f hp hs hh hd b with hb|⟨j, b', hjb, hb⟩ <;> rw [hb]
    · simp [Tile.pairs]
    exact hl i j (fun e => hab (hia.symm.trans (e ▸ hjb))) a' b' n
  · intro u y
    rcases raw_cases C f hp hs hh hd u with hu|⟨i,_,hu⟩ <;> rw [hu]
    · simp
    exact hy i y

end Erdos66.AtlasCode
