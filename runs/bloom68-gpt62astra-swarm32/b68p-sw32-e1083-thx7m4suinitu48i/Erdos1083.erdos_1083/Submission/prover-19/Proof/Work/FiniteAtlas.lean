import FormalConjecturesUtil

/-!
# Routing a finite set of pairs through charts

`ofCover` fixes a chart for each off-diagonal pair and a single witness in that chart.
The parts are finsets of the original pairs, not of chart/witness representations.
Only the chart type needs a `Fintype` instance; no default chart or witness is needed.
-/

namespace Erdos1083.FiniteAtlas

open scoped BigOperators

variable {α C γ : Type*} [Fintype C]

/-- A partition of `S` into its physical diagonal and witnessed chart parts. -/
structure Data (S : Finset (α × α)) (X Y : Finset α)
    (E : C → α × α → Prop) (W : C → α × α → γ → Prop) where
  diag : Finset (α × α)
  part : C → Finset (α × α)
  witness : ∀ c, part c → γ
  mem_diag : ∀ {z}, z ∈ diag ↔ z ∈ S ∧ z.1 = z.2
  part_subset : ∀ c, part c ⊆ S
  part_ne : ∀ c z, z ∈ part c → z.1 ≠ z.2
  part_valid : ∀ c z, z ∈ part c → E c z
  witness_valid : ∀ c (z : part c), W c z (witness c z)
  cover : ∀ z ∈ S, z.1 ≠ z.2 → ∃! c, z ∈ part c
  mass : S.card = diag.card + ∑ c, (part c).card
  diag_le : diag.card ≤ min X.card Y.card

variable {S : Finset (α × α)} {X Y : Finset α}
    {E : C → α × α → Prop} {W : C → α × α → γ → Prop}

/-- Route once by classical choice. Inside `S`, `none` tags exactly the diagonal;
`some c` tags the pairs routed to chart `c`. Witnesses are chosen only on those fibers. -/
noncomputable def ofCover (hS : S ⊆ X ×ˢ Y)
    (hcover : ∀ z ∈ S, z.1 ≠ z.2 → ∃ c, E c z ∧ ∃ m, W c z m) : Data S X Y E W := by
  classical
  let tag (z : α × α) : Option C :=
    if h : z ∈ S ∧ z.1 ≠ z.2 then some (hcover z h.1 h.2).choose else none
  let fiber (k : Option C) := S.filter fun z => tag z = k
  have diag_spec {z : α × α} : z ∈ fiber none ↔ z ∈ S ∧ z.1 = z.2 := by
    by_cases hz : z ∈ S <;> by_cases he : z.1 = z.2 <;> simp [fiber, tag, hz, he]
  have chart_spec {c : C} {z : α × α} (hz : z ∈ fiber (some c)) :
      z.1 ≠ z.2 ∧ E c z ∧ ∃ m, W c z m := by
    have ht : tag z = some c := (Finset.mem_filter.mp hz).2
    by_cases h : z ∈ S ∧ z.1 ≠ z.2
    · have hc : (hcover z h.1 h.2).choose = c :=
        Option.some.inj (by simpa only [tag, dif_pos h] using ht)
      exact ⟨h.2, hc ▸ (hcover z h.1 h.2).choose_spec⟩
    · simp [tag, h] at ht
  refine
    { diag := fiber none
      part := fun c => fiber (some c)
      witness := fun c z => (chart_spec (c := c) z.property).2.2.choose
      mem_diag := diag_spec
      part_subset := fun _ => Finset.filter_subset _ _
      part_ne := fun _ _ hz => (chart_spec hz).1
      part_valid := fun _ _ hz => (chart_spec hz).2.1
      witness_valid := fun _ z => (chart_spec z.property).2.2.choose_spec
      cover := ?_
      mass := ?_
      diag_le := ?_ }
  · intro z hz hn
    have ht : tag z = some (hcover z hz hn).choose := dif_pos ⟨hz, hn⟩
    refine ⟨_, Finset.mem_filter.mpr ⟨hz, ht⟩, fun b hb => ?_⟩
    exact Option.some.inj ((Finset.mem_filter.mp hb).2.symm.trans ht)
  · calc
      S.card = ∑ k : Option C, (fiber k).card :=
        Finset.card_eq_sum_card_fiberwise (f := tag) (fun _ _ => Finset.mem_univ _)
      _ = _ := Fintype.sum_option _
  · have hs : fiber none ⊆ (X ∩ Y).diag := by
      intro z hz
      obtain ⟨hzS, he⟩ := diag_spec.mp hz
      obtain ⟨hx, hy⟩ := Finset.mem_product.mp (hS hzS)
      exact Finset.mem_diag.mpr ⟨Finset.mem_inter.mpr ⟨hx, he.symm ▸ hy⟩, he⟩
    calc
      (fiber none).card ≤ (X ∩ Y).diag.card := Finset.card_le_card hs
      _ = (X ∩ Y).card := Finset.diag_card _
      _ ≤ min X.card Y.card := le_min (Finset.card_le_card Finset.inter_subset_left)
        (Finset.card_le_card Finset.inter_subset_right)

namespace Data

variable (D : Data S X Y E W)

/-- Distinct charts have no assigned pair in common. -/
theorem part_disjoint : Pairwise fun c d => Disjoint (D.part c) (D.part d) := by
  intro c d hcd
  refine Finset.disjoint_left.mpr fun z hc hd => hcd ?_
  exact (D.cover z (D.part_subset c hc) (D.part_ne c z hc)).unique hc hd

/-- The diagonal is charged separately, never to a chart. -/
theorem diag_disjoint (c : C) : Disjoint D.diag (D.part c) :=
  Finset.disjoint_left.mpr fun z hz hc => D.part_ne c z hc (D.mem_diag.mp hz).2

/-- Sum independent upper bounds for the chart parts. -/
theorem card_le_sum (price : C → ℕ) (h : ∀ c, (D.part c).card ≤ price c) :
    S.card ≤ D.diag.card + ∑ c, price c := by
  rw [D.mass]
  exact Nat.add_le_add_left (Finset.sum_le_sum fun c _ => h c) _

/-- A uniform chart price costs exactly one factor of the number of charts. -/
theorem card_le_uniform {k : ℕ} (h : ∀ c, (D.part c).card ≤ k) :
    S.card ≤ D.diag.card + Fintype.card C * k := by
  simpa using D.card_le_sum (fun _ => k) h

/-- If there is a chart, a single heaviest part controls the full off-diagonal mass. -/
theorem exists_heavy (hC : 0 < Fintype.card C) :
    ∃ c, S.card ≤ D.diag.card + Fintype.card C * (D.part c).card := by
  have : Nonempty C := Fintype.card_pos_iff.mp hC
  obtain ⟨c, hc⟩ := Finite.exists_max (fun c => (D.part c).card)
  exact ⟨c, D.card_le_uniform hc⟩

end Data
end Erdos1083.FiniteAtlas
