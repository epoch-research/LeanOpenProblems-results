import Submission.E101.Geometry.Basic
import Submission.E101.Sweep.Motion
import Submission.E101.Sweep.Epoch

/-!
# Dense crops of selected fourfolds

The sweep enumerates *all* the distinct intersections of the wires. A row
of a `FourDiagram` names one of these intersections, and its block consists
of exactly the four named slots. Rows need not exhaust the fourfolds.

`exists_dense_crop_of_rows` counts only a specified row finset, even when
other fourfolds are present. Its witness-membership conclusion is precisely
the argument of `FourDiagram.crop`, so the selected positions and the four
ordered slots survive in the original chart.
-/

namespace E101.FourDiagram
open Finset Sweep
open scoped Classical
noncomputable section

variable {W R : Type*} [Fintype W] (D : FourDiagram W R)

/-- Two distinct slots determine the actual sweep vertex of a named row. -/
theorem pos_mem_vertices (r : R) : D.pos r ∈ vertices D.vel D.off := by
  let x := D.slot r 0
  let y := D.slot r 1
  have hxy : x ≠ y := (D.slot r).injective.ne (by decide : (0 : Fin 4) ≠ 1)
  have hx : D.vel x * (D.pos r).1 + D.off x = (D.pos r).2 := D.on_wire r 0
  have hy : D.vel y * (D.pos r).1 + D.off y = (D.pos r).2 := D.on_wire r 1
  have ht : (D.off y - D.off x) / (D.vel x - D.vel y) = (D.pos r).1 := by
    apply (div_eq_iff (sub_ne_zero.mpr (D.vel_inj.ne hxy))).mpr
    linear_combination hy - hx
  have he : vertex D.vel D.off x y = D.pos r := by simp only [vertex, ht, hx]
  exact he ▸ vertex_mem D.vel D.off hxy

/-- The cap and the slot embedding identify the *entire* hit set at the row. -/
theorem hit_pos_eq (r : R) : hit D.vel D.off (D.pos r) = univ.map (D.slot r) := by
  symm
  apply eq_of_subset_of_card_le
  · intro w hw
    obtain ⟨j, _, rfl⟩ := mem_map.mp hw
    exact mem_filter.mpr ⟨mem_univ _, D.on_wire r j⟩
  · rw [card_map, card_univ, Fintype.card_fin]
    exact D.cap (D.pos r).1 (D.pos r).2

/-- Crop an arbitrary finset `A` of named rows. The row count on the left
is `A.card`, and only rows from that same `A` count on the right. -/
theorem exists_dense_crop_of_rows (A : Finset R) {k : ℕ} (hk : 4 ≤ k) (hkn : k ≤ Fintype.card W) :
    ∃ (b : Finset W) (s : Finset R), s ⊆ A ∧ (∀ r ∈ s, ∀ j, D.slot r j ∈ b) ∧
      b.card ≤ 5*k ∧ k^2 * A.card ≤ 9 * (Fintype.card W)^2 * s.card := by
  obtain ⟨T, e, hblock⟩ := real_sweep D.vel D.off D.vel_inj (fun v _ => D.cap v.1 v.2)
  let site (r : R) : ↥(vertices D.vel D.off) := ⟨D.pos r, D.pos_mem_vertices r⟩
  let time (r : R) := e.symm (site r)
  let step : R ↪ ℕ := ⟨fun r => (time r).val, by
    intro p q ht
    have h : time p = time q := Fin.ext ht
    exact D.pos_inj (congrArg Subtype.val (e.symm.injective h))⟩
  have block (r : R) : T.block (step r) = univ.map (D.slot r) := by
    have h : (e (time r)).val = D.pos r := congrArg Subtype.val (e.apply_symm_apply (site r))
    exact (hblock (time r)).trans (by rw [h, D.hit_pos_eq])
  have rich : A.map step ⊆ T.rich := by
    intro t ht
    obtain ⟨r, _, rfl⟩ := mem_map.mp ht
    exact mem_filter.mpr ⟨mem_range.mpr (time r).isLt, by rw [block r]; simp⟩
  obtain ⟨b, hb, hcount⟩ := Sweep.exists_crop T (A.map step) rich hk hkn
  refine ⟨b, A.filter (fun r => T.block (step r) ⊆ b), filter_subset .., ?_, hb, ?_⟩
  · intro r hr j
    apply (mem_filter.mp hr).2
    rw [block r]
    exact mem_map.mpr ⟨j, mem_univ _, rfl⟩
  · simpa only [filter_map, card_map, Function.comp_def] using hcount

/-- Finite-row form, with named cardinalities for both kinds of labels. -/
theorem exists_dense_crop [Fintype R] {e n k : ℕ} (he : Fintype.card R = e)
    (hn : Fintype.card W = n) (hk : 4 ≤ k) (hkn : k ≤ n) :
    ∃ (b : Finset W) (s : Finset R), (∀ r ∈ s, ∀ j, D.slot r j ∈ b) ∧
      b.card ≤ 5*k ∧ k^2 * e ≤ 9 * n^2 * s.card := by
  subst e n
  obtain ⟨b, s, _, hs, hb, hc⟩ := D.exists_dense_crop_of_rows univ hk hkn
  exact ⟨b, s, hs, hb, by simpa only [card_univ] using hc⟩

/-- At input density at least `δ > 0`, the retained population grows as `δ k²/9`
while its density on the *actual cropped alphabet* is at least `δ/225`.
This is the arity reduction for the two-bank cusp argument. -/
theorem exists_crop_at_density (A : Finset R) {k : ℕ} (hk : 4 ≤ k) (hkn : k ≤ Fintype.card W)
    {δ : ℝ} (hδ : 0 < δ) (dense : δ ≤ (A.card : ℝ) / (Fintype.card W : ℝ)^2) :
    ∃ (b : Finset W) (s : Finset R), s ⊆ A ∧ (∀ r ∈ s, ∀ j, D.slot r j ∈ b) ∧
      b.card ≤ 5*k ∧ δ * (k : ℝ)^2 / 9 ≤ s.card ∧ δ / 225 ≤ (s.card : ℝ) / (b.card : ℝ)^2 := by
  obtain ⟨b, s, sub, cover, size, count⟩ := D.exists_dense_crop_of_rows A hk hkn
  have hn : 0 < (Fintype.card W : ℝ)^2 := sq_pos_of_pos (Nat.cast_pos.mpr (by omega))
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have count' : (k : ℝ)^2 * A.card ≤ 9 * (Fintype.card W : ℝ)^2 * s.card := by exact_mod_cast count
  have mass : δ * (k : ℝ)^2 / 9 ≤ s.card := by
    apply le_of_mul_le_mul_left (a := (Fintype.card W : ℝ)^2) _ hn
    nlinarith only [count', mul_le_mul_of_nonneg_left ((le_div_iff₀ hn).mp dense) (sq_nonneg (k : ℝ))]
  have hs : 0 < (s.card : ℝ) := (by positivity : 0 < δ * (k : ℝ)^2 / 9).trans_le mass
  obtain ⟨r, hr⟩ := card_pos.mp (Nat.cast_pos.mp hs)
  have hb : 0 < (b.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨D.slot r 0, cover r hr 0⟩)
  have sq : (b.card : ℝ)^2 ≤ (5 * (k : ℝ))^2 := by exact_mod_cast Nat.pow_le_pow_left size 2
  refine ⟨b, s, sub, cover, size, mass, (le_div_iff₀ (sq_pos_of_pos hb)).mpr ?_⟩
  calc δ / 225 * (b.card : ℝ)^2 ≤ δ / 225 * (5 * (k : ℝ))^2 :=
          mul_le_mul_of_nonneg_left sq (by positivity)
       _ = δ * (k : ℝ)^2 / 9 := by ring
       _ ≤ _ := mass

end
end E101.FourDiagram
