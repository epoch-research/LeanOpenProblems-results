import Submission.RoutingDefs

/-!
# Charging ordered two-path mass to leakage and over-cap flags

An endpoint pair is counted with its full codegree: one charge for **each**
possible middle vertex. At a fixed middle vertex, a nonleaky path above the
codegree cutoff is charged only to its **first** endpoint. The palette `T x`
is arbitrary; it need not contain `x`, be symmetric, or come from a graph cutoff.
-/

namespace Erdos713.Routing
open Finset

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- Full codegree; paths with coincident endpoints are excluded separately. -/
noncomputable def massCodeg (H : SimpleGraph W) (a b : W) : ℕ :=
  (Nbh H a ∩ Nbh H b).card

/-- Neighbors at the flag `(x,a)` which see strictly more than `s` palette vertices. -/
noncomputable def massCapFlags (H : SimpleGraph W) (T : W → Finset W) (s : ℕ) (x : W) : Finset W :=
  (Nbh H x).filter fun a ↦ s < (Nbh H a ∩ T x).card

/-- Ordered, distinct-endpoint path mass at an inclusive natural cutoff. -/
noncomputable def massPath (H : SimpleGraph W) (k : ℕ) : ℕ :=
  ∑ a, ∑ b, if a ≠ b ∧ k ≤ massCodeg H a b then massCodeg H a b else 0

@[simp] theorem mass_mem_capFlags {H : SimpleGraph W} {T : W → Finset W} {s : ℕ} {x a : W} :
    a ∈ massCapFlags H T s x ↔ a ∈ Nbh H x ∧ s < (Nbh H a ∩ T x).card := mem_filter

/-- Membership interface for `leaky`, also for nonclassical decidable equality on `W`. -/
theorem mass_mem_leaky {H : SimpleGraph W} {T : W → Finset W} {m : ℕ} {x a b : W} :
    (a, b) ∈ leaky H T m x ↔ (a ∈ Nbh H x ∧ b ∈ Nbh H x) ∧
      a ≠ b ∧ m ≤ ((Nbh H a ∩ Nbh H b) \ T x).card := by
  cases Subsingleton.elim ‹DecidableEq W› (Classical.decEq W)
  classical simp [leaky]

/-- Local charging dichotomy. If the first flag is not over cap, at most `s`
common neighbors are in the palette, leaving at least `m` outside. -/
theorem mass_leaky_or_capFlag {H : SimpleGraph W} {T : W → Finset W} {s m : ℕ} {x a b : W}
    (ha : a ∈ Nbh H x) (hb : b ∈ Nbh H x) (hne : a ≠ b) (h : s + m ≤ massCodeg H a b) :
    (a, b) ∈ leaky H T m x ∨ a ∈ massCapFlags H T s x := by
  by_cases hc : s < (Nbh H a ∩ T x).card
  · exact Or.inr (mass_mem_capFlags.mpr ⟨ha, hc⟩)
  · refine Or.inl (mass_mem_leaky.mpr ⟨⟨ha, hb⟩, hne, ?_⟩)
    have hi : ((Nbh H a ∩ Nbh H b) ∩ T x).card ≤ (Nbh H a ∩ T x).card :=
      card_le_card (inter_subset_inter_right inter_subset_left)
    have hsplit := card_sdiff_add_card_inter (Nbh H a ∩ Nbh H b) (T x)
    unfold massCodeg at h
    omega

/-- Count paths selected by an endpoint test either at their endpoints
(with codegree weights) or at their middle vertex (with unit weights). -/
theorem mass_by_middle (H : SimpleGraph W) (P : W × W → Prop) [DecidablePred P] :
    (∑ a, ∑ b, if P (a, b) then massCodeg H a b else 0) =
      ∑ x, (((Nbh H x) ×ˢ (Nbh H x)).filter P).card := by
  let pairs := (univ : Finset (W × W)).filter P
  have hinc (p : W × W) (x : W) :
      p ∈ pairs ∧ x ∈ Nbh H p.1 ∩ Nbh H p.2 ↔
        p ∈ ((Nbh H x) ×ˢ (Nbh H x)).filter P ∧ x ∈ (univ : Finset W) := by
    simp only [pairs, mem_filter, mem_univ, true_and, and_true, mem_inter, mem_product, mem_Nbh]
    rw [H.adj_comm p.1 x, H.adj_comm p.2 x, and_comm]
  calc
    _ = ∑ p ∈ pairs, ∑ _x ∈ Nbh H p.1 ∩ Nbh H p.2, (1 : ℕ) := by
      simp [pairs, sum_filter, Fintype.sum_prod_type, massCodeg]
    _ = ∑ x, ∑ _p ∈ ((Nbh H x) ×ˢ (Nbh H x)).filter P, (1 : ℕ) := sum_comm' hinc
    _ = _ := by simp

/-- The local path budget: leakage plus one whole row of possible second
endpoints for every over-cap first endpoint. No factor of two is needed. -/
theorem mass_at_middle_le (H : SimpleGraph W) (T : W → Finset W) (s m : ℕ) (x : W) :
    (((Nbh H x) ×ˢ (Nbh H x)).filter fun p ↦ p.1 ≠ p.2 ∧ s + m ≤ massCodeg H p.1 p.2).card ≤
      (leaky H T m x).card + (massCapFlags H T s x).card * (Nbh H x).card := by
  rw [← card_product]
  refine (card_le_card (t := leaky H T m x ∪ (massCapFlags H T s x ×ˢ Nbh H x)) ?_).trans
    (card_union_le ..)
  rintro ⟨a, b⟩ hp
  obtain ⟨hab, hne, h⟩ := mem_filter.mp hp
  obtain ⟨ha, hb⟩ := mem_product.mp hab
  rcases mass_leaky_or_capFlag (T := T) ha hb hne h with hl | hc
  · exact mem_union_left _ hl
  · exact mem_union_right _ (mem_product.mpr ⟨hc, hb⟩)

/-- Stand-alone path-mass bound for any finite host and any family of palettes. -/
theorem massPath_le (H : SimpleGraph W) (T : W → Finset W) (s m : ℕ) :
    massPath H (s + m) ≤ (∑ x, (leaky H T m x).card) +
      ∑ x, (massCapFlags H T s x).card * (Nbh H x).card := by
  rw [massPath, mass_by_middle H (fun p ↦ p.1 ≠ p.2 ∧ s + m ≤ massCodeg H p.1 p.2),
    ← sum_add_distrib]
  exact sum_le_sum fun x _ ↦ mass_at_middle_le H T s m x

/-- A uniform bound on the number of over-cap flags costs at most `cap` times
  the degree sum. -/
theorem massPath_le_of_cap {H : SimpleGraph W} {T : W → Finset W} {s cap : ℕ} (m : ℕ)
    (hc : ∀ x, (massCapFlags H T s x).card ≤ cap) :
    massPath H (s + m) ≤ (∑ x, (leaky H T m x).card) + cap * ∑ x, (Nbh H x).card := by
  refine (massPath_le H T s m).trans (Nat.add_le_add_left ?_ _)
  rw [mul_sum]
  exact sum_le_sum fun x _ ↦ Nat.mul_le_mul_right _ (hc x)

/- Real thresholds and first moments. -/

omit [DecidableEq W] in
/-- Rewrite the routing neighborhood in terms of any supplied mathlib neighborhood instance. -/
theorem mass_Nbh_eq_neighborFinset (H : SimpleGraph W) (x : W) [Fintype (H.neighborSet x)] :
    Nbh H x = H.neighborFinset x := by ext y; simp

/-- Casting the path count casts the weights, not the inclusive cutoff. -/
theorem massPath_cast (H : SimpleGraph W) (k : ℕ) :
    (massPath H k : ℝ) =
      ∑ a, ∑ b, if a ≠ b ∧ k ≤ massCodeg H a b then (massCodeg H a b : ℝ) else 0 := by
  simp only [massPath, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero]

/-- Real, weighted version of `massPath_le`. -/
theorem massPath_le_real (H : SimpleGraph W) (T : W → Finset W) (s m : ℕ) :
    (∑ a, ∑ b, if a ≠ b ∧ s + m ≤ massCodeg H a b then (massCodeg H a b : ℝ) else 0) ≤
      (∑ x, ((leaky H T m x).card : ℝ)) +
        ∑ x, ((massCapFlags H T s x).card : ℝ) * (Nbh H x).card := by
  rw [← massPath_cast]
  exact_mod_cast massPath_le H T s m

/-- A strict real tail is bounded by the inclusive natural tail, even at
`thresh = k - 1`: codegrees are integral. -/
theorem mass_real_tail_le_path (H : SimpleGraph W) {k : ℕ} {thresh : ℝ}
    (hk : (k : ℝ) ≤ thresh + 1) :
    (∑ a, ∑ b, if a ≠ b ∧ thresh < (massCodeg H a b : ℝ) then (massCodeg H a b : ℝ) else 0) ≤
      (massPath H k : ℝ) := by
  rw [massPath_cast]
  apply sum_le_sum; intro a _
  apply sum_le_sum; intro b _
  by_cases h : a ≠ b ∧ thresh < (massCodeg H a b : ℝ)
  · have hlt : (k : ℝ) < (massCodeg H a b : ℝ) + 1 := hk.trans_lt (by linarith [h.2])
    have hn : k ≤ massCodeg H a b := Nat.le_of_lt_succ (by exact_mod_cast hlt)
    rw [if_pos h, if_pos ⟨h.1, hn⟩]
  · rw [if_neg h]; split <;> positivity

/-- Real strict-tail path estimate with a uniform over-cap flag bound. -/
theorem mass_real_tail_le_of_cap {H : SimpleGraph W} {T : W → Finset W} {s m cap : ℕ} {thresh : ℝ}
    (hcut : (s : ℝ) + m ≤ thresh + 1) (hc : ∀ x, (massCapFlags H T s x).card ≤ cap) :
    (∑ a, ∑ b, if a ≠ b ∧ thresh < (massCodeg H a b : ℝ) then (massCodeg H a b : ℝ) else 0) ≤
      ((∑ x, (leaky H T m x).card : ℕ) : ℝ) + (cap : ℝ) * ∑ x, ((Nbh H x).card : ℝ) := by
  refine (mass_real_tail_le_path (k := s + m) H (by simpa only [Nat.cast_add] using hcut)).trans ?_
  exact_mod_cast massPath_le_of_cap (H := H) m hc

/-- At a fixed middle vertex, count the strict real leakage event by a subset
of the routing finset `leaky`. -/
theorem mass_leak_row_le_real (H : SimpleGraph W) (T : W → Finset W) {m : ℕ} {thresh : ℝ}
    (hm : (m : ℝ) ≤ thresh) (x : W) :
    (∑ a ∈ Nbh H x, ∑ b ∈ Nbh H x,
        if a ≠ b ∧ thresh < (((Nbh H a ∩ Nbh H b) \ T x).card : ℝ) then (1 : ℝ) else 0) ≤
      ((leaky H T m x).card : ℝ) := by
  let P (p : W × W) := p.1 ≠ p.2 ∧ thresh < (((Nbh H p.1 ∩ Nbh H p.2) \ T x).card : ℝ)
  have hsub : ((Nbh H x ×ˢ Nbh H x).filter P) ⊆ leaky H T m x := by
    rintro ⟨a, b⟩ hp
    obtain ⟨hab, hne, h⟩ := mem_filter.mp hp
    exact mass_mem_leaky.mpr ⟨mem_product.mp hab, hne, by exact_mod_cast hm.trans h.le⟩
  calc
    _ = ∑ p ∈ Nbh H x ×ˢ Nbh H x, if P p then (1 : ℝ) else 0 := (sum_product ..).symm
    _ = (((Nbh H x ×ˢ Nbh H x).filter P).card : ℝ) := sum_boole P _
    _ ≤ _ := by exact_mod_cast card_le_card hsub

/-- Global strict real leakage count, bounded by the cast of the *natural*
leakage count as used in `negligible_leaky`. -/
theorem mass_leak_sum_le_real (H : SimpleGraph W) (T : W → Finset W) {m : ℕ} {thresh : ℝ}
    (hm : (m : ℝ) ≤ thresh) :
    (∑ x, ∑ a ∈ Nbh H x, ∑ b ∈ Nbh H x,
        if a ≠ b ∧ thresh < (((Nbh H a ∩ Nbh H b) \ T x).card : ℝ) then (1 : ℝ) else 0) ≤
      ((∑ x, (leaky H T m x).card : ℕ) : ℝ) := by
  rw [Nat.cast_sum]
  exact sum_le_sum fun x _ ↦ mass_leak_row_le_real H T hm x

/-- Reuse a natural palette first moment in real estimates: instantiate `h`
with `thick_first_moment_le` and absorb its squared cap in any larger `err`. -/
theorem mass_first_moment_le_real {H : SimpleGraph W} {Y : Finset W} {x : W} {s cap : ℕ} {err : ℝ}
    (h : (∑ y ∈ Y, massCodeg H x y) ≤ s * (Nbh H x).card + cap ^ 2)
    (herr : (cap : ℝ) ^ 2 ≤ err) :
    (∑ y ∈ Y, (massCodeg H x y : ℝ)) ≤ (s : ℝ) * (Nbh H x).card + err := by
  calc
    _ ≤ (s : ℝ) * (Nbh H x).card + (cap : ℝ) ^ 2 := by exact_mod_cast h
    _ ≤ _ := add_le_add_right herr _

end Erdos713.Routing
