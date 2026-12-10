import Submission.Upper.Moments
import Submission.Upper.Large
import Submission.Upper.Rotation
import Submission.Upper.Layout
import Submission.Upper.Good
import Submission.Upper.Layers
import Submission.Upper.Shadow
import Submission.Upper.Regular
import Submission.Upper.Pattern

/-! # Transfer of the extremal exponent to a pattern expansion -/
namespace TuranLift
open SimpleGraph

/-- On a host forbidding the expansion, the large-moment alternative cannot occur. -/
private theorem small_of_free {W E : Type} [Fintype W] [Fintype E] (P : Pattern W E)
    (pp : P.Proper) (h : ℕ) : ∃ B : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V)
      [DecidableRel G.Adj] (D : ℕ), (∀ v, G.degree v ≤ D) →
      (P.expanded h).Free G → SmallMom G (h+1) B D := by
  have threshold : ∃ m : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      0 < h ∧ m * bad G (h+1) < mom G (h+1) → Layout P h G := by
    by_cases hh : 0 < h
    · obtain ⟨m, hm⟩ := largeLayout_of_rotate rotate P pp h hh
      exact ⟨m, fun V _ G hlarge => hm V G hlarge.2⟩
    · exact ⟨0, fun _ _ _ hlarge => (hh hlarge.1).elim⟩
  obtain ⟨m, hm⟩ := threshold
  obtain ⟨B, hB⟩ := momentDichotomy h m
  refine ⟨B, ?_⟩
  intro V _ G _ D hD hfree
  exact (hB V G D hD).resolve_right fun hlarge => hfree (expanded_of_layout (hm V G hlarge))

/-- Cancel the degree contribution from the shadow and take the reciprocal power. -/
private theorem degree_of_count {h : ℕ} {β A n d : ℝ} (hA : 0 ≤ A) (hn : 0 ≤ n)
    (hd : 0 < d) (hq : 0 < (h : ℝ) + 2 - β)
    (hc : d ^ (h+3) ≤ A * n * d ^ (1+β)) :
    d ≤ A ^ (1 / ((h : ℝ) + 2 - β)) * n ^ (1 / ((h : ℝ) + 2 - β)) := by
  rw [← Real.mul_rpow hA hn, one_div, Real.le_rpow_inv_iff_of_pos hd.le (mul_nonneg hA hn) hq]
  apply (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos hd (1+β))).mp
  rw [← Real.rpow_add hd, show (h : ℝ) + 2 - β + (1+β) = ((h+3 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_natCast]
  exact hc

/-- An old bound with exponent `1+β` gives the bound with degree exponent
`1/(h+2-β)` for the expansion with `h` interior vertices on each old edge. -/
theorem transfer : Transfer := by
  intro W E _ _ P h β ps pp pr hβ hβ₁ hupper
  obtain ⟨C, hC, old⟩ := hupper
  let q := (h : ℝ) + 2 - β
  let γ := 1 / q
  have hq₁ : 1 < q := by dsimp only [q]; linarith [Nat.cast_nonneg (α := ℝ) h]
  have hq : 0 < q := zero_lt_one.trans hq₁
  have hγ : 0 < γ := one_div_pos.mpr hq
  apply regularization (P.expanded h) γ hγ ((div_lt_one hq).mpr hq₁)
  obtain ⟨B, hB⟩ := small_of_free P pp h
  obtain ⟨cl, hlayer⟩ := layerSelection h
  intro K
  obtain ⟨M, Cg, d₀, hgood⟩ := manyGood h K B
  obtain ⟨cs, hshadow⟩ := shadowExtraction h M
  let L := Cg * cl * cs
  let A := (L : ℝ) * C * (2 * (K : ℝ)) ^ (1+β)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  refine ⟨max (d₀ : ℝ) (A ^ γ), (Nat.cast_nonneg d₀).trans (le_max_left ..), ?_⟩
  intro V _ _ G _ d hd hdeg hfree
  let n := Fintype.card V
  have hn : 0 < n := Fintype.card_pos
  by_cases hcut : d₀ ≤ d
  case neg =>
    have hnγ : 1 ≤ (n : ℝ)^γ := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ n from hn)) hγ.le
    calc
      (d : ℝ) ≤ d₀ := by exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge hcut))
      _ ≤ (d₀ : ℝ) * (n : ℝ)^γ := le_mul_of_one_le_right (Nat.cast_nonneg _) hnγ
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)
  have hD (v : V) := (hdeg v).2
  have hpaths := hgood V G d hcut hdeg (hB V G (K*d) hD hfree)
  obtain ⟨S, hLayers, hsel⟩ := hlayer V G M
  have hcount : n * d^(h+3) ≤ (Cg * cl * n^2) * S.card := calc
    _ ≤ Cg * (goodPaths G (h+1) M).card := hpaths
    _ ≤ Cg * (cl * n^2 * S.card) := Nat.mul_le_mul_left _ hsel
    _ = _ := by ac_rfl
  have hne : S.Nonempty := Finset.card_pos.mp (Nat.pos_of_mul_pos_left
    ((Nat.mul_pos hn (pow_pos hd (h+3))).trans_le hcount))
  obtain ⟨W', E', iW, iE, Q, qs, qp, hsize, hS, hsub⟩ := hshadow V G S (K*d) hne hLayers hD
  have hQfree : P.graph.Free Q.graph := fun hc =>
    hfree ((expanded_mono P Q h ps pp pr qs qp hc).trans hsub)
  let _ : DecidableRel Q.graph.Adj := fun _ _ => Classical.propDecidable _
  have he := old W' Q.graph hQfree
  rw [card_edges_graph Q qs qp] at he
  have hsize' : (Fintype.card W' : ℝ) ≤ (2 * (K : ℝ)) * d := by
    rw [mul_assoc]; exact_mod_cast hsize
  have hE : (Fintype.card E' : ℝ) ≤ C * ((2 * (K : ℝ)) * d)^(1+β) :=
    he.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) hsize' (by linarith)) hC)
  have hdE : d^(h+3) ≤ L * n * Fintype.card E' := by
    refine Nat.le_of_mul_le_mul_left ?_ hn
    calc
      n * d^(h+3) ≤ (Cg * cl * n^2) * S.card := hcount
      _ ≤ (Cg * cl * n^2) * (cs * Fintype.card E') := Nat.mul_le_mul_left _ hS
      _ = _ := by dsimp only [L]; rw [sq]; ac_rfl
  have hc : (d : ℝ)^(h+3) ≤ A * n * (d : ℝ)^(1+β) := calc
    _ ≤ (L : ℝ) * n * Fintype.card E' := by exact_mod_cast hdE
    _ ≤ (L : ℝ) * n * (C * ((2 * (K : ℝ)) * d)^(1+β)) :=
      mul_le_mul_of_nonneg_left hE (by positivity)
    _ = _ := by
      rw [Real.mul_rpow (show 0 ≤ 2 * (K : ℝ) by positivity) (Nat.cast_nonneg d)]
      dsimp only [A]
      ring
  calc
    (d : ℝ) ≤ A ^ γ * (n : ℝ)^γ :=
      degree_of_count hA (Nat.cast_nonneg _) (Nat.cast_pos.mpr hd) hq hc
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)

end TuranLift
