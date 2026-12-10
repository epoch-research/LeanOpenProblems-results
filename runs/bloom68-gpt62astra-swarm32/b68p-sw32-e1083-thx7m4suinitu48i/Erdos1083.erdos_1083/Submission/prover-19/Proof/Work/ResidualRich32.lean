import Submission.Proof.Work.PolarClaims5

/-! # Lifting the child exemption mask on an actual residual

We use the strict `Rich` and existential `Exempt` of `PolarClaims5` at both scales.
Only the child needs a packing bound, and only for **finite** families. No list of all
maximal nulls, sign coloring, or parent packing is needed. Parent and child thresholds
may differ. With the same threshold take `L₀ = L`; with packing constant `K = 4` the
bill is `8 * L` times the parent power (no epsilon loss).
-/

namespace Erdos1083.ResidualRich32
open PolarClaims5 Finset

section Residual
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Single-color oracle at the specified child, including only the names in the request. -/
def RichPacking (B : LinearMap.BilinForm ℝ V) (d a r L K : ℕ) (Z : Finset (Space V)) : Prop :=
  ∀ J : Finset (Space V), (∀ M ∈ J, MaxNull B d M ∧ Rich Z a r L M) →
    (∑ M ∈ J, (inside Z M).card) ≤ K * r ^ a

/-- A geometric packing theorem may provide the oracle on demand at any good input.
The actual counting lemmas below take just the two instantiated `RichPacking` hypotheses. -/
def GoodPacking (B : LinearMap.BilinForm ℝ V) (Cn : ℕ → Space V → Prop) (d e r L K : ℕ) : Prop :=
  ∀ Z, Good Cn d e r Z → RichPacking B d (d-e) r L K Z

/-- Actual residual flags deleted by the child but *not* by the parent. The parent test
uses its original populations `X,Y`, not `Xc,Yc` re-tested at the parent radius. -/
noncomputable def lostFlags (B : LinearMap.BilinForm ℝ V) (d e f r L₀ R L : ℕ)
    (Xc Yc X Y : Finset (Space V)) : Finset (Space V × Space V) :=
  flags (fun U S => Perp B U S ∧ Exempt B d e f r L₀ Xc Yc U S ∧
    ¬Exempt B d e f R L X Y U S) Xc Yc

variable {B : LinearMap.BilinForm ℝ V} {d e f r L₀ R L K : ℕ}
  {Xc Yc X Y : Finset (Space V)}

@[simp] theorem mem_lostFlags {z : Space V × Space V} :
    z ∈ lostFlags B d e f r L₀ R L Xc Yc X Y ↔
      z.1 ∈ Xc ∧ z.2 ∈ Yc ∧ Perp B z.1 z.2 ∧ Exempt B d e f r L₀ Xc Yc z.1 z.2 ∧
      ¬Exempt B d e f R L X Y z.1 z.2 := mem_flags

/-- Choose a witness only on the subtype of selected exempt edges, then take its finite
image. Every name on the list is used by an actual selected pair; conversely every
selected pair is covered. This also works for an empty selection. -/
theorem finite_witnesses (E : Finset (Space V × Space V))
    (h : ∀ z ∈ E, Exempt B d e f r L₀ Xc Yc z.1 z.2) :
    ∃ J : Finset (Space V), J.card ≤ E.card ∧
      (∀ M ∈ J, MaxNull B d M ∧ Rich Xc (d-e) r L₀ M ∧ Rich Yc (d-f) r L₀ M ∧
        ∃ z ∈ E, z.1 ≤ M ∧ z.2 ≤ M) ∧
      ∀ z ∈ E, ∃ M ∈ J, z.1 ≤ M ∧ z.2 ≤ M := by
  classical
  let w (z : E) : Space V := (h z.1 z.2).choose
  have hw (z : E) : MaxNull B d (w z) ∧ z.val.1 ≤ w z ∧ z.val.2 ≤ w z ∧
      Rich Xc (d-e) r L₀ (w z) ∧ Rich Yc (d-f) r L₀ (w z) := (h z.1 z.2).choose_spec
  refine ⟨E.attach.image w, card_image_le.trans (card_attach.le), ?_, ?_⟩
  · intro M hM
    obtain ⟨z, _, rfl⟩ := mem_image.mp hM
    obtain ⟨hm, hx, hy, hxr, hyr⟩ := hw z
    exact ⟨hm, hxr, hyr, z.1, z.2, hx, hy⟩
  · intro z hz
    let t : E := ⟨z, hz⟩
    exact ⟨w t, mem_image.mpr ⟨t, mem_attach .., rfl⟩, (hw t).2.1, (hw t).2.2.1⟩

private theorem inside_le_of_not_rich {Zc Z : Finset (Space V)} {a : ℕ} {M : Space V}
    (hs : Zc ⊆ Z) (hn : ¬Rich Z a R L M) : (inside Zc M).card ≤ L * R ^ (a-1) :=
  (card_le_card (show inside Zc M ⊆ inside Z M from fun _ hz =>
    mem_inside.mpr ⟨hs (mem_inside.mp hz).1, (mem_inside.mp hz).2⟩)).trans (le_of_not_gt hn)

/-- The mixed-scale bill before using `r ≤ R`. For each chosen witness one parent side
is small; charge that bound times the *opposite child* occupancy. Rectangles need not be
disjoint, and the incoming selection need not be a union of rectangles. -/
theorem selected_lift_mixed (E : Finset (Space V × Space V))
    (hE : E ⊆ lostFlags B d e f r L₀ R L Xc Yc X Y) (hx : Xc ⊆ X) (hy : Yc ⊆ Y)
    (px : RichPacking B d (d-e) r L₀ K Xc) (py : RichPacking B d (d-f) r L₀ K Yc) :
    E.card ≤ L * R ^ (d-e-1) * (K * r ^ (d-f)) + (K * r ^ (d-e)) * (L * R ^ (d-f-1)) := by
  classical
  obtain ⟨J, _, hJ, cover⟩ := finite_witnesses E fun _ hz => (mem_lostFlags.mp (hE hz)).2.2.2.1
  let A (M : Space V) := (inside Xc M).card
  let D (M : Space V) := (inside Yc M).card
  let p := L * R ^ (d-e-1)
  let q := L * R ^ (d-f-1)
  have hA : (∑ M ∈ J, A M) ≤ K * r ^ (d-e) := px J fun M hM => ⟨(hJ M hM).1, (hJ M hM).2.1⟩
  have hD : (∑ M ∈ J, D M) ≤ K * r ^ (d-f) := py J fun M hM => ⟨(hJ M hM).1, (hJ M hM).2.2.1⟩
  have area (M : Space V) (hM : M ∈ J) : A M * D M ≤ p * D M + A M * q := by
    obtain ⟨hm, _, _, z, hz, h1, h2⟩ := hJ M hM
    by_cases hxr : Rich X (d-e) R L M
    · have hyr : ¬Rich Y (d-f) R L M := fun h => (mem_lostFlags.mp (hE hz)).2.2.2.2
          ⟨M, hm, h1, h2, hxr, h⟩
      exact (Nat.mul_le_mul_left (A M) (inside_le_of_not_rich hy hyr)).trans (Nat.le_add_left ..)
    · exact (Nat.mul_le_mul_right (D M) (inside_le_of_not_rich hx hxr)).trans (Nat.le_add_right ..)
  let rect (M : Space V) := inside Xc M ×ˢ inside Yc M
  have hc : E ⊆ J.biUnion rect := by
    intro z hz
    obtain ⟨M, hM, h1, h2⟩ := cover z hz
    obtain ⟨hxz, hyz, _⟩ := mem_lostFlags.mp (hE hz)
    exact mem_biUnion.mpr ⟨M, hM, mem_product.mpr ⟨mem_inside.mpr ⟨hxz, h1⟩, mem_inside.mpr ⟨hyz, h2⟩⟩⟩
  calc
    E.card ≤ (J.biUnion rect).card := card_le_card hc
    _ ≤ ∑ M ∈ J, A M * D M := by
      simpa only [rect, A, D, card_product] using (card_biUnion_le (s := J) (t := rect))
    _ ≤ ∑ M ∈ J, (p * D M + A M * q) := sum_le_sum area
    _ = p * (∑ M ∈ J, D M) + (∑ M ∈ J, A M) * q := by rw [sum_add_distrib, mul_sum, sum_mul]
    _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_left p hD) (Nat.mul_le_mul_right q hA)

/-- Parent-power price for *any finite selection* of residual lost flags. The packing
oracle is the only place child goodness is needed. Parent goodness is not used at all.
No positive lower bound on either residual population, nor on `r/R`, is assumed. -/
theorem selected_lift_bill (E : Finset (Space V × Space V))
    (hE : E ⊆ lostFlags B d e f r L₀ R L Xc Yc X Y) (he : e < d) (hf : f < d) (hrR : r ≤ R)
    (hx : Xc ⊆ X) (hy : Yc ⊆ Y)
    (px : RichPacking B d (d-e) r L₀ K Xc) (py : RichPacking B d (d-f) r L₀ K Yc) :
    E.card ≤ 2 * K * L * R ^ ((d-e) + (d-f) - 1) := by
  have ha : d-e-1 + (d-f) = (d-e) + (d-f) - 1 := by omega
  have hb : (d-e) + (d-f-1) = (d-e) + (d-f) - 1 := by omega
  calc
    _ ≤ _ := selected_lift_mixed E hE hx hy px py
    _ ≤ L * R ^ (d-e-1) * (K * R ^ (d-f)) + (K * R ^ (d-e)) * (L * R ^ (d-f-1)) := by gcongr
    _ = K * L * (R ^ (d-e-1) * R ^ (d-f)) + K * L * (R ^ (d-e) * R ^ (d-f-1)) := by ring
    _ = _ := by rw [← pow_add, ← pow_add, ha, hb]; ring

/-- Good-child form with the absolute packing constant four. In particular this bounds
*all* lost edges for `L₀ = L ≥ 2` and `1 ≤ r ≤ R`. Once the child packing is supplied,
the bound holds even without the lower bounds on the thresholds and scales. -/
theorem lostFlags_le_of_good {Cn : ℕ → Space V → Prop}
    (he : e < d) (hf : f < d) (hrR : r ≤ R) (hx : Xc ⊆ X) (hy : Yc ⊆ Y)
    (gx : Good Cn d e r Xc) (gy : Good Cn d f r Yc)
    (px : GoodPacking B Cn d e r L₀ 4) (py : GoodPacking B Cn d f r L₀ 4) :
    (lostFlags B d e f r L₀ R L Xc Yc X Y).card ≤ 8 * L * R ^ ((d-e) + (d-f) - 1) :=
  selected_lift_bill _ Subset.rfl he hf hrR hx hy (px Xc gx) (py Yc gy)

open Classical in
/-- Exact comparison on a selection, as an equality of finsets. No pair outside `E`
needs to be examined in forming the selected difference. -/
theorem selected_mask (E : Finset (Space V × Space V))
    (hE : E ⊆ ordinary B d e f R L X Y) (hends : E ⊆ Xc ×ˢ Yc) :
    E \ ordinary B d e f r L₀ Xc Yc = E ∩ lostFlags B d e f r L₀ R L Xc Yc X Y := by
  ext z
  constructor
  · intro hz
    obtain ⟨he, hno⟩ := mem_sdiff.mp hz
    obtain ⟨hx, hy⟩ := mem_product.mp (hends he)
    obtain ⟨_, _, hp, hn⟩ := mem_flags.mp (hE he)
    refine mem_inter.mpr ⟨he, mem_lostFlags.mpr ⟨hx, hy, hp, ?_, hn⟩⟩
    by_contra hc
    exact hno (mem_flags.mpr ⟨hx, hy, hp, hc⟩)
  · intro hz
    obtain ⟨he, hl⟩ := mem_inter.mp hz
    exact mem_sdiff.mpr ⟨he, fun ho => (mem_flags.mp ho).2.2.2 (mem_lostFlags.mp hl).2.2.2.1⟩

/-- Adapter for a masked induction: of all the selected parent-ordinary flags whose
endpoints survived into `Xc ×ˢ Yc`, only the part in `lostFlags` must be added to the
child's ordinary bill. The child estimate itself is not assumed here. -/
theorem selected_residual_le (E : Finset (Space V × Space V))
    (hE : E ⊆ ordinary B d e f R L X Y) (hends : E ⊆ Xc ×ˢ Yc)
    (he : e < d) (hf : f < d) (hrR : r ≤ R) (hx : Xc ⊆ X) (hy : Yc ⊆ Y)
    (px : RichPacking B d (d-e) r L₀ K Xc) (py : RichPacking B d (d-f) r L₀ K Yc) :
    E.card ≤ (ordinary B d e f r L₀ Xc Yc).card + 2 * K * L * R ^ ((d-e) + (d-f) - 1) := by
  classical
  rw [← card_inter_add_card_sdiff E (ordinary B d e f r L₀ Xc Yc), selected_mask E hE hends]
  exact Nat.add_le_add (card_le_card inter_subset_right)
    (selected_lift_bill _ inter_subset_right he hf hrR hx hy px py)

/-- Real-price version. The first term is available to the good-child scale induction;
the extra term has no dependence on that induction's constant. -/
theorem selected_residual_price (E : Finset (Space V × Space V))
    (hE : E ⊆ ordinary B d e f R L X Y) (hends : E ⊆ Xc ×ˢ Yc)
    (he : e < d) (hf : f < d) (hr : 1 ≤ r) (hrR : r ≤ R) (hx : Xc ⊆ X) (hy : Yc ⊆ Y)
    (px : RichPacking B d (d-e) r L₀ K Xc) (py : RichPacking B d (d-f) r L₀ K Yc)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (E.card : ℝ) ≤ ((ordinary B d e f r L₀ Xc Yc).card : ℝ) + (2 * K * L : ℕ) * price (d-e) (d-f) R ε := by
  have hb : (R : ℝ) ^ ((d-e) + (d-f) - 1) ≤ price (d-e) (d-f) R ε := by
    rw [price, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hr.trans hrR) (le_add_of_nonneg_right hε)
  calc
    _ ≤ ((ordinary B d e f r L₀ Xc Yc).card : ℝ) + (2 * K * L : ℕ) * (R : ℝ) ^ ((d-e) + (d-f) - 1) := by
      exact_mod_cast selected_residual_le E hE hends he hf hrR hx hy px py
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)) _

end Residual

open QuadraticMap

/-- The uniform version of the same one-color oracle, only for the split signatures,
positive radii, and good inputs in the quantifiers of `SplitClaim`. -/
def SplitPacking (Cn : CanonicalSystem) (d e L K : ℕ) : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] (Q : QuadraticForm ℝ V),
    Module.finrank ℝ V = 2*d+2 → sigPos Q = d+1 → sigNeg Q = d+1 →
    ∀ r : ℕ, 1 ≤ r → GoodPacking (associated Q) (Cn (associated Q)) d e r L K

/-- Threshold amplification at the same scale. Only packing at `L₀` is assumed. There
is no upper bound on `L` and the output constant is the old one plus `2*K*L`. -/
theorem splitClaim_amplify {Cn : CanonicalSystem} {d e f L₀ L K : ℕ} {ε : ℝ}
    (he : e < d) (hf : f < d) (hε : 0 ≤ ε)
    (px : SplitPacking Cn d e L₀ K) (py : SplitPacking Cn d f L₀ K)
    (old : SplitClaim Cn d e f L₀ ε) : SplitClaim Cn d e f L ε := by
  obtain ⟨C, hC, base⟩ := old
  let D : ℕ := 2 * K * L
  refine ⟨C + D, add_pos_of_pos_of_nonneg hC (Nat.cast_nonneg D), ?_⟩
  intro V _ _ _ Q hd hp hn R hR X Y gx gy
  let E := ordinary (associated Q) d e f R L X Y
  have ends : E ⊆ X ×ˢ Y := fun _ hz => mem_product.mpr ⟨(mem_flags.mp hz).1, (mem_flags.mp hz).2.1⟩
  have h := selected_residual_price E Subset.rfl ends he hf hR le_rfl Subset.rfl Subset.rfl
    (px V Q hd hp hn R hR X gx) (py V Q hd hp hn R hR Y gy) hε
  calc
    _ ≤ ((ordinary (associated Q) d e f R L₀ X Y).card : ℝ) + D * price (d-e) (d-f) R ε := h
    _ ≤ C * price (d-e) (d-f) R ε + D * price (d-e) (d-f) R ε :=
      add_le_add_left (base V Q hd hp hn R hR X Y gx gy) _
    _ = _ := (add_mul ..).symm

end Erdos1083.ResidualRich32
