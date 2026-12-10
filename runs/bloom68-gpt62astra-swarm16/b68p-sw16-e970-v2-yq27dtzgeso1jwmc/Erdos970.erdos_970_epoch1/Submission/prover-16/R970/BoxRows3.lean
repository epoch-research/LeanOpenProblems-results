import Submission.R970.F185.Consumer
import Submission.R970.Label3
import Submission.R970.Dyads3

/-!
# From clean f185 boxes to actual first-stop rows

`extract_row` calls **`Erdos970.F185.Family.Clean.extract_sites`**. It retains
the clean-box ownership, the literal passing support at `H.sqrt`, the user's
extra payload, and the undiminished f293 mass/count estimates. The `Row`
majorant is the dyad-independent count of actual signed `Marks3.credited`
sites, not an assumed bound on root slack. Site overlap across parents is allowed.

`ScaledFamily` packages the same inputs in the usual normalization `U=Q/log Q`.
For any dirty fraction bounded by `δ₀<1` its one rate `rowRate K μ δ₀` is
independent of `a,H,Q` and of the surviving boxes. There is no eventual or
quadratic statement in this module.
-/
namespace Erdos970.BoxRows3
open Finset Rosser F185 F185.Family
noncomputable section

/-- Includes every prime `≤ H.sqrt`, not merely those strictly below the square root. -/
abbrev core (H : ℕ) : List ℕ := primesDescending (H.sqrt+1)

/-- The exact support/odd/rough/legal predicate needed by `Marks3.annular_subset`. -/
abbrev Pass (H : ℕ) (Q : ℝ) (d : ℕ) : Prop := Marks3.Parent H (core H) (Q^(2/5 : ℝ)) d

/-- The two scale endpoints belong to different dyads. -/
structure AtScale (H : ℕ) (Q : ℝ) (d : ℕ) : Prop where
  pass : Pass H Q d
  lo : Q < (H : ℝ)/d
  hi : (H : ℝ)/d ≤ 2*Q

/-- For instance, the three combinatorial fields of f326 imply the exact `Pass`.
The cube-cut and initial flag are the genuine physical ones. -/
theorem pass_of_moduli {H d : ℕ} {Q cut : ℝ} (hmem : d ∈ moduli (cubeCut H) (core H) 1 false)
    (ho : Odd d.primeFactorsList.length) (hcut : Q^(2/5 : ℝ) ≤ cut)
    (hrough : ∀ p ∈ d.primeFactorsList, cut < p) : Pass H Q d :=
  Marks3.Parent.of_moduli (primeSegment_primesDescending _) hmem ho
    (fun p hp => hcut.trans_lt (hrough p hp))

/-- A box with `X=H/(2Q)` has the needed half-open band when `X ≤ d < 2X`.
In particular equality `H/d=2Q` is retained. -/
theorem AtScale.of_parent_range {H d : ℕ} {Q : ℝ} (hQ : 0 < Q) (pass : Pass H Q d)
    (hmin : (H : ℝ)/(2*Q) ≤ d) (hmax : (d : ℝ) < (H : ℝ)/Q) : AtScale H Q d := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr
    (Label3.parent_squarefree (primeSegment_primesDescending _) pass).ne_zero.bot_lt
  exact ⟨pass, (lt_div_iff₀ hd).mpr (by simpa [mul_comm] using (lt_div_iff₀ hQ).mp hmax),
    (div_le_iff₀ hd).mpr (by simpa [mul_comm (2*Q)] using (div_le_iff₀ (mul_pos two_pos hQ)).mp hmin)⟩

/-- Fixed across dyads: the majorant used in the external first-stop summation. -/
abbrev credit (H : ℕ) (a : ℤ) : ℕ → ℝ := siteCount (Marks3.credited a H (core H))

theorem AtScale.annular_le {a : ℤ} {H d : ℕ} {Q : ℝ} (h : AtScale H Q d) (hQ : 0 < Q) :
    (Marks3.annular a H Q d).card ≤ (Marks3.credited a H (core H) d).card :=
  card_le_card (Marks3.annular_subset (primeSegment_primesDescending _) hQ h.pass h.hi)

/-- Works for *every* extracted marked collection, and for a different `σ` than
the signed physical coordinate. Only a comparison for the contributing parents
is needed; the hypotheses are not lower bounds on all the clean leaves. -/
theorem row_of_marked {σ : Type*} {sites : ℕ → Finset σ} {a : ℤ} {H : ℕ}
    {Q c : ℝ} {s : Finset ℕ} (hQ : 0 < Q) (onScale : ∀ d ∈ s, AtScale H Q d)
    (weight : c*Real.log Q / (Real.log H)^2 ≤ mass s)
    (level : ∀ d ∈ s, c*Q/Real.log Q ≤ siteCount sites d)
    (physical : ∀ d ∈ s, (sites d).card ≤ (Marks3.annular a H Q d).card) :
    Dyads3.Row c H Q s (siteCount sites) (credit H a) :=
  ⟨fun d hd => ⟨(onScale d hd).lo,(onScale d hd).hi⟩, weight, Or.inl level,
    fun d hd => Nat.cast_le.mpr ((physical d hd).trans ((onScale d hd).annular_le hQ))⟩

/-- Per-parent injections of arbitrary site indexes are sufficient. An injection
on the union of the site sets (or disjointness across parents) is not required. -/
theorem card_le_of_site_map {σ : Type*} {s : Finset σ} {t : Finset ℤ} (f : σ → ℤ)
    (map : Set.MapsTo f (s : Set σ) (t : Set ℤ)) (inj : Set.InjOn f (s : Set σ)) :
    s.card ≤ t.card := card_le_card_of_injOn f map inj

section Families
variable {ι σ : Type*} [DecidableEq ι] {P G : ι → Type*}
  {b : (i : ι) → Box (P i) (G i)} {I J : Finset ι} {K : Rates}
  {U δ W c μ δ₀ Q : ℝ} {sites : ℕ → Finset σ} {a : ℤ} {H : ℕ}

/-- A property on actual clean leaves of the dependent f293 boxes. -/
abbrev OnLeaves (b : (i : ι) → Box (P i) (G i)) (J : Finset ι) (T : ℕ → Prop) : Prop :=
  ∀ i ∈ J, ∀ p ∈ (b i).ps, ∀ g ∈ (b i).gs, T ((b i).parent p g)

/-- Generic finite client, with exactly f293's off/fit certificates, clean caps,
dirty bound and pre-deletion mass floor `W`. `Extra` can retain further information
from the producer. The two scalar payments merely convert f293's units (`W,U`)
to the units of `Dyads3.Row`; no mass or positive count on an extracted set is
presupposed. `physical` need only identify the measured sites on passing clean leaves. -/
theorem extract_row (D : Clean b J K U (siteCount sites)) (hU : 0 < U)
    (apart : Apart b I) (sub : J ⊆ I) (cap : ∀ i ∈ J, (b i).Capped K U (siteCount sites))
    (hδ : δ ≤ 1) (dirty : mass (parents b (I \ J)) ≤ δ * mass (parents b I))
    (before : W ≤ mass (parents b I)) (Extra : ℕ → Prop)
    (pass : OnLeaves b J (fun d => AtScale H Q d ∧ Extra d))
    (hQ : 0 < Q) (payM : c*Real.log Q/(Real.log H)^2 ≤ (K.share*(1-δ))*W)
    (payN : c*Q/Real.log Q ≤ K.level*U)
    (physical : ∀ d ∈ parents b J, Pass H Q d → (sites d).card ≤ (Marks3.annular a H Q d).card) :
    ∃ good : Finset ℕ, good ⊆ parents b J ∧
      (∀ d ∈ good, Pass H Q d ∧ Extra d ∧ K.level*U ≤ siteCount sites d) ∧
      (K.share*(1-δ))*W ≤ mass good ∧ Dyads3.Row c H Q good (siteCount sites) (credit H a) := by
  obtain ⟨s,hs,points,hw⟩ := D.extract_sites hU apart sub cap hδ dirty before (fun d => AtScale H Q d ∧ Extra d) pass
  refine ⟨s,hs,fun d hd => ⟨(points d hd).1.1.pass,(points d hd).1.2,(points d hd).2⟩,hw,?_⟩
  exact row_of_marked hQ (fun d hd => (points d hd).1.1) (payM.trans hw)
    (fun d hd => payN.trans (points d hd).2)
    (fun d hd => physical d (hs hd) (points d hd).1.1.pass)

/-- A uniform common rate for the mass and the pointwise marks. -/
def rowRate (K : Rates) (μ δ₀ : ℝ) : ℝ := min K.level ((K.share*(1-δ₀))*μ)

theorem rowRate_pos (hμ : 0 < μ) (hδ₀ : δ₀ < 1) : 0 < rowRate K μ δ₀ :=
  lt_min K.level_pos (mul_pos (mul_pos K.share_pos (sub_pos.mpr hδ₀)) hμ)

theorem rowRate_count (hQ : 1 < Q) : rowRate K μ δ₀ * Q/Real.log Q ≤ K.level*(Q/Real.log Q) := by
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left ..) (zero_lt_one.trans hQ).le)
    (Real.log_pos hQ).le

/-- A dependent finite family in the standard units. All geometric and column
certificates and the pointwise upper cap are required only on `J`. In particular
the per-parent lower on the output is *not* an input. -/
structure ScaledFamily (b : (i : ι) → Box (P i) (G i)) (I J : Finset ι) (K : Rates)
    (H : ℕ) (Q μ δ : ℝ) (sites : ℕ → Finset σ) where
  clean : Clean b J K (Q/Real.log Q) (siteCount sites)
  apart : Apart b I
  sub : J ⊆ I
  cap : ∀ i ∈ J, (b i).Capped K (Q/Real.log Q) (siteCount sites)
  dirty : mass (parents b (I \ J)) ≤ δ * mass (parents b I)
  before : μ*Real.log Q/(Real.log H)^2 ≤ mass (parents b I)
  leaves : OnLeaves b J (AtScale H Q)

/-- Actual normalized extraction, preserving f293's *unweakened* share and level. -/
theorem ScaledFamily.extract (B : ScaledFamily b I J K H Q μ δ sites) (hQ : 1 < Q)
    (hμ : 0 < μ) (hδ : δ ≤ δ₀) (hδ₀ : δ₀ < 1)
    (physical : ∀ d ∈ parents b J, Pass H Q d → (sites d).card ≤ (Marks3.annular a H Q d).card) :
    ∃ good : Finset ℕ, good ⊆ parents b J ∧
      (∀ d ∈ good, Pass H Q d ∧ K.level*(Q/Real.log Q) ≤ siteCount sites d) ∧
      (K.share*(1-δ))*(μ*Real.log Q/(Real.log H)^2) ≤ mass good ∧
      Dyads3.Row (rowRate K μ δ₀) H Q good (siteCount sites) (credit H a) := by
  have hq := zero_lt_one.trans hQ
  have hl := Real.log_pos hQ
  have cost : rowRate K μ δ₀ ≤ (K.share*(1-δ))*μ :=
    (min_le_right ..).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sub_le_sub_left hδ 1) K.share_pos.le) hμ.le)
  have cm : rowRate K μ δ₀ * Real.log Q/(Real.log H)^2 ≤
      (K.share*(1-δ))*(μ*Real.log Q/(Real.log H)^2) := calc
    _ ≤ ((K.share*(1-δ))*μ)*Real.log Q/(Real.log H)^2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right cost hl.le) (sq_nonneg _)
    _ = _ := by ring
  obtain ⟨s,hs,hp,hw,hr⟩ := extract_row B.clean (div_pos hq hl) B.apart B.sub B.cap
    (hδ.trans hδ₀.le) B.dirty B.before (fun _ => True)
    (fun i hi p hp g hg => ⟨B.leaves i hi p hp g hg,trivial⟩) hq cm (rowRate_count hQ) physical
  exact ⟨s,hs,fun d hd => ⟨(hp d hd).1,(hp d hd).2.2⟩,hw,hr⟩

/-- Generic family wrapper. Fix `K,μ,δ₀` just once. This supplies an actual row
at every application, with the very same rate even if `δ` varies by box family. -/
theorem ScaledFamily.row (B : ScaledFamily b I J K H Q μ δ sites) (hQ : 1 < Q)
    (hμ : 0 < μ) (hδ : δ ≤ δ₀) (hδ₀ : δ₀ < 1)
    (physical : ∀ d ∈ parents b J, Pass H Q d → (sites d).card ≤ (Marks3.annular a H Q d).card) :
    ∃ good : Finset ℕ, good ⊆ parents b J ∧ (∀ d ∈ good, Pass H Q d) ∧
      Dyads3.Row (rowRate K μ δ₀) H Q good (siteCount sites) (credit H a) := by
  obtain ⟨s,hs,hp,_,hr⟩ := B.extract hQ hμ hδ hδ₀ physical
  exact ⟨s,hs,fun d hd => (hp d hd).1,hr⟩

/-- Physical-coordinate special case. The `Row` counts the literal signed
annular sites, with no label-comparison premise and no restriction on `a`. -/
theorem ScaledFamily.physical_row (B : ScaledFamily b I J K H Q μ δ (Marks3.annular a H Q))
    (hQ : 1 < Q) (hμ : 0 < μ) (hδ : δ ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ good : Finset ℕ, good ⊆ parents b J ∧ (∀ d ∈ good, Pass H Q d) ∧
      Dyads3.Row (rowRate K μ δ₀) H Q good (siteCount (Marks3.annular a H Q)) (credit H a) :=
  B.row hQ hμ hδ hδ₀ (fun _ _ _ => le_rfl)

/-- Put the output in signed coordinates even when the input columns and caps
count *different* site indexes. No new cap on `annular` is needed. Retains the
pointwise, not merely mean, annular mark for the external annular consumer. -/
theorem ScaledFamily.annular_row (B : ScaledFamily b I J K H Q μ δ sites) (hQ : 1 < Q)
    (hμ : 0 < μ) (hδ : δ ≤ δ₀) (hδ₀ : δ₀ < 1)
    (physical : ∀ d ∈ parents b J, Pass H Q d → (sites d).card ≤ (Marks3.annular a H Q d).card) :
    ∃ good : Finset ℕ, good ⊆ parents b J ∧ (∀ d ∈ good, Pass H Q d ∧
      rowRate K μ δ₀ * Q/Real.log Q ≤ ((Marks3.annular a H Q d).card : ℝ)) ∧
      Dyads3.Row (rowRate K μ δ₀) H Q good (siteCount (Marks3.annular a H Q)) (credit H a) := by
  obtain ⟨s,hs,hp,_,hr⟩ := B.extract hQ hμ hδ hδ₀ physical
  have pts (d : ℕ) (hd : d ∈ s) := (rowRate_count (μ := μ) (δ₀ := δ₀) hQ).trans
    (((hp d hd).2).trans (Nat.cast_le.mpr (physical d (hs hd) (hp d hd).1)))
  refine ⟨s,hs,fun d hd => ⟨(hp d hd).1,pts d hd⟩,?_⟩
  exact row_of_marked (zero_lt_one.trans hQ) (fun d hd => ⟨(hp d hd).1,(hr.band d hd).1,(hr.band d hd).2⟩)
    hr.mass pts (fun _ _ => le_rfl)

/-- Natural offsets (`u=0` or `u=1`, or any natural `u`): the entire change
of coordinates and squarefree-parent argument are discharged here. -/
theorem ScaledFamily.residue_row {u : ℕ} {r : ℕ → ℕ}
    (B : ScaledFamily b I J K H Q μ δ (Label3.residueAnnularAt u H Q r))
    (hQ : 1 < Q) (hμ : 0 < μ) (hδ : δ ≤ δ₀) (hδ₀ : δ₀ < 1) (hr : Label3.Coherent u a r) :
    ∃ good : Finset ℕ, good ⊆ parents b J ∧ (∀ d ∈ good, Pass H Q d) ∧
      Dyads3.Row (rowRate K μ δ₀) H Q good (siteCount (Label3.residueAnnularAt u H Q r)) (credit H a) :=
  B.row hQ hμ hδ hδ₀ (fun _ _ hp => (Label3.card_residueAnnularAt_parent
    (primeSegment_primesDescending _) hp hr).le)

/-- Natural `n ≡ rd d [MOD d]` with an arbitrary compatible (not necessarily
reduced) parent representative per parent. The double-filter expression is
definitionally the f375 physical `markedSites` on its `inner Q, marks Q`. -/
theorem ScaledFamily.lane_row {u : ℕ} {r rd : ℕ → ℕ}
    (B : ScaledFamily b I J K H Q μ δ (fun d => Label3.laneAnnularAt u H Q (rd d) r d))
    (hQ : 1 < Q) (hμ : 0 < μ) (hδ : δ ≤ δ₀) (hδ₀ : δ₀ < 1) (hr : Label3.Coherent u a r)
    (fit : ∀ d ∈ parents b J, ∀ p : ℕ, p.Prime → p ∣ d → rd d ≡ r p [MOD p]) :
    ∃ good : Finset ℕ, good ⊆ parents b J ∧ (∀ d ∈ good, Pass H Q d) ∧
      Dyads3.Row (rowRate K μ δ₀) H Q good
        (siteCount (fun d => Label3.laneAnnularAt u H Q (rd d) r d)) (credit H a) := by
  apply B.row hQ hμ hδ hδ₀
  intro d hd hp
  rw [Label3.laneAnnularAt_eq (Label3.parent_squarefree (primeSegment_primesDescending _) hp) (fit d hd)]
  exact (Label3.card_residueAnnularAt_parent (primeSegment_primesDescending _) hp hr).le

end Families
end
end Erdos970.BoxRows3
