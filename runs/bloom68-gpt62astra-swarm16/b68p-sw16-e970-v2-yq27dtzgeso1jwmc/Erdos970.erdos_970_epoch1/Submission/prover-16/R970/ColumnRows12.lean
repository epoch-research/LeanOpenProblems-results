import Submission.R970.ColumnPayoff12
import Submission.R970.BoxRows3
import Submission.R970.ZModLaneUse3

/-! # Produce credited rows from the f326 family and its two-branch clean payoff

The only analytic input in `rootSupply_of_columnPayoff` is `ColumnPayoff`.
The positivity/uniformity of the phase-blind family coefficient, membership
in the passing recursion, and the ownership of every natural product come
from the genuine producer. The extraction and signed transfer use p3/f293.
-/
namespace Erdos970.Joint12
open Filter Finset Real MarkedBox12 Slab12 F185 BoxRows3
noncomputable section

/-- Definitionally the same finite natural products for *any* collection of tags. -/
theorem parents_eq (B : Config) (J : Finset Tag) :
    Family.parents (box B) J = J.biUnion B.parents := rfl

theorem family_eq (B : Config) (S : Finset (List ℕ)) :
    Family.parents (box B) (B.tags S) = B.family S := rfl

theorem tagged_inj {B : Config} {S : Finset (List ℕ)} {w W : ℝ}
    (c : B.Certified S w W) :
    Set.InjOn (Family.productOf (box B)) ↑(Family.taggedLeaves (box B) (B.tags S)) :=
  (Family.tagged_injOn_iff _ _).2 ⟨fun _ hT _ hU hne => c.apart _ hT _ hU hne, c.inj⟩

theorem leaf_mem {B : Config} {S : Finset (List ℕ)} {T : Tag} (hT : T ∈ B.tags S)
    {P : ℕ} (hP : P ∈ B.terms T) {u : List ℕ} (hu : u ∈ grid B.η T.axes) :
    T.parent P u ∈ B.family S :=
  mem_biUnion.mpr ⟨T, hT, B.mem_parents.mpr ⟨P,hP,u,hu,rfl⟩⟩

/-- Exactly the p3 Parent (including the square-root endpoint) and the correct
half-open orientation. Comes from `actual`, NOT an input on retained leaves. -/
theorem atScale_of_actual {s H : ℕ} {Cg Q : ℝ} {B : Config} {d : ℕ}
    (dim : Dims B s H Cg Q) (hQ : 1 ≤ Q) (act : B.Actual (Q^(0.8 : ℝ)) d) :
    AtScale H Q d := by
  obtain ⟨lo,hi⟩ := dim.dyad_div act
  refine ⟨pass_of_moduli ?_ act.odd (Real.rpow_le_rpow_of_exponent_le hQ (by norm_num)) act.rough, lo, hi⟩
  simpa only [core, dim.level] using act.recursive

theorem sites_eq (a : ℤ) (H : ℕ) (Q : ℝ) (d : ℕ) : sites a H Q d =
    Label3.laneAnnularAt 0 H Q (shift (-a) d) (shift (-a)) d := rfl

/-- The offset-to-signed bijection is used at the very same genuine parent. -/
theorem sites_card_eq {H d : ℕ} (a : ℤ) (Q : ℝ) (hp : Pass H Q d) :
    (sites a H Q d).card = (Marks3.annular a H Q d).card :=
  Label3.card_zmod_lane_zero a Q (Rosser.primeSegment_primesDescending _) hp

/-- The p3 scaled family needs no geometry, orbit, or support estimates from
the column prover. There is no certificate or cap on a discarded box. -/
def scaledFamily {K : Rates} {s H : ℕ} {Cg Q μ : ℝ} {B : Config} {S : Finset (List ℕ)}
    {J : Finset Tag} {a : ℤ} (dim : Dims B s H Cg Q) (hQ : 1 ≤ Q)
    (c : B.Certified S (Q^(0.8 : ℝ)) (μ*log Q/(log H)^2)) (sub : J ⊆ B.tags S)
    (dirty : harmonic (((B.tags S) \ J).biUnion B.parents) ≤ (1/4 : ℝ)*harmonic (B.family S))
    (cols : ∀ T ∈ J, Nonempty ((box B T).Cert K (Q/log Q) (siteCount (sites a H Q))) ∧
      (box B T).Capped K (Q/log Q) (siteCount (sites a H Q))) :
    ScaledFamily (box B) (B.tags S) J K H Q μ (1/4) (sites a H Q) where
  clean := {
    X := fun _ => B.X
    win := fun T hT => ⟨B.hX, fun P hP u hu => by
      have act := c.actual _ (leaf_mem (sub hT) hP hu)
      exact ⟨by change B.X ≤ (T.parent P u : ℝ); linarith only [act.dyad.1,B.hX], act.dyad.2.le⟩⟩
    inj := fun T hT => c.inj T (sub hT)
    cols := fun T hT => Classical.choice (cols T hT).1 }
  apart := fun _ hT _ hU hne => c.apart _ hT _ hU hne
  sub := sub
  cap := fun T hT => (cols T hT).2
  dirty := dirty
  before := c.weight
  leaves := fun _ hT _ hP _ hu => atScale_of_actual dim hQ (c.actual _ (leaf_mem (sub hT) hP hu))

/-- On a single genuine dyad: each selected modulus *belongs to the original
natural family*, is a p3 Parent, and has the signed annular count. -/
theorem local_row {K : Rates} {s H : ℕ} {Cg Q μ : ℝ} {B : Config} {S : Finset (List ℕ)}
    {a : ℤ} (dim : Dims B s H Cg Q) (hQ : 1 < Q) (hμ : 0 < μ)
    (c : B.Certified S (Q^(0.8 : ℝ)) (μ*log Q/(log H)^2)) (pay : OnFamily K H Q a B S) :
    ∃ good ⊆ B.family S, (∀ d ∈ good, Pass H Q d ∧ rowRate K μ (1/4)*Q/log Q ≤
        ((Marks3.annular a H Q d).card : ℝ)) ∧
      Dyads3.Row (rowRate K μ (1/4)) H Q good (siteCount (Marks3.annular a H Q)) (credit H a) := by
  obtain ⟨J, sub, dirty, cols⟩ := pay
  let f := scaledFamily dim hQ.le c sub dirty cols
  obtain ⟨good, gsub, pts, row⟩ := f.annular_row hQ hμ le_rfl (by norm_num)
    (fun _ _ hp => (sites_card_eq a Q hp).le)
  refine ⟨good, fun d hd => ?_, pts, row⟩
  obtain ⟨T,hT,P,hP,u,hu,rfl⟩ := (Family.mem_parents (box B)).mp (gsub hd)
  exact leaf_mem (sub hT) hP hu

/-- Local dyadic supply preserving *both* forms of p3's interface. The positive
rate is fixed before the cofinal choice of `A` and the large-`H` quantifier
precedes both the signed start and the dyadic index. -/
def RootSupply : Prop :=
  ∃ c > (0 : ℝ), ∃ᶠ A : ℝ in atTop, ∀ᶠ H : ℕ in atTop, ∀ (a : ℤ) (j : ℕ),
    (log H)^A ≤ Dyads3.dyad j → Dyads3.dyad j ≤ (log H)^(2*A) →
    ∃ good : Finset ℕ, (∀ d ∈ good, Pass H (Dyads3.dyad j) d ∧ c*Dyads3.dyad j/log (Dyads3.dyad j) ≤
        ((Marks3.annular a H (Dyads3.dyad j) d).card : ℝ)) ∧
      Dyads3.Row c H (Dyads3.dyad j) good (siteCount (Marks3.annular a H (Dyads3.dyad j))) (credit H a)

theorem rootSupply_of_columnPayoff (pay : ColumnPayoff) : RootSupply := by
  obtain ⟨K,many⟩ := pay
  refine ⟨rowRate K familyCoeff (1/4), rowRate_pos familyCoeff_pos (by norm_num), ?_⟩
  apply (many.and_eventually (eventually_ge_atTop (1:ℝ))).mono
  rintro A ⟨⟨s, hs, Cg, hg, paid⟩, hA⟩
  have supply := (Classical.choose_spec familySupplyFor).2 hs hg hA
  filter_upwards [supply, eventually_dyadScale s hg hA, paid] with H run scale signed a j lo hi
  let Q := Dyads3.dyad j
  obtain ⟨hpos, hlog, _, B, dim, _⟩ := scale.2 Q lo hi
  have src : HasWords B H Q := run Q lo hi B dim
  have hQ := (Real.log_pos_iff hpos.le).mp hlog
  obtain ⟨good,_,pts,row⟩ := local_row dim hQ familyCoeff_pos src.choose_spec (signed j lo hi B dim src a)
  exact ⟨good,pts,row⟩

end
end Erdos970.Joint12
