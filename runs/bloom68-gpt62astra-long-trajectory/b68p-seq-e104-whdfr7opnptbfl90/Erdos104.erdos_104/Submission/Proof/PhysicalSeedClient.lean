import Submission.Proof.PhysicalSeedFront

/-! Consequences on the very same model: a first jet in ordinary numerical
table format on any survivor sublist, a cheap divisor for the literal field
seeds, and generation over ℂ alone. -/
namespace Audit104.PhysicalSeed
noncomputable section
open Finset HeightCalibrate Physical Reading MatchedSlice Nonstationary MvPolynomial
open scoped Classical ComplexConjugate Audit104.MatchedSlice Audit104.JetDeform Audit104.SliceLine

private theorem radial_rate (D : Derivation ℚ ℝ ℝ) (z w : ℂ) : D (dist z w ^ 2) =
    2*((complexVelocity D z-complexVelocity D w)*conj (z-w)).re := by
  simpa only [PairRoots.coords.symm.dist_map,PairRoots.coords.apply_symm_apply] using
    complex_rate D (PairRoots.coords.symm z) (PairRoots.coords.symm w)

/-- Reuse the derivation at the new positions, not velocities transformed
by a stationary translation/rotation. -/
def numericalJet (D : Derivation ℚ ℝ ℝ) (T : MesoPack.Table)
    (moving : ∀ x ∈ T.sites, ∀ y ∈ T.sites, x ≠ y → D (dist x y^2) ≠ 0) : StaticPayoff.Jet T where
  siteVel := complexVelocity D
  pinVel := complexVelocity D
  radial x hx y hy ne eq := moving x hx y hy ne (by rw [radial_rate,eq,mul_zero])
  tangent e he i := by
    have hz := radial_rate D (T.w e i) e
    rw [dist_comm,T.incident _ he i,one_pow,D.map_one_eq_zero] at hz
    exact (mul_eq_zero.mp hz.symm).resolve_left two_ne_zero

variable {scale : ℝ} {W : Located scale} {B r : ℕ} {P : Parent W.slots B} {o : W.table.sites}
variable {δ : Derivation ℚ ℂ ℂ} (Z : Result W P o r δ)
namespace Result
abbrev G := Z.coords.reading Z.model

theorem site_pos {e : W.table.sites} (he : e ∈ remaining P) : Z.G.center e = pose W.slots o e := by
  rw [show Z.G.center e = _ from Z.model.center_eq Z.coords.chart e,placedSite,if_pos he]

theorem pin_pos {p : ℂ} (hp : p ∈ used W.slots.slots (remaining P)) : Z.G.pos p = pose W.slots o p := by
  rw [show Z.G.pos p = _ from Z.model.pos_eq Z.coords.chart p,placedPin,if_pos hp]

/-- Applies also to `calibration.keep`, without changing either the physical
velocities or the first-jet walls. -/
def ordinaryJet {V : Finset W.table.sites} (sub : V ⊆ remaining P) :
    StaticPayoff.Jet (((Z.coords.good Z.model).mono sub).ordinary) := by
  apply numericalJet W.jet.D
  intro x hx y hy ne
  obtain ⟨e,he,rfl⟩ := mem_image.mp (show x ∈ V.image Z.G.center from hx)
  obtain ⟨f,hf,rfl⟩ := mem_image.mp (show y ∈ V.image Z.G.center from hy)
  rw [Z.site_pos (sub he),Z.site_pos (sub hf),(pose W.slots o).dist_eq]
  exact W.detected e.property f.property (fun eq => ne (congrArg Z.G.center (Subtype.ext eq)))

/-- Both split projections of the calibrated table specialize to the same
physical jet as the global derivation. All unit incidences between survivor
labels are reflected as well as preserved. -/
theorem unit_iff {p : ℂ} {e : W.table.sites} (hp : p ∈ used W.slots.slots (remaining P)) (he : e ∈ remaining P) :
    HeightCalibrate.D (Z.G.pin p) (Z.G.site e) = 1 ↔ dist p (e:ℂ) = 1 := by
  refine ⟨?_,fun h => Z.model.bar Z.coords.chart ⟨hp,he,h⟩⟩
  intro eq
  have h := (Z.model.distance_jet (Z.coords.chart.pin_fits p) (Z.coords.chart.site_fits e)).1
  change Z.model.mark.Matches (HeightCalibrate.D (Z.G.pin p) (Z.G.site e)) _ at h
  rw [eq] at h; have a := h.unique Z.model.mark.one_matches
  rw [Full.split_dist,placedPin,if_pos hp,placedSite,if_pos he,(pose W.slots o).dist_eq] at a
  exact (pow_eq_one_iff_of_nonneg dist_nonneg (n := 2) two_ne_zero).mp (Complex.ofReal_injective a)

theorem seed_divisor : ((SeedSeparator.seedDiv ℂ Z.model.seed).degree : ℝ) ≤
    arity Z.seeds * (heightCost B * Z.calibration.J) := by
  apply (Nat.cast_le (α := ℝ)).mpr (SeedSeparator.degree_seedDiv_le Z.model.seed) |>.trans
  push_cast; simpa using sum_le_sum (s := univ) (fun j _ => Z.coords.cheap_seeds Z.model Z.calibration j)

/-- The component is generated over ℂ by the expensive-table's *original*
surviving seeds. It is not necessary that these pins lie in `keep`. -/
theorem generate (small : (lost P).card ≤ exceptionCap B W.table.pins.card)
    (extD : ∀ z, δ z = complexVelocity W.jet.D z) : IntermediateField.adjoin ℂ (Set.range Z.model.seed) = ⊤ := by
  obtain ⟨e,he,f,hf,ne⟩ := one_lt_card.mp (two_sites P small)
  let s := Programs.tuple (S := Z.seeds) (A := W.slots) (o := o)
  by_contra notTop
  have all (a : Fraction (arity Z.seeds) Gaussian) (ha : a.regular s) : δ (a.atSeed s) = 0 := by
    by_contra no; exact notTop (Z.model.generate_of_motion a ha no)
  have hp := Z.coords.chart.site_fits e; have hq := Z.coords.chart.site_fits f
  have z := all _ hp.xden; have w := all _ hp.yden; have z' := all _ hq.xden; have w' := all _ hq.yden
  rw [hp.xval] at z; rw [hp.yval] at w; rw [hq.xval] at z'; rw [hq.yval] at w'
  let a := placedSite W.slots (remaining P) o e; let b := placedSite W.slots (remaining P) o f
  have kill : δ ((a-b)*(conj a-conj b)) = 0 := by simp only [δ.leibniz,map_sub,z,w,z',w',sub_zero,smul_zero,add_zero,a,b]
  rw [Full.split_dist] at kill
  change δ ((dist (placedSite _ _ _ e) (placedSite _ _ _ f)^2 : ℝ):ℂ) = 0 at kill
  rw [placedSite,placedSite,if_pos he,if_pos hf,(pose W.slots o).dist_eq,extD] at kill
  exact W.detected e.property f.property (fun h => ne (Subtype.ext h))
    (by simpa only [complexVelocity,Complex.ofReal_re,Complex.zero_re] using congrArg Complex.re kill)

end Result
end
end Audit104.PhysicalSeed
