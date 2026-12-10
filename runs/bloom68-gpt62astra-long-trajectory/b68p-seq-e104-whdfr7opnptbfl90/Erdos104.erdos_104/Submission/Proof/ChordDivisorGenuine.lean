import Submission.Proof.ChordDivisorReal

/-! # Genuine real chord without a stability assumption on the constants

If a physical unit center is already known (not necessarily in the constants),
every complexified center of the same distinct pin pair is real: it is either
the given one or its reflection. No conjugation is applied to `k` as a field. -/
namespace Audit104.ChordDivisor
noncomputable section
open IntermediateField
open scoped ComplexConjugate

/-- The two-center calculation after translating a *known* center to zero. -/
theorem centers_from_zero {F : Type*} [Field F] {s r t w h l : F} (hst : s ≠ t)
    (a : s*r = 1) (b : t*w = 1) (a' : (s-h)*(r-l) = 1) (b' : (t-h)*(w-l) = 1) :
    (h = 0 ∧ l = 0) ∨ (h = s+t ∧ l = r+w) := by
  have e : s*l+r*h = h*l := by linear_combination a-a'
  have e' : t*l+w*h = h*l := by linear_combination b-b'
  have sub : (s-t)*(s*t*l-h) = 0 := by linear_combination s*t*(e-e') + s*h*b - t*h*a
  have he := sub_eq_zero.mp ((mul_eq_zero.mp sub).resolve_left (sub_ne_zero.mpr hst))
  have alt : l*(h-(s+t)) = 0 := by linear_combination -e - r*he + t*l*a
  rcases mul_eq_zero.mp alt with hl | hh
  · exact Or.inl ⟨by simpa [hl] using he.symm,hl⟩
  · have hh' := sub_eq_zero.mp hh
    refine Or.inr ⟨hh',?_⟩
    apply mul_left_cancel₀ (mul_ne_zero (left_ne_zero_of_mul_eq_one a) (left_ne_zero_of_mul_eq_one b))
    linear_combination he + hh' - t*a - s*b

/-- Alternative reality test, with no field of definition at all: a translated
unit graph with three distinct actual real plane points has conjugate center
coordinates. In particular a real arc cannot be an isolated-real-locus branch. -/
theorem conjugate_center_of_three {h l p q z : ℂ} (hpq : p ≠ q) (hpz : p ≠ z) (hqz : q ≠ z)
    (hp : (p-h)*(conj p-l) = 1) (hq : (q-h)*(conj q-l) = 1) (hz : (z-h)*(conj z-l) = 1) :
    l = conj h := by
  have eqn (u : ℂ) (hu : (u-h)*(conj u-l) = 1) :
      (l-conj h)*(u-h)*(u-conj l)+(h-conj l) = 0 := by
    have h' : (u-conj l)*(conj u-conj h) = 1 := by
      simpa only [map_mul,map_sub,map_one,RCLike.conj_conj,mul_comm] using congrArg (starRingEnd ℂ) hu
    linear_combination (u-h)*h' - (u-conj l)*hu
  by_contra hn
  have lin (v : ℂ) (hv : (v-h)*(conj v-l) = 1) (hne : p ≠ v) : p+v-h-conj l = 0 := by
    have e : ((l-conj h)*(p-v))*(p+v-h-conj l) = 0 := by linear_combination eqn p hp - eqn v hv
    exact (mul_eq_zero.mp e).resolve_left (mul_ne_zero (sub_ne_zero.mpr hn) (sub_ne_zero.mpr hne))
  exact hqz (by linear_combination lin q hq hpq - lin z hz hpz)

private theorem unit_norm (p h : ℂ) : ‖p-h‖ = 1 ↔ (p-h)*(conj p-conj h) = 1 := by
  rw [← map_sub,Complex.mul_conj,show (1:ℂ) = ((1:ℝ):ℂ) from rfl,Complex.ofReal_inj,Complex.normSq_eq_norm_sq]
  constructor
  · intro e; rw [e,one_pow]
  · intro e; nlinarith [norm_nonneg (p-h)]

/-- Independence of the clocks also separates the actual first coordinates.
This does not require the two image curves to be different. -/
theorem generic_ne {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed k] [CharZero k]
    {A B : IntermediateField k Ω} [IsAlgClosed A] (ind : Separate A B) {s : A} {t : B}
    (hs : Transcendental k s) (ht : Parameter k t) : (s : Ω) ≠ t := by
  obtain ⟨b,hb⟩ := exists_sheet ht hs
  obtain ⟨S⟩ := chart A B ht ind (AlgHom.id k A) b
  intro h
  have hz : right A B t-left A B s = 0 := sub_eq_zero.mpr (Subtype.ext h.symm)
  have he := S.uniformizer_image (s := s) hb.symm
  rw [hz,map_zero] at he
  simpa using congrArg (fun z ↦ z.coeff 1) he

/-- For actual pins of a unit circle the nonsquare-unless-unit conclusion
does not require even that `k` be conjugation stable. All four isotropic
coordinates are now assumed nonconstant, since there is no real form on `k`.
The output center, unlike the input physical center, is over the constants
in *both* isotropic coordinates. -/
theorem complex_genuine_of_square (k : Subfield ℂ) [IsAlgClosed k]
    {x y : ℂ} (hx : Transcendental k x) (hy : Transcendental k⟮x⟯ y)
    {s r : curveField k x} {t w : curveField k y}
    (er : (r : ℂ) = conj (s : ℂ)) (ew : (w : ℂ) = conj (t : ℂ))
    (hs : Transcendental k s) (hr : Transcendental k r) (ht : Transcendental k t) (hw : Transcendental k w)
    (genuine : ∃ o : ℂ, ‖(s : ℂ)-o‖ = 1 ∧ ‖(t : ℂ)-o‖ = 1) (sq : IsSquare (chord s r t w)) :
    ∃ h : k, conj (h : ℂ) ∈ k ∧ ‖(s : ℂ)-h‖ = 1 ∧ ‖(t : ℂ)-h‖ = 1 := by
  have := curveField_closed (k := k) x
  have hst := generic_ne (separate_closures hy) hs ((clock_parameter (hy.of_tower_top k)).change ht)
  obtain ⟨h,l,ha,hb⟩ := (closures_iff hx hy hs hr ht hw).mp sq
  have ea : ((s : ℂ)-h)*(conj (s : ℂ)-l) = 1 := by rw [← er]; exact congrArg Subtype.val ha
  have eb : ((t : ℂ)-h)*(conj (t : ℂ)-l) = 1 := by rw [← ew]; exact congrArg Subtype.val hb
  obtain ⟨o,hso,hto⟩ := genuine
  have alt := centers_from_zero (s := (s : ℂ)-o) (t := (t : ℂ)-o) (h := (h : ℂ)-o) (l := (l : ℂ)-conj o)
    (by simpa using hst) ((unit_norm _ _).mp hso) ((unit_norm _ _).mp hto)
    (by simpa only [sub_sub_sub_cancel_right] using ea) (by simpa only [sub_sub_sub_cancel_right] using eb)
  have hl : (l : ℂ) = conj (h : ℂ) := by
    rcases alt with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · rw [sub_eq_zero.mp h1]; exact sub_eq_zero.mp h2
    · have e := congrArg (starRingEnd ℂ) h1
      simp only [map_sub,map_add] at e
      linear_combination h2 - e
  exact ⟨h,hl ▸ l.2,(unit_norm _ _).mpr (hl ▸ ea),(unit_norm _ _).mpr (hl ▸ eb)⟩

end
end Audit104.ChordDivisor
