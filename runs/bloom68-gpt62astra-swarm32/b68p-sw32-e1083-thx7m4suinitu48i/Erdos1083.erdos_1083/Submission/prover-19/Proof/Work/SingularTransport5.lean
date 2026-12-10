import Submission.Proof.Work.SignedCoords
import Submission.Proof.Work.SingularAtlas
import Submission.Proof.Work.PolarClaims5

/-! # From an abstract real quadratic space to the singular compressed atlas

The signed-coordinate isometry of `SignedCoords` needs no inner product on the source.
We split each definite block into an ℓ² product and move the radical to the first slot,
exactly the convention of `SingularCompressed`. The negative component of a *covector*
has a minus sign; a vector is transported by the linear equivalence itself.

* `coordinates Q ha hp hn`, `quadratic_coordinates`, `associated_coordinates`, `map_radical`:
  the coordinate model and its normalization, independent of all labels.
* `qLabel` and `bLabel`: the dual and vector arguments for coordinate membership tests.
  `redLabel` and `blueLabel` are their signed chart records.
* `exists_finite_atlas Q ha hp hn x y hx hq hy` gives `⟨F, hF⟩`. For each `i,j`, `hF i j`
  witnesses `x i (y j) = 0` exactly by annihilator/membership in one `F.plane` in `V`.
  `F.finrank_domain`, `F.finrank_plane`, `F.null_of_mem_plane` and `F.perp_plane` apply to
  the same choices. With positive radical rank use `exists_finite_atlas_of_radical_pos`
  even if the red family is empty.
-/

noncomputable section

namespace Erdos1083.SingularTransport5

open Module QuadraticMap ConeAxes SingularCompressed
open scoped RealInnerProductSpace

/-- Standard real Hilbert coordinates, including in dimension zero. -/
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

abbrev C (a : ℕ) := E (a - 1)
abbrev Tail (a d : ℕ) := E (d - a + 1)

theorem finrank_core (a : ℕ) : finrank ℝ (C a) = a - 1 := finrank_euclideanSpace_fin

theorem finrank_tail (a d : ℕ) : finrank ℝ (Tail a d) = d - a + 1 := finrank_euclideanSpace_fin

/-- First `a-1` coordinates and the remaining `d-a+1` coordinates, with ℓ² norms
both outside and inside. The tail is nontrivial even in the boundary case `d = a`. -/
def splitEuclidean {a d : ℕ} (ha : 2 ≤ a) (hd : a ≤ d) :
    E d ≃ₗᵢ[ℝ] BigSpace (C a) (Tail a d) :=
  let ix : Fin d ≃ Fin (a-1) ⊕ Fin (d-a+1) :=
    (finCongr (show d = (a-1) + (d-a+1) by omega)).trans finSumFinEquiv.symm
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ ix).trans (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ ↦ ℝ))

/-- The same map out of the ordinary (not ℓ²-normed) function coordinates of `SignedCoords`. -/
def splitBlock {a d : ℕ} (ha : 2 ≤ a) (hd : a ≤ d) :
    SignedCoords.Coord d ≃ₗ[ℝ] BigSpace (C a) (Tail a d) :=
  (WithLp.linearEquiv 2 ℝ _).symm.trans (splitEuclidean ha hd).toLinearEquiv

theorem norm_sq_splitBlock {a d : ℕ} (ha : 2 ≤ a) (hd : a ≤ d) (x : SignedCoords.Coord d) :
    ‖splitBlock ha hd x‖^2 = ∑ i, x i ^ 2 := by
  change ‖splitEuclidean ha hd (WithLp.toLp 2 x)‖^2 = _
  rw [LinearIsometryEquiv.norm_map, EuclideanSpace.real_norm_sq_eq]

theorem inner_splitBlock {a d : ℕ} (ha : 2 ≤ a) (hd : a ≤ d) (x y : SignedCoords.Coord d) :
    ⟪splitBlock ha hd x, splitBlock ha hd y⟫ = dotProduct x y := by
  change ⟪splitEuclidean ha hd (WithLp.toLp 2 x), splitEuclidean ha hd (WithLp.toLp 2 y)⟫ = _
  rw [LinearIsometryEquiv.inner_map_map, real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct]
  simp

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
variable (Q : QuadraticForm ℝ V)

abbrev K := SignedCoords.Coord (finrank ℝ Q.radical)
abbrev P (a : ℕ) := Tail a (sigPos Q)
abbrev N (a : ℕ) := Tail a (sigNeg Q)
abbrev PosBlock (a : ℕ) := BigSpace (C a) (P Q a)
abbrev NegBlock (a : ℕ) := BigSpace (C a) (N Q a)
abbrev Ambient (a : ℕ) := K Q × PosBlock Q a × NegBlock Q a

variable {a : ℕ} (ha : 2 ≤ a) (hp : a ≤ sigPos Q) (hn : a ≤ sigNeg Q)

omit [FiniteDimensional ℝ V] in
theorem finrank_K : finrank ℝ (K Q) = finrank ℝ Q.radical := finrank_fin_fun ℝ

include ha hp in
omit [FiniteDimensional ℝ V] in
theorem finrank_posBlock : finrank ℝ (PosBlock Q a) = sigPos Q := by
  rw [finrank_big, finrank_core, finrank_tail]
  omega

include ha hn in
omit [FiniteDimensional ℝ V] in
theorem finrank_negBlock : finrank ℝ (NegBlock Q a) = sigNeg Q := by
  rw [finrank_big, finrank_core, finrank_tail]
  omega

/-- An actual linear change of coordinates on all of `V`, including its radical. -/
def coordinates : V ≃ₗ[ℝ] Ambient Q a :=
  (SignedCoords.coordinates Q).toLinearEquiv.trans <|
    (LinearEquiv.prodAssoc ℝ _ _ _).symm.trans <| (LinearEquiv.prodComm ℝ _ _).trans <|
      (LinearEquiv.refl ℝ _).prodCongr ((splitBlock ha hp).prodCongr (splitBlock ha hn))

theorem coordinates_apply (v : V) : coordinates Q ha hp hn v =
    ((SignedCoords.coordinates Q v).2.2, splitBlock ha hp (SignedCoords.coordinates Q v).1,
      splitBlock ha hn (SignedCoords.coordinates Q v).2.1) := rfl

/-- No scalar factor: this is `Q` itself, not its doubled polar form. -/
theorem quadratic_coordinates (v : V) :
    Q v = ‖(coordinates Q ha hp hn v).2.1‖^2 - ‖(coordinates Q ha hp hn v).2.2‖^2 := by
  simp only [coordinates_apply, norm_sq_splitBlock, SignedCoords.apply_coordinates Q v]

theorem quadratic_coordinates_symm (z : Ambient Q a) :
    Q ((coordinates Q ha hp hn).symm z) = ‖z.2.1‖^2 - ‖z.2.2‖^2 := by
  rw [quadratic_coordinates Q ha hp hn, LinearEquiv.apply_symm_apply]

theorem associated_coordinates (v w : V) :
    associated Q v w = ⟪(coordinates Q ha hp hn v).2.1, (coordinates Q ha hp hn w).2.1⟫ -
      ⟪(coordinates Q ha hp hn v).2.2, (coordinates Q ha hp hn w).2.2⟫ := by
  simp only [coordinates_apply, inner_splitBlock, SignedCoords.associated_coordinates Q v w]

theorem null_iff (v : V) : Q v = 0 ↔ ‖(coordinates Q ha hp hn v).2.1‖ =
    ‖(coordinates Q ha hp hn v).2.2‖ := by
  rw [quadratic_coordinates Q ha hp hn, sub_eq_zero, sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]

theorem mem_radical_iff (v : V) : v ∈ Q.radical ↔
    (coordinates Q ha hp hn v).2.1 = 0 ∧ (coordinates Q ha hp hn v).2.2 = 0 := by
  simp only [coordinates_apply, LinearEquiv.map_eq_zero_iff, SignedCoords.mem_radical_iff_coordinates]

/-- Restrict `coordinates` to the actual radical, with inverse `k ↦ coordinates.symm (k,0,0)`. -/
def radicalEquiv : Q.radical ≃ₗ[ℝ] K Q where
  toLinearMap := ((LinearMap.fst ℝ _ _).comp (coordinates Q ha hp hn).toLinearMap).domRestrict Q.radical
  invFun k := ⟨(coordinates Q ha hp hn).symm (k, 0, 0), by rw [mem_radical_iff Q ha hp hn]; simp⟩
  left_inv v := by
    apply Subtype.ext
    apply (coordinates Q ha hp hn).injective
    obtain ⟨hu, hv⟩ := (mem_radical_iff Q ha hp hn v).mp v.property
    change coordinates Q ha hp hn ((coordinates Q ha hp hn).symm (_, 0, 0)) = _
    rw [LinearEquiv.apply_symm_apply]
    exact Prod.ext rfl (Prod.ext hu.symm hv.symm)
  right_inv k := congrArg Prod.fst ((coordinates Q ha hp hn).apply_symm_apply (k, 0, 0))

@[simp] theorem coordinates_radical (v : Q.radical) : coordinates Q ha hp hn v.val =
    (radicalEquiv Q ha hp hn v, 0, 0) := by
  obtain ⟨hu, hv⟩ := (mem_radical_iff Q ha hp hn v).mp v.property
  exact Prod.ext rfl (Prod.ext hu hv)

/-- As submodules, the image of the radical is exactly the first coordinate axis. -/
theorem map_radical : Q.radical.map (coordinates Q ha hp hn).toLinearMap =
    LinearMap.range (LinearMap.inl ℝ (K Q) (PosBlock Q a × NegBlock Q a)) := by
  ext z
  rw [Submodule.mem_map_equiv, mem_radical_iff Q ha hp hn, LinearEquiv.apply_symm_apply]
  constructor
  · rintro ⟨hu, hv⟩
    exact ⟨z.1, Prod.ext rfl (Prod.ext hu.symm hv.symm)⟩
  · rintro ⟨k, rfl⟩
    exact ⟨rfl, rfl⟩

/-- A nonzero restriction already forces strictly positive radical rank. -/
theorem radical_finrank_pos_of_restriction {x : Dual ℝ V} (hx : x.domRestrict Q.radical ≠ 0) :
    0 < finrank ℝ Q.radical := by
  obtain ⟨z, hz⟩ : ∃ z : Q.radical, x.domRestrict Q.radical z ≠ 0 := by
    simpa [Ne, LinearMap.ext_iff] using hx
  exact finrank_pos_iff.mpr (nontrivial_of_ne z 0 (ne_zero_of_map hz))

/-- The complete coordinate vector `b`, as used by the chart's blue membership test. -/
abbrev bLabel := coordinates Q ha hp hn

/-- Contravariant transport of the complete covector `q`; its evaluation needs no correction. -/
def qLabel : Dual ℝ V ≃ₗ[ℝ] Dual ℝ (Ambient Q a) := (coordinates Q ha hp hn).symm.dualMap

@[simp] theorem qLabel_bLabel (x : Dual ℝ V) (v : V) :
    qLabel Q ha hp hn x (bLabel Q ha hp hn v) = x v := by
  change x ((coordinates Q ha hp hn).symm (coordinates Q ha hp hn v)) = _
  rw [LinearEquiv.symm_apply_apply]

/-- Split an actual covector into the three signed inputs expected by the red chart. -/
def redLabel (x : Dual ℝ V) : Red (K Q) (PosBlock Q a) (NegBlock Q a) :=
  let q := qLabel Q ha hp hn x
  let q' := q.comp (LinearMap.inr ℝ _ _)
  ⟨q.comp (LinearMap.inl ℝ _ _), q'.comp (LinearMap.inl ℝ _ _), -q'.comp (LinearMap.inr ℝ _ _)⟩

@[simp] theorem redLabel_toDual (x : Dual ℝ V) : (redLabel Q ha hp hn x).toDual = qLabel Q ha hp hn x := by
  apply LinearMap.ext
  rintro ⟨k, u, v⟩
  let q := qLabel Q ha hp hn x
  change q (k,0,0) + q (0,u,0) - -q (0,0,v) = q (k,u,v)
  rw [sub_neg_eq_add, ← map_add, ← map_add]
  simp

/-- The radical component is the transported *restriction* of the input covector. -/
theorem redLabel_phi (x : Dual ℝ V) : (redLabel Q ha hp hn x).φ =
    (radicalEquiv Q ha hp hn).symm.dualMap (x.domRestrict Q.radical) := rfl

@[simp] theorem redLabel_phi_ne_zero_iff (x : Dual ℝ V) : (redLabel Q ha hp hn x).φ ≠ 0 ↔
    x.domRestrict Q.radical ≠ 0 := by rw [redLabel_phi]; exact not_congr (LinearEquiv.map_eq_zero_iff _)

omit [FiniteDimensional ℝ V] in
/-- Bridge to the radical-annihilator predicate in `PolarClaims5.Admissible`. -/
theorem restriction_ne_zero_iff (x : Dual ℝ V) : x.domRestrict Q.radical ≠ 0 ↔
    x ∉ Q.radical.dualAnnihilator := by
  apply not_congr
  rw [Submodule.mem_dualAnnihilator]
  exact ⟨fun h v hv ↦ LinearMap.congr_fun h ⟨v, hv⟩, fun h ↦ LinearMap.ext fun z ↦ h z z.property⟩

/-- Split the actual coordinate vector into the fields expected by the blue chart. -/
def blueLabel (v : V) : Blue (K Q) (PosBlock Q a) (NegBlock Q a) :=
  let b := bLabel Q ha hp hn v
  ⟨b.1, b.2.1, b.2.2⟩

@[simp] theorem blueLabel_triple (v : V) :
    ((blueLabel Q ha hp hn v).a, (blueLabel Q ha hp hn v).u, (blueLabel Q ha hp hn v).v) =
      bLabel Q ha hp hn v := rfl

theorem blueLabel_conditions {v : V} (hq : Q v = 0) (hr : v ∉ Q.radical) :
    (blueLabel Q ha hp hn v).u ≠ 0 ∧ ‖(blueLabel Q ha hp hn v).u‖ = ‖(blueLabel Q ha hp hn v).v‖ := by
  have huv := (null_iff Q ha hp hn v).mp hq
  refine ⟨fun hu ↦ hr ((mem_radical_iff Q ha hp hn v).mpr ⟨hu, norm_eq_zero.mp ?_⟩), huv⟩
  change (coordinates Q ha hp hn v).2.1 = 0 at hu
  simpa only [hu, norm_zero] using huv.symm

@[simp] theorem incident_labels_iff (x : Dual ℝ V) (v : V) :
    Incident (redLabel Q ha hp hn x) (blueLabel Q ha hp hn v) ↔ x v = 0 := by
  change (redLabel Q ha hp hn x).toDual (bLabel Q ha hp hn v) = 0 ↔ _
  rw [redLabel_toDual, qLabel_bLabel]

/-- Pull a coordinate subspace all the way back to `V`. -/
def pullSpace (S : Submodule ℝ (Ambient Q a)) : Submodule ℝ V := S.comap (coordinates Q ha hp hn).toLinearMap

theorem mem_pullSpace (S : Submodule ℝ (Ambient Q a)) (v : V) :
    v ∈ pullSpace Q ha hp hn S ↔ bLabel Q ha hp hn v ∈ S := Iff.rfl

theorem mem_pullSpace_ann (S : Submodule ℝ (Ambient Q a)) (x : Dual ℝ V) :
    x ∈ (pullSpace Q ha hp hn S).dualAnnihilator ↔ qLabel Q ha hp hn x ∈ S.dualAnnihilator := by
  rw [Submodule.mem_dualAnnihilator, Submodule.mem_dualAnnihilator]
  constructor
  · intro h z hz
    apply h ((coordinates Q ha hp hn).symm z)
    simpa only [mem_pullSpace, bLabel, LinearEquiv.apply_symm_apply] using hz
  · intro h v hv
    rw [← qLabel_bLabel Q ha hp hn x v]
    exact h _ hv

theorem finrank_pullSpace (S : Submodule ℝ (Ambient Q a)) :
    finrank ℝ (pullSpace Q ha hp hn S) = finrank ℝ S := by
  rw [pullSpace, Submodule.comap_equiv_eq_map_symm]
  exact ((coordinates Q ha hp hn).symm.submoduleMap S).finrank_eq.symm

theorem finrank_smallSpace (ha : 2 ≤ a) : finrank ℝ (SmallSpace (C a)) = a := by
  rw [finrank_small, finrank_core]
  omega

omit [FiniteDimensional ℝ V] in
/-- For point carriers the `PolarClaims5` flag is precisely scalar evaluation at zero. -/
theorem annihilates_span_iff (x : Dual ℝ V) (v : V) :
    PolarClaims5.Annihilates (ℝ ∙ x) (ℝ ∙ v) ↔ x v = 0 := by
  rw [PolarClaims5.Annihilates, Submodule.span_singleton_le_iff_mem, Submodule.mem_dualAnnihilator]
  exact ⟨fun h ↦ h v (Submodule.mem_span_singleton_self v),
    fun h _ hz ↦ ((Submodule.span_singleton_le_iff_mem v x.ker).mpr h) hz⟩

/-- Fix the same explicit pole for every label, even for a one-dimensional tail. -/
def pole (a d : ℕ) : UnitAxis (Tail a d) := ⟨PiLp.single 2 0 (1 : ℝ), by simp⟩

/-- The six simultaneous choices made by the finite atlas. The two pole axes are fixed by
`pole` and do not need to be supplied. The linear forms are normalized, in particular nonzero. -/
structure Frame (a : ℕ) where
  T : SmallSpace (C a) ≃ₗᵢ[ℝ] SmallSpace (C a)
  L : SmallSpace (C a) →ₗ[ℝ] K Q
  ν : Dual ℝ (SmallSpace (C a))
  lam : Dual ℝ (K Q)
  n₀ : SmallSpace (C a)
  β₀ : K Q
  normal_n : ν n₀ = 1
  normal_β : lam β₀ = 1

namespace Frame

variable {Q} (F : Frame Q a)

omit [FiniteDimensional ℝ V] in
theorem ν_ne_zero : F.ν ≠ 0 := fun h ↦ zero_ne_one (by simpa only [h, LinearMap.zero_apply] using F.normal_n)
omit [FiniteDimensional ℝ V] in
theorem lam_ne_zero : F.lam ≠ 0 := fun h ↦ zero_ne_one (by simpa only [h, LinearMap.zero_apply] using F.normal_β)

/-- The very same parameter space used by `SingularCompressed.atlas` (no extra coordinates). -/
abbrev Domain := Dom (pole a (sigPos Q)) (pole a (sigNeg Q)) F.ν F.lam

def chart (bits : Bool × Bool) (p : F.Domain) : Chart (K Q) (C a) (P Q a) (N Q a) :=
  atlas (pole a (sigPos Q)) (pole a (sigNeg Q)) F.ν F.lam F.n₀ F.β₀ bits p

/-- The subspace of the original `V` named by one parameter of one of the four charts. -/
def plane (ha : 2 ≤ a) (hp : a ≤ sigPos Q) (hn : a ≤ sigNeg Q) (bits : Bool × Bool) (p : F.Domain) :
    Submodule ℝ V := pullSpace Q ha hp hn (space F.T F.L (F.chart bits p))

variable (ha : 2 ≤ a) (hp : a ≤ sigPos Q) (hn : a ≤ sigNeg Q)

theorem mem_plane (bits : Bool × Bool) (p : F.Domain) (v : V) :
    v ∈ F.plane ha hp hn bits p ↔ bLabel Q ha hp hn v ∈ space F.T F.L (F.chart bits p) := Iff.rfl

theorem mem_plane_ann (bits : Bool × Bool) (p : F.Domain) (x : Dual ℝ V) :
    x ∈ (F.plane ha hp hn bits p).dualAnnihilator ↔
      qLabel Q ha hp hn x ∈ (space F.T F.L (F.chart bits p)).dualAnnihilator :=
  mem_pullSpace_ann ..

theorem finrank_plane (bits : Bool × Bool) (p : F.Domain) : finrank ℝ (F.plane ha hp hn bits p) = a := by
  rw [plane, finrank_pullSpace, finrank_space, finrank_core]
  omega

theorem finrank_plane_ann (bits : Bool × Bool) (p : F.Domain) :
    finrank ℝ (F.plane ha hp hn bits p).dualAnnihilator = finrank ℝ V - a := by
  have h := Subspace.finrank_add_finrank_dualAnnihilator_eq (F.plane ha hp hn bits p)
  rw [F.finrank_plane] at h
  omega

theorem null_of_mem_plane {bits : Bool × Bool} {p : F.Domain} {v : V} (hv : v ∈ F.plane ha hp hn bits p) :
    Q v = 0 := (null_iff Q ha hp hn v).mpr (null_of_mem_space F.T F.L hv)

theorem perp_plane (bits : Bool × Bool) (p : F.Domain) :
    PolarClaims5.Perp (associated Q) (F.plane ha hp hn bits p) (F.plane ha hp hn bits p) := by
  apply (PolarClaims5.perp_iff ..).mpr
  intro v hv w hw
  have hadd := (F.plane ha hp hn bits p).add_mem hv hw
  simp only [associated, associated_apply, F.null_of_mem_plane ha hp hn hv, F.null_of_mem_plane ha hp hn hw,
    F.null_of_mem_plane ha hp hn hadd, sub_self, smul_zero]

include ha hp hn in
theorem finrank_domain_add_two : finrank ℝ F.Domain + 2 = finrank ℝ V :=
  (finrank_dom _ _ _ _ F.ν_ne_zero F.lam_ne_zero).trans (coordinates Q ha hp hn).finrank_eq.symm

include ha hp hn in
theorem finrank_domain : finrank ℝ F.Domain = finrank ℝ V - 2 := by
  have h := F.finrank_domain_add_two ha hp hn
  omega

/-- Simultaneous exact incidence on the input labels, with both tests in the source space. -/
def Realizes {I J : Type*} (x : I → Dual ℝ V) (y : J → V) : Prop :=
  ∀ i j, x i (y j) = 0 ↔ ∃ (bits : Bool × Bool) (p : F.Domain),
    x i ∈ (F.plane ha hp hn bits p).dualAnnihilator ∧ y j ∈ F.plane ha hp hn bits p

/-- The same certificate with both point carriers written as subspaces, for `PolarClaims5`. -/
theorem realizes_spans {I J : Type*} {x : I → Dual ℝ V} {y : J → V} (h : F.Realizes ha hp hn x y)
    (i : I) (j : J) : PolarClaims5.Annihilates (ℝ ∙ x i) (ℝ ∙ y j) ↔
      ∃ (bits : Bool × Bool) (p : F.Domain),
        PolarClaims5.Annihilates (ℝ ∙ x i) (F.plane ha hp hn bits p) ∧ (ℝ ∙ y j) ≤ F.plane ha hp hn bits p := by
  rw [annihilates_span_iff]
  simpa only [PolarClaims5.Annihilates, Submodule.span_singleton_le_iff_mem] using h i j

end Frame

variable {I J : Type*} [Finite I] [Finite J]

/-- A single actual four-chart atlas works for the whole labeled family. With positive radical
rank this includes empty families: we extend by one harmless row and one harmless column
before applying `SingularCompressed.exists_finite_atlas` and then forget the extra labels. -/
theorem exists_finite_atlas_of_radical_pos (hr : 0 < finrank ℝ Q.radical)
    (x : I → Dual ℝ V) (y : J → V) (hx : ∀ i, (x i).domRestrict Q.radical ≠ 0)
    (hq : ∀ j, Q (y j) = 0) (hy : ∀ j, y j ∉ Q.radical) :
    ∃ F : Frame Q a, F.Realizes ha hp hn x y := by
  let k : Fin (finrank ℝ Q.radical) := ⟨0, hr⟩
  let φ : Dual ℝ (K Q) := LinearMap.proj k
  have hφ : φ ≠ 0 := fun h ↦ one_ne_zero (LinearMap.congr_fun h (fun _ ↦ 1))
  obtain ⟨u, hu⟩ := exists_norm_eq (PosBlock Q a) (zero_le_one : (0 : ℝ) ≤ 1)
  obtain ⟨v, hv⟩ := exists_norm_eq (NegBlock Q a) (zero_le_one : (0 : ℝ) ≤ 1)
  let X (i : Option I) : Red (K Q) (PosBlock Q a) (NegBlock Q a) :=
    i.elim ⟨φ, 0, 0⟩ (fun i ↦ redLabel Q ha hp hn (x i))
  let Y (j : Option J) : Blue (K Q) (PosBlock Q a) (NegBlock Q a) :=
    j.elim ⟨0, u, v⟩ (fun j ↦ blueLabel Q ha hp hn (y j))
  have hX : ∀ i, (X i).φ ≠ 0 := by
    rintro (_ | i)
    · exact hφ
    · exact (redLabel_phi_ne_zero_iff Q ha hp hn _).mpr (hx i)
  have hY : ∀ j, (Y j).u ≠ 0 ∧ ‖(Y j).u‖ = ‖(Y j).v‖ := by
    rintro (_ | j)
    · exact ⟨fun h ↦ zero_ne_one (by simpa only [show u = 0 from h, norm_zero] using hu), hu.trans hv.symm⟩
    · exact blueLabel_conditions Q ha hp hn (hq j) (hy j)
  obtain ⟨T, L, ν, lam, n₀, β₀, _, _, hν, hlam, h⟩ := SingularCompressed.exists_finite_atlas
    (pole a (sigPos Q)) (pole a (sigNeg Q)) (by rwa [finrank_smallSpace ha]) X Y hX
    (fun j ↦ (hY j).1) (fun j ↦ (hY j).2)
  let F : Frame Q a := ⟨T, L, ν, lam, n₀, β₀, hν, hlam⟩
  refine ⟨F, fun i j ↦ ?_⟩
  have hij := h (some i) (some j)
  change Incident (redLabel Q ha hp hn (x i)) (blueLabel Q ha hp hn (y j)) ↔
    ∃ (bits : Bool × Bool) (p : F.Domain),
      (redLabel Q ha hp hn (x i)).toDual ∈ (space F.T F.L (F.chart bits p)).dualAnnihilator ∧
        bLabel Q ha hp hn (y j) ∈ space F.T F.L (F.chart bits p) at hij
  simp only [incident_labels_iff, redLabel_toDual] at hij
  simpa only [F.mem_plane_ann ha hp hn, F.mem_plane ha hp hn] using hij

/-- Usual entry point: a single nonempty red family with nonzero restrictions implies positive
radical rank. No rank assumption, prescribed normal form, auxiliary bases or poles are inputs. -/
theorem exists_finite_atlas [Nonempty I] (x : I → Dual ℝ V) (y : J → V)
    (hx : ∀ i, (x i).domRestrict Q.radical ≠ 0) (hq : ∀ j, Q (y j) = 0) (hy : ∀ j, y j ∉ Q.radical) :
    ∃ F : Frame Q a, F.Realizes ha hp hn x y := by
  obtain ⟨i⟩ := ‹Nonempty I›
  exact exists_finite_atlas_of_radical_pos Q ha hp hn
    (radical_finrank_pos_of_restriction Q (hx i)) x y hx hq hy

end Erdos1083.SingularTransport5
