import Submission.Proof.Work.SingularTransport5
import Submission.Proof.Work.SingularMatrix5
import Submission.Proof.Work.PolarCanonical5
import Submission.Proof.Work.MatrixQE5

/-! # Polynomial witnesses on actual singular projective point carriers

One basis of the transported ambient space and its **dual** give the two endpoint
coordinate systems. They are fixed before the finite atlas is drawn. Each line gets a
normalized generator in its own chart of this common system; a tuple decodes by inverse
linear transport followed by span. No choice of basis of a coordinate field is a label.

* `exists_charts` works with arbitrary finite index types, `exists_finset_charts` with
  the member subtypes of finsets, and `exists_of_good_witt` with the order-zero
  `PolarClaims5` inputs. `exists_matrices` gives an unbundled existential statement.
* Given `⟨D, H⟩`, use `D.M`, `D.degree`, `D.independent`, `D.span_columns`,
  `H.annihilates_iff_witness`. The actual rank-`a` totally null space is `D.plane bits w`.
* `H.decode_red/blue`, `H.annihilates_iff_dot`, `H.red_fiber/blue_fiber` and
  `H.red_high_iff/blue_high_iff` use the **same** labels on every witness wall.
  For finsets, `H.redSlice/blueSlice` recover subfamilies, and `H.card_flags_slices`
  transports their full ordinary endpoint count, without reselecting witnesses.
-/

noncomputable section
namespace Erdos1083.MatrixTransport5

open Module QuadraticMap
open PolarClaims5 (Space Annihilates)

abbrev Tuple (n : ℕ) := Fin n → ℝ
abbrev Bits := Bool × Bool
abbrev ChartMatrix (n a : ℕ) := Matrix (Fin n) (Fin a) (MvPolynomial (Fin (n - 2)) ℝ)

namespace Projective

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ} (e : E ≃ₗ[ℝ] Tuple n)

/-- Projective decoding is defined on the whole coordinate space, also away from the
finite label sets. The zero tuple decodes to the bottom submodule. -/
def decode (z : Tuple n) : Space E := ℝ ∙ e.symm z

theorem decode_smul (z : Tuple n) {c : ℝ} (hc : c ≠ 0) : decode e (c • z) = decode e z := by
  rw [decode, decode, map_smul, Submodule.span_singleton_smul_eq hc.isUnit]

private theorem exists_rep (U : Space E) (hU : finrank ℝ U = 1) :
    ∃ v : E, ℝ ∙ v = U ∧ 1 ∈ Set.range (e v) := by
  obtain ⟨v, hv, hv₀⟩ := U.ne_bot_iff.mp (Submodule.isAtom_iff_finrank_eq_one.mpr hU).ne_bot
  obtain ⟨k, hk⟩ : ∃ k, e v k ≠ 0 := by
    by_contra! h
    exact hv₀ (e.injective (by rw [map_zero]; exact funext h))
  let z := (e v k)⁻¹ • v
  have hk1 : e z k = 1 := by simp [z, hk]
  have hz : z ≠ 0 := by intro h; simp [h] at hk1
  exact ⟨z, (eq_span_singleton_of_mem_of_finrank_eq_one hU (U.smul_mem _ hv) hz).symm, k, hk1⟩

/-- A choice per *submodule*, not per occurrence in a family or per opposite endpoint. -/
def rep (U : Space E) (hU : finrank ℝ U = 1) : E := (exists_rep e U hU).choose

def code (U : Space E) (hU : finrank ℝ U = 1) : Tuple n := e (rep e U hU)

variable (U : Space E) (hU : finrank ℝ U = 1)

theorem span_rep : ℝ ∙ rep e U hU = U := (exists_rep e U hU).choose_spec.1

theorem normalized : 1 ∈ Set.range (code e U hU) := (exists_rep e U hU).choose_spec.2

theorem rep_mem : rep e U hU ∈ U :=
  (Submodule.span_singleton_le_iff_mem _ _).mp (span_rep e U hU).le

theorem rep_ne_zero : rep e U hU ≠ 0 := by
  obtain ⟨k, hk⟩ := normalized e U hU
  intro h
  simp [code, h] at hk

@[simp] theorem decode_code : decode e (code e U hU) = U := by simp [decode, code, span_rep]

/-- In particular this also handles arbitrary indexed families with repeated carriers:
codes coincide **exactly** when the carriers do, not when merely their fields coincide. -/
theorem code_eq_iff {S : Space E} (hS : finrank ℝ S = 1) : code e U hU = code e S hS ↔ U = S :=
  ⟨fun h ↦ by simpa only [decode_code] using congrArg (decode e) h, fun h ↦ by subst S; rfl⟩

/-- The finite-label embedding uses the dependent index `u : s`. -/
def embedding (s : Finset (Space E)) (h : ∀ u : s, finrank ℝ u.val = 1) : s ↪ Tuple n where
  toFun u := code e u.val (h u)
  inj' u v huv := Subtype.ext ((code_eq_iff e _ (h u) (h v)).mp huv)

variable (s : Finset (Space E)) (h : ∀ u : s, finrank ℝ u.val = 1) (Z : Set (Tuple n))

open Classical in
/-- Pull *any* coordinate restriction (e.g. a high locus on the current wall) back to
actual parent carriers. This is a finset of submodules, not a finset of duplicate markers. -/
def slice : Finset (Space E) :=
  (s.attach.filter fun u ↦ embedding e s h u ∈ Z).map (Function.Embedding.subtype (· ∈ s))

open Classical in
/-- The coordinate side of the same restriction, on which endpoint tests can be run. -/
def sites : Finset (Tuple n) := (s.attach.map (embedding e s h)).filter (· ∈ Z)

theorem mem_slice {u : Space E} : u ∈ slice e s h Z ↔ ∃ hu : u ∈ s, code e u (h ⟨u, hu⟩) ∈ Z := by
  classical
  simp only [slice, Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and]
  exact ⟨fun ⟨v, hv, he⟩ ↦ he ▸ ⟨v.property, hv⟩, fun ⟨hu, hz⟩ ↦ ⟨⟨u, hu⟩, hz, rfl⟩⟩

theorem slice_subset : slice e s h Z ⊆ s := fun _ hu ↦ ((mem_slice e s h Z).mp hu).choose

theorem card_sites : (sites e s h Z).card = (slice e s h Z).card := by
  classical
  rw [sites, Finset.filter_map, slice, Finset.card_map, Finset.card_map]
  rfl

open Classical in
/-- The selected coordinate sites recover exactly the selected submodules. -/
theorem image_decode_sites : (sites e s h Z).image (decode e) = slice e s h Z := by
  ext u
  simp only [sites, Finset.mem_image, Finset.mem_filter, Finset.mem_map, Finset.mem_attach,
    true_and, mem_slice]
  constructor
  · rintro ⟨_, ⟨⟨v, rfl⟩, hz⟩, rfl⟩
    rw [show decode e (embedding e s h v) = v.val from decode_code ..]
    exact ⟨v.property, hz⟩
  · rintro ⟨hu, hz⟩
    exact ⟨_, ⟨⟨⟨u, hu⟩, rfl⟩, hz⟩, decode_code ..⟩

theorem decode_injOn_sites : Set.InjOn (decode e) (sites e s h Z) := by
  classical
  intro z hz z' hz' he
  obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_filter.mp hz).1
  obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_filter.mp hz').1
  have huv : u.val = v.val := (decode_code e _ (h u)).symm.trans (he.trans (decode_code e _ (h v)))
  exact congrArg (embedding e s h) (Subtype.ext huv)

/-- Affine coordinates in the chart with pivot `k`; the missing entry is always `1`.
There are only `n` possible pivots per side, regardless of the number of labels. -/
def liftChart (k : Fin n) (z : {i : Fin n // i ≠ k} → ℝ) : Tuple n :=
  fun i ↦ if hi : i = k then 1 else z ⟨i, hi⟩

theorem liftChart_restrict {k : Fin n} {z : Tuple n} (hk : z k = 1) :
    liftChart k (fun i ↦ z i.val) = z := by
  funext i
  by_cases hi : i = k <;> simp [liftChart, hi, hk]

/-- Dropping a fixed unit coordinate loses nothing, even under coordinatewise affine
interpolation: the chart lift is affine, not an arbitrary inverse on the finite set. -/
theorem liftChart_lerp (k : Fin n) (u v : {i : Fin n // i ≠ k} → ℝ) (t : ℝ) :
    liftChart k (fun i ↦ (1-t) * u i + t * v i) =
      fun i ↦ (1-t) * liftChart k u i + t * liftChart k v i := by
  funext i
  by_cases hi : i = k <;> simp [liftChart, hi]

/-- The pivot can depend on the carrier. On its chart the remaining coordinates suffice
both to restore the full matrix label and to recover the original submodule. -/
theorem exists_recover_chart : ∃ k : Fin n, code e U hU k = 1 ∧
    decode e (liftChart k fun i ↦ code e U hU i.val) = U := by
  obtain ⟨k, hk⟩ := normalized e U hU
  exact ⟨k, hk, by rw [liftChart_restrict hk, decode_code]⟩

end Projective

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
variable (Q : QuadraticForm ℝ V) {a : ℕ} (ha : 2 ≤ a) (hp : a ≤ sigPos Q) (hn : a ≤ sigNeg Q)

open SingularTransport5

/-- Fixed **before** any finite atlas, and shared by all four matrices and both colors. -/
def ambientBasis : Basis (Fin (finrank ℝ V)) ℝ (Ambient Q a) :=
  finBasisOfFinrankEq ℝ _ (coordinates Q ha hp hn).finrank_eq.symm

def redCoords : Dual ℝ V ≃ₗ[ℝ] Tuple (finrank ℝ V) :=
  (qLabel Q ha hp hn).trans (ambientBasis Q ha hp hn).dualBasis.equivFun

def blueCoords : V ≃ₗ[ℝ] Tuple (finrank ℝ V) :=
  (bLabel Q ha hp hn).trans (ambientBasis Q ha hp hn).equivFun

theorem redCoords_apply (q : Dual ℝ V) (i : Fin (finrank ℝ V)) :
    redCoords Q ha hp hn q i = qLabel Q ha hp hn q (ambientBasis Q ha hp hn i) :=
  (ambientBasis Q ha hp hn).dualBasis_equivFun (qLabel Q ha hp hn q) i

theorem blueCoords_apply (b : V) (i : Fin (finrank ℝ V)) :
    blueCoords Q ha hp hn b i = (ambientBasis Q ha hp hn).repr (bLabel Q ha hp hn b) i := rfl

/-- Evaluation is the *ordinary*, unsigned endpoint dot product in these coordinates. -/
theorem dot_coords (q : Dual ℝ V) (b : V) :
    dotProduct (redCoords Q ha hp hn q) (blueCoords Q ha hp hn b) = q b := by
  let A := ambientBasis Q ha hp hn
  let l := qLabel Q ha hp hn q
  let v := bLabel Q ha hp hn b
  calc
    _ = ∑ i, A.repr v i * l (A i) := Finset.sum_congr rfl fun i _ ↦
      (congrArg₂ (· * ·) (redCoords_apply Q ha hp hn q i) (blueCoords_apply Q ha hp hn b i)).trans (mul_comm ..)
    _ = l v := by simpa only [map_sum, map_smul, smul_eq_mul] using congrArg l (A.sum_repr v)
    _ = _ := qLabel_bLabel Q ha hp hn q b

/-- Decoded endpoints, not just the chosen finite labels. Useful on any endpoint wall. -/
theorem annihilates_decode_iff (q b : Tuple (finrank ℝ V)) :
    Annihilates (Projective.decode (redCoords Q ha hp hn) q) (Projective.decode (blueCoords Q ha hp hn) b) ↔
      dotProduct q b = 0 := by
  rw [Projective.decode, Projective.decode, annihilates_span_iff, ← dot_coords Q ha hp hn]
  simp only [LinearEquiv.apply_symm_apply]

/-- The two division-free tests, in the same factor order as `MatrixQE5`. -/
def RedAt {n a : ℕ} (M : ChartMatrix n a) (q : Tuple n) (w : Tuple (n - 2)) : Prop :=
  ∀ j, ∑ i, q i * MvPolynomial.eval w (M i j) = 0

def BlueAt {n a : ℕ} (M : ChartMatrix n a) (b : Tuple n) (w : Tuple (n - 2)) : Prop :=
  ∃ c : Fin a → ℝ, ∀ i, b i = ∑ j, MvPolynomial.eval w (M i j) * c j

theorem card_bits : Fintype.card Bits = 4 := by decide

/-- The witness choices, shared across the entire finite input. The dimensions `n`, `a`,
`n-2` occur in the *types*, not just in rank statements about abstract index sets. -/
structure Charts (a : ℕ) where
  ha : 2 ≤ a
  hp : a ≤ sigPos Q
  hn : a ≤ sigNeg Q
  frame : Frame Q a

namespace Charts

variable {Q} (D : Charts Q a)

abbrev redE := redCoords Q D.ha D.hp D.hn
abbrev blueE := blueCoords Q D.ha D.hp D.hn

local notation "A♯" => ambientBasis Q D.ha D.hp D.hn
local notation "F♯" => D.frame

def smallBasis : Basis (Fin a) ℝ (ConeAxes.SmallSpace (C a)) :=
  finBasisOfFinrankEq ℝ _ (finrank_smallSpace D.ha)

def paramBasis : Basis (Fin (finrank ℝ V - 2)) ℝ F♯.Domain :=
  finBasisOfFinrankEq ℝ _ (F♯.finrank_domain D.ha D.hp D.hn)

/-- Four polynomial arrays in the common slots. -/
def M (bits : Bits) : ChartMatrix (finrank ℝ V) a :=
  SingularMatrix5.polynomialMatrix F♯.T F♯.L F♯.n₀ F♯.β₀ bits D.paramBasis D.smallBasis A♯

/-- The witness submodule in the original quadratic space, for *every* real tuple. -/
def plane (bits : Bits) (w : Tuple (finrank ℝ V - 2)) : Space V :=
  F♯.plane D.ha D.hp D.hn bits (D.paramBasis.equivFun.symm w)

theorem plane_at (bits : Bits) (p : F♯.Domain) :
    D.plane bits (D.paramBasis.equivFun p) = F♯.plane D.ha D.hp D.hn bits p := by
  simp only [plane, LinearEquiv.symm_apply_apply]

theorem degree (bits : Bits) (i : Fin (finrank ℝ V)) (j : Fin a) : ((D.M bits) i j).totalDegree ≤ 8 :=
  SingularMatrix5.totalDegree_polynomialMatrix F♯.T F♯.L F♯.n₀ F♯.β₀ bits D.paramBasis D.smallBasis A♯ i j

theorem independent (bits : Bits) (w : Tuple (finrank ℝ V - 2)) :
    LinearIndependent ℝ (SingularMatrix5.evalMatrix (D.M bits) w).col := by
  obtain ⟨p, rfl⟩ := D.paramBasis.equivFun.surjective w
  exact SingularMatrix5.linearIndependent_columns F♯.T F♯.L F♯.n₀ F♯.β₀ bits
    D.paramBasis D.smallBasis A♯ F♯.normal_n p

theorem finrank_plane (bits : Bits) (w : Tuple (finrank ℝ V - 2)) : finrank ℝ (D.plane bits w) = a :=
  F♯.finrank_plane D.ha D.hp D.hn bits _

theorem null_plane {bits : Bits} {w : Tuple (finrank ℝ V - 2)} {b : V} (hb : b ∈ D.plane bits w) : Q b = 0 :=
  F♯.null_of_mem_plane D.ha D.hp D.hn hb

theorem perp_plane (bits : Bits) (w : Tuple (finrank ℝ V - 2)) :
    PolarClaims5.Perp (associated Q) (D.plane bits w) (D.plane bits w) := F♯.perp_plane D.ha D.hp D.hn bits _

/-- The matrix represents the transported plane itself, not just its behavior on the
chosen labels. In particular all of its columns decode into this *one* totally null space. -/
theorem span_columns (bits : Bits) (w : Tuple (finrank ℝ V - 2)) :
    Submodule.span ℝ (Set.range (SingularMatrix5.evalMatrix (D.M bits) w).col) =
      (D.plane bits w).map D.blueE.toLinearMap := by
  obtain ⟨p, rfl⟩ := D.paramBasis.equivFun.surjective w
  rw [D.plane_at]
  let S := SingularCompressed.space F♯.T F♯.L (F♯.chart bits p)
  calc
    _ = S.map A♯.equivFun.toLinearMap := SingularMatrix5.span_columns F♯.T F♯.L F♯.n₀ F♯.β₀ bits
      D.paramBasis D.smallBasis A♯ F♯.normal_n p
    _ = _ := by
      ext v
      simp only [Submodule.mem_map_equiv]
      have h := (mem_pullSpace Q D.ha D.hp D.hn S (D.blueE.symm v)).symm
      change (bLabel Q D.ha D.hp D.hn) ((bLabel Q D.ha D.hp D.hn).symm (A♯.equivFun.symm v)) ∈ S ↔ _ at h
      rwa [LinearEquiv.apply_symm_apply] at h

theorem redAt_iff (bits : Bits) (w : Tuple (finrank ℝ V - 2)) (q : Dual ℝ V) :
    RedAt (D.M bits) (D.redE q) w ↔ q ∈ (D.plane bits w).dualAnnihilator := by
  obtain ⟨p, rfl⟩ := D.paramBasis.equivFun.surjective w
  rw [D.plane_at, F♯.mem_plane_ann D.ha D.hp D.hn]
  refine Iff.trans ?_ (SingularMatrix5.mem_ann_iff F♯.T F♯.L F♯.n₀ F♯.β₀ bits D.paramBasis D.smallBasis A♯
    F♯.normal_n p (qLabel Q D.ha D.hp D.hn q)).symm
  apply forall_congr' fun j ↦ ?_
  apply Iff.of_eq
  apply congrArg (· = (0 : ℝ))
  apply Finset.sum_congr rfl
  intro i _
  rw [redE, redCoords_apply]
  exact mul_comm ..

theorem blueAt_iff (bits : Bits) (w : Tuple (finrank ℝ V - 2)) (b : V) :
    BlueAt (D.M bits) (D.blueE b) w ↔ b ∈ D.plane bits w := by
  obtain ⟨p, rfl⟩ := D.paramBasis.equivFun.surjective w
  rw [D.plane_at, F♯.mem_plane D.ha D.hp D.hn]
  exact (SingularMatrix5.mem_space_iff F♯.T F♯.L F♯.n₀ F♯.β₀ bits D.paramBasis D.smallBasis A♯
    F♯.normal_n p (bLabel Q D.ha D.hp D.hn b)).symm

/-- A single padded table, independent of witness position, bits, and endpoint index. -/
def coefficients : SingularMatrix5.CoeffIndex (Fin (finrank ℝ V - 2)) (Fin (finrank ℝ V)) (Fin a) → ℝ :=
  SingularMatrix5.coefficientTuple F♯.T F♯.L F♯.n₀ F♯.β₀ D.paramBasis D.smallBasis A♯

/-- Rank clients can enlarge the coefficient field (e.g. by parameters of a wall).
The actual columns at `w` lift independently, with only `w` adjoined over this base. -/
theorem fieldColumns (K : Type*) [Field K] [Algebra K ℝ]
    (hc : ∀ k, D.coefficients k ∈ Set.range (algebraMap K ℝ)) (bits : Bits) (w : Tuple (finrank ℝ V - 2)) :
    let H := IntermediateField.adjoin K (Set.range w)
    ∃ v : Fin a → Fin (finrank ℝ V) → H, LinearIndependent H v ∧
      ∀ j i, (v j i : ℝ) = MvPolynomial.eval w (D.M bits i j) := by
  obtain ⟨p, rfl⟩ := D.paramBasis.equivFun.surjective w
  exact SingularMatrix5.exists_fieldColumns F♯.T F♯.L F♯.n₀ F♯.β₀ bits D.paramBasis D.smallBasis A♯
    K hc F♯.normal_n p

theorem redAt_decode_iff (bits : Bits) (w : Tuple (finrank ℝ V - 2)) (q : Tuple (finrank ℝ V)) :
    RedAt (D.M bits) q w ↔ Annihilates (Projective.decode D.redE q) (D.plane bits w) := by
  rw [Annihilates, Projective.decode, Submodule.span_singleton_le_iff_mem, ← D.redAt_iff,
    LinearEquiv.apply_symm_apply]

theorem blueAt_decode_iff (bits : Bits) (w : Tuple (finrank ℝ V - 2)) (b : Tuple (finrank ℝ V)) :
    BlueAt (D.M bits) b w ↔ Projective.decode D.blueE b ≤ D.plane bits w := by
  rw [Projective.decode, Submodule.span_singleton_le_iff_mem, ← D.blueAt_iff, LinearEquiv.apply_symm_apply]

/-- Sound even off the finite label sets. All pairs in a witness rectangle use the
same rank-`a` null plane. No identification of a wall or a sign condition with a plane. -/
theorem rectangle {bits : Bits} {w : Tuple (finrank ℝ V - 2)} {q b : Tuple (finrank ℝ V)}
    (hr : RedAt (D.M bits) q w) (hb : BlueAt (D.M bits) b w) : dotProduct q b = 0 :=
  (annihilates_decode_iff Q D.ha D.hp D.hn q b).mp (((D.redAt_decode_iff bits w q).mp hr).trans
    (Submodule.dualAnnihilator_anti ((D.blueAt_decode_iff bits w b).mp hb)))

variable {I J : Type*}

/-- One simultaneous certificate. The labels are actual carriers with arbitrary index
types, so a blue and a red need not even be indexed in the same universe. -/
structure Presents (X : I → Space (Dual ℝ V)) (Y : J → Space V) : Prop where
  redRank : ∀ i, finrank ℝ (X i) = 1
  blueRank : ∀ j, finrank ℝ (Y j) = 1
  redTransverse : ∀ i, ¬ X i ≤ Q.radical.dualAnnihilator
  blueNull : ∀ j b, b ∈ Y j → Q b = 0
  blueTransverse : ∀ j, ¬ Y j ≤ Q.radical
  cover : ∀ i j, Annihilates (X i) (Y j) → ∃ bits w, Annihilates (X i) (D.plane bits w) ∧ Y j ≤ D.plane bits w

namespace Presents

variable {D} {X : I → Space (Dual ℝ V)} {Y : J → Space V} (H : D.Presents X Y)

def red (i : I) : Tuple (finrank ℝ V) := Projective.code D.redE (X i) (H.redRank i)

def blue (j : J) : Tuple (finrank ℝ V) := Projective.code D.blueE (Y j) (H.blueRank j)

theorem red_normalized (i : I) : 1 ∈ Set.range (H.red i) := Projective.normalized ..
theorem blue_normalized (j : J) : 1 ∈ Set.range (H.blue j) := Projective.normalized ..

@[simp] theorem decode_red (i : I) : Projective.decode D.redE (H.red i) = X i := Projective.decode_code ..
@[simp] theorem decode_blue (j : J) : Projective.decode D.blueE (H.blue j) = Y j := Projective.decode_code ..

/-- Inverse coordinate transport gives actual nondegenerate-stratum representatives. -/
theorem red_restriction (i : I) : (D.redE.symm (H.red i)).domRestrict Q.radical ≠ 0 :=
  (restriction_ne_zero_iff Q _).mpr fun h ↦ H.redTransverse i
    ((H.decode_red i).ge.trans ((Submodule.span_singleton_le_iff_mem ..).mpr h))

theorem blue_null (j : J) : Q (D.blueE.symm (H.blue j)) = 0 :=
  H.blueNull j _ ((H.decode_blue j).le (Submodule.mem_span_singleton_self _))

theorem blue_notMem_radical (j : J) : D.blueE.symm (H.blue j) ∉ Q.radical := fun h ↦ H.blueTransverse j
  ((H.decode_blue j).ge.trans ((Submodule.span_singleton_le_iff_mem ..).mpr h))

theorem red_eq_iff (i i' : I) : H.red i = H.red i' ↔ X i = X i' := Projective.code_eq_iff ..
theorem blue_eq_iff (j j' : J) : H.blue j = H.blue j' ↔ Y j = Y j' := Projective.code_eq_iff ..

theorem red_injective (hX : Function.Injective X) : Function.Injective H.red :=
  fun i i' h ↦ hX ((H.red_eq_iff i i').mp h)
theorem blue_injective (hY : Function.Injective Y) : Function.Injective H.blue :=
  fun j j' h ↦ hY ((H.blue_eq_iff j j').mp h)

/-- Ordinary endpoint test, independent of a choice of witness. -/
theorem annihilates_iff_dot (i : I) (j : J) : Annihilates (X i) (Y j) ↔ dotProduct (H.red i) (H.blue j) = 0 := by
  simpa only [H.decode_red, H.decode_blue] using annihilates_decode_iff Q D.ha D.hp D.hn (H.red i) (H.blue j)

theorem redAt_red (bits : Bits) (w : Tuple (finrank ℝ V - 2)) (i : I) :
    RedAt (D.M bits) (H.red i) w ↔ Annihilates (X i) (D.plane bits w) := by
  rw [D.redAt_decode_iff, H.decode_red]

theorem blueAt_blue (bits : Bits) (w : Tuple (finrank ℝ V - 2)) (j : J) :
    BlueAt (D.M bits) (H.blue j) w ↔ Y j ≤ D.plane bits w := by rw [D.blueAt_decode_iff, H.decode_blue]

/-- Exact original flags by a shared tuple in one of the four polynomial charts. -/
theorem annihilates_iff_witness (i : I) (j : J) : Annihilates (X i) (Y j) ↔
    ∃ (bits : Bits) (w : Tuple (finrank ℝ V - 2)), RedAt (D.M bits) (H.red i) w ∧ BlueAt (D.M bits) (H.blue j) w := by
  simp only [H.redAt_red, H.blueAt_blue]
  exact ⟨H.cover i j, fun ⟨_, _, hr, hb⟩ ↦ hr.trans (Submodule.dualAnnihilator_anti hb)⟩

include H in
/-- Restrict or repeat any labels without redrawing the atlas or changing a code. -/
theorem reindex {I' J' : Type*} (f : I' → I) (g : J' → J) : D.Presents (X ∘ f) (Y ∘ g) :=
  ⟨fun i ↦ H.redRank (f i), fun j ↦ H.blueRank (g j), fun i ↦ H.redTransverse (f i),
    fun j ↦ H.blueNull (g j), fun j ↦ H.blueTransverse (g j), fun i j ↦ H.cover (f i) (g j)⟩

section Wall

variable (bits : Bits) (W : Set (Tuple (finrank ℝ V - 2)))

/-- Exact witness traces on an arbitrary wall, for the existing matrix-QE interface. -/
theorem red_fiber (i : I) : RQE.fiberSet (MatrixQE5.redTest (D.M bits) W) (H.red i) =
    {w | w ∈ W ∧ Annihilates (X i) (D.plane bits w)} := by
  ext w
  exact (MatrixQE5.mem_redTest_fiber ..).trans (and_congr_right fun _ ↦ H.redAt_red bits w i)

theorem blue_fiber (j : J) : RQE.fiberSet (MatrixQE5.blueTest (D.M bits) W) (H.blue j) =
    {w | w ∈ W ∧ Y j ≤ D.plane bits w} := by
  ext w
  exact (MatrixQE5.mem_blueTest_fiber ..).trans (and_congr_right fun _ ↦ H.blueAt_blue bits w j)

/-- A high label is precisely a high trace of the *actual* carrier on this wall, even at
threshold zero. No surrogate dimension of a point field is used to identify endpoints. -/
theorem red_high_iff (t : ℕ) (i : I) : H.red i ∈ MatrixQE5.highLabels (MatrixQE5.redTest (D.M bits) W) t ↔
    ∃ k : Fin t ↪ Fin (finrank ℝ V - 2),
      (interior ((fun w ↦ w ∘ k) '' {w | w ∈ W ∧ Annihilates (X i) (D.plane bits w)})).Nonempty := by
  simp only [MatrixQE5.highLabels, Set.mem_ofPred_eq, H.red_normalized, true_and, RQE.RankGE, H.red_fiber]

theorem blue_high_iff (t : ℕ) (j : J) : H.blue j ∈ MatrixQE5.highLabels (MatrixQE5.blueTest (D.M bits) W) t ↔
    ∃ k : Fin t ↪ Fin (finrank ℝ V - 2),
      (interior ((fun w ↦ w ∘ k) '' {w | w ∈ W ∧ Y j ≤ D.plane bits w})).Nonempty := by
  simp only [MatrixQE5.highLabels, Set.mem_ofPred_eq, H.blue_normalized, true_and, RQE.RankGE, H.blue_fiber]

end Wall
end Presents
end Charts

section Construction

variable {I J : Type*} [Finite I] [Finite J]
include ha hp hn

/-- Bare singular Witt connector. The incidence equivalence, endpoint and wall APIs use
the `D` and `H` returned here. `hr` makes the statement valid for empty families too.
No bilinear normal form, choice of generators, or bound on the label count is an input. -/
theorem exists_charts (hr : 0 < finrank ℝ Q.radical) (X : I → Space (Dual ℝ V)) (Y : J → Space V)
    (hX : ∀ i, finrank ℝ (X i) = 1) (hY : ∀ j, finrank ℝ (Y j) = 1)
    (hx : ∀ i, ¬ X i ≤ Q.radical.dualAnnihilator) (hq : ∀ j b, b ∈ Y j → Q b = 0)
    (hy : ∀ j, ¬ Y j ≤ Q.radical) : ∃ D : Charts Q a, D.Presents X Y := by
  let x (i : I) := Projective.rep (redCoords Q ha hp hn) (X i) (hX i)
  let y (j : J) := Projective.rep (blueCoords Q ha hp hn) (Y j) (hY j)
  have hxs (i : I) : ℝ ∙ x i = X i := Projective.span_rep ..
  have hys (j : J) : ℝ ∙ y j = Y j := Projective.span_rep ..
  have hx' (i : I) : (x i).domRestrict Q.radical ≠ 0 := (restriction_ne_zero_iff Q _).mpr fun h ↦
    hx i ((hxs i).ge.trans ((Submodule.span_singleton_le_iff_mem ..).mpr h))
  have hy' (j : J) : y j ∉ Q.radical := fun h ↦ hy j ((hys j).ge.trans ((Submodule.span_singleton_le_iff_mem ..).mpr h))
  obtain ⟨F, hF⟩ := exists_finite_atlas_of_radical_pos Q ha hp hn hr x y hx'
    (fun j ↦ hq j _ (Projective.rep_mem ..)) hy'
  let D : Charts Q a := ⟨ha, hp, hn, F⟩
  refine ⟨D, hX, hY, hx, hq, hy, fun i j hij ↦ ?_⟩
  have h := F.realizes_spans ha hp hn hF i j
  rw [hxs, hys] at h
  obtain ⟨bits, p, hred, hblue⟩ := h.mp hij
  exact ⟨bits, D.paramBasis.equivFun p, D.plane_at bits p ▸ hred, D.plane_at bits p ▸ hblue⟩

/-- With at least one transverse red line, positive radical rank need not be supplied. -/
theorem exists_charts_of_nonempty [Nonempty I] (X : I → Space (Dual ℝ V)) (Y : J → Space V)
    (hX : ∀ i, finrank ℝ (X i) = 1) (hY : ∀ j, finrank ℝ (Y j) = 1)
    (hx : ∀ i, ¬ X i ≤ Q.radical.dualAnnihilator) (hq : ∀ j b, b ∈ Y j → Q b = 0)
    (hy : ∀ j, ¬ Y j ≤ Q.radical) : ∃ D : Charts Q a, D.Presents X Y := by
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨q, _, hq'⟩ := Set.not_subset.mp (hx i)
  exact exists_charts Q ha hp hn (radical_finrank_pos_of_restriction Q ((restriction_ne_zero_iff Q q).mpr hq'))
    X Y hX hY hx hq hy

/-- Version for hypotheses tested on every nonzero vector of each input line. -/
theorem exists_charts_of_nonzero (hr : 0 < finrank ℝ Q.radical) (X : I → Space (Dual ℝ V)) (Y : J → Space V)
    (hX : ∀ i, finrank ℝ (X i) = 1) (hY : ∀ j, finrank ℝ (Y j) = 1)
    (hx : ∀ i q, q ∈ X i → q ≠ 0 → q ∉ Q.radical.dualAnnihilator)
    (hq : ∀ j b, b ∈ Y j → b ≠ 0 → Q b = 0) (hy : ∀ j b, b ∈ Y j → b ≠ 0 → b ∉ Q.radical) :
    ∃ D : Charts Q a, D.Presents X Y := by
  apply exists_charts Q ha hp hn hr X Y hX hY
  · intro i h
    obtain ⟨q, hq, hn⟩ := (X i).ne_bot_iff.mp (Submodule.isAtom_iff_finrank_eq_one.mpr (hX i)).ne_bot
    exact hx i q hq hn (h hq)
  · intro j b hb
    obtain rfl | h := eq_or_ne b 0
    · exact Q.map_zero
    exact hq j b hb h
  · intro j h
    obtain ⟨b, hb, hn⟩ := (Y j).ne_bot_iff.mp (Submodule.isAtom_iff_finrank_eq_one.mpr (hY j)).ne_bot
    exact hy j b hb hn (h hb)

end Construction
/-- Shorthand for a certificate on the two dependent index types of actual finsets. -/
abbrev OnFinsets {Q : QuadraticForm ℝ V} (D : Charts Q a) (X : Finset (Space (Dual ℝ V))) (Y : Finset (Space V)) :=
  D.Presents ((↑) : X → Space (Dual ℝ V)) ((↑) : Y → Space V)

include ha hp hn in
theorem exists_finset_charts (hr : 0 < finrank ℝ Q.radical) (X : Finset (Space (Dual ℝ V))) (Y : Finset (Space V))
    (hX : ∀ U ∈ X, finrank ℝ U = 1) (hY : ∀ S ∈ Y, finrank ℝ S = 1)
    (hx : ∀ U ∈ X, ¬ U ≤ Q.radical.dualAnnihilator) (hq : ∀ S ∈ Y, ∀ b ∈ S, Q b = 0)
    (hy : ∀ S ∈ Y, ¬ S ≤ Q.radical) : ∃ D : Charts Q a, OnFinsets D X Y :=
  exists_charts Q ha hp hn hr _ _ (fun u ↦ hX _ u.property) (fun s ↦ hY _ s.property)
    (fun u ↦ hx _ u.property) (fun s ↦ hq _ s.property) (fun s ↦ hy _ s.property)

open Classical in
/-- Ordinary dot-product flags between coordinate sites; no existential witness test here. -/
def dotFlags {n : ℕ} (R B : Finset (Tuple n)) : Finset (Tuple n × Tuple n) :=
  (R ×ˢ B).filter fun z ↦ dotProduct z.1 z.2 = 0

@[simp] theorem mem_dotFlags {n : ℕ} {R B : Finset (Tuple n)} {z : Tuple n × Tuple n} :
    z ∈ dotFlags R B ↔ z.1 ∈ R ∧ z.2 ∈ B ∧ dotProduct z.1 z.2 = 0 := by classical simp [dotFlags, and_assoc]

open Classical in
/-- Exact decoded flag set, for any two coordinate site lists. Cardinal equality requires
injective decoding on these lists; `OnFinsets.card_flags_slices` provides that on label slices. -/
theorem image_dotFlags {Q : QuadraticForm ℝ V} (D : Charts Q a) (R B : Finset (Tuple (finrank ℝ V))) :
    (dotFlags R B).image (Prod.map (Projective.decode D.redE) (Projective.decode D.blueE)) =
      PolarClaims5.flags Annihilates (R.image (Projective.decode D.redE)) (B.image (Projective.decode D.blueE)) := by
  ext ⟨U, S⟩
  rw [Finset.mem_image, PolarClaims5.mem_flags]
  constructor
  · rintro ⟨⟨q, b⟩, h, he⟩
    cases he
    obtain ⟨hq, hb, hdot⟩ := mem_dotFlags.mp h
    exact ⟨Finset.mem_image_of_mem _ hq, Finset.mem_image_of_mem _ hb,
      (annihilates_decode_iff Q D.ha D.hp D.hn q b).mpr hdot⟩
  · rintro ⟨hu, hs, hann⟩
    obtain ⟨q, hq, heq⟩ := Finset.mem_image.mp hu
    obtain ⟨b, hb, heb⟩ := Finset.mem_image.mp hs
    change Projective.decode D.redE q = U at heq
    change Projective.decode D.blueE b = S at heb
    subst U; subst S
    exact ⟨⟨q, b⟩, mem_dotFlags.mpr ⟨hq, hb, (annihilates_decode_iff Q D.ha D.hp D.hn q b).mp hann⟩, rfl⟩

namespace OnFinsets

variable {Q} {D : Charts Q a} {X : Finset (Space (Dual ℝ V))} {Y : Finset (Space V)} (H : OnFinsets D X Y)

/-- Embeddings into the actual endpoint ambient spaces (not into fields of definition). -/
abbrev redEmbedding : X ↪ Tuple (finrank ℝ V) := Projective.embedding D.redE X H.redRank
abbrev blueEmbedding : Y ↪ Tuple (finrank ℝ V) := Projective.embedding D.blueE Y H.blueRank

abbrev redSlice := Projective.slice D.redE X H.redRank
abbrev blueSlice := Projective.slice D.blueE Y H.blueRank
abbrev redSites := Projective.sites D.redE X H.redRank
abbrev blueSites := Projective.sites D.blueE Y H.blueRank

theorem mem_redSlice (A : Set (Tuple (finrank ℝ V))) (u : X) : u.val ∈ H.redSlice A ↔ H.red u ∈ A :=
  (Projective.mem_slice ..).trans ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨u.property, h⟩⟩

theorem mem_blueSlice (B : Set (Tuple (finrank ℝ V))) (v : Y) : v.val ∈ H.blueSlice B ↔ H.blue v ∈ B :=
  (Projective.mem_slice ..).trans ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨v.property, h⟩⟩

/-- The sides of a witness rectangle, as actual `inside` finsets of the two colors. -/
theorem redSlice_at (bits : Bits) (w : Tuple (finrank ℝ V - 2)) :
    H.redSlice {q | RedAt (D.M bits) q w} = PolarClaims5.inside X (D.plane bits w).dualAnnihilator := by
  ext U
  rw [PolarClaims5.mem_inside, redSlice, Projective.mem_slice]
  exact ⟨fun ⟨hu, ht⟩ ↦ ⟨hu, (H.redAt_red bits w ⟨U, hu⟩).mp ht⟩,
    fun ⟨hu, hle⟩ ↦ ⟨hu, (H.redAt_red bits w ⟨U, hu⟩).mpr hle⟩⟩

theorem blueSlice_at (bits : Bits) (w : Tuple (finrank ℝ V - 2)) :
    H.blueSlice {b | BlueAt (D.M bits) b w} = PolarClaims5.inside Y (D.plane bits w) := by
  ext S
  rw [PolarClaims5.mem_inside, blueSlice, Projective.mem_slice]
  exact ⟨fun ⟨hs, ht⟩ ↦ ⟨hs, (H.blueAt_blue bits w ⟨S, hs⟩).mp ht⟩,
    fun ⟨hs, hle⟩ ↦ ⟨hs, (H.blueAt_blue bits w ⟨S, hs⟩).mpr hle⟩⟩

/-- Cardinal-preserving endpoint fallback for any restrictions, in particular either/both
high-label loci on any chart and witness wall. These are **all original flags** between
the selected labels; the endpoint fallback is not confined to pairs witnessed on the wall. -/
theorem card_flags_slices (A B : Set (Tuple (finrank ℝ V))) :
    (PolarClaims5.flags Annihilates (H.redSlice A) (H.blueSlice B)).card = (dotFlags (H.redSites A) (H.blueSites B)).card := by
  classical
  have he := image_dotFlags D (H.redSites A) (H.blueSites B)
  rw [Projective.image_decode_sites, Projective.image_decode_sites] at he
  rw [← he]
  apply Finset.card_image_of_injOn
  apply ((Projective.decode_injOn_sites D.redE X H.redRank A).prodMap
    (Projective.decode_injOn_sites D.blueE Y H.blueRank B)).mono
  exact fun z hz ↦ ⟨(mem_dotFlags.mp hz).1, (mem_dotFlags.mp hz).2.1⟩

end OnFinsets

include ha hp hn in
/-- Unbundled matrix-only corollary. For recovering carriers, rank lifts or wall
restrictions use `exists_finset_charts` instead; these are its same four arrays and labels. -/
theorem exists_matrices (hr : 0 < finrank ℝ Q.radical) (X : Finset (Space (Dual ℝ V))) (Y : Finset (Space V))
    (hX : ∀ U ∈ X, finrank ℝ U = 1) (hY : ∀ S ∈ Y, finrank ℝ S = 1)
    (hx : ∀ U ∈ X, ¬ U ≤ Q.radical.dualAnnihilator) (hq : ∀ S ∈ Y, ∀ b ∈ S, Q b = 0)
    (hy : ∀ S ∈ Y, ¬ S ≤ Q.radical) :
    let n := finrank ℝ V
    ∃ (M : Bits → ChartMatrix n a) (q : X ↪ Tuple n) (b : Y ↪ Tuple n) (P : Bits → Tuple (n-2) → Space V),
      (∀ bits i j, (M bits i j).totalDegree ≤ 8) ∧
      (∀ bits w, LinearIndependent ℝ (SingularMatrix5.evalMatrix (M bits) w).col) ∧
      (∀ u, 1 ∈ Set.range (q u)) ∧ (∀ v, 1 ∈ Set.range (b v)) ∧
      (∀ bits w, finrank ℝ (P bits w) = a ∧ ∀ z ∈ P bits w, Q z = 0) ∧
      (∀ bits w u, RedAt (M bits) (q u) w ↔ Annihilates u.val (P bits w)) ∧
      (∀ bits w v, BlueAt (M bits) (b v) w ↔ v.val ≤ P bits w) ∧
      (∀ u v, Annihilates u.val v.val ↔ dotProduct (q u) (b v) = 0) ∧
      ∀ u v, Annihilates u.val v.val ↔ ∃ bits w, RedAt (M bits) (q u) w ∧ BlueAt (M bits) (b v) w := by
  obtain ⟨D, H⟩ := exists_finset_charts Q ha hp hn hr X Y hX hY hx hq hy
  exact ⟨D.M, H.redEmbedding, H.blueEmbedding, D.plane, D.degree, D.independent, H.red_normalized,
    H.blue_normalized, fun bits w ↦ ⟨D.finrank_plane bits w, fun _ hz ↦ D.null_plane hz⟩,
    H.redAt_red, H.blueAt_blue, H.annihilates_iff_dot, H.annihilates_iff_witness⟩

section GoodInputs

open PolarClaims5 (Good LinearCarrier RealCanon Admissible)
variable {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] (G : QuadraticForm ℝ E)

/-- At order zero a `RealCanon` carrier is exactly a null line. The other disjunct of
`Carrier` would have rank two but a rank-three certificate. -/
theorem realCanon_zero_iff (S : Space E) : RealCanon (associated G) 0 S ↔
    finrank ℝ S = 1 ∧ ∀ b ∈ S, G b = 0 := by
  have hs : LinearMap.BilinForm.IsSymm (associated G) := ⟨associated_isSymm ℝ G⟩
  constructor
  · rintro (⟨hn, hd⟩ | ⟨⟨H⟩, hd⟩)
    · exact ⟨hd, fun b hb ↦ (associated_eq_self_apply ℝ G b).symm.trans (hn b hb b hb)⟩
    · have hl := H.finrank_range_ge (QuadricCore.restrict_symm _ hs _)
      have hu := (LinearMap.BilinForm.restrict (associated G) S).finrank_range_le
      omega
  · rintro ⟨hd, hq⟩
    exact Or.inl ⟨QuadricCore.totallyNull_of_nulls hs (fun b hb ↦ (associated_eq_self_apply ℝ G b).trans (hq b hb)), hd⟩

variable {B R : ℕ} {X : Finset (Space (Dual ℝ E))} {Y : Finset (Space E)}

/-- The `TermClaim` point-input API. In the slack Witt case one still needs to restrict
to the red lines nonvanishing on the radical; admissibility alone need not imply this.
No discarded radical-blue or radical-annihilating-red incidence is asserted covered. -/
theorem exists_of_good_witt (ha : 2 ≤ a) (hr : 0 < finrank ℝ G.radical)
    (hX : Good LinearCarrier a 0 R X) (hY : Good (RealCanon (associated G)) B 0 R Y)
    (hA : Admissible .witt a B G X) (hx : ∀ U ∈ X, ¬ U ≤ G.radical.dualAnnihilator)
    (hy : ∀ S ∈ Y, ¬ S ≤ G.radical) : ∃ D : Charts G a, OnFinsets D X Y := by
  have hb (S) (hS : S ∈ Y) := (realCanon_zero_iff G S).mp (hY.mem_carrier S hS)
  exact exists_finset_charts G ha (hA.1.trans (min_le_left ..)) (hA.1.trans (min_le_right ..)) hr X Y
    hX.mem_carrier (fun S hS ↦ (hb S hS).1) hx (fun S hS ↦ (hb S hS).2) hy

/-- At the Witt boundary the necessary red condition is supplied by `Admissible` itself. -/
theorem exists_of_good_witt_boundary (ha : 2 ≤ a) (hr : 0 < finrank ℝ G.radical)
    (hX : Good LinearCarrier a 0 R X) (hY : Good (RealCanon (associated G)) B 0 R Y)
    (hA : Admissible .witt a B G X) (hw : min (sigPos G) (sigNeg G) = a)
    (hy : ∀ S ∈ Y, ¬ S ≤ G.radical) : ∃ D : Charts G a, OnFinsets D X Y :=
  exists_of_good_witt G ha hr hX hY hA (hA.2.resolve_left (not_lt.mpr hw.le)) hy

end GoodInputs
end Erdos1083.MatrixTransport5
