import Submission.StudyMoment
import Submission.PolynomialPackets
import Submission.SphericalPhysical

/-! # Physical inputs to the three-dimensional projected point rank

The labels remain the original ordered pairs, even when using a Witt chart. `a` denotes
source and `b` denotes target; the polynomial variables are ordered *target, source*.
There is no independence hypothesis on projected rows or on the two clouds jointly.
-/
noncomputable section
open scoped BigOperators
attribute [local instance low] Classical.propDecidable

namespace Erdos1083.MotionMoment3
open MvPolynomial PolynomialPackets SphericalCoordinates StudyPackets

/-- Mass, intrinsic interpolation, and the size bound on every pairwise null subcloud. -/
structure PointReady {Z : Type*} (a b : Z → Fin 3 → ℝ) (C : Finset Z) (D q : ℕ) : Prop where
  mass : C.card ≤ D^3
  deltas : ∀ i : C, ∃ p : MvPolynomial (Fin 3 ⊕ Fin 3) ℝ, p.totalDegree ≤ q*D ∧
    ∀ j : C, eval (Sum.elim (b j.val) (a j.val)) p = if i.val = j.val then 1 else 0
  nulls : ∀ T ⊆ C, (∀ i ∈ T, ∀ j ∈ T,
    (∑ l, (a i l - a j l)^2) = ∑ l, (b i l - b j l)^2) → T.card ≤ D^2

namespace PointReady
variable {Z : Type*} {a b : Z → Fin 3 → ℝ} {C C' : Finset Z} {D q q' : ℕ}

/-- Restriction is on the original tags; no interpolation on an ambient product is required. -/
theorem restrict (h : PointReady a b C D q) (hs : C' ⊆ C) : PointReady a b C' D q where
  mass := (Finset.card_le_card hs).trans h.mass
  deltas i := by
    obtain ⟨p,hD,hp⟩ := h.deltas ⟨i.val, hs i.property⟩
    exact ⟨p,hD,fun j => hp ⟨j.val, hs j.property⟩⟩
  nulls T ht := h.nulls T (ht.trans hs)

/-- Pull back along an injective relabeling, including the null bound on every subcloud. -/
theorem comap {W : Type*} (e : W ↪ Z) (A : Finset W) (h : PointReady a b (A.map e) D q) :
    PointReady (a ∘ e) (b ∘ e) A D q where
  mass := by simpa only [Finset.card_map] using h.mass
  deltas i := by
    obtain ⟨p,hd,he⟩ := h.deltas ⟨e i.val,Finset.mem_map_of_mem e i.property⟩
    refine ⟨p,hd,fun j => ?_⟩
    simpa only [Function.comp_apply,e.injective.eq_iff] using he ⟨e j.val,Finset.mem_map_of_mem e j.property⟩
  nulls T ht hnull := by
    have hh := h.nulls (T.map e) (Finset.map_subset_map.mpr ht) (by
      rintro _ hi _ hj
      obtain ⟨i,hiT,rfl⟩ := Finset.mem_map.mp hi
      obtain ⟨j,hjT,rfl⟩ := Finset.mem_map.mp hj
      exact hnull i hiT j hjT)
    simpa only [Finset.card_map] using hh

theorem mono_degree (h : PointReady a b C D q) (hq : q ≤ q') : PointReady a b C D q' where
  mass := h.mass
  deltas i := by
    obtain ⟨p,hD,hp⟩ := h.deltas i
    exact ⟨p,hD.trans (Nat.mul_le_mul_right D hq),hp⟩
  nulls := h.nulls

/-- The native f278 packet predicate on the intrinsic, target-first labels. -/
theorem asDeltas (h : PointReady a b C D q) :
    Deltas (fun z => Sum.elim (b z) (a z)) (q*D) C := by
  intro i
  obtain ⟨p,hd,he⟩ := h.deltas i
  exact ⟨p,hd,fun j => by simpa only [eq_comm (a := i.val) (b := j.val)] using he j⟩

/-- Map the coefficients and the sites along the *same* embedding. A composite in a field
 tower can be passed directly, without installing another algebra instance. The tag equality
 decision in the output is the caller's (e.g. the product decision on physical pairs). -/
theorem mapDeltas [DecidableEq Z] (h : PointReady a b C D q) {F : Type*} [Field F] (μ : ℝ →+* F) (i : C) :
    ∃ p : MvPolynomial (Fin 3 ⊕ Fin 3) F, p.totalDegree ≤ q*D ∧ ∀ j : C,
      eval (μ ∘ Sum.elim (b j.val) (a j.val)) p = if i.val = j.val then 1 else 0 := by
  obtain ⟨p,hd,he⟩ := h.deltas i
  refine ⟨map μ p,(ProjectiveTransport.totalDegree_map_le μ p).trans hd,?_⟩
  intro j; rw [← map_eval, he j]
  by_cases e : i.val = j.val <;> simp [e]

/-- A null equality proved in the coefficient field extension reflects to a real one. -/
theorem nullsMap (h : PointReady a b C D q) {F : Type*} [Field F] (μ : ℝ →+* F)
    (T : Finset Z) (ht : T ⊆ C) (hn : ∀ i ∈ T, ∀ j ∈ T,
      (∑ l, (μ (a i l) - μ (a j l))^2) = ∑ l, (μ (b i l) - μ (b j l))^2) :
    T.card ≤ D^2 := by
  apply h.nulls T ht
  intro i hi j hj
  exact μ.injective (by simpa only [map_sum,map_pow,map_sub] using hn i hi j hj)

/-- The selector family over any field extension, in the evaluation-row-first convention. -/
theorem familyOver [DecidableEq Z] (h : PointReady a b C D q) (F : Type*) [Field F] [Algebra ℝ F] :
    ∃ p : C → MvPolynomial (Fin 3 ⊕ Fin 3) F, (∀ j, (p j).totalDegree ≤ q*D) ∧ ∀ i j : C,
      eval (algebraMap ℝ F ∘ Sum.elim (b i.val) (a i.val)) (p j) =
        if i.val = j.val then 1 else 0 := by
  choose p hd he using h.mapDeltas (algebraMap ℝ F)
  exact ⟨p,hd,fun i j => by simpa only [eq_comm (a := j.val) (b := i.val)] using he j i⟩
end PointReady

/- Shared finite geometry -/

private theorem product_mass {A B : Type*} {X : Finset A} {Y : Finset B} {C : Finset (A × B)}
    {D : ℕ} (hx : X.card^2 ≤ D^3) (hy : Y.card^2 ≤ D^3) (hc : C ⊆ X ×ˢ Y) : C.card ≤ D^3 := by
  have h := Finset.card_le_card hc
  rw [Finset.card_product] at h
  rcases le_total X.card Y.card with hl | hr
  · exact h.trans ((Nat.mul_le_mul_right _ hl).trans (by simpa only [sq] using hy))
  · exact h.trans ((Nat.mul_le_mul_left _ hr).trans (by simpa only [sq] using hx))

private theorem endpoint_card {n D : ℕ} (hD : 0 < D) (h : n^2 ≤ D^3) : n ≤ D^2 := by
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  calc n^2 ≤ D^3 := h
       _ ≤ D^4 := Nat.pow_le_pow_right hD (by decide)
       _ = (D^2)^2 := by ring

/-- A chord clique projects injectively to its *physical* first endpoint. This needs no
 geometric realization of the null relation as a motion. -/
private theorem card_of_chords {V : Type*} [MetricSpace V] {X Y : Finset V} {T : Finset (V × V)}
    (ht : T ⊆ X ×ˢ Y) (h : ∀ i ∈ T, ∀ j ∈ T, dist i.1 j.1 = dist i.2 j.2) : T.card ≤ X.card := by
  apply Finset.card_le_card_of_injOn Prod.fst (fun _ hi => (Finset.mem_product.mp (ht hi)).1)
  intro i hi j hj he
  exact Prod.ext he (dist_eq_zero.mp (by rw [← h i hi j hj, he, dist_self]))

/-- f215's split positive/negative evaluation predicate and f278's tag-indexed one are
 equivalent on the original labels, regardless of chart injectivity. -/
private theorem selects_iff_deltas {A σ K : Type*} [Field K] (z : A → σ → K) (X : Finset A) (D : ℕ) :
    Selects z X D ↔ Deltas z D X := by
  constructor
  · intro hs i
    obtain ⟨p,hd,h1,h0⟩ := hs i.val i.property
    refine ⟨p,hd,fun j => ?_⟩
    by_cases e : j.val = i.val
    · simpa [e] using h1
    · simpa [e] using h0 j.val j.property e
  · intro hs x hx
    obtain ⟨p,hd,he⟩ := hs ⟨x,hx⟩
    exact ⟨p,hd,by simpa using he ⟨x,hx⟩,fun y hy hn => by simpa [hn] using he ⟨y,hy⟩⟩

private theorem selects_product {A B σ τ K : Type*} [Field K] {x : A → σ → K} {y : B → τ → K}
    {X : Finset A} {Y : Finset B} {C : Finset (A × B)} {m n : ℕ}
    (hx : Selects x X m) (hy : Selects y Y n) (hc : C ⊆ X ×ˢ Y) :
    Selects (fun z : A × B => Sum.elim (y z.2) (x z.1)) C (m+n) := by
  intro i hi
  obtain ⟨hix,hiy⟩ := Finset.mem_product.mp (hc hi)
  obtain ⟨f,hf,hf1,hf0⟩ := hx _ hix
  obtain ⟨g,hg,hg1,hg0⟩ := hy _ hiy
  refine ⟨rename Sum.inr f * rename Sum.inl g,(totalDegree_mul _ _).trans
    (Nat.add_le_add ((totalDegree_rename_le _ _).trans hf) ((totalDegree_rename_le _ _).trans hg)),?_,?_⟩
  · rw [map_mul,eval_rename,eval_rename]
    change eval (x i.1) f * eval (y i.2) g = 1
    simp [hf1,hg1]
  · intro j hj hji
    obtain ⟨hjx,hjy⟩ := Finset.mem_product.mp (hc hj)
    rw [map_mul,eval_rename,eval_rename]
    change eval (x j.1) f * eval (y j.2) g = 0
    by_cases ex : j.1 = i.1
    · exact mul_eq_zero_of_right _ (hg0 _ hjy (fun ey => hji (Prod.ext ex ey)))
    · exact mul_eq_zero_of_left (hf0 _ hjx ex) _

private theorem real_tests {Z : Type*} {a b : Z → Fin 3 → ℝ} {C : Finset Z} {D q : ℕ}
    (h : Selects (fun z => Sum.elim (b z) (a z)) C (q*D)) (i : C) :
    ∃ p : MvPolynomial (Fin 3 ⊕ Fin 3) ℝ, p.totalDegree ≤ q*D ∧ ∀ j : C,
      eval (Sum.elim (b j.val) (a j.val)) p = if i.val = j.val then 1 else 0 := by
  obtain ⟨p,hd,he⟩ := (selects_iff_deltas _ _ _).mp h i
  exact ⟨p,hd,fun j => by simpa only [eq_comm (a := j.val) (b := i.val)] using he j⟩

/-- Actual Euclidean endpoint tuples need only the product of the two tests, of degree `2D`. -/
theorem euPointReady {D : ℕ} (hD : 0 < D) {X Y : Finset Euclidean3}
    (hx : Deltas (fun x : Euclidean3 => x.ofLp) D X) (nx : X.card^2 ≤ D^3)
    (hy : Deltas (fun y : Euclidean3 => y.ofLp) D Y) (ny : Y.card^2 ≤ D^3)
    (C : Finset (Euclidean3 × Euclidean3)) (hc : C ⊆ X ×ˢ Y) :
    PointReady (fun z : Euclidean3 × Euclidean3 => z.1.ofLp) (fun z => z.2.ofLp) C D 2 := by
  refine ⟨product_mass nx ny hc, ?_, fun T ht hn => ?_⟩
  · apply real_tests (a := fun z : Euclidean3 × Euclidean3 => z.1.ofLp) (b := fun z => z.2.ofLp)
      (C := C) (D := D) (q := 2)
    simpa only [two_mul] using selects_product ((selects_iff_deltas _ _ _).mpr hx)
      ((selects_iff_deltas _ _ _).mpr hy) hc
  · apply (card_of_chords (ht.trans hc) ?_).trans (endpoint_card hD nx)
    intro i hi j hj
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [dist_eq_norm,dist_eq_norm,EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq]
    exact hn i hi j hj

/-- f215 uses source first. Swapping the two polynomial variable blocks, and nothing else,
 makes its normalized Witt chart coincide with the P15 target-first chart. -/
theorem witt_pack_swap (R : Frame 3) (p : Euclidean4 × Euclidean4) :
    (Sum.elim (wittTarget R R p) (wittSource R R p)) ∘ Sum.swap = pairPoint R p := by
  funext j; cases j <;> rfl

/-- Nullness in the P15 intrinsic coordinates is equality of the *original* physical chords. -/
theorem witt_null_iff_chord {P : Finset Euclidean4} (hp : UnitCloud P) {R : Frame 3} (hr : Good R P)
    {i j : Euclidean4 × Euclidean4} (hi : i ∈ P ×ˢ P) (hj : j ∈ P ×ˢ P) :
    ((∑ l, (wittSource R R i l - wittSource R R j l)^2) =
      ∑ l, (wittTarget R R i l - wittTarget R R j l)^2) ↔ dist i.1 j.1 = dist i.2 j.2 := by
  rw [chord_iff_null hp hr hi hj, WittStereographic.flatQuad, sub_eq_zero, B_apply, B_apply]
  simp only [sq]; rfl

/-- A pre-existing Good frame for the pairs can be entirely unrelated to the physical
 site frame(s). The output uses the P15 Witt tuples on the original pairs. -/
theorem sphPointReadyAt {P X Y : Finset Euclidean4} (hp : UnitCloud P) {R : Frame 3} (hr : Good R P)
    (S U : Frame 3) (hX : X ⊆ P) (hY : Y ⊆ P)
    (hS : ∀ x ∈ X, S x 0 ≠ 0) (hU : ∀ y ∈ Y, U y 0 ≠ 0) {D : ℕ} (hD : 0 < D)
    (hx : Deltas (site S) D X) (nx : X.card^2 ≤ D^3)
    (hy : Deltas (site U) D Y) (ny : Y.card^2 ≤ D^3)
    (C : Finset (Euclidean4 × Euclidean4)) (hc : C ⊆ X ×ˢ Y) :
    PointReady (wittSource R R) (wittTarget R R) C D 4 := by
  have hsel := selects_pair hp hX hY hr S U hS hU ((selects_iff_deltas _ _ _).mpr hx)
    ((selects_iff_deltas _ _ _).mpr hy) C hc
  refine ⟨product_mass nx ny hc, ?_, fun T ht hnull => ?_⟩
  · intro i
    obtain ⟨p,hd,he⟩ := (selects_iff_deltas _ _ _).mp hsel i
    refine ⟨rename Sum.swap p,(totalDegree_rename_le _ p).trans (by omega),fun j => ?_⟩
    rw [eval_rename,witt_pack_swap,he j,eq_comm (a := j.val) (b := i.val)]
  · apply (card_of_chords (ht.trans hc) ?_).trans (endpoint_card hD nx)
    have hm {i} (hi : i ∈ T) : i ∈ P ×ˢ P := by
      obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp (hc (ht hi))
      exact Finset.mem_product.mpr ⟨hX h₁,hY h₂⟩
    exact fun i hi j hj => (witt_null_iff_chord hp hr (hm hi) (hm hj)).mp (hnull i hi j hj)

/-- On the antipode-free physical cloud used for the motion estimate, one pair frame works
 simultaneously for every subproduct, independently of the common gnomonic site frame `S`. -/
theorem sphPointReady {P : Finset Euclidean4} (hp : UnitCloud P) (hn : NoAntipodes P) :
    ∃ R : Frame 3, Good R P ∧ ∀ (S : Frame 3) (D : ℕ), 0 < D →
      ∀ X ⊆ P, (∀ x ∈ X, S x 0 ≠ 0) → Deltas (site S) D X → X.card^2 ≤ D^3 →
      ∀ Y ⊆ P, (∀ y ∈ Y, S y 0 ≠ 0) → Deltas (site S) D Y → Y.card^2 ≤ D^3 →
      ∀ C ⊆ X ×ˢ Y, PointReady (wittSource R R) (wittTarget R R) C D 4 := by
  obtain ⟨R,hR⟩ := exists_good P hp hn
  exact ⟨R,hR,fun S _ hD _ hX hS hx nx _ hY hU hy ny => sphPointReadyAt hp hR S S hX hY hS hU hD hx nx hy ny⟩

/-- Joint physical interface at a single degree constant `q = 4`, taking the f278 physical
 packet predicate on *each* local cloud, with the same gnomonic preframe on both sphere sides.
 The spherical witness is in the frame and denominator convention of `SphLocalRank`.
 In either geometry `C` can be the whole product, empty, or any correlated set of pairs. -/
theorem physicalPointReady :
    (∀ (D : ℕ), 0 < D → ∀ X : Finset Euclidean3, Deltas (fun x : Euclidean3 => x.ofLp) D X →
      X.card^2 ≤ D^3 → ∀ Y : Finset Euclidean3, Deltas (fun y : Euclidean3 => y.ofLp) D Y →
      Y.card^2 ≤ D^3 → ∀ C ⊆ X ×ˢ Y,
      PointReady (fun z : Euclidean3 × Euclidean3 => z.1.ofLp) (fun z => z.2.ofLp) C D 4) ∧
    (∀ (P : Finset Euclidean4), UnitCloud P → NoAntipodes P → ∀ S : Frame 3, (∀ x ∈ P, S x 0 ≠ 0) →
      ∃ L R : Frame 3, (∀ x ∈ P, ∀ y ∈ P, L x 0 + R y 0 ≠ 0) ∧ ∀ (D : ℕ), 0 < D →
      ∀ X ⊆ P, Deltas (site S) D X → X.card^2 ≤ D^3 →
      ∀ Y ⊆ P, Deltas (site S) D Y → Y.card^2 ≤ D^3 →
      ∀ C ⊆ X ×ˢ Y, PointReady (wittSource L R) (wittTarget L R) C D 4) := by
  constructor
  · exact fun _ hD _ hx nx _ hy ny C hc => (euPointReady hD hx nx hy ny C hc).mono_degree (by decide)
  · intro P hp hn S hs
    obtain ⟨R,hr,h⟩ := sphPointReady hp hn
    exact ⟨R,R,hr.pair,fun D hD X hX hx nx Y hY hy ny =>
      h S D hD X hX (fun x hx' => hs x (hX hx')) hx nx Y hY (fun y hy' => hs y (hY hy')) hy ny⟩

/- Independent pair frames, permitting even cross-antipodes between the two packets. -/

private theorem packet_noAntipodes {X : Finset Euclidean4} (S : Frame 3)
    (hs : ∀ x ∈ X, S x 0 ≠ 0) {D : ℕ} (hx : Deltas (site S) D X) : NoAntipodes X := by
  intro x hxx hnx
  have hn : -x ≠ x := by
    intro e
    have h := congrArg (fun z : Euclidean4 => S z 0) e
    simp only [map_neg, PiLp.neg_apply] at h
    exact hs x hxx (by linarith)
  have es : site S (-x) = site S x := by ext j; simp [site]
  obtain ⟨p,_,h1,h0⟩ := (selects_iff_deltas _ _ _).mpr hx x hxx
  simpa [es,h1] using h0 (-x) hnx hn

open scoped Quaternion in
/-- Reframe the target independently of the source to avoid finitely many crossed
 antipodalities. The real parameter is recovered from a unit quaternion by `imI / re`. -/
private theorem avoid_cross_antipodes (X Y : Finset Euclidean4) (hY : UnitCloud Y) :
    ∃ K : Frame 3, ∀ x ∈ X, ∀ y ∈ Y, K y ≠ -x := by
  classical
  let bad (z : Euclidean4 × Euclidean4) := quatFour (-z.1) * (quatFour z.2)⁻¹
  let slope (q : ℍ) := q.imI / q.re
  obtain ⟨t,ht⟩ := Infinite.exists_notMem_finset ((X ×ˢ Y).image (slope ∘ bad))
  let v : ℍ := ⟨1,t,0,0⟩
  have hv : v ≠ 0 := fun h => one_ne_zero (congrArg (fun z : ℍ => z.re) h)
  let u := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by simp [u,norm_smul,hv]
  have hu' : u ≠ 0 := by intro he; simp [he] at hu
  let Q : ℍ ≃ₗᵢ[ℝ] ℍ := {
    toLinearEquiv := Units.mulLeftLinearEquiv ℝ ℍ (Units.mk0 u hu')
    norm_map' z := by change ‖u*z‖ = ‖z‖; rw [norm_mul, hu, one_mul] }
  let K := (quatFour.trans Q).trans quatFour.symm
  have hs : slope u = t := by
    change (‖v‖⁻¹*t)/(‖v‖⁻¹*1) = t
    field_simp [norm_ne_zero_iff.mpr hv]
  refine ⟨K,fun x hx y hy h => ?_⟩
  have hy0 : quatFour y ≠ 0 := by
    intro he; have hh := congrArg norm he; simp [hY y hy] at hh
  have he : u*quatFour y = quatFour (-x) := by
    change Q (quatFour y) = quatFour (-x)
    simpa only [K,LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.apply_symm_apply] using congrArg quatFour h
  have heb : bad (x,y) = u := by
    change quatFour (-x) * (quatFour y)⁻¹ = u
    rw [← he,mul_assoc,mul_inv_cancel₀ hy0,mul_one]
  exact ht (Finset.mem_image.mpr ⟨(x,y),Finset.mem_product.mpr ⟨hx,hy⟩,(congrArg slope heb).trans hs⟩)

/-- Fully local spherical version: only the original unit sites, chart openness, separate
 packet interpolants and size bounds are required. In particular `X ∪ Y` need *not* be
 antipode-free. A single pair `(L,R)` (chosen before `C`) works for the whole product.
 The target reorientation is internal to the proof: both packet predicates use the given `S`,
 and the final coordinates and all tests are on the original ordered labels. -/
theorem sphLocalPointReady {X Y : Finset Euclidean4} (huX : UnitCloud X) (huY : UnitCloud Y)
    (S : Frame 3) (hSx : ∀ x ∈ X, S x 0 ≠ 0) (hSy : ∀ y ∈ Y, S y 0 ≠ 0)
    {D : ℕ} (hD : 0 < D) (hx : Deltas (site S) D X) (nx : X.card^2 ≤ D^3)
    (hy : Deltas (site S) D Y) (ny : Y.card^2 ≤ D^3) :
    ∃ L R : Frame 3, (∀ x ∈ X, ∀ y ∈ Y, L x 0 + R y 0 ≠ 0) ∧
      ∀ C ⊆ X ×ˢ Y, PointReady (wittSource L R) (wittTarget L R) C D 4 := by
  classical
  obtain ⟨K,hK⟩ := avoid_cross_antipodes X Y huY
  let e : Euclidean4 ↪ Euclidean4 := K.toLinearEquiv.toEquiv.toEmbedding
  let Y' := Y.map e
  let P := X ∪ Y'
  let U := K.symm.trans S
  have sx : X ⊆ P := Finset.subset_union_left
  have sy : Y' ⊆ P := Finset.subset_union_right
  have hY' {y} (hy' : y ∈ Y) : e y ∈ Y' := Finset.mem_map_of_mem e hy'
  have hup : UnitCloud P := by
    intro p h
    rcases Finset.mem_union.mp h with ha | hb
    · exact huX p ha
    · obtain ⟨y,hyy,rfl⟩ := Finset.mem_map.mp hb
      exact (K.norm_map y).trans (huY y hyy)
  have hnp : NoAntipodes P := by
    intro p hp hnp
    rcases Finset.mem_union.mp hp with ha | hb
    · rcases Finset.mem_union.mp hnp with hc | hd
      · exact packet_noAntipodes S hSx hx p ha hc
      · obtain ⟨y,hyy,h⟩ := Finset.mem_map.mp hd
        exact hK p ha y hyy h
    · obtain ⟨y,hyy,rfl⟩ := Finset.mem_map.mp hb
      rcases Finset.mem_union.mp hnp with hc | hd
      · exact hK (-(e y)) hc y hyy (neg_neg _).symm
      · obtain ⟨z,hz,he⟩ := Finset.mem_map.mp hd
        have he' : z = -y := K.injective (he.trans (map_neg K y).symm)
        exact packet_noAntipodes S hSy hy y hyy (he' ▸ hz)
  obtain ⟨L,hL⟩ := exists_good P hup hnp
  have hupen : ∀ y ∈ Y', U y 0 ≠ 0 := by
    intro y h
    obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp h
    change S (K.symm (K z)) 0 ≠ 0
    simpa only [LinearIsometryEquiv.symm_apply_apply] using hSy z hz
  have hsite (y : Euclidean4) : site U (e y) = site S y := by
    change site (K.symm.trans S) (K y) = _
    simp [site]
  have hsel : Deltas (site U) D Y' := by
    intro i
    obtain ⟨y,hyy,ey⟩ := Finset.mem_map.mp i.property
    obtain ⟨p,hd,he⟩ := hy ⟨y,hyy⟩
    refine ⟨p,hd,fun j => ?_⟩
    obtain ⟨z,hz,ez⟩ := Finset.mem_map.mp j.property
    rw [← ey,← ez,hsite,e.injective.eq_iff]
    exact he ⟨z,hz⟩
  refine ⟨L,K.trans L,fun x hxx y hyy => hL.pair x (sx hxx) (e y) (sy (hY' hyy)),fun C hc => ?_⟩
  let ρ := (Function.Embedding.refl Euclidean4).prodMap e
  have hc' : C.map ρ ⊆ X ×ˢ Y' := by
    intro p hp
    obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨zx,zy⟩ := Finset.mem_product.mp (hc hz)
    exact Finset.mem_product.mpr ⟨zx,hY' zy⟩
  have hh := sphPointReadyAt hup hL S U sx sy hSx hupen hD hx nx hsel
    (by simpa only [Y',Finset.card_map] using ny) (C.map ρ) hc'
  exact hh.comap ρ C

/-- The joint `q=4` conclusion without any conditions on an ambient parent cloud. -/
theorem localPointReady (D : ℕ) (hD : 0 < D) :
    (∀ X Y : Finset Euclidean3, Deltas (fun x : Euclidean3 => x.ofLp) D X → X.card^2 ≤ D^3 →
      Deltas (fun y : Euclidean3 => y.ofLp) D Y → Y.card^2 ≤ D^3 → ∀ C ⊆ X ×ˢ Y,
      PointReady (fun z : Euclidean3 × Euclidean3 => z.1.ofLp) (fun z => z.2.ofLp) C D 4) ∧
    (∀ (S : Frame 3) (X Y : Finset Euclidean4), UnitCloud X → UnitCloud Y →
      (∀ x ∈ X, S x 0 ≠ 0) → (∀ y ∈ Y, S y 0 ≠ 0) → Deltas (site S) D X → X.card^2 ≤ D^3 →
      Deltas (site S) D Y → Y.card^2 ≤ D^3 → ∃ L R : Frame 3,
      (∀ x ∈ X, ∀ y ∈ Y, L x 0 + R y 0 ≠ 0) ∧
      ∀ C ⊆ X ×ˢ Y, PointReady (wittSource L R) (wittTarget L R) C D 4) :=
  ⟨fun X Y hx nx => physicalPointReady.1 D hD X hx nx Y,
   fun S _ _ huX huY hSx hSy => sphLocalPointReady huX huY S hSx hSy hD⟩

end Erdos1083.MotionMoment3
