import Submission.WittMotionBridge
import Submission.ExceptionalEuclidean

/-! # Actual spherical occupancy of exceptional maximal-null planes in the shifted frame

A stationary complex plane can specialize to very few real points. No real defining
ideal, span, smoothness or genericity is assumed here. The real split-geometry plane
supplier is applied to the actual chart labels, and only then is the resulting chart
motion lifted to a spherical graph. Fixed changes of parity on either end and nonzero
individual radial normalizations are included.
-/

namespace Erdos1083.SphericalExceptional

open SphericalCoordinates WittPivot WittPivot.Plane ExceptionalCover MvPolynomial

variable {d : ℕ} {k : Type*} [Field k] [CharZero k] [Algebra k ℂ]

abbrev Tag (d : ℕ) := E (d+1) × E (d+1)
abbrev OMap (d : ℕ) := E d ≃ₗᵢ[ℝ] E d

/-- Arbitrary fixed orientation isometries at the two chart ends, including a target flip. -/
noncomputable def dataPair (R : Frame d) (L M : OMap d) (p : Tag d) : E d × E d :=
  (L (src R p),M (dst R p))

/-- These are the original physical graph hits, not motions on `Fin d`-tuples. -/
noncomputable def act (H : Frame d) (x : E (d+1)) : E (d+1) := H x

theorem physical_graph {P : Finset (E (d+1))} (hp : UnitCloud P) {R : Frame d} (hg : Good R P)
    (L M : OMap d) (W : Plane k (Fin d)) {Z : Finset (Tag d)} (hZ : Z ⊆ P×ˢP)
    (h : ∀ q∈Z, W.Rel (realTuple (dataPair R L M q).1) (realTuple (dataPair R L M q).2)) :
    ∃ H : Frame d, ∀ q∈Z, Hits act H q := by
  let A := dataPair R L M '' (Z : Set (Tag d))
  obtain ⟨g,hg'⟩ := W.exists_real_motion (A := A) (by rintro z ⟨q,hq,rfl⟩; exact h q hq)
  let G : AffMotion d := (L.toAffineIsometryEquiv.trans g).trans M.symm.toAffineIsometryEquiv
  refine ⟨liftMotion R G, fun q hq => (liftMotion_matches hp hg G (hZ hq)).mpr ?_⟩
  have he : g (L (src R q)) = M (dst R q) := hg' _ ⟨q,hq,rfl⟩
  change M.symm (g (L (src R q))) = dst R q
  rw [he, M.symm_apply_apply]

/-- An arbitrary tagged subproduct on a physical stationary component costs no more than
one endpoint marginal; it need not be the entire product. -/
theorem physical_occupancy {P : Finset (E (d+1))} (hp : UnitCloud P) {R : Frame d} (hg : Good R P)
    (L M : OMap d) (W : Plane k (Fin d)) {A B : Finset (E (d+1))} (ha : A ⊆ P) (hb : B ⊆ P)
    {Z : Finset (Tag d)} (hZ : Z ⊆ A×ˢB)
    (h : ∀ q∈Z, W.Rel (realTuple (dataPair R L M q).1) (realTuple (dataPair R L M q).2)) :
    Z.card ≤ min A.card B.card := by
  have hZ' := hZ.trans (Finset.product_subset_product ha hb)
  obtain ⟨H,hH⟩ := physical_graph hp hg L M W hZ' h
  apply le_min (card_le_source hZ (act:=act) ⟨H,hH⟩)
  apply Finset.card_le_card_of_injOn Prod.snd
  · intro q hq; exact (Finset.mem_product.mp (hZ hq)).2
  · intro q hq p hq' he
    exact Prod.ext (H.injective ((hH _ hq).trans (he.trans (hH _ hq').symm))) he

/-- Charted anchored directions with arbitrary fixed rotations and an arbitrary
per-label nonzero normalization factor. -/
noncomputable def diffPair (R : Frame d) (L M : OMap d) (p q : Tag d) : E d × E d :=
  dataPair R L M q - dataPair R L M p

/-- A simultaneous genuine spherical motion for a whole angular bag of an exceptional
plane. The red pin belongs to the same motion graph, as required to remove high covers. -/
theorem anchored_graph {P : Finset (E (d+1))} (hp : UnitCloud P) {R : Frame d} (hg : Good R P)
    (L M : OMap d) (W : Plane k (Fin d)) {p : Tag d} (ha : p∈P×ˢP) {Z : Finset (Tag d)} (hZ : Z⊆P×ˢP)
    (s : Tag d → ℝ) (hs : ∀ q∈Z, s q ≠ 0) (h₀ : W.Rel (0:Fin d → ℂ) 0)
    (h : ∀ q∈Z, W.Rel (realTuple (s q • (diffPair R L M p q).1)) (realTuple (s q • (diffPair R L M p q).2))) :
    ∃ H : Frame d, Hits act H p ∧ ∀ q∈Z, Hits act H q := by
  let D := fun q : Tag d => s q • diffPair R L M p q
  obtain ⟨Q,hQ⟩ := W.exists_real_orthogonal h₀ (A := D '' (Z : Set (Tag d)))
    (by rintro z ⟨q,hq,rfl⟩; exact h q hq)
  let O := (L.trans Q).trans M.symm
  obtain ⟨hpin,hblue⟩ := lift_anchor_matches hp hg O ha
  refine ⟨liftMotion R (anchor R p O),hpin,fun q hq => (hblue q (hZ hq)).mpr ?_⟩
  have he := hQ _ ⟨q,hq,rfl⟩
  change Q (s q • (L (src R q) - L (src R p))) = s q • (M (dst R q) - M (dst R p)) at he
  rw [map_smul] at he
  have he' := smul_right_injective _ (hs _ hq) he
  change dst R q-dst R p = M.symm (Q (L (src R q-src R p)))
  apply M.injective
  rw [M.apply_symm_apply,map_sub,map_sub,he']

theorem angular_occupancy {P : Finset (E (d+1))} (hp : UnitCloud P) {R : Frame d} (hg : Good R P)
    (L M : OMap d) (W : Plane k (Fin d)) {p : Tag d} (ha : p∈P×ˢP)
    {High : Frame d → Prop} {T : ℕ} {Z : Finset (Tag d)} (hZ : Z ⊆ unhit P act High p)
    (hlo : ∀ H, ¬High H → mass P P (act H) ≤ T)
    (s : Tag d → ℝ) (hs : ∀ q∈Z, s q≠0) (h₀ : W.Rel (0:Fin d → ℂ) 0)
    (h : ∀ q∈Z, W.Rel (realTuple (s q • (diffPair R L M p q).1)) (realTuple (s q • (diffPair R L M p q).2))) :
    Z.card ≤ T :=
  card_le_of_unhit hZ hlo (anchored_graph hp hg L M W ha (fun _ hq => ((mem_unhit ..).mp (hZ hq)).1) s hs h₀ h)

section Shifted

open ExceptionalEuclidean (actualIDE genericIDE)

variable {C F J : Type*} [Field C] [Field F] [Field J] [Algebra k C] [Algebra ℂ C] [IsScalarTower k ℂ C]
  [Algebra C J] [Algebra k F] [Algebra F J] [Algebra k J] [IsScalarTower k F J] [IsScalarTower k C J]

/-- Terminal point bound with actual translated frame and shifted heavy-coordinate ideals. -/
theorem physical_of_shifted {P : Finset (E (d+1))} (hp : UnitCloud P) {R : Frame d} (hg : Good R P)
    (L M : OMap d) {x y : Fin d → F} (W : Plane k (Fin d)) (hW : W.Rel x y)
    {A B : Finset (E (d+1))} (ha : A ⊆ P) (hb : B ⊆ P) {Z : Finset (Tag d)} (hZ : Z ⊆ A×ˢB)
    (U : Matrix (Fin d) (Fin d) C) (c : Fin d → C)
    (h : ∀ q∈Z, genericIDE (L:=J) U c x y ≤ actualIDE U c (dataPair R L M q)) : Z.card ≤ min A.card B.card := by
  apply physical_occupancy hp hg L M W ha hb hZ
  intro q hq
  exact W.specialize hW (ChartOwnership.unframe_ownership (L:=J) (L':=C) U c x y _ _ (h q hq))

/-- Terminal exceptional angular bound with literally the same charted sample evaluation
ideals as in `ExceptionalEuclidean.angular_of_shifted`. Constancy of a whole line only
needs to be tested at real parameters `0` and `1` here. -/
theorem angular_of_shifted {P : Finset (E (d+1))} (hp : UnitCloud P) {R : Frame d} (hg : Good R P)
    (L M : OMap d) {x y : Fin d → F} (W : Plane k (Fin d)) (hW : W.Rel x y)
    {p : Tag d} (ha : p∈P×ˢP) {High : Frame d → Prop} {T : ℕ} {Z : Finset (Tag d)} (hZ : Z ⊆ unhit P act High p)
    (hlo : ∀ H, ¬ High H → mass P P (act H) ≤ T) (U : Matrix (Fin d) (Fin d) C) (c : Fin d → C)
    (s : Tag d → ℝ) (hs : ∀ q∈Z, s q ≠ 0)
    (h : ∀ q∈Z, ∀ t : ℝ, genericIDE (L:=J) U c x y ≤ actualIDE U c (t • s q • diffPair R L M p q)) :
    Z.card ≤ T := by
  classical
  have hrel (q) (hq : q∈Z) (t : ℝ) : let z := t • s q • diffPair R L M p q
      W.Rel (realTuple z.1) (realTuple z.2) :=
    W.specialize hW (ChartOwnership.unframe_ownership (L:=J) (L':=C) U c x y _ _ (h q hq t))
  by_cases hn : Z.Nonempty
  · obtain ⟨q,hq⟩ := hn
    apply angular_occupancy hp hg L M W ha hZ hlo s hs
    · have hh := hrel q hq 0
      have hz : realTuple (0 : E d) = 0 := funext fun i => by simp [realTuple]
      simpa only [zero_smul,Prod.fst_zero,Prod.snd_zero,hz] using hh
    · intro z hz
      simpa only [one_smul,Prod.smul_fst,Prod.smul_snd] using hrel z hz 1
  · simp [Finset.not_nonempty_iff_eq_empty.mp hn]

end Shifted

end Erdos1083.SphericalExceptional
