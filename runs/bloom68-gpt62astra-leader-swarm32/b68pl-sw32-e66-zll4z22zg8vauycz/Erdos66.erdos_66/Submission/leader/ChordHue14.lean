import Submission.BasisHue14
import Submission.NormHue16

/-! # A small palette for parabolic slope collisions

Package the coarse lift tag, digitwise tag, and one norm-block color per auxiliary embedding.
The natural-number encoding is independent of the input tangent label: the label affects
only the value of the norm-block color, not the cardinality of the palette. -/

namespace Erdos66.ChordHue
open Finset Erdos66.BasisHue Erdos66.DigitLift
noncomputable section

/-- Fixed finite-modulus data used to encode a normalized tangent, with an arbitrary constant-
cost coarse palette `E` and auxiliary reductions indexed by `J`. -/
structure Data (Z I J R E F : Type*) [Fintype I] [CommRing R] [Field F] where
  b : Module.Basis I ℤ R
  L : Z → R
  coarse : Z → E
  red : J → (R →+* F)
  C : ℕ
  B : ℕ
  W : ℕ
  K : ℕ
  m : ℕ
  hW : 0 < W
  hB : 0 < B
  hBW : B ≤ K*W
  width : 2*C < B^m
  bounded : ∀ z i, |b.repr (L z) i| ≤ C

variable {Z I J R E F : Type*} [Fintype I] [CommRing R] [Field F]

abbrev Palette (I J E F : Type*) (K m : ℕ) := E × (I → Fin m → Fin 2 × Fin K) × (J → F)

omit [Field F] in
theorem card_palette [DecidableEq I] [DecidableEq J] [Fintype J] [Fintype E] [Fintype F] (K m : ℕ) :
    Fintype.card (Palette I J E F K m) = Fintype.card E * (2*K)^(m*Fintype.card I) * Fintype.card F ^ Fintype.card J := by
  simp [Palette, pow_mul, mul_assoc]

variable (D : Data Z I J R E F)

/-- Shifted-coordinate digit vector seen by one auxiliary reduction. -/
def Data.vector (j : J) (z : Z) : Fin D.m → F := fun k ↦ digitVal D.b (D.red j) D.C D.B k (D.L z)

/-- Three-component hue using any fixed choice of norm-block color `N`. -/
def Data.color (N : F → (Fin D.m → F) → F) (u : F) (z : Z) : Palette I J E F D.K D.m :=
  (D.coarse z, digitHue I D.hW D.hB D.hBW D.m (shiftCoeffs D.b D.C (D.L z)), fun j ↦ N u (D.vector j z))

theorem Data.coarse_eq {N : F → (Fin D.m → F) → F} {u : F} {x y : Z}
    (h : D.color N u x = D.color N u y) : D.coarse x = D.coarse y := congrArg Prod.fst h

theorem Data.digit_eq {N : F → (Fin D.m → F) → F} {u : F} {x y : Z}
    (h : D.color N u x = D.color N u y) :
    digitHue I D.hW D.hB D.hBW D.m (shiftCoeffs D.b D.C (D.L x)) =
      digitHue I D.hW D.hB D.hBW D.m (shiftCoeffs D.b D.C (D.L y)) := congrArg (fun c ↦ c.2.1) h

theorem Data.norm_eq {N : F → (Fin D.m → F) → F} {u : F} {x y : Z}
    (h : D.color N u x = D.color N u y) (j : J) : N u (D.vector j x) = N u (D.vector j y) :=
  congrArg (fun c ↦ c.2.2 j) h

section NatCode
variable [Fintype E] [Fintype J] [Finite F]

/-- Cardinality in the natural-code API (commuting factors is deliberately left to `ac_rfl`). -/
def Data.size : ℕ := Fintype.card E * (2*D.K)^(D.m*Fintype.card I) * Nat.card F ^ Fintype.card J

/-- A natural-number code of the complete color. -/
def Data.tag (N : F → (Fin D.m → F) → F) (u : F) (z : Z) : ℕ := by
  classical
  letI := Fintype.ofFinite F
  exact (Fintype.equivFin (Palette I J E F D.K D.m) (D.color N u z)).val

theorem Data.tag_lt (N : F → (Fin D.m → F) → F) (u : F) (z : Z) : D.tag N u z < D.size := by
  classical
  let := Fintype.ofFinite F
  have h := (Fintype.equivFin _ (D.color N u z)).isLt
  simpa only [Data.tag, card_palette, Data.size, Nat.card_eq_fintype_card] using h

theorem Data.tag_eq_iff {N : F → (Fin D.m → F) → F} {u : F} {x y : Z} :
    D.tag N u x = D.tag N u y ↔ D.color N u x = D.color N u y := by
  classical
  let := Fintype.ofFinite F
  exact ⟨fun h ↦ (Fintype.equivFin _).injective (Fin.ext h), fun h ↦ congrArg (fun c ↦ (Fintype.equivFin _ c).val) h⟩

/-- Restricted-domain variant of `tag`, useful when an external contract requires a map into
`Fin D.size` rather than a separate natural-number bound. -/
def Data.finTag (N : F → (Fin D.m → F) → F) (u : F) (z : Z) : Fin D.size :=
  ⟨D.tag N u z, D.tag_lt N u z⟩

end NatCode

/-- A uniform choice of scalar norm-block color in odd characteristic. -/
def normBlock (F : Type*) [Field F] [Finite F] (ell : ℕ) [Fact ell.Prime] [CharP F ell] [NeZero (2:F)] (m : ℕ) :
    F → (Fin m → F) → F :=
  (Erdos66.NormHue.exists_vector_hue F ell (NeZero.ne _) m).choose

/-- Finite collision theorem for the complete, naturally encoded palette. Each colliding
slope comes with an ordered pair of tangent endpoints; `full` is obtained from the coarse
whole-lift tag and the modular chord identities. After choosing one base collision, all
other lift pairs give common lines in every auxiliary embedding and digit. Some embedding
has a nonzero digit difference at the base pair, so the norm-block root bound applies. -/
theorem Data.card_slope_collisions [Fintype E] [Fintype J] [Finite F] [NeZero (2:F)]
    (ell : ℕ) [Fact ell.Prime] [CharP F ell] (hBℓ : D.B ≤ ell)
    (hsep : ∀ r : R, (∀ j, D.red j r = 0) → ∀ i, (ell:ℤ) ∣ D.b.repr r i)
    {T : Type*} [Fintype T] (t0 : T) (x y : T → Z) (hbase : D.L (x t0) ≠ D.L (y t0))
    (u : T → F) (hu : Function.Injective u) (a : T → R) (lam : J → T → F) (s c d : F)
    (hs : s ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (hnz : ∀ j t, lam j t ≠ 0)
    (hscalar : ∀ j t, D.red j (a t) = d/lam j t)
    (heq : ∀ j t, u t*(1+c*(lam j t)^2) = s)
    (hsmall : ∀ t v, ((∑ i, |row D.b (a t0) v i|) + ∑ i, |row D.b (a t) v i|)*(D.W:ℤ) < D.B)
    (full : ∀ t, D.coarse (x t0) = D.coarse (y t0) → D.coarse (x t) = D.coarse (y t) →
      D.L (x t0) + D.L (y t0) = D.L (x t) + D.L (y t) ∧
      a t0 * (D.L (x t0) - D.L (y t0)) = a t * (D.L (x t) - D.L (y t)))
    (hcol : ∀ t, D.tag (normBlock F ell D.m) (u t) (x t) = D.tag (normBlock F ell D.m) (u t) (y t)) :
    Fintype.card T ≤ 4*Nat.sqrt D.m+3 := by
  classical
  let N := normBlock F ell D.m
  have hcol' (t : T) : D.color N (u t) (x t) = D.color N (u t) (y t) := D.tag_eq_iff.mp (hcol t)
  obtain ⟨j,k,hne⟩ := exists_digitVal_ne D.b D.red D.B D.m D.C D.hB D.width _ _ hbase
    (D.bounded _) (D.bounded _) (sep_of_coord_dvd D.b D.red hBℓ hsep)
  let tval := lam j
  let w : Fin D.m → F := fun k ↦ (D.vector j (x t0) k + D.vector j (y t0) k)/2
  let g : Fin D.m → F := fun k ↦ (D.vector j (x t0) k - D.vector j (y t0) k)/(2*tval t0)
  have hg : g ≠ 0 := by
    intro hz
    have h := congrFun hz k
    change (_-_) / (2*tval t0) = 0 at h
    exact hne (sub_eq_zero.mp ((div_eq_zero_iff.mp h).resolve_right (mul_ne_zero (NeZero.ne _) (hnz _ _))))
  have hvec (t : T) : D.vector j (x t) = w+tval t • g ∧ D.vector j (y t) = w-tval t • g := by
    obtain ⟨hm,hv⟩ := full t (D.coarse_eq (hcol' t0)) (D.coarse_eq (hcol' t))
    have hpt (k : Fin D.m) := common_digit_line D.b (D.red j) D.C D.K D.W D.B D.m D.hW D.hB D.hBW D.width
      (a t0) (a t) (D.L (x t0)) (D.L (y t0)) (D.L (x t)) (D.L (y t)) d (tval t0) (tval t) hd (hnz j t0) (hnz j t)
      (hscalar j t0) (hscalar j t) (D.bounded _) (D.bounded _) (D.bounded _) (D.bounded _)
      (hsmall t) (D.digit_eq (hcol' t0)) (D.digit_eq (hcol' t)) hm hv k
    exact ⟨funext (fun k ↦ (hpt k).2.2.1), funext (fun k ↦ (hpt k).2.2.2)⟩
  let A := univ.image tval
  let S := fun v : F ↦ s/(1+c*v^2)
  have hS (t : T) : S (tval t) = u t := by
    have hh : 1+c*tval t^2 ≠ 0 := by intro h; exact hs (by rw [← heq j t, show lam j t = tval t from rfl, h, mul_zero])
    exact (div_eq_iff hh).2 (heq j t).symm
  have htinj : Function.Injective tval := by
    intro t t' ht; apply hu; rw [←hS, ←hS t', ht]
  have ha := (Erdos66.NormHue.exists_vector_hue F ell (NeZero.ne _) D.m).choose_spec w g s c hg hs hc A S
  have hb := ha (by rintro v hv; rcases mem_image.mp hv with ⟨t,_,rfl⟩; rw [hS]; exact heq j t) (by
    rintro v hv; rcases mem_image.mp hv with ⟨t,_,rfl⟩
    rw [hS, ←(hvec t).1, ←(hvec t).2]
    exact D.norm_eq (hcol' t) j)
  simpa [A, card_image_of_injective _ htinj] using hb

end
end Erdos66.ChordHue
