import Submission.HueSpecial2
import Submission.HueRoots8

/-!
# Uniform orientation of a family of parabola collisions

Choose one pair of reference labels among colliders at a given target and layer. In the
main residue field every colliding pair and the reference pair determine a ratio in the
square table. This allows every normalized chord to be oriented on a common affine line.
In each auxiliary specialization the specialized parameters recover the slope labels.
-/

namespace Erdos66.HueCoeff
open Erdos66.PrimeHue

noncomputable section

/-- Current left/right label and reference left/right label, respectively. -/
abbrev Idx (I : Type) := (I × I) × (I × I)

variable {I : Type} (u : I → ℤ)

def ratioA (e : Idx I) : ℤ := u e.1.1 * u e.2.2
def ratioB (e : Idx I) : ℤ := u e.1.2 * u e.2.1

lemma ratioA_ne_zero (h : ∀ i, u i ≠ 0) (e : Idx I) : ratioA u e ≠ 0 := mul_ne_zero (h _) (h _)
lemma ratioB_ne_zero (h : ∀ i, u i ≠ 0) (e : Idx I) : ratioB u e ≠ 0 := mul_ne_zero (h _) (h _)

variable {u} {G : Finset (Idx I)} {K : Type*} [Field K]
abbrev PairTable (u : I → ℤ) (G : Finset (Idx I)) := Table (ratioA u) (ratioB u) G

private theorem ratio_iff {t U V U₀ V₀ : K} (hu : U ≠ 0) (hu₀ : U₀ ≠ 0) :
    t^2 * (V₀/U₀) = V/U ↔ t^2 * (U*V₀) = V*U₀ := by
  rw [div_eq_mul_inv, ←mul_assoc, ←div_eq_mul_inv, div_eq_div_iff hu₀ hu]
  ring_nf

/-- The displacement ratio from a noncentral reference root witnesses entry in the square mask. -/
theorem mem_pair_of_parQuad {e : Idx I} {S T x x₀ : K}
    (hmask : ∀ j, j ∈ G ↔ IsSquare (↑(ratioA u j) * ↑(ratioB u j) : K))
    (hu : (u e.1.1 : K) ≠ 0) (hu₀ : (u e.2.1 : K) ≠ 0)
    (hh : (u e.1.1 : K)+u e.1.2 = ↑(u e.2.1)+↑(u e.2.2))
    (hs : (u e.1.1 : K)+u e.1.2 ≠ 0)
    (hx : ParQuad (u e.1.1 : K) (u e.1.2) S T x) (hx₀ : ParQuad (u e.2.1 : K) (u e.2.2) S T x₀)
    (hn : x₀/(u e.2.1 : K) - S/((u e.1.1 : K)+u e.1.2) ≠ 0) : e ∈ G := by
  apply (hmask e).mpr
  simp only [ratioA, ratioB, Int.cast_mul]
  exact isSquare_product ((ratio_iff hu hu₀).mp (parQuad_ref_ratio hu hu₀ hh hs hx hx₀ hn))

/-- In every specialization the selected table multiplier has the correct squared ratio. -/
theorem Table.ratio_of_pair (A : PairTable u G) (π : A.M.R →+* K) (hD : (A.D : K) ≠ 0)
    {e : Idx I} (he : e ∈ G) (hu : (u e.1.1 : K) ≠ 0) (hu₀ : (u e.2.1 : K) ≠ 0) :
    A.lam π e ^ 2 * ((u e.2.2 : K)/u e.2.1) = (u e.1.2 : K)/u e.1.1 := by
  exact (ratio_iff hu hu₀).mpr (by simpa [ratioA, ratioB] using A.lam_sq π hD e he)

/-- Specializing a table at an auxiliary prime recovers the left-label identity for the
norm hue polynomial with a common `c = v₀ / u₀`. -/
theorem Table.label_identity (A : PairTable u G) (π : A.M.R →+* K) (hD : (A.D : K) ≠ 0)
    {e : Idx I} (he : e ∈ G) (hu : (u e.1.1 : K) ≠ 0) (hu₀ : (u e.2.1 : K) ≠ 0) :
    (u e.1.1 : K) * (1 + ((u e.2.2 : K)/u e.2.1)*(A.lam π e)^2) = (u e.1.1 : K)+u e.1.2 :=
  slope_of_ratio hu (A.ratio_of_pair π hD he hu hu₀)

/-- Membership and orientation of endpoints from a pair of distinct roots and a
noncentral reference. The orientation may reverse the pair but it preserves their hue match. -/
theorem Table.orient_pair (A : PairTable u G) (π : A.M.R →+* K) (hD : (A.D : K) ≠ 0)
    {e : Idx I} {S T x y x₀ : K}
    (hmask : ∀ j, j ∈ G ↔ IsSquare (↑(ratioA u j) * ↑(ratioB u j) : K))
    (hu : (u e.1.1 : K) ≠ 0) (hu₀ : (u e.2.1 : K) ≠ 0)
    (hh : (u e.1.1 : K)+u e.1.2 = ↑(u e.2.1)+↑(u e.2.2)) (hs : (u e.1.1 : K)+u e.1.2 ≠ 0)
    (hx : ParQuad (u e.1.1 : K) (u e.1.2) S T x) (hy : ParQuad (u e.1.1 : K) (u e.1.2) S T y)
    (hxy : x ≠ y) (hx₀ : ParQuad (u e.2.1 : K) (u e.2.2) S T x₀)
    (hn : x₀/(u e.2.1 : K) - S/((u e.1.1 : K)+u e.1.2) ≠ 0) :
    let w := S / ((u e.1.1 : K)+u e.1.2)
    let g := x₀ / (u e.2.1 : K) - w
    let d := A.lam π e * g
    e ∈ G ∧ ((x / (u e.1.1 : K) = w+d ∧ y / (u e.1.1 : K) = w-d) ∨
             (y / (u e.1.1 : K) = w+d ∧ x / (u e.1.1 : K) = w-d)) := by
  dsimp only
  have he := mem_pair_of_parQuad (e:=e) hmask hu hu₀ hh hs hx hx₀ hn
  exact ⟨he, parQuad_oriented hu hu₀ hh hs hx hy hxy hx₀ (A.ratio_of_pair π hD he hu hu₀)⟩

/-- After applying the scaled inverse multiplier all oriented differences are the same. -/
theorem Table.scaled_chord {J : Type} {a b : J → ℤ} {G : Finset J} (A : Table a b G)
    (π : A.M.R →+* K) (hD : (A.D : K) ≠ 0) (e : J) (w g : K) :
    π (A.V e) * ((w + A.lam π e*g) - (w - A.lam π e*g)) = (A.D : K)*g := by
  rw [←A.lam_invId π hD e]; ring

/-- Index comparing a candidate pair with the chosen reference pair. -/
abbrev cmpIdx {Z : Type*} (i j : Z → I) (z r : Z) : Idx I := ((i z,j z), (i r,j r))

/-- Simultaneously orient a whole family of distinct-root hue collisions. The hue function
`H` is applied to normalized coordinates `x / uᵢ`, so the endpoints on the common line
are exactly the arguments at which the hues match. -/
theorem Table.orient_family (A : PairTable u G) (π : A.M.R →+* K) (hD : (A.D : K) ≠ 0)
    (hmask : ∀ e, e ∈ G ↔ IsSquare (↑(ratioA u e) * ↑(ratioB u e) : K))
    {Z C : Type*} (i j : Z → I) (r : Z) {s S T : K} (H : I → K → C)
    (hu : ∀ z, (u (i z) : K) ≠ 0) (hs : s ≠ 0)
    (htot : ∀ z, (u (i z) : K) + (u (j z) : K) = s)
    (hcol : ∀ z, ∃ x y : K, ParQuad (u (i z) : K) (u (j z) : K) S T x ∧
      ParQuad (u (i z) : K) (u (j z) : K) S T y ∧ x ≠ y ∧
      H (i z) (x / (u (i z) : K)) = H (i z) (y / (u (i z) : K))) :
    ∃ w g : K, g ≠ 0 ∧ ∀ z,
      let e := cmpIdx i j z r
      let d := A.lam π e * g
      e ∈ G ∧ w+d ≠ w-d ∧ H (i z) (w+d) = H (i z) (w-d) := by
  choose x y hx hy hxy hH using hcol
  let g := x r / (u (i r) : K) - S / s
  have hg := parQuad_disp_ne_zero (hx r) (hy r) (hxy r) (hu r) (by rwa [htot r])
  rw [htot r] at hg
  refine ⟨S / s, g, hg, fun z => ?_⟩
  have hh := (htot z).trans (htot r).symm
  have hn : x r / (u (i r) : K) - S / ((u (i z) : K) + (u (j z) : K)) ≠ 0 := by
    rwa [htot z]
  obtain ⟨he,hor⟩ := A.orient_pair π hD (e := cmpIdx i j z r) hmask (hu z) (hu r) hh
    (by rwa [htot z]) (hx z) (hy z) (hxy z) (hx r) hn
  change ((x z / _ = _ ∧ y z / _ = _) ∨ (y z / _ = _ ∧ x z / _ = _)) at hor
  simp only [cmpIdx, htot] at hor
  have hne : x z / (u (i z) : K) ≠ y z / (u (i z) : K) :=
    mt (div_left_inj' (hu z)).mp (hxy z)
  refine ⟨he, ?_⟩
  rcases hor with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · exact ⟨ha ▸ hb ▸ hne, ha ▸ hb ▸ hH z⟩
  · exact ⟨ha ▸ hb ▸ hne.symm, ha ▸ hb ▸ (hH z).symm⟩

end
end Erdos66.HueCoeff
