import Submission.RadialLine
import Submission.RadialNumbers

/-!
# A uniform set of good three-dimensional pins, on the original point labels

The radial incidence theorem counts marked sites in a chart over a field, while
the density and pair-deletion estimates are stated on the underlying finite
configuration. The labels need be injective only on that retained configuration.
One common `G` works for all degrees. At each pin the zero-pivot queries are
removed explicitly: the deleted points are in a single affine hyperplane.
-/

namespace Erdos1083.RadialScope

open Finset MvPolynomial Filter RadialLine

variable {X K ι : Type*} [Field K] [DecidableEq K]

/-- The missing hyperplane of the affine chart of directions based at `p`. -/
noncomputable def exclude (Q : Finset X) (z : X → Vec K) (p : X) : Finset X :=
  Q.filter fun x => (z x - z p) 0 = 0

/-- Sites in the direction chart of a specified row of query labels. -/
noncomputable def patch (U : Finset X) (z : X → Vec K) (p : X) : Finset (Fin 2 → K) :=
  (U.filter fun x => (z x - z p) 0 ≠ 0).image (fun x => RadialForms.affineDir (z x - z p))

/-- Required bounds on physical labels. The row estimate counts *labels*, hence
applies also to the set of distinct affine direction sites and to smaller rows. -/
structure Typical [DecidableEq X] (Q : Finset X) (z : X → Vec K) (G : Finset X) (b : ℕ) : Prop where
  subset : G ⊆ Q
  loss_pins : 100 * (Q \ G).card ≤ Q.card
  dense : Q.card ≤ 2 * G.card
  pivot : ∀ p ∈ Q, 100 * (exclude Q z p).card ≤ Q.card
  zeros : ∀ p ∈ G, ∀ f : MvPolynomial (Fin 2) K, f ≠ 0 →
    (Q.filter fun x => (z x - z p) 0 ≠ 0 ∧ eval (RadialForms.affineDir (z x - z p)) f = 0).card ≤
      b * f.totalDegree

/-- The exact finite planar polynomial occupancy premise, on every retained
subrow, so it can be passed to plane complete-intersection interpolation. -/
theorem Typical.patch_bound [DecidableEq X] {Q G U : Finset X} {b : ℕ} {z : X → Vec K}
    (h : Typical Q z G b) {p : X} (hp : p ∈ G) (hU : U ⊆ Q) (f : MvPolynomial (Fin 2) K)
    (hf : f ≠ 0) : ((patch U z p).filter fun w => eval w f = 0).card ≤ b * f.totalDegree := by
  classical
  rw [patch, filter_image]
  refine card_image_le.trans ((card_le_card ?_).trans (h.zeros p hp f hf))
  intro x hx
  rcases mem_filter.mp hx with ⟨h0, hx⟩
  exact mem_filter.mpr ⟨hU (mem_filter.mp h0).1, (mem_filter.mp h0).2, hx⟩

/-- Vanishing of the pivot never affects a segment outside the specified deletion set. -/
theorem pivot_ne_zero {Q : Finset X} {z : X → Vec K} {p x : X} (hx : x ∈ Q)
    (h : x ∉ exclude Q z p) : (z x - z p) 0 ≠ 0 := fun h0 => h (mem_filter.mpr ⟨hx, h0⟩)

omit [Field K] [DecidableEq K] in
private theorem filter_image_card {Y : Type*} [DecidableEq Y] (Q : Finset X) (z : X → Y)
    (hz : Set.InjOn z Q) (p : Y → Prop) [DecidablePred p] :
    ((Q.image z).filter p).card = (Q.filter fun x => p (z x)).card := by
  rw [filter_image, card_image_of_injOn (hz.mono (filter_subset _ _))]

/-- Finite transfer of P7's three-dimensional bound to the injectively labelled sites. -/
theorem typical_of_curveData [DecidableEq X] [Nonempty ι]
    (Q : Finset X) (z : X → Vec K) (hz : Set.InjOn z Q)
    (r C b : ℕ) (hr : 1 ≤ r) (hC : 1 ≤ C) (hcard : Q.card ≤ r^3) (hb : r^2 ≤ b)
    (hmark : 200*(54+12*C)*r^2*(r.log2+1) ≤ b) (htiny : 100*b ≤ Q.card)
    {deg : ι → ℕ} {liesOn : ι → Vec K → Prop} {onCone : Vec K → Form K → ι → Prop} {line : ι → Prop}
    (data : CurveData (Q.image z) r C deg liesOn onCone line)
    (hplane : ∀ p ∈ Q, ∀ v : Vec K, v ≠ 0 →
      (Q.filter fun x => (∑ i, v i * (z x - z p) i) = 0).card ≤ b) :
    ∃ G, Typical Q z G b := by
  classical
  have hN := card_image_of_injOn hz
  obtain ⟨Bad, _, hBad, htest⟩ := finite_radial (Q.image z) r C b hr hC (hN ▸ hcard) hb
    deg liesOn onCone line data (by
      intro a ha v hv
      obtain ⟨p, hp, rfl⟩ := mem_image.mp ha
      exact (filter_image_card Q z hz _).trans_le (hplane p hp v hv))
  let c := 2*(54+12*C)*r^2*(r.log2+1)
  have hc : 0 < c := by dsimp [c]; positivity
  have hcb : 100*c ≤ b := by convert hmark using 1; dsimp only [c]; ring
  have hBad' : 100 * Bad.card ≤ Q.card := by
    apply Nat.le_of_mul_le_mul_right (c := c) _ hc
    calc
      100 * Bad.card * c = Bad.card * (100*c) := by ring
      _ ≤ Bad.card*b := Nat.mul_le_mul_left _ hcb
      _ ≤ _ := hBad
      _ = _ := by rw [hN]; dsimp only [c]; ring
  let B := Q.filter fun x => z x ∈ Bad
  have hBQ : B ⊆ Q := filter_subset _ _
  have hB : 100*B.card ≤ Q.card := by
    apply le_trans _ hBad'
    apply Nat.mul_le_mul_left
    exact (filter_image_card Q z hz (· ∈ Bad)).symm.le.trans (card_le_card (by
      intro x hx; exact (mem_filter.mp hx).2))
  refine ⟨Q \ B, sdiff_subset, ?_, ?_, ?_, ?_⟩
  · have he : Q \ (Q \ B) = B := Finset.sdiff_sdiff_eq_self hBQ
    simpa only [he] using hB
  · rw [card_sdiff_of_subset hBQ]; omega
  · intro p hp
    let v : Vec K := Pi.single 0 1
    have hv : v ≠ 0 := by intro h; simpa [v] using congrFun h 0
    have h0 := hplane p hp v hv
    have he : ∀ x : X, ∑ i, v i * (z x - z p) i = (z x - z p) 0 := by
      intro x; simp [v, Pi.single_apply]
    rw [show exclude Q z p = _ from Finset.filter_congr (fun x _ ↦ (congrArg (· = 0) (he x)).symm.to_iff)]
    exact (Nat.mul_le_mul_left 100 h0).trans htiny
  · intro p hp f hf
    have hpQ := (mem_sdiff.mp hp).1
    have hpB : z p ∉ Bad := fun hm => (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨hpQ, hm⟩)
    exact (filter_image_card Q z hz _).symm.le.trans (htest _ (mem_image_of_mem z hpQ) hpB f hf)

/-- Simultaneous numerical scale and physical good rows on any retained cloud
occupying at least a fixed fraction of the original `n` points. The final
constant `T` can be chosen for the interpolation degree loss of a chosen CI. -/
theorem eventually_typical [DecidableEq X] [Nonempty ι] {ξ : ℝ} (hξ : 0 < ξ) (A C T : ℕ)
    (hA : 1 ≤ A) (hC : 1 ≤ C) :
    ∀ᶠ n : ℕ in atTop, ∀ (Q : Finset X) (z : X → Vec K), Set.InjOn z Q → Q.card ≤ n →
      n ≤ A*Q.card → ∀ {deg : ι → ℕ} {liesOn : ι → Vec K → Prop}
      {onCone : Vec K → Form K → ι → Prop} {line : ι → Prop},
      CurveData (Q.image z) (radius n) C deg liesOn onCone line →
      (∀ p ∈ Q, ∀ v : Vec K, v ≠ 0 →
        (Q.filter fun x => (∑ i, v i * (z x - z p) i) = 0).card ≤ budget ξ n) →
      (∃ G, Typical Q z G (budget ξ n)) ∧
      T*(budget ξ n+1)+T ≤ ⌊(n:ℝ)^(2/3+ξ)⌋₊ := by
  filter_upwards [eventually_numbers hξ A C T] with n hn
  obtain ⟨_, hr, hcube, hb, hcap, hsmall, hdegree⟩ := hn
  intro Q z hz hQ hN deg liesOn onCone line H hp
  have hrow : 100*budget ξ n ≤ Q.card := by
    apply Nat.le_of_mul_le_mul_left (c := A) _ hA
    calc A*(100*budget ξ n) = 100*A*budget ξ n := by ring
         _ ≤ _ := hsmall.trans hN
  exact ⟨typical_of_curveData Q z hz (radius n) C (budget ξ n) hr hC (hQ.trans hcube)
    hb hcap hrow H hp, hdegree⟩

/-- Return from the complex coordinate calculation to the real plane queried
by the interpolation theorem. More generally this works along any field map. -/
theorem Typical.restrict_field {L : Type*} [Field L] [DecidableEq L] [DecidableEq X]
    (μ : K →+* L) {Q G : Finset X} {z : X → Vec K} {b : ℕ}
    (h : Typical Q (fun x => μ ∘ z x) G b) : Typical Q z G b := by
  classical
  have he (p : X) : exclude Q (fun x => μ ∘ z x) p = exclude Q z p := by
    apply filter_congr; intro x _
    change μ (z x 0) - μ (z p 0) = 0 ↔ z x 0 - z p 0 = 0
    rw [← map_sub, map_eq_zero_iff μ μ.injective]
  refine ⟨h.subset, h.loss_pins, h.dense, fun p hp => he p ▸ h.pivot p hp, ?_⟩
  intro p hp f hf
  have hf' : map μ f ≠ 0 := (map_eq_zero_iff _ (map_injective μ μ.injective)).not.mpr hf
  have hdeg : (map μ f).totalDegree = f.totalDegree := by
    simp only [totalDegree, support_map_of_injective _ μ.injective]
  rw [← hdeg]
  refine (card_le_card ?_).trans (h.zeros p hp _ hf')
  intro x hx
  rcases mem_filter.mp hx with ⟨hxQ, h0, hx⟩
  refine mem_filter.mpr ⟨hxQ, ?_, ?_⟩
  · change μ (z x 0) - μ (z p 0) ≠ 0
    rw [← map_sub, ne_eq, map_eq_zero_iff μ μ.injective]; exact h0
  · have hdir : RadialForms.affineDir (μ ∘ z x - μ ∘ z p) = μ ∘ RadialForms.affineDir (z x-z p) := by
      funext i; simp [RadialForms.affineDir, Pi.sub_apply, Function.comp_apply]
    rw [hdir, ← map_eval, hx, map_zero]

end Erdos1083.RadialScope
