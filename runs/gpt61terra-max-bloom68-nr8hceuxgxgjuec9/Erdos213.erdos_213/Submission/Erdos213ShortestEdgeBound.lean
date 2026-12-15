import Submission.Erdos213ThinStrips
import Submission.Erdos213AnchorObstruction
import Submission.Erdos213LacunaryGeometry

/-!
# A diameter-independent shortest-edge bound

This translates the focal-strip count to actual Euclidean points.  It gives a
necessary bound depending on the length of a shortest edge; it is not an
absolute bound on the cardinality.
-/

namespace Erdos213ShortestEdgeBound
open EuclideanGeometry Erdos213ParityResearch Erdos213LacunaryGeometry
  Erdos213ThinStrips
open scoped EuclideanGeometry

noncomputable def natDist (a b : ℝ²) : ℕ := ⌊dist a b⌋₊

/-- A nonnegative integral real distance is its natural floor. -/
theorem natDist_cast {S : Set ℝ²} (h : DistanceIntegral S)
    {a b : ℝ²} (ha : a ∈ S) (hb : b ∈ S) : (natDist a b : ℝ)=dist a b := by
  by_cases hab : a=b
  · subst b
    simp [natDist]
  · obtain ⟨z,hz⟩ := h ha hb hab
    have hz0 : 0 ≤ z := by
      have hh : (0 : ℝ) ≤ (z : ℝ) := by rw [hz]; exact dist_nonneg
      exact_mod_cast hh
    obtain ⟨k,rfl⟩ := Int.eq_ofNat_of_zero_le hz0
    simp only [Int.cast_natCast] at hz
    unfold natDist
    rw [← hz]
    simp

/-- If `a,b` is a shortest edge of integer length `d`, and `d≤4N²`, then
`|S|≤4+8(d-1)N`.  No circle restriction is needed. -/
theorem cardinality_le_of_shortest_edge {S : Set ℝ²} (hf : S.Finite)
    (htri : NonTrilinear S) (hint : DistanceIntegral S)
    (a b : S) (hab : a ≠ b) (d N : ℕ)
    (hdist : dist a.1 b.1 = (d : ℝ))
    (hshort : ∀ u v : S, u ≠ v → dist a.1 b.1 ≤ dist u.1 v.1)
    (hN : 0 < N) (hsize : (d : ℝ) ≤ 4*(N : ℝ)^2) :
    S.ncard ≤ 4+8*(d-1)*N := by
  classical
  letI : Fintype S := hf.fintype
  let F : Finset S := Finset.univ
  let A : ℝ² := a.1
  let B : ℝ² := b.1
  have hab' : A ≠ B := fun he => hab (Subtype.ext he)
  have hBA : B ≠ A := hab'.symm
  have hd : 0 < d := by
    have hh : (0 : ℝ) < d := by rw [← hdist]; exact dist_pos.mpr hab'
    exact_mod_cast hh
  let T : ℝ² → ℝ² := Anchor213.normalize A B
  let x : S → ℝ := fun p => T p.1 0
  let y : S → ℝ := fun p => T p.1 1
  let L : S → S → ℕ := fun u v => natDist u.1 v.1
  have hax : x a=0 := by simp [x,T,A,Anchor213.normalize_A]
  have hay : y a=0 := by simp [y,T,A,Anchor213.normalize_A]
  have hbx : x b=(d : ℝ) := by
    simp only [x,T,B,Anchor213.normalize_B A B hBA,Anchor213.mkPt_x]
    simpa [A,B,dist_comm] using hdist
  have hby : y b=0 := by simp [y,T,B,Anchor213.normalize_B A B hBA]
  have hlen : L a b=d := by
    have hh := natDist_cast hint a.property b.property
    change (L a b : ℝ) = dist a.1 b.1 at hh
    rw [hdist] at hh
    exact_mod_cast hh
  have hsymm : ∀ u ∈ F, ∀ v ∈ F, L u v=L v u := by
    intro u hu v hv
    simp [L,natDist,dist_comm]
  have hmin : ∀ u ∈ F, ∀ v ∈ F, u ≠ v → d ≤ L u v := by
    intro u hu v hv huv
    have hh := hshort u v huv
    rw [hdist,←natDist_cast hint u.property v.property] at hh
    exact_mod_cast hh
  have hsq : ∀ u ∈ F, ∀ v ∈ F,
      (L u v : ℝ)^2 = (x v-x u)^2+(y v-y u)^2 := by
    intro u hu v hv
    have hh := Anchor213.plane_dist_sq (T u.1) (T v.1)
    rw [show dist (T u.1) (T v.1)=dist u.1 v.1 from
      Anchor213.normalize_dist A B u.1 v.1 hBA] at hh
    rw [←natDist_cast hint u.property v.property] at hh
    change (L u v : ℝ)^2=(T u.1 0-T v.1 0)^2+(T u.1 1-T v.1 1)^2 at hh
    change (L u v : ℝ)^2=(T v.1 0-T u.1 0)^2+(T v.1 1-T u.1 1)^2
    nlinarith [hh]
  have hstrict : ∀ u ∈ F, ∀ v ∈ F, ∀ z ∈ F,
      u ≠ v → v ≠ z → u ≠ z → L u z < L u v+L v z := by
    intro u hu v hv z hz huv hvz huz
    have huv' : (u : ℝ²) ≠ v := fun he => huv (Subtype.ext he)
    have hvz' : (v : ℝ²) ≠ z := fun he => hvz (Subtype.ext he)
    have huz' : (u : ℝ²) ≠ z := fun he => huz (Subtype.ext he)
    have hh := strict_triangle htri u.property z.property v.property huz' huv' hvz'.symm
    rw [←natDist_cast hint u.property z.property,
      ←natDist_cast hint u.property v.property,
      ←natDist_cast hint v.property z.property] at hh
    change (L u z : ℝ) < (L u v : ℝ)+(L v z : ℝ) at hh
    exact_mod_cast hh
  have hh := normalized_short_edge_bound F x y L a b d N
    (Finset.mem_univ a) (Finset.mem_univ b) hab hd hN hsize
    hax hay hbx hby hlen hsymm hmin hsq hstrict
  simpa [F,Set.fintypeCard_eq_ncard] using hh

/-- The explicit shortest-edge form with `N=ceil(sqrt(d)/2)`. -/
theorem cardinality_le_shortest_sqrt {S : Set ℝ²} (hf : S.Finite)
    (htri : NonTrilinear S) (hint : DistanceIntegral S)
    (a b : S) (hab : a ≠ b) (d : ℕ)
    (hdist : dist a.1 b.1 = (d : ℝ))
    (hshort : ∀ u v : S, u ≠ v → dist a.1 b.1 ≤ dist u.1 v.1) :
    S.ncard ≤ 4+8*(d-1)*⌈Real.sqrt (d : ℝ)/2⌉₊ := by
  have hab' : (a : ℝ²) ≠ b := fun he => hab (Subtype.ext he)
  have hdR : 0 < (d : ℝ) := by rw [← hdist]; exact dist_pos.mpr hab'
  let N : ℕ := ⌈Real.sqrt (d : ℝ)/2⌉₊
  have hroot : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.2 hdR
  have hN : 0 < N := Nat.ceil_pos.mpr (by linarith)
  have hle : Real.sqrt (d : ℝ)/2 ≤ (N : ℝ) := Nat.le_ceil _
  have hroot2 : Real.sqrt (d : ℝ)^2 = (d : ℝ) := Real.sq_sqrt (le_of_lt hdR)
  have hprod := mul_nonneg (sub_nonneg.mpr hle) (by positivity :
    0 ≤ (N : ℝ)+Real.sqrt (d : ℝ)/2)
  have hsize : (d : ℝ) ≤ 4*(N : ℝ)^2 := by nlinarith [hprod,hroot2]
  exact cardinality_le_of_shortest_edge hf htri hint a b hab d N hdist hshort hN hsize

#print axioms natDist_cast
#print axioms cardinality_le_of_shortest_edge
#print axioms cardinality_le_shortest_sqrt
end Erdos213ShortestEdgeBound
