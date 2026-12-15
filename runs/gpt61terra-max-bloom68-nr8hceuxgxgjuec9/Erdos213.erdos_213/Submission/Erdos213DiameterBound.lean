import Submission.Erdos213ShortestEdgeBound

/-!
# A shortest-edge and diameter growth consequence

The bounds in this file are unconditional and use only non-collinearity and
integral distances.  They remain consistent with arbitrarily large sets as
the diameter grows; they do not settle the Erdős 213 problem.
-/

namespace Erdos213DiameterBound
open EuclideanGeometry Erdos213ParityResearch Erdos213LacunaryGeometry
  Erdos213ThinStrips Erdos213ShortestEdgeBound
open scoped EuclideanGeometry

/-- A convenient algebraic version of the focal-strip estimate. -/
theorem card_sq_le_shortest_cube {S : Set ℝ²} (hf : S.Finite)
    (htri : NonTrilinear S) (hint : DistanceIntegral S)
    (a b : S) (hab : a ≠ b) (d : ℕ)
    (hdist : dist a.1 b.1 = (d : ℝ))
    (hshort : ∀ u v : S, u ≠ v → dist a.1 b.1 ≤ dist u.1 v.1) :
    S.ncard^2 ≤ 64*d^3 := by
  have hab' : (a : ℝ²) ≠ b := fun h => hab (Subtype.ext h)
  have hdR : 0 < (d : ℝ) := by rw [← hdist]; exact dist_pos.mpr hab'
  have hd : 1 ≤ d := by
    have : 0 < d := by exact_mod_cast hdR
    omega
  let t : ℝ := Real.sqrt (d : ℝ)
  let N : ℕ := ⌈t/2⌉₊
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have ht2 : t^2 = (d : ℝ) := Real.sq_sqrt (le_of_lt hdR)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have ht1 : 1 ≤ t := by nlinarith [ht2]
  have hN : (N : ℝ) ≤ t/2+1 := le_of_lt (Nat.ceil_lt_add_one (by positivity))
  have hmain := cardinality_le_shortest_sqrt hf htri hint a b hab d hdist hshort
  have hcast : (S.ncard : ℝ) ≤ 4+8*((d : ℝ)-1)*(N : ℝ) := by
    have he : ((d-1 : ℕ) : ℝ) = (d : ℝ)-1 := by simpa using (Nat.cast_sub hd : ((d-1 : ℕ) : ℝ) = (d : ℝ)-(1 : ℕ))
    exact_mod_cast hmain
  have hprod := mul_nonneg (by linarith : 0 ≤ (d : ℝ)-1) (sub_nonneg.mpr hN)
  have hfactor := mul_nonneg ht0 (sq_nonneg (t-1))
  have hdt : (d : ℝ)*t=t^3 := by rw [←ht2]; ring
  have hbound : (S.ncard : ℝ) ≤ 8*(d : ℝ)*t := by
    nlinarith [hcast,hprod,hfactor,hdt,ht2]
  have hsq : (S.ncard : ℝ)^2 ≤ (8*(d : ℝ)*t)^2 :=
    (sq_le_sq₀ (by positivity) (by positivity)).2 hbound
  have hres : (S.ncard : ℝ)^2 ≤ 64*(d : ℝ)^3 := by
    calc
      _ ≤ (8*(d : ℝ)*t)^2 := hsq
      _ = 64*(d : ℝ)^3 := by rw [← ht2]; ring
  exact_mod_cast hres

/-- A second strip count: a diameter bound and a lower bound on distances
force `(|S|-2)*sqrt(d) ≤ 4*D`. -/
theorem card_diameter_strip {S : Set ℝ²} (hf : S.Finite)
    (htri : NonTrilinear S) (hint : DistanceIntegral S)
    (a b : S) (hab : a ≠ b) (d : ℕ)
    (hdist : dist a.1 b.1 = (d : ℝ))
    (hshort : ∀ u v : S, u ≠ v → dist a.1 b.1 ≤ dist u.1 v.1)
    (D : ℝ) (hD : ∀ u v : S, dist u.1 v.1 ≤ D) :
    ((S.ncard : ℝ)-2)*Real.sqrt (d : ℝ) ≤ 4*D := by
  classical
  letI : Fintype S := hf.fintype
  let F : Finset S := Finset.univ
  let X : S → ℝ := fun p => p.1 0
  let Y : S → ℝ := fun p => p.1 1
  let L : S → S → ℕ := fun u v => natDist u.1 v.1
  have hab' : (a : ℝ²) ≠ b := fun h => hab (Subtype.ext h)
  have hdR : 0 < (d : ℝ) := by rw [← hdist]; exact dist_pos.mpr hab'
  have hDpos : 0 < D := lt_of_lt_of_le (by rw [hdist]; exact hdR) (hD a b)
  let t : ℝ := Real.sqrt (d : ℝ)
  let w : ℝ := t/2
  let N : ℕ := ⌈2*D/t⌉₊
  have htpos : 0 < t := Real.sqrt_pos.2 hdR
  have ht2 : t^2 = (d : ℝ) := Real.sq_sqrt (le_of_lt hdR)
  have hwpos : 0 < w := by dsimp [w]; positivity
  have hw : 4*w^2 ≤ (d : ℝ) := by dsimp [w]; nlinarith [ht2]
  have hNpos : 0 < N := Nat.ceil_pos.mpr (by positivity)
  have hNlo : 2*D/t ≤ (N : ℝ) := Nat.le_ceil _
  have hNhi : (N : ℝ) ≤ 2*D/t+1 :=
    le_of_lt (Nat.ceil_lt_add_one (by positivity))
  have hsize : D ≤ (N : ℝ)*w := by
    have h := (div_le_iff₀ htpos).mp hNlo
    dsimp [w]
    nlinarith
  have hmin : ∀ u ∈ F, ∀ v ∈ F, u ≠ v → (d : ℝ) ≤ (L u v : ℝ) := by
    intro u hu v hv huv
    have hh := hshort u v huv
    rw [hdist,←natDist_cast hint u.property v.property] at hh
    exact hh
  have hsq : ∀ u ∈ F, ∀ v ∈ F,
      (L u v : ℝ)^2 = (X v-X u)^2+(Y v-Y u)^2 := by
    intro u hu v hv
    have hh := Anchor213.plane_dist_sq u.1 v.1
    rw [←natDist_cast hint u.property v.property] at hh
    change (L u v : ℝ)^2=(u.1 0-v.1 0)^2+(u.1 1-v.1 1)^2 at hh
    dsimp [X,Y]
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
  have hwidth : ∀ u ∈ F, ∀ v ∈ F, |Y v-Y u| ≤ (N : ℝ)*w := by
    intro u hu v hv
    have hh := Anchor213.plane_dist_sq u.1 v.1
    have hh0 : 0 ≤ dist u.1 v.1 := dist_nonneg
    have hcoord : |Y v-Y u| ≤ dist u.1 v.1 := by
      dsimp [Y]
      nlinarith [hh,sq_abs (v.1 1-u.1 1), sq_nonneg (u.1 0-v.1 0),
        abs_nonneg (v.1 1-u.1 1)]
    exact hcoord.trans ((hD u v).trans hsize)
  have hcard := wide_strip_card_le F X Y L (d : ℝ) w N hdR hwpos hw hNpos
    hmin hsq hstrict hwidth
  have hcardR : (S.ncard : ℝ) ≤ 2*(N : ℝ) := by
    have hc : S.ncard ≤ 2*N := by simpa [F,Set.fintypeCard_eq_ncard] using hcard
    exact_mod_cast hc
  have hupper : ((N : ℝ)-1)*t ≤ 2*D :=
    (le_div_iff₀ htpos).mp (by linarith [hNhi])
  have hmul := mul_nonneg (by linarith [hcardR] : 0 ≤ 2*(N : ℝ)-(S.ncard : ℝ))
    (le_of_lt htpos)
  change ((S.ncard : ℝ)-2)*t ≤ 4*D
  nlinarith [hmul,hupper]

/-- Eliminate the shortest-edge scale from the two strip estimates.  This
is a growth lower bound for the diameter, not an absolute size bound. -/
theorem card_diameter_cubic {S : Set ℝ²} (hf : S.Finite)
    (htri : NonTrilinear S) (hint : DistanceIntegral S)
    (a b : S) (hab : a ≠ b) (d : ℕ)
    (hdist : dist a.1 b.1 = (d : ℝ))
    (hshort : ∀ u v : S, u ≠ v → dist a.1 b.1 ≤ dist u.1 v.1)
    (D : ℝ) (hD : ∀ u v : S, dist u.1 v.1 ≤ D) (hcard : 2 ≤ S.ncard) :
    (S.ncard : ℝ)*((S.ncard : ℝ)-2)^3 ≤ 512*D^3 := by
  let t : ℝ := Real.sqrt (d : ℝ)
  have hab' : (a : ℝ²) ≠ b := fun h => hab (Subtype.ext h)
  have hdR : 0 < (d : ℝ) := by rw [← hdist]; exact dist_pos.mpr hab'
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have ht2 : t^2 = (d : ℝ) := Real.sq_sqrt (le_of_lt hdR)
  have hn2 := card_sq_le_shortest_cube hf htri hint a b hab d hdist hshort
  have hn2R : (S.ncard : ℝ)^2 ≤ 64*(d : ℝ)^3 := by exact_mod_cast hn2
  have hn2R' : (S.ncard : ℝ)^2 ≤ (8*t^3)^2 := by
    calc
      _ ≤ 64*(d : ℝ)^3 := hn2R
      _ = (8*t^3)^2 := by rw [← ht2]; ring
  have hn : (S.ncard : ℝ) ≤ 8*t^3 :=
    (sq_le_sq₀ (by positivity) (by positivity)).mp hn2R'
  have hgap : 0 ≤ (S.ncard : ℝ)-2 := by
    have hh : (2 : ℝ) ≤ S.ncard := by exact_mod_cast hcard
    linarith
  have hstrip : ((S.ncard : ℝ)-2)*t ≤ 4*D :=
    card_diameter_strip hf htri hint a b hab d hdist hshort D hD
  have hcube := pow_le_pow_left₀ (mul_nonneg hgap ht0) hstrip 3
  have hmul := mul_le_mul_of_nonneg_right hn (pow_nonneg hgap 3)
  calc
    (S.ncard : ℝ)*((S.ncard : ℝ)-2)^3 ≤ (8*t^3)*((S.ncard : ℝ)-2)^3 := hmul
    _ = 8*(((S.ncard : ℝ)-2)*t)^3 := by ring
    _ ≤ 8*(4*D)^3 := mul_le_mul_of_nonneg_left hcube (by norm_num)
    _ = 512*D^3 := by ring

/-- A fully anchor-free diameter growth estimate. -/
theorem fourth_power_le_diameter_cube {S : Set ℝ²} (hf : S.Finite)
    (htri : NonTrilinear S) (hint : DistanceIntegral S)
    (D : ℝ) (hD : ∀ u v : S, dist u.1 v.1 ≤ D) (hcard : 4 ≤ S.ncard) :
    (S.ncard : ℝ)^4 ≤ 4096*D^3 := by
  classical
  letI : Fintype S := hf.fintype
  have hn' : 1 < Fintype.card S := by
    rw [Set.fintypeCard_eq_ncard]
    omega
  obtain ⟨x,y,hxy⟩ := Fintype.one_lt_card_iff.mp hn'
  let F : Finset (S × S) := Finset.univ.filter (fun p => p.1 ≠ p.2)
  have hF : F.Nonempty := ⟨(x,y),by simp [F,hxy]⟩
  obtain ⟨ab,habF,hmin⟩ := Finset.exists_min_image F
    (fun p => dist p.1.1 p.2.1) hF
  let a : S := ab.1
  let b : S := ab.2
  have hab : a ≠ b := (Finset.mem_filter.mp habF).2
  have hshort (p q : S) (hpq : p ≠ q) : dist a.1 b.1 ≤ dist p.1 q.1 :=
    hmin (p,q) (by simp [F,hpq])
  let d : ℕ := natDist a.1 b.1
  have hdist : dist a.1 b.1 = (d : ℝ) := (natDist_cast hint a.property b.property).symm
  have hcore := card_diameter_cubic hf htri hint a b hab d hdist hshort D hD (by omega)
  have hn4 : (4 : ℝ) ≤ S.ncard := by exact_mod_cast hcard
  have hcomp : (S.ncard : ℝ) ≤ 2*((S.ncard : ℝ)-2) := by linarith
  have hcube := pow_le_pow_left₀ (by positivity : 0 ≤ (S.ncard : ℝ)) hcomp 3
  have hmul := mul_le_mul_of_nonneg_left hcube (by positivity : 0 ≤ (S.ncard : ℝ))
  calc
    (S.ncard : ℝ)^4 = (S.ncard : ℝ)*(S.ncard : ℝ)^3 := by ring
    _ ≤ (S.ncard : ℝ)*(2*((S.ncard : ℝ)-2))^3 := hmul
    _ = 8*((S.ncard : ℝ)*((S.ncard : ℝ)-2)^3) := by ring
    _ ≤ 8*(512*D^3) := mul_le_mul_of_nonneg_left hcore (by norm_num)
    _ = 4096*D^3 := by ring

/-- The same growth estimate when the diameter bound is a natural number. -/
theorem fourth_power_le_nat_diameter_cube {S : Set ℝ²} (hf : S.Finite)
    (htri : NonTrilinear S) (hint : DistanceIntegral S)
    (D : ℕ) (hD : ∀ u v : S, dist u.1 v.1 ≤ (D : ℝ)) (hcard : 4 ≤ S.ncard) :
    S.ncard^4 ≤ 4096*D^3 := by
  have h := fourth_power_le_diameter_cube hf htri hint (D : ℝ) hD hcard
  exact_mod_cast h

#print axioms card_sq_le_shortest_cube
#print axioms card_diameter_strip
#print axioms card_diameter_cubic
#print axioms fourth_power_le_diameter_cube
#print axioms fourth_power_le_nat_diameter_cube
end Erdos213DiameterBound
