import Submission.Spec
import Submission.Blocks

/-!
# A criterion involving only an integer matrix of distances

`g` is twice the Gram pairing with base point `a`. A positive two-by-two
principal determinant `disc` gives pivots for the reconstruction, and `comb`
is the numerator of the resulting linear combination. The same coefficients
also test for circles since the function `dist a x ^ 2` is affine on any
circle containing `a`.
-/

open EuclideanGeometry
namespace Erdos213.DistanceTable

variable {ι R : Type}

section Algebra
variable [CommRing R] (d : ι → ι → R) (a b c i j : ι)

def g : R := d a i ^ 2 + d a j ^ 2 - d i j ^ 2

def disc : R := g d a b b * g d a c c - g d a b c ^ 2

def comb (u v : R) : R :=
  (g d a c c * g d a b i - g d a b c * g d a c i) * u +
  (g d a b b * g d a c i - g d a b c * g d a b i) * v

def checkRank : Prop := disc d a b c * g d a i j =
  comb d a b c i (g d a b j) (g d a c j)

def circle : R := disc d a b c * d a i ^ 2 - comb d a b c i (d a b ^ 2) (d a c ^ 2)

end Algebra

/-- All conditions are polynomial tests on integers. Only one triple of
pivots is needed for `checkRank`. -/
def Good (d : ι → ι → ℤ) (a b c : ι) : Prop :=
  0 < g d a b b ∧ 0 < disc d a b c ∧
  (∀ i, d i i = 0) ∧ (∀ i j, d i j = d j i) ∧
  (∀ i j, i ≠ j → 0 < d i j) ∧
  (∀ i j, checkRank d a b c i j) ∧
  (∀ i j k, i ≠ j → i ≠ k → j ≠ k → 0 < disc d i j k) ∧
  (∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l → circle d i j k l ≠ 0)

private lemma g_coord (a i j : ℝ²) : g dist a i j =
    2 * ((i 0 - a 0) * (j 0 - a 0) + (i 1 - a 1) * (j 1 - a 1)) := by
  simp only [g, sqdist_coord]
  ring

lemma disc_eq (a b c : ℝ²) : disc dist a b c = 4 * wedge a b c ^ 2 := by
  simp only [disc, g_coord, wedge]
  ring

lemma disc_pos_of_noncol {a b c : ℝ²} (hab : a ≠ b)
    (h : ¬ Collinear ℝ ({a,b,c} : Set ℝ²)) : 0 < disc dist a b c := by
  have hw : wedge a b c ≠ 0 := fun he => h (collinear_of_wedge_zero hab he)
  rw [disc_eq]
  positivity

lemma noncol_of_disc_pos {a b c : ℝ²} (hd : 0 < disc dist a b c) :
    ¬ Collinear ℝ ({a,b,c} : Set ℝ²) := by
  intro h
  obtain ⟨v,hv⟩ := (collinear_iff_of_mem (show a ∈ ({a,b,c} : Set ℝ²) by simp)).mp h
  obtain ⟨r,hr⟩ := hv b (by simp)
  obtain ⟨s,hs⟩ := hv c (by simp)
  have hw : wedge a b c = 0 := by
    rw [hr,hs]
    simp only [wedge, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [disc_eq, hw] at hd
  norm_num at hd

private lemma rank_aux (x y z w r s u v : ℝ) :
    (2*(x*x+y*y) * (2*(z*z+w*w)) - (2*(x*z+y*w))^2) * (2*(r*u+s*v)) =
      (2*(z*z+w*w) * (2*(x*r+y*s)) - 2*(x*z+y*w) * (2*(z*r+w*s))) * (2*(x*u+y*v)) +
      (2*(x*x+y*y) * (2*(z*r+w*s)) - 2*(x*z+y*w) * (2*(x*r+y*s))) * (2*(z*u+w*v)) := by
  ring

lemma rank_eq (a b c i j : ℝ²) : checkRank dist a b c i j := by
  simp only [checkRank, disc, comb, g_coord]
  exact rank_aux ..

private lemma g_center {a i o : ℝ²} (h : dist i o = dist a o) :
    g dist a i o = dist a i ^ 2 := by
  simp [g, h]

lemma circle_zero_of_center {a b c i o : ℝ²} (hb : dist b o = dist a o)
    (hc : dist c o = dist a o) (hi : dist i o = dist a o) : circle dist a b c i = 0 := by
  have hr := rank_eq a b c i o
  unfold checkRank at hr
  rw [g_center hb, g_center hc, g_center hi] at hr
  exact sub_eq_zero.mpr hr

lemma cospherical_of_circle_zero {a b c i : ℝ²} (hd : 0 < disc dist a b c)
    (h : circle dist a b c i = 0) : Cospherical ({a,b,c,i} : Set ℝ²) := by
  let s : Affine.Triangle ℝ ℝ² :=
    ⟨![a,b,c], affineIndependent_iff_not_collinear_set.mpr (noncol_of_disc_pos hd)⟩
  let o := s.circumcenter
  have ha : dist a o = s.circumradius := s.dist_circumcenter_eq_circumradius 0
  have hb : dist b o = dist a o := (s.dist_circumcenter_eq_circumradius 1).trans ha.symm
  have hc : dist c o = dist a o := (s.dist_circumcenter_eq_circumradius 2).trans ha.symm
  have hr := rank_eq a b c i o
  unfold checkRank at hr
  rw [g_center hb, g_center hc] at hr
  have hi : dist i o = dist a o := by
    have he : g dist a i o = dist a i ^ 2 :=
      mul_left_cancel₀ hd.ne' (hr.trans (sub_eq_zero.mp h).symm)
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    unfold g at he
    linarith
  refine ⟨o, dist a o, ?_⟩
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl|rfl|rfl|rfl
  · rfl
  · exact hb
  · exact hc
  · exact hi

private lemma gram_aux {A B C i j k l z : ℝ} (hA : 0 < A) (hD : 0 < A*B-C^2)
    (hr : (A*B-C^2)*z = (B*i-C*j)*k + (A*j-C*i)*l) :
    2 * (i / Real.sqrt (2*A) * (k / Real.sqrt (2*A)) +
      ((A*j-C*i) / Real.sqrt (2*A*(A*B-C^2))) * ((A*l-C*k) / Real.sqrt (2*A*(A*B-C^2)))) = z := by
  rw [div_mul_div_comm, div_mul_div_comm, ← sq, ← sq, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity)]
  field_simp
  linear_combination -A * hr

/-- Realization in two coordinates by the Gram decomposition. -/
lemma realize {d : ι → ι → ℤ} {a b c : ι} (hd : Good d a b c) :
    ∃ p : ι → ℝ², ∀ i j, dist (p i) (p j) = d i j := by
  obtain ⟨h1,h2,diag,sym,pos,rank,_,_⟩ := hd
  let G (i j : ι) : ℝ := ((g d a i j : ℤ) : ℝ)
  let A := G b b
  let B := G c c
  let C := G b c
  let x (i : ι) := G b i / Real.sqrt (2*A)
  let y (i : ι) := (A*G c i-C*G b i) / Real.sqrt (2*A*(A*B-C^2))
  have gram (i j : ι) : 2 * (x i * x j + y i * y j) = G i j := by
    apply gram_aux
    · dsimp [A,G]
      exact_mod_cast h1
    · dsimp [A, B, C, G]
      unfold disc at h2
      exact_mod_cast h2
    · have hr := rank i j
      unfold checkRank disc comb at hr
      dsimp [A, B, C, G]
      exact_mod_cast hr
  refine ⟨fun i => !₂[x i, y i], fun i j => ?_⟩
  have hpos : (0 : ℝ) ≤ d i j := by
    by_cases hij : i = j
    · simp [hij, diag]
    · exact_mod_cast (pos i j hij).le
  apply (sq_eq_sq₀ dist_nonneg hpos).mp
  rw [sqdist_coord]
  change (x i - x j)^2 + (y i - y j)^2 = (d i j : ℝ)^2
  have h : G i i + G j j - 2 * G i j = 2 * (d i j : ℝ)^2 := by
    simp only [G, g, diag, Int.cast_sub, Int.cast_add, Int.cast_pow, Int.cast_zero]
    ring
  linarith [gram i i, gram i j, gram j j]

private lemma disc_cast {p : ι → ℝ²} {d : ι → ι → ℤ}
    (h : ∀ i j, dist (p i) (p j) = (d i j : ℝ)) (a b c : ι) :
    disc dist (p a) (p b) (p c) = disc d a b c := by
  simp only [disc, g, h, Int.cast_mul, Int.cast_pow, Int.cast_sub, Int.cast_add]

private lemma circle_cast {p : ι → ℝ²} {d : ι → ι → ℤ}
    (h : ∀ i j, dist (p i) (p j) = (d i j : ℝ)) (a b c i : ι) :
    circle dist (p a) (p b) (p c) (p i) = circle d a b c i := by
  simp only [circle, comb, disc, g, h, Int.cast_mul, Int.cast_pow, Int.cast_sub, Int.cast_add]

theorem sufficient {n : ℕ} {d : Fin n → Fin n → ℤ} {a b c : Fin n} (hd : Good d a b c) :
    Erdos213For n := by
  obtain ⟨p, hp⟩ := realize hd
  obtain ⟨_,_,_,_,pos,_,tri,quad⟩ := hd
  have hi : Function.Injective p := by
    intro i j hij
    by_contra hn
    have h : 0 < (d i j : ℝ) := by exact_mod_cast (pos i j hn)
    rw [← hp, hij, dist_self] at h
    exact lt_irrefl _ h
  refine ⟨Set.range p, Set.finite_range p,
    (Set.ncard_range_of_injective hi).trans (Nat.card_fin n), ?_, ?_, ?_⟩
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ _ ⟨k,rfl⟩ hij hjk hik
    apply noncol_of_disc_pos
    rw [disc_cast hp]
    exact_mod_cast tri i j k (mt (congrArg p) hij) (mt (congrArg p) hik) (mt (congrArg p) hjk)
  · rintro Q ⟨hQ,hcard⟩
    obtain ⟨x,y,z,w,hxy,hxz,hxw,hyz,hyw,hzw,rfl⟩ := Set.ncard_eq_four.mp hcard
    obtain ⟨i,rfl⟩ := hQ (by simp : x ∈ ({x,y,z,w} : Set ℝ²))
    obtain ⟨j,rfl⟩ := hQ (by simp : y ∈ ({p i,y,z,w} : Set ℝ²))
    obtain ⟨k,rfl⟩ := hQ (by simp : z ∈ ({p i,p j,z,w} : Set ℝ²))
    obtain ⟨l,rfl⟩ := hQ (by simp : w ∈ ({p i,p j,p k,w} : Set ℝ²))
    rintro ⟨o, r, hr⟩
    have he : circle dist (p i) (p j) (p k) (p l) = 0 :=
      circle_zero_of_center (o := o)
        ((hr _ (by simp)).trans (hr _ (by simp)).symm)
        ((hr _ (by simp)).trans (hr _ (by simp)).symm)
        ((hr _ (by simp)).trans (hr _ (by simp)).symm)
    rw [circle_cast hp] at he
    exact quad i j k l (mt (congrArg p) hxy) (mt (congrArg p) hxz)
      (mt (congrArg p) hxw) (mt (congrArg p) hyz) (mt (congrArg p) hyw)
      (mt (congrArg p) hzw) (Int.cast_eq_zero.mp he)
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ _
    exact ⟨d i j, (hp i j).symm⟩

/-- In the other direction, every configuration in the problem produces such
    an integer matrix (even when its points do not have rational coordinates). -/
theorem necessary {n : ℕ} (hn : 3 ≤ n) (h : Erdos213For n) :
    ∃ (d : Fin n → Fin n → ℤ) (a b c : Fin n), Good d a b c := by
  obtain ⟨S,hfin,hcard,hs,hc,hint⟩ := h
  let := hfin.fintype
  let e : S ≃ Fin n := Fintype.equivFinOfCardEq ((Set.fintypeCard_eq_ncard S).trans hcard)
  let p (i : Fin n) : ℝ² := (e.symm i).1
  have pm (i) : p i ∈ S := (e.symm i).2
  have hi : Function.Injective p := fun _ _ h => e.symm.injective (Subtype.ext h)
  have hdist (i j) : ∃ k : ℤ, dist (p i) (p j) = k := by
    by_cases hij : i = j
    · exact ⟨0, by simp [hij]⟩
    · obtain ⟨k,hk⟩ := hint (pm i) (pm j) (hi.ne hij)
      exact ⟨k, hk.symm⟩
  choose d hd using hdist
  have htr (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : 0 < disc d i j k := by
    have h' := disc_pos_of_noncol (hi.ne hij)
      (hs (pm i) (pm j) (pm k) (hi.ne hij) (hi.ne hjk) (hi.ne hik))
    rw [disc_cast hd] at h'
    exact_mod_cast h'
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  let c : Fin n := ⟨2, by omega⟩
  have hab : a ≠ b := by simp [a,b]
  refine ⟨d,a,b,c,?_, htr a b c hab (by simp [a,c]) (by simp [b,c]), ?_,?_,?_,?_, htr, ?_⟩
  · have h' : 0 < g dist (p a) (p b) (p b) := by
      have hpos := dist_pos.mpr (hi.ne hab)
      simp only [g,dist_self]
      nlinarith
    simp only [g,hd] at h'
    unfold g
    exact_mod_cast h'
  · intro i
    apply Int.cast_eq_zero (α := ℝ) |>.mp
    rw [← hd, dist_self]
  · intro i j
    apply Int.cast_injective (α := ℝ)
    rw [← hd, ← hd, dist_comm]
  · intro i j hij
    have h' := dist_pos.mpr (hi.ne hij)
    rw [hd] at h'
    exact_mod_cast h'
  · intro i j
    have h' := rank_eq (p a) (p b) (p c) (p i) (p j)
    simp only [checkRank, disc, comb, g, hd] at h' ⊢
    exact_mod_cast h'
  · intro i j k l hij hik hil hjk hjl hkl hz
    apply hc ({p i, p j, p k, p l} : Set ℝ²)
    · constructor
      · simp [Set.insert_subset_iff, pm]
      · exact Set.ncard_eq_four.mpr ⟨_,_,_,_, hi.ne hij, hi.ne hik, hi.ne hil,
          hi.ne hjk, hi.ne hjl, hi.ne hkl, rfl⟩
    apply cospherical_of_circle_zero
    · rw [disc_cast hd]
      exact_mod_cast htr i j k hij hik hjk
    · rw [circle_cast hd, hz, Int.cast_zero]

theorem iff_good {n : ℕ} (hn : 3 ≤ n) : Erdos213For n ↔
    ∃ (d : Fin n → Fin n → ℤ) (a b c : Fin n), Good d a b c := by
  refine ⟨necessary hn, ?_⟩
  rintro ⟨_,_,_,_,hd⟩
  exact sufficient hd

end Erdos213.DistanceTable
