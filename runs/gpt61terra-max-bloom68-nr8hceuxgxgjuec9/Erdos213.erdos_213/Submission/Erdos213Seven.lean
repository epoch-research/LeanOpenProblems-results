import Submission.Spec

/-!
A kernel-checkable witness for Erdős 213 at seven points.
The integer-coordinate 7-cluster is from Kurz, Noll, Rathbun, Simmons,
"Constructing 7-clusters", arXiv:1312.2318, Section 2.
None of the admitted theorems in `Submission.Spec` is used.
-/

open EuclideanGeometry

namespace Erdos213Seven

abbrev LatticePoint := ℤ × ℤ

def coord : Fin 7 → LatticePoint := ![
  (0, 0),
  (374400, -2230800),
  (1081600, -1488240),
  (-453024, -1630200),
  (426725, -1630200),
  (569088, -1291680),
  (-439040, -1308720)]

def distances : Fin 7 → Fin 7 → ℤ := ![
  ![0, 2262000, 1839760, 1691976, 1685125, 1411488, 1380400],
  ![2262000, 0, 1025440, 1022424, 602875, 959088, 1229600],
  ![1839760, 1025440, 0, 1541176, 670085, 548912, 1531200],
  ![1691976, 1022424, 1541176, 0, 879749, 1076712, 321784],
  ![1685125, 602875, 670085, 879749, 0, 367237, 923525],
  ![1411488, 959088, 548912, 1076712, 367237, 0, 1008272],
  ![1380400, 1229600, 1531200, 321784, 923525, 1008272, 0]]

def d2 (p q : LatticePoint) : ℤ := (q.1-p.1)^2 + (q.2-p.2)^2

def area2 (a b c : LatticePoint) : ℤ :=
  (b.1-a.1)*(c.2-a.2) - (b.2-a.2)*(c.1-a.1)

def incircle (a b c d : LatticePoint) : ℤ :=
  let x := b.1-a.1
  let y := b.2-a.2
  let z := d2 a b
  let X := c.1-a.1
  let Y := c.2-a.2
  let Z := d2 a c
  let u := d.1-a.1
  let v := d.2-a.2
  let w := d2 a d
  x*(Y*w-Z*v) - y*(X*w-Z*u) + z*(X*v-Y*u)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem all_squared_distances : ∀ i j : Fin 7,
    d2 (coord i) (coord j) = (distances i j)^2 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem all_distances_nonneg : ∀ i j : Fin 7, 0 ≤ distances i j := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem coords_injective : Function.Injective coord := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem all_areas_nonzero : ∀ i j k : Fin 7, i ≠ j → j ≠ k → i ≠ k →
    area2 (coord i) (coord j) (coord k) ≠ 0 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem all_incircles_nonzero : ∀ i j k l : Fin 7,
    i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
    incircle (coord i) (coord j) (coord k) (coord l) ≠ 0 := by decide

noncomputable def embed (p : LatticePoint) : ℝ² :=
  WithLp.toLp 2 ![(p.1 : ℝ), (p.2 : ℝ)]

noncomputable def point (i : Fin 7) : ℝ² := embed (coord i)

@[simp] theorem embed_x (p : LatticePoint) : embed p 0 = (p.1 : ℝ) := by simp [embed]
@[simp] theorem embed_y (p : LatticePoint) : embed p 1 = (p.2 : ℝ) := by simp [embed]

def realD2 (p q : ℝ²) : ℝ := (q 0-p 0)^2 + (q 1-p 1)^2

def realArea2 (a b c : ℝ²) : ℝ :=
  (b 0-a 0)*(c 1-a 1) - (b 1-a 1)*(c 0-a 0)

def realIncircle (a b c d : ℝ²) : ℝ :=
  let x := b 0-a 0
  let y := b 1-a 1
  let z := realD2 a b
  let X := c 0-a 0
  let Y := c 1-a 1
  let Z := realD2 a c
  let u := d 0-a 0
  let v := d 1-a 1
  let w := realD2 a d
  x*(Y*w-Z*v) - y*(X*w-Z*u) + z*(X*v-Y*u)

lemma dist_sq_coords (a b : ℝ²) : dist a b ^ 2 = realD2 a b := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs, realD2]
  ring

lemma realD2_embed (a b : LatticePoint) : realD2 (embed a) (embed b) = (d2 a b : ℝ) := by
  simp only [realD2, embed_x, embed_y, d2, Int.cast_add, Int.cast_pow, Int.cast_sub]

lemma realArea2_embed (a b c : LatticePoint) :
    realArea2 (embed a) (embed b) (embed c) = (area2 a b c : ℝ) := by
  simp only [realArea2, embed_x, embed_y, area2, Int.cast_sub, Int.cast_mul]

lemma realIncircle_embed (a b c d : LatticePoint) :
    realIncircle (embed a) (embed b) (embed c) (embed d) = (incircle a b c d : ℝ) := by
  simp only [realIncircle, embed_x, embed_y, realD2_embed, incircle,
    Int.cast_sub, Int.cast_mul, Int.cast_add]

/-- Any collinear triple has vanishing oriented area. -/
lemma collinear_area_zero (a b c : ℝ²) (h : Collinear ℝ ({a,b,c} : Set ℝ²)) :
    realArea2 a b c = 0 := by
  obtain ⟨v,hv⟩ := (collinear_iff_of_mem (show a ∈ ({a,b,c} : Set ℝ²) by simp)).mp h
  obtain ⟨r,hr⟩ := hv b (by simp)
  obtain ⟨s,hs⟩ := hv c (by simp)
  have hr0 := congrArg (fun q : ℝ² => q 0) hr
  have hr1 := congrArg (fun q : ℝ² => q 1) hr
  have hs0 := congrArg (fun q : ℝ² => q 0) hs
  have hs1 := congrArg (fun q : ℝ² => q 1) hs
  simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hr0 hr1 hs0 hs1
  simp only [realArea2]
  rw [hr0, hr1, hs0, hs1]
  ring

/-- Four cospherical points have a vanishing translated incircle determinant. -/
lemma cospherical_incircle_zero (a b c d : ℝ²)
    (h : Cospherical ({a,b,c,d} : Set ℝ²)) : realIncircle a b c d = 0 := by
  obtain ⟨o,r,hr⟩ := h
  have ha := hr a (by simp)
  have hb := hr b (by simp)
  have hc := hr c (by simp)
  have hd := hr d (by simp)
  have ha2 := congrArg (fun t : ℝ => t ^ 2) ha
  have hb2 := congrArg (fun t : ℝ => t ^ 2) hb
  have hc2 := congrArg (fun t : ℝ => t ^ 2) hc
  have hd2 := congrArg (fun t : ℝ => t ^ 2) hd
  rw [dist_sq_coords] at ha2 hb2 hc2 hd2
  have eb : realD2 a b = 2*(o 0-a 0)*(b 0-a 0) + 2*(o 1-a 1)*(b 1-a 1) := by
    simp only [realD2] at *
    nlinarith
  have ec : realD2 a c = 2*(o 0-a 0)*(c 0-a 0) + 2*(o 1-a 1)*(c 1-a 1) := by
    simp only [realD2] at *
    nlinarith
  have ed : realD2 a d = 2*(o 0-a 0)*(d 0-a 0) + 2*(o 1-a 1)*(d 1-a 1) := by
    simp only [realD2] at *
    nlinarith
  simp only [realIncircle]
  rw [eb, ec, ed]
  ring

lemma point_injective : Function.Injective point := by
  intro i j h
  apply coords_injective
  have h0 := congrArg (fun z : ℝ² => z 0) h
  have h1 := congrArg (fun z : ℝ² => z 1) h
  simp only [point, embed_x] at h0
  simp only [point, embed_y] at h1
  apply Prod.ext
  · exact Int.cast_injective h0
  · exact Int.cast_injective h1

lemma point_distance (i j : Fin 7) : dist (point i) (point j) = (distances i j : ℝ) := by
  have hd : dist (point i) (point j) ^ 2 = (distances i j : ℝ) ^ 2 := by
    rw [dist_sq_coords]
    simp only [point, realD2_embed]
    exact_mod_cast all_squared_distances i j
  have hn : 0 ≤ (distances i j : ℝ) := by exact_mod_cast all_distances_nonneg i j
  have hnn : 0 ≤ dist (point i) (point j) := dist_nonneg
  nlinarith

lemma point_not_collinear (i j k : Fin 7) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    ¬ Collinear ℝ ({point i, point j, point k} : Set ℝ²) := by
  intro h
  have hh := collinear_area_zero (point i) (point j) (point k) h
  simp only [point, realArea2_embed] at hh
  have ht : area2 (coord i) (coord j) (coord k) = 0 := by exact_mod_cast hh
  exact all_areas_nonzero i j k hij hjk hik ht

lemma point_not_cospherical (i j k l : Fin 7) (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    ¬ Cospherical ({point i, point j, point k, point l} : Set ℝ²) := by
  intro h
  have hh := cospherical_incircle_zero (point i) (point j) (point k) (point l) h
  simp only [point, realIncircle_embed] at hh
  have ht : incircle (coord i) (coord j) (coord k) (coord l) = 0 := by exact_mod_cast hh
  exact all_incircles_nonzero i j k l hij hik hil hjk hjl hkl ht

/-- A fully verified witness for the original specification at size seven. -/
theorem erdos213For_seven : Erdos213.Erdos213For 7 := by
  refine ⟨Set.range point, Set.finite_range point, ?_, ?_, ?_, ?_⟩
  · simpa using Set.ncard_range_of_injective point_injective
  · intro a ha b hb c hc hab hbc hac
    obtain ⟨i,rfl⟩ := ha
    obtain ⟨j,rfl⟩ := hb
    obtain ⟨k,rfl⟩ := hc
    exact point_not_collinear i j k (fun h => hab (congrArg point h))
      (fun h => hbc (congrArg point h)) (fun h => hac (congrArg point h))
  · intro Q ⟨hQ,hcard⟩
    obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,rfl⟩ := Set.ncard_eq_four.mp hcard
    have ha : a ∈ Set.range point := hQ (by simp)
    have hb : b ∈ Set.range point := hQ (by simp)
    have hc : c ∈ Set.range point := hQ (by simp)
    have hd : d ∈ Set.range point := hQ (by simp)
    obtain ⟨i,rfl⟩ := ha
    obtain ⟨j,rfl⟩ := hb
    obtain ⟨k,rfl⟩ := hc
    obtain ⟨l,rfl⟩ := hd
    exact point_not_cospherical i j k l (fun h => hab (congrArg point h))
      (fun h => hac (congrArg point h)) (fun h => had (congrArg point h))
      (fun h => hbc (congrArg point h)) (fun h => hbd (congrArg point h))
      (fun h => hcd (congrArg point h))
  · intro a ha b hb hab
    obtain ⟨i,rfl⟩ := ha
    obtain ⟨j,rfl⟩ := hb
    exact ⟨distances i j, (point_distance i j).symm⟩

/-- A subset of a witness is a witness. -/
theorem erdos213For_mono {m n : ℕ} (hmn : m ≤ n)
    (hn : Erdos213.Erdos213For n) : Erdos213.Erdos213For m := by
  obtain ⟨S, hfin, hcard, htri, hcircle, hint⟩ := hn
  obtain ⟨T, hTS, hTcard⟩ := Set.exists_subset_card_eq (s := S) (by omega : m ≤ S.ncard)
  refine ⟨T, hfin.subset hTS, hTcard, htri.mono hTS, ?_, hint.mono hTS⟩
  intro Q hQ
  exact hcircle Q ⟨hQ.1.trans hTS, hQ.2⟩

theorem erdos213For_le_seven (n : ℕ) (hn : n ≤ 7) : Erdos213.Erdos213For n :=
  erdos213For_mono hn erdos213For_seven

#print axioms erdos213For_seven
#print axioms erdos213For_le_seven

end Erdos213Seven
