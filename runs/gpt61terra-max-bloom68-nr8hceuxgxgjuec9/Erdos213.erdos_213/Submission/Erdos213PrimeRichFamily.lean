import Submission.Erdos213Seven

/-! A primitive general-position family with arbitrarily rich prime support. -/
namespace Erdos213PrimeRichFamily
open EuclideanGeometry
open scoped EuclideanGeometry

theorem primitive_distance_gcd (t : ℕ) (ht : Odd t) :
    Nat.gcd (Nat.gcd (8*t) (5*t)) (t^2+4) = 1 := by
  have hg : Nat.gcd (8*t) (5*t) = t := by
    rw [Nat.gcd_mul_right]
    norm_num
  rw [hg]
  have h2 : t.Coprime 2 := Nat.coprime_two_right.mpr ht
  have h4 : t.Coprime 4 := by simpa using h2.pow_right 2
  apply Nat.Coprime.gcd_eq_one
  exact (Nat.coprime_add_iff_right (dvd_pow_self t (by norm_num))).mpr h4

def coord (t : ℝ) : Fin 4 → ℝ × ℝ :=
  ![(-4*t,0),(4*t,0),(0,3*t),(0,t^2-4)]

noncomputable def point (t : ℝ) (i : Fin 4) : ℝ² :=
  WithLp.toLp 2 ![(coord t i).1,(coord t i).2]

@[simp] lemma point_x (t : ℝ) (i : Fin 4) : point t i 0 = (coord t i).1 := by simp [point]
@[simp] lemma point_y (t : ℝ) (i : Fin 4) : point t i 1 = (coord t i).2 := by simp [point]

def len (t : ℝ) : Fin 4 → Fin 4 → ℝ := ![
  ![0,8*t,5*t,t^2+4],
  ![8*t,0,5*t,t^2+4],
  ![5*t,5*t,0,(t-4)*(t+1)],
  ![t^2+4,t^2+4,(t-4)*(t+1),0]]

def lenInt (t : ℤ) : Fin 4 → Fin 4 → ℤ := ![
  ![0,8*t,5*t,t^2+4],
  ![8*t,0,5*t,t^2+4],
  ![5*t,5*t,0,(t-4)*(t+1)],
  ![t^2+4,t^2+4,(t-4)*(t+1),0]]

lemma len_cast (t : ℤ) (i j : Fin 4) : (lenInt t i j : ℝ) = len t i j := by
  fin_cases i <;> fin_cases j <;> norm_num [lenInt,len]

lemma len_nonneg (t : ℝ) (ht : 4 < t) (i j : Fin 4) : 0 ≤ len t i j := by
  have h1 : 0 < t := by linarith
  have h2 : 0 < t-4 := by linarith
  have h3 : 0 < t+1 := by linarith
  fin_cases i <;> fin_cases j <;> norm_num [len] <;> positivity

lemma point_dist_sq (t : ℝ) (i j : Fin 4) :
    dist (point t i) (point t j)^2 = (len t i j)^2 := by
  rw [Erdos213Seven.dist_sq_coords]
  simp only [Erdos213Seven.realD2, point_x, point_y]
  fin_cases i <;> fin_cases j <;> norm_num [coord,len] <;> ring

lemma point_dist (t : ℝ) (ht : 4 < t) (i j : Fin 4) :
    dist (point t i) (point t j) = len t i j := by
  have hd := point_dist_sq t i j
  have h1 := len_nonneg t ht i j
  have h2 : 0 ≤ dist (point t i) (point t j) := dist_nonneg
  nlinarith

set_option maxHeartbeats 0 in
lemma all_areas_nonzero (t : ℝ) (ht : 4 < t) (i j k : Fin 4)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    Erdos213Seven.realArea2 (point t i) (point t j) (point t k) ≠ 0 := by
  have ht0 : 0 < t := by linarith
  have ht2 : 0 < t-2 := by linarith
  have ht4 : 0 < t-4 := by linarith
  have ht1 : 0 < t+1 := by linarith
  have h1 : 0 < 24*t^2 := by positivity
  have h2 : 0 < 8*t*(t-2)*(t+2) := by positivity
  have h3 : 0 < 4*t*(t-4)*(t+1) := by positivity
  intro he
  simp only [Erdos213Seven.realArea2, point_x, point_y] at he
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [coord]
  all_goals
    have hq : 0 < t^2-3*t-4 := by nlinarith [sq_nonneg (t-4)]
    have hq2 : 0 < t^2-4 := by nlinarith [sq_nonneg (t-2)]
    have hp : 0 < t*(t^2-3*t-4) := mul_pos ht0 hq
    have hp2 : 0 < t*(t^2-4) := mul_pos ht0 hq2
    first
    | rcases he with he | he <;> nlinarith
    | nlinarith

lemma point_not_collinear (t : ℝ) (ht : 4 < t) (i j k : Fin 4)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    ¬ Collinear ℝ ({point t i,point t j,point t k} : Set ℝ²) := by
  intro h
  exact all_areas_nonzero t ht i j k hij hjk hik
    (Erdos213Seven.collinear_area_zero _ _ _ h)

lemma len_pos (t : ℝ) (ht : 4 < t) (i j : Fin 4) (hij : i ≠ j) :
    0 < len t i j := by
  have ht0 : 0 < t := by linarith
  have ht4 : 0 < t-4 := by linarith
  have ht1 : 0 < t+1 := by linarith
  fin_cases i <;> fin_cases j <;> simp_all [len] <;> positivity

lemma point_injective (t : ℝ) (ht : 4 < t) : Function.Injective (point t) := by
  intro i j heq
  by_contra hij
  have hp := len_pos t ht i j hij
  have hd := point_dist t ht i j
  rw [heq, dist_self] at hd
  linarith


@[simp] lemma coord_zero (t : ℝ) : coord t 0 = (-4*t,0) := by simp [coord]
@[simp] lemma coord_one (t : ℝ) : coord t 1 = (4*t,0) := by simp [coord]
@[simp] lemma coord_two (t : ℝ) : coord t 2 = (0,3*t) := by simp [coord]
@[simp] lemma coord_three (t : ℝ) : coord t 3 = (0,t^2-4) := by simp [coord]

lemma incircle_factor (t : ℝ) :
    Erdos213Seven.realIncircle (point t 0) (point t 1) (point t 2) (point t 3) =
      8*t^2*(t-4)*(t+1)*(t+6)*(3*t-2) := by
  simp only [Erdos213Seven.realIncircle, Erdos213Seven.realD2, point_x, point_y,
    coord_zero, coord_one, coord_two, coord_three]
  ring

lemma not_cospherical_all (t : ℝ) (ht : 4 < t) :
    ¬ Cospherical ({point t 0,point t 1,point t 2,point t 3} : Set ℝ²) := by
  have ht0 : 0 < t := by linarith
  have ht4 : 0 < t-4 := by linarith
  have ht1 : 0 < t+1 := by linarith
  have ht6 : 0 < t+6 := by linarith
  have ht3 : 0 < 3*t-2 := by linarith
  have hp : 0 < 8*t^2*(t-4)*(t+1)*(t+6)*(3*t-2) := by positivity
  intro hh
  have hh' := Erdos213Seven.cospherical_incircle_zero _ _ _ _ hh
  rw [incircle_factor] at hh'
  linarith


lemma range_eq_four (t : ℝ) : Set.range (point t) =
    ({point t 0,point t 1,point t 2,point t 3} : Set ℝ²) := by
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i <;> simp
  · intro hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩

/-- Every integer parameter t > 4 gives four points satisfying all four
conditions in the Erdős 213 specification. -/
theorem family_configuration (t : ℤ) (ht : 4 < t) :
    let S := Set.range (point (t : ℝ))
    S.Finite ∧ S.ncard = 4 ∧ NonTrilinear S ∧
      (∀ Q : Set ℝ², Q ⊆ S ∧ Q.ncard = 4 → ¬ Cospherical Q) ∧
      S.Pairwise (fun a b => dist a b ∈ Set.range (Int.cast : ℤ → ℝ)) := by
  have htR : (4 : ℝ) < t := by exact_mod_cast ht
  have hi := point_injective (t : ℝ) htR
  have hcard : (Set.range (point (t : ℝ))).ncard = 4 := by
    simpa using Set.ncard_range_of_injective hi
  refine ⟨Set.finite_range _,hcard,?_,?_,?_⟩
  · intro a ha b hb c hc hab hbc hac
    obtain ⟨i,rfl⟩ := ha
    obtain ⟨j,rfl⟩ := hb
    obtain ⟨k,rfl⟩ := hc
    exact point_not_collinear (t : ℝ) htR i j k (fun h => hab (congrArg (point (t : ℝ)) h))
      (fun h => hbc (congrArg (point (t : ℝ)) h))
      (fun h => hac (congrArg (point (t : ℝ)) h))
  · intro Q ⟨hsub,hQ⟩
    have hEq : Q = Set.range (point (t : ℝ)) :=
      Set.eq_of_subset_of_ncard_le hsub (by rw [hcard,hQ]) (Set.finite_range _)
    rw [hEq, range_eq_four]
    exact not_cospherical_all (t : ℝ) htR
  · intro a ha b hb hab
    obtain ⟨i,rfl⟩ := ha
    obtain ⟨j,rfl⟩ := hb
    refine ⟨lenInt t i j, ?_⟩
    rw [point_dist _ htR, ← len_cast]

/-- Arbitrarily large prime support occurs in one edge, even though the
whole set of six distances is primitive. -/
theorem arbitrary_rich_primitive_parameters (N : ℕ) :
    ∃ t : ℕ, Odd t ∧ 4 < t ∧
      Nat.gcd (Nat.gcd (8*t) (5*t)) (t^2+4) = 1 ∧
      N ≤ (8*t).primeFactors.card := by
  have hinf : ({p : ℕ | p.Prime} \ {2}).Infinite :=
    Nat.infinite_setOfPred_prime.sdiff (Set.finite_singleton 2)
  obtain ⟨s,hs,hscard⟩ := hinf.exists_subset_card_eq N
  have hsprime (p : ℕ) (hp : p ∈ s) : p.Prime := (hs hp).1
  have hsodd (p : ℕ) (hp : p ∈ s) : Odd p :=
    (hsprime p hp).odd_of_ne_two (by simpa using (hs hp).2)
  let prod : ℕ := ∏ p ∈ s, p
  have hprodpos : 0 < prod := Finset.prod_pos (fun p hp => (hsprime p hp).pos)
  have hprododd : Odd prod := by
    apply Finset.prod_induction (fun p : ℕ => p) Odd (fun _ _ ha hb => ha.mul hb) (by norm_num)
    exact hsodd
  let t := 5*prod
  have htodd : Odd t := (by norm_num : Odd 5).mul hprododd
  have htlarge : 4 < t := by dsimp [t]; nlinarith
  have hfac : prod.primeFactors = s := Nat.primeFactors_prod hsprime
  have hsub : s ⊆ t.primeFactors := by
    dsimp [t]
    rw [Nat.primeFactors_mul (by norm_num : (5 : ℕ) ≠ 0) (ne_of_gt hprodpos),hfac]
    exact Finset.subset_union_right
  have htsub : t.primeFactors ⊆ (8*t).primeFactors := by
    intro p hp
    obtain ⟨hpp, hpdvd, htnz⟩ := Nat.mem_primeFactors.mp hp
    apply Nat.mem_primeFactors.mpr
    refine ⟨hpp, dvd_mul_of_dvd_right hpdvd 8, ?_⟩
    exact Nat.mul_ne_zero (by norm_num) htnz
  refine ⟨t,htodd,htlarge,primitive_distance_gcd t htodd,?_⟩
  have hh := Finset.card_le_card (hsub.trans htsub)
  rwa [hscard] at hh


/-- The four distinct distance values have gcd one; the other two edges
repeat `5t` and `t^2+4`. -/
theorem full_distance_gcd_one (t : ℕ) (ht : Odd t) :
    Nat.gcd (Nat.gcd (Nat.gcd (8*t) (5*t)) (t^2+4)) ((t-4)*(t+1)) = 1 := by
  rw [primitive_distance_gcd t ht]
  simp

/-- Genuine four-point configurations with primitive distances and
arbitrarily large prime support. -/
theorem arbitrarily_rich_family (N : ℕ) :
    ∃ t : ℕ, Odd t ∧ 4 < t ∧
      Nat.gcd (Nat.gcd (Nat.gcd (8*t) (5*t)) (t^2+4)) ((t-4)*(t+1)) = 1 ∧
      N ≤ (8*t).primeFactors.card ∧
      dist (point ((t : ℤ) : ℝ) 0) (point ((t : ℤ) : ℝ) 1) = ((8*t : ℕ) : ℝ) ∧
      (let S := Set.range (point ((t : ℤ) : ℝ))
       S.Finite ∧ S.ncard = 4 ∧ NonTrilinear S ∧
         (∀ Q : Set ℝ², Q ⊆ S ∧ Q.ncard = 4 → ¬ Cospherical Q) ∧
         S.Pairwise (fun a b => dist a b ∈ Set.range (Int.cast : ℤ → ℝ))) := by
  obtain ⟨t,htodd,htlarge,hg,hn⟩ := arbitrary_rich_primitive_parameters N
  have htZ : (4 : ℤ) < t := by exact_mod_cast htlarge
  have htR : (4 : ℝ) < ((t : ℤ) : ℝ) := by exact_mod_cast htZ
  refine ⟨t,htodd,htlarge,full_distance_gcd_one t htodd,hn,?_,family_configuration (t : ℤ) htZ⟩
  rw [point_dist _ htR]
  norm_num [len]

#print axioms primitive_distance_gcd
#print axioms point_dist
#print axioms all_areas_nonzero
#print axioms point_injective
#print axioms not_cospherical_all
#print axioms family_configuration
#print axioms arbitrary_rich_primitive_parameters
#print axioms arbitrarily_rich_family
end Erdos213PrimeRichFamily
