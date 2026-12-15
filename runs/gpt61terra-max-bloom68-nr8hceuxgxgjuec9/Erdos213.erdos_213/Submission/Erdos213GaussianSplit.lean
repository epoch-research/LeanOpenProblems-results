import Submission.Erdos213InertPrime

/-!
Splitting-prime restrictions for characteristic-one integral-distance sets.
-/
namespace Erdos213GaussianSplit
open EuclideanGeometry Erdos213ParityResearch Erdos213InertPrime
open scoped EuclideanGeometry

/-- Every nondegenerate integral Pythagorean triple has a prime factor
congruent to one modulo four in its hypotenuse. -/
theorem pythagorean_hypotenuse_split_prime (x y z : ℤ)
    (h : PythagoreanTriple x y z) (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ p : ℕ, p.Prime ∧ p % 4 = 1 ∧ (p : ℤ) ∣ z := by
  let g : ℕ := Int.gcd x y
  have hg : g ≠ 0 := by
    intro hh
    have hz := Int.gcd_eq_zero_iff.mp hh
    exact hx hz.1
  let X : ℤ := x / (g : ℤ)
  let Y : ℤ := y / (g : ℤ)
  let Z : ℤ := z / (g : ℤ)
  have hxrep : X * (g : ℤ) = x := Int.ediv_mul_cancel (Int.gcd_dvd_left x y)
  have hyrep : Y * (g : ℤ) = y := Int.ediv_mul_cancel (Int.gcd_dvd_right x y)
  have hzrep : Z * (g : ℤ) = z := Int.ediv_mul_cancel h.gcd_dvd
  have hX : X ≠ 0 := by intro hh; rw [hh,zero_mul] at hxrep; exact hx hxrep.symm
  have hY : Y ≠ 0 := by intro hh; rw [hh,zero_mul] at hyrep; exact hy hyrep.symm
  have hcop : Int.gcd X Y = 1 := by
    dsimp [X,Y,g]
    rw [Int.gcd_div (Int.gcd_dvd_left x y) (Int.gcd_dvd_right x y)]
    simpa only [Int.natAbs_natCast] using Nat.div_self (Nat.pos_of_ne_zero hg)
  have hnorm : PythagoreanTriple X Y Z := h.normalize
  obtain ⟨m,n,hleg,hyp,hgc,hpar⟩ := PythagoreanTriple.coprime_classification.mp ⟨hnorm,hcop⟩
  have hm : m ≠ 0 := by
    intro hm
    rcases hleg with ⟨_,hy'⟩ | ⟨hx',_⟩
    · simp [hm] at hy'; exact hY hy'
    · simp [hm] at hx'; exact hX hx'
  have hn : n ≠ 0 := by
    intro hn
    rcases hleg with ⟨_,hy'⟩ | ⟨hx',_⟩
    · simp [hn] at hy'; exact hY hy'
    · simp [hn] at hx'; exact hX hx'
  let N : ℤ := m^2+n^2
  have hm2 : 1 ≤ m^2 := by have hh := sq_pos_of_ne_zero hm; omega
  have hn2 : 1 ≤ n^2 := by have hh := sq_pos_of_ne_zero hn; omega
  have hN : 2 ≤ N := by dsimp [N]; omega
  have hNnat : 1 < N.natAbs := by
    have hh : (1 : ℤ) < N := by omega
    have hh' : (1 : ℤ) < (N.natAbs : ℤ) := by rw [Int.natAbs_of_nonneg (by omega)]; exact hh
    exact_mod_cast hh'
  have hNmod : N % 2 = 1 := by
    dsimp [N]
    have hs (r : ℤ) : r^2 % 2 = r % 2 := by
      rw [pow_two, Int.mul_emod]
      rcases Int.emod_two_eq_zero_or_one r with hr | hr <;> simp [hr]
    rw [Int.add_emod, hs m, hs n]
    rcases hpar with ⟨hm',hn'⟩ | ⟨hm',hn'⟩ <;> simp [hm',hn']
  have hsquare : IsSquare (-1 : ZMod N.natAbs) :=
    ZMod.isSquare_neg_one_of_eq_sq_add_sq_of_isCoprime rfl (Int.isCoprime_iff_gcd_eq_one.mpr hgc)
  obtain ⟨p,hp,hpdvd⟩ := Nat.exists_prime_and_dvd (by omega : N.natAbs ≠ 1)
  have hpN : (p : ℤ) ∣ N := Int.natCast_dvd.mpr hpdvd
  have hp3 : p % 4 ≠ 3 :=
    Nat.mod_four_ne_three_of_mem_primeFactors_of_isSquare_neg_one
      (Nat.mem_primeFactors.mpr ⟨hp,hpdvd,by omega⟩) hsquare
  have hp2 : p ≠ 2 := by
    intro hp2
    subst p
    have hh : N % 2 = 0 := Int.emod_eq_zero_of_dvd hpN
    omega
  have hpodd : p % 2 = 1 := (hp.eq_two_or_odd.resolve_left hp2)
  have hp4 : p % 4 = 1 := by have hh := Nat.mod_lt p (by omega : 0 < 4); omega
  have hpZ : (p : ℤ) ∣ Z := by
    rcases hyp with hZ | hZ
    · rw [hZ]; exact hpN
    · rw [hZ]; exact dvd_neg.mpr hpN
  refine ⟨p,hp,hp4,?_⟩
  rw [←hzrep]
  exact dvd_mul_of_dvd_left hpZ _

def GaussianSplitFree (z : ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 1 → ¬ (p : ℤ) ∣ z

/-- In a nondegenerate integer triangle with square Heron discriminant, if
both sides at a vertex have no prime factor congruent to 1 modulo 4, then the
angle at that vertex is a right angle. -/
theorem heron_square_splitfree_right (a b c w : ℤ)
    (hH : heronSq (a^2) (b^2) (c^2) = w^2) (hw : w ≠ 0)
    (ha : GaussianSplitFree a) (hb : GaussianSplitFree b) : a^2+b^2=c^2 := by
  have hid : (a^2+b^2-c^2)^2 + heronSq (a^2) (b^2) (c^2) = (2*a*b)^2 := by
    simp only [heronSq]; ring
  rw [hH] at hid
  have hpyth : PythagoreanTriple (a^2+b^2-c^2) w (2*a*b) := by
    simpa only [PythagoreanTriple, pow_two] using hid
  by_contra hne
  have hn : a^2+b^2-c^2 ≠ 0 := sub_ne_zero.mpr hne
  obtain ⟨p,hp,hp4,hpdiv⟩ := pythagorean_hypotenuse_split_prime _ _ _ hpyth hn hw
  have hpnot2 : ¬ (p : ℤ) ∣ 2 := by
    intro hdiv
    have hle : (p : ℤ) ≤ 2 := Int.le_of_dvd (by norm_num) hdiv
    have hle' : p ≤ 2 := by exact_mod_cast hle
    have hpge := hp.two_le
    omega
  have hprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  rcases hprime.dvd_mul.mp hpdiv with hpa | hpb
  · rcases hprime.dvd_mul.mp hpa with hp2 | hpa
    · exact hpnot2 hp2
    · exact ha p hp hp4 hpa
  · exact hb p hp hp4 hpb

/-- Heron's discriminant is strictly positive for a noncollinear triangle. -/
theorem noncollinear_heron_positive (a b c : ℝ²)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (htri : ¬ Collinear ℝ ({a,b,c} : Set ℝ²)) :
    0 < heronSq (dist a b ^ 2) (dist a c ^ 2) (dist b c ^ 2) := by
  have hA : 0 < dist a b := dist_pos.mpr hab
  have hB : 0 < dist a c := dist_pos.mpr hac
  have hC : 0 < dist b c := dist_pos.mpr hbc
  have hlt1 : dist a c < dist a b + dist b c := by
    apply dist_lt_dist_add_dist_iff.mpr
    intro hh
    exact htri hh.collinear
  have hlt2 : dist a b < dist a c + dist c b := by
    apply dist_lt_dist_add_dist_iff.mpr
    intro hh
    apply htri
    have he : ({a,c,b} : Set ℝ²) = {a,b,c} := by
      ext x; simp [or_comm]
    simpa only [he] using hh.collinear
  have hlt3 : dist b c < dist b a + dist a c := by
    apply dist_lt_dist_add_dist_iff.mpr
    intro hh
    apply htri
    simpa only [Set.insert_comm] using hh.collinear
  rw [dist_comm c b] at hlt2
  rw [dist_comm b a] at hlt3
  have hp1 : 0 < dist a b + dist a c + dist b c := by positivity
  have hp2 : 0 < -dist a b + dist a c + dist b c := by linarith
  have hp3 : 0 < dist a b - dist a c + dist b c := by linarith
  have hp4 : 0 < dist a b + dist a c - dist b c := by linarith
  have hid : heronSq (dist a b ^ 2) (dist a c ^ 2) (dist b c ^ 2) =
      (dist a b + dist a c + dist b c)*(-dist a b + dist a c + dist b c)*
        (dist a b - dist a c + dist b c)*(dist a b + dist a c - dist b c) := by
    simp only [heronSq]; ring
  rw [hid]
  positivity

/-- One nondegenerate triangle with square Heron discriminant certifies
common characteristic one for the entire integral-distance set. -/
def CharacteristicOne (S : Set ℝ²) : Prop :=
  ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ v : ℤ, v ≠ 0 ∧
    heronSq (intDist a b ^ 2) (intDist a c ^ 2) (intDist b c ^ 2) = v^2

lemma characteristic_one_all_triangles {S : Set ℝ²} (h : DistanceIntegral S)
    (hchar : CharacteristicOne S) {a b c : ℝ²} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) :
    ∃ w : ℤ, heronSq (intDist a b ^ 2) (intDist a c ^ 2) (intDist b c ^ 2) = w^2 := by
  obtain ⟨x,hx,y,hy,z,hz,v,hv,h0⟩ := hchar
  obtain ⟨w,hw⟩ := characteristic_normalized_product_square h hx hy hz ha hb hc
    1 v 1 (intDist a b) (intDist a c) (intDist b c) hv (by norm_num)
    (by simpa using h0) (by simp) (by simp) (by simp)
  exact ⟨w, by simpa using hw⟩

/-- The geometric form of the split-free right-angle condition. -/
theorem planar_splitfree_right {S : Set ℝ²} (h : DistanceIntegral S)
    (hchar : CharacteristicOne S) {a b c : ℝ²}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (htri : ¬ Collinear ℝ ({a,b,c} : Set ℝ²))
    (hAB : GaussianSplitFree (intDist a b)) (hAC : GaussianSplitFree (intDist a c)) :
    dist a b ^ 2 + dist a c ^ 2 = dist b c ^ 2 := by
  obtain ⟨w,hw⟩ := characteristic_one_all_triangles h hchar ha hb hc
  have hposR := noncollinear_heron_positive a b c hab hac hbc htri
  have hposZ : 0 < heronSq (intDist a b ^ 2) (intDist a c ^ 2) (intDist b c ^ 2) := by
    have hR : (0 : ℝ) < (heronSq (intDist a b ^ 2) (intDist a c ^ 2)
        (intDist b c ^ 2) : ℤ) := by
      simpa only [heronSq, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_pow,
        Int.cast_ofNat, intDist_cast h ha hb, intDist_cast h ha hc, intDist_cast h hb hc] using hposR
    exact_mod_cast hR
  have hwne : w ≠ 0 := by intro hh; rw [hh] at hw; simp at hw; omega
  have hh := heron_square_splitfree_right _ _ _ w hw hwne hAB hAC
  have hhR := congrArg (fun z : ℤ => (z : ℝ)) hh
  simpa only [Int.cast_add, Int.cast_pow, intDist_cast h ha hb,
    intDist_cast h ha hc, intDist_cast h hb hc] using hhR

/-- Three nonzero vectors in the real plane cannot be pairwise orthogonal. -/
lemma no_three_pairwise_right (a b c d : ℝ²)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : dist a b ^ 2 + dist a c ^ 2 = dist b c ^ 2)
    (hbd : dist a b ^ 2 + dist a d ^ 2 = dist b d ^ 2)
    (hcd : dist a c ^ 2 + dist a d ^ 2 = dist c d ^ 2) : False := by
  have huv : (b 0-a 0)*(c 0-a 0) + (b 1-a 1)*(c 1-a 1) = 0 := by
    simp only [plane_dist_sq] at hbc
    nlinarith [hbc]
  have huw : (b 0-a 0)*(d 0-a 0) + (b 1-a 1)*(d 1-a 1) = 0 := by
    simp only [plane_dist_sq] at hbd
    nlinarith [hbd]
  have hvw : (c 0-a 0)*(d 0-a 0) + (c 1-a 1)*(d 1-a 1) = 0 := by
    simp only [plane_dist_sq] at hcd
    nlinarith [hcd]
  have hu : 0 < (b 0-a 0)^2 + (b 1-a 1)^2 := by
    have hd : 0 < dist a b ^ 2 := sq_pos_of_pos (dist_pos.mpr hab)
    rw [plane_dist_sq] at hd
    nlinarith
  have hv : 0 < (c 0-a 0)^2 + (c 1-a 1)^2 := by
    have hd : 0 < dist a c ^ 2 := sq_pos_of_pos (dist_pos.mpr hac)
    rw [plane_dist_sq] at hd
    nlinarith
  let D : ℝ := (b 0-a 0)*(c 1-a 1) - (b 1-a 1)*(c 0-a 0)
  have hD : D ≠ 0 := by
    intro he
    have hid : ((b 0-a 0)*(c 0-a 0) + (b 1-a 1)*(c 1-a 1))^2 + D^2 =
        ((b 0-a 0)^2+(b 1-a 1)^2)*((c 0-a 0)^2+(c 1-a 1)^2) := by dsimp [D]; ring
    rw [huv,he] at hid
    have hp := mul_pos hu hv
    nlinarith
  have hD0 : D*(d 0-a 0) = 0 := by
    dsimp [D]
    linear_combination (c 1-a 1)*huw - (b 1-a 1)*hvw
  have hD1 : D*(d 1-a 1) = 0 := by
    dsimp [D]
    linear_combination (b 0-a 0)*hvw - (c 0-a 0)*huw
  have hd0 : d 0-a 0 = 0 := (mul_eq_zero.mp hD0).resolve_left hD
  have hd1 : d 1-a 1 = 0 := (mul_eq_zero.mp hD1).resolve_left hD
  apply had
  symm
  apply PiLp.ext
  intro i
  fin_cases i
  · change d 0 = a 0
    linarith [hd0]
  · change d 1 = a 1
    linarith [hd1]

/-- Under characteristic one, three different edges from the same vertex
cannot all avoid primes congruent to 1 modulo 4. -/
theorem no_three_splitfree_neighbors {S : Set ℝ²} (h : DistanceIntegral S)
    (hchar : CharacteristicOne S) (htri : NonTrilinear S)
    {a b c d : ℝ²} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hAB : GaussianSplitFree (intDist a b)) (hAC : GaussianSplitFree (intDist a c))
    (hAD : GaussianSplitFree (intDist a d)) : False := by
  have h1 := planar_splitfree_right h hchar ha hb hc hab hac hbc (htri ha hb hc hab hbc hac) hAB hAC
  have h2 := planar_splitfree_right h hchar ha hb hd hab had hbd (htri ha hb hd hab hbd had) hAB hAD
  have h3 := planar_splitfree_right h hchar ha hc hd hac had hcd (htri ha hc hd hac hcd had) hAC hAD
  exact no_three_pairwise_right a b c d hab hac had h1 h2 h3

def splitFreeNeighbors (S : Set ℝ²) (a : ℝ²) : Set ℝ² :=
  {b | b ∈ S ∧ b ≠ a ∧ GaussianSplitFree (intDist a b)}

/-- Every vertex has at most two split-free neighbours, independently of the
number of inert prime factors, anchor size, or diameter. -/
theorem splitfree_neighbor_card_le_two {S : Set ℝ²} (hf : S.Finite)
    (h : DistanceIntegral S) (hchar : CharacteristicOne S) (htri : NonTrilinear S)
    {a : ℝ²} (ha : a ∈ S) : (splitFreeNeighbors S a).ncard ≤ 2 := by
  have hF : (splitFreeNeighbors S a).Finite := hf.subset (fun _ hx => hx.1)
  by_contra hbad
  have hbig : 2 < (splitFreeNeighbors S a).ncard := by omega
  obtain ⟨b,c,d,hb,hc,hd,hbc,hbd,hcd⟩ := (Set.two_lt_ncard_iff hF).mp hbig
  exact no_three_splitfree_neighbors h hchar htri ha hb.1 hc.1 hd.1
    hb.2.1.symm hc.2.1.symm hd.2.1.symm hbc hbd hcd hb.2.2 hc.2.2 hd.2.2

def splitRichNeighbors (S : Set ℝ²) (a : ℝ²) : Set ℝ² :=
  {b | b ∈ S ∧ b ≠ a ∧ ¬ GaussianSplitFree (intDist a b)}

lemma not_splitfree_iff (z : ℤ) : ¬ GaussianSplitFree z ↔
    ∃ p : ℕ, p.Prime ∧ p % 4 = 1 ∧ (p : ℤ) ∣ z := by
  classical
  unfold GaussianSplitFree
  push Not
  rfl

/-- At every vertex at least |S|-3 incident distances have a prime divisor
which splits in the Gaussian integers. -/
theorem splitrich_neighbor_card_lower_bound {S : Set ℝ²} (hf : S.Finite)
    (h : DistanceIntegral S) (hchar : CharacteristicOne S) (htri : NonTrilinear S)
    {a : ℝ²} (ha : a ∈ S) : S.ncard - 3 ≤ (splitRichNeighbors S a).ncard := by
  classical
  have hsub : splitFreeNeighbors S a ⊆ S \ {a} := by
    intro b hb
    exact ⟨hb.1, by simpa using hb.2.1⟩
  have hfT : (splitFreeNeighbors S a).Finite := hf.subset (fun _ hb => hb.1)
  have hbound := splitfree_neighbor_card_le_two hf h hchar htri ha
  have hsingle : ({a} : Set ℝ²) ⊆ S := by simpa using ha
  have hminus : (S \ {a}).ncard = S.ncard-1 := by
    rw [Set.ncard_sdiff hsingle (by simp), Set.ncard_singleton]
  have heq : splitRichNeighbors S a = (S \ {a}) \ splitFreeNeighbors S a := by
    ext b
    simp only [splitRichNeighbors, splitFreeNeighbors, Set.mem_ofPred_eq, Set.mem_sdiff,
      Set.mem_singleton_iff]
    tauto
  rw [heq, Set.ncard_sdiff hsub hfT, hminus]
  omega

/-- In particular, every point of a characteristic-one general-position
configuration with at least four points is incident to a distance divisible
by some prime p = 1 mod 4. -/
theorem each_vertex_has_split_prime {S : Set ℝ²} (hf : S.Finite)
    (h : DistanceIntegral S) (hchar : CharacteristicOne S) (htri : NonTrilinear S)
    (hfour : 4 ≤ S.ncard) {a : ℝ²} (ha : a ∈ S) :
    ∃ b ∈ S, b ≠ a ∧ ∃ p : ℕ, p.Prime ∧ p % 4 = 1 ∧ (p : ℤ) ∣ intDist a b := by
  have hbound := splitrich_neighbor_card_lower_bound hf h hchar htri ha
  have hpos : 0 < (splitRichNeighbors S a).ncard := by omega
  have hfR : (splitRichNeighbors S a).Finite := hf.subset (fun _ hb => hb.1)
  obtain ⟨b,hb⟩ := (Set.ncard_pos hfR).mp hpos
  exact ⟨b,hb.1,hb.2.1,(not_splitfree_iff _).mp hb.2.2⟩

#print axioms pythagorean_hypotenuse_split_prime
#print axioms heron_square_splitfree_right
#print axioms noncollinear_heron_positive
#print axioms characteristic_one_all_triangles
#print axioms planar_splitfree_right
#print axioms no_three_splitfree_neighbors
#print axioms splitfree_neighbor_card_le_two
#print axioms splitrich_neighbor_card_lower_bound
#print axioms each_vertex_has_split_prime
end Erdos213GaussianSplit
