import Submission.Erdos213CharacteristicGap
import Submission.Erdos213OddPrime

/-!
Inert-prime ultrametricity for planar integral-distance sets.
The quadratic-character hypothesis is expressed using the common Heron
square class.  There is no bound on the anchor triangle or the distances.
-/
namespace Erdos213InertPrime
open Erdos213ParityResearch Erdos213CharacteristicGap
open scoped EuclideanGeometry

/-- A chosen integer representative `c` of one triangle's Heron square
class has square product with the normalized Heron invariant of every other
triangle, even if the triangles are disjoint. -/
theorem characteristic_normalized_product_square {S : Set ℝ²} (h : DistanceIntegral S)
    {a b c x y z : ℝ²} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (χ v u A B C : ℤ) (hv : v ≠ 0) (hu : u ≠ 0)
    (hchar : heronSq (intDist a b ^ 2) (intDist a c ^ 2) (intDist b c ^ 2) = χ*v^2)
    (hxy : intDist x y = u*A) (hxz : intDist x z = u*B) (hyz : intDist y z = u*C) :
    ∃ w : ℤ, χ * heronSq (A^2) (B^2) (C^2) = w^2 := by
  obtain ⟨w,hw⟩ := normalized_heron_product_square h ha hb hc hx hy hz
    1 u (intDist a b) (intDist a c) (intDist b c) A B C
    (by norm_num) hu (by simp) (by simp) (by simp) hxy hxz hyz
  rw [hchar] at hw
  apply square_after_cancel_square_factor v _ w hv
  calc
    v^2 * (χ * heronSq (A^2) (B^2) (C^2)) =
        (χ*v^2) * heronSq (A^2) (B^2) (C^2) := by ring
    _ = w^2 := hw

/-- In a field, a nonzero unique unit side forces the negative of the Heron
square class to be a square. -/
lemma one_unit_forces_negative_square {K : Type*} [Field K]
    (χ A B C w : K) (hA : A ≠ 0) (hB : B = 0) (hC : C = 0)
    (h : χ * heronSq (A^2) (B^2) (C^2) = w^2) : IsSquare (-χ) := by
  subst B
  subst C
  have h' : (-χ) * (A^2)^2 = w^2 := by simp [heronSq] at h; linear_combination h
  apply (isSquare_iff_exists_sq _).mpr
  refine ⟨w/(A^2), ?_⟩
  apply (mul_right_cancel₀ (pow_ne_zero 2 (pow_ne_zero 2 hA)))
  calc
    (-χ) * (A^2)^2 = w^2 := h'
    _ = (w / A^2)^2 * (A^2)^2 := by rw [← mul_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hA)]

lemma quotient_divisible_of_next_dvd (p r : ℤ) (k : ℕ) (hp : p ≠ 0)
    (h : p^(k+1) ∣ r) : p ∣ r / p^k := by
  obtain ⟨v,hv⟩ := h
  have hre : r = p^k*(p*v) := by rw [hv,pow_succ]; ring
  rw [hre, Int.mul_ediv_cancel_left _ (pow_ne_zero k hp)]
  exact dvd_mul_right p v

lemma next_dvd_of_quotient_divisible (p r : ℤ) (k : ℕ)
    (h : p^k ∣ r) (hp : p ∣ r / p^k) : p^(k+1) ∣ r := by
  obtain ⟨v,hv⟩ := hp
  refine ⟨v, ?_⟩
  calc
    r = p^k*(r / p^k) := by rw [mul_comm]; exact (Int.ediv_mul_cancel h).symm
    _ = p^(k+1)*v := by rw [hv,pow_succ]; ring

/-- If the negative of a nonzero common Heron square class is a nonsquare
modulo a prime p, divisibility by every power of p is transitive on the point
set.  Equivalently, the smallest p-adic valuation in any triangle is attained
at least twice.  The reference triangle and the test triangle may be disjoint. -/
theorem inert_prime_ultrametric {S : Set ℝ²} (h : DistanceIntegral S)
    {a b c : ℝ²} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (χ v : ℤ) (hv : v ≠ 0)
    (hchar : heronSq (intDist a b ^ 2) (intDist a c ^ 2) (intDist b c ^ 2) = χ*v^2)
    (p : ℕ) (hp : p.Prime) (hns : ¬ IsSquare (-(χ : ZMod p)))
    (k : ℕ) {x y z : ℝ²} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (hxy : (p : ℤ)^k ∣ intDist x y) (hyz : (p : ℤ)^k ∣ intDist y z) :
    (p : ℤ)^k ∣ intDist x z := by
  let : Fact p.Prime := ⟨hp⟩
  have hpz : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  induction k with
  | zero => simp
  | succ k ih =>
    have hpow : (p : ℤ)^k ∣ (p : ℤ)^(k+1) := by rw [pow_succ]; exact dvd_mul_right _ _
    have hxyk : (p : ℤ)^k ∣ intDist x y := dvd_trans hpow hxy
    have hyzk : (p : ℤ)^k ∣ intDist y z := dvd_trans hpow hyz
    have hxzk : (p : ℤ)^k ∣ intDist x z := ih hxyk hyzk
    have hzyk : (p : ℤ)^k ∣ intDist z y := by rwa [intDist_symm z y]
    have hzy : (p : ℤ)^(k+1) ∣ intDist z y := by rwa [intDist_symm z y]
    have hY : (p : ℤ) ∣ intDist x y / (p : ℤ)^k := quotient_divisible_of_next_dvd _ _ _ hpz hxy
    have hZ : (p : ℤ) ∣ intDist z y / (p : ℤ)^k := quotient_divisible_of_next_dvd _ _ _ hpz hzy
    by_contra hnot
    have hX : ¬ (p : ℤ) ∣ intDist x z / (p : ℤ)^k := by
      intro hdiv
      exact hnot (next_dvd_of_quotient_divisible _ _ _ hxzk hdiv)
    have hrep (v : ℤ) (hv : (p : ℤ)^k ∣ v) : v = (p : ℤ)^k * (v / (p : ℤ)^k) := by
      rw [mul_comm]; exact (Int.ediv_mul_cancel hv).symm
    obtain ⟨w,hw⟩ := characteristic_normalized_product_square h ha hb hc hx hz hy χ v ((p : ℤ)^k)
      (intDist x z / (p : ℤ)^k) (intDist x y / (p : ℤ)^k) (intDist z y / (p : ℤ)^k)
      hv (pow_ne_zero k hpz) hchar (hrep _ hxzk) (hrep _ hxyk) (hrep _ hzyk)
    have hmod := congrArg (fun z : ℤ => (z : ZMod p)) hw
    simp only [Int.cast_mul, Int.cast_pow, heronSq, Int.cast_add, Int.cast_sub, Int.cast_ofNat] at hmod
    have hX' : ((intDist x z / (p : ℤ)^k : ℤ) : ZMod p) ≠ 0 := by
      intro hh
      exact hX ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hh)
    have hY' : ((intDist x y / (p : ℤ)^k : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hY
    have hZ' : ((intDist z y / (p : ℤ)^k : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hZ
    apply hns
    apply one_unit_forces_negative_square (χ : ZMod p)
      (intDist x z / (p : ℤ)^k : ℤ) (intDist x y / (p : ℤ)^k : ℤ)
      (intDist z y / (p : ℤ)^k : ℤ) (w : ZMod p) hX' hY' hZ'
    simpa only [heronSq] using hmod

/-- At an inert prime, divisibility of distances by a fixed prime power is
an equivalence relation on the whole set. -/
theorem inert_prime_equivalence {S : Set ℝ²} (h : DistanceIntegral S)
    {a b c : ℝ²} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (χ v : ℤ) (hv : v ≠ 0)
    (hchar : heronSq (intDist a b ^ 2) (intDist a c ^ 2) (intDist b c ^ 2) = χ*v^2)
    (p : ℕ) (hp : p.Prime) (hns : ¬ IsSquare (-(χ : ZMod p))) (k : ℕ) :
    Equivalence (fun x y : S => (p : ℤ)^k ∣ intDist x.1 y.1) := by
  constructor
  · intro x; simp [intDist]
  · intro x y hxy; rwa [intDist_symm]
  · intro x y z hxy hyz
    exact inert_prime_ultrametric h ha hb hc χ v hv hchar p hp hns k
      x.2 y.2 z.2 hxy hyz

/-- A prime of characteristic two has no nonsquares. -/
lemma odd_of_negative_nonsquare (χ : ℤ) (p : ℕ) (hns : ¬ IsSquare (-(χ : ZMod p))) : p ≠ 2 := by
  intro hh
  subst p
  apply hns
  have hall (z : ZMod 2) : IsSquare z := by
    fin_cases z
    · exact ⟨0, by norm_num; rfl⟩
    · exact ⟨1, by norm_num; rfl⟩
  exact hall _

/-- At an inert prime, the p^k-divisibility classes themselves admit at most
p^k labels.  Unlike a one-way colouring, labels are equal exactly when the
pairwise distance is divisible by p^k. -/
theorem inert_prime_exact_class_coloring {S : Set ℝ²} (h : DistanceIntegral S)
    {a b c : ℝ²} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (χ v : ℤ) (hv : v ≠ 0)
    (hchar : heronSq (intDist a b ^ 2) (intDist a c ^ 2) (intDist b c ^ 2) = χ*v^2)
    (p : ℕ) (hp : p.Prime) (hns : ¬ IsSquare (-(χ : ZMod p))) (k : ℕ) :
    ∃ color : S → Fin (p^k), ∀ x y : S,
      color x = color y ↔ (p : ℤ)^k ∣ intDist x.1 y.1 := by
  classical
  let : Setoid S := ⟨_, inert_prime_equivalence h ha hb hc χ v hv hchar p hp hns k⟩
  have hp2 : p ≠ 2 := odd_of_negative_nonsquare χ p hns
  obtain ⟨color,hcolor⟩ := Erdos213OddPrime.planar_odd_modulus_colorable
    (p^k) (hp.odd_of_ne_two hp2).pow h
  let rep : S → S := fun x => Quotient.out (Quotient.mk (inferInstance : Setoid S) x)
  have hrep (x : S) : Quotient.mk (inferInstance : Setoid S) (rep x) =
      Quotient.mk (inferInstance : Setoid S) x := Quotient.out_eq _
  refine ⟨fun x => color (rep x).1, ?_⟩
  intro x y
  constructor
  · intro he
    have hd : (p : ℤ)^k ∣ intDist (rep x).1 (rep y).1 := by
      simpa only [Nat.cast_pow] using hcolor (rep x).1 (rep x).2 (rep y).1 (rep y).2 he
    have hq : Quotient.mk (inferInstance : Setoid S) (rep x) =
        Quotient.mk (inferInstance : Setoid S) (rep y) := Quotient.sound hd
    rw [hrep,hrep] at hq
    exact Quotient.exact hq
  · intro hd
    have hq : Quotient.mk (inferInstance : Setoid S) x =
        Quotient.mk (inferInstance : Setoid S) y := Quotient.sound hd
    have he : rep x = rep y := congrArg Quotient.out hq
    change color (rep x).1 = color (rep y).1
    exact congrArg (fun v : S => color v.1) he

/-- If a colouring separates unrelated elements, one can canonically
recolour each entire equivalence class without increasing the colour count. -/
lemma exactify_coloring {α : Type*} (r : α → α → Prop) (hr : Equivalence r)
    (m : ℕ) (c : α → Fin m) (hc : ∀ x y, c x = c y → r x y) :
    ∃ d : α → Fin m, ∀ x y, d x = d y ↔ r x y := by
  classical
  let : Setoid α := ⟨r,hr⟩
  let rep : α → α := fun x => Quotient.out (Quotient.mk (inferInstance : Setoid α) x)
  have hrep (x : α) : Quotient.mk (inferInstance : Setoid α) (rep x) =
      Quotient.mk (inferInstance : Setoid α) x := Quotient.out_eq _
  refine ⟨fun x => c (rep x), ?_⟩
  intro x y
  constructor
  · intro he
    have hd : r (rep x) (rep y) := hc (rep x) (rep y) he
    have hq : Quotient.mk (inferInstance : Setoid α) (rep x) =
        Quotient.mk (inferInstance : Setoid α) (rep y) := Quotient.sound hd
    rw [hrep,hrep] at hq
    exact Quotient.exact hq
  · intro hd
    have hq : Quotient.mk (inferInstance : Setoid α) x =
        Quotient.mk (inferInstance : Setoid α) y := Quotient.sound hd
    have he : rep x = rep y := congrArg Quotient.out hq
    change c (rep x) = c (rep y)
    rw [he]

/-- The p^j-divisibility class of a specified point. -/
def primeFiber (S : Set ℝ²) (x : ℝ²) (p j : ℕ) : Set ℝ² :=
  {y | y ∈ S ∧ (p : ℤ)^j ∣ intDist x y}

/-- Every p^j-cluster splits into at most p p^(j+1)-clusters.  These
compatible cluster partitions yield a p-branching ultrametric hierarchy. -/
theorem inert_prime_branching {S : Set ℝ²} (h : DistanceIntegral S)
    {a b c : ℝ²} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (χ v : ℤ) (hv : v ≠ 0)
    (hchar : heronSq (intDist a b ^ 2) (intDist a c ^ 2) (intDist b c ^ 2) = χ*v^2)
    (p : ℕ) (hp : p.Prime) (hns : ¬ IsSquare (-(χ : ZMod p)))
    {x : ℝ²} (hx : x ∈ S) (j : ℕ) :
    ∃ color : primeFiber S x p j → Fin p, ∀ u v : primeFiber S x p j,
      color u = color v ↔ (p : ℤ)^(j+1) ∣ intDist u.1 v.1 := by
  classical
  let T : Set ℝ² := primeFiber S x p j
  have hsub : T ⊆ S := fun _ hy => hy.1
  have hpz : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hdiv : ∀ u ∈ T, ∀ q ∈ T, (p : ℤ)^j ∣ intDist u q := by
    intro u hu q hq
    have hux : (p : ℤ)^j ∣ intDist u x := by rw [intDist_symm]; exact hu.2
    exact inert_prime_ultrametric h ha hb hc χ v hv hchar p hp hns j hu.1 hx hq.1 hux hq.2
  have hmatrix := ((Erdos213OddPrime.planar_matrix_model h).restrict hsub).divide
    ((p : ℤ)^j) (pow_ne_zero j hpz) hdiv
  obtain ⟨color,hcolor⟩ := Erdos213OddPrime.matrix_odd_prime_colorable p hp
    (odd_of_negative_nonsquare χ p hns) hmatrix
  let r : T → T → Prop := fun u v => (p : ℤ)^(j+1) ∣ intDist u.1 v.1
  have hr : Equivalence r := by
    constructor
    · intro u; simp [r,intDist]
    · intro u v huv; simpa only [r,intDist_symm] using huv
    · intro u q w huq hqw
      exact inert_prime_ultrametric h ha hb hc χ v hv hchar p hp hns (j+1)
        u.2.1 q.2.1 w.2.1 huq hqw
  apply exactify_coloring r hr p (fun u => color u.1)
  intro u v huv
  apply next_dvd_of_quotient_divisible (p : ℤ) (intDist u.1 v.1) j (hdiv u.1 u.2 v.1 v.2)
  exact hcolor u.1 u.2 v.1 v.2 huv

lemma dependent_apply_eq {α : Type*} {β : α → Type*} {γ : Type*}
    (f : ∀ x, β x → γ) {x y : α} (hxy : x = y)
    {u : β x} {w : β y} (huw : u ≍ w) : f x u = f y w := by
  cases hxy
  cases huw
  rfl

/-- One coherent digit separates precisely the next-level subclusters of
every current cluster. -/
theorem inert_prime_next_digit {S : Set ℝ²} (h : DistanceIntegral S)
    {a b c : ℝ²} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (χ v : ℤ) (hv : v ≠ 0)
    (hchar : heronSq (intDist a b ^ 2) (intDist a c ^ 2) (intDist b c ^ 2) = χ*v^2)
    (p : ℕ) (hp : p.Prime) (hns : ¬ IsSquare (-(χ : ZMod p))) (j : ℕ) :
    ∃ digit : S → Fin p, ∀ x y : S, (p : ℤ)^j ∣ intDist x.1 y.1 →
      (digit x = digit y ↔ (p : ℤ)^(j+1) ∣ intDist x.1 y.1) := by
  classical
  let r : S → S → Prop := fun x y => (p : ℤ)^j ∣ intDist x.1 y.1
  let : Setoid S := ⟨r, inert_prime_equivalence h ha hb hc χ v hv hchar p hp hns j⟩
  let rep : S → S := fun x => Quotient.out (Quotient.mk (inferInstance : Setoid S) x)
  have hrep (x : S) : r (rep x) x := by
    exact @Quotient.exact S (inferInstance : Setoid S) _ _ (Quotient.out_eq _)
  have hsame (x y : S) (hxy : r x y) : rep x = rep y := by
    have hq : Quotient.mk (inferInstance : Setoid S) x =
        Quotient.mk (inferInstance : Setoid S) y := Quotient.sound hxy
    exact congrArg Quotient.out hq
  have hex (q : S) : ∃ color : primeFiber S q.1 p j → Fin p,
      ∀ u w : primeFiber S q.1 p j,
        color u = color w ↔ (p : ℤ)^(j+1) ∣ intDist u.1 w.1 :=
    inert_prime_branching h ha hb hc χ v hv hchar p hp hns q.2 j
  choose branch hbranch using hex
  let asFiber (x : S) : primeFiber S (rep x).1 p j := ⟨x.1,x.2,hrep x⟩
  let digit : S → Fin p := fun x => branch (rep x) (asFiber x)
  refine ⟨digit, ?_⟩
  intro x y hxy
  have he : rep x = rep y := hsame x y hxy
  let yFiber : primeFiber S (rep x).1 p j := ⟨y.1,y.2,by rw [he]; exact hrep y⟩
  have hy : digit y = branch (rep x) yFiber := by
    change branch (rep y) (asFiber y) = branch (rep x) yFiber
    apply dependent_apply_eq branch he.symm
    have hpred (z : ℝ²) : z ∈ primeFiber S (rep y).1 p j ↔
        z ∈ primeFiber S (rep x).1 p j := by rw [he]
    apply (Subtype.heq_iff_coe_eq hpred).mpr
    rfl
  have hx' : digit x = branch (rep x) (asFiber x) := rfl
  rw [hx',hy]
  exact hbranch (rep x) (asFiber x) yFiber

/-- The entire inert-prime valuation pattern embeds in the infinite rooted
p-ary tree: two points have equal first k digits exactly when their distance
is divisible by p^k.  This holds simultaneously for every k. -/
theorem inert_prime_digit_coding {S : Set ℝ²} (h : DistanceIntegral S)
    {a b c : ℝ²} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (χ v : ℤ) (hv : v ≠ 0)
    (hchar : heronSq (intDist a b ^ 2) (intDist a c ^ 2) (intDist b c ^ 2) = χ*v^2)
    (p : ℕ) (hp : p.Prime) (hns : ¬ IsSquare (-(χ : ZMod p))) :
    ∃ digits : S → ℕ → Fin p, ∀ x y : S, ∀ k : ℕ,
      ((∀ j < k, digits x j = digits y j) ↔ (p : ℤ)^k ∣ intDist x.1 y.1) := by
  classical
  have hex (j : ℕ) := inert_prime_next_digit h ha hb hc χ v hv hchar p hp hns j
  choose digit hdigit using hex
  refine ⟨fun x j => digit j x, ?_⟩
  intro x y k
  induction k with
  | zero => simp
  | succ k ih =>
    constructor
    · intro hprefix
      have hprev : (p : ℤ)^k ∣ intDist x.1 y.1 := ih.mp (fun j hj => hprefix j (by omega))
      exact (hdigit k x y hprev).mp (hprefix k (by omega))
    · intro hnext j hj
      have hpown : (p : ℤ)^k ∣ (p : ℤ)^(k+1) := by rw [pow_succ]; exact dvd_mul_right _ _
      have hprev : (p : ℤ)^k ∣ intDist x.1 y.1 := dvd_trans hpown hnext
      by_cases hlt : j < k
      · exact (ih.mpr hprev) j hlt
      · have hjk : j = k := by omega
        subst j
        exact (hdigit k x y hprev).mpr hnext

#print axioms characteristic_normalized_product_square
#print axioms one_unit_forces_negative_square
#print axioms inert_prime_ultrametric
#print axioms inert_prime_equivalence
#print axioms inert_prime_exact_class_coloring
#print axioms inert_prime_branching
#print axioms inert_prime_next_digit
#print axioms inert_prime_digit_coding
end Erdos213InertPrime
