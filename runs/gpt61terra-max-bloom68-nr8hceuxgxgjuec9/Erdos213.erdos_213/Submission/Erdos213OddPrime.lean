import Submission.Erdos213FiniteField
import Submission.Erdos213ModelHierarchy

/-! Uniform odd-prime coloring for real planar integral-distance sets. -/
namespace Erdos213OddPrime
open Erdos213ParityResearch Erdos213ModelHierarchy Erdos213Paley
open scoped EuclideanGeometry

/-- Squared-distance version of four times the product of two transverse
coordinates relative to an anchor edge. -/
def transverse {R : Type*} [CommRing R] (A P Q R' S T : R) : R :=
  2*A*(P+Q-T) - (A+P-R')*(A+Q-S)

noncomputable def signedArea (a b u : ℝ²) : ℝ :=
  (b 0-a 0)*(u 1-a 1) - (b 1-a 1)*(u 0-a 0)

lemma planar_transverse_factor (a b u v : ℝ²) :
    transverse (dist a b^2) (dist a u^2) (dist a v^2)
      (dist b u^2) (dist b v^2) (dist u v^2) =
      4*signedArea a b u*signedArea a b v := by
  simp only [transverse, plane_dist_sq, signedArea]
  ring

lemma planar_transverse_minor (a b u v w z : ℝ²) :
    transverse (dist a b^2) (dist a u^2) (dist a v^2)
      (dist b u^2) (dist b v^2) (dist u v^2) *
    transverse (dist a b^2) (dist a w^2) (dist a z^2)
      (dist b w^2) (dist b z^2) (dist w z^2) =
    transverse (dist a b^2) (dist a u^2) (dist a w^2)
      (dist b u^2) (dist b w^2) (dist u w^2) *
    transverse (dist a b^2) (dist a v^2) (dist a z^2)
      (dist b v^2) (dist b z^2) (dist v z^2) := by
  rw [planar_transverse_factor,planar_transverse_factor,
    planar_transverse_factor,planar_transverse_factor]
  ring

noncomputable def transverseInt (a b u v : ℝ²) : ℤ :=
  transverse (intDist a b^2) (intDist a u^2) (intDist a v^2)
    (intDist b u^2) (intDist b v^2) (intDist u v^2)

noncomputable def projectionInt (a b u : ℝ²) : ℤ :=
  intDist a b^2 + intDist a u^2 - intDist b u^2

lemma transverseInt_cast {S : Set ℝ²} (h : DistanceIntegral S)
    {a b u v : ℝ²} (ha : a ∈ S) (hb : b ∈ S) (hu : u ∈ S) (hv : v ∈ S) :
    (transverseInt a b u v : ℝ) =
      transverse (dist a b^2) (dist a u^2) (dist a v^2)
        (dist b u^2) (dist b v^2) (dist u v^2) := by
  simp only [transverseInt, transverse, Int.cast_sub, Int.cast_add, Int.cast_mul,
    Int.cast_pow, Int.cast_ofNat]
  rw [intDist_cast h ha hb, intDist_cast h ha hu, intDist_cast h ha hv,
    intDist_cast h hb hu, intDist_cast h hb hv, intDist_cast h hu hv]

lemma int_transverse_minor {S : Set ℝ²} (h : DistanceIntegral S)
    {a b u v w z : ℝ²} (ha : a ∈ S) (hb : b ∈ S) (hu : u ∈ S)
    (hv : v ∈ S) (hw : w ∈ S) (hz : z ∈ S) :
    transverseInt a b u v * transverseInt a b w z =
      transverseInt a b u w * transverseInt a b v z := by
  apply Int.cast_injective (α := ℝ)
  simp only [Int.cast_mul]
  rw [transverseInt_cast h ha hb hu hv, transverseInt_cast h ha hb hw hz,
    transverseInt_cast h ha hb hu hw, transverseInt_cast h ha hb hv hz]
  exact planar_transverse_minor a b u v w z

lemma intDist_self (a : ℝ²) : intDist a a = 0 := by simp [intDist]

lemma transverse_int_distance_relation (a b u v : ℝ²) :
    (2*intDist a b)^2 * (intDist u v)^2 =
      (projectionInt a b u-projectionInt a b v)^2 +
        transverseInt a b u u + transverseInt a b v v - 2*transverseInt a b u v := by
  simp only [transverseInt, projectionInt, transverse, intDist_self]
  ring

/-- Rank one symmetric matrices over fields have a weighted outer-product
factorization, including the zero matrix. -/
theorem rank_one_symmetric_factor {K α : Type*} [Field K] (S : Set α) (M : α → α → K)
    (hminor : ∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S, ∀ z ∈ S,
      M u v*M w z = M u w*M v z) :
    ∃ t : α → K, ∃ δ : K, ∀ u ∈ S, ∀ v ∈ S, M u v = δ*t u*t v := by
  classical
  by_cases hpivot : ∃ c ∈ S, M c c ≠ 0
  · obtain ⟨c,hc,hne⟩ := hpivot
    refine ⟨fun u => M u c / M c c, M c c, ?_⟩
    intro u hu v hv
    have hm := hminor u hu v hv c hc c hc
    field_simp
    linear_combination hm
  · have hdiag (u : α) (hu : u ∈ S) : M u u = 0 := by
      by_contra hn
      exact hpivot ⟨u,hu,hn⟩
    refine ⟨fun _ => 0, 0, ?_⟩
    intro u hu v hv
    have hm := hminor u hu u hu v hv v hv
    rw [hdiag u hu, hdiag v hv] at hm
    have hz : (M u v)^2 = 0 := by rw [pow_two, ← hm]; ring
    simp [sq_eq_zero_iff.mp hz]



def matrixProjection {α : Type*} (d : α → α → ℤ) (a b u : α) : ℤ :=
  d a b^2 + d a u^2 - d b u^2

def matrixTransverse {α : Type*} (d : α → α → ℤ) (a b u v : α) : ℤ :=
  transverse (d a b^2) (d a u^2) (d a v^2)
    (d b u^2) (d b v^2) (d u v^2)

/-- The exact six-point transverse-minor constraints of a real plane. -/
structure MatrixModel {α : Type*} (S : Set α) (d : α → α → ℤ) : Prop where
  diag : ∀ u ∈ S, d u u = 0
  minor : ∀ a ∈ S, ∀ b ∈ S, ∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S, ∀ z ∈ S,
    matrixTransverse d a b u v * matrixTransverse d a b w z =
      matrixTransverse d a b u w * matrixTransverse d a b v z

lemma planar_matrix_model {S : Set ℝ²} (h : DistanceIntegral S) : MatrixModel S intDist := by
  refine ⟨?_,?_⟩
  · intro u hu
    exact intDist_self u
  · intro a ha b hb u hu v hv w hw z hz
    exact int_transverse_minor h ha hb hu hv hw hz

lemma matrix_transverse_distance_relation {α : Type*} (d : α → α → ℤ) (a b u v : α)
    (hu : d u u = 0) (hv : d v v = 0) :
    (2*d a b)^2 * (d u v)^2 =
      (matrixProjection d a b u-matrixProjection d a b v)^2 +
        matrixTransverse d a b u u + matrixTransverse d a b v v -
          2*matrixTransverse d a b u v := by
  simp only [matrixTransverse, matrixProjection, transverse, hu, hv]
  ring

lemma MatrixModel.restrict {α : Type*} {S T : Set α} {d : α → α → ℤ}
    (M : MatrixModel S d) (hTS : T ⊆ S) : MatrixModel T d := by
  refine ⟨?_,?_⟩
  · intro a ha
    exact M.diag a (hTS ha)
  · intro a ha b hb u hu v hv w hw z hz
    exact M.minor a (hTS ha) b (hTS hb) u (hTS hu) v (hTS hv) w (hTS hw) z (hTS hz)

/-- The six-point matrix identities survive exact common division. -/
theorem MatrixModel.divide {α : Type*} {S : Set α} {d : α → α → ℤ}
    (M : MatrixModel S d) (m : ℤ) (hm : m ≠ 0)
    (hdiv : ∀ a ∈ S, ∀ b ∈ S, m ∣ d a b) :
    MatrixModel S (fun a b => d a b / m) := by
  let q : α → α → ℤ := fun a b => d a b/m
  have hrep (x y : α) (hx : x ∈ S) (hy : y ∈ S) : d x y = q x y*m :=
    (Int.ediv_mul_cancel (hdiv x hx y hy)).symm
  have htrans (a b u v : α) (ha : a ∈ S) (hb : b ∈ S) (hu : u ∈ S) (hv : v ∈ S) :
      matrixTransverse d a b u v = m^4 * matrixTransverse q a b u v := by
    simp only [matrixTransverse, transverse]
    rw [hrep a b ha hb, hrep a u ha hu, hrep a v ha hv,
      hrep b u hb hu, hrep b v hb hv, hrep u v hu hv]
    ring
  refine ⟨?_,?_⟩
  · intro a ha
    rw [M.diag a ha]
    simp
  · intro a ha b hb u hu v hv w hw z hz
    change matrixTransverse q a b u v * matrixTransverse q a b w z =
      matrixTransverse q a b u w * matrixTransverse q a b v z
    apply mul_left_cancel₀ (pow_ne_zero 8 hm)
    calc
      m^8*(matrixTransverse q a b u v*matrixTransverse q a b w z) =
          (m^4*matrixTransverse q a b u v)*(m^4*matrixTransverse q a b w z) := by ring
      _ = matrixTransverse d a b u v * matrixTransverse d a b w z := by
        rw [htrans a b u v ha hb hu hv, htrans a b w z ha hb hw hz]
      _ = matrixTransverse d a b u w * matrixTransverse d a b v z :=
        M.minor a ha b hb u hu v hv w hw z hz
      _ = (m^4*matrixTransverse q a b u w)*(m^4*matrixTransverse q a b v z) := by
        rw [htrans a b u w ha hb hu hw, htrans a b v z ha hb hv hz]
      _ = m^8*(matrixTransverse q a b u w*matrixTransverse q a b v z) := by ring

/-- General odd-prime coloring for abstract integer distance matrices. -/
theorem matrix_odd_prime_colorable {α : Type*} (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    {S : Set α} {d : α → α → ℤ} (M₀ : MatrixModel S d) :
    ∃ color : α → Fin p, ∀ u ∈ S, ∀ v ∈ S,
      color u = color v → (p : ℤ) ∣ d u v := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  have hK : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro he
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp he
    have hle := Nat.le_of_dvd (by norm_num : 0 < 2) hd
    have hgt := hp.one_lt
    omega
  by_cases hedge : ∃ a ∈ S, ∃ b ∈ S, ¬ (p : ℤ) ∣ d a b
  · obtain ⟨a,ha,b,hb,hab⟩ := hedge
    let L : ZMod p := (d a b : ZMod p)
    have hL : L ≠ 0 := by
      intro he
      exact hab ((ZMod.intCast_zmod_eq_zero_iff_dvd (d a b) p).mp he)
    let X : α → ZMod p := fun u => (matrixProjection d a b u : ZMod p)
    let M : α → α → ZMod p := fun u v => (matrixTransverse d a b u v : ZMod p)
    have hminor : ∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S, ∀ z ∈ S,
        M u v*M w z = M u w*M v z := by
      intro u hu v hv w hw z hz
      have hh := congrArg (fun n : ℤ => (n : ZMod p))
        (M₀.minor a ha b hb u hu v hv w hw z hz)
      simpa only [Int.cast_mul, M] using hh
    obtain ⟨t,δ,hfactor⟩ := rank_one_symmetric_factor S M hminor
    let q : α → α → ZMod p := fun u v => (2*L)*(d u v : ZMod p)
    have hmodel : ∀ u ∈ S, ∀ v ∈ S,
        q u v ^ 2 = (X u-X v)^2 + δ*(t u-t v)^2 := by
      intro u hu v hv
      have hh := congrArg (fun n : ℤ => (n : ZMod p))
        (matrix_transverse_distance_relation d a b u v (M₀.diag u hu) (M₀.diag v hv))
      simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat] at hh
      change (2*L)^2 * (d u v : ZMod p)^2 =
        (X u-X v)^2 + M u u + M v v - 2*M u v at hh
      calc
        q u v ^ 2 = (2*L)^2 * (d u v : ZMod p)^2 := by dsimp [q]; ring
        _ = (X u-X v)^2 + M u u + M v v - 2*M u v := hh
        _ = (X u-X v)^2 + δ*(t u-t v)^2 := by
          rw [hfactor u hu u hu, hfactor v hv v hv, hfactor u hu v hv]
          ring
    have hc := finite_quadratic_model_colorable hK S X t δ q hmodel
    rw [ZMod.card] at hc
    obtain ⟨color,hcolor⟩ := hc
    refine ⟨color, ?_⟩
    intro u hu v hv he
    have hz := hcolor u hu v hv he
    have hd : (d u v : ZMod p) = 0 :=
      (mul_eq_zero.mp hz).resolve_left (mul_ne_zero h2 hL)
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (d u v) p).mp hd
  · refine ⟨fun _ => ⟨0,hp.pos⟩, ?_⟩
    intro u hu v hv _
    by_contra hd
    exact hedge ⟨u,hu,v,hv,hd⟩


/-- Every odd modulus m gives an m-colouring in which each fibre has all
pairwise distances divisible by m.  The hierarchy is simultaneous over all
odd primes, not a search bounded by an anchor or a diameter. -/
theorem matrix_odd_modulus_colorable {α : Type*} (m : ℕ) : Odd m →
    ∀ (S : Set α) (d : α → α → ℤ), MatrixModel S d →
    ∃ color : α → Fin m, ∀ a ∈ S, ∀ b ∈ S,
      color a = color b → (m : ℤ) ∣ d a b := by
  classical
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm S d M
    by_cases h1 : m = 1
    · subst m
      refine ⟨fun _ => 0, ?_⟩
      intro a ha b hb he
      simp
    · obtain ⟨p,hp,hpdvd⟩ := Nat.exists_prime_and_dvd h1
      obtain ⟨k,hpk⟩ := hpdvd
      have hmult : Odd (p*k) := by rw [←hpk]; exact hm
      have hpodd : Odd p := (Nat.odd_mul.mp hmult).1
      have hkodd : Odd k := (Nat.odd_mul.mp hmult).2
      have hp2 : p ≠ 2 := by
        intro hh
        subst p
        norm_num at hpodd
      have hkpos : 0 < k := by
        have hh := Nat.odd_iff.mp hkodd
        omega
      have hlt : k < m := by
        rw [hpk]
        nlinarith [hp.one_lt]
      obtain ⟨c,hc⟩ := matrix_odd_prime_colorable p hp hp2 M
      let fiber : Fin p → Set α := fun j => {x | x ∈ S ∧ c x = j}
      let q : α → α → ℤ := fun a b => d a b / (p : ℤ)
      have exNext (j : Fin p) :
          ∃ color : α → Fin k, ∀ a ∈ fiber j, ∀ b ∈ fiber j,
            color a = color b → (k : ℤ) ∣ q a b := by
        have hfiber : fiber j ⊆ S := fun _ hx => hx.1
        have hdiv : ∀ a ∈ fiber j, ∀ b ∈ fiber j, (p : ℤ) ∣ d a b := by
          intro a ha b hb
          exact hc a ha.1 b hb.1 (ha.2.trans hb.2.symm)
        have hq : MatrixModel (fiber j) q := (M.restrict hfiber).divide (p : ℤ)
          (by exact_mod_cast hp.ne_zero) hdiv
        exact ih k hlt hkodd (fiber j) q hq
      choose next hnext using exNext
      rw [hpk]
      refine ⟨fun a => finProdFinEquiv (c a, next (c a) a), ?_⟩
      intro a ha b hb he
      have hpairs := finProdFinEquiv.injective he
      have heHead : c a = c b := congrArg Prod.fst hpairs
      have heTail : next (c a) a = next (c b) b := congrArg Prod.snd hpairs
      have haF : a ∈ fiber (c a) := ⟨ha,rfl⟩
      have hbF : b ∈ fiber (c a) := ⟨hb,heHead.symm⟩
      have heTail' : next (c a) a = next (c a) b := by simpa [heHead] using heTail
      obtain ⟨v,hv⟩ := hnext (c a) a haF b hbF heTail'
      refine ⟨v, ?_⟩
      calc
        d a b = (d a b/(p : ℤ))*(p : ℤ) := (Int.ediv_mul_cancel (hc a ha b hb heHead)).symm
        _ = ((p*k : ℕ) : ℤ)*v := by
          change q a b * (p : ℤ) = _
          rw [hv]
          push_cast
          ring


/-- The odd-prime colouring instantiated on real planar points. -/
theorem planar_odd_prime_colorable (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    {S : Set ℝ²} (h : DistanceIntegral S) :
    ∃ color : ℝ² → Fin p, ∀ u ∈ S, ∀ v ∈ S,
      color u = color v → (p : ℤ) ∣ intDist u v :=
  matrix_odd_prime_colorable p hp hp2 (planar_matrix_model h)

/-- The odd-modulus colouring instantiated on real planar points. -/
theorem planar_odd_modulus_colorable (m : ℕ) (hm : Odd m)
    {S : Set ℝ²} (h : DistanceIntegral S) :
    ∃ color : ℝ² → Fin m, ∀ u ∈ S, ∀ v ∈ S,
      color u = color v → (m : ℤ) ∣ intDist u v :=
  matrix_odd_modulus_colorable m hm S intDist (planar_matrix_model h)

#print axioms int_transverse_minor
#print axioms transverse_int_distance_relation
#print axioms rank_one_symmetric_factor
#print axioms MatrixModel.divide
#print axioms matrix_odd_prime_colorable
#print axioms matrix_odd_modulus_colorable
#print axioms planar_odd_prime_colorable
#print axioms planar_odd_modulus_colorable
end Erdos213OddPrime
