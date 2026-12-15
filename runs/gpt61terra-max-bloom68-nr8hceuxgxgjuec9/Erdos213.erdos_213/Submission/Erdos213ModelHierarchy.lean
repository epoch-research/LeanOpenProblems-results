import Submission.Erdos213ParityGap
import Submission.Erdos213CharacteristicGap

/-! Scale-free hierarchy for abstract planar-distance certificates. -/

namespace Erdos213ModelHierarchy
open Erdos213ParityResearch Erdos213ParityGap Erdos213CharacteristicGap
open scoped EuclideanGeometry

def HeronCompatible {α : Type*} (S : Set α) (d : α → α → ℤ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S,
    ∃ w : ℤ, heronSq (d a b ^ 2) (d a c ^ 2) (d b c ^ 2) *
      heronSq (d x y ^ 2) (d x z ^ 2) (d y z ^ 2) = w^2

/-- The exact Gram and common-characteristic equations of any planar
integral distance set, viewed without coordinates. -/
structure Model {α : Type*} (S : Set α) (d : α → α → ℤ) : Prop where
  symm : ∀ a b, d a b = d b a
  gram : GramCompatible S d
  heron : HeronCompatible S d

theorem Model.restrict {α : Type*} {S T : Set α} {d : α → α → ℤ}
    (M : Model S d) (hTS : T ⊆ S) : Model T d := by
  refine ⟨M.symm, ?_, ?_⟩
  · intro a ha b hb c hc x hx
    exact M.gram a (hTS ha) b (hTS hb) c (hTS hc) x (hTS hx)
  · intro a ha b hb c hc x hx y hy z hz
    exact M.heron a (hTS ha) b (hTS hb) c (hTS hc) x (hTS hx) y (hTS hy) z (hTS hz)

/-- The common characteristic survives division of every distance by a
common nonzero integer. -/
theorem heron_of_division {α : Type*} {S : Set α} (d : α → α → ℤ)
    (hH : HeronCompatible S d) (t : ℤ) (ht : t ≠ 0)
    (hdiv : ∀ a ∈ S, ∀ b ∈ S, t ∣ d a b) :
    HeronCompatible S (fun a b => d a b / t) := by
  intro a ha b hb c hc x hx y hy z hz
  obtain ⟨w,hw⟩ := hH a ha b hb c hc x hx y hy z hz
  have hrep (u v : α) (hu : u ∈ S) (hv : v ∈ S) : d u v = t*(d u v/t) := by
    rw [mul_comm]; exact (Int.ediv_mul_cancel (hdiv u hu v hv)).symm
  rw [hrep a b ha hb, hrep a c ha hc, hrep b c hb hc,
      hrep x y hx hy, hrep x z hx hz, hrep y z hy hz] at hw
  have hh : (t^4)^2 *
      (heronSq ((d a b/t)^2) ((d a c/t)^2) ((d b c/t)^2) *
        heronSq ((d x y/t)^2) ((d x z/t)^2) ((d y z/t)^2)) = w^2 := by
    calc
      _ = heronSq ((t*(d a b/t))^2) ((t*(d a c/t))^2) ((t*(d b c/t))^2) *
          heronSq ((t*(d x y/t))^2) ((t*(d x z/t))^2) ((t*(d y z/t))^2) := by
            simp only [heronSq]; ring
      _ = w^2 := hw
  exact square_after_cancel_square_factor (t^4) _ w (pow_ne_zero 4 ht) hh

theorem Model.divide {α : Type*} {S : Set α} {d : α → α → ℤ}
    (M : Model S d) (t : ℤ) (ht : t ≠ 0)
    (hdiv : ∀ a ∈ S, ∀ b ∈ S, t ∣ d a b) :
    Model S (fun a b => d a b/t) := by
  refine ⟨?_, gram_of_division d M.gram t ht hdiv, heron_of_division d M.heron t ht hdiv⟩
  intro a b
  rw [M.symm a b]

theorem planar_model {S : Set ℝ²} (h : DistanceIntegral S) : Model S intDist := by
  refine ⟨intDist_symm, ?_, ?_⟩
  · intro a ha b hb c hc d hd
    exact intDist_reducedGram h ha hb hc hd
  · intro a ha b hb c hc d hd e he f hf
    refine ⟨polarInt a b d e * polarInt a c d f - polarInt a b d f * polarInt a c d e, ?_⟩
    exact heron_product_integer_square h ha hb hc hd he hf

/-- Two independently normalized triangles still have the same characteristic. -/
theorem normalized_product {α : Type*} {S : Set α} {d : α → α → ℤ} (M : Model S d)
    {a b c x y z : α} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (t u p q r i j k : ℤ) (ht : t ≠ 0) (hu : u ≠ 0)
    (hab : d a b = t*p) (hac : d a c = t*q) (hbc : d b c = t*r)
    (hxy : d x y = u*i) (hxz : d x z = u*j) (hyz : d y z = u*k) :
    ∃ w : ℤ, heronSq (p^2) (q^2) (r^2) * heronSq (i^2) (j^2) (k^2) = w^2 := by
  obtain ⟨w,hw⟩ := M.heron a ha b hb c hc x hx y hy z hz
  rw [hab,hac,hbc,hxy,hxz,hyz] at hw
  have hh : (t^2*u^2)^2 *
      (heronSq (p^2) (q^2) (r^2) * heronSq (i^2) (j^2) (k^2)) = w^2 := by
    calc
      _ = heronSq ((t*p)^2) ((t*q)^2) ((t*r)^2) *
          heronSq ((u*i)^2) ((u*j)^2) ((u*k)^2) := by simp only [heronSq]; ring
      _ = w^2 := hw
  exact square_after_cancel_square_factor (t^2*u^2) _ w
    (mul_ne_zero (pow_ne_zero 2 ht) (pow_ne_zero 2 hu)) hh

theorem incompatible_types {α : Type*} {S : Set α} {d : α → α → ℤ} (M : Model S d)
    {a b c x y z : α} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (t u p q r i j k : ℤ) (ht : t ≠ 0) (hu : u ≠ 0)
    (hab : d a b = t*p) (hac : d a c = t*q) (hbc : d b c = t*r)
    (hxy : d x y = u*i) (hxz : d x z = u*j) (hyz : d y z = u*k)
    (hp : Odd p) (hq : Odd q) (hr : Odd r) (hi : Odd i) (hj : Even j) (hk : Even k) : False := by
  exact opposite_triangle_types_not_same_squareclass p q r i j k hp hq hr hi hj hk
    (normalized_product M ha hb hc hx hy hz t u p q r i j k ht hu hab hac hbc hxy hxz hyz)

/-- For a configuration containing a scaled odd triangle, even distance is
transitive; this follows solely from its common characteristic. -/
theorem even_transitive_from_scaled_triangle {α : Type*} {S : Set α} {d : α → α → ℤ}
    (M : Model S d) {a b c : α} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (t p q r : ℤ) (ht : t ≠ 0) (hab : d a b = t*p) (hac : d a c = t*q)
    (hbc : d b c = t*r) (hp : Odd p) (hq : Odd q) (hr : Odd r)
    {x y z : α} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (hxy : Even (d x y)) (hyz : Even (d y z)) : Even (d x z) := by
  apply Int.not_odd_iff_even.mp
  intro hxz
  have hzy : Even (d z y) := by rwa [M.symm z y]
  exact incompatible_types M ha hb hc hx hz hy t 1 p q r (d x z) (d x y) (d z y)
    ht (by norm_num) hab hac hbc (by ring) (by ring) (by ring) hp hq hr hxz hxy hzy

/-- An odd edge excludes a triangle with all sides congruent to 2 modulo 4.
The endpoints and triangle may be disjoint. -/
theorem no_odd_edge_and_twice_triangle {α : Type*} {S : Set α} {d : α → α → ℤ}
    (M : Model S d) {a b c x y : α} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hx : x ∈ S) (hy : y ∈ S) (p q r : ℤ) (hp : Odd p) (hq : Odd q) (hr : Odd r)
    (hab : d a b = 2*p) (hac : d a c = 2*q) (hbc : d b c = 2*r) (hxy : Odd (d x y)) : False := by
  have hu {u v w : α} (huS : u ∈ S) (hvS : v ∈ S) (hwS : w ∈ S)
      (huv : Even (d u v)) (hvw : Even (d v w)) : Even (d u w) :=
    even_transitive_from_scaled_triangle M ha hb hc 2 p q r (by norm_num)
      hab hac hbc hp hq hr huS hvS hwS huv hvw
  have hbaE : Even (d b a) := by rw [M.symm b a,hab]; exact (by norm_num : Even (2 : ℤ)).mul_right p
  have hcaE : Even (d c a) := by rw [M.symm c a,hac]; exact (by norm_num : Even (2 : ℤ)).mul_right q
  have hex : ∃ w ∈ S, Odd (d w a) := by
    by_cases hxa : Even (d x a)
    · have hya : ¬ Even (d y a) := by
        intro hya
        have hay : Even (d a y) := by rwa [M.symm a y]
        exact (Int.not_even_iff_odd.mpr hxy) (hu hx ha hy hxa hay)
      exact ⟨y,hy,Int.not_even_iff_odd.mp hya⟩
    · exact ⟨x,hx,Int.not_even_iff_odd.mp hxa⟩
  obtain ⟨w,hw,hwa⟩ := hex
  have hwb : Odd (d w b) := by
    apply Int.not_even_iff_odd.mp
    intro hh
    exact (Int.not_even_iff_odd.mpr hwa) (hu hw hb ha hh hbaE)
  have hwc : Odd (d w c) := by
    apply Int.not_even_iff_odd.mp
    intro hh
    exact (Int.not_even_iff_odd.mpr hwa) (hu hw hc ha hh hcaE)
  have hG := M.gram w hw a ha b hb c hc
  rw [hab,hac,hbc] at hG
  exact odd_star_no_twice_odd_triangle _ _ _ p q r hwa hwb hwc hp hq hr hG

/-- If S has any odd edge, every even-distance subset is triangle-free
after division by two. -/
theorem no_triangle_after_division {α : Type*} {S T : Set α} {d : α → α → ℤ}
    (M : Model S d) (hTS : T ⊆ S) (hdiv : ∀ a ∈ T, ∀ b ∈ T, (2 : ℤ) ∣ d a b)
    (hedge : ∃ x ∈ S, ∃ y ∈ S, Odd (d x y)) :
    ¬ OddTriangle T (fun a b => d a b / 2) := by
  rintro ⟨a,ha,b,hb,c,hc,hab,hac,hbc⟩
  obtain ⟨x,hx,y,hy,hxy⟩ := hedge
  have hrep (u v : α) (hu : u ∈ T) (hv : v ∈ T) : d u v = 2*(d u v / 2) := by
    rw [mul_comm]; exact (Int.ediv_mul_cancel (hdiv u hu v hv)).symm
  exact no_odd_edge_and_twice_triangle M (hTS ha) (hTS hb) (hTS hc) hx hy
    (d a b / 2) (d a c / 2) (d b c / 2) hab hac hbc
    (hrep a b ha hb) (hrep a c ha hc) (hrep b c hb hc) hxy

#print axioms Model.divide
#print axioms planar_model
#print axioms no_triangle_after_division

/-- Cost of finding a congruence class: a ternary first level is exceptional;
at every depth at least two the optimal guaranteed factor is 2^k. -/
def coveringCost : ℕ → ℕ
  | 0 => 1
  | 1 => 3
  | k+2 => 2^(k+2)

lemma pow_le_coveringCost (k : ℕ) : 2^k ≤ coveringCost k := by
  cases k with
  | zero => norm_num [coveringCost]
  | succ k =>
    cases k with
    | zero => norm_num [coveringCost]
    | succ k => simp [coveringCost]

lemma coveringCost_le_next_pow (k : ℕ) : coveringCost k ≤ 2^(k+1) := by
  cases k with
  | zero => norm_num [coveringCost]
  | succ k =>
    cases k with
    | zero => norm_num [coveringCost]
    | succ k =>
      simp only [coveringCost]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)

lemma coveringCost_three_step (k : ℕ) : 3*coveringCost k ≤ coveringCost (k+3) := by
  cases k with
  | zero => norm_num [coveringCost]
  | succ k =>
    cases k with
    | zero => norm_num [coveringCost]
    | succ k =>
      simp only [coveringCost]
      have hh : (2 : ℕ)^((k+2)+3) = 8*2^(k+2) := by rw [pow_add]; norm_num; ring
      rw [hh]
      nlinarith [Nat.zero_le (2^(k+2))]

lemma lift_power_division (z : ℤ) (m j : ℕ) (hdiv : (2 : ℤ)^j ∣ z)
    (hq : (2 : ℤ)^m ∣ z/(2 : ℤ)^j) : (2 : ℤ)^(m+j) ∣ z := by
  obtain ⟨v,hv⟩ := hq
  refine ⟨v, ?_⟩
  calc
    z = (z/(2 : ℤ)^j)*(2 : ℤ)^j := (Int.ediv_mul_cancel hdiv).symm
    _ = (2 : ℤ)^(m+j)*v := by rw [hv,pow_add]; ring

def HasLargeDivisible {α : Type*} (S : Set α) (d : α → α → ℤ) (k C : ℕ) : Prop :=
  ∃ T : Set α, T ⊆ S ∧ T.Finite ∧ S.ncard ≤ C*T.ncard ∧
    ∀ a ∈ T, ∀ b ∈ T, (2 : ℤ)^k ∣ d a b

#print axioms coveringCost_three_step

/-- Simultaneous hierarchy: in general the factor is 3 for one bit and
2^k for every k ≥ 2; in the triangle-free case it is 2^k already at k=1. -/
theorem hierarchy_pair {α : Type*} (k : ℕ) :
    (∀ (S : Set α) (d : α → α → ℤ), S.Finite → Model S d →
      HasLargeDivisible S d k (coveringCost k)) ∧
    (∀ (S : Set α) (d : α → α → ℤ), S.Finite → Model S d → ¬ OddTriangle S d →
      HasLargeDivisible S d k (2^k)) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have hBinary : ∀ (S : Set α) (d : α → α → ℤ), S.Finite → Model S d →
        ¬ OddTriangle S d → HasLargeDivisible S d k (2^k) := by
      intro S d hf M hntri
      cases k with
      | zero =>
        refine ⟨S,Set.Subset.rfl,hf,?_,?_⟩
        · simp
        · intro a ha b hb; simp
      | succ m =>
        by_cases hedge : ∃ x ∈ S, ∃ y ∈ S, Odd (d x y)
        · obtain ⟨T,hTS,hTf,hcardT,hevenT⟩ :=
            gram_large_even_subset_no_triangle hf d M.gram hntri
          have hdivT : ∀ a ∈ T, ∀ b ∈ T, (2 : ℤ) ∣ d a b := by
            intro a ha b hb
            exact even_iff_two_dvd.mp (hevenT a ha b hb)
          let q : α → α → ℤ := fun a b => d a b/2
          have Mq : Model T q := (M.restrict hTS).divide 2 (by norm_num) hdivT
          have hnq : ¬ OddTriangle T q := no_triangle_after_division M hTS hdivT hedge
          obtain ⟨U,hUT,hUf,hcardU,hpowU⟩ := (ih m (by omega)).2 T q hTf Mq hnq
          refine ⟨U,hUT.trans hTS,hUf,?_,?_⟩
          · calc
              S.ncard ≤ 2*T.ncard := hcardT
              _ ≤ 2*(2^m*U.ncard) := Nat.mul_le_mul_left _ hcardU
              _ = 2^(m+1)*U.ncard := by rw [pow_succ]; ring
          · intro a ha b hb
            have hh := lift_power_division (d a b) m 1
              (by simpa using hdivT a (hUT ha) b (hUT hb))
              (by simpa [q] using hpowU a ha b hb)
            simpa using hh
        · have hdivS : ∀ a ∈ S, ∀ b ∈ S, (2 : ℤ) ∣ d a b := by
            intro a ha b hb
            apply even_iff_two_dvd.mp
            apply Int.not_odd_iff_even.mp
            intro hh
            exact hedge ⟨a,ha,b,hb,hh⟩
          let q : α → α → ℤ := fun a b => d a b/2
          have Mq : Model S q := M.divide 2 (by norm_num) hdivS
          obtain ⟨U,hUS,hUf,hcardU,hpowU⟩ := (ih m (by omega)).1 S q hf Mq
          refine ⟨U,hUS,hUf,?_,?_⟩
          · calc
              S.ncard ≤ coveringCost m*U.ncard := hcardU
              _ ≤ 2^(m+1)*U.ncard := Nat.mul_le_mul_right _ (coveringCost_le_next_pow m)
          · intro a ha b hb
            have hh := lift_power_division (d a b) m 1
              (by simpa using hdivS a (hUS ha) b (hUS hb))
              (by simpa [q] using hpowU a ha b hb)
            simpa using hh
    constructor
    · intro S d hf M
      by_cases htri : OddTriangle S d
      · cases k with
        | zero =>
          refine ⟨S,Set.Subset.rfl,hf,?_,?_⟩
          · simp [coveringCost]
          · intro a ha b hb; simp
        | succ k =>
          obtain ⟨T,hTS,hTf,hcardT,hdivT⟩ :=
            gram_large_eight_subset_triangle hf d M.symm M.gram htri
          cases k with
          | zero =>
            refine ⟨T,hTS,hTf,?_,?_⟩
            · simpa [coveringCost] using hcardT
            · intro a ha b hb
              exact dvd_trans (by norm_num : (2 : ℤ)^1 ∣ 8) (hdivT a ha b hb)
          | succ k =>
            cases k with
            | zero =>
              refine ⟨T,hTS,hTf,?_,?_⟩
              · have hh : S.ncard ≤ 4*T.ncard := hcardT.trans (by nlinarith [Nat.zero_le T.ncard])
                simpa [coveringCost] using hh
              · intro a ha b hb
                exact dvd_trans (by norm_num : (2 : ℤ)^2 ∣ 8) (hdivT a ha b hb)
            | succ m =>
              let q : α → α → ℤ := fun a b => d a b/8
              have Mq : Model T q := (M.restrict hTS).divide 8 (by norm_num) hdivT
              obtain ⟨U,hUT,hUf,hcardU,hpowU⟩ := (ih m (by omega)).1 T q hTf Mq
              refine ⟨U,hUT.trans hTS,hUf,?_,?_⟩
              · calc
                  S.ncard ≤ 3*T.ncard := hcardT
                  _ ≤ 3*(coveringCost m*U.ncard) := Nat.mul_le_mul_left _ hcardU
                  _ = (3*coveringCost m)*U.ncard := by ring
                  _ ≤ coveringCost (m+3)*U.ncard :=
                    Nat.mul_le_mul_right _ (coveringCost_three_step m)
                  _ = coveringCost (m+1+1+1)*U.ncard := by congr 2
              · intro a ha b hb
                have hh := lift_power_division (d a b) m 3
                  (by simpa using hdivT a (hUT ha) b (hUT hb))
                  (by simpa [q] using hpowU a ha b hb)
                simpa [Nat.add_assoc] using hh
      · obtain ⟨U,hUS,hUf,hcardU,hpowU⟩ := hBinary S d hf M htri
        refine ⟨U,hUS,hUf,?_,hpowU⟩
        exact hcardU.trans (Nat.mul_le_mul_right _ (pow_le_coveringCost k))
    · exact hBinary

#print axioms hierarchy_pair

/-- Every finite planar integral-distance set has a 2^k-divisible subset
containing at least a 2^{-k} fraction of its points, for k ≥ 2. -/
theorem planar_power_divisible_subset {S : Set ℝ²} (hf : S.Finite)
    (h : DistanceIntegral S) (k : ℕ) (hk : 2 ≤ k) :
    ∃ T : Set ℝ², T ⊆ S ∧ T.Finite ∧ S.ncard ≤ 2^k*T.ncard ∧
      ∀ a ∈ T, ∀ b ∈ T, (2 : ℤ)^k ∣ intDist a b := by
  obtain ⟨T,hTS,hTf,hcard,hdiv⟩ := (hierarchy_pair k).1 S intDist hf (planar_model h)
  have hcost : coveringCost k = 2^k := by
    cases k with
    | zero => omega
    | succ k =>
      cases k with
      | zero => omega
      | succ k => simp [coveringCost]
  exact ⟨T,hTS,hTf,by simpa [hcost] using hcard,hdiv⟩

/-- If there is no odd triangle, the stronger 2^{-k} fraction also holds
for k=1. -/
theorem planar_triangle_free_hierarchy {S : Set ℝ²} (hf : S.Finite)
    (h : DistanceIntegral S) (hntri : ¬ OddTriangle S intDist) (k : ℕ) :
    ∃ T : Set ℝ², T ⊆ S ∧ T.Finite ∧ S.ncard ≤ 2^k*T.ncard ∧
      ∀ a ∈ T, ∀ b ∈ T, (2 : ℤ)^k ∣ intDist a b :=
  (hierarchy_pair k).2 S intDist hf (planar_model h) hntri

#print axioms planar_power_divisible_subset
#print axioms planar_triangle_free_hierarchy

end Erdos213ModelHierarchy
