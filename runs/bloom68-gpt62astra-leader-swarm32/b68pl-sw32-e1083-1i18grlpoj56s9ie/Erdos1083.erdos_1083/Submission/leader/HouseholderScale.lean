import Submission.HouseholderEnergy
import Submission.EdgeCap

/-! # From point/ray rank estimates to the Euclidean and spherical cap interfaces

In dimension `m+1`, the single test-degree scale is `D = ceil(n^(2/(m+1)+ξ))`.
The degree of a graph restriction is at most `2D` and the angular wall has
degree `2D+1`. The corresponding count `C n^ξ (2D+1)^m` has exponent
`2 - 2/(m+1) + (m+1)ξ`. This module constructs the cover, controls its
four numerical fields and applies the actual dimension-cap API. -/

noncomputable section
namespace Erdos1083.HouseholderScale
open Filter HouseholderWalls HouseholderEnergy
open scoped Finset BigOperators Matrix EuclideanGeometry

/-- The expected distance exponent in intrinsic dimension `m+1`. -/
def alpha (m : ℕ) : ℝ := 2/((m:ℝ)+1)

/-- Shared point-rank degree. -/
def degree (m n : ℕ) (ξ : ℝ) : ℕ := ⌈(n:ℝ)^(alpha m+ξ)⌉₊

lemma alpha_pos (m : ℕ) : 0 < alpha m := by unfold alpha; positivity

lemma alpha_mul_dim (m : ℕ) : alpha m*((m:ℝ)+1) = 2 := by
  rw [alpha,div_mul_cancel₀]; positivity

lemma alpha_mul_domain (m : ℕ) : alpha m * m = 2-alpha m := by
  nlinarith only [alpha_mul_dim m]

lemma alpha_le_two (m : ℕ) : alpha m ≤ 2 := by
  unfold alpha
  apply (div_le_iff₀ (by positivity)).mpr
  linarith [Nat.cast_nonneg (α:=ℝ) m]

/-- Bounds for the rounded point degree and the actual homogeneous wall degree. -/
theorem degree_bounds {m n : ℕ} {ξ : ℝ} (hn : 1 ≤ n) (hξ : 0 ≤ ξ) :
    1 ≤ degree m n ξ ∧ (n:ℝ)^(alpha m+ξ) ≤ degree m n ξ ∧
      ((2 * degree m n ξ + 1 : ℕ):ℝ) ≤ 5*(n:ℝ)^(alpha m+ξ) := by
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hq : 1 ≤ (n:ℝ)^(alpha m+ξ) := Real.one_le_rpow hn1 (by linarith [alpha_pos m])
  have hlo : (n:ℝ)^(alpha m+ξ) ≤ degree m n ξ := Nat.le_ceil _
  have hhi : (degree m n ξ:ℝ) < (n:ℝ)^(alpha m+ξ)+1 := Nat.ceil_lt_add_one (by positivity)
  refine ⟨by exact_mod_cast hq.trans hlo,hlo,?_⟩
  push_cast
  linarith

/-- The physical point-cloud size in the no-wall branch is at most `D^(m+1)`;
a global isometry matches at most `D^m` sites. -/
theorem size_le_degree {m n : ℕ} (hm : 1 ≤ m) {ξ : ℝ} (hn : 1 ≤ n) (hξ : 0 ≤ ξ) :
    n^2 ≤ (degree m n ξ)^(m+1) ∧ n ≤ (degree m n ξ)^m := by
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hnp : 0 ≤ (n:ℝ) := by positivity
  have hlo := (degree_bounds (m:=m) hn hξ).2.1
  have h0 (i : ℕ) (a : ℝ) (hi : a ≤ alpha m*i) :
      (n:ℝ)^a ≤ (degree m n ξ : ℝ)^i := by
    calc
      _ ≤ (n:ℝ)^((alpha m+ξ)*i) := by
        apply Real.rpow_le_rpow_of_exponent_le hn1
        nlinarith only [hi,mul_nonneg hξ (Nat.cast_nonneg (α:=ℝ) i)]
      _ = _ := Real.rpow_mul_natCast hnp _ _
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hlo _
  have h1 := h0 (m+1) 2 (by push_cast; rw [alpha_mul_dim])
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have ham : 1 ≤ alpha m*m := by
    unfold alpha; rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]; linarith
  have h2 := h0 m 1 ham
  rw [Real.rpow_two] at h1; rw [Real.rpow_one] at h2
  exact ⟨by exact_mod_cast h1,by exact_mod_cast h2⟩

/-- In dimension ≥4 no global rich-motion pruning is needed for the
exceptional angular generators: even all `n` sites fit in `D^(d−2)`. -/
theorem all_sites_le_angular_power {m n : ℕ} (hm : 3 ≤ m) {ξ : ℝ} (hn : 1 ≤ n) (hξ : 0 ≤ ξ) :
    n ≤ (degree m n ξ)^(m-1) := by
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hi : 1 ≤ (alpha m+ξ)*(m-1 : ℕ) := by
    have hm1 : 1 ≤ m := by omega
    have hm' : 3 ≤ (m:ℝ) := by exact_mod_cast hm
    have hm0 : 0 ≤ (m:ℝ)-1 := by linarith
    rw [Nat.cast_sub hm1,Nat.cast_one,add_mul]
    unfold alpha; rw [div_mul_eq_mul_div]
    have h' : 1 ≤ 2*((m:ℝ)-1)/(m+1) := by
      apply (le_div_iff₀ (by positivity)).mpr; linarith
    linarith [mul_nonneg hξ hm0]
  have hb := Real.rpow_le_rpow_of_exponent_le hn1 hi
  rw [Real.rpow_one,Real.rpow_mul_natCast (by positivity)] at hb
  exact_mod_cast hb.trans (pow_le_pow_left₀ (by positivity) (degree_bounds (m:=m) hn hξ).2.1 _)

section Certificate

variable {X γ K : Type*} [MetricSpace X] [DecidableEq X] [Field K] [Infinite K]

/-- The two rank outputs on the actual retained cloud, together with the
accepted-pair relation. No bounded sheet closure, matching finiteness or
incidence estimate is assumed here. The exceptional family is allowed to
have overlaps of arbitrary multiplicities. -/
structure Ranked (Q : Finset X) (γ K : Type*) [Field K] (m D : ℕ) where
  S : Finset (X×X)
  hS : S ⊆ Q.offDiag
  R : X×X → Finset (X×X)
  E : Finset γ
  C : γ → Finset (X×X)
  M : Matrix (Fin (m+1)) (Fin (m+1)) K
  hM : Mᵀ*M=1
  x : X×X → Site m K
  y : X×X → Site m K
  k : ℕ
  b : ℕ
  equal : ∀ z ∈ Q ×ˢ Q, ∀ t ∈ Q ×ˢ Q, t ∈ R z → normSq (y t-y z) = normSq (x t-x z)
  points : PointRanks (Q ×ˢ Q) M x y k D
  rays : AngularCap (Q ×ˢ Q) M x y (fun z t ↦ t ∈ R z) (2*D+1) b
  cover : ∀ p ∈ S, ∀ q ∈ S, dist p.1 p.2 = dist q.1 q.2 →
    (p.2,q.2) ∈ R (p.1,q.1) ∨ ∃ e ∈ E, (p.1,q.1) ∈ C e ∧ (p.2,q.2) ∈ C e

/-- Construct the actual finite `EdgeCap` certificate, with its explicit
dimension-dependent closure cost. -/
def Ranked.toCover {Q : Finset X} {m D : ℕ} (v : Ranked Q γ K m D) : EdgeCap.Cover Q γ where
  S := v.S
  hS := v.hS
  R := v.R
  E := v.E
  C := v.C
  D := v.b
  c := loss m v.k
  closure := root_bound (Q ×ˢ Q) v.M v.hM v.x v.y v.R D v.b v.k v.equal v.rays v.points
  cover := v.cover

/-- Polynomial-scale upper estimates supplied by the geometry, *before* absorbing
constants, the packet-doubling loss or the integer-degree exponent. -/
structure Control {Q : Finset X} {m D : ℕ} (v : Ranked Q γ K m D) (n : ℕ) (ξ c : ℝ) : Prop where
  density : (n:ℝ)^2 ≤ v.S.card * (c * (n:ℝ)^ξ)
  points : (v.k:ℝ) ≤ c*(n:ℝ)^ξ
  rays : (v.b:ℝ) ≤ (c*(n:ℝ)^ξ)*((2*D+1 : ℕ):ℝ)^m
  error : ((∑ e ∈ v.E, (v.C e).card^2 : ℕ):ℝ) ≤ c*(n:ℝ)^(4-alpha m+ξ)

/-- A uniform fixed constant is absorbed into any positive exponent gap. -/
lemma eventually_mul_pow_le (c : ℝ) {a b : ℝ} (h : a < b) :
    ∀ᶠ n : ℕ in atTop, c*(n:ℝ)^a ≤ (n:ℝ)^b := by
  have ht := ((tendsto_rpow_atTop (sub_pos.mpr h)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop c
  filter_upwards [ht,eventually_ge_atTop 1] with n hn hn1
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0<n)
  calc c*(n:ℝ)^a ≤ (n:ℝ)^(b-a)*(n:ℝ)^a := mul_le_mul_of_nonneg_right hn (by positivity)
       _ = _ := by rw [← Real.rpow_add hn0,sub_add_cancel]

private lemma degree_mass {m n : ℕ} {ξ c : ℝ} (hn : 1 ≤ n) (hξ : 0 ≤ ξ) (hc : 0 ≤ c)
    (b : ℕ) (hb : (b:ℝ) ≤ (c*(n:ℝ)^ξ)*((2*degree m n ξ+1 : ℕ):ℝ)^m) :
    (b:ℝ)+1 ≤ (c*5^m+1)*(n:ℝ)^(2-alpha m+((m:ℝ)+1)*ξ) := by
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  let e := 2-alpha m+((m:ℝ)+1)*ξ
  have he : ξ + (alpha m+ξ)*m = e := by dsimp [e]; nlinarith only [alpha_mul_domain m]
  have eg : 0 ≤ e := by dsimp [e]; exact add_nonneg (sub_nonneg.mpr (alpha_le_two m)) (by positivity)
  have hs := (degree_bounds (m:=m) hn hξ).2.2
  have hpow : ((2*degree m n ξ+1 : ℕ):ℝ)^m ≤ 5^m*(n:ℝ)^((alpha m+ξ)*m) := by
    rw [Real.rpow_mul_natCast hn0.le,← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hs m
  calc
    (b:ℝ)+1 ≤ (c*(n:ℝ)^ξ)*(5^m*(n:ℝ)^((alpha m+ξ)*m))+1 := by
      exact add_le_add_left (hb.trans (mul_le_mul_of_nonneg_left hpow (by positivity))) _
    _ = (c*5^m)*(n:ℝ)^e+1 := by
      rw [← he,Real.rpow_add hn0]; ring
    _ ≤ (c*5^m)*(n:ℝ)^e+(n:ℝ)^e := add_le_add_right (Real.one_le_rpow hn1 eg) _
    _ = _ := by change _ = (c*5^m+1)*(n:ℝ)^e; ring

/-- A single threshold in the *original* cloud size, uniform over every choice
of retained cloud, finite motion set, input data, field, etc. Density and
thinning losses may be nonconstant (of size `c n^ξ`). -/
theorem eventually_boundsOn (m : ℕ) {ξ η c : ℝ} (hξ : 0 < ξ)
    (hη : ((m:ℝ)+1)*ξ < η) (hc : 0 ≤ c) :
    ∀ᶠ n : ℕ in atTop, ∀ (Q : Finset X) (v : Ranked Q γ K m (degree m n ξ)),
      Control v n ξ c → EdgeCap.BoundsOn v.toCover n (alpha m) η := by
  have hξη : ξ < η := by nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) hξ.le]
  have hr : 2-alpha m+((m:ℝ)+1)*ξ < 2-alpha m+η := by linarith
  have ht : 4-alpha m+ξ < 4-alpha m+η := by linarith
  let H := (2*(m+1)+1)^m
  filter_upwards [eventually_ge_atTop 1, eventually_mul_pow_le c hξη,
    eventually_mul_pow_le (c*H) hξη,eventually_mul_pow_le (c*5^m+1) hr,eventually_mul_pow_le c ht]
    with n hn hden hcl hrad htail
  intro Q v hv
  constructor
  · exact hv.density.trans (mul_le_mul_of_nonneg_left hden (by positivity))
  · exact (degree_mass hn hξ.le hc v.b hv.rays).trans hrad
  · change (loss m v.k : ℝ) ≤ (n:ℝ)^η
    change ((v.k * H:ℕ):ℝ) ≤ _
    rw [Nat.cast_mul]
    calc
      _ ≤ (c*(n:ℝ)^ξ)*(H:ℝ) := mul_le_mul_of_nonneg_right hv.points (by positivity)
      _ = (c*H)*(n:ℝ)^ξ := by ring
      _ ≤ _ := hcl
  · exact hv.error.trans htail

/-- What remains to prove geometrically in a fixed dimension: in a configuration
with too small a palette, choose a subcloud, rows, a common frame, and its
point/ray data at the *explicit* uniform degree. A single constant may depend
on the two exponent slacks but not on `n`, `P`, or the resulting witnesses. -/
def RankProfile (γ K : Type*) [Field K] (m : ℕ) (family : Finset X → Prop) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ ξ : ℝ, 0 < ξ → ∃ c : ℝ, 0 ≤ c ∧
    ∀ᶠ n : ℕ in atTop, ∀ P : Finset X, P.card=n → family P →
      (distinctDistances P:ℝ) < (n:ℝ)^(alpha m-δ) →
        ∃ Q ⊆ P, ∃ v : Ranked Q γ K m (degree m n ξ), Control v n ξ c

/-- Actual quantified finite certificates, with no implicit diameter, scale or
presupposed relation between `n` and the retained cloud size. -/
theorem certificates_of_profile {m : ℕ} {family : Finset X → Prop}
    (h : RankProfile γ K m family) : EdgeCap.Certificates γ family (alpha m) := by
  apply EdgeCap.certificates_of_subcloud
  intro δ hδ η hη
  let ξ := (η/2)/((m:ℝ)+1)
  have hp : 0 < (m:ℝ)+1 := by positivity
  have hξ : 0 < ξ := by dsimp [ξ]; positivity
  have hη' : ((m:ℝ)+1)*ξ < η := by
    dsimp [ξ]; rw [mul_div_cancel₀ _ hp.ne']; linarith
  obtain ⟨c,hc,hG⟩ := h δ hδ ξ hξ
  filter_upwards [hG,eventually_boundsOn (X:=X) (γ:=γ) (K:=K) m hξ hη' hc] with n hn hnum
  intro P hP hF hpal
  obtain ⟨Q,hQ,v,hv⟩ := hn P hP hF hpal
  exact ⟨Q,hQ,v.toCover,hnum Q v hv⟩

open Classical in
/-- The Euclidean dimension-cap statement on ordinary finite point sets. -/
theorem euclidean_of_profile {m : ℕ}
    (h : RankProfile γ K m (fun _ : Finset (ℝ^(m+1)) ↦ True)) :
    DimensionCap.Euclidean (m+1) := by
  apply EdgeCap.euclidean_of_certificates (γ:=γ) (Nat.succ_pos _)
  simpa only [Nat.cast_succ,alpha] using certificates_of_profile h

open Classical in
/-- Spherical branch, in precisely the type used for dimension induction. -/
theorem spherical_of_profile {m : ℕ}
    (h : RankProfile γ K m (fun P : Finset (ℝ^((m+1)+1)) ↦ ∀ x ∈ P, ‖x‖ = 1)) :
    DimensionCap.Spherical (m+1) := by
  apply EdgeCap.spherical_of_certificates (γ:=γ) (Nat.succ_pos _)
  simpa only [Nat.cast_succ,alpha] using certificates_of_profile h

end Certificate

end Erdos1083.HouseholderScale
