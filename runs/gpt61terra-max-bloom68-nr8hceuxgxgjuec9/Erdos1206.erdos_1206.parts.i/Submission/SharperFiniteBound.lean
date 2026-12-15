import Submission.FiniteBound

/-!
# A denser disjoint packing of the 1729 identity

The four roots `{k, 9*k, 10*k, 12*k}` cannot all belong to a cube-Sidon
set.  We use 28 smooth scales `s` such that the sets
`{s, 9*s, 10*s, 12*s}` are disjoint.  Multiplying each by a positive
integer `q` coprime to 30 preserves disjointness, even across different
values of `q`: every base vertex divides a fixed power of 30.  Counting
residue classes modulo 30 gives a floor-free density coefficient
`137733491 / 145800000 < 0.945`.

A second verified packing, using the same identity and other explicit cube
collisions, yields for every `N` and every Sidon subset `S` of the first `N`
cubes

    9534157974000 * S.card ≤ 8947686553031 * N + 2418132535459031.

This has leading coefficient `< 0.938488` and additive term `< 254`.
A sharper exact all-`N` estimate counts all admissible coprime dilations.
This is infrastructure for the finite problem, not a proof or disproof of
the Erdős positive-density assertion.
-/

open Finset
open Erdos1206.SquarefreeReduction
open Erdos1206.FiniteBound

namespace Erdos1206.SharperFiniteBound

/-- A finite packing of dilates of the identity `1^3+12^3=9^3+10^3`. -/
def scales : Finset ℕ :=
  {1, 2, 3, 5, 8, 15, 16, 25, 32, 40, 54, 64, 75, 81, 120, 125,
    162, 200, 243, 375, 405, 432, 600, 625, 864, 1000, 1215, 1296}

lemma scales_card : scales.card = 28 := by decide
lemma scale_pos : ∀ s ∈ scales, 0 < s := by decide

/-- All base vertices are supported on the primes 2, 3, 5. -/
lemma base_vertex_smooth : ∀ s ∈ scales, ∀ a ∈ coefficients, s * a ∣ 30 ^ 8 := by
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- The 28 four-element base blocks have no vertices in common. -/
lemma base_vertex_inj :
    Set.InjOn (fun p : ℕ × ℕ => p.1 * p.2) (scales.product coefficients : Set (ℕ × ℕ)) := by
  apply Finset.card_image_iff.mp
  decide

/-- Smooth parts and 30-coprime parts of a positive product are unique. -/
lemma smooth_rough_unique {x y q r : ℕ} (hx : x ∣ 30 ^ 8) (hy : y ∣ 30 ^ 8)
    (hq : Nat.Coprime q 30) (hr : Nat.Coprime r 30) (hxpos : 0 < x)
    (heq : x * q = y * r) : x = y ∧ q = r := by
  have hxr : Nat.Coprime x r := (hr.pow_right 8).symm.coprime_dvd_left hx
  have hyq : Nat.Coprime y q := (hq.pow_right 8).symm.coprime_dvd_left hy
  have hxy : x ∣ y := hxr.dvd_of_dvd_mul_right (by
    rw [← heq]
    exact dvd_mul_right x q)
  have hyx : y ∣ x := hyq.dvd_of_dvd_mul_right (by
    rw [heq]
    exact dvd_mul_right y r)
  have hxy' : x = y := Nat.dvd_antisymm hxy hyx
  subst y
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left hxpos heq⟩

/-- A scale, a complete 30-block, and one of the eight coprime residues. -/
def indices (N : ℕ) : Finset (Σ _ : ℕ, ℕ × ℕ) :=
  scales.sigma (fun s => (Finset.range (N / (360 * s))).product residues)

/-- The coprime part of the multiplier indexed by `p`. -/
def roughPart (p : Σ _ : ℕ, ℕ × ℕ) : ℕ := 30 * p.2.1 + p.2.2

/-- The multiplier used in the 1729 identity. -/
def multiplier (p : Σ _ : ℕ, ℕ × ℕ) : ℕ := p.1 * roughPart p

lemma indices_card (N : ℕ) :
    (indices N).card = ∑ s ∈ scales, 8 * (N / (360 * s)) := by
  have hr : residues.card = 8 := by decide
  simp [indices, hr, Nat.mul_comm]

lemma index_properties {N : ℕ} {p : Σ _ : ℕ, ℕ × ℕ} (hp : p ∈ indices N) :
    p.1 ∈ scales ∧ 0 < roughPart p ∧ Nat.Coprime (roughPart p) 30 ∧
      0 < multiplier p ∧ 12 * multiplier p ≤ N := by
  have hp' := Finset.mem_sigma.mp hp
  have hs : p.1 ∈ scales := hp'.1
  have hj : p.2.1 < N / (360 * p.1) := Finset.mem_range.mp (Finset.mem_product.mp hp'.2).1
  have hr : p.2.2 ∈ residues := (Finset.mem_product.mp hp'.2).2
  have hrb := residue_bounds hr
  have hroughpos : 0 < roughPart p := by dsimp [roughPart]; omega
  have hroughcp : Nat.Coprime (roughPart p) 30 := by
    simpa [roughPart] using residue_coprime hr
  have hroughbound : roughPart p ≤ 30 * (N / (360 * p.1)) := by
    dsimp [roughPart]
    omega
  refine ⟨hs, hroughpos, hroughcp, Nat.mul_pos (scale_pos p.1 hs) hroughpos, ?_⟩
  calc
    12 * multiplier p = (12 * p.1) * roughPart p := by simp [multiplier]; ring
    _ ≤ (12 * p.1) * (30 * (N / (360 * p.1))) :=
      Nat.mul_le_mul_left _ hroughbound
    _ = (360 * p.1) * (N / (360 * p.1)) := by ring
    _ ≤ N := Nat.mul_div_le N (360 * p.1)

lemma roughPart_injective {N : ℕ} {p q : Σ _ : ℕ, ℕ × ℕ}
    (hp : p ∈ indices N) (hq : q ∈ indices N)
    (hs : p.1 = q.1) (heq : roughPart p = roughPart q) : p = q := by
  have hp' := residue_bounds (Finset.mem_product.mp (Finset.mem_sigma.mp hp).2).2
  have hq' := residue_bounds (Finset.mem_product.mp (Finset.mem_sigma.mp hq).2).2
  dsimp [roughPart] at heq
  rcases p with ⟨s, j, r⟩
  rcases q with ⟨t, k, u⟩
  dsimp at *
  have hj : j = k := by omega
  have hr : r = u := by omega
  subst t
  subst k
  subst u
  rfl

/-- Select an omitted root in each indexed quadruple. -/
def selectedRoot (A : Finset ℕ) (p : Σ _ : ℕ, ℕ × ℕ) : ℕ :=
  chosenCoefficient A (multiplier p) * multiplier p

lemma selectedRoot_injective_on (N : ℕ) (A : Finset ℕ) :
    Set.InjOn (selectedRoot A) (indices N : Set (Σ _ : ℕ, ℕ × ℕ)) := by
  intro p hp q hq heq
  have hp' := index_properties hp
  have hq' := index_properties hq
  have hap : chosenCoefficient A (multiplier p) ∈ coefficients := chosenCoefficient_mem _ _
  have haq : chosenCoefficient A (multiplier q) ∈ coefficients := chosenCoefficient_mem _ _
  have hprod :
      (p.1 * chosenCoefficient A (multiplier p)) * roughPart p =
        (q.1 * chosenCoefficient A (multiplier q)) * roughPart q := by
    simpa [selectedRoot, multiplier, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using heq
  have hxpos : 0 < p.1 * chosenCoefficient A (multiplier p) :=
    Nat.mul_pos (scale_pos _ hp'.1) (coefficient_bounds hap).1
  have hu := smooth_rough_unique (base_vertex_smooth _ hp'.1 _ hap)
    (base_vertex_smooth _ hq'.1 _ haq) hp'.2.2.1 hq'.2.2.1 hxpos hprod
  have hbase : (p.1, chosenCoefficient A (multiplier p)) =
      (q.1, chosenCoefficient A (multiplier q)) := by
    apply base_vertex_inj
    · exact Finset.mem_product.mpr ⟨hp'.1, hap⟩
    · exact Finset.mem_product.mpr ⟨hq'.1, haq⟩
    · exact hu.1
  have hs : p.1 = q.1 := congrArg Prod.fst hbase
  exact roughPart_injective hp hq hs hu.2

lemma selectedRoot_missing {N : ℕ} {A : Finset ℕ} (hA : CubeSidon A)
    {p : Σ _ : ℕ, ℕ × ℕ} (hp : p ∈ indices N) :
    selectedRoot A p ∈ (Finset.Icc 1 N) \ A := by
  have hprop := index_properties hp
  have hc := coefficient_bounds (chosenCoefficient_mem A (multiplier p))
  apply Finset.mem_sdiff.mpr
  refine ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
  · dsimp [selectedRoot]
    exact Nat.mul_pos hc.1 hprop.2.2.2.1
  · dsimp [selectedRoot]
    exact (Nat.mul_le_mul_right (multiplier p) hc.2).trans hprop.2.2.2.2
  · exact chosenCoefficient_omitted hA hprop.2.2.2.1

/-- A fully explicit all-`N` bound, retaining the natural floor terms. -/
theorem cubeSidon_card_bound {N : ℕ} {A : Finset ℕ}
    (hsub : A ⊆ Finset.Icc 1 N) (hA : CubeSidon A) :
    A.card + (∑ s ∈ scales, 8 * (N / (360 * s))) ≤ N := by
  have hmissing : (indices N).card ≤ ((Finset.Icc 1 N) \ A).card :=
    Finset.card_le_card_of_injOn (selectedRoot A)
      (fun _ hp => selectedRoot_missing hA hp) (selectedRoot_injective_on N A)
  rw [indices_card] at hmissing
  have hpartition := Finset.card_sdiff_add_card_eq_card hsub
  have hinterval : (Finset.Icc 1 N).card = N := by simp
  omega

/-- The same all-`N` estimate for Sidon sets of cubes. -/
theorem sidon_cubes_card_bound {N : ℕ} {S : Finset ℕ}
    (hsub : S ⊆ (Finset.Icc 1 N).image (fun n => n ^ 3))
    (hS : IsSidon (S : Set ℕ)) :
    S.card + (∑ s ∈ scales, 8 * (N / (360 * s))) ≤ N := by
  have hroot := cubeSidon_card_bound (cubeRoots_subset (Finset.Icc 1 N) S)
    (cubeRoots_sidon hsub hS)
  simpa [cubeRoots_card_eq hsub] using hroot

/-- The same estimate for the maximum size `M N`. -/
theorem max_cubeSidon_card_bound (N : ℕ) :
    M N + (∑ s ∈ scales, 8 * (N / (360 * s))) ≤ N := by
  obtain ⟨A, hsub, hA, hcard⟩ := M_attained N
  rw [← hcard]
  exact cubeSidon_card_bound hsub hA

/-- A common multiple of all denominators `45*s`. -/
def commonDen : ℕ := 437400000

/-- The integer weights give the exact reciprocal sum of the chosen scales. -/
def weight (s : ℕ) : ℕ := commonDen / (45 * s)

lemma weight_normalization : ∀ s ∈ scales, weight s * (360 * s) = 8 * commonDen := by
  decide

lemma weight_sum : (∑ s ∈ scales, weight s) = 24199527 := by decide

lemma weight_loss_sum :
    (∑ s ∈ scales, weight s * (360 * s - 1)) = 97953400473 := by decide

/-- Bound the loss caused by rounding one residue-block count down. -/
lemma scale_floor_bound (N : ℕ) {s : ℕ} (hs : s ∈ scales) :
    weight s * N ≤ commonDen * (8 * (N / (360 * s))) + weight s * (360 * s - 1) := by
  have hspos := scale_pos s hs
  have hdiv := Nat.div_add_mod N (360 * s)
  have hmod := Nat.mod_lt N (Nat.mul_pos (by decide : 0 < 360) hspos)
  have hrem : N % (360 * s) ≤ 360 * s - 1 := by omega
  calc
    weight s * N = weight s * ((360 * s) * (N / (360 * s)) + N % (360 * s)) := by rw [hdiv]
    _ = commonDen * (8 * (N / (360 * s))) + weight s * (N % (360 * s)) := by
      rw [Nat.mul_add, ← Nat.mul_assoc, weight_normalization s hs]
      ring
    _ ≤ commonDen * (8 * (N / (360 * s))) + weight s * (360 * s - 1) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left (weight s) hrem) _

lemma summed_floor_bound (N : ℕ) :
    24199527 * N ≤ commonDen * (∑ s ∈ scales, 8 * (N / (360 * s))) + 97953400473 := by
  calc
    24199527 * N = ∑ s ∈ scales, weight s * N := by rw [← Finset.sum_mul, weight_sum]
    _ ≤ ∑ s ∈ scales,
        (commonDen * (8 * (N / (360 * s))) + weight s * (360 * s - 1)) :=
      Finset.sum_le_sum (fun _ hs => scale_floor_bound N hs)
    _ = commonDen * (∑ s ∈ scales, 8 * (N / (360 * s))) + 97953400473 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, weight_loss_sum]

/-- A floor-free form.  Its leading coefficient is about `0.94467415`. -/
theorem cubeSidon_linear_card_bound {N : ℕ} {A : Finset ℕ}
    (hsub : A ⊆ Finset.Icc 1 N) (hA : CubeSidon A) :
    145800000 * A.card ≤ 137733491 * N + 32651133491 := by
  have h := cubeSidon_card_bound hsub hA
  have hf := summed_floor_bound N
  dsimp [commonDen] at hf
  omega

/-- The floor-free bound for Sidon sets of cubes, valid for every `N`. -/
theorem sidon_cubes_linear_card_bound {N : ℕ} {S : Finset ℕ}
    (hsub : S ⊆ (Finset.Icc 1 N).image (fun n => n ^ 3))
    (hS : IsSidon (S : Set ℕ)) :
    145800000 * S.card ≤ 137733491 * N + 32651133491 := by
  have hroot := cubeSidon_linear_card_bound (cubeRoots_subset (Finset.Icc 1 N) S)
    (cubeRoots_sidon hsub hS)
  simpa [cubeRoots_card_eq hsub] using hroot

/-- The floor-free bound for the maximum `M N`. -/
theorem max_cubeSidon_linear_card_bound (N : ℕ) :
    145800000 * M N ≤ 137733491 * N + 32651133491 := by
  obtain ⟨A, hsub, hA, hcard⟩ := M_attained N
  rw [← hcard]
  exact cubeSidon_linear_card_bound hsub hA

#print axioms cubeSidon_card_bound
#print axioms sidon_cubes_card_bound
#print axioms max_cubeSidon_card_bound
#print axioms cubeSidon_linear_card_bound
#print axioms sidon_cubes_linear_card_bound
#print axioms max_cubeSidon_linear_card_bound

/-
## A stronger packing using additional cube identities

The preceding bound uses only the 1729 identity.  As a separate improvement,
the following finite packing also uses other explicitly verified collisions,
for example `2^3+34^3=15^3+33^3` and `17^3+55^3=24^3+54^3`.
Each base vertex is supported on 2, 3, 5, 11, 17.  The 60 base blocks are
disjoint, and dilation by numbers coprime to 5610 preserves that property.
-/
namespace ManyBlocks

structure Block where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  deriving DecidableEq

/-- Explicit disjoint equal-cube-sum quadruples in increasing order. -/
def blocks : Finset Block :=
  { ⟨1, 9, 10, 12⟩,
    ⟨4, 18, 30, 32⟩,
    ⟨2, 15, 33, 34⟩,
    ⟨6, 27, 45, 48⟩,
    ⟨17, 24, 54, 55⟩,
    ⟨8, 36, 60, 64⟩,
    ⟨16, 72, 120, 128⟩,
    ⟨11, 99, 110, 132⟩,
    ⟨20, 90, 150, 160⟩,
    ⟨68, 96, 216, 220⟩,
    ⟨40, 180, 300, 320⟩,
    ⟨102, 144, 324, 330⟩,
    ⟨22, 165, 363, 374⟩,
    ⟨50, 225, 375, 400⟩,
    ⟨108, 192, 396, 408⟩,
    ⟨66, 297, 495, 528⟩,
    ⟨170, 240, 540, 550⟩,
    ⟨153, 272, 561, 578⟩,
    ⟨187, 264, 594, 605⟩,
    ⟨51, 459, 510, 612⟩,
    ⟨80, 360, 600, 640⟩,
    ⟨204, 288, 648, 660⟩,
    ⟨198, 352, 726, 748⟩,
    ⟨75, 675, 750, 900⟩,
    ⟨243, 432, 891, 918⟩,
    ⟨81, 729, 810, 972⟩,
    ⟨85, 765, 850, 1020⟩,
    ⟨88, 792, 880, 1056⟩,
    ⟨340, 480, 1080, 1100⟩,
    ⟨306, 544, 1122, 1156⟩,
    ⟨121, 1089, 1210, 1452⟩,
    ⟨125, 1125, 1250, 1500⟩,
    ⟨405, 720, 1485, 1530⟩,
    ⟨135, 1215, 1350, 1620⟩,
    ⟨136, 1224, 1360, 1632⟩,
    ⟨450, 800, 1650, 1700⟩,
    ⟨486, 864, 1782, 1836⟩,
    ⟨256, 1152, 1920, 2048⟩,
    ⟨576, 1024, 2112, 2176⟩,
    ⟨680, 960, 2160, 2200⟩,
    ⟨200, 1800, 2000, 2400⟩,
    ⟨250, 2250, 2500, 3000⟩,
    ⟨935, 1320, 2970, 3025⟩,
    ⟨255, 2295, 2550, 3060⟩,
    ⟨384, 1728, 2880, 3072⟩,
    ⟨270, 2430, 2700, 3240⟩,
    ⟨275, 2475, 2750, 3300⟩,
    ⟨289, 2601, 2890, 3468⟩,
    ⟨1088, 1536, 3456, 3520⟩,
    ⟨990, 1760, 3630, 3740⟩,
    ⟨242, 1815, 3993, 4114⟩,
    ⟨1377, 1944, 4374, 4455⟩,
    ⟨1445, 2040, 4590, 4675⟩,
    ⟨1296, 2304, 4752, 4896⟩,
    ⟨425, 3825, 4250, 5100⟩,
    ⟨1440, 2560, 5280, 5440⟩,
    ⟨1683, 2376, 5346, 5445⟩,
    ⟨1734, 2448, 5508, 5610⟩,
    ⟨484, 4356, 4840, 5808⟩,
    ⟨500, 4500, 5000, 6000⟩ }

/-- The vertices in a base collision. -/
def vertices (B : Block) : Finset ℕ := {B.a, B.b, B.c, B.d}

/-- All conditions required of a base block. -/
def Valid (B : Block) : Prop :=
  0 < B.a ∧ B.a < B.b ∧ B.b < B.c ∧ B.c < B.d ∧
    B.a ^ 3 + B.d ^ 3 = B.b ^ 3 + B.c ^ 3 ∧
    ∀ x ∈ vertices B, x ∣ 5610 ^ 11

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma blocks_card : blocks.card = 60 := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- The ordering, cubic identities and smoothness of all 60 blocks. -/
lemma blocks_valid : ∀ B ∈ blocks, Valid B := by
  unfold Valid
  decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
/-- No two distinct base blocks share a vertex. -/
lemma base_vertex_inj :
    Set.InjOn (fun p : Σ _ : Block, ℕ => p.2) (blocks.sigma vertices : Set (Σ _ : Block, ℕ)) := by
  apply Finset.card_image_iff.mp
  decide

lemma vertex_bounds {B : Block} (hB : B ∈ blocks) {x : ℕ} (hx : x ∈ vertices B) :
    0 < x ∧ x ≤ B.d := by
  have hv := blocks_valid B hB
  simp only [vertices, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> dsimp [Valid] at hv <;> omega

/-- A common multiple of the 60 block maxima. -/
def commonDen : ℕ := 2175351552000

def weight (B : Block) : ℕ := commonDen / B.d

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma weight_normalization :
    ∀ B ∈ blocks, weight B * (5610 * B.d) = 5610 * commonDen := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma weight_sum : (∑ B ∈ blocks, weight B) = 586471420969 := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma weight_loss_sum :
    (∑ B ∈ blocks, weight B * (5610 * B.d - 1)) = 732222745931779031 := by decide

-- Use the proved finite certificates rather than unfolding the 60 blocks.
attribute [irreducible] blocks

/-- Each positive dilate of a valid block contains a missing root. -/
lemma block_omission {B : Block} (hB : B ∈ blocks) {A : Finset ℕ}
    (hA : CubeSidon A) {q : ℕ} (hq : 0 < q) :
    B.a * q ∉ A ∨ B.b * q ∉ A ∨ B.c * q ∉ A ∨ B.d * q ∉ A := by
  have hv := blocks_valid B hB
  rcases hv with ⟨_, hab, hbc, _, hid, _⟩
  have hscaled : (B.a * q) ^ 3 + (B.d * q) ^ 3 =
      (B.b * q) ^ 3 + (B.c * q) ^ 3 := by
    calc
      _ = (B.a ^ 3 + B.d ^ 3) * q ^ 3 := by ring
      _ = (B.b ^ 3 + B.c ^ 3) * q ^ 3 := by rw [hid]
      _ = _ := by ring
  by_contra h
  simp only [not_or, not_not] at h
  have hc := hA (B.a * q) h.1 (B.d * q) h.2.2.2 (B.b * q) h.2.1
    (B.c * q) h.2.2.1 hscaled
  rcases hc with h | h
  · exact (Nat.ne_of_lt (Nat.mul_lt_mul_of_pos_right hab hq)) h.1
  · exact (Nat.ne_of_lt (Nat.mul_lt_mul_of_pos_right (hab.trans hbc) hq)) h.1

/-- The first omitted coefficient of a block, with its last vertex as fallback. -/
def chosenVertex (A : Finset ℕ) (B : Block) (q : ℕ) : ℕ :=
  if B.a * q ∉ A then B.a else
    if B.b * q ∉ A then B.b else if B.c * q ∉ A then B.c else B.d

lemma chosenVertex_mem (A : Finset ℕ) (B : Block) (q : ℕ) :
    chosenVertex A B q ∈ vertices B := by
  unfold chosenVertex
  split_ifs <;> simp [vertices]

lemma chosenVertex_omitted {B : Block} (hB : B ∈ blocks) {A : Finset ℕ}
    (hA : CubeSidon A) {q : ℕ} (hq : 0 < q) : chosenVertex A B q * q ∉ A := by
  have hex := block_omission hB hA hq
  unfold chosenVertex
  split_ifs with h1 h2 h3
  · rcases hex with h | h | h | h
    · exact (h h1).elim
    · exact (h h2).elim
    · exact (h h3).elim
    · exact h
  · exact h3
  · exact h2
  · exact h1

/-- Euler's totient here is computed via the five coprime prime factors. -/
lemma totient_5610 : Nat.totient 5610 = 1280 := by
  have h1 : Nat.Coprime 11 17 := by decide
  have h2 : Nat.Coprime 5 (11 * 17) := by decide
  have h3 : Nat.Coprime 3 (5 * (11 * 17)) := by decide
  have h4 : Nat.Coprime 2 (3 * (5 * (11 * 17))) := by decide
  rw [show 5610 = 2 * (3 * (5 * (11 * 17))) by norm_num,
    Nat.totient_mul h4, Nat.totient_mul h3, Nat.totient_mul h2, Nat.totient_mul h1,
    Nat.totient_prime (by decide : Nat.Prime 2), Nat.totient_prime (by decide : Nat.Prime 3),
    Nat.totient_prime (by decide : Nat.Prime 5), Nat.totient_prime (by decide : Nat.Prime 11),
    Nat.totient_prime (by decide : Nat.Prime 17)]

/-- The positive residue classes modulo 5610 that are coprime to it. -/
def roughResidues : Finset ℕ := (Finset.range 5610).filter (fun r => Nat.Coprime 5610 r)

lemma roughResidues_card : roughResidues.card = 1280 := by
  change Nat.totient 5610 = 1280
  exact totient_5610

lemma roughResidues_properties {r : ℕ} (hr : r ∈ roughResidues) :
    0 < r ∧ r < 5610 ∧ Nat.Coprime r 5610 := by
  have hr' := Finset.mem_filter.mp hr
  have hcp := hr'.2
  have hr0 : r ≠ 0 := by
    intro h
    subst r
    norm_num at hcp
  exact ⟨Nat.pos_of_ne_zero hr0, Finset.mem_range.mp hr'.1, hcp.symm⟩

-- Keep the large residue finset abstract in the proofs below.
attribute [irreducible] roughResidues

/-- Uniqueness of a factor supported on `5610` and a coprime factor. -/
lemma smooth_rough_unique {x y q r : ℕ} (hx : x ∣ 5610 ^ 11) (hy : y ∣ 5610 ^ 11)
    (hq : Nat.Coprime q 5610) (hr : Nat.Coprime r 5610) (hxpos : 0 < x)
    (heq : x * q = y * r) : x = y ∧ q = r := by
  have hxr : Nat.Coprime x r := (hr.pow_right 11).symm.coprime_dvd_left hx
  have hyq : Nat.Coprime y q := (hq.pow_right 11).symm.coprime_dvd_left hy
  have hxy : x ∣ y := hxr.dvd_of_dvd_mul_right (by
    rw [← heq]
    exact dvd_mul_right x q)
  have hyx : y ∣ x := hyq.dvd_of_dvd_mul_right (by
    rw [heq]
    exact dvd_mul_right y r)
  have hxy' : x = y := Nat.dvd_antisymm hxy hyx
  subst y
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left hxpos heq⟩

/-- A base block, a complete 5610-block, and a coprime residue. -/
def indices (N : ℕ) : Finset (Σ _ : Block, ℕ × ℕ) :=
  blocks.sigma (fun B => (Finset.range (N / (5610 * B.d))).product roughResidues)

def roughPart (p : Σ _ : Block, ℕ × ℕ) : ℕ := 5610 * p.2.1 + p.2.2

lemma indices_card (N : ℕ) :
    (indices N).card = ∑ B ∈ blocks, 1280 * (N / (5610 * B.d)) := by
  simp [indices, roughResidues_card, Nat.mul_comm]

lemma index_properties {N : ℕ} {p : Σ _ : Block, ℕ × ℕ} (hp : p ∈ indices N) :
    p.1 ∈ blocks ∧ 0 < roughPart p ∧ Nat.Coprime (roughPart p) 5610 ∧
      p.1.d * roughPart p ≤ N := by
  have hp' := Finset.mem_sigma.mp hp
  have hB : p.1 ∈ blocks := hp'.1
  have hj : p.2.1 < N / (5610 * p.1.d) :=
    Finset.mem_range.mp (Finset.mem_product.mp hp'.2).1
  have hr : p.2.2 ∈ roughResidues := (Finset.mem_product.mp hp'.2).2
  have hrb := roughResidues_properties hr
  have hroughpos : 0 < roughPart p := by dsimp [roughPart]; omega
  have hroughcp : Nat.Coprime (roughPart p) 5610 := by
    simpa [roughPart] using hrb.2.2
  have hroughbound : roughPart p ≤ 5610 * (N / (5610 * p.1.d)) := by
    dsimp [roughPart]
    omega
  refine ⟨hB, hroughpos, hroughcp, ?_⟩
  calc
    p.1.d * roughPart p ≤ p.1.d * (5610 * (N / (5610 * p.1.d))) :=
      Nat.mul_le_mul_left _ hroughbound
    _ = (5610 * p.1.d) * (N / (5610 * p.1.d)) := by ring
    _ ≤ N := Nat.mul_div_le N (5610 * p.1.d)

lemma roughPart_injective {N : ℕ} {p q : Σ _ : Block, ℕ × ℕ}
    (hp : p ∈ indices N) (hq : q ∈ indices N)
    (hB : p.1 = q.1) (heq : roughPart p = roughPart q) : p = q := by
  have hp' := roughResidues_properties (Finset.mem_product.mp (Finset.mem_sigma.mp hp).2).2
  have hq' := roughResidues_properties (Finset.mem_product.mp (Finset.mem_sigma.mp hq).2).2
  dsimp [roughPart] at heq
  rcases p with ⟨B, j, r⟩
  rcases q with ⟨C, k, u⟩
  dsimp at *
  have hj : j = k := by omega
  have hr : r = u := by omega
  subst C
  subst k
  subst u
  rfl

/-- The missing root selected from a scaled block. -/
def selectedRoot (A : Finset ℕ) (p : Σ _ : Block, ℕ × ℕ) : ℕ :=
  chosenVertex A p.1 (roughPart p) * roughPart p

lemma selectedRoot_injective_on (N : ℕ) (A : Finset ℕ) :
    Set.InjOn (selectedRoot A) (indices N : Set (Σ _ : Block, ℕ × ℕ)) := by
  intro p hp q hq heq
  have hp' := index_properties hp
  have hq' := index_properties hq
  have hxp := chosenVertex_mem A p.1 (roughPart p)
  have hxq := chosenVertex_mem A q.1 (roughPart q)
  have hsp := (blocks_valid p.1 hp'.1).2.2.2.2.2 _ hxp
  have hsq := (blocks_valid q.1 hq'.1).2.2.2.2.2 _ hxq
  have hu := smooth_rough_unique hsp hsq hp'.2.2.1 hq'.2.2.1
    (vertex_bounds hp'.1 hxp).1 (by simpa [selectedRoot] using heq)
  have hbase : (⟨p.1, chosenVertex A p.1 (roughPart p)⟩ : Σ _ : Block, ℕ) =
      ⟨q.1, chosenVertex A q.1 (roughPart q)⟩ := by
    apply base_vertex_inj
    · exact Finset.mem_sigma.mpr ⟨hp'.1, hxp⟩
    · exact Finset.mem_sigma.mpr ⟨hq'.1, hxq⟩
    · exact hu.1
  have hB : p.1 = q.1 := congrArg (fun x : Σ _ : Block, ℕ => x.1) hbase
  exact roughPart_injective hp hq hB hu.2

lemma selectedRoot_missing {N : ℕ} {A : Finset ℕ} (hA : CubeSidon A)
    {p : Σ _ : Block, ℕ × ℕ} (hp : p ∈ indices N) :
    selectedRoot A p ∈ (Finset.Icc 1 N) \ A := by
  have hprop := index_properties hp
  have hv := vertex_bounds hprop.1 (chosenVertex_mem A p.1 (roughPart p))
  apply Finset.mem_sdiff.mpr
  refine ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
  · dsimp [selectedRoot]
    exact Nat.mul_pos hv.1 hprop.2.1
  · dsimp [selectedRoot]
    exact (Nat.mul_le_mul_right (roughPart p) hv.2).trans hprop.2.2.2
  · exact chosenVertex_omitted hprop.1 hA hprop.2.1

/-- All-`N` estimate for a cube-Sidon set of roots, with natural floor terms. -/
theorem cubeSidon_card_bound {N : ℕ} {A : Finset ℕ}
    (hsub : A ⊆ Finset.Icc 1 N) (hA : CubeSidon A) :
    A.card + (∑ B ∈ blocks, 1280 * (N / (5610 * B.d))) ≤ N := by
  have hmissing : (indices N).card ≤ ((Finset.Icc 1 N) \ A).card :=
    Finset.card_le_card_of_injOn (selectedRoot A)
      (fun _ hp => selectedRoot_missing hA hp) (selectedRoot_injective_on N A)
  rw [indices_card] at hmissing
  have hpartition := Finset.card_sdiff_add_card_eq_card hsub
  have hinterval : (Finset.Icc 1 N).card = N := by simp
  omega

/-- The exact floor-sum estimate for a Sidon set of cubes. -/
theorem sidon_cubes_card_bound {N : ℕ} {S : Finset ℕ}
    (hsub : S ⊆ (Finset.Icc 1 N).image (fun n => n ^ 3))
    (hS : IsSidon (S : Set ℕ)) :
    S.card + (∑ B ∈ blocks, 1280 * (N / (5610 * B.d))) ≤ N := by
  have hroot := cubeSidon_card_bound (cubeRoots_subset (Finset.Icc 1 N) S)
    (cubeRoots_sidon hsub hS)
  simpa [cubeRoots_card_eq hsub] using hroot

/-- The exact floor-sum estimate for the maximum `M N`. -/
theorem max_cubeSidon_card_bound (N : ℕ) :
    M N + (∑ B ∈ blocks, 1280 * (N / (5610 * B.d))) ≤ N := by
  obtain ⟨A, hsub, hA, hcard⟩ := M_attained N
  rw [← hcard]
  exact cubeSidon_card_bound hsub hA

lemma block_floor_bound (N : ℕ) {B : Block} (hB : B ∈ blocks) :
    weight B * N ≤ (5610 * commonDen) * (N / (5610 * B.d)) +
      weight B * (5610 * B.d - 1) := by
  have hv := blocks_valid B hB
  have hd : 0 < B.d := by dsimp [Valid] at hv; omega
  have hdiv := Nat.div_add_mod N (5610 * B.d)
  have hmod := Nat.mod_lt N (Nat.mul_pos (by decide : 0 < 5610) hd)
  have hrem : N % (5610 * B.d) ≤ 5610 * B.d - 1 := by omega
  calc
    weight B * N = weight B * ((5610 * B.d) * (N / (5610 * B.d)) +
        N % (5610 * B.d)) := by rw [hdiv]
    _ = (5610 * commonDen) * (N / (5610 * B.d)) + weight B * (N % (5610 * B.d)) := by
      rw [Nat.mul_add, ← Nat.mul_assoc, weight_normalization B hB]
    _ ≤ (5610 * commonDen) * (N / (5610 * B.d)) + weight B * (5610 * B.d - 1) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left (weight B) hrem) _

lemma summed_floor_bound (N : ℕ) :
    586471420969 * N ≤
      (5610 * commonDen) * (∑ B ∈ blocks, N / (5610 * B.d)) + 732222745931779031 := by
  calc
    586471420969 * N = ∑ B ∈ blocks, weight B * N := by rw [← Finset.sum_mul, weight_sum]
    _ ≤ ∑ B ∈ blocks,
        ((5610 * commonDen) * (N / (5610 * B.d)) + weight B * (5610 * B.d - 1)) :=
      Finset.sum_le_sum (fun _ hB => block_floor_bound N hB)
    _ = (5610 * commonDen) * (∑ B ∈ blocks, N / (5610 * B.d)) + 732222745931779031 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, weight_loss_sum]

/-- An explicit floor-free bound with leading coefficient about `0.93848734`. -/
theorem cubeSidon_linear_card_bound {N : ℕ} {A : Finset ℕ}
    (hsub : A ⊆ Finset.Icc 1 N) (hA : CubeSidon A) :
    9534157974000 * A.card ≤ 8947686553031 * N + 732222745931779031 := by
  have h := cubeSidon_card_bound hsub hA
  rw [← Finset.mul_sum] at h
  have hf := summed_floor_bound N
  dsimp [commonDen] at hf
  omega

/-- The floor-free bound for Sidon sets of cubes, valid for every `N`. -/
theorem sidon_cubes_linear_card_bound {N : ℕ} {S : Finset ℕ}
    (hsub : S ⊆ (Finset.Icc 1 N).image (fun n => n ^ 3))
    (hS : IsSidon (S : Set ℕ)) :
    9534157974000 * S.card ≤ 8947686553031 * N + 732222745931779031 := by
  have hroot := cubeSidon_linear_card_bound (cubeRoots_subset (Finset.Icc 1 N) S)
    (cubeRoots_sidon hsub hS)
  simpa [cubeRoots_card_eq hsub] using hroot

/-- The floor-free bound for the maximum `M N`. -/
theorem max_cubeSidon_linear_card_bound (N : ℕ) :
    9534157974000 * M N ≤ 8947686553031 * N + 732222745931779031 := by
  obtain ⟨A, hsub, hA, hcard⟩ := M_attained N
  rw [← hcard]
  exact cubeSidon_linear_card_bound hsub hA

/-
### Sharper counting of the residue classes

Rather than discard the incomplete final block modulo 5610, count every
coprime multiplier.  Inclusion–exclusion for the primes 11 and 17 and the
30-periodic classes yield a one-sided discrepancy bound of 4.
-/

/-- Positive integers at most `X` which are coprime to `n`. -/
def coprimeSet (n X : ℕ) : Finset ℕ :=
  (Finset.Icc 1 X).filter (fun x => n.Coprime x)

/-- Removing multiples of a new prime, counted by a bijective rescaling. -/
lemma count_mul_prime {n p X : ℕ} (hp : p.Prime) (hcop : n.Coprime p) :
    (coprimeSet (n * p) X).card + (coprimeSet n (X / p)).card = (coprimeSet n X).card := by
  have hgood : (coprimeSet n X).filter (fun x => ¬p ∣ x) = coprimeSet (n * p) X := by
    ext x
    simp only [coprimeSet, Finset.mem_filter, Finset.mem_Icc, Nat.coprime_mul_iff_left,
      hp.coprime_iff_not_dvd]
    tauto
  have hbad : ((coprimeSet n X).filter (fun x => p ∣ x)).card =
      (coprimeSet n (X / p)).card := by
    symm
    apply Finset.card_bij (fun r _ => p * r)
    · intro r hr
      simp only [coprimeSet, Finset.mem_filter, Finset.mem_Icc] at hr ⊢
      rcases hr with ⟨⟨hr1, hr2⟩, hrcp⟩
      refine ⟨⟨⟨?_, ?_⟩, hcop.mul_right hrcp⟩, dvd_mul_right p r⟩
      · exact Nat.mul_pos hp.pos hr1
      · simpa [Nat.mul_comm] using Nat.mul_le_of_le_div p r X hr2
    · intro r hr s hs h
      exact Nat.eq_of_mul_eq_mul_left hp.pos h
    · intro x hx
      simp only [coprimeSet, Finset.mem_filter, Finset.mem_Icc] at hx
      rcases hx with ⟨⟨⟨hx1, hx2⟩, hxcp⟩, ⟨r, rfl⟩⟩
      refine ⟨r, ?_, rfl⟩
      simp only [coprimeSet, Finset.mem_filter, Finset.mem_Icc]
      have hr1 : 0 < r := by
        by_contra hn
        have : r = 0 := by omega
        subst r
        simp at hx1
      have hr2 : r ≤ X / p := (Nat.le_div_iff_mul_le hp.pos).2 (by simpa [Nat.mul_comm] using hx2)
      exact ⟨⟨hr1, hr2⟩, (Nat.coprime_mul_iff_right.mp hxcp).2⟩
  have hpartition := Finset.card_filter_add_card_filter_not (s := coprimeSet n X) (fun x => p ∣ x)
  rw [hbad, hgood] at hpartition
  omega

lemma count30_period (X : ℕ) :
    (coprimeSet 30 (X + 30)).card = (coprimeSet 30 X).card + 8 := by
  have hu : Icc 1 (X + 30) = Icc 1 X ∪ Ico (X + 1) (X + 1 + 30) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ico]
    omega
  have hd : Disjoint ((Icc 1 X).filter (fun x => Nat.Coprime 30 x))
      ((Ico (X + 1) (X + 1 + 30)).filter (fun x => Nat.Coprime 30 x)) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico] at hx hy
    omega
  have ht : Nat.totient 30 = 8 := by decide
  unfold coprimeSet
  rw [hu, Finset.filter_union, Finset.card_union_of_disjoint hd,
    Nat.filter_coprime_Ico_eq_totient, ht]

lemma count30_mul_add (k r : ℕ) :
    (coprimeSet 30 (30 * k + r)).card = 8 * k + (coprimeSet 30 r).card := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hp := count30_period (30 * k + r)
    have ht : 30 * (k + 1) + r = (30 * k + r) + 30 := by omega
    rw [ht, hp, ih]
    omega

/-- The 30 possible remainders give exact small discrepancy bounds. -/
lemma count30_remainder : ∀ r < 30,
    4 * r ≤ 15 * (coprimeSet 30 r).card + 10 ∧
      15 * (coprimeSet 30 r).card ≤ 4 * r + 14 := by decide

lemma count30_lower (X : ℕ) : 4 * X ≤ 15 * (coprimeSet 30 X).card + 10 := by
  have hr := count30_remainder (X % 30) (Nat.mod_lt X (by decide : 0 < 30))
  have hd := Nat.div_add_mod X 30
  have hc := count30_mul_add (X / 30) (X % 30)
  rw [hd] at hc
  omega

lemma count30_upper (X : ℕ) : 15 * (coprimeSet 30 X).card ≤ 4 * X + 14 := by
  have hr := count30_remainder (X % 30) (Nat.mod_lt X (by decide : 0 < 30))
  have hd := Nat.div_add_mod X 30
  have hc := count30_mul_add (X / 30) (X % 30)
  rw [hd] at hc
  omega

/-- A uniform all-`X` lower bound, with no asymptotic or sieve assumptions. -/
lemma count5610_lower (X : ℕ) :
    128 * X ≤ 561 * (coprimeSet 5610 X).card + 2244 := by
  have h1 : (coprimeSet 330 X).card + (coprimeSet 30 (X / 11)).card =
      (coprimeSet 30 X).card := by
    simpa using (count_mul_prime (n := 30) (p := 11) (X := X) (by decide) (by decide))
  have h2 : (coprimeSet 5610 X).card + (coprimeSet 330 (X / 17)).card =
      (coprimeSet 330 X).card := by
    simpa using (count_mul_prime (n := 330) (p := 17) (X := X) (by decide) (by decide))
  have h3 : (coprimeSet 330 (X / 17)).card + (coprimeSet 30 ((X / 17) / 11)).card =
      (coprimeSet 30 (X / 17)).card := by
    simpa using (count_mul_prime (n := 30) (p := 11) (X := X / 17) (by decide) (by decide))
  have ha := count30_lower X
  have hb := count30_upper (X / 11)
  have hc := count30_upper (X / 17)
  have hd := count30_lower ((X / 17) / 11)
  omega

/-- All admissible coprime dilations of each base block. -/
def tightIndices (N : ℕ) : Finset (Σ _ : Block, ℕ) :=
  blocks.sigma (fun B => coprimeSet 5610 (N / B.d))

lemma tightIndices_card (N : ℕ) :
    (tightIndices N).card = ∑ B ∈ blocks, (coprimeSet 5610 (N / B.d)).card := by
  simp [tightIndices]

lemma tightIndex_properties {N : ℕ} {p : Σ _ : Block, ℕ} (hp : p ∈ tightIndices N) :
    p.1 ∈ blocks ∧ 0 < p.2 ∧ Nat.Coprime p.2 5610 ∧ p.1.d * p.2 ≤ N := by
  have hp' := Finset.mem_sigma.mp hp
  have hq := Finset.mem_filter.mp hp'.2
  have hi := Finset.mem_Icc.mp hq.1
  refine ⟨hp'.1, hi.1, hq.2.symm, ?_⟩
  simpa [Nat.mul_comm] using Nat.mul_le_of_le_div p.1.d p.2 N hi.2

def tightSelectedRoot (A : Finset ℕ) (p : Σ _ : Block, ℕ) : ℕ :=
  chosenVertex A p.1 p.2 * p.2

lemma tightSelectedRoot_injective_on (N : ℕ) (A : Finset ℕ) :
    Set.InjOn (tightSelectedRoot A) (tightIndices N : Set (Σ _ : Block, ℕ)) := by
  intro p hp q hq heq
  have hp' := tightIndex_properties hp
  have hq' := tightIndex_properties hq
  have hxp := chosenVertex_mem A p.1 p.2
  have hxq := chosenVertex_mem A q.1 q.2
  have hsp := (blocks_valid p.1 hp'.1).2.2.2.2.2 _ hxp
  have hsq := (blocks_valid q.1 hq'.1).2.2.2.2.2 _ hxq
  have hu := smooth_rough_unique hsp hsq hp'.2.2.1 hq'.2.2.1
    (vertex_bounds hp'.1 hxp).1 (by simpa [tightSelectedRoot] using heq)
  have hbase : (⟨p.1, chosenVertex A p.1 p.2⟩ : Σ _ : Block, ℕ) =
      ⟨q.1, chosenVertex A q.1 q.2⟩ := by
    apply base_vertex_inj
    · exact Finset.mem_sigma.mpr ⟨hp'.1, hxp⟩
    · exact Finset.mem_sigma.mpr ⟨hq'.1, hxq⟩
    · exact hu.1
  have hB := congrArg (fun x : Σ _ : Block, ℕ => x.1) hbase
  exact Sigma.ext hB (heq_of_eq hu.2)

lemma tightSelectedRoot_missing {N : ℕ} {A : Finset ℕ} (hA : CubeSidon A)
    {p : Σ _ : Block, ℕ} (hp : p ∈ tightIndices N) :
    tightSelectedRoot A p ∈ (Finset.Icc 1 N) \ A := by
  have hprop := tightIndex_properties hp
  have hv := vertex_bounds hprop.1 (chosenVertex_mem A p.1 p.2)
  apply Finset.mem_sdiff.mpr
  refine ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
  · dsimp [tightSelectedRoot]
    exact Nat.mul_pos hv.1 hprop.2.1
  · dsimp [tightSelectedRoot]
    exact (Nat.mul_le_mul_right p.2 hv.2).trans hprop.2.2.2
  · exact chosenVertex_omitted hprop.1 hA hprop.2.1

/-- The sharper exact finite bound, counting every admissible coprime multiplier. -/
theorem cubeSidon_coprime_card_bound {N : ℕ} {A : Finset ℕ}
    (hsub : A ⊆ Finset.Icc 1 N) (hA : CubeSidon A) :
    A.card + (∑ B ∈ blocks, (coprimeSet 5610 (N / B.d)).card) ≤ N := by
  have hmissing : (tightIndices N).card ≤ ((Finset.Icc 1 N) \ A).card :=
    Finset.card_le_card_of_injOn (tightSelectedRoot A)
      (fun _ hp => tightSelectedRoot_missing hA hp) (tightSelectedRoot_injective_on N A)
  rw [tightIndices_card] at hmissing
  have hpartition := Finset.card_sdiff_add_card_eq_card hsub
  have hinterval : (Finset.Icc 1 N).card = N := by simp
  omega

/-- The refined exact finite packing bound for Sidon sets of cubes. -/
theorem sidon_cubes_coprime_card_bound {N : ℕ} {S : Finset ℕ}
    (hsub : S ⊆ (Finset.Icc 1 N).image (fun n => n ^ 3))
    (hS : IsSidon (S : Set ℕ)) :
    S.card + (∑ B ∈ blocks, (coprimeSet 5610 (N / B.d)).card) ≤ N := by
  have hroot := cubeSidon_coprime_card_bound (cubeRoots_subset (Finset.Icc 1 N) S)
    (cubeRoots_sidon hsub hS)
  simpa [cubeRoots_card_eq hsub] using hroot

/-- The refined exact finite packing bound for the maximum `M N`. -/
theorem max_cubeSidon_coprime_card_bound (N : ℕ) :
    M N + (∑ B ∈ blocks, (coprimeSet 5610 (N / B.d)).card) ≤ N := by
  obtain ⟨A, hsub, hA, hcard⟩ := M_attained N
  rw [← hcard]
  exact cubeSidon_coprime_card_bound hsub hA

lemma weight_maximum {B : Block} (hB : B ∈ blocks) : weight B * B.d = commonDen := by
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 5610)
  calc
    5610 * (weight B * B.d) = weight B * (5610 * B.d) := by ring
    _ = 5610 * commonDen := weight_normalization B hB

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma tight_weight_loss_sum :
    (∑ B ∈ blocks, (2244 * commonDen + 128 * weight B * (B.d - 1))) =
      309520964538755968 := by
  unfold blocks
  decide

lemma block_coprime_floor_bound (N : ℕ) {B : Block} (hB : B ∈ blocks) :
    (128 * weight B) * N ≤ (561 * commonDen) * (coprimeSet 5610 (N / B.d)).card +
      (2244 * commonDen + 128 * weight B * (B.d - 1)) := by
  have hv := blocks_valid B hB
  have hd : 0 < B.d := by dsimp [Valid] at hv; omega
  have hdiv := Nat.div_add_mod N B.d
  have hmod := Nat.mod_lt N hd
  have hrem : N % B.d ≤ B.d - 1 := by omega
  have hcount := count5610_lower (N / B.d)
  have hcount' := Nat.mul_le_mul_left commonDen hcount
  have hrem' := Nat.mul_le_mul_left (128 * weight B) hrem
  calc
    (128 * weight B) * N = commonDen * (128 * (N / B.d)) +
        (128 * weight B) * (N % B.d) := by
      calc
        _ = (128 * weight B) * (B.d * (N / B.d) + N % B.d) := by rw [hdiv]
        _ = (128 * (weight B * B.d)) * (N / B.d) +
            (128 * weight B) * (N % B.d) := by ring
        _ = _ := by rw [weight_maximum hB]; ring
    _ ≤ commonDen * (561 * (coprimeSet 5610 (N / B.d)).card + 2244) +
        (128 * weight B) * (B.d - 1) := Nat.add_le_add hcount' hrem'
    _ = (561 * commonDen) * (coprimeSet 5610 (N / B.d)).card +
        (2244 * commonDen + 128 * weight B * (B.d - 1)) := by ring

lemma summed_coprime_floor_bound (N : ℕ) :
    75068341884032 * N ≤
      (561 * commonDen) * (∑ B ∈ blocks, (coprimeSet 5610 (N / B.d)).card) +
        309520964538755968 := by
  calc
    75068341884032 * N = ∑ B ∈ blocks, (128 * weight B) * N := by
      rw [← Finset.sum_mul, ← Finset.mul_sum, weight_sum]
      norm_num
    _ ≤ ∑ B ∈ blocks, ((561 * commonDen) * (coprimeSet 5610 (N / B.d)).card +
        (2244 * commonDen + 128 * weight B * (B.d - 1))) :=
      Finset.sum_le_sum (fun _ hB => block_coprime_floor_bound N hB)
    _ = (561 * commonDen) * (∑ B ∈ blocks, (coprimeSet 5610 (N / B.d)).card) +
        309520964538755968 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, tight_weight_loss_sum]

/-- The strongest floor-free root bound: leading coefficient about `0.93848734`. -/
theorem cubeSidon_tight_linear_card_bound {N : ℕ} {A : Finset ℕ}
    (hsub : A ⊆ Finset.Icc 1 N) (hA : CubeSidon A) :
    9534157974000 * A.card ≤ 8947686553031 * N + 2418132535459031 := by
  have h := cubeSidon_coprime_card_bound hsub hA
  have hf := summed_coprime_floor_bound N
  dsimp [commonDen] at hf
  omega

/-- The strongest floor-free bound for Sidon sets of cubes, for every `N`. -/
theorem sidon_cubes_tight_linear_card_bound {N : ℕ} {S : Finset ℕ}
    (hsub : S ⊆ (Finset.Icc 1 N).image (fun n => n ^ 3))
    (hS : IsSidon (S : Set ℕ)) :
    9534157974000 * S.card ≤ 8947686553031 * N + 2418132535459031 := by
  have hroot := cubeSidon_tight_linear_card_bound (cubeRoots_subset (Finset.Icc 1 N) S)
    (cubeRoots_sidon hsub hS)
  simpa [cubeRoots_card_eq hsub] using hroot

/-- The strongest floor-free bound for the maximum `M N`. -/
theorem max_cubeSidon_tight_linear_card_bound (N : ℕ) :
    9534157974000 * M N ≤ 8947686553031 * N + 2418132535459031 := by
  obtain ⟨A, hsub, hA, hcard⟩ := M_attained N
  rw [← hcard]
  exact cubeSidon_tight_linear_card_bound hsub hA

/-- A short-decimal consequence of the stronger bound, for all `N`. -/
theorem sidon_cubes_simple_card_bound {N : ℕ} {S : Finset ℕ}
    (hsub : S ⊆ (Finset.Icc 1 N).image (fun n => n ^ 3))
    (hS : IsSidon (S : Set ℕ)) :
    10000 * S.card ≤ 9385 * N + 2537000 := by
  have h := sidon_cubes_tight_linear_card_bound hsub hS
  omega

/-- The same easily read form for the maximum. -/
theorem max_cubeSidon_simple_card_bound (N : ℕ) :
    10000 * M N ≤ 9385 * N + 2537000 := by
  have h := max_cubeSidon_tight_linear_card_bound N
  omega

#print axioms cubeSidon_card_bound
#print axioms sidon_cubes_card_bound
#print axioms max_cubeSidon_card_bound
#print axioms cubeSidon_linear_card_bound
#print axioms sidon_cubes_linear_card_bound
#print axioms max_cubeSidon_linear_card_bound
#print axioms cubeSidon_coprime_card_bound
#print axioms sidon_cubes_coprime_card_bound
#print axioms max_cubeSidon_coprime_card_bound
#print axioms cubeSidon_tight_linear_card_bound
#print axioms sidon_cubes_tight_linear_card_bound
#print axioms max_cubeSidon_tight_linear_card_bound
#print axioms sidon_cubes_simple_card_bound
#print axioms max_cubeSidon_simple_card_bound

end ManyBlocks

end Erdos1206.SharperFiniteBound
