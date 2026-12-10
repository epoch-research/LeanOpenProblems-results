import Submission.Fivefold.Coordinates
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fintype.Prod

/-! # The two-sum chart, before choosing a center or turn

`V` is defined by finite-set operations on complex numbers. `site` is only
an indexing of that set. We check the indexing against the two-sum
definition and use exact integer tests at the indices.
-/

namespace Erdos508.Fivefold
open scoped Pointwise

noncomputable def w : ℂ := ⟨1/2, Real.sqrt 3/2⟩
noncomputable def m : ℂ := ⟨5/6, Real.sqrt 11/6⟩

theorem w_eq_exp : w = Complex.exp (((Real.pi / 3 : ℝ) : ℂ) * Complex.I) := by
  apply Complex.ext
  · exact (Complex.exp_ofReal_mul_I_re _ |>.trans Real.cos_pi_div_three).symm
  · exact (Complex.exp_ofReal_mul_I_im _ |>.trans Real.sin_pi_div_three).symm

noncomputable def H : Finset ℂ := Finset.univ.image (fun i : Fin 6 => w ^ i.val)
noncomputable def U : Finset ℂ := insert 0 (H ∪ H.image (m * ·))
noncomputable def V : Finset ℂ := (U + U).erase 0

theorem zero_notMem_V : 0 ∉ V := Finset.notMem_erase 0 _

namespace Chart

abbrev Site := Fin 72

/-- The lexicographic ordering in `bank5()`. -/
def coords : Vector Coord 72 := #v[
  ⟨-24,0,0,0⟩, ⟨-22,0,0,-2⟩, ⟨-20,0,0,-4⟩, ⟨-18,0,-6,0⟩,
  ⟨-18,0,6,0⟩, ⟨-17,-1,5,-1⟩, ⟨-17,1,-5,-1⟩, ⟨-16,0,-6,-2⟩,
  ⟨-16,0,6,-2⟩, ⟨-15,-1,5,-3⟩, ⟨-15,1,-5,-3⟩, ⟨-12,0,-12,0⟩,
  ⟨-12,0,0,0⟩, ⟨-12,0,12,0⟩, ⟨-11,-1,-1,-1⟩, ⟨-11,-1,11,-1⟩,
  ⟨-11,1,-11,-1⟩, ⟨-11,1,1,-1⟩, ⟨-10,-2,10,-2⟩, ⟨-10,0,0,-2⟩,
  ⟨-10,2,-10,-2⟩, ⟨-7,-1,5,1⟩, ⟨-7,1,-5,1⟩, ⟨-6,0,-6,0⟩,
  ⟨-6,0,6,0⟩, ⟨-5,-1,5,-1⟩, ⟨-5,1,-5,-1⟩, ⟨-4,0,-6,-2⟩,
  ⟨-4,0,6,-2⟩, ⟨-2,0,0,2⟩, ⟨-1,-1,-1,1⟩, ⟨-1,-1,11,1⟩,
  ⟨-1,1,-11,1⟩, ⟨-1,1,1,1⟩, ⟨0,-2,10,0⟩, ⟨0,0,-12,0⟩,
  ⟨0,0,12,0⟩, ⟨0,2,-10,0⟩, ⟨1,-1,-1,-1⟩, ⟨1,-1,11,-1⟩,
  ⟨1,1,-11,-1⟩, ⟨1,1,1,-1⟩, ⟨2,0,0,-2⟩, ⟨4,0,-6,2⟩,
  ⟨4,0,6,2⟩, ⟨5,-1,5,1⟩, ⟨5,1,-5,1⟩, ⟨6,0,-6,0⟩,
  ⟨6,0,6,0⟩, ⟨7,-1,5,-1⟩, ⟨7,1,-5,-1⟩, ⟨10,-2,10,2⟩,
  ⟨10,0,0,2⟩, ⟨10,2,-10,2⟩, ⟨11,-1,-1,1⟩, ⟨11,-1,11,1⟩,
  ⟨11,1,-11,1⟩, ⟨11,1,1,1⟩, ⟨12,0,-12,0⟩, ⟨12,0,0,0⟩,
  ⟨12,0,12,0⟩, ⟨15,-1,5,3⟩, ⟨15,1,-5,3⟩, ⟨16,0,-6,2⟩,
  ⟨16,0,6,2⟩, ⟨17,-1,5,1⟩, ⟨17,1,-5,1⟩, ⟨18,0,-6,0⟩,
  ⟨18,0,6,0⟩, ⟨20,0,0,4⟩, ⟨22,0,0,2⟩, ⟨24,0,0,0⟩]

def site (i : Site) : Coord := coords[i]

def rim (row : Bool) (k : Fin 6) : Site :=
  if row then (#v[52, 45, 25, 19, 26, 46] : Vector Site 6)[k]
  else (#v[59, 48, 24, 12, 23, 47] : Vector Site 6)[k]

private noncomputable def seed (row : Bool) : ℂ := if row then m else 1

private lemma first (row : Bool) : (site (rim row 0)).point = seed row := by
  cases row <;> apply Complex.ext <;> norm_num [seed, m, site, rim, coords, Coord.point]
  ring

private lemma turn (row : Bool) (k : Fin 6) :
    (site (rim row (k+1))).point = (site (rim row k)).point * w := by
  have h (p q : Coord) (h₁ : 2*q.a = p.a - 3*p.c) (h₂ : 2*q.b = p.b-p.d)
      (h₃ : 2*q.c = p.a+p.c) (h₄ : 2*q.d = 3*p.b+p.d) : q.point = p.point*w := by
    have h₁' : 2*(q.a:ℝ) = p.a - 3*p.c := by exact_mod_cast h₁
    have h₂' : 2*(q.b:ℝ) = p.b - p.d := by exact_mod_cast h₂
    have h₃' : 2*(q.c:ℝ) = p.a + p.c := by exact_mod_cast h₃
    have h₄' : 2*(q.d:ℝ) = 3*p.b + p.d := by exact_mod_cast h₄
    have hr : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    apply Complex.ext <;> simp [Coord.point, w, Complex.mul_re, Complex.mul_im]
    · linear_combination h₁'/24 + (Real.sqrt 3 * Real.sqrt 11)/24*h₂' + (p.c:ℝ)/24*hr
    · linear_combination (Real.sqrt 3)/24*h₃' + (Real.sqrt 11)/24*h₄' - (p.b:ℝ)*(Real.sqrt 11)/24*hr
  apply h <;> revert k row <;> decide +kernel

theorem point_rim (row : Bool) (k : Fin 6) :
    (site (rim row k)).point = (if row then m else 1) * w ^ k.val := by
  induction k using Fin.induction with
  | zero => simpa [seed] using first row
  | succ k ih =>
    rw [Fin.val_castSucc] at ih
    rw [Fin.val_succ, pow_succ, ← mul_assoc, ← ih]
    exact (show k.castSucc + 1 = k.succ from by simp) ▸ turn row k.castSucc

private def rawU : Finset Coord := insert Coord.zero
  ((Finset.univ.image (fun k => site (rim false k))) ∪
   (Finset.univ.image (fun k => site (rim true k))))

private lemma image_rawU : rawU.image Coord.point = U := by
  simp only [rawU, U, H, Finset.image_insert, Coord.point_zero, Finset.image_union,
    Finset.image_image, Function.comp_def, point_rim, if_true, if_false, one_mul, Bool.false_eq_true]

private def rawV := (Finset.image₂ Coord.add rawU rawU).erase Coord.zero
private theorem table_exact : Finset.univ.image site = rawV := by decide +kernel
private theorem site_injective : Function.Injective site := by
  change ∀ (i j : Site), site i = site j → i = j
  decide +kernel

noncomputable def address (i : Site) : ℂ := (site i).point

theorem address_injective : Function.Injective address := Coord.point_injective.comp site_injective

theorem addresses : Finset.univ.image address = V := by
  change Finset.univ.image (Coord.point ∘ site) = _
  rw [← Finset.image_image, table_exact, rawV, Finset.image_erase Coord.point_injective]
  rw [Coord.point_zero, Finset.image_image₂_distrib Coord.point_add, image_rawU]; rfl

theorem address_mem (i : Site) : address i ∈ V := by rw [← addresses]; simp [Finset.mem_image]

theorem card_V : V.card = 72 := by rw [← addresses, Finset.card_image_of_injective _ address_injective]; decide

theorem unit_address_iff (i : Site) : ‖address i‖ = 1 ↔ ∃ b k, i = rim b k := by
  rw [address, Coord.unit_iff]
  revert i; decide +kernel

/-- A client establishing the pair and cone hypotheses on the two sampled
hexagons needs no additional unit-radius sites. -/
theorem unit_iff_mem_rims {p : ℂ} (hp : p ∈ V) : ‖p‖ = 1 ↔ p ∈ H ∪ H.image (m * ·) := by
  rw [← addresses, Finset.mem_image] at hp
  obtain ⟨i,_,rfl⟩ := hp
  rw [unit_address_iff]
  have left (k : Fin 6) : address (rim false k) = w ^ k.val := by
    simpa only [Bool.false_eq_true, if_false, one_mul, address] using point_rim false k
  have right (k : Fin 6) : address (rim true k) = m * w ^ k.val := point_rim true k
  simp only [H, Finset.image_image, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨row,k,rfl⟩; cases row
    · exact Or.inl ⟨k, (left k).symm⟩
    · exact Or.inr ⟨k, (right k).symm⟩
  · rintro (⟨k,hk⟩ | ⟨k,hk⟩)
    · exact ⟨false, k, address_injective (hk.symm.trans (left k).symm)⟩
    · exact ⟨true, k, address_injective (hk.symm.trans (right k).symm)⟩

theorem neg_mem_V {z : ℂ} (hz : z ∈ V) : -z ∈ V := by
  rw [← addresses, Finset.mem_image] at hz
  obtain ⟨i,_,rfl⟩ := hz
  have opp : ∀ j, ∃ k, site k = (site j).neg := by decide +kernel
  obtain ⟨k,hk⟩ := opp i
  simpa only [address, hk, Coord.point_neg] using address_mem k

/-- Unordered bars are indexed once, by their larger endpoint first. -/
def bars : Finset (Site × Site) := Finset.univ.filter fun (i,j) =>
  j < i ∧ ((site i).sub (site j)).UnitTest

theorem mem_bars {i j : Site} : (i,j) ∈ bars ↔ j < i ∧ dist (address i) (address j) = 1 := by
  simp [bars, address, Coord.dist_iff]

def collinearBars := bars.filter fun (i,j) => (site i).Parallel (site j)

theorem mem_collinearBars {i j : Site} : (i,j) ∈ collinearBars ↔
    (i,j) ∈ bars ∧ (star (address i) * address j).im = 0 := by
  simp only [collinearBars, Finset.mem_filter, address, Coord.parallel_iff]

theorem bar_counts : bars.card = 234 ∧ collinearBars.card = 18 := by decide +kernel

end Chart
end Erdos508.Fivefold
