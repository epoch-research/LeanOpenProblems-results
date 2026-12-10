import Submission.FootCharge104
import Submission.RankAngle104

/-! # Bilateral permutation clocks and finite windows in the scaled rank plane

The orbit partition is on active *tokens*, not on sites or geometric labels. In particular
retaining a set of orbits never changes the jump clock on a surviving orbit.
-/

namespace Erdos104

/-- Retain any set of indices without changing the tokens, positions, costs, or clocks. -/
def FootCharge.Paths.restrict {ι β X : Type*} [PseudoMetricSpace X] (P : FootCharge.Paths ι β X)
    (keep : Set ι) : FootCharge.Paths keep β X where
  tok i := P.tok i.val
  pos := P.pos
  inj i := P.inj i.val
  separate h := Subtype.ext (P.separate h)
  cost := P.cost
  nonneg := P.nonneg
  jump_le i := P.jump_le i.val

namespace OrbitWindow
open ParallelDrift Finset

/-- Each active rank site contributes exactly its three slot tokens. -/
abbrev V (active : Cell → Prop) := {p : Cell × Fin 3 // active p.1}

variable {active : Cell → Prop} (e : Equiv.Perm (V active))

/-- Positive iterates of the successor never return a token to itself. -/
def NoCycles : Prop := ∀ (t : V active) (n : ℕ), 0 < n → (e ^ n) t ≠ t

/-- Orbit indices use only the successor permutation. -/
abbrev Orbit := Quotient (Equiv.Perm.SameCycle.setoid e)

/-- The orbit of a token. -/
def orbitOf (t : V active) : Orbit e := Quotient.mk _ t

/-- The arbitrary quotient representative sets only the integer time origin. -/
noncomputable def clock (i : Orbit e) (k : ℤ) : V active := (e ^ k) i.out

/-- Rebase the clock at any marked time, in either time direction. -/
theorem clock_add (i : Orbit e) (k n : ℤ) : clock e i (k+n) = (e ^ n) (clock e i k) := by
  simp only [clock, add_comm k n, zpow_add, Equiv.Perm.mul_apply]

@[simp] theorem clock_succ (i : Orbit e) (k : ℤ) : clock e i (k+1) = e (clock e i k) := by
  simp [clock_add]

@[simp] theorem orbitOf_clock (i : Orbit e) (k : ℤ) : orbitOf e (clock e i k) = i := by
  calc
    orbitOf e (clock e i k) = orbitOf e i.out :=
      (Quotient.sound (s := Equiv.Perm.SameCycle.setoid e) (show e.SameCycle i.out (clock e i k) from ⟨k, rfl⟩)).symm
    _ = i := Quotient.out_eq _

/-- Every member of an orbit occurs on its clock. -/
theorem exists_clock_iff (i : Orbit e) (t : V active) :
    (∃ k, clock e i k = t) ↔ orbitOf e t = i := by
  constructor
  · rintro ⟨k, rfl⟩; exact orbitOf_clock e i k
  · intro h
    exact Quotient.exact ((Quotient.out_eq i).trans h.symm)

/-- No time collisions on a bilateral clock: a collision would give a positive return. -/
theorem clock_injective (hf : NoCycles e) (i : Orbit e) : Function.Injective (clock e i) := by
  have ne {a b : ℤ} (hab : a < b) : clock e i a ≠ clock e i b := by
    intro h
    apply hf (clock e i a) (b-a).toNat (by omega)
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega : 0 ≤ b-a), ← clock_add]
    simpa using h.symm
  intro a b h
  rcases lt_trichotomy a b with hlt | heq | hgt
  · exact (ne hlt h).elim
  · exact heq
  · exact (ne hgt h.symm).elim

/-- Distinct orbit clocks have disjoint token ranges. -/
theorem clock_separate {i j : Orbit e} {k n : ℤ} (h : clock e i k = clock e j n) : i = j := by
  simpa only [orbitOf_clock] using congrArg (orbitOf e) h

/-- Partition of *all* active tokens, with a unique orbit index and a unique integer time. -/
theorem clock_bijective (hf : NoCycles e) :
    Function.Bijective (fun p : Orbit e × ℤ => clock e p.1 p.2) := by
  constructor
  · rintro ⟨i,k⟩ ⟨j,n⟩ h
    obtain rfl := clock_separate e h
    exact Prod.ext rfl (clock_injective e hf i h)
  · intro t
    obtain ⟨k,hk⟩ := (exists_clock_iff e (orbitOf e t) t).2 rfl
    exact ⟨(orbitOf e t,k), hk⟩

/-- Scaled rank position in a genuine Euclidean plane, independent of the slot. -/
noncomputable def pos (s : ℕ) (t : V active) : EuclideanSpace ℝ (Fin 2) :=
  (1 / (s : ℝ)) • RankParallel.toPlane ((t.val.1.1 : ℝ), (t.val.1.2 : ℝ))

/-- Unscaled, integral Manhattan cost of the outgoing jump at its origin. -/
def jump (t : V active) : ℕ :=
  ((e t).val.1.1 - t.val.1.1).natAbs + ((e t).val.1.2 - t.val.1.2).natAbs

private theorem dist_plane_le (u v : ℝ × ℝ) :
    dist (RankParallel.toPlane u) (RankParallel.toPlane v) ≤ |v.1-u.1| + |v.2-u.2| := by
  rw [dist_comm, EuclideanSpace.dist_eq]
  simp only [RankParallel.toPlane, WithLp.ofLp_toLp, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Real.dist_eq]
  apply (Real.sqrt_le_left (by positivity)).2
  nlinarith [mul_nonneg (abs_nonneg (v.1-u.1)) (abs_nonneg (v.2-u.2))]

/-- Scaling by `s ≥ 1` can only decrease the jump distance. -/
theorem dist_pos_le_jump (s : ℕ) (hs : 1 ≤ s) (t : V active) :
    dist (pos s t) (pos s (e t)) ≤ jump e t := by
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have h1 : 1 / (s : ℝ) ≤ 1 := (div_le_one (zero_lt_one.trans_le hs')).2 hs'
  rw [pos, pos, dist_smul₀, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  refine (mul_le_of_le_one_left (dist_nonneg ..) h1).trans ?_
  simpa only [jump, Nat.cast_add, Nat.cast_natAbs, Int.cast_abs, Int.cast_sub] using
    dist_plane_le ((t.val.1.1 : ℝ), (t.val.1.2 : ℝ)) (((e t).val.1.1 : ℝ), ((e t).val.1.2 : ℝ))

/-- The full orbit packing. Use `(paths e hf s hs).restrict keep` for any retained set. -/
noncomputable def paths (hf : NoCycles e) (s : ℕ) (hs : 1 ≤ s) :
    FootCharge.Paths (Orbit e) (V active) (EuclideanSpace ℝ (Fin 2)) where
  tok := clock e
  pos := pos s
  inj := clock_injective e hf
  separate := clock_separate e
  cost := fun t => jump e t
  nonneg t := Nat.cast_nonneg _
  jump_le i k := by rw [clock_succ]; exact dist_pos_le_jump e s hs _

/-- Natural-valued unscaled squared radius of a lattice site. -/
def sqRank (p : Cell) : ℕ := p.1.natAbs^2 + p.2.natAbs^2

private theorem cast_sqRank (p : Cell) :
    (sqRank p : ℝ) = (p.1 : ℝ)^2 + (p.2 : ℝ)^2 := by
  simp [sqRank, Nat.cast_natAbs, Int.cast_abs, sq_abs]

/-- Radius in terms of an integer squared norm; no properness of a spatial trace is needed. -/
theorem norm_pos (s : ℕ) (t : V active) : ‖pos s t‖ = Real.sqrt (sqRank t.val.1) / s := by
  rw [pos, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), RankParallel.norm_toPlane,
    RankParallel.speed, cast_sqRank]
  ring

/-- An actual minimizing integer time; it is independent of the scale. -/
noncomputable def foot (i : Orbit e) : ℤ :=
  Function.argmin fun k : ℤ => sqRank (clock e i k).val.1

/-- The minimum scaled radius on an orbit, attained at `foot e i` by definition. -/
noncomputable def radius (s : ℕ) (i : Orbit e) : ℝ := ‖pos s (clock e i (foot e i))‖

/-- Every mark on the orbit is at least its foot radius from the origin. -/
theorem radius_le (s : ℕ) (i : Orbit e) (k : ℤ) : radius e s i ≤ ‖pos s (clock e i k)‖ := by
  simp only [radius, norm_pos]
  exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (Nat.cast_le.mpr
    (Function.argmin_le (fun n : ℤ => sqRank (clock e i n).val.1) k))) (Nat.cast_nonneg _)

/-- A nonempty family of orbits, even an infinite one, has a member of least foot radius. -/
theorem exists_min_radius (s : ℕ) (S : Set (Orbit e)) (hS : S.Nonempty) :
    ∃ i ∈ S, ∀ j ∈ S, radius e s i ≤ radius e s j := by
  let f (i : Orbit e) := sqRank (clock e i (foot e i)).val.1
  refine ⟨Function.argminOn f S hS, Function.argminOn_mem .., fun j hj => ?_⟩
  simp only [radius, norm_pos]
  exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (Nat.cast_le.mpr
    (Function.argminOn_le f S hj))) (Nat.cast_nonneg _)

/-- All three active slots over the Cartesian box of half-width `⌈s * R⌉₊`. -/
noncomputable def window (active : Cell → Prop) (s : ℕ) (R : ℝ) : Finset (V active) := by
  classical
  exact ((box ⌈(s : ℝ)*R⌉₊) ×ˢ (univ : Finset (Fin 3))).subtype fun u => active u.1

@[simp] theorem mem_window (s : ℕ) (R : ℝ) (t : V active) :
    t ∈ window active s R ↔ t.val.1 ∈ box ⌈(s : ℝ)*R⌉₊ := by
  classical simp only [window, mem_subtype, mem_product, mem_univ, and_true]

/-- The box covers every active token in the Euclidean ball, not just chosen clocks. -/
theorem mem_window_of_norm_le (s : ℕ) (hs : 1 ≤ s) {R : ℝ} {t : V active}
    (ht : ‖pos s t‖ ≤ R) : t ∈ window active s R := by
  rw [mem_window, mem_box]
  rw [norm_pos, cast_sqRank] at ht
  have hs' : 0 < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
  have h := ((div_le_iff₀ hs').mp ht).trans ((mul_comm R (s : ℝ)).le.trans (Nat.le_ceil _))
  have hx := abs_le.mp ((Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))).trans h)
  have hy := abs_le.mp ((Real.abs_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))).trans h)
  exact_mod_cast And.intro hx.1 (And.intro hx.2 hy)

/-- A `FootCharge` ball cover for the full orbit packing. -/
theorem coversBall (hf : NoCycles e) (s : ℕ) (hs : 1 ≤ s) (R : ℝ) :
    (paths e hf s hs).CoversBall (window active s R) R :=
  fun _ _ => mem_window_of_norm_le s hs

/-- Extend a token observable by zero at each slot of an inactive site. -/
noncomputable def extend0 {M : Type*} [Zero M] (f : V active → M) (p : Cell) (j : Fin 3) : M := by
  classical exact if h : active p then f ⟨(p,j),h⟩ else 0

/-- Exact conversion of a subtype sum to a sum of the zero extension over all sites and slots.
Applies equally to counts, outgoing costs, and costs restricted to any bad-origin predicate. -/
theorem sum_window {M : Type*} [AddCommMonoid M] (s : ℕ) (R : ℝ) (f : V active → M) :
    ∑ t ∈ window active s R, f t =
      ∑ p ∈ box ⌈(s : ℝ)*R⌉₊, ∑ j : Fin 3, extend0 f p j := by
  classical
  let T := (box ⌈(s : ℝ)*R⌉₊) ×ˢ (univ : Finset (Fin 3))
  let g (u : Cell × Fin 3) := extend0 f u.1 u.2
  calc
    _ = ∑ t ∈ T.subtype (fun u => active u.1), g t.val :=
      sum_congr rfl fun t _ => by simp [g, extend0, t.property]
    _ = ∑ u ∈ T with active u.1, g u := sum_subtype_eq_sum_filter _
    _ = ∑ u ∈ T, g u := sum_filter_of_ne fun u _ hu => by
      by_contra h; exact hu (by simp [g, extend0, h])
    _ = _ := sum_product _ _ g

/-- Use any site-slot majorant: it need only dominate `f` on active tokens and zero elsewhere. -/
theorem sum_window_le (s : ℕ) (R : ℝ) (f : V active → ℝ) (G : Cell → Fin 3 → ℝ)
    (ha : ∀ t, f t ≤ G t.val.1 t.val.2) (hn : ∀ p, ¬ active p → ∀ j, 0 ≤ G p j) :
    ∑ t ∈ window active s R, f t ≤ ∑ p ∈ box ⌈(s : ℝ)*R⌉₊, ∑ j : Fin 3, G p j := by
  rw [sum_window]
  apply sum_le_sum; intro p _; apply sum_le_sum; intro j _
  by_cases h : active p
  · simpa [extend0,h] using ha ⟨(p,j),h⟩
  · simpa [extend0,h] using hn p h j

/-- Count an arbitrary token mask by its zero-extended `0/1` observable. -/
theorem card_filter_window (s : ℕ) (R : ℝ) (P : V active → Prop) [DecidablePred P] :
    ((window active s R).filter P).card = ∑ p ∈ box ⌈(s : ℝ)*R⌉₊,
      ∑ j : Fin 3, extend0 (fun t => if P t then (1 : ℕ) else 0) p j := by
  rw [← sum_window, ← sum_filter]; simp

open scoped Classical in
/-- The window counts slots, so the number of active sites is multiplied by exactly three. -/
theorem card_window (active : Cell → Prop) (s : ℕ) (R : ℝ) :
    (window active s R).card = ((box ⌈(s : ℝ)*R⌉₊).filter active).card * 3 := by
  rw [card_eq_sum_ones, sum_window]
  calc
    _ = ∑ p ∈ box ⌈(s : ℝ)*R⌉₊, if active p then 3 else 0 := by
      apply sum_congr rfl; intro p _; by_cases h : active p <;> simp [extend0,h]
    _ = _ := by rw [← sum_filter]; simp

/-- All retained orbits hitting the closed ball, as an actual finite set of retained indices. -/
noncomputable def inBall (keep : Set (Orbit e)) (s : ℕ) (R : ℝ) : Finset keep := by
  classical
  exact (((window active s R).filter (fun t => ‖pos s t‖ ≤ R)).image (orbitOf e)).subtype (· ∈ keep)

@[simp] theorem mem_inBall (keep : Set (Orbit e)) (s : ℕ) (hs : 1 ≤ s) (R : ℝ) (i : keep) :
    i ∈ inBall e keep s R ↔ radius e s i.val ≤ R := by
  classical
  simp only [inBall, mem_subtype, mem_image, mem_filter]
  constructor
  · rintro ⟨t,⟨_,ht⟩,hit⟩
    obtain ⟨k,rfl⟩ := (exists_clock_iff e i.val t).2 hit
    exact (radius_le e s i.val k).trans ht
  · intro hi
    exact ⟨clock e i.val (foot e i.val), ⟨mem_window_of_norm_le s hs hi, hi⟩, orbitOf_clock ..⟩

/-- Each retained orbit of foot radius at most `R` charges `R` to outgoing jumps in the
`2R` window. In particular `I` can be the whole of `inBall e keep s R`. -/
theorem ball_growth (hf : NoCycles e) (s : ℕ) (hs : 1 ≤ s) (keep : Set (Orbit e))
    (I : Finset keep) (R : ℝ) (hI : ∀ i ∈ I, radius e s i.val ≤ R) :
    (I.card : ℝ) * R ≤ ∑ p ∈ box ⌈(s : ℝ)*(2*R)⌉₊,
      ∑ j : Fin 3, extend0 (fun t => (jump e t : ℝ)) p j := by
  rw [← sum_window]
  exact ((paths e hf s hs).restrict keep).ball_growth I (window active s (2*R))
    (fun i k => coversBall e hf s hs (2*R) i.val k) (fun i hi => ⟨foot e i.val, hI i hi⟩)

/-- Bad-foot shell charge for any retained family, charging only bad *origins* in the `4R`
window. No common bound on jump lengths and no regularity of the retained set is needed. -/
theorem bad_feet (hf : NoCycles e) (s : ℕ) (hs : 1 ≤ s) (keep : Set (Orbit e))
    {γ R : ℝ} (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) (I : Finset keep) (good : V active → Prop)
    [DecidablePred good] (shell : ∀ i ∈ I, R ≤ radius e s i.val ∧ radius e s i.val ≤ 2*R)
    (no_near : ∀ i ∈ I, ¬ ∃ k, ‖pos s (clock e i.val k)‖ ≤ (1+γ)*radius e s i.val ∧
      good (clock e i.val k)) :
    (I.card : ℝ) * (γ*R) ≤ ∑ p ∈ box ⌈(s : ℝ)*(4*R)⌉₊,
      ∑ j : Fin 3, extend0 (fun t => if good t then 0 else (jump e t : ℝ)) p j := by
  rw [← sum_window]
  exact ((paths e hf s hs).restrict keep).bad_feet hγ hγ' I (window active s (4*R))
    (fun i k => coversBall e hf s hs (4*R) i.val k) (fun i => radius e s i.val)
    (fun i => foot e i.val) good shell (fun _ _ => rfl) no_near

end OrbitWindow
end Erdos104
