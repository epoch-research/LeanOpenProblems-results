import Submission.Proof.TorusLines
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Ring

/-!
# The skew language of a torus guide

For arbitrary real frequencies, baselines, phases and cuts, varying a common
natural start and step produces only polynomially many length-`k` masks at
fixed torus dimension and cut count. Three-way comparisons include all lower
dimensional faces, so a readout may even color individual cut points specially.
-/

namespace Erdos138.Torus

open Finset

/-- Unwrapped integer levels `0,...,k` suffice. On a genuine table `row`, the
largest such level that the input is not strictly below is its floor. -/
private noncomputable def stripIndex {k : ℕ} (row : Fin (k+1) → Ordering) : Fin (k+1) :=
  univ.sup fun q ↦ if row q = .lt then 0 else q

private theorem stripIndex_val {k : ℕ} {z : ℝ} (h0 : 0 ≤ z) (h1 : z < (k:ℝ)+1) :
    (stripIndex (fun q : Fin (k+1) ↦ compare z (q.val:ℝ))).val = ⌊z⌋₊ := by
  let q : Fin (k+1) := ⟨⌊z⌋₊, (Nat.floor_lt h0).2 (by simpa using h1)⟩
  suffices stripIndex (fun p : Fin (k+1) ↦ compare z (p.val:ℝ)) = q by exact congrArg Fin.val this
  apply le_antisymm
  · apply Finset.sup_le
    intro p _
    split_ifs with hp
    · exact Fin.zero_le _
    · exact show p.val ≤ ⌊z⌋₊ from Nat.le_floor (compare_ge_iff_ge.mp hp)
  · apply Finset.le_sup_of_le (mem_univ q)
    rw [if_neg (compare_ge_iff_ge.mpr (Nat.floor_le h0))]

private theorem fract_reduce (a x y : ℝ) (j : ℕ) :
    Int.fract (a + x + (j:ℝ)*y) = Int.fract (Int.fract a + Int.fract x + (j:ℝ)*Int.fract y) := by
  have he : a+x+(j:ℝ)*y = Int.fract a + Int.fract x + (j:ℝ)*Int.fract y +
      ((⌊a⌋ + ⌊x⌋ + (j:ℤ)*⌊y⌋ : ℤ) : ℝ) := by
    unfold Int.fract
    push_cast
    ring
  rw [he, Int.fract_add_intCast]

private theorem compare_of_diff {a b c d : ℝ} (hd : a-b = c-d) : compare a b = compare c d := by
  have hlt : a < b ↔ c < d := by constructor <;> intro h <;> linarith only [hd, h]
  have heq : a = b ↔ c = d := by constructor <;> intro h <;> linarith only [hd, h]
  simp only [LinearOrder.compare_eq_compareOfLessAndEq, compareOfLessAndEq, hlt, heq]

/-- For each slot `j` and candidate floor `q`, include the integral level (`none`)
and every translated real cut (`some r`). -/
private abbrev Line (k t : ℕ) := Fin k × Fin (k+1) × Option (Fin t)

private noncomputable def extractCuts {k t : ℕ} (s : Line k t → Ordering) (j : Fin k) (r : Fin t) :
    Ordering := s (j, stripIndex (fun q ↦ s (j, q, none)), some r)

/-- One circle with entirely unrelated real phases in the different slots.
The two shifts range over *all reals*, not just a rotation orbit; even cuts
outside `[0,1)` are allowed. -/
theorem fractional_affine_library {k t : ℕ} (θ : Fin k → ℝ) (cut : Fin t → ℝ) :
    ∃ L : Finset (Fin k → Fin t → Ordering), L.card ≤ (2*k*(k+1)*(t+1)+1)^2 ∧
      ∀ x y : ℝ, (fun j r ↦ compare (Int.fract (θ j + x + (j.val:ℝ)*y)) (cut r)) ∈ L := by
  classical
  let offset (e : Option (Fin t)) : ℝ := e.elim 0 cut
  let a (p : Line k t) := (p.2.1.val:ℝ) + offset p.2.2 - Int.fract (θ p.1)
  let b (p : Line k t) := -(p.1.val:ℝ)
  obtain ⟨F, hF, hall⟩ := affine_comparison_library a b
  refine ⟨F.image extractCuts, card_image_le.trans (hF.trans_eq ?_), fun x y ↦ ?_⟩
  · simp [Line, Fintype.card_prod, mul_assoc]
  · let u := Int.fract x
    let v := Int.fract y
    let z (j : Fin k) := Int.fract (θ j) + u + (j.val:ℝ)*v
    let tab (p : Line k t) := compare u (a p + b p * v)
    have htab (j : Fin k) (q : Fin (k+1)) (e : Option (Fin t)) :
        tab (j, q, e) = compare (z j) ((q.val:ℝ) + offset e) := by
      apply compare_of_diff
      dsimp only [a, b, z]
      ring
    have h0 (j : Fin k) : 0 ≤ z j :=
      add_nonneg (add_nonneg (Int.fract_nonneg _) (Int.fract_nonneg _))
        (mul_nonneg (Nat.cast_nonneg _) (Int.fract_nonneg _))
    have h1 (j : Fin k) : z j < (k:ℝ)+1 := by
      have hj : (j.val:ℝ)+1 ≤ (k:ℝ) := by exact_mod_cast Nat.succ_le_of_lt j.isLt
      have hv := mul_le_mul_of_nonneg_left (Int.fract_lt_one y).le (Nat.cast_nonneg (α:=ℝ) j.val)
      dsimp only [z, u, v]
      linarith only [Int.fract_lt_one (θ j), Int.fract_lt_one x, hv, hj]
    refine mem_image.mpr ⟨tab, hall u v, ?_⟩
    funext j r
    have hn (q : Fin (k+1)) : tab (j, q, none) = compare (z j) (q.val:ℝ) := by
      simpa only [offset, Option.elim_none, add_zero] using htab j q none
    rw [extractCuts, funext hn, htab]
    change compare (z j) (((stripIndex _).val:ℝ) + cut r) = _
    rw [stripIndex_val (h0 j) (h1 j), natCast_floor_eq_intCast_floor (h0 j), fract_reduce (θ j) x y]
    apply compare_of_diff
    change z j - (↑⌊z j⌋ + cut r) = (z j - ↑⌊z j⌋) - cut r
    ring

/-- Independent shifts in each coordinate and even a slot-dependent readout are
allowed in this library. Dependencies among actual shifts can only shrink it. -/
theorem torus_readout_library {k m t : ℕ} (θ : Fin m → Fin k → ℝ) (cut : Fin m → Fin t → ℝ)
    (readout : Fin k → (Fin m → Fin t → Ordering) → Fin 2) :
    ∃ L : Finset (Fin k → Fin 2), L.card ≤ (2*k*(k+1)*(t+1)+1)^(2*m) ∧
      ∀ x y : Fin m → ℝ, (fun j ↦ readout j fun i r ↦
        compare (Int.fract (θ i j + x i + (j.val:ℝ)*y i)) (cut i r)) ∈ L := by
  classical
  choose B hB hmem using fun i : Fin m ↦ fractional_affine_library (θ i) (cut i)
  let rd (M : Fin m → Fin k → Fin t → Ordering) (j : Fin k) := readout j fun i ↦ M i j
  refine ⟨(Fintype.piFinset B).image rd, card_image_le.trans ?_, fun x y ↦ ?_⟩
  · rw [Fintype.card_piFinset, pow_mul]
    calc ∏ i, (B i).card ≤ ∏ _i : Fin m, (2*k*(k+1)*(t+1)+1)^2 :=
           prod_le_prod' fun i _ ↦ hB i
         _ = _ := by simp
  · exact mem_image.mpr ⟨_, Fintype.mem_piFinset.mpr (fun i ↦ hmem i (x i) (y i)), rfl⟩

/-- Definitionally the requested skew language, under a fresh name so that the
copied definition need not be imported and no declaration clashes with `Guide.Skew`. -/
noncomputable def skewMasks (h : ℕ → Fin 2) {k : ℕ} (w : Fin k → ℕ) : Finset (Fin k → Fin 2) := by
  classical exact univ.filter fun mask ↦ ∃ A D : ℕ, ∀ j, mask j = h (w j + A + j.val*D)

@[simp] theorem mem_skewMasks {h : ℕ → Fin 2} {k : ℕ} {w : Fin k → ℕ} {mask : Fin k → Fin 2} :
    mask ∈ skewMasks h w ↔ ∃ A D : ℕ, ∀ j, mask j = h (w j + A + j.val*D) := by
  classical simp [skewMasks]

/-- A binary guide that may make arbitrary use of the full comparisons of its
`m` fractional coordinates with `t` cuts per coordinate. -/
noncomputable def rotationGuide {m t : ℕ} (α φ : Fin m → ℝ) (cut : Fin m → Fin t → ℝ)
    (readout : (Fin m → Fin t → Ordering) → Fin 2) (n : ℕ) : Fin 2 :=
  readout fun i r ↦ compare (Int.fract (α i * (n:ℝ) + φ i)) (cut i r)

/-- Uniform skew-language bound for an arbitrary real torus guide, varying
both natural parameters without any upper limit. -/
theorem card_skewMasks_rotationGuide {k m t : ℕ} (α φ : Fin m → ℝ) (cut : Fin m → Fin t → ℝ)
    (readout : (Fin m → Fin t → Ordering) → Fin 2) (w : Fin k → ℕ) :
    (skewMasks (rotationGuide α φ cut readout) w).card ≤ (2*k*(k+1)*(t+1)+1)^(2*m) := by
  classical
  obtain ⟨L, hL, hmem⟩ := torus_readout_library
    (fun i (j : Fin k) ↦ α i * (w j:ℝ) + φ i) cut (fun _ ↦ readout)
  apply (card_le_card ?_).trans hL
  intro mask hm
  obtain ⟨A, D, hAD⟩ := mem_skewMasks.mp hm
  have harg (j : Fin k) (i : Fin m) : α i * (↑(w j + A + j.val*D):ℝ) + φ i =
      (α i * (w j:ℝ) + φ i) + α i * (A:ℝ) + (j.val:ℝ)*(α i * (D:ℝ)) := by push_cast; ring
  convert hmem (fun i ↦ α i * (A:ℝ)) (fun i ↦ α i * (D:ℝ)) using 1
  funext j
  simp only [hAD, rotationGuide, harg]

/-- The guide in the usual convention of testing strict inequalities only. -/
noncomputable def strictGuide {m t : ℕ} (α φ : Fin m → ℝ) (cut : Fin m → Fin t → ℝ)
    (readout : (Fin m → Fin t → Bool) → Fin 2) (n : ℕ) : Fin 2 :=
  readout fun i r ↦ decide (Int.fract (α i * (n:ℝ) + φ i) < cut i r)

/-- Strict Boolean cut tests are a special case; a point exactly on the cut
has strict-test bit `false`. -/
theorem card_skewMasks_strictGuide {k m t : ℕ} (α φ : Fin m → ℝ) (cut : Fin m → Fin t → ℝ)
    (readout : (Fin m → Fin t → Bool) → Fin 2) (w : Fin k → ℕ) :
    (skewMasks (strictGuide α φ cut readout) w).card ≤ (2*k*(k+1)*(t+1)+1)^(2*m) := by
  let rd (z : Fin m → Fin t → Ordering) := readout fun i r ↦ decide (z i r = .lt)
  have he : strictGuide α φ cut readout = rotationGuide α φ cut rd := by
    funext n
    simp only [strictGuide, rotationGuide, rd, compare_lt_iff_lt]
  rw [he]
  exact card_skewMasks_rotationGuide ..

/-- A separated constant and degree form for the quantitative bound. -/
theorem torus_bound_le_polynomial (k m t : ℕ) :
    (2*k*(k+1)*(t+1)+1)^(2*m) ≤ (2*t+3)^(2*m) * (k+1)^(4*m) := by
  have hb : 2*k*(k+1)*(t+1)+1 ≤ (2*t+3)*(k+1)^2 := by ring_nf; omega
  calc _ ≤ ((2*t+3)*(k+1)^2)^(2*m) := Nat.pow_le_pow_left hb _
       _ = _ := by rw [mul_pow, ← pow_mul, show 2*(2*m) = 4*m by omega]

/-- Polynomial of degree `4*m` in the row length, uniformly in the actual
parameters of the guide. -/
theorem card_skewMasks_rotationGuide_polynomial {k m t : ℕ} (α φ : Fin m → ℝ)
    (cut : Fin m → Fin t → ℝ) (readout : (Fin m → Fin t → Ordering) → Fin 2) (w : Fin k → ℕ) :
    (skewMasks (rotationGuide α φ cut readout) w).card ≤ (2*t+3)^(2*m) * (k+1)^(4*m) :=
  (card_skewMasks_rotationGuide α φ cut readout w).trans (torus_bound_le_polynomial k m t)

end Erdos138.Torus
