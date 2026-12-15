import Submission.Macro
import Submission.Micro
import Submission.Perturb
import Submission.Scales
import Submission.Separation

/-!
# Two-colorings without monochromatic progressions

The main result here is `E138.coloring`. For every positive integer `A`, and all large
`k`, it gives a two-coloring of `[1, 2^(A*k)]` in which every `k`-term arithmetic
progression has both colors.

## Construction

First take `k = K*n` and `N = b^D`, with `M = 2^n`, `b = M^p`, and `p*D = 2*A*K`.
The only parameter going to infinity is `n`. Send an integer `a` to the point with
coordinates `a/b, a/b², ..., a/b^D` modulo one. Two distinct integers in `[1,N]` have
standard representatives separated by at least `1/b` in some coordinate.

* Coarse coloring (`Grid`, `Balance`, `Macro`). Divide the torus into boxes of side `1/M`.
  For a step `y`, consider the first positive `q` with `q*y` within `1/M` of an integer
  in every coordinate, stopping at `k` if necessary. Every block of `q` consecutive terms
  visits distinct boxes. For `q < k` only polynomially many such blocks pass through a
  given box, with a bound independent of `M`. For `q = k` we can afford another factor
  `M^(2*D)`. Counting extensions of partial colorings allows us to balance all these blocks
  for `q` above a constant `B` depending on `D`. Thus either each color occurs at least
  `k/32` times, or the step has a near period at most `B`.

* Fine labels (`Torus`, `Curvature`, `Separation`). Attach to the box of `x` the three
  rounded coordinates of `b³ * torusMap d (2π L x)`, with `L = B!`. No three terms of
  any progression in the interval have labels within eight units of a common label.
  Indeed, they would be in one box, so the integer linear relation on the torus lifts
  to an exact collinearity relation: `k < M`. The curvature inequality would force two
  inputs to be within `O(b^(-3/2))`, contradicting the separation above.

* Short near periods (`Approx`, `Micro`). Multiplying by `L` eliminates the rational
  part of the step. On the resulting short segment we can approximate each of the three
  coordinates by a polynomial of degree less than `4*p`. After rounding coefficients,
  the fine labels err by at most two units. Combining with the exact sequence of boxes,
  we need at most `M^(3*(D+1)+100*p²)` codes. The three-dimensional output of the map
  is important: the `p²` term does not carry a factor of `D`.

* Recoloring (`Sparse`, `Perturb`, `Scales`). Independently at each label, force red or
  blue with probability `1/T` each, otherwise retaining the coarse color. For a balanced
  progression we have at least `k/64` distinct labels of each color to protect us from
  losing that color. For each code used by a progression we have at least `k/2` disjoint
  neighborhoods of size at most `5³`, by the separation property. Forcing a whole such
  neighborhood to one color ensures that color occurs in **every** progression covered by
  this code. The union bound therefore pays for `N²` progressions in the first case, but
  only for the codes in the second. We choose `T` in terms of `A` first, then `K/D` large
  in terms of `T`, with `D = p²`, to make both bounds small.

Finally, use the construction at the previous multiple of `K` to handle arbitrary large
lengths, giving up a factor of two in the exponent.
-/

namespace E138
open Filter Finset

/-- A coloring of the naturals that displays both colors on every length-`k` progression
in `[1,N]` with positive common difference. -/
def Avoids (k N : ℕ) (f : ℕ → Fin 2) : Prop :=
  ∀ a h : ℕ, 0 < a → 0 < h → (∀ i : Fin k, a + i.val*h ≤ N) →
    ∀ c : Fin 2, ∃ i : Fin k, f (a + i.val*h) = c

lemma Avoids.mono {k K N m : ℕ} {f : ℕ → Fin 2} (hf : Avoids k N f) (hk : k ≤ K) (hm : m ≤ N) :
    Avoids K m f := by
  intro a h ha hh hma c
  obtain ⟨i, hi⟩ := hf a h ha hh (fun i => (hma (i.castLE hk)).trans hm) c
  exact ⟨i.castLE hk, hi⟩

namespace Coloring

variable {D M b L k T : ℕ}

/-- The set of paths we want to color at the chosen scale. -/
noncomputable def paths (M b L k : ℕ) (d : Fin D → ℝ) : Finset (Fin k → Label D) := by
  classical
  let I := Icc 1 (b^D)
  exact ((I ×ˢ I).filter fun p => ∀ i : Fin k, p.1 + i.val*p.2 ≤ b^D).image fun p =>
    labels M b L k d (embed D b p.1) (embed D b p.2)

lemma card_paths (M b L k : ℕ) (d : Fin D → ℝ) : #(paths M b L k d) ≤ (b^D)^2 := by
  classical
  unfold paths
  apply card_image_le.trans
  apply (card_filter_le ..).trans
  rw [card_product, Nat.card_Icc, sq]
  simp

lemma mem_paths (hk : 2 ≤ k) {P : Fin k → Label D} {d : Fin D → ℝ} :
    P ∈ paths M b L k d ↔ ∃ a h : ℕ, 0 < a ∧ 0 < h ∧
      (∀ i : Fin k, a + i.val*h ≤ b^D) ∧ P = labels M b L k d (embed D b a) (embed D b h) := by
  classical
  simp only [paths, mem_image, mem_filter, mem_product, mem_Icc]
  constructor
  · rintro ⟨⟨a,h⟩, ⟨⟨⟨ha,_⟩,hh,_⟩,hp⟩,he⟩
    exact ⟨a,h,ha,hh,hp,he.symm⟩
  · rintro ⟨a,h,ha,hh,hp,rfl⟩
    have hs : a + h ≤ b^D := by simpa using hp ⟨1,hk⟩
    exact ⟨(a,h), ⟨⟨⟨ha, Nat.le_of_add_right_le hs⟩, hh, Nat.le_of_add_left_le hs⟩, hp⟩, rfl⟩

/-- Combine the two scales at a single length. -/
lemma combine {C : ℝ} {d : Fin D → ℝ} (hc : Curved d C)
    (hL : 0 < L) (hb : 0 < b) (hCb : 17 * C < (b : ℝ)) (hM : phase L ≤ M)
    (hk : k < M) (hk' : 2 ≤ k) (hT : 2 ≤ T)
    (base : (Fin D → ℤ) → Fin 2) (codes : Finset (Fin k → Label D))
    (hcase : ∀ x y : Fin D → ℝ,
      (∀ c : Fin 2, k ≤ 32 * #{i | base (gridPath M k x y i) = c}) ∨
        ∃ u ∈ codes, ∀ i, Close 2 (labels M b L k d x y i) (u i))
    (hbound : 2 * (#(paths M b L k d) : ℝ) * ((T : ℝ)⁻¹)^(k/64) +
      2 * (#codes : ℝ) * (1 - ((T : ℝ)⁻¹)^125)^(k/2) < 1) :
    ∃ f, Avoids k (b^D) f := by
  have hP : ∀ P ∈ paths M b L k d, Spread P := by
    intro P hP
    obtain ⟨a,h,ha,hh,hm,rfl⟩ := (mem_paths hk').mp hP
    exact spread_embed hc hL hb hCb hM hk ha hh hm
  obtain ⟨color, hcolor⟩ := recolor_paths hT (fun v => base v.1)
    (paths M b L k d) codes hP (by
      intro P hP
      obtain ⟨a,h,_,_,_,rfl⟩ := (mem_paths hk').mp hP
      exact hcase (embed D b a) (embed D b h)) hbound
  refine ⟨fun a => color (label M b L d (embed D b a)), ?_⟩
  intro a h ha hh hm c
  have hP' : labels M b L k d (embed D b a) (embed D b h) ∈ paths M b L k d :=
    (mem_paths hk').mpr ⟨a,h,ha,hh,hm,rfl⟩
  obtain ⟨i, hi⟩ := hcolor _ hP' c
  refine ⟨i, ?_⟩
  dsimp only
  rw [embed_add_mul]
  exact hi

/-- First we construct colorings at all sufficiently large multiples of a fixed `K`.
The factor `2` in the exponent leaves room for interpolation. -/
lemma multiples {A : ℕ} (hA : 0 < A) :
    ∃ K : ℕ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∃ f, Avoids (K*n) (2^(2*A*(K*n))) f := by
  obtain ⟨D,p,K,T,hp,hK,hT,hscale,hprob⟩ := choose_scales hA
  obtain ⟨d,C,_,hc⟩ := exists_curved D
  obtain ⟨B,hB,hcolor⟩ := macro_coloring D
  have hK' : 0 < K := by omega
  let L := B.factorial
  have hL : 0 < L := Nat.factorial_pos _
  refine ⟨K, hK', ?_⟩
  filter_upwards [hcolor K hK, micro_cover hK' hp hB d, eventually_ge_atTop 2,
    Micro.eventually_grid K 1, Micro.eventually_bound K 0 0 (phase L),
    Micro.eventually_bound K 0 0 (17*C+1)] with n hbase hcodes hn hgrid hphase hCb
  obtain ⟨base,hbase⟩ := hbase
  obtain ⟨codes,hcard,hcov⟩ := hcodes
  let M : ℕ := 2^n
  let b := M^p
  have hM : phase L ≤ M := by simpa only [zero_mul, zero_add] using hphase
  have hb : 0 < b := by unfold b M; positivity
  have hbig : 17 * C < (b : ℝ) := by
    rw [zero_mul, zero_add] at hCb
    have : (M : ℝ) ≤ b := by exact_mod_cast Nat.le_self_pow hp.ne' M
    exact (lt_add_one _).trans_le (hCb.trans this)
  have hk : K*n < M := by rw [pow_one] at hgrid; exact hgrid
  have hk' : 2 ≤ K*n := hn.trans (Nat.le_mul_of_pos_left _ hK')
  have hN : 2^(2*A*(K*n)) = b^D := by
    unfold b M
    rw [← pow_mul, ← pow_mul]
    congr 1
    rw [← Nat.mul_assoc, ← hscale]
    ring
  rw [hN]
  exact combine hc hL hb hbig hM hk hk' hT base codes
    (fun x y => (hbase x y).imp_right (hcov x y))
    (hprob n (by omega) _ _ (card_paths M b L (K*n) d) hcard)

end Coloring

/-- Every prescribed exponential growth rate is attainable, for every sufficiently
large progression length. -/
theorem coloring {A : ℕ} (hA : 0 < A) :
    ∀ᶠ k : ℕ in atTop, ∃ f, Avoids k (2^(A*k)) f := by
  obtain ⟨K, hK, h⟩ := Coloring.multiples hA
  have hlim : Tendsto (fun k : ℕ => k / K) atTop atTop :=
    tendsto_atTop.2 fun n => (eventually_ge_atTop (n*K)).mono fun _ hk =>
      (Nat.le_div_iff_mul_le hK).mpr hk
  filter_upwards [hlim.eventually h, eventually_ge_atTop K] with k hk hk'
  obtain ⟨f, hf⟩ := hk
  refine ⟨f, hf.mono (Nat.mul_div_le _ _) (Nat.pow_le_pow_right (by decide) ?_)⟩
  have hk'' : k ≤ 2*(K*(k/K)) := calc
    _ ≤ K*(k/K + 1) := (Nat.lt_mul_div_succ k hK).le
    _ ≤ _ := by
      rw [Nat.mul_add, mul_one, two_mul]
      exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (Nat.div_pos hk' hK)) _
  exact (Nat.mul_le_mul_left A hk'').trans_eq (by ring)

end E138
