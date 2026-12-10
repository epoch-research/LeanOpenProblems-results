import Submission.FlagComplexHigh
import Submission.FlagComplexLow

/-! # Two all-host moment bounds from a diffuse-complex embedding hypothesis

`moments_le_at_width` is integral and makes no asymptotic assumptions.
`eventually_moments_of_embedding` specializes to the exponents of the guarded flag
graph. The numerical cutoff on the host order and the multiplicative constant are
uniform over *all* host graphs. In particular the bounds can be recomputed on
subgraphs even though being a low/low square is not monotone.
-/

namespace FlagComplex
open Finset Filter SimpleGraph
open scoped Classical

universe u
variable {V : Type u} [Fintype V]

omit [Fintype V] in
theorem diffuse_mono {G : SimpleGraph V} {C : FlagWalk.Complex G} {p q : ℝ}
    (h : C.diffuse p) (hp : p ≤ q) : C.diffuse q := fun x z => (h x z).trans hp

/-- The two pruning bounds at one reciprocal width, using `2*t` partners and
other supporters in the high branch and `2*L*t` squares per flag in the low branch. -/
theorem moments_le_at_width (G : SimpleGraph V) (L t : ℕ) (ht : 0 < t) (hL : 4*t ≤ L)
    (hno : ¬ ∃ C : FlagWalk.Complex G, C.diffuse (1 / (t : ℝ))) :
    heavySum G L ≤ 8 * mass G * t ∧ lowSquares G L ≤ 8 * mass G * L * t := by
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have hL0 : 0 < L := by omega
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL0
  constructor
  · have h := heavySum_le_of_no_complex G L (2*t) (2*t) (by omega) (by omega) (by omega) ?_
    · simpa only [show 4 * mass G * (2*t) = 8 * mass G * t by ring] using h
    · rintro ⟨C,hC⟩
      refine hno ⟨C, diffuse_mono hC ?_⟩
      push_cast; field_simp; linarith
  · have h := lowSquares_le_of_no_complex G L (2*L*t) (by positivity) ?_
    · simpa only [show 4 * mass G * (2*L*t) = 8 * mass G * L * t by ring] using h
    · rintro ⟨C,hC⟩
      refine hno ⟨C, diffuse_mono hC ?_⟩
      push_cast; field_simp; norm_num

/-- Codegree cutoff used by the inverse estimates. -/
noncomputable def cutoff (n : ℕ) := ⌈(n : ℝ) ^ (1/16 : ℝ)⌉₊

/-- Anti-concentration required of the flag complex. -/
noncomputable def width (n : ℕ) : ℝ := (n : ℝ) ^ (-(1/3000 : ℝ))

/-- Both ordered counts, with a common constant measured per *directed* mass. -/
def Counts (n : ℕ) (G : SimpleGraph V) (c : ℝ) : Prop :=
  (heavySum G (cutoff n) : ℝ) ≤ c * (mass G : ℝ) * (n : ℝ) ^ (1/1000 : ℝ) ∧
  (lowSquares G (cutoff n) : ℝ) ≤ c * (mass G : ℝ) * (n : ℝ) ^ (1/4 : ℝ)

/-- Change from directed mass to the ordinary edge count (factor two). -/
theorem Counts.edges {n : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj] {c : ℝ} (h : Counts n G c) :
    (heavySum G (cutoff n) : ℝ) ≤ (2*c) * (G.edgeFinset.card : ℝ) * (n : ℝ) ^ (1/1000 : ℝ) ∧
    (lowSquares G (cutoff n) : ℝ) ≤ (2*c) * (G.edgeFinset.card : ℝ) * (n : ℝ) ^ (1/4 : ℝ) := by
  have he : (mass G : ℝ) = 2 * (G.edgeFinset.card : ℝ) := by exact_mod_cast mass_eq_twice_edges G
  unfold Counts at h
  rw [he] at h
  simpa only [show c * (2 * (G.edgeFinset.card : ℝ)) = (2*c) * (G.edgeFinset.card : ℝ) by ring] using h

private theorem ceil_control {x : ℝ} (hx : 1 ≤ x) : x ≤ (⌈x⌉₊ : ℝ) ∧ (⌈x⌉₊ : ℝ) ≤ 2*x := by
  exact ⟨Nat.le_ceil _, (Nat.ceil_lt_add_one (by linarith : 0 ≤ x)).le.trans (by linarith)⟩

/-- Uniform in the host (even its type): only the scalar `n` has to be large.
One may of course take `n = Fintype.card V`. No density hypotheses. -/
theorem eventually_moments_of_no_diffuse : ∀ᶠ n : ℕ in atTop, ∀ {W : Type u} [Fintype W]
    (G : SimpleGraph W), (¬ ∃ C : FlagWalk.Complex G, C.diffuse (width n)) → Counts n G 32 := by
  let δ : ℝ := 1/3000
  let β : ℝ := 1/16
  have grow : ∀ᶠ n : ℕ in atTop, 8 ≤ (n : ℝ) ^ (β-δ) :=
    ((tendsto_rpow_atTop (show 0 < β-δ by norm_num [β,δ])).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 8
  filter_upwards [eventually_ge_atTop (1 : ℕ),grow] with n hn hg
  intro W _ G hno
  let N : ℝ := n
  have hN : 1 ≤ N := by dsimp [N]; exact_mod_cast hn
  have hN0 : 0 < N := by linarith
  let t := ⌈N ^ δ⌉₊
  let L := cutoff n
  have hp1 : 1 ≤ N^δ := Real.one_le_rpow hN (by norm_num [δ])
  have hq1 : 1 ≤ N^β := Real.one_le_rpow hN (by norm_num [β])
  obtain ⟨htl,htu⟩ : N^δ ≤ (t:ℝ) ∧ (t:ℝ) ≤ 2*N^δ := ceil_control hp1
  obtain ⟨hLl,hLu⟩ : N^β ≤ (L:ℝ) ∧ (L:ℝ) ≤ 2*N^β := ceil_control hq1
  have ht : 0 < t := by exact_mod_cast (show (0:ℝ) < t by linarith)
  have hs : 4*t ≤ L := by
    have h' : 4*(t:ℝ) ≤ (L:ℝ) := calc
      _ ≤ 8 * N^δ := by linarith
      _ ≤ N^(β-δ) * N^δ := mul_le_mul_of_nonneg_right hg (by positivity)
      _ = N^β := by rw [← Real.rpow_add hN0, sub_add_cancel]
      _ ≤ _ := hLl
    exact_mod_cast h'
  have p_le : 1/(t:ℝ) ≤ width n := by
    change 1/(t:ℝ) ≤ N^(-δ)
    rw [Real.rpow_neg hN0.le, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) htl
  obtain ⟨h1,h2⟩ := moments_le_at_width G L t ht hs fun ⟨C,hC⟩ => hno ⟨C,diffuse_mono hC p_le⟩
  have hδ : N^δ ≤ N^(1/1000 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN (by norm_num [δ])
  have hβδ : N^β * N^δ ≤ N^(1/4 : ℝ) := by
    rw [← Real.rpow_add hN0]; exact Real.rpow_le_rpow_of_exponent_le hN (by norm_num [β,δ])
  constructor
  · calc
      (heavySum G L : ℝ) ≤ 8 * (mass G : ℝ) * (t : ℝ) := by exact_mod_cast h1
      _ ≤ 8 * (mass G : ℝ) * (2 * N^δ) := by gcongr
      _ ≤ 32 * (mass G : ℝ) * N^(1/1000 : ℝ) := by
        calc
          _ = 16 * (mass G : ℝ) * N^δ := by ring
          _ ≤ _ := by gcongr; norm_num
  · calc
      (lowSquares G L : ℝ) ≤ 8 * (mass G : ℝ) * (L : ℝ) * (t : ℝ) := by exact_mod_cast h2
      _ ≤ 8 * (mass G : ℝ) * (2*N^β) * (2*N^δ) := by gcongr
      _ = 32 * (mass G : ℝ) * (N^β * N^δ) := by ring
      _ ≤ 32 * (mass G : ℝ) * N^(1/4 : ℝ) := by gcongr

/-- For every large order, every free host satisfies both polynomial moment
bounds if each sufficiently diffuse complex there gives a copy of the forbidden graph.
The same statement applies to every spanning subgraph by choosing it as the host. -/
theorem eventually_moments_of_embedding {P : Type*} (H : SimpleGraph P) :
    ∀ᶠ n : ℕ in atTop, ∀ {W : Type u} [Fintype W] (G : SimpleGraph W),
      (∀ C : FlagWalk.Complex G, C.diffuse (width n) → H ⊑ G) → H.Free G → Counts n G 32 := by
  filter_upwards [eventually_moments_of_no_diffuse.{u}] with n hn
  intro W _ G he hf
  exact hn G fun ⟨C,hC⟩ => hf (he C hC)

/-- All-host sequence formulation for the actual guarded graph (no connectedness,
minimum degree, density, or extra hereditary assumption). -/
theorem eventually_counts_H (k : ℕ) (W : ℕ → Type u) [∀ n, Fintype (W n)]
    (he : ∀ᶠ n : ℕ in atTop, ∀ (G : SimpleGraph (W n)) (C : FlagWalk.Complex G),
      C.diffuse (width n) → FlagGraph713.H k ⊑ G) :
    ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (W n), (FlagGraph713.H k).Free G → Counts n G 32 := by
  filter_upwards [eventually_moments_of_embedding (FlagGraph713.H k),he] with n hn hn'
  intro G hf; exact hn G (hn' G) hf

/-- Hereditary all-host version. The embedding hypothesis need only hold at the
same host order. No count is bounded by comparing its value in different graphs. -/
theorem eventually_hereditary_counts_H (k : ℕ)
    (he : ∀ᶠ n : ℕ in atTop, ∀ {W : Type u} [Fintype W], Fintype.card W = n →
      ∀ (G : SimpleGraph W) (C : FlagWalk.Complex G), C.diffuse (width n) → FlagGraph713.H k ⊑ G) :
    ∀ᶠ n : ℕ in atTop, ∀ {W : Type u} [Fintype W], Fintype.card W = n →
      ∀ (G : SimpleGraph W), (FlagGraph713.H k).Free G → ∀ B ≤ G, Counts n B 32 := by
  filter_upwards [eventually_moments_of_embedding (FlagGraph713.H k),he] with n hn hn'
  intro W _ hcard G hf B hBG
  exact hn B (hn' hcard B) fun hc => hf (hc.trans_le hBG)

end FlagComplex
