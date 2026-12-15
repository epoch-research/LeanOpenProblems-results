import Submission.CompleteBipartiteStar
import Submission.LowerDensityCanonical

/-!
# An infinite family of single-graph cases of Erdős 571

For each `k ≥ 2` a single fixed complete bipartite graph `K_{k,p}` has
extremal number `Θ(n^(2-1/k))`; indeed the result holds for every sufficiently
large `p`.  The lower bound is the general rooted-power construction applied
to the star with its `k` leaves rooted, and the upper bound is the general
ordered-tuple Kővári–Sós–Turán count.  The final witness is on `Fin (k+p)`.
No statement here relies on the problem's conjectural specification.
-/

open Finset Filter Asymptotics SimpleGraph
open E571CompleteBipartiteUpper E571CompleteBipartiteStar

namespace E571CompleteBipartite

/-- A complete bipartite graph on the single vertex label type `Fin (k+p)`. -/
noncomputable def KFin (k p : ℕ) : SimpleGraph (Fin (k+p)) :=
  (K k p).map (finSumFinEquiv : Fin k ⊕ Fin p ≃ Fin (k+p)).toEmbedding

/-- The map is an isomorphism, not merely a graph homomorphism. -/
noncomputable def finIso (k p : ℕ) : K k p ≃g KFin k p :=
  SimpleGraph.Iso.map (finSumFinEquiv : Fin k ⊕ Fin p ≃ Fin (k+p)) (K k p)

/-- The displayed `Fin`-labelled graph is the disjoint rooted star power. -/
noncomputable def powerFinIso (k p : ℕ) :
    E571RootedPower.graph (Star k) (nonroots k) p ≃g KFin k p :=
  (powerIso k p).trans (finIso k p)

/-- The finite witness is bipartite for all `k` and `p`. -/
theorem KFin_bipartite (k p : ℕ) : (KFin k p).IsBipartite := by
  apply (SimpleGraph.colorable_congr (finIso k p)).mp
  change (completeBipartiteGraph (Fin k) (Fin p)).Colorable 2
  simpa using (SimpleGraph.CompleteBipartiteGraph.bicoloring (Fin k) (Fin p)).colorable

/-- Relabelling does not change the single-graph extremal number. -/
theorem extremalNumber_KFin (k p n : ℕ) :
    SimpleGraph.extremalNumber n (KFin k p) = SimpleGraph.extremalNumber n (K k p) :=
  (SimpleGraph.extremalNumber_congr_right (finIso k p)).symm

/-- The lower-bound constant from the rooted-power construction. -/
def lowerConstant (k : ℕ) : ℕ := 2^k * (2^(k+1))^(2*k-1)

@[simp] theorem lowerConstant_pos (k : ℕ) : 0 < lowerConstant k := by
  unfold lowerConstant
  positivity

/-- Once the construction supplies one forbidden star power, the same
integral lower bound works for every larger second bipartition class. -/
theorem integral_lower_all_large_p (k : ℕ) (hk : 2 ≤ k) :
    ∃ P N : ℕ, 0 < P ∧ ∀ p ≥ P, ∀ n ≥ N,
      n^(2*k-1) ≤ lowerConstant k * (SimpleGraph.extremalNumber n (KFin k p))^k := by
  obtain ⟨P, N, hP, hN⟩ := rooted_star_integral_lower k hk
  refine ⟨P, N, hP, ?_⟩
  intro p hp n hn
  have hmono : SimpleGraph.extremalNumber n (K k P) ≤ SimpleGraph.extremalNumber n (K k p) :=
    (contained_right k P p hp).extremalNumber_le
  rw [extremalNumber_KFin]
  exact (hN n hn).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hmono k))

/-- For every `k ≥ 2`, all sufficiently large *fixed* `p` give a matching
single-forbidden-graph extremal order. -/
theorem theta_all_large_p (k : ℕ) (hk : 2 ≤ k) :
    ∃ P : ℕ, 0 < P ∧ ∀ p ≥ P,
      Asymptotics.IsTheta atTop
        (fun n : ℕ => (SimpleGraph.extremalNumber n (KFin k p) : ℝ))
        (fun n : ℕ => (n : ℝ)^(2 - 1/(k : ℝ))) := by
  obtain ⟨P, N, hP, hN⟩ := integral_lower_all_large_p k hk
  refine ⟨P, hP, ?_⟩
  intro p hp
  constructor
  · simpa only [extremalNumber_KFin] using
      extremalNumber_isBigO k p (show 1 ≤ k by omega)
  · apply Asymptotics.IsBigO.of_bound (lowerConstant k)
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    have hreal := E571LowerDensity.rpow_le_of_integral_power_bound n
      (SimpleGraph.extremalNumber n (KFin k p)) k (2*k-1) (lowerConstant k)
      (by omega) (lowerConstant_pos k) (hN p hp n hn)
    rw [integral_exponent k (by omega)] at hreal
    have hn0 : (0 : ℝ) ≤ (n : ℝ)^(2 - 1/(k : ℝ)) :=
      Real.rpow_nonneg (Nat.cast_nonneg _) _
    have he0 : (0 : ℝ) ≤ (SimpleGraph.extremalNumber n (KFin k p) : ℝ) := Nat.cast_nonneg _
    simpa only [Real.norm_eq_abs, abs_of_nonneg hn0, abs_of_nonneg he0] using hreal

/-- The exponent written in the rational form used in Erdős 571. -/
def exponent (k : ℕ) : ℚ := 2 - 1/(k : ℚ)

@[simp] theorem exponent_cast (k : ℕ) : (exponent k : ℝ) = 2 - 1/(k : ℝ) := by
  simp [exponent]

/-- The exponents for `k ≥ 2` all lie in the range from the specification. -/
theorem exponent_bounds (k : ℕ) (hk : 2 ≤ k) : 1 < exponent k ∧ exponent k < 2 := by
  have hkR : (1 : ℚ) < (k : ℚ) := by exact_mod_cast (show 1 < k by omega)
  have hkpos : (0 : ℚ) < (k : ℚ) := by linarith
  have hfracpos : (0 : ℚ) < 1/(k : ℚ) := one_div_pos.mpr hkpos
  have hfraclt : (1 : ℚ)/(k : ℚ) < 1 := (div_lt_one₀ hkpos).mpr hkR
  constructor <;> simp only [exponent] <;> linarith

/-- The exponents increase strictly with the number of leaves. -/
theorem exponent_lt {k l : ℕ} (hk : 0 < k) (hkl : k < l) : exponent k < exponent l := by
  have hkQ : (0 : ℚ) < (k : ℚ) := by exact_mod_cast hk
  have hklQ : (k : ℚ) < (l : ℚ) := by exact_mod_cast hkl
  have hrecip := one_div_lt_one_div_of_lt hkQ hklQ
  dsimp [exponent]
  linarith

/-- The resulting rational exponents are genuinely infinitely many distinct
values, not merely an infinite parametrization of a finite set. -/
theorem infinite_exponents : (Set.range fun n : ℕ => exponent (n+2)).Infinite := by
  apply Set.infinite_range_of_injective
  apply StrictMono.injective
  intro i j hij
  exact exponent_lt (by omega) (by omega)

/-- Each sufficiently large second side gives the rational-exponent theorem,
with an explicit `Fin (k+p)` graph isomorphic to the star power. -/
theorem rational_theta_all_large_p (k : ℕ) (hk : 2 ≤ k) :
    ∃ P : ℕ, 0 < P ∧ ∀ p ≥ P,
      (KFin k p).IsBipartite ∧
      Nonempty (E571RootedPower.graph (Star k) (nonroots k) p ≃g KFin k p) ∧
      Asymptotics.IsTheta atTop
        (fun n : ℕ => (SimpleGraph.extremalNumber n (KFin k p) : ℝ))
        (fun n : ℕ => (n : ℝ)^(exponent k : ℝ)) := by
  obtain ⟨P, hP, htheta⟩ := theta_all_large_p k hk
  refine ⟨P, hP, ?_⟩
  intro p hp
  exact ⟨KFin_bipartite k p, ⟨powerFinIso k p⟩, by simpa using htheta p hp⟩

/-- For every sufficiently large fixed `p`, the complete bipartite graph
itself supplies a `Fin`-labelled, bipartite single-graph witness. -/
theorem fin_labeled_cases_all_large_p (k : ℕ) (hk : 2 ≤ k) :
    ∃ P : ℕ, 0 < P ∧ ∀ p ≥ P,
      ∃ G : SimpleGraph (Fin (k+p)),
        Nonempty (completeBipartiteGraph (Fin k) (Fin p) ≃g G) ∧
        Nonempty (E571RootedPower.graph (Star k) (nonroots k) p ≃g G) ∧
        G.IsBipartite ∧
        Asymptotics.IsTheta atTop
          (fun n : ℕ => (SimpleGraph.extremalNumber n G : ℝ))
          (fun n : ℕ => (n : ℝ)^((2 - 1/(k : ℚ) : ℚ) : ℝ)) := by
  obtain ⟨P, hP, htheta⟩ := rational_theta_all_large_p k hk
  refine ⟨P, hP, ?_⟩
  intro p hp
  obtain ⟨hbip, hpower, htheta'⟩ := htheta p hp
  exact ⟨KFin k p, ⟨finIso k p⟩, hpower, hbip, htheta'⟩

/-- A completely explicit form of the single-graph witness: the graph is
on `Fin (k+p)`, is isomorphic both to `K_{k,p}` and to the rooted star
power, and the chosen second part has at least `k` vertices. -/
theorem explicit_single_graph (k : ℕ) (hk : 2 ≤ k) :
    ∃ (p q : ℕ) (G : SimpleGraph (Fin q)),
      0 < p ∧ k ≤ p ∧ q = k+p ∧
      Nonempty (completeBipartiteGraph (Fin k) (Fin p) ≃g G) ∧
      Nonempty (E571RootedPower.graph (Star k) (nonroots k) p ≃g G) ∧
      G.IsBipartite ∧
      Asymptotics.IsTheta atTop
        (fun n : ℕ => (SimpleGraph.extremalNumber n G : ℝ))
        (fun n : ℕ => (n : ℝ)^((2 - 1/(k : ℚ) : ℚ) : ℝ)) := by
  obtain ⟨P, hP, htheta⟩ := rational_theta_all_large_p k hk
  let p := max P k
  have hp : P ≤ p := le_max_left _ _
  obtain ⟨hbip, hpower, htheta'⟩ := htheta p hp
  refine ⟨p, k+p, KFin k p, by omega, le_max_right _ _, rfl, ⟨finIso k p⟩,
    hpower, hbip, ?_⟩
  exact htheta'

/-- The exact existential clause of Erdős 571 for every exponent `2-1/k`,
with a witness on an actual `Fin` type. -/
theorem erdos571_exponent (k : ℕ) (hk : 2 ≤ k) :
    ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
      Asymptotics.IsTheta atTop
        (fun n : ℕ => (SimpleGraph.extremalNumber n G : ℝ))
        (fun n : ℕ => (n : ℝ)^((2 - 1/(k : ℚ) : ℚ) : ℝ)) := by
  obtain ⟨P, _, hP⟩ := rational_theta_all_large_p k hk
  obtain ⟨hbip, _, htheta⟩ := hP P (le_refl _)
  exact ⟨k+P, KFin k P, hbip, htheta⟩

/-- The same exact existential statement with an integer `k`; the actual
part size is its natural-number value. -/
theorem erdos571_exponent_integer (k : ℤ) (hk : 2 ≤ k) :
    ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
      Asymptotics.IsTheta atTop
        (fun n : ℕ => (SimpleGraph.extremalNumber n G : ℝ))
        (fun n : ℕ => (n : ℝ)^((2 - 1/(k : ℚ) : ℚ) : ℝ)) := by
  have hknat : 2 ≤ k.toNat := by omega
  have hcast : (k.toNat : ℚ) = (k : ℚ) := by
    have hi : (k.toNat : ℤ) = k := Int.toNat_of_nonneg (by omega)
    exact_mod_cast hi
  simpa only [hcast] using erdos571_exponent k.toNat hknat

/-- Infinitely many distinct rationals in the range of Erdős 571 have an
actual single finite bipartite graph realizing the specified `IsTheta`. -/
theorem infinitely_many_erdos571_cases :
    {α : ℚ | 1 ≤ α ∧ α < 2 ∧ ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
      Asymptotics.IsTheta atTop
        (fun n : ℕ => (SimpleGraph.extremalNumber n G : ℝ))
        (fun n : ℕ => (n : ℝ)^(α : ℝ))}.Infinite := by
  apply infinite_exponents.mono
  rintro α ⟨n, rfl⟩
  have hk : 2 ≤ n+2 := by omega
  have hb := exponent_bounds (n+2) hk
  refine ⟨le_of_lt hb.1, hb.2, ?_⟩
  simpa only [exponent] using erdos571_exponent (n+2) hk

end E571CompleteBipartite
