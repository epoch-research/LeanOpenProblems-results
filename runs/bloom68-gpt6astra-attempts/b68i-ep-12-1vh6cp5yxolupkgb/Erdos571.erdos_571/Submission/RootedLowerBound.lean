import Submission.PolynomialDensity
import Submission.GraphEscape
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Lower bounds for powers of balanced admissible rooted graphs

Finite fields of orders `2^h` supply dense forbidden-free polynomial graphs.
Injective graph maps add only isolated vertices. A bounded-ratio geometric
sequence then gives the exact eventual extremal-number lower bound for all `n`.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

open scoped BigOperators Classical
open SimpleGraph

namespace TuranLower

/-- Adding isolated vertices cannot create a forbidden graph with no isolated
vertices of its own. -/
theorem free_map_of_no_isolated {U V W : Type*} (H : SimpleGraph U)
    (hH : ∀ u, ∃ v, H.Adj u v) {G : SimpleGraph V} (hfree : H.Free G)
    (f : V ↪ W) : H.Free (G.map f) := by
  classical
  rintro ⟨g⟩
  have hpre (u : U) : ∃ v : V, f v = g u := by
    obtain ⟨u', hu'⟩ := hH u
    obtain ⟨v, v', _, hv, _⟩ := (SimpleGraph.map_adj f G _ _).mp (g.toHom.map_adj hu')
    exact ⟨v, hv⟩
  choose l hl using hpre
  apply hfree
  refine ⟨{ toHom := { toFun := l, map_rel' := ?_ }, injective' := ?_ }⟩
  · intro u v huv
    have h := g.toHom.map_adj huv
    change (G.map f).Adj (g u) (g v) at h
    rw [← hl u, ← hl v, SimpleGraph.map_adj_apply] at h
    exact h
  · intro u v huv
    apply g.injective
    change g u = g v
    change l u = l v at huv
    rw [← hl u, ← hl v, huv]

/-- The exact mathlib extremal number bounds a smaller host as well, by padding. -/
theorem card_edges_le_extremalNumber_of_card_le {U V : Type*} [Fintype V]
    (H : SimpleGraph U) (hH : ∀ u, ∃ v, H.Adj u v)
    (G : SimpleGraph V) [DecidableRel G.Adj] (hfree : H.Free G) {n : ℕ} (hn : Fintype.card V ≤ n) :
    G.edgeFinset.card ≤ SimpleGraph.extremalNumber n H := by
  classical
  obtain ⟨f⟩ : Nonempty (V ↪ Fin n) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hn)
  have h := SimpleGraph.card_edgeFinset_le_extremalNumber
    (free_map_of_no_isolated H hH hfree f)
  simpa only [SimpleGraph.card_edgeFinset_map, Fintype.card_fin] using h

/-- Monotonicity in the host order, with the necessary no-isolated-vertex
hypothesis on the forbidden graph. -/
theorem extremalNumber_mono_of_no_isolated {U : Type*} (H : SimpleGraph U)
    (hH : ∀ u, ∃ v, H.Adj u v) : Monotone (fun n => SimpleGraph.extremalNumber n H) := by
  intro m n hmn
  rw [← Fintype.card_fin m, SimpleGraph.extremalNumber_le_iff]
  intro G _ hfree
  exact card_edges_le_extremalNumber_of_card_le H hH G hfree (by simpa using hmn)

/-- A power-law lower bound on any fixed integer-ratio geometric sequence
extends to all sufficiently large orders. -/
theorem lowerBound_of_geometric_sequence {U : Type*} (H : SimpleGraph U)
    (hmono : Monotone (fun n => SimpleGraph.extremalNumber n H))
    {B L : ℕ} (hB : 1 < B) (hL : 0 < L) {α c : ℝ} (hα : 0 ≤ α) (hc : 0 < c)
    (h₀ : ℕ)
    (hseq : ∀ h : ℕ, h₀ ≤ h →
      c * ((L * B ^ h : ℕ) : ℝ) ^ α ≤ (SimpleGraph.extremalNumber (L * B ^ h) H : ℝ)) :
    Turan.LowerBound H α := by
  let R : ℝ := (B : ℝ) ^ α
  have hR : 0 < R := Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < B)) _
  refine ⟨c / R, div_pos hc hR, L * B ^ h₀, ?_⟩
  intro n hn
  have hBpos : 0 < B := by omega
  have hstart : B ^ h₀ ≤ n / L :=
    (Nat.le_div_iff_mul_le hL).mpr (by simpa only [Nat.mul_comm] using hn)
  have hdiv : 1 ≤ n / L := (Nat.one_le_pow _ _ hBpos).trans hstart
  obtain ⟨h, hlo, hhi⟩ := exists_nat_pow_near hdiv hB
  have hh : h₀ ≤ h := by
    by_contra hnot
    have hp := Nat.pow_le_pow_right hBpos (show h + 1 ≤ h₀ by omega)
    omega
  have hv : L * B ^ h ≤ n := by
    simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le hL).mp hlo
  have hnlt : n < B * (L * B ^ h) := by
    have ht := (Nat.div_lt_iff_lt_mul hL).mp hhi
    simpa only [pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using ht
  have hnreal : (n : ℝ) ≤ (B : ℝ) * ((L * B ^ h : ℕ) : ℝ) := by exact_mod_cast hnlt.le
  have hp : (n : ℝ) ^ α ≤ R * ((L * B ^ h : ℕ) : ℝ) ^ α := by
    have ht := Real.rpow_le_rpow (Nat.cast_nonneg n) hnreal hα
    simpa only [Real.mul_rpow (Nat.cast_nonneg B) (Nat.cast_nonneg (L * B ^ h))] using ht
  calc
    c / R * (n : ℝ) ^ α ≤ c / R * (R * ((L * B ^ h : ℕ) : ℝ) ^ α) :=
      mul_le_mul_of_nonneg_left hp (le_of_lt (div_pos hc hR))
    _ = c * ((L * B ^ h : ℕ) : ℝ) ^ α := by field_simp
    _ ≤ (SimpleGraph.extremalNumber (L * B ^ h) H : ℝ) := hseq h hh
    _ ≤ (SimpleGraph.extremalNumber n H : ℝ) := by exact_mod_cast hmono hv

/-- The integral edge exponent agrees with the required rational Turán exponent. -/
theorem power_density_exponent {a b : ℕ} (hb : 0 < b) (hab : a ≤ b)
    (q : ℝ) (hq : 0 ≤ q) :
    (q ^ b) ^ (2 - (a : ℝ) / b) = q ^ (2 * b - a) := by
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  rw [← Real.rpow_natCast_mul hq]
  have he : (b : ℝ) * (2 - (a : ℝ) / b) = ((2 * b - a : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]
    field_simp
  rw [he, Real.rpow_natCast]

/-- Re-expressing the half-mean density in terms of the full host order. -/
theorem power_density_scale {a b : ℕ} (hb : 0 < b) (hab : a ≤ b)
    (q : ℝ) (hq : 0 ≤ q) :
    (1 / (2 * (2 : ℝ) ^ (2 - (a : ℝ) / b))) *
      (2 * q ^ b) ^ (2 - (a : ℝ) / b) = q ^ (2 * b - a) / 2 := by
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (pow_nonneg hq _),
    power_density_exponent hb hab q hq]
  have hp : (2 : ℝ) ^ (2 - (a : ℝ) / b) ≠ 0 :=
    (Real.rpow_pos_of_pos (by norm_num) _).ne'
  field_simp

end TuranLower

namespace Turan.RootedGraph

open TuranLower TuranLower.PolynomialGraph

variable (F : Turan.RootedGraph)

/-- Every positive admissible power has a neighbor at every vertex. This is the
precise hypothesis needed for padding with isolated vertices. -/
theorem power_no_isolated {t : ℕ} (ht : 0 < t) (hF : F.Admissible) :
    ∀ x, ∃ y, (F.power t).Adj x y := by
  obtain ⟨r, hr⟩ := hF.2.1
  obtain ⟨v, hv⟩ := hF.2.2
  let r' : F.Roots := ⟨r, hr⟩
  let v' : F.Nonroots := ⟨v, (F.mem_nonroots v).mp hv⟩
  letI : Nontrivial (F.PowerVertex t) :=
    ⟨⟨Sum.inl r', Sum.inr (⟨0, ht⟩, v'), by simp⟩⟩
  exact (F.power_connected ht hF.1 hF.2.1).preconnected.exists_adj_of_nontrivial

/-- The escape polynomial and the finite-field density sieve yield one fixed
forbidden power and the desired lower bound along fields of orders `2^h`. -/
theorem exists_power_geometric_lower (hbal : F.Balanced) (hF : F.Admissible) :
    ∃ t : ℕ, 0 < t ∧ ∃ h₀ : ℕ, ∀ h : ℕ, h₀ ≤ h →
      ((2 : ℝ) ^ h) ^ (2 * F.b - F.a) / 2 ≤
        (SimpleGraph.extremalNumber (2 * (2 ^ F.b) ^ h) (F.power t) : ℝ) := by
  obtain ⟨d, hd, T, _, hescape⟩ :=
    TuranLower.GraphEscape.exists_escape_polynomial.{0} F hbal hF
  refine ⟨T + 1, Nat.succ_pos T, d.totalDegree + 5, ?_⟩
  intro h hh
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let K := GaloisField 2 h
  letI : Fintype K := Fintype.ofFinite K
  have hcard : Fintype.card K = 2 ^ h := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 h (by omega)
  have hsize : d.totalDegree + 4 < Fintype.card K := by
    rw [hcard]
    exact (show d.totalDegree + 4 < h by omega).trans_le (show h < 2 ^ h from Nat.lt_two_pow_self).le
  obtain ⟨C, hC, hlarge⟩ := exists_good_dense_char_two F (K := K) hF d hd hsize
  have hfree := hescape K C hC
  have hext := SimpleGraph.card_edgeFinset_le_extremalNumber hfree
  have hpow : (2 ^ h) ^ F.b = (2 ^ F.b) ^ h := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm h F.b]
  have hext' : (TuranLower.PolynomialGraph.graph F C).edgeFinset.card ≤
      SimpleGraph.extremalNumber (2 * (2 ^ F.b) ^ h) (F.power (T + 1)) := by
    simpa only [card_vertex, hcard, hpow] using hext
  have hlarge' : ((2 : ℝ) ^ h) ^ (2 * F.b - F.a) / 2 ≤ (TuranLower.PolynomialGraph.graph F C).edgeFinset.card := by
    simpa only [hcard, Nat.cast_pow, Nat.cast_ofNat] using hlarge
  exact hlarge'.trans (by exact_mod_cast hext')

/-- **Rooted lower bound.** Every balanced admissible rooted graph has a fixed
positive power with extremal exponent `2-a/b`, for all sufficiently large host
orders. There are no finite-field size or escape hypotheses in this theorem. -/
theorem exists_power_lowerBound (hbal : F.Balanced) (hF : F.Admissible) :
    ∃ t : ℕ, 0 < t ∧ Turan.LowerBound (F.power t) (2 - (F.a : ℝ) / F.b) := by
  obtain ⟨t, ht, h₀, hseq⟩ := F.exists_power_geometric_lower hbal hF
  have hb : (0 : ℝ) < F.b := by exact_mod_cast hF.b_pos
  have hab : (F.a : ℝ) ≤ F.b := by exact_mod_cast hF.a_le_b
  have hα : 0 ≤ 2 - (F.a : ℝ) / F.b := by
    have hr : (F.a : ℝ) / F.b ≤ 1 := (div_le_iff₀ hb).mpr (by simpa using hab)
    linarith
  have hc : 0 < 1 / (2 * (2 : ℝ) ^ (2 - (F.a : ℝ) / F.b)) := by positivity
  refine ⟨t, ht, lowerBound_of_geometric_sequence (F.power t)
    (extremalNumber_mono_of_no_isolated (F.power t) (F.power_no_isolated ht hF))
    (B := 2 ^ F.b) (L := 2) (Nat.one_lt_pow hF.b_pos.ne' (by decide))
    (by decide) hα hc h₀ ?_⟩
  intro h hh
  have hv : ((2 * (2 ^ F.b) ^ h : ℕ) : ℝ) = 2 * ((2 : ℝ) ^ h) ^ F.b := by
    push_cast
    rw [← pow_mul, ← pow_mul, Nat.mul_comm F.b h]
  calc
    _ = ((2 : ℝ) ^ h) ^ (2 * F.b - F.a) / 2 := by
      rw [hv]
      exact power_density_scale hF.b_pos hF.a_le_b _ (by positivity)
    _ ≤ _ := hseq h hh

end Turan.RootedGraph
