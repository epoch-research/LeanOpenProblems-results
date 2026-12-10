import Submission.E571.HostDef
import Submission.E571.Extract
import Mathlib.Combinatorics.SimpleGraph.Extremal.TuranDensity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log

/-!
# Counting the polynomial host and interpolating its extremal lower bound

A host edge is parametrized by its left endpoint and the visible coordinates of
its right endpoint. For the binary fields, the host orders form a geometric
progression. We interpolate using the fact that extremal edge density is
nonincreasing in the order; this works even when the forbidden graph has isolates.
-/

set_option autoImplicit false

namespace Erdos571.Host

open Function MvPolynomial Dimension SimpleGraph Filter Asymptotics

/-- Order of the host: there are two copies of the space of `b`-tuples. -/
theorem card_vertex (b : ℕ) (K : Type*) : Nat.card (Vertex b K) = 2 * Nat.card K ^ b := by
  simp [Vertex, Nat.card_prod, Nat.card_fun, Nat.card_eq_fintype_card]

section Edges

variable {a b d : ℕ} {K : Type*} [Field K]

/-- For a fixed left tuple `x` and visible right tuple `z`, evaluating the
polynomials gives the unique completion to an adjacent right tuple. -/
theorem existsUnique_right (hab : a ≤ b) (c : CIdx a b d → K)
    (x : Fin b → K) (z : Fin (b - a) → K) :
    ∃! y : Fin b → K, y ∘ visible (a := a) = z ∧ Fits hab c x y := by
  let out (i : Fin a) := eval (Sum.elim x z) (polyOfCoeffs (fun m => c (i, m)))
  let y (j : Fin b) := if hj : j.val < a then out ⟨j.val, hj⟩
    else z ⟨j.val - a, by have := j.isLt; omega⟩
  have yvis : y ∘ visible (a := a) = z := by
    funext i
    simp [y, visible]
  have yhid (i : Fin a) : y (hidden hab i) = out i := by
    simp [y, hidden, i.isLt]
  refine ⟨y, ⟨yvis, fun i => ?_⟩, ?_⟩
  · rw [input, yvis, yhid]
  · rintro w ⟨wvis, wfit⟩
    funext j
    by_cases hj : j.val < a
    · let i : Fin a := ⟨j.val, hj⟩
      have hi : hidden hab i = j := rfl
      rw [← hi, yhid, ← wfit i, input, wvis]
    · let i : Fin (b - a) := ⟨j.val - a, by have := j.isLt; omega⟩
      have hi : visible (a := a) i = j := Fin.ext (by change a + (j.val - a) = j.val; omega)
      rw [← hi]
      exact (congrFun wvis i).trans (congrFun yvis i).symm

/-- The two tags orient each unordered edge uniquely from left to right. -/
noncomputable def edgeEquiv (hab : a ≤ b) (c : CIdx a b d → K) :
    (Fin b → K) × (Fin (b - a) → K) ≃ (graph hab c).edgeSet := by
  choose R spec uniq using fun x z => existsUnique_right hab c x z
  have right_eq {x y} (h : Fits hab c x y) : R x (y ∘ visible (a := a)) = y :=
    (uniq x _ y ⟨rfl, h⟩).symm
  let edge (p : (Fin b → K) × (Fin (b - a) → K)) : (graph hab c).edgeSet :=
    ⟨s((false, p.1), (true, R p.1 p.2)), Or.inl ⟨rfl, rfl, (spec p.1 p.2).2⟩⟩
  refine Equiv.ofBijective edge ⟨?_, ?_⟩
  · intro p q he
    have eq := Sym2.eq_iff.mp (congrArg Subtype.val he)
    obtain ⟨hx, hy⟩ : p.1 = q.1 ∧ R p.1 p.2 = R q.1 q.2 := by simpa using eq
    refine Prod.ext hx ?_
    calc
      p.2 = R p.1 p.2 ∘ visible (a := a) := (spec p.1 p.2).1.symm
      _ = R q.1 q.2 ∘ visible (a := a) := by rw [hy]
      _ = q.2 := (spec q.1 q.2).1
  · rintro ⟨⟨⟨t, x⟩, ⟨u, y⟩⟩, h⟩
    simp only [Subtype.ext_iff]
    change ∃ p, (edge p).val = s((t, x), (u, y))
    change (t = false ∧ u = true ∧ Fits hab c x y) ∨ (u = false ∧ t = true ∧ Fits hab c y x) at h
    rcases h with ⟨rfl, rfl, hfit⟩ | ⟨rfl, rfl, hfit⟩
    · refine ⟨(x, y ∘ visible (a := a)), ?_⟩
      change s((false, x), (true, R x (y ∘ visible (a := a)))) = _
      rw [right_eq hfit]
    · refine ⟨(y, x ∘ visible (a := a)), ?_⟩
      change s((false, y), (true, R y (x ∘ visible (a := a)))) = _
      rw [right_eq hfit]
      exact Sym2.eq_swap

/-- Number of unordered edges over a field of size `q = Nat.card K`. -/
theorem card_edgeSet (hab : a ≤ b) (c : CIdx a b d → K) :
    Nat.card (graph hab c).edgeSet = Nat.card K ^ (2 * b - a) := by
  rw [← Nat.card_congr (edgeEquiv hab c)]
  simp only [Nat.card_prod, Nat.card_fun, Nat.card_fin, ← pow_add]
  rw [show b + (b - a) = 2 * b - a by omega]

/-- Finset version of `card_edgeSet`, for use with `extremalNumber`. -/
theorem card_edgeFinset [Fintype K] (hab : a ≤ b) (c : CIdx a b d → K)
    [DecidableRel (graph hab c).Adj] :
    (graph hab c).edgeFinset.card = Fintype.card K ^ (2 * b - a) := by
  rw [edgeFinset_card, ← Nat.card_eq_fintype_card, card_edgeSet, Nat.card_eq_fintype_card]

/-- The extremal lower bound at the exact order of an `H`-free host. -/
theorem pow_le_extremalNumber_of_free [Finite K] {W : Type*} {H : SimpleGraph W}
    (hab : a ≤ b) (c : CIdx a b d → K) (hc : H.Free (graph hab c)) :
    Nat.card K ^ (2 * b - a) ≤ extremalNumber (2 * Nat.card K ^ b) H := by
  classical
  let _ := Fintype.ofFinite K
  simpa only [card_edgeFinset, ← Nat.card_eq_fintype_card, card_vertex] using
    card_edgeFinset_le_extremalNumber hc

end Edges

/-- Induced-subgraph averaging, in bounded-ratio form: passing from order `N`
to order `n` costs a factor of at most `2 * D^2` in the extremal edge count. -/
private theorem extremalNumber_le_of_bounded_ratio {W : Type*} (H : SimpleGraph W)
    {n N D : ℕ} (hn : 2 ≤ n) (hnN : n ≤ N) (hN : N ≤ D * n) :
    (extremalNumber N H : ℝ) ≤ 2 * (D : ℝ) ^ 2 * extremalNumber n H := by
  have density := antitoneOn_extremalNumber_div_choose_two H hn (hn.trans hnN) hnN
  have hp : 0 < (n.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos hn
  have hP : 0 < (N.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos (hn.trans hnN)
  have cross := (div_le_div_iff₀ hP hp).mp density
  have hNr : (N : ℝ) ≤ D * (n : ℝ) := by exact_mod_cast hN
  have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have pairs : (N.choose 2 : ℝ) ≤ 2 * (D : ℝ) ^ 2 * ↑(n.choose 2) := by
    calc
      (N.choose 2 : ℝ) ≤ (N : ℝ) ^ 2 / 2 := by rw [Nat.cast_choose_two]; nlinarith
      _ ≤ ((D : ℝ) * n) ^ 2 / 2 := by gcongr
      _ = (D : ℝ) ^ 2 * ((n : ℝ) ^ 2 / 2) := by ring
      _ ≤ (D : ℝ) ^ 2 * (2 * ↑(n.choose 2)) := by
        gcongr
        rw [Nat.cast_choose_two]
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sub_nonneg.mpr hnr)]
      _ = _ := by ring
  apply le_of_mul_le_mul_right _ hp
  calc
    _ ≤ _ := cross
    _ ≤ (extremalNumber n H : ℝ) * (2 * (D : ℝ) ^ 2 * ↑(n.choose 2)) :=
      mul_le_mul_of_nonneg_left pairs (by positivity)
    _ = _ := by ring

/-- The number of host edges written in terms of the real exponent. -/
private theorem rpow_le_host_edges {a b n q : ℕ} (hb : 0 < b) (hab : a ≤ b) (hn : n ≤ q ^ b) :
    (n : ℝ) ^ (2 - (a : ℝ) / b) ≤ (q : ℝ) ^ (2 * b - a) := by
  have hbr : 0 < (b : ℝ) := by exact_mod_cast hb
  have h₁ : (a : ℝ) / b ≤ 1 := (div_le_one hbr).mpr (by exact_mod_cast hab)
  have hs : 0 ≤ 2 - (a : ℝ) / b := by linarith
  have hbs : (b : ℝ) * (2 - (a : ℝ) / b) = ((2 * b - a : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : a ≤ 2 * b), Nat.cast_mul]
    push_cast
    field_simp [hbr.ne']
  calc
    _ ≤ ((q : ℝ) ^ b) ^ (2 - (a : ℝ) / b) :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hn) hs
    _ = _ := by rw [← Real.rpow_natCast_mul (Nat.cast_nonneg q), hbs, Real.rpow_natCast]

/-- Eventually `H`-free polynomial hosts over the binary fields imply the
extremal lower bound at *every* sufficiently large order. No hypothesis on the
vertices or isolates of `H` is needed. -/
theorem isBigO_extremalNumber_of_eventually_free {a b d : ℕ} (hb : 0 < b) (hab : a ≤ b)
    {W : Type*} (H : SimpleGraph W)
    (hfree : ∀ᶠ k : ℕ in atTop, ∃ c : CIdx a b d → Extract.BinaryField k, H.Free (graph hab c)) :
    (fun n : ℕ => (n : ℝ) ^ (2 - (a : ℝ) / b)) =O[atTop]
      (fun n : ℕ => (extremalNumber n H : ℝ)) := by
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp hfree
  let R : ℕ := 2 ^ b
  have hR : 1 < R := one_lt_pow₀ (by decide : 1 < (2 : ℕ)) hb.ne'
  refine isBigO_iff.mpr ⟨2 * ((2 * R : ℕ) : ℝ) ^ 2, ?_⟩
  filter_upwards [eventually_ge_atTop (R ^ k₀), eventually_ge_atTop 2] with n hn₀ hn
  -- Choose the row with R^k ≤ n < R^(k+1) = q^b.
  let k := Nat.log R n
  let q : ℕ := 2 ^ (k + 1)
  have hq : q ^ b = R ^ (k + 1) := by
    dsimp [q, R]
    rw [← pow_mul, ← pow_mul, Nat.mul_comm (k + 1) b]
  have hlow : n ≤ q ^ b := by rw [hq]; exact (Nat.lt_pow_succ_log_self hR n).le
  have hupper : 2 * q ^ b ≤ (2 * R) * n := by
    rw [hq, pow_succ, mul_comm (R ^ k) R, ← mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self R (by omega))
  obtain ⟨c, hc⟩ := hk₀ k (Nat.le_log_of_pow_le hR hn₀)
  have card : Nat.card (Extract.BinaryField k) = q := GaloisField.card 2 _ (Nat.succ_ne_zero k)
  have hedge := pow_le_extremalNumber_of_free hab c hc
  rw [card] at hedge
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
  calc
    _ ≤ (q : ℝ) ^ (2 * b - a) := rpow_le_host_edges hb hab hlow
    _ ≤ (extremalNumber (2 * q ^ b) H : ℝ) := by exact_mod_cast hedge
    _ ≤ _ := extremalNumber_le_of_bounded_ratio H hn (by omega) hupper

end Erdos571.Host
