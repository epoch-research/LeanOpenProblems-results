import Mathlib.Algebra.CharP.Two
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The split Fano pattern in characteristic two

The host is an ordinary, loop-deleted graph on one copy of `K × K`. Its edge
condition is symmetric, so the image of each point label can be read as an
affine point and that of each line label as a line, even for an uncolored,
non-induced `SimpleGraph.Copy`.

* `split_not_realizable` proves the incidence obstruction by evaluating affine
  functionals on three expressions for the fourth corner `D`.
* `exists_pow_two_host` gives C₄-free, `P`-free witnesses with minimum
  degree at least `q - 1` on `Fin (q ^ 2)` for every `q = 2 ^ m`, `m > 0`.
* `ex_lower_pow_two` gives the finite extremal inequality, and
  `dyadic_asymptotic_lower` expresses its leading coefficient on the subsequence.
-/

namespace Erdos713.NonFano
open SimpleGraph Finset

set_option backward.isDefEq.respectTransparency false in
inductive Point | A | B | C | D | E | F | G
  deriving DecidableEq, Fintype

set_option backward.isDefEq.respectTransparency false in
inductive Line | AB | AC | AD | BC | BD | CD | EF | EG
  deriving DecidableEq, Fintype

abbrev Label := Point ⊕ Line

/-- The six sides each have their two endpoints and one diagonal point.
The last two lines are separate labels and each has just two flags. -/
def flag : Point → Line → Bool
  | .A, .AB | .B, .AB | .E, .AB => true
  | .A, .AC | .C, .AC | .F, .AC => true
  | .A, .AD | .D, .AD | .G, .AD => true
  | .B, .BC | .C, .BC | .G, .BC => true
  | .B, .BD | .D, .BD | .F, .BD => true
  | .C, .CD | .D, .CD | .E, .CD => true
  | .E, .EF | .F, .EF | .E, .EG | .G, .EG => true
  | _, _ => false

/-- The ordinary bipartite graph of the split pattern. -/
def P : SimpleGraph Label where
  Adj
    | .inl p, .inr l | .inr l, .inl p => flag p l = true
    | _, _ => False
  symm.symm := by rintro (p|l) (q|k) h <;> exact h
  loopless.irrefl := by rintro (p|l) h <;> exact h

instance : DecidableRel P.Adj := by
  rintro (p|l) (q|k) <;> dsimp [P] <;> infer_instance

theorem card_label : Fintype.card Label = 15 := by decide

theorem card_edges_P : #P.edgeFinset = 22 := by decide

theorem P_isBipartite : P.IsBipartite := by
  refine ⟨⟨Sum.elim (fun _ => (0 : Fin 2)) (fun _ => 1), ?_⟩⟩
  rintro (p|l) (q|k) h <;>
    first | exact False.elim h | exact (by decide : (0 : Fin 2) ≠ 1) | exact (by decide : (1 : Fin 2) ≠ 0)

variable (K : Type*) [Field K]

/-- The affine polarity graph; no double cover and no loops. -/
def polarity : SimpleGraph (K × K) where
  Adj p l := p ≠ l ∧ p.2 + l.2 = p.1 * l.1
  symm.symm p l h := ⟨h.1.symm, by simpa only [add_comm l.2, mul_comm l.1] using h.2⟩
  loopless.irrefl _ h := h.1 rfl

theorem polarity_adj (p l : K × K) : (polarity K).Adj p l ↔
    p ≠ l ∧ p.2 + l.2 = p.1 * l.1 := Iff.rfl

variable {K}

/-- The affine functional associated to a vertex, with argument interpreted as a point. -/
private def valAt (l p : K × K) : K := p.2 + l.2 - p.1 * l.1

private lemma zero_of_adj {p l : K × K} (h : (polarity K).Adj p l) : valAt l p = 0 :=
  sub_eq_zero.mpr h.2

private lemma fst_ne_of_on {p q l : K × K} (hpq : p ≠ q)
    (hp : valAt l p = 0) (hq : valAt l q = 0) : p.1 ≠ q.1 := by
  intro h
  apply hpq (Prod.ext h ?_)
  dsimp only [valAt] at hp hq
  rw [h] at hp
  linear_combination hp - hq

/-- Two distinct points on a common nonvertical line have distinct first coordinates.
Subtracting their equations on each of two claimed joins determines the slope. -/
private lemma join_unique {p q l k : K × K} (hpq : p ≠ q)
    (hlp : valAt l p = 0) (hlq : valAt l q = 0)
    (hkp : valAt k p = 0) (hkq : valAt k q = 0) : l = k := by
  have hn := sub_ne_zero.mpr (fst_ne_of_on hpq hlp hlq)
  dsimp only [valAt] at hlp hlq hkp hkq
  have h : (p.1 - q.1) * (l.1 - k.1) = 0 := by linear_combination -hlp + hlq + hkp - hkq
  have h₁ := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hn)
  refine Prod.ext h₁ ?_
  rw [h₁] at hlp
  linear_combination hlp - hkp

/-- C₄-freeness holds in every characteristic. -/
theorem polarity_C4_free : (cycleGraph 4).Free (polarity K) := by
  rintro ⟨f⟩
  have edge (i j : Fin 4) (h : (cycleGraph 4).Adj i j) := zero_of_adj (f.toHom.map_adj h)
  exact f.injective.ne (by decide : (1 : Fin 4) ≠ 3) <|
    join_unique (f.injective.ne (by decide : (0 : Fin 4) ≠ 2))
      (edge 0 1 (by decide)) (edge 2 1 (by decide)) (edge 0 3 (by decide)) (edge 2 3 (by decide))

/-- Interpolation on a side. The coefficient of `p` is nonzero when `x ≠ q`;
its denominator is nonzero because both endpoints lie on the nonvertical line `l`. -/
private lemma interpolate {p q x l : K × K} (hpq : p ≠ q) (hxq : x ≠ q)
    (hp : valAt l p = 0) (hq : valAt l q = 0) (hx : valAt l x = 0) :
    ∃ t : K, t ≠ 0 ∧ ∀ m : K × K,
      valAt m x = t * valAt m p + (1 - t) * valAt m q := by
  have hd := sub_ne_zero.mpr (fst_ne_of_on hpq hp hq)
  have hn := sub_ne_zero.mpr (fst_ne_of_on hxq hx hq)
  have y {v : K × K} (h : valAt l v = 0) : v.2 = v.1 * l.1 - l.2 := by
    dsimp only [valAt] at h
    linear_combination h
  refine ⟨(x.1 - q.1) / (p.1 - q.1), div_ne_zero hn hd, fun m => ?_⟩
  dsimp only [valAt]
  rw [y hx, y hp, y hq]
  field_simp [hd]
  ring

/-- Even if point images may coincide with line images, the 22 specified flags
cannot be realized with the points pairwise distinct and the lines pairwise
distinct. In particular this does not assume that any *nonedge* is a nonincidence. -/
theorem split_not_realizable [CharP K 2] (p : Point ↪ K × K) (l : Line ↪ K × K)
    (hflag : ∀ i j, flag i j = true → (p i).2 + (l j).2 = (p i).1 * (l j).1) : False := by
  let V (j : Line) (i : Point) := valAt (l j) (p i)
  have z (j : Line) (i : Point) (h : flag i j = true := by decide) : V j i = 0 :=
    sub_eq_zero.mpr (hflag i j h)
  have mix (a b x : Point) (j : Line) (hab : a ≠ b := by decide) (hxb : x ≠ b := by decide)
      (ha : flag a j = true := by decide) (hb : flag b j = true := by decide)
      (hx : flag x j = true := by decide) :
      ∃ t : K, t ≠ 0 ∧ ∀ k : Line, V k x = t * V k a + (1 - t) * V k b := by
    obtain ⟨t, ht, h⟩ := interpolate (p.injective.ne hab) (p.injective.ne hxb)
      (z j a ha) (z j b hb) (z j x hx)
    exact ⟨t, ht, fun k => h (l k)⟩
  -- If B lay on AC (or A on BC), two distinct side labels would be the join of A,B.
  have hB : V .AC .B ≠ 0 := fun h => l.injective.ne (by decide : Line.AB ≠ .AC) <|
    join_unique (p.injective.ne (by decide : Point.A ≠ .B)) (z .AB .A) (z .AB .B) (z .AC .A) h
  have hA : V .BC .A ≠ 0 := fun h => l.injective.ne (by decide : Line.AB ≠ .BC) <|
    join_unique (p.injective.ne (by decide : Point.A ≠ .B)) (z .AB .A) (z .AB .B) h (z .BC .B)
  obtain ⟨s, -, hE⟩ := mix .A .B .E .AB
  obtain ⟨t, -, hCE⟩ := mix .E .C .D .CD
  obtain ⟨u, -, hBF⟩ := mix .F .B .D .BD
  obtain ⟨v, hv, hAG⟩ := mix .G .A .D .AD
  let α := t * s
  let β := t * (1 - s)
  -- Composing the first two interpolations gives the ABC coordinates of D.
  have hD (k : Line) : V k .D = α * V k .A + β * V k .B + (1 - t) * V k .C := by
    rw [hCE k, hE k]
    dsimp only [α, β]
    ring
  -- Test the other two expressions for D on AC and BC to identify their coefficients.
  have bu : β = 1 - u := by
    apply mul_right_cancel₀ hB
    simpa only [z .AC .A, z .AC .C, z .AC .F, mul_zero, add_zero, zero_add] using
      (hD .AC).symm.trans (hBF .AC)
  have av : α = 1 - v := by
    apply mul_right_cancel₀ hA
    simpa only [z .BC .B, z .BC .C, z .BC .G, mul_zero, add_zero, zero_add] using
      (hD .BC).symm.trans (hAG .BC)
  -- EF vanishes at E and F. The B and C contributions to its value at D each
  -- equal that value; they cancel in characteristic two. This forces EF(G)=0.
  have dC : V .EF .D = (1 - t) * V .EF .C := by
    simpa only [z .EF .E, mul_zero, zero_add] using hCE .EF
  have dB : V .EF .D = β * V .EF .B := by
    simpa only [bu, z .EF .F, mul_zero, zero_add] using hBF .EF
  have dA : V .EF .D = α * V .EF .A := by
    simpa only [← dB, ← dC, CharTwo.add_cancel_right] using hD .EF
  have vg : v * V .EF .G = 0 := by
    have h := hAG .EF
    rw [← av, ← dA] at h
    linear_combination -h
  exact l.injective.ne (by decide : Line.EF ≠ .EG) <|
    join_unique (p.injective.ne (by decide : Point.E ≠ .G))
      (z .EF .E) ((mul_eq_zero.mp vg).resolve_left hv) (z .EG .E) (z .EG .G)

/-- No injective (not necessarily induced) subgraph copy, with no prescribed
coloring or partition of the polarity graph. Finiteness is not needed here. -/
theorem polarity_P_free [CharP K 2] : P.Free (polarity K) := by
  rintro ⟨f⟩
  apply split_not_realizable (K := K)
    ⟨fun i => f (.inl i), f.injective.comp Sum.inl_injective⟩
    ⟨fun j => f (.inr j), f.injective.comp Sum.inr_injective⟩
  intro i j hij
  exact (f.toHom.map_adj (show P.Adj (.inl i) (.inr j) from hij)).2

variable (K)

section FiniteHost
variable [Fintype K]
open scoped Classical

/-- Every first coordinate other than `p.1` yields a neighbor of `p`. -/
theorem degree_lower (p : K × K) : Fintype.card K - 1 ≤ (polarity K).degree p := by
  classical
  rw [← (polarity K).card_neighborFinset_eq_degree]
  have hc : #(univ.erase p.1) = Fintype.card K - 1 := by simp
  rw [← hc]
  apply card_le_card_of_surjOn Prod.fst
  intro x hx
  refine ⟨(x, p.1 * x - p.2), ((polarity K).mem_neighborFinset ..).mpr ⟨?_, ?_⟩, rfl⟩
  · exact fun h => (mem_erase.mp hx).1 (congrArg Prod.fst h).symm
  · change p.2 + (p.1 * x - p.2) = p.1 * x
    ring

theorem minDegree_lower : Fintype.card K - 1 ≤ (polarity K).minDegree :=
  (polarity K).le_minDegree_of_forall_le_degree _ (degree_lower K)

/-- Handshaking, on a host of order `q²` where `q = Fintype.card K`. -/
theorem edge_lower : (Fintype.card K) ^ 2 * (Fintype.card K - 1) ≤
    2 * #(polarity K).edgeFinset := calc
  _ = ∑ _p : K × K, (Fintype.card K - 1) := by simp [pow_two]
  _ ≤ ∑ p, (polarity K).degree p := sum_le_sum fun p _ => degree_lower K p
  _ = _ := by convert! (polarity K).sum_degrees_eq_twice_card_edges

/-- Field-order version of the lower bound for the ordinary extremal number. -/
theorem extremal_lower [CharP K 2] : (Fintype.card K) ^ 2 * (Fintype.card K - 1) ≤
    2 * extremalNumber ((Fintype.card K) ^ 2) P := by
  apply (edge_lower K).trans (Nat.mul_le_mul_left 2 ?_)
  simpa only [Fintype.card_prod, pow_two] using
    card_edgeFinset_le_extremalNumber (polarity_P_free (K := K))

end FiniteHost

open scoped Classical in
/-- On each field order `q = 2 ^ m`, `m > 0`, the *same* ordinary graph on `Fin (q²)`
certifies C₄-freeness, split-pattern freeness, and the degree and edge bounds. -/
theorem exists_pow_two_host (m : ℕ) (hm : 0 < m) :
    ∃ H : SimpleGraph (Fin ((2 ^ m) ^ 2)), (cycleGraph 4).Free H ∧ P.Free H ∧
      2 ^ m - 1 ≤ H.minDegree ∧ (2 ^ m) ^ 2 * (2 ^ m - 1) ≤ 2 * #H.edgeFinset := by
  classical
  let K := GaloisField 2 m
  let : Fintype K := Fintype.ofFinite _
  have hq : Fintype.card K = 2 ^ m := by
    rw [Fintype.card_eq_nat_card]
    exact GaloisField.card 2 m hm.ne'
  have hn : Fintype.card (K × K) = (2 ^ m) ^ 2 := by rw [Fintype.card_prod, hq, pow_two]
  let i := (polarity K).overFinIso hn
  refine ⟨(polarity K).overFin hn, (free_congr_right i).mp polarity_C4_free,
    (free_congr_right i).mp polarity_P_free, ?_, ?_⟩
  · simpa only [← i.minDegree_eq, hq] using minDegree_lower K
  · simpa only [← i.card_edgeFinset_eq, hq] using edge_lower K

/-- On the subsequence `n = q²`, `q = 2 ^ m`, one has `q²(q−1) ≤ 2 ex(n,P)`.
At `m = 0` the inequality is trivial and requires no nonexistent one-element field. -/
theorem ex_lower_pow_two (m : ℕ) : (2 ^ m) ^ 2 * (2 ^ m - 1) ≤ 2 * extremalNumber ((2 ^ m) ^ 2) P := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  obtain ⟨H, _, hP, _, he⟩ := exists_pow_two_host m hm
  apply he.trans (Nat.mul_le_mul_left 2 ?_)
  simpa only [Fintype.card_fin] using card_edgeFinset_le_extremalNumber hP

open Filter in
/-- Along the dyadic field orders, every coefficient strictly below `1 / 2` is
an eventual lower bound for `ex(n,P)/n^(3 / 2)`. -/
theorem dyadic_asymptotic_lower {c : ℝ} (hc : c < 1 / 2) :
    ∀ᶠ m : ℕ in atTop, let n : ℕ := (2 ^ m) ^ 2
      c * (n : ℝ) ^ (3 / 2 : ℝ) < (extremalNumber n P : ℝ) := by
  let q (m : ℕ) : ℕ := 2 ^ m
  have ht : Tendsto (fun m : ℕ => (q m : ℝ)) atTop atTop := by
    simpa [q] using tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  have hp : 0 < 1 - 2 * c := by linarith
  filter_upwards [ht.eventually_gt_atTop (1 / (1 - 2 * c))] with m hm
  let Q := (q m : ℝ)
  have hq : 1 ≤ q m := pow_pos (by decide : 0 < (2 : ℕ)) m
  have hQ : 0 < Q := by dsimp [Q, q]; positivity
  have h₁ : 1 < Q * (1 - 2 * c) := (div_lt_iff₀ hp).mp hm
  have h₂ : Q ^ 2 * (Q - 1) ≤ 2 * (extremalNumber ((q m) ^ 2) P : ℝ) := by
    have h : Q ^ 2 * ((q m - 1 : ℕ) : ℝ) ≤ 2 * (extremalNumber ((q m) ^ 2) P : ℝ) := by
      dsimp only [Q]
      exact_mod_cast (ex_lower_pow_two m : (q m) ^ 2 * (q m - 1) ≤ 2 * extremalNumber ((q m) ^ 2) P)
    simpa only [Nat.cast_sub hq, Nat.cast_one] using h
  change c * (↑((q m) ^ 2) : ℝ) ^ (3 / 2 : ℝ) < (extremalNumber ((q m) ^ 2) P : ℝ)
  rw [Nat.cast_pow, ← Real.rpow_natCast_mul hQ.le 2]
  norm_num1
  rw [Real.rpow_ofNat]
  nlinarith only [mul_lt_mul_of_pos_right h₁ (sq_pos_of_pos hQ), h₂]

end Erdos713.NonFano

