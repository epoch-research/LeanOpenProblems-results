import Mathlib.Algebra.CharP.Two
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Tactic

/-!
# A characteristic-two obstruction in an affine polarity graph

`J` is the incidence graph of a quadrangle with its three diagonal points and
**two** extra line vertices, `XY` and `YZ`. We use ordinary subgraph containment
(injective homomorphisms), not induced subgraph containment.

`J_free_polarity` follows from `diagonal_collinear`: a putative copy forces
`XY` and `YZ` to be the same line. For a field of size `q` the graph has
`q²` vertices and `(q³-q)/2` edges. Specializing to `q = 2^k` gives
`extremalNumber_lower_real` with explicit coefficient `1/2 - 1/(2n)`, and
`eventually_extremalNumber_lower` gives the asymptotic on that subsequence.
-/

namespace Fano713

open SimpleGraph Finset Matrix Filter
open scoped BigOperators Topology

/- Vertex labels of `J`: the seven points precede the eight line vertices. -/
namespace Label
abbrev A : Fin 15 := 0
abbrev B : Fin 15 := 1
abbrev C : Fin 15 := 2
abbrev D : Fin 15 := 3
abbrev X : Fin 15 := 4
abbrev Y : Fin 15 := 5
abbrev Z : Fin 15 := 6
abbrev AB : Fin 15 := 7
abbrev AC : Fin 15 := 8
abbrev AD : Fin 15 := 9
abbrev BC : Fin 15 := 10
abbrev BD : Fin 15 := 11
abbrev CD : Fin 15 := 12
abbrev XY : Fin 15 := 13
abbrev YZ : Fin 15 := 14
end Label

open Label

/-- Points incident to each line vertex; empty for the other labels. -/
def pointsOn (l : Fin 15) : Finset (Fin 15) :=
  match l.val with
  | 7  => {A, B, X} -- AB
  | 8  => {A, C, Y} -- AC
  | 9  => {A, D, Z} -- AD
  | 10 => {B, C, Z} -- BC
  | 11 => {B, D, Y} -- BD
  | 12 => {C, D, X} -- CD
  | 13 => {X, Y}    -- XY
  | 14 => {Y, Z}    -- YZ
  | _  => ∅

/-- The forbidden 15-vertex graph, on `Fin 15` for use with `extremalNumber`. -/
def J : SimpleGraph (Fin 15) := SimpleGraph.fromRel fun p l => p ∈ pointsOn l

instance : DecidableRel J.Adj := fun p l =>
  inferInstanceAs (Decidable (p ≠ l ∧ (p ∈ pointsOn l ∨ l ∈ pointsOn p)))

theorem J_adj {u v : Fin 15} : J.Adj u v ↔ u ≠ v ∧ (u ∈ pointsOn v ∨ v ∈ pointsOn u) := Iff.rfl

theorem J_isBipartite : J.IsBipartite := by
  let color (v : Fin 15) : Fin 2 := if v.val < 7 then 0 else 1
  exact ⟨Coloring.mk color (by decide +revert)⟩

theorem J_card_edges : J.edgeFinset.card = 22 := by
  have h : (∑ v, J.degree v) = 44 := by decide
  rw [J.sum_degrees_eq_twice_card_edges] at h
  omega

section Geometry

variable {K : Type*} [Field K]

/-- Incidence with the nonvertical line of slope `l.1` and intercept `-l.2`. -/
def On (p l : K × K) : Prop := p.2 + l.2 = p.1 * l.1

theorem on_symm {p l : K × K} (h : On p l) : On l p := by
  simpa only [On, add_comm l.2, mul_comm l.1] using h

/-- The affine polarity graph: delete the loops from the symmetric incidence relation. -/
def polarity (K : Type*) [Field K] : SimpleGraph (K × K) where
  Adj p l := p ≠ l ∧ On p l
  symm := ⟨fun _ _ h => ⟨h.1.symm, on_symm h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem polarity_adj {p l : K × K} :
    (polarity K).Adj p l ↔ p ≠ l ∧ p.2 + l.2 = p.1 * l.1 := Iff.rfl

instance [DecidableEq K] : DecidableRel (polarity K).Adj := fun p l =>
  inferInstanceAs (Decidable (p ≠ l ∧ p.2 + l.2 = p.1 * l.1))

/-- Join opposite sides using homogeneous cross products. Their sum is twice a
multiple of `c` (with these choices of orientation). -/
theorem diagonal_sum_eq_two_smul {R : Type*} [CommRing R] (a b c d : Fin 3 → R) :
    ((a ⨯₃ b) ⨯₃ (c ⨯₃ d)) + ((a ⨯₃ c) ⨯₃ (b ⨯₃ d)) + ((a ⨯₃ d) ⨯₃ (b ⨯₃ c)) =
      (2 : R) • ((d ⬝ᵥ (a ⨯₃ b)) • c) := by
  have flip (u v : Fin 3 → R) : u ⬝ᵥ (a ⨯₃ v) = -(v ⬝ᵥ (a ⨯₃ u)) := by
    rw [triple_product_permutation u a v, triple_product_permutation a v u,
      ← cross_anticomm a u, dotProduct_neg]
  simp only [cross_cross_eq_smul_sub_smul', dotProduct_comm (a ⨯₃ b) d,
    dotProduct_comm (a ⨯₃ c) d, dotProduct_comm (a ⨯₃ d) c,
    flip c d, flip b d, flip b c, neg_smul, two_smul R]
  abel

/-- The three homogeneous diagonal representatives add to zero in characteristic two. -/
theorem homogeneous_diagonal_identity [CharP K 2] (a b c d : Fin 3 → K) :
    ((a ⨯₃ b) ⨯₃ (c ⨯₃ d)) + ((a ⨯₃ c) ⨯₃ (b ⨯₃ d)) + ((a ⨯₃ d) ⨯₃ (b ⨯₃ c)) = 0 := by
  rw [diagonal_sum_eq_two_smul, CharTwo.two_eq_zero, zero_smul]

/-- Homogeneous coordinates of an affine point. -/
def homPoint (p : K × K) : Fin 3 → K := ![p.1, p.2, 1]
private def ln (l : K × K) : Fin 3 → K := ![l.1, -1, -l.2]

private lemma on_iff_dot {p l : K × K} : On p l ↔ homPoint p ⬝ᵥ ln l = 0 := by
  simp only [On, homPoint, ln, Matrix.vec3_dotProduct, Matrix.cons_val]
  constructor <;> intro h <;> linear_combination -h

private lemma join_rep {p q l : K × K} (hp : On p l) (hq : On q l) :
    homPoint p ⨯₃ homPoint q = (p.1 - q.1) • ln l := by
  dsimp [On] at hp hq
  rw [cross_apply, ln, smul_vec3]
  apply vec3_eq <;> simp only [homPoint, Matrix.cons_val, smul_eq_mul]
  · linear_combination hp - hq
  · ring
  · linear_combination p.1 * hq - q.1 * hp

private lemma meet_rep {l m p : K × K} (hl : On p l) (hm : On p m) :
    ln l ⨯₃ ln m = (m.1 - l.1) • homPoint p := by
  dsimp [On] at hl hm
  rw [cross_apply, homPoint, smul_vec3]
  apply vec3_eq <;> simp only [ln, Matrix.cons_val, smul_eq_mul]
  · linear_combination hm - hl
  · linear_combination l.1 * hm - m.1 * hl
  · ring

/-- The three points in the named order lie on a common specified line. -/
def OnThree (p q x l : K × K) : Prop := On p l ∧ On q l ∧ On x l

private lemma diagonal_rep {p q r s x l m : K × K}
    (hl : OnThree p q x l) (hm : OnThree r s x m) :
    ((homPoint p ⨯₃ homPoint q) ⨯₃ (homPoint r ⨯₃ homPoint s)) =
      ((p.1 - q.1) * (r.1 - s.1) * (m.1 - l.1)) • homPoint x := by
  rw [join_rep hl.1 hl.2.1, join_rep hm.1 hm.2.1, LinearMap.map_smul₂, LinearMap.map_smul,
    meet_rep hl.2.2 hm.2.2, smul_smul, smul_smul]

private lemma fst_ne_of_on {p q l : K × K} (hne : p ≠ q) (hp : On p l) (hq : On q l) :
    p.1 ≠ q.1 := by
  intro h
  apply hne
  refine Prod.ext h ?_
  dsimp [On] at hp hq
  rw [h] at hp
  linear_combination hp - hq

private lemma line_unique {p q l m : K × K} (hne : p ≠ q)
    (hpl : On p l) (hql : On q l) (hpm : On p m) (hqm : On q m) : l = m := by
  have h := (join_rep hpl hql).symm.trans (join_rep hpm hqm)
  have he := smul_right_injective (Fin 3 → K) (sub_ne_zero.mpr (fst_ne_of_on hne hpl hql)) h
  apply Prod.ext
  · exact congrFun he 0
  · simpa [ln] using congrFun he 2

/-- Test the homogeneous vector relation against any covector; only the scale of
`Z` has to be nonzero. No restriction on the direction of the covector is needed. -/
private lemma diagonal_on_covector [CharP K 2]
    {a b c d x y z ab ac ad bc bd cd : K × K}
    (hab : OnThree a b x ab) (hac : OnThree a c y ac) (had : OnThree a d z ad)
    (hbc : OnThree b c z bc) (hbd : OnThree b d y bd) (hcd : OnThree c d x cd)
    (hneAD : a ≠ d) (hneBC : b ≠ c) (hneLines : ad ≠ bc)
    {w : Fin 3 → K} (hx : homPoint x ⬝ᵥ w = 0) (hy : homPoint y ⬝ᵥ w = 0) :
    homPoint z ⬝ᵥ w = 0 := by
  have h := homogeneous_diagonal_identity (homPoint a) (homPoint b) (homPoint c) (homPoint d)
  rw [diagonal_rep hab hcd, diagonal_rep hac hbd, diagonal_rep had hbc] at h
  have hd := congrArg (fun v => v ⬝ᵥ w) h
  simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, hx, hy,
    mul_zero, zero_add, zero_dotProduct] at hd
  have h₁ := sub_ne_zero.mpr (fst_ne_of_on hneAD had.1 had.2.1)
  have h₂ := sub_ne_zero.mpr (fst_ne_of_on hneBC hbc.1 hbc.2.1)
  have h₃ := sub_ne_zero.mpr (fst_ne_of_on hneLines.symm (on_symm hbc.2.2) (on_symm had.2.2))
  exact (mul_eq_zero.mp hd).resolve_left (mul_ne_zero (mul_ne_zero h₁ h₂) h₃)

/-- Fano's diagonal-collinearity property, including vertical diagonal lines.
The determinant of the homogeneous coordinates of `X,Y,Z` vanishes. -/
theorem diagonal_det_eq_zero [CharP K 2]
    {a b c d x y z ab ac ad bc bd cd : K × K}
    (hab : OnThree a b x ab) (hac : OnThree a c y ac) (had : OnThree a d z ad)
    (hbc : OnThree b c z bc) (hbd : OnThree b d y bd) (hcd : OnThree c d x cd)
    (hneAD : a ≠ d) (hneBC : b ≠ c) (hneLines : ad ≠ bc) :
    det ![homPoint x, homPoint y, homPoint z] = 0 := by
  rw [← triple_product_eq_det, triple_product_permutation (homPoint x) (homPoint y) (homPoint z),
    triple_product_permutation (homPoint y) (homPoint z) (homPoint x)]
  exact diagonal_on_covector hab hac had hbc hbd hcd hneAD hneBC hneLines
    (dot_self_cross _ _) (dot_cross_self _ _)

/-- In incidence form, every nonvertical line through the diagonal points `X,Y`
also contains `Z`. Here `X = AB ∩ CD`, `Y = AC ∩ BD`, and `Z = AD ∩ BC`. -/
theorem diagonal_collinear [CharP K 2]
    {a b c d x y z ab ac ad bc bd cd l : K × K}
    (hab : OnThree a b x ab) (hac : OnThree a c y ac) (had : OnThree a d z ad)
    (hbc : OnThree b c z bc) (hbd : OnThree b d y bd) (hcd : OnThree c d x cd)
    (hneAD : a ≠ d) (hneBC : b ≠ c) (hneLines : ad ≠ bc)
    (hx : On x l) (hy : On y l) : On z l :=
  on_iff_dot.mpr (diagonal_on_covector hab hac had hbc hbd hcd hneAD hneBC hneLines
    (on_iff_dot.mp hx) (on_iff_dot.mp hy))

/-- No injective graph homomorphism `J → polarity K` exists. Finiteness of `K`
is not needed for the incidence obstruction. -/
theorem J_free_polarity (K : Type*) [Field K] [CharP K 2] : J.Free (polarity K) := by
  rintro ⟨f⟩
  have inc (p l : Fin 15) (h : J.Adj p l) : On (f p) (f l) := (f.toHom.map_adj h).2
  have side (p q x l : Fin 15) (h : J.Adj p l ∧ J.Adj q l ∧ J.Adj x l) :
      OnThree (f p) (f q) (f x) (f l) := ⟨inc _ _ h.1, inc _ _ h.2.1, inc _ _ h.2.2⟩
  have hz : On (f Z) (f XY) := diagonal_collinear
    (side A B X AB (by decide)) (side A C Y AC (by decide)) (side A D Z AD (by decide))
    (side B C Z BC (by decide)) (side B D Y BD (by decide)) (side C D X CD (by decide))
    (f.injective.ne (by decide)) (f.injective.ne (by decide)) (f.injective.ne (by decide))
    (inc X XY (by decide)) (inc Y XY (by decide))
  exact f.injective.ne (by decide : XY ≠ YZ) <|
    line_unique (f.injective.ne (by decide : Y ≠ Z)) (inc Y XY (by decide)) hz
      (inc Y YZ (by decide)) (inc Z YZ (by decide))

end Geometry

section Counting

variable (K : Type*) [Field K] [CharP K 2] [Fintype K] [DecidableEq K]

/-- A vertical fiber of candidate neighbors has exactly one element. A loop
gets discarded precisely when `p.1 = 0`. -/
theorem polarity_degree (p : K × K) : (polarity K).degree p =
    if p.1 = 0 then Fintype.card K - 1 else Fintype.card K := by
  let f (b : K) : K × K := (b, p.1 * b - p.2)
  let N := Finset.univ.image f
  have hN (v : K × K) : v ∈ N ↔ On p v := by
    obtain ⟨b, y⟩ := v
    simp only [N, f, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq,
      exists_eq_left, On]
    constructor <;> intro h <;> linear_combination -h
  have hneigh : (polarity K).neighborFinset p = N.erase p := by
    ext v
    rw [mem_neighborFinset, Finset.mem_erase, hN]
    change (p ≠ v ∧ _) ↔ (v ≠ p ∧ _)
    rw [ne_comm]
  have hc : N.card = Fintype.card K := (Finset.card_image_of_injective _
    (show Function.Injective f from fun _ _ h => congrArg Prod.fst h)).trans Finset.card_univ
  have hp : p ∈ N ↔ p.1 = 0 := by
    rw [hN, On, CharTwo.add_self_eq_zero, eq_comm, mul_eq_zero, or_self]
  change ((polarity K).neighborFinset p).card = _
  rw [hneigh]
  split_ifs with h
  · rw [Finset.card_erase_of_mem (hp.mpr h), hc]
  · rw [Finset.erase_eq_of_notMem (fun hmem => h (hp.mp hmem)), hc]

/-- Exact count: twice the number of edges is `q^3 - q`. The `q` deleted
loops are precisely the vertices of first coordinate zero. -/
theorem polarity_edge_count :
    2 * (polarity K).edgeFinset.card + Fintype.card K = Fintype.card K ^ 3 := by
  have h (p : K × K) :
      (polarity K).degree p + (if p.1 = 0 then 1 else 0) = Fintype.card K := by
    rw [polarity_degree]
    split_ifs <;> have := Fintype.card_pos (α := K) <;> omega
  have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset (K × K))) rfl (fun p _ => h p)
  have hdiag : (∑ p : K × K, if p.1 = 0 then 1 else 0 : ℕ) = Fintype.card K := by
    rw [Fintype.sum_prod_type_right]
    simp
  rw [Finset.sum_add_distrib, (polarity K).sum_degrees_eq_twice_card_edges, hdiag] at hsum
  simpa [Fintype.card_prod, pow_succ] using hsum

theorem polarity_card_edges :
    (polarity K).edgeFinset.card = (Fintype.card K ^ 3 - Fintype.card K) / 2 := by
  have h := polarity_edge_count K
  omega

end Counting

/-- Exact finite-field lower bound with no choice of ordering on the field. -/
theorem field_extremalNumber_lower (K : Type*) [Field K] [CharP K 2] [Finite K] :
    Nat.card K ^ 3 ≤ 2 * extremalNumber (Nat.card K ^ 2) J + Nat.card K := by
  classical
  let : Fintype K := Fintype.ofFinite K
  rw [Nat.card_eq_fintype_card]
  have h := card_edgeFinset_le_extremalNumber (J_free_polarity K)
  rw [Fintype.card_prod, ← pow_two] at h
  have hc := polarity_edge_count K
  omega

/-- The `k`-th vertex count in the power-of-two subsequence. -/
abbrev nVerts (k : ℕ) : ℕ := (2 ^ k) ^ 2

/-- Writing `q = 2^k`, a form of `2 ex(q²,J) ≥ q³-q` without natural subtraction. -/
theorem extremalNumber_lower (k : ℕ) :
    (2 ^ k) ^ 3 ≤ 2 * extremalNumber (nVerts k) J + 2 ^ k := by
  by_cases hk : k = 0
  · simp [hk] -- The bound at `q = 1` is trivial; no field of order one is used.
  simpa only [GaloisField.card 2 k hk, nVerts] using field_extremalNumber_lower (GaloisField 2 k)

theorem tendsto_nVerts : Tendsto nVerts atTop atTop := by
  have h : Tendsto (fun k : ℕ => (2 : ℕ) ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  exact (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp h

private lemma size_rpow (k : ℕ) : (nVerts k : ℝ) ^ (3 / 2 : ℝ) = ((2 ^ k : ℕ) : ℝ) ^ 3 := by
  rw [nVerts, Nat.cast_pow, ← Real.rpow_natCast_mul (Nat.cast_nonneg _)]
  norm_num

/-- The error in the leading coefficient is at most `1/(2n)` on this subsequence. -/
theorem extremalNumber_lower_real (k : ℕ) :
    (1 / 2 - 1 / (2 * (nVerts k : ℝ))) * (nVerts k : ℝ) ^ (3 / 2 : ℝ) ≤
      (extremalNumber (nVerts k) J : ℝ) := by
  let q := (2 : ℕ) ^ k
  have hp : 0 < (q : ℝ) := by dsimp [q]; positivity
  have h : (q : ℝ) ^ 3 ≤ 2 * (extremalNumber (nVerts k) J : ℝ) + q := by
    exact_mod_cast extremalNumber_lower k
  rw [size_rpow]
  change (1 / 2 - 1 / (2 * ((q ^ 2 : ℕ) : ℝ))) * (q : ℝ) ^ 3 ≤ _
  rw [Nat.cast_pow]
  have he : (1 / 2 - 1 / (2 * (q : ℝ) ^ 2)) * (q : ℝ) ^ 3 = ((q : ℝ) ^ 3 - q) / 2 := by
    field_simp [hp.ne']
  rw [he]
  linarith only [h]

/-- `ex(n,J) ≥ (1/2-o(1)) n^(3/2)` for `n = (2^k)^2`, in eventual epsilon form. -/
theorem eventually_extremalNumber_lower (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop,
      (1 / 2 - ε) * (nVerts k : ℝ) ^ (3 / 2 : ℝ) ≤ (extremalNumber (nVerts k) J : ℝ) := by
  have ht : Tendsto (fun k : ℕ => (nVerts k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_nVerts
  have h0 : Tendsto (fun k : ℕ => (1 / 2 : ℝ) / (nVerts k : ℝ)) atTop (𝓝 0) :=
    ht.const_div_atTop _
  filter_upwards [h0.eventually_lt_const hε] with k hk
  have he := extremalNumber_lower_real k
  rw [← div_div] at he
  exact le_trans (mul_le_mul_of_nonneg_right (sub_le_sub_left hk.le _) (by positivity)) he

end Fano713

#print axioms Fano713.J_isBipartite
#print axioms Fano713.J_card_edges
#print axioms Fano713.diagonal_sum_eq_two_smul
#print axioms Fano713.homogeneous_diagonal_identity
#print axioms Fano713.diagonal_det_eq_zero
#print axioms Fano713.diagonal_collinear
#print axioms Fano713.J_free_polarity
#print axioms Fano713.polarity_degree
#print axioms Fano713.polarity_card_edges
#print axioms Fano713.field_extremalNumber_lower
#print axioms Fano713.extremalNumber_lower
#print axioms Fano713.extremalNumber_lower_real
#print axioms Fano713.eventually_extremalNumber_lower
