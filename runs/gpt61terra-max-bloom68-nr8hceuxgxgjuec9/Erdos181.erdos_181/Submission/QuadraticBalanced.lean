import Submission.Quadratic
import Submission.Partial

/-!
# A sharper quadratic bound for hypercube Ramsey numbers

This independent partial result proves `2 R(Q_n) ≤ 5 * 4^n` for all `n`,
using the two equally sized color classes of positive-dimensional cubes.
It does not prove the conjectured uniform linear bound and does not import
`Submission.Spec`.

The graph embedding bounds both sides by `m = 2^(n-1)`. A strengthened
first-moment estimate weights bad tuples by a falling-factorial tangent,
instead of losing a factor equal to the full host size. Dimensions 0 and 1
use their exact Ramsey numbers. Dimensions 2–6 use the full discrete
factorial derivative, while larger dimensions use a simpler tangent. All
graph copies are injective and non-induced.
-/

namespace Erdos181Balanced

open Finset SimpleGraph Erdos181Density Erdos181Quadratic
open scoped BigOperators

noncomputable section

open Classical in
/-- Graph form of the few-bad-tuples embedding lemma; the two images land in
opposite halves of the host. -/
theorem embed_graph_few_bad_balanced {V : Type*} [Fintype V] {N : ℕ}
    (G : SimpleGraph V) (C : SimpleGraph (Fin (N + N)))
    (r m t : ℕ) (T : Fin t → Fin N)
    (c : G.Coloring (Fin 2))
    (hcardA : Fintype.card {v // c v = 0} ≤ m)
    (hcardB : Fintype.card {v // c v ≠ 0} ≤ m)
    (hdegree : ∀ v, G.degree v ≤ r)
    (hU : m + r ≤ (sample (crossRel C) T).card)
    (hbad : m * (badSample (crossRel C) m (r := r) T).card <
      (sample (crossRel C) T).card.descFactorial r) : G.IsContained C := by
  classical
  let A := {v : V // c v = 0}
  let B := {v : V // c v ≠ 0}
  let P : A → B → Prop := fun a b => G.Adj a.val b.val
  have hcardA' : Fintype.card A + r ≤ (sample (crossRel C) T).card :=
    (Nat.add_le_add_right hcardA r).trans hU
  have hP : ∀ b : B, (univ.filter (fun a : A => P a b)).card ≤ r := by
    intro b
    let S : Finset A := univ.filter (fun a : A => P a b)
    have himage : (S.image (fun a => a.val)) ⊆ G.neighborFinset b.val := by
      intro v hv
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
      have hadj : G.Adj a.val b.val := (Finset.mem_filter.mp ha).2
      exact (G.mem_neighborFinset b.val a.val).2 hadj.symm
    calc
      (univ.filter (fun a : A => P a b)).card = (S.image (fun a => a.val)).card :=
        (Finset.card_image_of_injective S Subtype.val_injective).symm
      _ ≤ (G.neighborFinset b.val).card := Finset.card_le_card himage
      _ = G.degree b.val := rfl
      _ ≤ r := hdegree b.val
  obtain ⟨f, g, hfinj, hfU, hginj, hpres⟩ :=
    embed_relation_few_bad P (crossRel C) m r t T hcardA' hcardB hP hbad
  let phi : V → Fin N ⊕ Fin N := fun v =>
    if hv : c v = 0 then Sum.inl (f ⟨v, hv⟩) else Sum.inr (g ⟨v, hv⟩)
  have hphiinj : Function.Injective phi := by
    intro x y heq
    dsimp [phi] at heq
    by_cases hx : c x = 0 <;> by_cases hy : c y = 0
    · simp only [dif_pos hx, dif_pos hy, Sum.inl.injEq] at heq
      exact congrArg Subtype.val (hfinj heq)
    · simp [hx, hy] at heq
    · simp [hx, hy] at heq
    · simp only [dif_neg hx, dif_neg hy, Sum.inr.injEq] at heq
      exact congrArg Subtype.val (hginj heq)
  refine ⟨{toHom := {toFun := fun v => finSumFinEquiv (phi v), map_rel' := ?_}, injective' := finSumFinEquiv.injective.comp hphiinj}⟩
  intro x y hxy
  have hcol : c x ≠ c y := c.valid hxy
  have hc1 : ∀ z : Fin 2, z ≠ 0 → z = 1 := by
    intro z hz
    fin_cases z <;> simp_all
  have hcross : (c x = 0 ∧ c y ≠ 0) ∨ (c x ≠ 0 ∧ c y = 0) := by
    by_cases hx : c x = 0
    · exact Or.inl ⟨hx, by intro hy; exact hcol (hx.trans hy.symm)⟩
    · by_cases hy : c y = 0
      · exact Or.inr ⟨hx, hy⟩
      · exact (hcol ((hc1 _ hx).trans (hc1 _ hy).symm)).elim
  rcases hcross with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · have hh := hpres ⟨x, hx⟩ ⟨y, hy⟩ hxy
    simpa [phi, hx, hy, crossRel, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right] using hh
  · have hh := (hpres ⟨y, hy⟩ ⟨x, hx⟩ hxy.symm).symm
    simpa [phi, hx, hy, crossRel, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right] using hh


/-- Restricting a single color class of a positive-dimensional cube to all
but one coordinate is injective: two different vertices with the same tail
are adjacent. -/
theorem cube_color_class_le (d : ℕ) (c : (hypercube (d + 1)).Coloring (Fin 2))
    (b : Fin 2) : Fintype.card {u // c u = b} ≤ 2 ^ d := by
  classical
  let tail : {u : Fin (d + 1) → Bool // c u = b} → (Fin d → Bool) :=
    fun u j => u.val j.succ
  have hinj : Function.Injective tail := by
    intro x y h
    apply Subtype.ext
    have heval : ∀ j : Fin d, x.val j.succ = y.val j.succ := fun j => congrFun h j
    have hfirst : x.val 0 = y.val 0 := by
      by_contra hne
      have hdiff : (univ.filter fun i : Fin (d + 1) => x.val i ≠ y.val i) = {0} := by
        ext i
        simp only [mem_filter, mem_univ, true_and, mem_singleton]
        refine Fin.cases ?_ (fun j => ?_) i
        · simp [hne]
        · simp [heval]
      have hadj : (hypercube (d + 1)).Adj x.val y.val := by
        simp only [hypercube_adj, hdiff, card_singleton]
      exact c.valid hadj (x.property.trans y.property.symm)
    funext i
    exact Fin.cases hfirst heval i
  simpa [tail, Fintype.card_fun] using Fintype.card_le_of_injective tail hinj

/-- In a 2-coloring, each of the two cube parts has at most half the vertices. -/
theorem cube_color_classes_le (d : ℕ) (c : (hypercube (d + 1)).Coloring (Fin 2)) :
    Fintype.card {u // c u = 0} ≤ 2 ^ d ∧
    Fintype.card {u // c u ≠ 0} ≤ 2 ^ d := by
  classical
  refine ⟨cube_color_class_le d c 0, ?_⟩
  let f : {u // c u ≠ 0} → {u // c u = 1} := fun u => ⟨u.val, by
    have h := u.property
    have hh : ∀ z : Fin 2, z ≠ 0 → z = 1 := by
      intro z hz
      fin_cases z <;> simp_all
    exact hh _ h⟩
  have hinj : Function.Injective f := by
    intro x y h
    have hv : x.val = y.val := congrArg (fun z : {u // c u = 1} => z.val) h
    exact Subtype.ext hv
  exact (Fintype.card_le_of_injective f hinj).trans (cube_color_class_le d c 1)


/-- In every proper two-coloring of a positive-dimensional cube, each color
class has exactly half of all vertices. -/
theorem cube_color_classes_card (d : ℕ) (c : (hypercube (d + 1)).Coloring (Fin 2)) :
    Fintype.card {u // c u = 0} = 2 ^ d ∧
    Fintype.card {u // c u ≠ 0} = 2 ^ d := by
  classical
  obtain ⟨hA, hB⟩ := cube_color_classes_le d c
  have hcompl := Fintype.card_subtype_compl (fun u : Fin (d + 1) → Bool => c u = 0)
  have htotal : Fintype.card (Fin (d + 1) → Bool) = 2 * 2 ^ d := by
    simp [pow_succ, Nat.mul_comm]
  rw [htotal] at hcompl
  have hcompl' : Fintype.card {u // c u ≠ 0} =
      2 * 2 ^ d - Fintype.card {u // c u = 0} := hcompl
  omega

/-- Size of either part of a positive-dimensional cube. -/
def cubePartSize (n : ℕ) : ℕ := 2 ^ (n - 1)

/-
## A sharper first-moment argument

The earlier weighted first moment used the entire host size as an upper
bound for the sample size.  Instead, the falling factorial grows at least
linearly beyond a prescribed sample threshold.  Weighting by that tangent
removes a whole factor of the host size in the bad-tuple term.
-/

/-- A useful linear lower bound on the number of injective `r`-tuples. -/
lemma descFactorial_tangent (a u r : ℕ) (hr : 0 < r) (ha : r - 1 ≤ a)
    (hau : a ≤ u) :
    a.descFactorial (r - 1) * (u - a) ≤ u.descFactorial r := by
  have hsub : u - a ≤ u - (r - 1) := Nat.sub_le_sub_left ha u
  have hfact : a.descFactorial (r - 1) ≤ u.descFactorial (r - 1) :=
    Nat.descFactorial_le (r - 1) hau
  calc
    _ ≤ u.descFactorial (r - 1) * (u - (r - 1)) := Nat.mul_le_mul hfact hsub
    _ = (u - (r - 1)) * u.descFactorial (r - 1) := by ring
    _ = u.descFactorial (r - 1 + 1) := (Nat.descFactorial_succ _ _).symm
    _ = u.descFactorial r := by congr 1; omega


/-- The discrete derivative of a falling factorial. -/
lemma descFactorial_step (u r : ℕ) (hr : 0 < r) :
    (u + 1).descFactorial r = u.descFactorial r + r * u.descFactorial (r - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  simp only [Nat.succ_sub_one, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.choose_succ_succ, Nat.factorial_succ]
  simp only [Nat.succ_eq_add_one]
  ring

lemma descFactorial_tangent_strong (a u r : ℕ) (hr : 0 < r) (hau : a ≤ u) :
    (r * a.descFactorial (r - 1)) * (u - a) ≤ u.descFactorial r := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hau
  induction d with
  | zero => simp
  | succ d ih =>
    have hmono : a.descFactorial (r - 1) ≤ (a + d).descFactorial (r - 1) :=
      Nat.descFactorial_le (r - 1) (Nat.le_add_right _ _)
    have hnext := Nat.mul_le_mul_left r hmono
    calc
      (r * a.descFactorial (r - 1)) * (a + (d + 1) - a) =
          (r * a.descFactorial (r - 1)) * (a + d - a) + r * a.descFactorial (r - 1) := by
            simp only [Nat.add_sub_cancel_left]
            ring
      _ ≤ (a + d).descFactorial r + r * (a + d).descFactorial (r - 1) :=
        Nat.add_le_add (ih (Nat.le_add_right _ _)) hnext
      _ = (a + (d + 1)).descFactorial r := by
        simpa only [Nat.add_assoc] using (descFactorial_step (a + d) r hr).symm


open Classical in
/-- An efficient first-moment form of DRC.  The falling-factorial tangent
avoids the host-size loss in the usual simultaneous first-moment argument. -/
theorem exists_sample_few_bad_weighted {X Y : Type*} [Fintype X] [Fintype Y]
    (R : X → Y → Prop) (a m r t q : ℕ)
    (htangent : ∀ u, a ≤ u → q * (u - a) ≤ u.descFactorial r)
    (hnum : q * a * Fintype.card Y ^ t + m * (Fintype.card X ^ r * m ^ t) <
        q * ∑ x : X, ((univ.filter (R x) : Finset Y).card) ^ t) :
    ∃ T : Fin t → Y, a < (sample R T).card ∧
      m * (badSample R m (r := r) T).card < (sample R T).card.descFactorial r := by
  classical
  by_contra hnone
  have hall : ∀ T : Fin t → Y,
      q * (sample R T).card ≤ q * a + m * (badSample R m (r := r) T).card := by
    intro T
    let u := (sample R T).card
    by_cases hU : a < u
    · have hbad : u.descFactorial r ≤ m * (badSample R m (r := r) T).card := by
        apply Nat.le_of_not_gt
        intro hgood
        apply hnone
        exact ⟨T, hU, hgood⟩
      have hbnd : q * (u - a) ≤ u.descFactorial r := htangent u hU.le
      have hsplit : q * u = q * a + q * (u - a) := by
        have he : a + (u - a) = u := Nat.add_sub_of_le hU.le
        calc
          q * u = q * (a + (u - a)) := congrArg (fun z => q * z) he.symm
          _ = _ := by rw [Nat.mul_add]
      change q * u ≤ _
      rw [hsplit]
      exact Nat.add_le_add_left (hbnd.trans hbad) _
    · have hUa : u ≤ a := Nat.le_of_not_gt hU
      exact (Nat.mul_le_mul_left q hUa).trans (Nat.le_add_right _ _)
  have hsum : q * (∑ T : Fin t → Y, (sample R T).card) ≤
      q * a * Fintype.card Y ^ t +
        m * ∑ T : Fin t → Y, (badSample R m (r := r) T).card := by
    calc
      _ = ∑ T : Fin t → Y, q * (sample R T).card := by rw [Finset.mul_sum]
      _ ≤ ∑ T : Fin t → Y, (q * a + m * (badSample R m (r := r) T).card) :=
        Finset.sum_le_sum (fun T _ => hall T)
      _ = _ := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
        ring
  have hsum' := hsum.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left m (sum_badSample_le R m r t)) _)
  rw [sum_sample_eq R t] at hsum'
  exact (not_le_of_gt hnum) hsum'


open Classical in
/-- DRC with the basic falling-factorial tangent. -/
theorem exists_sample_few_bad_factorial {X Y : Type*} [Fintype X] [Fintype Y]
    (R : X → Y → Prop) (a m r t : ℕ) (hr : 0 < r) (ha : r - 1 ≤ a)
    (hnum : let q := a.descFactorial (r - 1)
      q * a * Fintype.card Y ^ t + m * (Fintype.card X ^ r * m ^ t) <
        q * ∑ x : X, ((univ.filter (R x) : Finset Y).card) ^ t) :
    ∃ T : Fin t → Y, a < (sample R T).card ∧
      m * (badSample R m (r := r) T).card < (sample R T).card.descFactorial r :=
  exists_sample_few_bad_weighted R a m r t (a.descFactorial (r - 1))
    (fun u hu => descFactorial_tangent a u r hr ha hu) hnum

open Classical in
/-- Generic graph embedding from the scaled first-moment numerical condition.
Both parts of the bipartite graph are bounded separately by `m`. -/
theorem half_dense_graph_contains_of_scaled_weighted {V : Type*} [Fintype V]
    (G : SimpleGraph V) (N m r t a q : ℕ) (hN : 0 < N)
    (htangent : ∀ u, a ≤ u → q * (u - a) ≤ u.descFactorial r)
    (hsize : m + r ≤ a + 1)
    (hnum : 2 ^ t * (q * a * N ^ t + m * (N ^ r * m ^ t)) < q * N * N ^ t)
    (C : SimpleGraph (Fin (N + N)))
    (hdense : N * N ≤ 2 * ∑ x, ((univ.filter (crossRel C x) : Finset (Fin N)).card))
    (c : G.Coloring (Fin 2))
    (hcardA : Fintype.card {v // c v = 0} ≤ m)
    (hcardB : Fintype.card {v // c v ≠ 0} ≤ m)
    (hdegree : ∀ v, G.degree v ≤ r) : G.IsContained C := by
  classical
  have hpower := half_dense_power_sum N t hN (crossRel C) hdense
  have hupper : q * N * N ^ t ≤
      2 ^ t * (q * ∑ x : Fin N, ((univ.filter (crossRel C x) : Finset (Fin N)).card) ^ t) := by
    calc
      _ = q * (N * N ^ t) := by ring
      _ ≤ q * (2 ^ t * ∑ x : Fin N,
          ((univ.filter (crossRel C x) : Finset (Fin N)).card) ^ t) := Nat.mul_le_mul_left q hpower
      _ = _ := by ring
  have hnum' : q * a * Fintype.card (Fin N) ^ t +
      m * (Fintype.card (Fin N) ^ r * m ^ t) <
      q * ∑ x : Fin N, ((univ.filter (crossRel C x) : Finset (Fin N)).card) ^ t := by
    have hscaled : 2 ^ t * (q * a * N ^ t + m * (N ^ r * m ^ t)) <
        2 ^ t * (q * ∑ x : Fin N,
          ((univ.filter (crossRel C x) : Finset (Fin N)).card) ^ t) := hnum.trans_le hupper
    have hh := Nat.lt_of_mul_lt_mul_left hscaled
    simpa using hh
  obtain ⟨T, hU, hbad⟩ := exists_sample_few_bad_weighted (crossRel C) a m r t q htangent hnum'
  have hU' : m + r ≤ (sample (crossRel C) T).card := hsize.trans (by omega)
  exact embed_graph_few_bad_balanced G C r m t T c hcardA hcardB hdegree hU' hbad


open Classical in
/-- The basic-tangent version of the graph embedding. -/
theorem half_dense_graph_contains_of_scaled_numeric {V : Type*} [Fintype V]
    (G : SimpleGraph V) (N m r t a : ℕ) (hN : 0 < N) (hr : 0 < r)
    (ha : r - 1 ≤ a) (hsize : m + r ≤ a + 1)
    (hnum : let q := a.descFactorial (r - 1)
      2 ^ t * (q * a * N ^ t + m * (N ^ r * m ^ t)) < q * N * N ^ t)
    (C : SimpleGraph (Fin (N + N)))
    (hdense : N * N ≤ 2 * ∑ x, ((univ.filter (crossRel C x) : Finset (Fin N)).card))
    (c : G.Coloring (Fin 2))
    (hcardA : Fintype.card {v // c v = 0} ≤ m)
    (hcardB : Fintype.card {v // c v ≠ 0} ≤ m)
    (hdegree : ∀ v, G.degree v ≤ r) : G.IsContained C :=
  half_dense_graph_contains_of_scaled_weighted G N m r t a (a.descFactorial (r - 1)) hN
    (fun u hu => descFactorial_tangent a u r hr ha hu) hsize hnum C hdense c hcardA hcardB hdegree

open Classical in
/-- The two-color version with an arbitrary valid factorial tangent weight. -/
theorem balanced_graph_monochromatic_of_scaled_weighted {V : Type*} [Fintype V]
    (G : SimpleGraph V) (N m r t a q : ℕ) (hN : 0 < N)
    (htangent : ∀ u, a ≤ u → q * (u - a) ≤ u.descFactorial r)
    (hsize : m + r ≤ a + 1)
    (hnum : 2 ^ t * (q * a * N ^ t + m * (N ^ r * m ^ t)) < q * N * N ^ t)
    (c : G.Coloring (Fin 2))
    (hcardA : Fintype.card {v // c v = 0} ≤ m)
    (hcardB : Fintype.card {v // c v ≠ 0} ≤ m)
    (hdegree : ∀ v, G.degree v ≤ r) :
    ∀ C : SimpleGraph (Fin (N + N)), G.IsContained C ∨ G.IsContained Cᶜ := by
  classical
  intro C
  let R : Fin N → Fin N → Prop := crossRel C
  rcases relation_or_complement_half_dense N R with hR | hR
  · left
    exact half_dense_graph_contains_of_scaled_weighted G N m r t a q hN htangent hsize hnum
      C hR c hcardA hcardB hdegree
  · have hR' : N * N ≤ 2 * ∑ x : Fin N,
        (univ.filter (crossRel Cᶜ x) : Finset (Fin N)).card := by
      rw [crossRel_compl]
      simpa only [R] using hR
    right
    exact half_dense_graph_contains_of_scaled_weighted G N m r t a q hN htangent hsize hnum
      Cᶜ hR' c hcardA hcardB hdegree


open Classical in
/-- Either color works in a complete two-coloring under the scaled condition. -/
theorem balanced_graph_monochromatic_of_scaled_numeric {V : Type*} [Fintype V]
    (G : SimpleGraph V) (N m r t a : ℕ) (hN : 0 < N) (hr : 0 < r)
    (ha : r - 1 ≤ a) (hsize : m + r ≤ a + 1)
    (hnum : let q := a.descFactorial (r - 1)
      2 ^ t * (q * a * N ^ t + m * (N ^ r * m ^ t)) < q * N * N ^ t)
    (c : G.Coloring (Fin 2))
    (hcardA : Fintype.card {v // c v = 0} ≤ m)
    (hcardB : Fintype.card {v // c v ≠ 0} ≤ m)
    (hdegree : ∀ v, G.degree v ≤ r) :
    ∀ C : SimpleGraph (Fin (N + N)), G.IsContained C ∨ G.IsContained Cᶜ := by
  classical
  intro C
  let R : Fin N → Fin N → Prop := crossRel C
  rcases relation_or_complement_half_dense N R with hR | hR
  · left
    exact half_dense_graph_contains_of_scaled_numeric G N m r t a hN hr ha hsize hnum
      C hR c hcardA hcardB hdegree
  · have hR' : N * N ≤ 2 * ∑ x : Fin N,
        (univ.filter (crossRel Cᶜ x) : Finset (Fin N)).card := by
      rw [crossRel_compl]
      simpa only [R] using hR
    right
    exact half_dense_graph_contains_of_scaled_numeric G N m r t a hN hr ha hsize hnum
      Cᶜ hR' c hcardA hcardB hdegree


/-- The DRC calculation for dimensions at least seven, with host side `5m²`.
The finite cases seven and eight are checked exactly. -/
lemma five_scaled_numeric (n : ℕ) (hn : 7 ≤ n) :
    let m := cubePartSize n
    let N := 5 * (m * m)
    let a := m + n - 1
    let t := n + 1
    let q := a.descFactorial (n - 1)
    2 ^ t * (q * a * N ^ t + m * (N ^ n * m ^ t)) < q * N * N ^ t := by
  by_cases hseven : n = 7
  · subst n
    norm_num [cubePartSize, Nat.descFactorial_succ]
  by_cases height : n = 8
  · subst n
    norm_num [cubePartSize, Nat.descFactorial_succ]
  have hn9 : 9 ≤ n := by omega
  dsimp only
  let m := cubePartSize n
  let N := 5 * (m * m)
  let a := m + n - 1
  let t := n + 1
  let q := a.descFactorial (n - 1)
  change 2 ^ t * (q * a * N ^ t + m * (N ^ n * m ^ t)) < q * N * N ^ t
  have hmpos : 0 < m := by dsimp [m, cubePartSize]; positivity
  have hdim : n - 5 ≤ 2 ^ (n - 6) := by
    have h := dim_le_half_card (n - 5) (by omega)
    have he : n - 5 - 1 = n - 6 := by omega
    rw [he] at h
    exact h
  have hpow8 : 8 ≤ 2 ^ (n - 6) := by
    calc
      _ = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ (n - 6) := Nat.pow_le_pow_right (by decide) (by omega)
  have hm : m = 32 * 2 ^ (n - 6) := by
    dsimp [m, cubePartSize]
    rw [show n - 1 = n - 6 + 5 by omega, pow_add]
    norm_num
    ring
  have ha : 20 * a ≤ 21 * m := by
    dsimp [a]
    omega
  have hq : m ^ (n - 1) < q := by
    have hbase : m + 1 ≤ a + 1 - (n - 1) := by dsimp [a]; omega
    have hpow : m ^ (n - 1) < (m + 1) ^ (n - 1) :=
      Nat.pow_lt_pow_left (by omega) (by omega)
    exact hpow.trans_le ((Nat.pow_le_pow_left hbase _).trans (Nat.pow_sub_le_descFactorial a _))
  have hmpow : m ^ n = m * m ^ (n - 1) := by
    calc
      _ = m ^ (n - 1 + 1) := by congr 1; omega
      _ = _ := by rw [pow_succ]; ring
  have hfirst : (4 * m) * q * a * N ≤ (21 * (m * m * m * m)) * q := by
    calc
      _ = (m * m * m) * q * (20 * a) := by dsimp [N]; ring
      _ ≤ (m * m * m) * q * (21 * m) := Nat.mul_le_mul_left _ ha
      _ = _ := by ring
  have hsecond : (4 * m) * (m * m ^ t) < (4 * (m * m * m * m)) * q := by
    calc
      _ = (4 * (m * m * m * m)) * m ^ (n - 1) := by
        dsimp [t]
        rw [pow_succ, hmpow]
        ring
      _ < _ := Nat.mul_lt_mul_of_pos_left hq (by positivity)
  have hquot : (4 * m) * (q * a * N + m * m ^ t) < q * N * N := by
    calc
      _ = (4 * m) * q * a * N + (4 * m) * (m * m ^ t) := by ring
      _ < (21 * (m * m * m * m)) * q + (4 * (m * m * m * m)) * q :=
        Nat.add_lt_add_of_le_of_lt hfirst hsecond
      _ = q * N * N := by dsimp [N]; ring
  have htwo : 2 ^ t = 4 * m := by
    dsimp [t, m, cubePartSize]
    rw [pow_succ, half_cube_card n (by omega)]
    ring
  have hN : 0 < N := by dsimp [N]; positivity
  rw [htwo]
  calc
    _ = ((4 * m) * (q * a * N + m * m ^ t)) * N ^ n := by
      dsimp [t]
      rw [pow_succ]
      ring
    _ < (q * N * N) * N ^ n := Nat.mul_lt_mul_of_pos_right hquot (by positivity)
    _ = q * N * N ^ t := by dsimp [t]; rw [pow_succ]; ring

/-- A monochromatic cube exists when each host side has size `5m²`, for
`n ≥ 7`. -/
theorem cube_ramsey_witness_five (n : ℕ) (hn : 7 ≤ n) :
    ∀ C : SimpleGraph (Fin (5 * (cubePartSize n * cubePartSize n) +
      5 * (cubePartSize n * cubePartSize n))),
      (hypercube n).IsContained C ∨ (hypercube n).IsContained Cᶜ := by
  classical
  let m := cubePartSize n
  let N := 5 * (m * m)
  let a := m + n - 1
  let t := n + 1
  have hmpos : 0 < m := by dsimp [m, cubePartSize]; positivity
  have hN : 0 < N := by dsimp [N]; positivity
  have ha : n - 1 ≤ a := by dsimp [a]; omega
  have hsize : m + n ≤ a + 1 := by dsimp [a]; omega
  have hnum : let q := a.descFactorial (n - 1)
      2 ^ t * (q * a * N ^ t + m * (N ^ n * m ^ t)) < q * N * N ^ t := by
    simpa [N, m, a, t] using five_scaled_numeric n hn
  obtain ⟨c⟩ := cube_bipartite n
  have hclasses : Fintype.card {v // c v = 0} ≤ m ∧
      Fintype.card {v // c v ≠ 0} ≤ m := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    simpa [m, cubePartSize] using cube_color_classes_le d c
  apply balanced_graph_monochromatic_of_scaled_numeric (hypercube n) N m n t a
    hN (by omega) ha hsize hnum c hclasses.1 hclasses.2
  intro v
  rw [cube_degree n v]


/-- Parameters for the remaining small dimensions in the factor-5/2 bound. -/
def smallFiveSampleLength (n : ℕ) : ℕ := if n ≤ 5 then n else n + 1

def smallFiveTarget (n : ℕ) : ℕ :=
  if n = 5 then 23 else cubePartSize n + n - 1

/-- Exact finite-dimensional arithmetic for the stronger tangent. -/
lemma five_small_scaled_numeric (n : ℕ) (hn2 : 2 ≤ n) (hn6 : n ≤ 6) :
    let m := cubePartSize n
    let N := 5 * (m * m)
    let a := smallFiveTarget n
    let t := smallFiveSampleLength n
    let q := n * a.descFactorial (n - 1)
    2 ^ t * (q * a * N ^ t + m * (N ^ n * m ^ t)) < q * N * N ^ t := by
  interval_cases n <;>
    norm_num [cubePartSize, smallFiveTarget, smallFiveSampleLength, Nat.descFactorial_succ]

/-- A monochromatic cube exists on the same host size in dimensions 2–6;
the full discrete-derivative tangent makes these cases possible. -/
theorem cube_ramsey_witness_five_small (n : ℕ) (hn2 : 2 ≤ n) (hn6 : n ≤ 6) :
    ∀ C : SimpleGraph (Fin (5 * (cubePartSize n * cubePartSize n) +
      5 * (cubePartSize n * cubePartSize n))),
      (hypercube n).IsContained C ∨ (hypercube n).IsContained Cᶜ := by
  classical
  let m := cubePartSize n
  let N := 5 * (m * m)
  let a := smallFiveTarget n
  let t := smallFiveSampleLength n
  let q := n * a.descFactorial (n - 1)
  have hmpos : 0 < m := by dsimp [m, cubePartSize]; positivity
  have hN : 0 < N := by dsimp [N]; positivity
  have hsize : m + n ≤ a + 1 := by
    dsimp [m, a]
    interval_cases n <;> norm_num [cubePartSize, smallFiveTarget]
  have htangent : ∀ u, a ≤ u → q * (u - a) ≤ u.descFactorial n := by
    intro u hu
    exact descFactorial_tangent_strong a u n (by omega) hu
  have hnum : 2 ^ t * (q * a * N ^ t + m * (N ^ n * m ^ t)) < q * N * N ^ t := by
    simpa [N, m, a, t, q] using five_small_scaled_numeric n hn2 hn6
  obtain ⟨c⟩ := cube_bipartite n
  have hclasses : Fintype.card {v // c v = 0} ≤ m ∧
      Fintype.card {v // c v ≠ 0} ≤ m := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    simpa [m, cubePartSize] using cube_color_classes_le d c
  apply balanced_graph_monochromatic_of_scaled_weighted (hypercube n) N m n t a q
    hN htangent hsize hnum c hclasses.1 hclasses.2
  intro v
  rw [cube_degree n v]

/-- For `n ≥ 7`, the bound improves further to `R(Q_n) ≤ (5/2) 4^n`.
The statement is written without division, over natural numbers. -/
theorem two_mul_cube_ramsey_le_five_four_pow_of_seven_le (n : ℕ) (hn : 7 ≤ n) :
    2 * diagonalGraphRamsey (hypercube n) ≤ 5 * 4 ^ n := by
  let m := cubePartSize n
  let N := 5 * (m * m)
  have hramsey : diagonalGraphRamsey (hypercube n) ≤ N + N :=
    Nat.sInf_le (cube_ramsey_witness_five n hn)
  have he : 4 ^ n = (2 ^ n) * (2 ^ n) := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, mul_pow]
  have htotal : 2 * (N + N) = 5 * 4 ^ n := by
    rw [he, half_cube_card n (by omega)]
    dsimp [N, m, cubePartSize]
    ring
  simpa only [htotal] using Nat.mul_le_mul_left 2 hramsey

/-- An integer-valued version of the sharper large-dimension bound. -/
theorem cube_ramsey_le_five_halves_four_pow_of_seven_le (n : ℕ) (hn : 7 ≤ n) :
    diagonalGraphRamsey (hypercube n) ≤ (5 * 4 ^ n) / 2 := by
  have h := two_mul_cube_ramsey_le_five_four_pow_of_seven_le n hn
  omega


/-- The strengthened tangent handles the finitely many small cases, giving
`2 R(Q_n) ≤ 5 · 4^n` in every dimension. -/
theorem two_mul_cube_ramsey_le_five_four_pow (n : ℕ) :
    2 * diagonalGraphRamsey (hypercube n) ≤ 5 * 4 ^ n := by
  by_cases hzero : n = 0
  · subst n
    rw [Erdos181Partial.cube_zero_ramsey]
    norm_num
  by_cases hone : n = 1
  · subst n
    rw [Erdos181Partial.cube_one_ramsey]
    norm_num
  by_cases hn7 : 7 ≤ n
  · exact two_mul_cube_ramsey_le_five_four_pow_of_seven_le n hn7
  have hn2 : 2 ≤ n := by omega
  have hn6 : n ≤ 6 := by omega
  let m := cubePartSize n
  let N := 5 * (m * m)
  have hramsey : diagonalGraphRamsey (hypercube n) ≤ N + N :=
    Nat.sInf_le (cube_ramsey_witness_five_small n hn2 hn6)
  have he : 4 ^ n = (2 ^ n) * (2 ^ n) := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, mul_pow]
  have htotal : 2 * (N + N) = 5 * 4 ^ n := by
    rw [he, half_cube_card n (by omega)]
    dsimp [N, m, cubePartSize]
    ring
  simpa only [htotal] using Nat.mul_le_mul_left 2 hramsey

/-- Uniform unconditional improvement: `R(Q_n) ≤ (5/2) 4^n`. -/
theorem cube_ramsey_le_five_halves_four_pow (n : ℕ) :
    diagonalGraphRamsey (hypercube n) ≤ (5 * 4 ^ n) / 2 := by
  have h := two_mul_cube_ramsey_le_five_four_pow n
  omega

/-- Equivalent coloring statement for all dimensions. -/
theorem cube_ramsey_witness_five_halves (n : ℕ) :
    ∀ C : SimpleGraph (Fin ((5 * 4 ^ n) / 2)),
      (hypercube n).IsContained C ∨ (hypercube n).IsContained Cᶜ :=
  (Erdos181Partial.diag_le_iff_property _ _).mp (cube_ramsey_le_five_halves_four_pow n)

/-- The new host bound is strictly smaller than the old factor-16 bound. -/
theorem five_halves_lt_sixteen_four_pow (n : ℕ) :
    (5 * 4 ^ n) / 2 < 16 * 4 ^ n := by
  have hp : 0 < 4 ^ n := by positivity
  omega


/-- The Ramsey number itself is strictly below the old factor-16 bound. -/
theorem cube_ramsey_lt_sixteen_four_pow (n : ℕ) :
    diagonalGraphRamsey (hypercube n) < 16 * 4 ^ n :=
  (cube_ramsey_le_five_halves_four_pow n).trans_lt (five_halves_lt_sixteen_four_pow n)

/-- The factor-four bound from the original request follows from the
stronger factor-5/2 bound. -/
theorem cube_ramsey_le_four_four_pow (n : ℕ) :
    diagonalGraphRamsey (hypercube n) ≤ 4 * 4 ^ n := by
  have h := two_mul_cube_ramsey_le_five_four_pow n
  omega

/-- A factor-three form of the same bound. -/
theorem cube_ramsey_le_three_four_pow (n : ℕ) :
    diagonalGraphRamsey (hypercube n) ≤ 3 * 4 ^ n := by
  have h := two_mul_cube_ramsey_le_five_four_pow n
  omega

#print axioms cube_color_classes_card
#print axioms exists_sample_few_bad_factorial
#print axioms cube_ramsey_le_three_four_pow
#print axioms cube_ramsey_le_four_four_pow
#print axioms cube_ramsey_le_five_halves_four_pow
#print axioms cube_ramsey_lt_sixteen_four_pow
#print axioms cube_ramsey_witness_five_halves

end
end Erdos181Balanced
