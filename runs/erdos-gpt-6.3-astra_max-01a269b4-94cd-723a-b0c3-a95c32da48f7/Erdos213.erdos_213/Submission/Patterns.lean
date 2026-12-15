import Submission.Blocks

/-!
# Avoiding prescribed relations among distances

A product pigeonhole argument allows us to exclude any finite collection of
nontrivial affine-linear relations on the distances of a subconfiguration,
or separately on their squares or on their logarithms.
-/

open EuclideanGeometry
namespace Erdos213

/-- A finite product Ramsey lemma with three choices in each part. -/
lemma color_grid (C : Type) [Fintype C] (n : ℕ) :
    ∃ L : ℕ, ∀ col : (Fin n → Fin L) → C, ∃ e : Fin n → (Fin 3 ↪ Fin L),
      ∀ x : Fin n → Fin 3, col (fun i => e i (x i)) = col (fun i => e i 0) := by
  classical
  induction n with
  | zero =>
    refine ⟨0, fun col => ⟨Fin.elim0, fun x => congrArg col ?_⟩⟩
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    obtain ⟨K, hK⟩ := ih
    let L := K + Fintype.card ((Fin n → Fin K) → C) * 3 + 1
    obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le (α := Fin K) (β := Fin L)
      (by simp only [Fintype.card_fin]; unfold L; omega)
    refine ⟨L, fun col => ?_⟩
    let c (a : Fin L) (x : Fin n → Fin K) := col (Fin.cons a (fun i => g (x i)))
    obtain ⟨b, hb⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card c (n := 3)
      (by rw [Fintype.card_fin]; unfold L; omega)
    let U := Finset.univ.filter (fun a => c a = b)
    obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le (α := Fin 3) (β := ↥U) (by
      rw [Fintype.card_fin, Fintype.card_coe]; exact hb.le)
    let j' : Fin 3 ↪ Fin L := j.trans (Function.Embedding.subtype _)
    have hj (a : Fin 3) : c (j' a) = b := (Finset.mem_filter.mp (j a).2).2
    obtain ⟨e, he⟩ := hK b
    let u : Fin (n+1) → (Fin 3 ↪ Fin L) := Fin.cons j' (fun i => (e i).trans g)
    have eq (x : Fin (n+1) → Fin 3) :
        col (fun i => u i (x i)) = b (fun i => e i (x i.succ)) := by
      rw [← hj (x 0)]
      unfold c
      apply congrArg col
      funext i
      cases i using Fin.cases with
      | zero => simp [u]
      | succ i => simp [u]
    refine ⟨u, fun x => ?_⟩
    exact (eq x).trans ((he (fun i => x i.succ)).trans (eq (fun _ => 0)).symm)

/-- A symmetric edge statistic summed with arbitrary ordered coefficients. -/
noncomputable def total {n : ℕ} (f : ℝ → ℝ) (c : Fin n → Fin n → ℝ) (x : Fin n → ℝ²) : ℝ :=
  ∑ i, ∑ j, c i j * f (dist (x i) (x j))

/-- Vary just two coordinates of a choice function. -/
private def pairAt {n : ℕ} (a b : Fin n) (i j : Fin 3) (k : Fin n) : Fin 3 :=
  if k = a then i else if k = b then j else 0

private lemma total_mixed {n : ℕ} (p : Fin n → Fin 3 → ℝ²) (f : ℝ → ℝ)
    (c : Fin n → Fin n → ℝ) {a b : Fin n} (hab : a ≠ b) (i j : Fin 3) :
    mixed (fun s t => total f c (fun k => p k (pairAt a b s t k))) i j =
      (c a b + c b a) * mixed (fun s t => f (dist (p a s) (p b t))) i j := by
  let D (k l : Fin n) (s t : Fin 3) :=
    f (dist (p k (pairAt a b s t k)) (p l (pairAt a b s t l)))
  let δ := mixed (fun s t => f (dist (p a s) (p b t))) i j
  have eq (k l : Fin n) : c k l * mixed (D k l) i j =
      (if k = a then (if l = b then c a b * δ else 0) else 0) +
      (if k = b then (if l = a then c b a * δ else 0) else 0) := by
    by_cases hka : k = a
    · subst k
      by_cases hlb : l = b
      · subst l; simp [δ, D, pairAt, hab, Ne.symm hab]
      · simp [D, mixed, pairAt, hab, hlb]
    by_cases hkb : k = b
    · subst k
      by_cases hla : l = a
      · subst l
        simp [D, mixed, δ, pairAt, hka, dist_comm (p b _) (p a _)]
      · simp [D, mixed, pairAt, hka, hla]
    by_cases hla : l = a
    · subst l; simp [D, mixed, pairAt, hka, hkb]
    · simp [D, mixed, pairAt, hka, hkb, hla]
  calc
    _ = ∑ k, ∑ l, c k l * mixed (D k l) i j := by
      simp only [mixed, total, D, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    _ = _ := by
      simp_rw [eq, Finset.sum_add_distrib]
      simp [δ, add_mul]

lemma total_not_constant {n : ℕ} {S : Set ℝ²} (hs : NonTrilinear S)
    {p : Fin n → Fin 3 → ℝ²} (pm : ∀ i j, p i j ∈ S)
    (pin : ∀ i, Function.Injective (p i)) (pdis : ∀ i k, i ≠ k → ∀ j l, p i j ≠ p k l)
    {f : ℝ → ℝ} (hf : Separates f) {c : Fin n → Fin n → ℝ}
    (hc : ∃ i j, i ≠ j ∧ c i j + c j i ≠ 0) (r : ℝ) :
    ¬ ∀ x : Fin n → Fin 3, total f c (fun i => p i (x i)) = r := by
  intro h
  obtain ⟨a,b,hab,hc⟩ := hc
  obtain ⟨i,j,hij⟩ := hf (fun i j => dist (p a i) (p b j))
    (fun i j => dist_pos.mpr (pdis a b hab i j))
    (blockDet_ne_zero hs (pin a) (pm a) (pin b) (pm b))
  apply mul_ne_zero hc hij
  rw [← total_mixed p f c hab]
  simp only [mixed, h]
  ring

/-- Uniform avoidance of a finite family of forbidden distance relations.
The required cardinality only depends on the number of labels and the number
of relations, not on their coefficients or on the size of the distances. -/
theorem avoid {n : ℕ} (ι : Type) [Fintype ι] :
    ∃ N : ℕ, ∀ (S : Set ℝ²), S.Finite → N ≤ S.ncard → NonTrilinear S →
      ∀ (f : ι → ℝ → ℝ) (c : ι → Fin n → Fin n → ℝ) (r : ι → ℝ), (∀ t, Separates (f t)) →
      ∃ x : Fin n → ℝ², Function.Injective x ∧ (∀ i, x i ∈ S) ∧
        ∀ t, (∃ i j, i ≠ j ∧ c t i j + c t j i ≠ 0) → total (f t) (c t) x ≠ r t := by
  classical
  obtain ⟨L, hL⟩ := color_grid (ι → Bool) n
  refine ⟨n * L, ?_⟩
  intro S hfin hcard hs f c r hf
  let := hfin.fintype
  obtain ⟨u⟩ := Function.Embedding.nonempty_of_card_le (α := Fin n × Fin L) (β := ↥S) (by
    simpa only [Fintype.card_prod, Fintype.card_fin, Set.fintypeCard_eq_ncard] using hcard)
  let z (y : Fin n → Fin L) (i : Fin n) : ℝ² := (u (i,y i)).1
  let col (y : Fin n → Fin L) (t : ι) := decide (total (f t) (c t) (z y) = r t)
  obtain ⟨e, he⟩ := hL col
  let p (i : Fin n) (j : Fin 3) : ℝ² := (u (i,e i j)).1
  have pm (i j) : p i j ∈ S := (u _).2
  have pin (i) : Function.Injective (p i) := by
    intro j k hjk
    exact (e i).injective (Prod.mk.inj (u.injective (Subtype.ext hjk))).2
  have pdis (i k) (hik : i ≠ k) (j l) : p i j ≠ p k l := by
    intro hjl
    exact hik (Prod.mk.inj (u.injective (Subtype.ext hjl))).1
  refine ⟨fun i => p i 0, fun i j h => ?_, fun i => pm i 0, ?_⟩
  · exact (Prod.mk.inj (u.injective (Subtype.ext h))).1
  intro t ht h
  apply total_not_constant hs pm pin pdis (hf t) ht (r t)
  intro x
  have e' := congrFun (he x) t
  simp only [col, decide_eq_decide] at e'
  exact e'.mpr h

end Erdos213
