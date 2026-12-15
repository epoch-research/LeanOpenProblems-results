import FormalConjecturesUtil
import Submission.RootedGraph
import Submission.Dichotomy

/-!
# Bukh–Conlon Random Algebraic Lower Bound

This file proves the Bukh–Conlon lower bound (`Erdos571.bukh_conlon_lower_bound`):
for every balanced rooted bipartite graph `F` with density `|V \ R| ≤ e(F)`, there exists a
blowup multiplicity `t ≥ 1`, a constant `c > 0`, and a threshold `n₀` such that for all `n ≥ n₀`,
`c * n ^ (2 - |V \ R| / e(F)) ≤ ex(n, F^t)`.

The proof uses the random algebraic construction over prime-square finite fields `K = GF(p^2)`
via elementary `Finset` counting over bounded-degree multivariate polynomials, the prime-square
algebraic dichotomy (`Erdos571.prime_square_algebraic_dichotomy`), the `s`-th moment bound from
balancedness, vertex deletion for high-multiplicity roots, and Bertrand's postulate.
-/

open SimpleGraph Finset

namespace Erdos571

namespace BukhConlon

/- ### Section 1: Bounded-Degree Polynomial Space and Exact Fiber Cardinality -/

/-- All exponent vectors in `Fin m →₀ ℕ` of total degree at most `d`. -/
noncomputable def expSet (m d : ℕ) : Finset (Fin m →₀ ℕ) :=
  ((Finset.univ : Finset (Fin m → Fin (d + 1))).image
    (fun f => Finsupp.equivFunOnFinite.symm (fun i => (f i : ℕ)))).filter
    (fun s => (s.sum fun _ e => e) ≤ d)

lemma mem_expSet {m d : ℕ} {s : Fin m →₀ ℕ} :
    s ∈ expSet m d ↔ (s.sum fun _ e => e) ≤ d := by
  constructor
  · intro hs
    exact (Finset.mem_filter.mp hs).2
  · intro hs
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ?_, hs⟩
    have hlt : ∀ i : Fin m, s i < d + 1 := by
      intro i
      have h1 : s i ≤ ∑ j : Fin m, s j :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have h2 : (s.sum fun _ e => e) = ∑ j : Fin m, s j :=
        Finsupp.sum_fintype s (fun _ e => e) (fun _ => rfl)
      omega
    refine ⟨fun i => ⟨s i, hlt i⟩, Finset.mem_univ _, ?_⟩
    ext i
    simp

/-- Convert a coefficient vector on `expSet m d` to a multivariate polynomial in `m` variables. -/
noncomputable def toMvPoly {K : Type*} [CommSemiring K] {m d : ℕ} (c : expSet m d → K) :
    MvPolynomial (Fin m) K :=
  ∑ s : expSet m d, MvPolynomial.monomial s.1 (c s)

/-- Extract the coefficient vector on `expSet m d` of a multivariate polynomial. -/
noncomputable def ofMvPoly {K : Type*} [CommSemiring K] {m d : ℕ} (p : MvPolynomial (Fin m) K) :
    expSet m d → K :=
  fun s => p.coeff s.1

lemma coeff_toMvPoly {K : Type*} [CommSemiring K] {m d : ℕ} (c : expSet m d → K)
    (t : Fin m →₀ ℕ) :
    (toMvPoly c).coeff t = if ht : t ∈ expSet m d then c ⟨t, ht⟩ else 0 := by
  classical
  rw [toMvPoly, MvPolynomial.coeff_sum]
  by_cases ht : t ∈ expSet m d
  · rw [dif_pos ht]
    rw [Finset.sum_eq_single (⟨t, ht⟩ : expSet m d)]
    · simp [MvPolynomial.coeff_monomial]
    · intro s _ hst
      have hne : s.1 ≠ t := fun h => hst (Subtype.ext h)
      simp [MvPolynomial.coeff_monomial, hne]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  · rw [dif_neg ht]
    refine Finset.sum_eq_zero fun s _ => ?_
    have hne : s.1 ≠ t := fun h => ht (h ▸ s.2)
    simp [MvPolynomial.coeff_monomial, hne]

lemma toMvPoly_add {K : Type*} [CommSemiring K] {m d : ℕ} (c₁ c₂ : expSet m d → K) :
    toMvPoly (c₁ + c₂) = toMvPoly c₁ + toMvPoly c₂ := by
  ext t
  rw [MvPolynomial.coeff_add, coeff_toMvPoly, coeff_toMvPoly, coeff_toMvPoly]
  split_ifs <;> simp

lemma toMvPoly_zero {K : Type*} [CommSemiring K] {m d : ℕ} :
    toMvPoly (0 : expSet m d → K) = 0 := by
  ext t
  rw [coeff_toMvPoly, MvPolynomial.coeff_zero]
  split_ifs <;> rfl

lemma toMvPoly_neg {K : Type*} [CommRing K] {m d : ℕ} (c : expSet m d → K) :
    toMvPoly (-c) = -toMvPoly c := by
  ext t
  rw [MvPolynomial.coeff_neg, coeff_toMvPoly, coeff_toMvPoly]
  split_ifs <;> simp

lemma toMvPoly_sub {K : Type*} [CommRing K] {m d : ℕ} (c₁ c₂ : expSet m d → K) :
    toMvPoly (c₁ - c₂) = toMvPoly c₁ - toMvPoly c₂ := by
  rw [sub_eq_add_neg, toMvPoly_add, toMvPoly_neg, sub_eq_add_neg]

lemma totalDegree_toMvPoly_le {K : Type*} [CommSemiring K] {m d : ℕ} (c : expSet m d → K) :
    (toMvPoly c).totalDegree ≤ d := by
  rw [MvPolynomial.totalDegree]
  refine Finset.sup_le fun t ht => ?_
  by_contra hgt
  have hnot : t ∉ expSet m d := fun h => hgt (mem_expSet.mp h)
  have hzero : (toMvPoly c).coeff t = 0 := by
    rw [coeff_toMvPoly, dif_neg hnot]
  exact MvPolynomial.mem_support_iff.mp ht hzero

lemma toMvPoly_ofMvPoly {K : Type*} [CommSemiring K] {m d : ℕ}
    {p : MvPolynomial (Fin m) K} (hp : p.totalDegree ≤ d) :
    toMvPoly (ofMvPoly p : expSet m d → K) = p := by
  ext t
  rw [coeff_toMvPoly]
  by_cases ht : t ∈ expSet m d
  · rw [dif_pos ht]; rfl
  · rw [dif_neg ht]
    symm
    by_contra hne
    have hmem : t ∈ p.support := MvPolynomial.mem_support_iff.mpr hne
    have hle : (t.sum fun _ e => e) ≤ d :=
      le_trans (Finset.le_sup (f := fun s : Fin m →₀ ℕ => s.sum fun _ e => e) hmem) hp
    exact ht (mem_expSet.mpr hle)

/-- Degree-`≤ 1` linear factor separating `u` from `v`: evaluates to `1` at `u` and `0` at `v`. -/
noncomputable def sepFactor {K : Type*} [Field K] [DecidableEq K] {m : ℕ} (u v : Fin m → K) :
    MvPolynomial (Fin m) K :=
  if h : u ≠ v then
    let j := Classical.choose (Function.ne_iff.mp h)
    MvPolynomial.C ((u j - v j)⁻¹) * (MvPolynomial.X j - MvPolynomial.C (v j))
  else 1

lemma totalDegree_sepFactor_le {K : Type*} [Field K] [DecidableEq K] {m : ℕ} (u v : Fin m → K) :
    (sepFactor u v).totalDegree ≤ 1 := by
  unfold sepFactor
  split_ifs with h
  · set j := Classical.choose (Function.ne_iff.mp h)
    have h1 : (MvPolynomial.C ((u j - v j)⁻¹) : MvPolynomial (Fin m) K).totalDegree = 0 :=
      MvPolynomial.totalDegree_C _
    have h2 : (MvPolynomial.X j - MvPolynomial.C (v j) : MvPolynomial (Fin m) K).totalDegree ≤ 1 := by
      rw [sub_eq_add_neg]
      refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
      · exact le_of_eq (MvPolynomial.totalDegree_X j)
      · rw [← map_neg, MvPolynomial.totalDegree_C]
        exact Nat.zero_le 1
    exact le_trans (MvPolynomial.totalDegree_mul _ _) (by omega)
  · rw [MvPolynomial.totalDegree_one]; exact Nat.zero_le 1

lemma eval_sepFactor_left {K : Type*} [Field K] [DecidableEq K] {m : ℕ} {u v : Fin m → K}
    (h : u ≠ v) :
    MvPolynomial.eval u (sepFactor u v) = 1 := by
  unfold sepFactor
  rw [dif_pos h]
  set j := Classical.choose (Function.ne_iff.mp h)
  have hj : u j ≠ v j := Classical.choose_spec (Function.ne_iff.mp h)
  simp only [map_mul, map_sub, MvPolynomial.eval_C, MvPolynomial.eval_X]
  exact inv_mul_cancel₀ (sub_ne_zero.mpr hj)

lemma eval_sepFactor_right {K : Type*} [Field K] [DecidableEq K] {m : ℕ} {u v : Fin m → K}
    (h : u ≠ v) :
    MvPolynomial.eval v (sepFactor u v) = 0 := by
  unfold sepFactor
  rw [dif_pos h]
  simp only [map_mul, map_sub, MvPolynomial.eval_C, MvPolynomial.eval_X, sub_self, mul_zero]

/-- Indicator polynomial on a finite set `U ⊆ K ^ m` taking value `1` at `u` and `0` on `U \ {u}`. -/
noncomputable def indicatorPoly {K : Type*} [Field K] [DecidableEq K] {m : ℕ}
    (U : Finset (Fin m → K)) (u : Fin m → K) : MvPolynomial (Fin m) K :=
  ∏ v ∈ U.erase u, sepFactor u v

lemma totalDegree_indicatorPoly_le {K : Type*} [Field K] [DecidableEq K] {m : ℕ}
    (U : Finset (Fin m → K)) (u : Fin m → K) :
    (indicatorPoly U u).totalDegree ≤ (U.erase u).card := by
  unfold indicatorPoly
  refine le_trans (MvPolynomial.totalDegree_finsetProd _ _) ?_
  calc ∑ v ∈ U.erase u, (sepFactor u v).totalDegree
      ≤ ∑ _v ∈ U.erase u, 1 := Finset.sum_le_sum fun v _ => totalDegree_sepFactor_le u v
    _ = (U.erase u).card := by simp

lemma eval_indicatorPoly_self {K : Type*} [Field K] [DecidableEq K] {m : ℕ}
    (U : Finset (Fin m → K)) (u : Fin m → K) :
    MvPolynomial.eval u (indicatorPoly U u) = 1 := by
  unfold indicatorPoly
  rw [map_prod]
  refine Finset.prod_eq_one fun v hv => ?_
  exact eval_sepFactor_left (Finset.ne_of_mem_erase hv).symm

lemma eval_indicatorPoly_ne {K : Type*} [Field K] [DecidableEq K] {m : ℕ}
    {U : Finset (Fin m → K)} {u w : Fin m → K} (hw : w ∈ U) (hne : w ≠ u) :
    MvPolynomial.eval w (indicatorPoly U u) = 0 := by
  unfold indicatorPoly
  rw [map_prod]
  refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne, hw⟩) ?_
  exact eval_sepFactor_right hne.symm

/-- Evaluation of degree-`≤ d` polynomials on any set `U` of size `≤ d + 1` is surjective. -/
lemma eval_toMvPoly_surjective {K : Type*} [Field K] [DecidableEq K] {m d : ℕ}
    (U : Finset (Fin m → K)) (hU : U.card ≤ d + 1) :
    Function.Surjective (fun (c : expSet m d → K) (u : U) => MvPolynomial.eval u.1 (toMvPoly c)) := by
  intro g
  let p : MvPolynomial (Fin m) K :=
    ∑ u ∈ U.attach, MvPolynomial.C (g u) * indicatorPoly U u.1
  have hp_deg : p.totalDegree ≤ d := by
    refine MvPolynomial.totalDegree_finsetSum_le fun u _ => ?_
    have h1 : (MvPolynomial.C (g u) : MvPolynomial (Fin m) K).totalDegree = 0 :=
      MvPolynomial.totalDegree_C _
    have h2 : (indicatorPoly U u.1).totalDegree ≤ (U.erase u.1).card :=
      totalDegree_indicatorPoly_le U u.1
    have h3 : (U.erase u.1).card = U.card - 1 := Finset.card_erase_of_mem u.2
    exact le_trans (MvPolynomial.totalDegree_mul _ _) (by omega)
  refine ⟨ofMvPoly p, ?_⟩
  ext w
  dsimp only
  rw [toMvPoly_ofMvPoly hp_deg]
  simp only [p, map_sum, map_mul, MvPolynomial.eval_C]
  rw [Finset.sum_eq_single w]
  · rw [eval_indicatorPoly_self, mul_one]
  · intro u _ huw
    have hne : w.1 ≠ u.1 := fun h => huw (Subtype.ext h).symm
    rw [eval_indicatorPoly_ne w.2 hne, mul_zero]
  · intro h
    exact (h (Finset.mem_attach _ _)).elim

/-- Exact fiber cardinality for any surjective additive homomorphism between finite groups. -/
lemma card_filter_eq_zero_mul_card_of_surjective
    {E F : Type*} [AddCommGroup E] [AddCommGroup F] [Fintype E] [Fintype F]
    [DecidableEq E] [DecidableEq F]
    (T : E →+ F) (hsurj : Function.Surjective T) :
    (Finset.univ.filter (fun x : E => T x = 0)).card * Fintype.card F = Fintype.card E := by
  have hfiber : ∀ y : F,
      (Finset.univ.filter (fun x : E => T x = y)).card =
        (Finset.univ.filter (fun x : E => T x = 0)).card := by
    intro y
    obtain ⟨x₀, hx₀⟩ := hsurj y
    symm
    refine Finset.card_bij (fun x _ => x + x₀) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [map_add, hx, hx₀, zero_add]
    · intro x₁ _ x₂ _ h
      exact add_right_cancel h
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      refine ⟨z - x₀, ?_, sub_add_cancel z x₀⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [map_sub, hz, hx₀, sub_self]
  have hsum : Fintype.card E =
      ∑ y : F, (Finset.univ.filter (fun x : E => T x = y)).card := by
    simpa only [Finset.card_univ] using
      Finset.card_eq_sum_card_fiberwise (f := T) (s := Finset.univ) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)
  rw [hsum]
  simp only [hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

/-- Exact number of degree-`≤ d` polynomials vanishing on a finite set `U` of size `≤ d + 1`. -/
lemma card_vanishing_single {K : Type*} [Field K] [Fintype K] [DecidableEq K] {m d : ℕ}
    (U : Finset (Fin m → K)) (hU : U.card ≤ d + 1) :
    (Finset.univ.filter (fun c : expSet m d → K =>
      ∀ u ∈ U, MvPolynomial.eval u (toMvPoly c) = 0)).card * (Fintype.card K) ^ U.card =
      Fintype.card (expSet m d → K) := by
  let T : (expSet m d → K) →+ (U → K) :=
    { toFun := fun c u => MvPolynomial.eval u.1 (toMvPoly c)
      map_zero' := by ext u; simp [toMvPoly_zero]
      map_add' := fun c₁ c₂ => by ext u; simp [toMvPoly_add] }
  have hsurj : Function.Surjective T := eval_toMvPoly_surjective U hU
  have hcard := card_filter_eq_zero_mul_card_of_surjective T hsurj
  have hF : Fintype.card (U → K) = (Fintype.card K) ^ U.card := by
    rw [Fintype.card_fun, Fintype.card_coe]
  rw [hF] at hcard
  have hfilt : Finset.univ.filter (fun c : expSet m d → K => T c = 0) =
      Finset.univ.filter (fun c : expSet m d → K =>
        ∀ u ∈ U, MvPolynomial.eval u (toMvPoly c) = 0) := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h u hu
      exact congr_fun h ⟨u, hu⟩
    · intro h
      ext ⟨u, hu⟩
      exact h u hu
  rw [← hfilt]
  exact hcard

/-- Exact number of `a`-tuples of degree-`≤ d` polynomials all vanishing on `U` (`|U| ≤ d + 1`). -/
lemma card_vanishing_tuple {K : Type*} [Field K] [Fintype K] [DecidableEq K] {a m d : ℕ}
    (U : Finset (Fin m → K)) (hU : U.card ≤ d + 1) :
    (Finset.univ.filter (fun f : Fin a → (expSet m d → K) =>
      ∀ ℓ : Fin a, ∀ u ∈ U, MvPolynomial.eval u (toMvPoly (f ℓ)) = 0)).card *
      (Fintype.card K) ^ (a * U.card) =
      (Fintype.card (expSet m d → K)) ^ a := by
  let S₁ : Finset (expSet m d → K) :=
    Finset.univ.filter (fun c => ∀ u ∈ U, MvPolynomial.eval u (toMvPoly c) = 0)
  have hfilt : Finset.univ.filter (fun f : Fin a → (expSet m d → K) =>
      ∀ ℓ : Fin a, ∀ u ∈ U, MvPolynomial.eval u (toMvPoly (f ℓ)) = 0) =
      Fintype.piFinset (fun _ : Fin a => S₁) := by
    ext f
    simp [S₁]
  rw [hfilt, Fintype.card_piFinset_const]
  have h1 := card_vanishing_single U hU
  calc S₁.card ^ a * (Fintype.card K) ^ (a * U.card)
      = S₁.card ^ a * ((Fintype.card K) ^ U.card) ^ a := by rw [← pow_mul, mul_comm a U.card]
    _ = (S₁.card * (Fintype.card K) ^ U.card) ^ a := by rw [← mul_pow]
    _ = (Fintype.card (expSet m d → K)) ^ a := by rw [h1]

lemma fin_append_pair_injective {K : Type*} {b : ℕ} :
    Function.Injective (fun p : (Fin b → K) × (Fin b → K) => Fin.append p.1 p.2) := by
  intro p₁ p₂ h
  ext i
  · have hi := congr_fun h (Fin.castAdd b i)
    dsimp only at hi
    rw [Fin.append_left, Fin.append_left] at hi
    exact hi
  · have hi := congr_fun h (Fin.natAdd b i)
    dsimp only at hi
    rw [Fin.append_right, Fin.append_right] at hi
    exact hi

/-- Exact number of `a`-tuples of degree-`≤ d` polynomials in `b + b` variables vanishing on a
finite set `U` of pairs `(x, y) ∈ K^b × K^b` with `|U| ≤ d + 1`. -/
lemma card_vanishing_pairs {K : Type*} [Field K] [Fintype K] [DecidableEq K] {a b d : ℕ}
    (U : Finset ((Fin b → K) × (Fin b → K))) (hU : U.card ≤ d + 1) :
    (Finset.univ.filter (fun f : Fin a → (expSet (b + b) d → K) =>
      ∀ p ∈ U, ∀ ℓ : Fin a, MvPolynomial.eval (Fin.append p.1 p.2) (toMvPoly (f ℓ)) = 0)).card *
      (Fintype.card K) ^ (a * U.card) =
      (Fintype.card (expSet (b + b) d → K)) ^ a := by
  let U' : Finset (Fin (b + b) → K) := U.image (fun p => Fin.append p.1 p.2)
  have hcard : U'.card = U.card := Finset.card_image_of_injective U fin_append_pair_injective
  have h1 := card_vanishing_tuple (a := a) (d := d) U' (hcard ▸ hU)
  rw [hcard] at h1
  have heq :
      Finset.univ.filter (fun f : Fin a → (expSet (b + b) d → K) =>
        ∀ p ∈ U, ∀ ℓ : Fin a, MvPolynomial.eval (Fin.append p.1 p.2) (toMvPoly (f ℓ)) = 0) =
      Finset.univ.filter (fun f : Fin a → (expSet (b + b) d → K) =>
        ∀ ℓ : Fin a, ∀ u ∈ U', MvPolynomial.eval u (toMvPoly (f ℓ)) = 0) := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, U', Finset.mem_image]
    constructor
    · intro hf ℓ u ⟨p, hp, hpu⟩
      rw [← hpu]
      exact hf p hp ℓ
    · intro hf p hp ℓ
      exact hf ℓ (Fin.append p.1 p.2) ⟨p, hp, rfl⟩
  rw [heq]
  exact h1

/- ### Section 2: Bipartite Random Polynomial Graph -/

/-- Vertex type of the bipartite random polynomial graph: two copies of `K ^ b`. -/
abbrev PolyVert (K : Type) (b : ℕ) : Type := (Fin b → K) ⊕ (Fin b → K)

/-- An `a`-tuple of degree-`≤ d` polynomials in `b + b` variables over `K`. -/
abbrev PolyTuple (K : Type) (a b d : ℕ) : Type := Fin a → (expSet (b + b) d → K)

/-- Adjacency in the bipartite random polynomial graph `G(f)`. -/
def polyAdj {K : Type} [Field K] {a b d : ℕ} (f : PolyTuple K a b d) :
    PolyVert K b → PolyVert K b → Prop
  | Sum.inl x, Sum.inr y =>
      ∀ ℓ : Fin a, MvPolynomial.eval (Fin.append x y) (toMvPoly (f ℓ)) = 0
  | Sum.inr y, Sum.inl x =>
      ∀ ℓ : Fin a, MvPolynomial.eval (Fin.append x y) (toMvPoly (f ℓ)) = 0
  | Sum.inl _, Sum.inl _ => False
  | Sum.inr _, Sum.inr _ => False

noncomputable instance {K : Type} [Field K] [DecidableEq K] {a b d : ℕ} (f : PolyTuple K a b d) :
    DecidableRel (polyAdj f) := by
  intro u v
  cases u <;> cases v <;> unfold polyAdj <;> infer_instance

/-- The bipartite random polynomial graph `G(f)` on `K^b ⊕ K^b`. -/
def polyGraph {K : Type} [Field K] {a b d : ℕ} (f : PolyTuple K a b d) :
    SimpleGraph (PolyVert K b) where
  Adj := polyAdj f
  symm := ⟨by
    intro u v h
    cases u <;> cases v <;> exact h⟩
  loopless := ⟨by
    intro u h
    cases u <;> exact h⟩

noncomputable instance {K : Type} [Field K] [DecidableEq K] {a b d : ℕ} (f : PolyTuple K a b d) :
    DecidableRel (polyGraph f).Adj :=
  inferInstanceAs (DecidableRel (polyAdj f))

lemma card_polyVert (K : Type) [Fintype K] (b : ℕ) :
    Fintype.card (PolyVert K b) = 2 * (Fintype.card K) ^ b := by
  simp [PolyVert, Fintype.card_sum, two_mul]

/-- Any bipartite graph on `L ⊕ R` has edge count equal to the number of adjacent pairs `(x, y)`. -/
lemma card_edgeFinset_bipartiteSum {L R : Type*} [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R]
    (G : SimpleGraph (L ⊕ R)) [DecidableRel G.Adj]
    (hLL : ∀ x₁ x₂ : L, ¬ G.Adj (Sum.inl x₁) (Sum.inl x₂))
    (hRR : ∀ y₁ y₂ : R, ¬ G.Adj (Sum.inr y₁) (Sum.inr y₂)) :
    G.edgeFinset.card =
      (Finset.univ.filter (fun p : L × R => G.Adj (Sum.inl p.1) (Sum.inr p.2))).card := by
  symm
  refine Finset.card_bij (fun p _ => s(Sum.inl p.1, Sum.inr p.2)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    exact hp
  · intro p₁ _ p₂ _ h
    rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2)
    · exact absurd h1 (by simp)
  · intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeSet] at he
      cases u with
      | inl x =>
        cases v with
        | inl x' => exact absurd he (hLL x x')
        | inr y =>
          exact ⟨(x, y), by simp [he], rfl⟩
      | inr y =>
        cases v with
        | inl x =>
          exact ⟨(x, y), by simp [he.symm], Sym2.eq_swap⟩
        | inr y' => exact absurd he (hRR y y')

lemma card_edgeFinset_polyGraph {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {a b d : ℕ} (f : PolyTuple K a b d) :
    (polyGraph f).edgeFinset.card =
      (Finset.univ.filter (fun p : (Fin b → K) × (Fin b → K) =>
        ∀ ℓ : Fin a, MvPolynomial.eval (Fin.append p.1 p.2) (toMvPoly (f ℓ)) = 0)).card :=
  card_edgeFinset_bipartiteSum (polyGraph f) (fun _ _ h => h) (fun _ _ h => h)

/-- Total number of edges summed over all polynomial tuples `f : PolyTuple K a b d`. -/
lemma sum_card_edgeFinset_polyGraph {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (a b d : ℕ) :
    (∑ f : PolyTuple K a b d, (polyGraph f).edgeFinset.card) * (Fintype.card K) ^ a =
      (Fintype.card (expSet (b + b) d → K)) ^ a * (Fintype.card K) ^ (2 * b) := by
  simp_rw [card_edgeFinset_polyGraph, Finset.card_filter]
  rw [Finset.sum_comm]
  rw [Finset.sum_mul]
  have hterm : ∀ p : (Fin b → K) × (Fin b → K),
      (∑ f : PolyTuple K a b d,
        if ∀ ℓ : Fin a, MvPolynomial.eval (Fin.append p.1 p.2) (toMvPoly (f ℓ)) = 0 then 1 else 0) *
        (Fintype.card K) ^ a =
      (Fintype.card (expSet (b + b) d → K)) ^ a := by
    intro p
    have h1 := card_vanishing_pairs (K := K) (a := a) (b := b) (d := d) {p} (by simp)
    simp only [Finset.card_singleton, mul_one, Finset.mem_singleton, forall_eq] at h1
    simpa only [Finset.card_filter] using h1
  rw [Finset.sum_congr rfl fun p _ => hterm p]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hcard : Fintype.card ((Fin b → K) × (Fin b → K)) = (Fintype.card K) ^ (2 * b) := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← pow_add, two_mul]
  rw [hcard, mul_comm]

/- ### Section 3: Rooted Embeddings, Extensions, and Algebraic Dichotomy -/

/-- Subtype of root vertices of `F`. -/
abbrev RootV (F : RootedBipartiteGraph) : Type := {v : F.V // v ∈ F.roots}

/-- Subtype of non-root vertices of `F`. -/
abbrev NonRootV (F : RootedBipartiteGraph) : Type := {v : F.V // v ∉ F.roots}

lemma card_rootV (F : RootedBipartiteGraph) :
    Fintype.card (RootV F) = F.roots.card :=
  Fintype.card_coe F.roots

lemma card_nonRootV (F : RootedBipartiteGraph) :
    Fintype.card (NonRootV F) = F.nonroots.card := by
  have heq : NonRootV F ≃ F.nonroots :=
    Equiv.subtypeEquivRight fun v => by simp [RootedBipartiteGraph.nonroots]
  rw [Fintype.card_congr heq, Fintype.card_coe]

/-- Combine coordinate vectors on roots `ρ` and non-roots `ψ` into a map on all vertices `F.V`. -/
def vecOf {F : RootedBipartiteGraph} {K : Type} {b : ℕ}
    (ρ : RootV F → (Fin b → K)) (ψ : NonRootV F → (Fin b → K)) (v : F.V) : Fin b → K :=
  if hv : v ∈ F.roots then ρ ⟨v, hv⟩ else ψ ⟨v, hv⟩

/-- Place a coordinate vector `x ∈ K^b` on the appropriate side of `PolyVert K b` according to
`v ∈ F.sideA` and orientation `dir`. -/
def toSide (F : RootedBipartiteGraph) {K : Type} {b : ℕ} (dir : Bool) (v : F.V)
    (x : Fin b → K) : PolyVert K b :=
  if (decide (v ∈ F.sideA) != dir) then Sum.inl x else Sum.inr x

/-- Full vertex embedding `F.V → PolyVert K b` determined by `(dir, ρ, ψ)`. -/
def embed (F : RootedBipartiteGraph) {K : Type} {b : ℕ} (dir : Bool)
    (ρ : RootV F → (Fin b → K)) (ψ : NonRootV F → (Fin b → K)) (v : F.V) : PolyVert K b :=
  toSide F dir v (vecOf ρ ψ v)

/-- The pair `(x, y) ∈ K^b × K^b` with `Sum.inl x` and `Sum.inr y` matching the image of
an oriented edge `e : F.toBipartiteGraph.DirEdge` under `embed F dir ρ ψ`. -/
def edgePair (F : RootedBipartiteGraph) {K : Type} {b : ℕ} (dir : Bool)
    (ρ : RootV F → (Fin b → K)) (ψ : NonRootV F → (Fin b → K))
    (e : F.toBipartiteGraph.DirEdge) : (Fin b → K) × (Fin b → K) :=
  if dir = false then (vecOf ρ ψ e.1.1, vecOf ρ ψ e.1.2)
  else (vecOf ρ ψ e.1.2, vecOf ρ ψ e.1.1)

lemma toSide_eq_iff (F : RootedBipartiteGraph) {K : Type} {b : ℕ} (dir : Bool)
    (u v : F.V) (x y : Fin b → K) :
    toSide F dir u x = toSide F dir v y ↔ (u ∈ F.sideA ↔ v ∈ F.sideA) ∧ x = y := by
  unfold toSide
  by_cases hu : u ∈ F.sideA <;> by_cases hv : v ∈ F.sideA <;> cases dir <;> simp [hu, hv]

lemma embed_eq_iff (F : RootedBipartiteGraph) {K : Type} {b : ℕ} (dir : Bool)
    (ρ : RootV F → (Fin b → K)) (ψ₁ ψ₂ : NonRootV F → (Fin b → K)) (u v : F.V) :
    embed F dir ρ ψ₁ u = embed F dir ρ ψ₂ v ↔
      (u ∈ F.sideA ↔ v ∈ F.sideA) ∧ vecOf ρ ψ₁ u = vecOf ρ ψ₂ v :=
  toSide_eq_iff F dir u v _ _

lemma polyGraph_adj_embed_iff (F : RootedBipartiteGraph) {K : Type} [Field K] {a d : ℕ}
    (f : PolyTuple K a F.edgeCount d) (dir : Bool)
    (ρ : RootV F → (Fin F.edgeCount → K)) (ψ : NonRootV F → (Fin F.edgeCount → K))
    (e : F.toBipartiteGraph.DirEdge) :
    (polyGraph f).Adj (embed F dir ρ ψ e.1.1) (embed F dir ρ ψ e.1.2) ↔
      ∀ ℓ : Fin a,
        MvPolynomial.eval (Fin.append (edgePair F dir ρ ψ e).1 (edgePair F dir ρ ψ e).2)
          (toMvPoly (f ℓ)) = 0 := by
  have hA : e.1.1 ∈ F.sideA := e.2.1
  have hB : e.1.2 ∉ F.sideA := F.toBipartiteGraph.not_mem_sideA_of_mem_sideB e.2.2.1
  cases dir <;> simp [embed, toSide, edgePair, polyGraph, polyAdj, hA, hB]

lemma edgePair_eq_imp_embed_eq (F : RootedBipartiteGraph) {K : Type} {b : ℕ} (dir : Bool)
    (ρ : RootV F → (Fin b → K)) (ψ₁ ψ₂ : NonRootV F → (Fin b → K))
    {e₁ e₂ : F.toBipartiteGraph.DirEdge}
    (h : edgePair F dir ρ ψ₁ e₁ = edgePair F dir ρ ψ₂ e₂) :
    embed F dir ρ ψ₁ e₁.1.1 = embed F dir ρ ψ₂ e₂.1.1 ∧
      embed F dir ρ ψ₁ e₁.1.2 = embed F dir ρ ψ₂ e₂.1.2 := by
  have hA1 : e₁.1.1 ∈ F.sideA := e₁.2.1
  have hA2 : e₂.1.1 ∈ F.sideA := e₂.2.1
  have hB1 : e₁.1.2 ∉ F.sideA := F.toBipartiteGraph.not_mem_sideA_of_mem_sideB e₁.2.2.1
  have hB2 : e₂.1.2 ∉ F.sideA := F.toBipartiteGraph.not_mem_sideA_of_mem_sideB e₂.2.2.1
  cases dir
  · simp only [edgePair, ite_true, Prod.mk.injEq] at h
    exact ⟨(embed_eq_iff F false ρ ψ₁ ψ₂ _ _).mpr ⟨by simp [hA1, hA2], h.1⟩,
           (embed_eq_iff F false ρ ψ₁ ψ₂ _ _).mpr ⟨by simp [hB1, hB2], h.2⟩⟩
  · simp only [edgePair, Bool.true_eq_false, ite_false, Prod.mk.injEq] at h
    exact ⟨(embed_eq_iff F true ρ ψ₁ ψ₂ _ _).mpr ⟨by simp [hA1, hA2], h.2⟩,
           (embed_eq_iff F true ρ ψ₁ ψ₂ _ _).mpr ⟨by simp [hB1, hB2], h.1⟩⟩

lemma edgePair_injective (F : RootedBipartiteGraph) {K : Type} {b : ℕ} (dir : Bool)
    (ρ : RootV F → (Fin b → K)) (ψ : NonRootV F → (Fin b → K))
    (hinj : Function.Injective (embed F dir ρ ψ)) :
    Function.Injective (edgePair F dir ρ ψ) := by
  intro e₁ e₂ h
  obtain ⟨h1, h2⟩ := edgePair_eq_imp_embed_eq F dir ρ ψ ψ h
  exact Subtype.ext (Prod.ext (hinj h1) (hinj h2))

/-- The finite set of valid non-root extensions `ψ` of `(dir, ρ)` to a copy of `F` in `polyGraph f`. -/
noncomputable def extSet (F : RootedBipartiteGraph) {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {d : ℕ} (f : PolyTuple K F.nonroots.card F.edgeCount d) (dir : Bool)
    (ρ : RootV F → (Fin F.edgeCount → K)) :
    Finset (NonRootV F → (Fin F.edgeCount → K)) :=
  Finset.univ.filter (fun ψ =>
    Function.Injective (embed F dir ρ ψ) ∧
    ∀ e : F.toBipartiteGraph.DirEdge,
      (polyGraph f).Adj (embed F dir ρ ψ e.1.1) (embed F dir ρ ψ e.1.2))

lemma eval_bind₁ {K : Type*} [CommSemiring K] {m N : ℕ}
    (sub : Fin m → MvPolynomial (Fin N) K) (x : Fin N → K) (p : MvPolynomial (Fin m) K) :
    MvPolynomial.eval x (MvPolynomial.bind₁ sub p) =
      MvPolynomial.eval (fun i => MvPolynomial.eval x (sub i)) p := by
  exact MvPolynomial.eval₂Hom_bind₁ (RingHom.id K) x sub p

lemma totalDegree_bind₁_le_of_le_one {K : Type*} [CommSemiring K] {m N d : ℕ}
    (sub : Fin m → MvPolynomial (Fin N) K) (hsub : ∀ i, (sub i).totalDegree ≤ 1)
    {p : MvPolynomial (Fin m) K} (hp : p.totalDegree ≤ d) :
    (MvPolynomial.bind₁ sub p).totalDegree ≤ d := by
  rw [p.as_sum, map_sum]
  refine MvPolynomial.totalDegree_finsetSum_le fun s hs => ?_
  rw [MvPolynomial.bind₁_monomial]
  have hC : (MvPolynomial.C (p.coeff s) : MvPolynomial (Fin N) K).totalDegree = 0 :=
    MvPolynomial.totalDegree_C _
  have hprod : (∏ i ∈ s.support, (sub i) ^ (s i)).totalDegree ≤ s.sum (fun _ e => e) := by
    refine le_trans (MvPolynomial.totalDegree_finsetProd _ _) ?_
    rw [Finsupp.sum]
    refine Finset.sum_le_sum fun i _ => ?_
    calc ((sub i) ^ (s i)).totalDegree
        ≤ s i * (sub i).totalDegree := MvPolynomial.totalDegree_pow _ _
      _ ≤ s i * 1 := Nat.mul_le_mul_left _ (hsub i)
      _ = s i := mul_one _
  have hle : (s.sum fun _ e => e) ≤ d :=
    le_trans (Finset.le_sup (f := fun t : Fin m →₀ ℕ => t.sum fun _ e => e) hs) hp
  exact le_trans (MvPolynomial.totalDegree_mul _ _) (by omega)

/-- Dichotomy for the number of extensions `|Ext(f, dir, ρ)|` over prime-square finite fields,
deduced from `Erdos571.prime_square_algebraic_dichotomy`. -/
lemma extSet_dichotomy (F : RootedBipartiteGraph) (d : ℕ) (hd : 1 ≤ d) :
    ∃ (C p₀ : ℕ), ∀ (p : ℕ), p.Prime → p₀ ≤ p →
      ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K], Fintype.card K = p ^ 2 →
      ∀ (f : PolyTuple K F.nonroots.card F.edgeCount d) (dir : Bool)
        (ρ : RootV F → (Fin F.edgeCount → K)),
        (extSet F f dir ρ).card ≤ C ∨ p ^ 3 ≤ (extSet F f dir ρ).card ^ 2 := by
  let a := F.nonroots.card
  let b := F.edgeCount
  let DiffPair := {p : F.V × F.V // p.1 ≠ p.2 ∧ (p.1 ∈ F.sideA ↔ p.2 ∈ F.sideA)}
  let M := Fintype.card DiffPair
  obtain ⟨C, p₀, hdich⟩ := prime_square_algebraic_dichotomy (a * b) (b * a) M b d
  refine ⟨C, p₀, fun p hp hp₀ K _ _ _ hcard f dir ρ => ?_⟩
  have hcardVar : Fintype.card (NonRootV F × Fin b) = a * b := by
    rw [Fintype.card_prod, card_nonRootV, Fintype.card_fin]
  have hcardEq : Fintype.card (F.toBipartiteGraph.DirEdge × Fin a) = b * a := by
    rw [Fintype.card_prod, F.toBipartiteGraph.card_dirEdge, Fintype.card_fin]
    rfl
  let eVar : NonRootV F × Fin b ≃ Fin (a * b) := Fintype.equivFinOfCardEq hcardVar
  let eEq : Fin (b * a) ≃ F.toBipartiteGraph.DirEdge × Fin a :=
    (Fintype.equivFinOfCardEq hcardEq).symm
  let eDiff : Fin M ≃ DiffPair := (Fintype.equivFin DiffPair).symm
  let coordPoly : F.V → Fin b → MvPolynomial (Fin (a * b)) K := fun v j =>
    if hv : v ∈ F.roots then MvPolynomial.C (ρ ⟨v, hv⟩ j)
    else MvPolynomial.X (eVar (⟨v, hv⟩, j))
  have hcoord_deg : ∀ v j, (coordPoly v j).totalDegree ≤ 1 := by
    intro v j
    dsimp only [coordPoly]
    split_ifs
    · rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le 1
    · exact le_of_eq (MvPolynomial.totalDegree_X _)
  let P : Fin (b * a) → MvPolynomial (Fin (a * b)) K := fun k =>
    let e := (eEq k).1
    let ℓ := (eEq k).2
    let sub : Fin (b + b) → MvPolynomial (Fin (a * b)) K :=
      if dir = false then Fin.append (coordPoly e.1.1) (coordPoly e.1.2)
      else Fin.append (coordPoly e.1.2) (coordPoly e.1.1)
    MvPolynomial.bind₁ sub (toMvPoly (f ℓ))
  have hP_deg : ∀ k, (P k).totalDegree ≤ d := by
    intro k
    refine totalDegree_bind₁_le_of_le_one _ ?_ (totalDegree_toMvPoly_le _)
    intro i
    split_ifs
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · rw [Fin.append_left]; exact hcoord_deg _ j
      · rw [Fin.append_right]; exact hcoord_deg _ j
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · rw [Fin.append_left]; exact hcoord_deg _ j
      · rw [Fin.append_right]; exact hcoord_deg _ j
  let Q : Fin M → Fin b → MvPolynomial (Fin (a * b)) K := fun m j =>
    coordPoly (eDiff m).1.1 j - coordPoly (eDiff m).1.2 j
  have hQ_deg : ∀ m j, (Q m j).totalDegree ≤ d := by
    intro m j
    have hsub1 : (Q m j).totalDegree ≤ 1 := by
      dsimp only [Q]
      rw [sub_eq_add_neg]
      refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le (hcoord_deg _ j) ?_)
      rw [MvPolynomial.totalDegree_neg]
      exact hcoord_deg _ j
    exact le_trans hsub1 hd
  have hS := hdich p hp hp₀ K hcard P Q hP_deg hQ_deg
  let ψEquiv : (NonRootV F → (Fin b → K)) ≃ (Fin (a * b) → K) :=
    { toFun := fun ψ i => ψ (eVar.symm i).1 (eVar.symm i).2
      invFun := fun x u j => x (eVar (u, j))
      left_inv := fun ψ => by ext u j; simp
      right_inv := fun x => by ext i; simp }
  have heval_coord : ∀ (ψ : NonRootV F → (Fin b → K)) (v : F.V) (j : Fin b),
      MvPolynomial.eval (ψEquiv ψ) (coordPoly v j) = vecOf ρ ψ v j := by
    intro ψ v j
    dsimp only [coordPoly, vecOf]
    split_ifs with hv
    · simp
    · simp [ψEquiv]
  have hcard_eq : (extSet F f dir ρ).card =
      (Finset.univ.filter (fun x : Fin (a * b) → K =>
        (∀ k, MvPolynomial.eval x (P k) = 0) ∧
        (∀ m, ∃ j, MvPolynomial.eval x (Q m j) ≠ 0))).card := by
    refine Finset.card_bij (fun ψ _ => ψEquiv ψ) ?_ ?_ ?_
    · intro ψ hψ
      simp only [extSet, Finset.mem_filter, Finset.mem_univ, true_and] at hψ ⊢
      constructor
      · intro k
        dsimp only [P]
        rw [eval_bind₁]
        have hsub_eq : (fun i : Fin (b + b) => MvPolynomial.eval (ψEquiv ψ)
            ((if dir = false then Fin.append (coordPoly (eEq k).1.1.1) (coordPoly (eEq k).1.1.2)
              else Fin.append (coordPoly (eEq k).1.1.2) (coordPoly (eEq k).1.1.1)) i)) =
            Fin.append (edgePair F dir ρ ψ (eEq k).1).1 (edgePair F dir ρ ψ (eEq k).1).2 := by
          ext i
          cases dir
          · simp only [ite_true, edgePair]
            refine Fin.addCases (fun j => ?_) (fun j => ?_) i
            · rw [Fin.append_left, Fin.append_left]; exact heval_coord ψ _ j
            · rw [Fin.append_right, Fin.append_right]; exact heval_coord ψ _ j
          · simp only [Bool.true_eq_false, ite_false, edgePair]
            refine Fin.addCases (fun j => ?_) (fun j => ?_) i
            · rw [Fin.append_left, Fin.append_left]; exact heval_coord ψ _ j
            · rw [Fin.append_right, Fin.append_right]; exact heval_coord ψ _ j
        rw [hsub_eq]
        exact (polyGraph_adj_embed_iff F f dir ρ ψ (eEq k).1).mp (hψ.2 (eEq k).1) (eEq k).2
      · intro m
        have hne_embed : embed F dir ρ ψ (eDiff m).1.1 ≠ embed F dir ρ ψ (eDiff m).1.2 :=
          fun heq => (eDiff m).2.1 (hψ.1 heq)
        have hne_vec : vecOf ρ ψ (eDiff m).1.1 ≠ vecOf ρ ψ (eDiff m).1.2 := by
          intro hvec
          exact hne_embed ((embed_eq_iff F dir ρ ψ ψ _ _).mpr ⟨(eDiff m).2.2, hvec⟩)
        obtain ⟨j, hj⟩ := Function.ne_iff.mp hne_vec
        refine ⟨j, ?_⟩
        dsimp only [Q]
        rw [map_sub, heval_coord, heval_coord]
        exact sub_ne_zero.mpr hj
    · intro ψ₁ _ ψ₂ _ h
      exact ψEquiv.injective h
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      let ψ := ψEquiv.symm x
      have hx_eq : ψEquiv ψ = x := ψEquiv.apply_symm_apply x
      refine ⟨ψ, ?_, hx_eq⟩
      simp only [extSet, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro u v huv
        by_contra hne
        have hpair := (embed_eq_iff F dir ρ ψ ψ u v).mp huv
        let m := eDiff.symm ⟨(u, v), hne, hpair.1⟩
        obtain ⟨j, hj⟩ := hx.2 m
        rw [← hx_eq] at hj
        dsimp only [Q] at hj
        rw [map_sub, heval_coord, heval_coord] at hj
        have hm : (eDiff m).1 = (u, v) := by simp [m]
        rw [hm] at hj
        exact hj (sub_eq_zero.mpr (congr_fun hpair.2 j))
      · intro e
        rw [polyGraph_adj_embed_iff]
        intro ℓ
        let k := eEq.symm (e, ℓ)
        have hk := hx.1 k
        rw [← hx_eq] at hk
        dsimp only [P] at hk
        rw [eval_bind₁] at hk
        have hek : eEq k = (e, ℓ) := eEq.apply_symm_apply (e, ℓ)
        have hsub_eq : (fun i : Fin (b + b) => MvPolynomial.eval (ψEquiv ψ)
            ((if dir = false then Fin.append (coordPoly (eEq k).1.1.1) (coordPoly (eEq k).1.1.2)
              else Fin.append (coordPoly (eEq k).1.1.2) (coordPoly (eEq k).1.1.1)) i)) =
            Fin.append (edgePair F dir ρ ψ e).1 (edgePair F dir ρ ψ e).2 := by
          rw [hek]
          ext i
          cases dir
          · simp only [ite_true, edgePair]
            refine Fin.addCases (fun j => ?_) (fun j => ?_) i
            · rw [Fin.append_left, Fin.append_left]; exact heval_coord ψ _ j
            · rw [Fin.append_right, Fin.append_right]; exact heval_coord ψ _ j
          · simp only [Bool.true_eq_false, ite_false, edgePair]
            refine Fin.addCases (fun j => ?_) (fun j => ?_) i
            · rw [Fin.append_left, Fin.append_left]; exact heval_coord ψ _ j
            · rw [Fin.append_right, Fin.append_right]; exact heval_coord ψ _ j
        rw [hsub_eq, hek] at hk
        exact hk
  rw [hcard_eq]
  convert hS

/- ### Section 4: `s`-th Moment Bound via Balancedness -/

/-- Non-root vertices hit by the first `k` copies in a tuple `ψ : Fin s → (NonRootV F → K^b)`. -/
def nonrootVertsUpto (F : RootedBipartiteGraph) {K : Type} [DecidableEq K] {s : ℕ}
    (dir : Bool) (ρ : RootV F → (Fin F.edgeCount → K))
    (ψ : Fin s → (NonRootV F → (Fin F.edgeCount → K))) (k : ℕ) :
    Finset (PolyVert K F.edgeCount) :=
  (Finset.univ.filter (fun i : Fin s => i.val < k)).biUnion
    (fun i => F.nonroots.image (embed F dir ρ (ψ i)))

/-- Distinct edge pairs `(x, y)` covered by the first `k` copies in `ψ`. -/
def edgePairsUpto (F : RootedBipartiteGraph) {K : Type} [DecidableEq K] {s : ℕ}
    (dir : Bool) (ρ : RootV F → (Fin F.edgeCount → K))
    (ψ : Fin s → (NonRootV F → (Fin F.edgeCount → K))) (k : ℕ) :
    Finset ((Fin F.edgeCount → K) × (Fin F.edgeCount → K)) :=
  (Finset.univ.filter (fun i : Fin s => i.val < k)).biUnion
    (fun i => Finset.univ.image (edgePair F dir ρ (ψ i)))

lemma filter_fin_lt_succ {s k : ℕ} (hk : k < s) :
    Finset.univ.filter (fun i : Fin s => i.val < k + 1) =
      insert (⟨k, hk⟩ : Fin s) (Finset.univ.filter (fun i : Fin s => i.val < k)) := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
  omega

lemma card_edgePairsUpto_le (F : RootedBipartiteGraph) {K : Type} [DecidableEq K] {s : ℕ}
    (dir : Bool) (ρ : RootV F → (Fin F.edgeCount → K))
    (ψ : Fin s → (NonRootV F → (Fin F.edgeCount → K))) :
    ∀ k ≤ s, (edgePairsUpto F dir ρ ψ k).card ≤ k * F.edgeCount := by
  intro k
  induction k with
  | zero =>
    intro _
    simp [edgePairsUpto]
  | succ k ih =>
    intro hk
    have hk_lt : k < s := Nat.lt_of_succ_le hk
    have hunion : edgePairsUpto F dir ρ ψ (k + 1) =
        Finset.univ.image (edgePair F dir ρ (ψ ⟨k, hk_lt⟩)) ∪ edgePairsUpto F dir ρ ψ k := by
      simp only [edgePairsUpto, filter_fin_lt_succ hk_lt, Finset.biUnion_insert]
    rw [hunion]
    have h1 : (Finset.univ.image (edgePair F dir ρ (ψ ⟨k, hk_lt⟩))).card ≤ F.edgeCount := by
      refine le_trans Finset.card_image_le ?_
      rw [Finset.card_univ, F.toBipartiteGraph.card_dirEdge]
      rfl
    have h2 := ih (Nat.le_of_succ_le hk)
    calc (Finset.univ.image (edgePair F dir ρ (ψ ⟨k, hk_lt⟩)) ∪ edgePairsUpto F dir ρ ψ k).card
        ≤ (Finset.univ.image (edgePair F dir ρ (ψ ⟨k, hk_lt⟩))).card +
            (edgePairsUpto F dir ρ ψ k).card := Finset.card_union_le _ _
      _ ≤ F.edgeCount + k * F.edgeCount := Nat.add_le_add h1 h2
      _ = (k + 1) * F.edgeCount := by ring

lemma balanced_upto (F : RootedBipartiteGraph) (hbal : F.IsBalanced)
    {K : Type} [DecidableEq K] {s : ℕ}
    (dir : Bool) (ρ : RootV F → (Fin F.edgeCount → K))
    (ψ : Fin s → (NonRootV F → (Fin F.edgeCount → K)))
    (hinj : ∀ i : Fin s, Function.Injective (embed F dir ρ (ψ i))) :
    ∀ k ≤ s,
      F.edgeCount * (nonrootVertsUpto F dir ρ ψ k).card ≤
        F.nonroots.card * (edgePairsUpto F dir ρ ψ k).card := by
  intro k
  induction k with
  | zero =>
    intro _
    simp [nonrootVertsUpto, edgePairsUpto]
  | succ k ih =>
    intro hk
    have hk_lt : k < s := Nat.lt_of_succ_le hk
    let ik : Fin s := ⟨k, hk_lt⟩
    let Vk := nonrootVertsUpto F dir ρ ψ k
    let Ek := edgePairsUpto F dir ρ ψ k
    let S : Finset F.V := F.nonroots.filter (fun u => embed F dir ρ (ψ ik) u ∉ Vk)
    have hV_eq : nonrootVertsUpto F dir ρ ψ (k + 1) =
        Vk ∪ S.image (embed F dir ρ (ψ ik)) := by
      ext z
      simp only [nonrootVertsUpto, Vk, S, filter_fin_lt_succ hk_lt, Finset.biUnion_insert,
        Finset.mem_union, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro (⟨u, hu, rfl⟩ | hz)
        · by_cases hmem : embed F dir ρ (ψ ik) u ∈ nonrootVertsUpto F dir ρ ψ k
          · exact Or.inl hmem
          · exact Or.inr ⟨u, ⟨hu, hmem⟩, rfl⟩
        · exact Or.inl hz
      · rintro (hz | ⟨u, ⟨hu, _⟩, rfl⟩)
        · exact Or.inr hz
        · exact Or.inl ⟨u, hu, rfl⟩
    have hV_disj : Disjoint Vk (S.image (embed F dir ρ (ψ ik))) := by
      rw [Finset.disjoint_right]
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨u, hu, rfl⟩
      exact (Finset.mem_filter.mp hu).2
    have hV_card : (nonrootVertsUpto F dir ρ ψ (k + 1)).card = Vk.card + S.card := by
      rw [hV_eq, Finset.card_union_of_disjoint hV_disj,
        Finset.card_image_of_injective S (hinj ik)]
    let NewE := (F.incidentDirEdges S).image (edgePair F dir ρ (ψ ik))
    have hE_sub : Ek ∪ NewE ⊆ edgePairsUpto F dir ρ ψ (k + 1) := by
      intro p hp
      simp only [edgePairsUpto, filter_fin_lt_succ hk_lt, Finset.biUnion_insert,
        Finset.mem_union]
      rcases Finset.mem_union.mp hp with hpE | hpN
      · exact Or.inr hpE
      · left
        rcases Finset.mem_image.mp hpN with ⟨e, _, rfl⟩
        exact Finset.mem_image_of_mem _ (Finset.mem_univ e)
    have hE_disj : Disjoint Ek NewE := by
      rw [Finset.disjoint_left]
      intro p hpE hpN
      simp only [Ek, edgePairsUpto, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_image] at hpE
      rcases hpE with ⟨j, hjk, e₂, rfl⟩
      rcases Finset.mem_image.mp hpN with ⟨e₁, he₁, hpair_eq⟩
      obtain ⟨h1, h2⟩ := edgePair_eq_imp_embed_eq F dir ρ (ψ ik) (ψ j) hpair_eq
      simp only [RootedBipartiteGraph.incidentDirEdges, Finset.mem_filter, Finset.mem_univ,
        true_and] at he₁
      have hcontra : ∀ {w w' : F.V}, w ∈ S →
          embed F dir ρ (ψ ik) w = embed F dir ρ (ψ j) w' → False := by
        intro w w' hw heq
        have hw_nr : w ∉ F.roots := by
          have := (Finset.mem_filter.mp hw).1
          simpa [RootedBipartiteGraph.nonroots] using this
        have hw_notV : embed F dir ρ (ψ ik) w ∉ Vk := (Finset.mem_filter.mp hw).2
        by_cases hw' : w' ∈ F.roots
        · have hroot_eq : embed F dir ρ (ψ j) w' = embed F dir ρ (ψ ik) w' := by
            simp [embed, vecOf, hw']
          have hww' : w = w' := hinj ik (heq.trans hroot_eq)
          exact hw_nr (hww' ▸ hw')
        · apply hw_notV
          rw [heq]
          simp only [Vk, nonrootVertsUpto, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
            true_and, Finset.mem_image]
          exact ⟨j, hjk, w', by simp [RootedBipartiteGraph.nonroots, hw'], rfl⟩
      rcases he₁ with h1S | h2S
      · exact hcontra h1S h1
      · exact hcontra h2S h2
    have hNewE_card : NewE.card = (F.incidentEdges S).card := by
      rw [Finset.card_image_of_injective _ (edgePair_injective F dir ρ (ψ ik) (hinj ik)),
        F.card_incidentDirEdges S]
    have hE_card : Ek.card + (F.incidentEdges S).card ≤ (edgePairsUpto F dir ρ ψ (k + 1)).card := by
      rw [← hNewE_card, ← Finset.card_union_of_disjoint hE_disj]
      exact Finset.card_le_card hE_sub
    have hIH := ih (Nat.le_of_succ_le hk)
    rw [hV_card]
    by_cases hSne : S.Nonempty
    · have hSsub : S ⊆ F.nonroots := Finset.filter_subset _ _
      have hbS := hbal S hSsub hSne
      calc F.edgeCount * (Vk.card + S.card)
          = F.edgeCount * Vk.card + F.edgeCount * S.card := by rw [mul_add]
        _ ≤ F.nonroots.card * Ek.card + (F.incidentEdges S).card * F.nonroots.card :=
            Nat.add_le_add hIH hbS
        _ = F.nonroots.card * (Ek.card + (F.incidentEdges S).card) := by ring
        _ ≤ F.nonroots.card * (edgePairsUpto F dir ρ ψ (k + 1)).card :=
            Nat.mul_le_mul_left _ hE_card
    · rw [Finset.not_nonempty_iff_eq_empty.mp hSne, Finset.card_empty, add_zero]
      exact le_trans hIH (Nat.mul_le_mul_left _ (Nat.le_trans (Nat.le_add_right _ _) hE_card))

/-- `s`-th moment bound on extensions `Ext(f, dir, ρ)` using balancedness of `F`. -/
lemma sum_card_extSet_pow_le (F : RootedBipartiteGraph) (hbal : F.IsBalanced)
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (s : ℕ) (dir : Bool) (ρ : RootV F → (Fin F.edgeCount → K)) :
    ∑ f : PolyTuple K F.nonroots.card F.edgeCount (s * F.edgeCount),
      (extSet F f dir ρ).card ^ s ≤
      (s * F.nonroots.card) ^ (s * F.nonroots.card) *
        (Fintype.card (expSet (F.edgeCount + F.edgeCount) (s * F.edgeCount) → K)) ^
          F.nonroots.card := by
  let a := F.nonroots.card
  let b := F.edgeCount
  let d := s * b
  let q := Fintype.card K
  let P := Fintype.card (expSet (b + b) d → K)
  let Psi := Fin s → (NonRootV F → (Fin b → K))
  let GoodPsi : Finset Psi :=
    Finset.univ.filter (fun ψ => ∀ i : Fin s, Function.Injective (embed F dir ρ (ψ i)))
  have hslot_card : Fintype.card (Fin s × NonRootV F) = s * a := by
    rw [Fintype.card_prod, Fintype.card_fin, card_nonRootV]
  let eSlot : Fin s × NonRootV F ≃ Fin (s * a) := Fintype.equivFinOfCardEq hslot_card
  let slotVal : Psi → Fin (s * a) → PolyVert K b := fun ψ x =>
    embed F dir ρ (ψ (eSlot.symm x).1) (eSlot.symm x).2.1
  let pat : Psi → (Fin (s * a) → Fin (s * a)) := fun ψ x =>
    (Finset.univ.filter (fun y : Fin (s * a) => slotVal ψ y = slotVal ψ x)).min'
      ⟨x, by simp⟩
  have hslot_pat : ∀ ψ x, slotVal ψ (pat ψ x) = slotVal ψ x := by
    intro ψ x
    have hmem := Finset.min'_mem
      (Finset.univ.filter (fun y : Fin (s * a) => slotVal ψ y = slotVal ψ x)) ⟨x, by simp⟩
    exact (Finset.mem_filter.mp hmem).2
  have hpat_eq_iff : ∀ ψ x y, pat ψ x = pat ψ y ↔ slotVal ψ x = slotVal ψ y := by
    intro ψ x y
    constructor
    · intro h
      rw [← hslot_pat ψ x, h, hslot_pat ψ y]
    · intro h
      dsimp only [pat]
      congr 1
      ext z
      simp [h]
  have hcard_V : ∀ ψ : Psi,
      (nonrootVertsUpto F dir ρ ψ s).card = (Finset.univ.image (pat ψ)).card := by
    intro ψ
    symm
    refine Finset.card_bij (fun r _ => slotVal ψ r) ?_ ?_ ?_
    · intro r _
      simp only [nonrootVertsUpto, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_image]
      exact ⟨(eSlot.symm r).1, (eSlot.symm r).1.isLt, (eSlot.symm r).2.1,
        by simp [RootedBipartiteGraph.nonroots, (eSlot.symm r).2.2], rfl⟩
    · intro r₁ hr₁ r₂ hr₂ heq
      rcases Finset.mem_image.mp hr₁ with ⟨x₁, _, rfl⟩
      rcases Finset.mem_image.mp hr₂ with ⟨x₂, _, rfl⟩
      rw [hslot_pat, hslot_pat] at heq
      exact (hpat_eq_iff ψ x₁ x₂).mpr heq
    · intro z hz
      simp only [nonrootVertsUpto, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_image] at hz
      rcases hz with ⟨i, _, u, hu, rfl⟩
      have hu' : u ∉ F.roots := by simpa [RootedBipartiteGraph.nonroots] using hu
      let x := eSlot (i, ⟨u, hu'⟩)
      refine ⟨pat ψ x, Finset.mem_image_of_mem _ (Finset.mem_univ x), ?_⟩
      rw [hslot_pat]
      simp [slotVal, x]
  have hcard_pat : ∀ π : Fin (s * a) → Fin (s * a),
      (Finset.univ.filter (fun ψ : Psi => pat ψ = π)).card ≤
        q ^ (b * (Finset.univ.image π).card) := by
    intro π
    let Rep := Finset.univ.image π
    have hRep_card : Fintype.card (Rep → (Fin b → K)) = q ^ (b * Rep.card) := by
      rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, ← pow_mul]
    rw [← hRep_card, ← Finset.card_univ]
    refine Finset.card_le_card_of_injOn
      (fun ψ (r : Rep) => ψ (eSlot.symm r.1).1 (eSlot.symm r.1).2)
      (fun _ _ => Finset.mem_univ _) ?_
    intro ψ₁ hψ₁ ψ₂ hψ₂ heq
    have hπ₁ : pat ψ₁ = π := (Finset.mem_filter.mp hψ₁).2
    have hπ₂ : pat ψ₂ = π := (Finset.mem_filter.mp hψ₂).2
    ext i u j
    let x := eSlot (i, u)
    let r : Rep := ⟨π x, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩
    have h1 : slotVal ψ₁ x = slotVal ψ₁ r.1 := by
      rw [← hslot_pat ψ₁ x, hπ₁]
    have h2 : slotVal ψ₂ x = slotVal ψ₂ r.1 := by
      rw [← hslot_pat ψ₂ x, hπ₂]
    have hvec_r : ψ₁ (eSlot.symm r.1).1 (eSlot.symm r.1).2 =
        ψ₂ (eSlot.symm r.1).1 (eSlot.symm r.1).2 := congr_fun heq r
    have hsr : slotVal ψ₁ r.1 = slotVal ψ₂ r.1 := by
      dsimp only [slotVal, embed, vecOf]
      rw [dif_neg (eSlot.symm r.1).2.2, dif_neg (eSlot.symm r.1).2.2, hvec_r]
    have hsx : slotVal ψ₁ x = slotVal ψ₂ x := h1.trans (hsr.trans h2.symm)
    dsimp only [slotVal, x] at hsx
    rw [Equiv.symm_apply_apply] at hsx
    have hveq := ((embed_eq_iff F dir ρ (ψ₁ i) (ψ₂ i) u.1 u.1).mp hsx).2
    dsimp only [vecOf] at hveq
    rw [dif_neg u.2, dif_neg u.2] at hveq
    exact congr_fun hveq j
  -- Rewrite the LHS by expanding `|Ext|^s` and swapping the double sum
  have hlhs :
      ∑ f : PolyTuple K a b d, (extSet F f dir ρ).card ^ s =
      ∑ ψ ∈ GoodPsi,
        (Finset.univ.filter (fun f : PolyTuple K a b d =>
          ∀ p ∈ edgePairsUpto F dir ρ ψ s, ∀ ℓ : Fin a,
            MvPolynomial.eval (Fin.append p.1 p.2) (toMvPoly (f ℓ)) = 0)).card := by
    have hpow : ∀ f : PolyTuple K a b d,
        (extSet F f dir ρ).card ^ s =
        (GoodPsi.filter (fun ψ =>
          ∀ p ∈ edgePairsUpto F dir ρ ψ s, ∀ ℓ : Fin a,
            MvPolynomial.eval (Fin.append p.1 p.2) (toMvPoly (f ℓ)) = 0)).card := by
      intro f
      rw [← Fintype.card_piFinset_const]
      congr 1
      ext ψ
      simp only [Fintype.mem_piFinset, extSet, GoodPsi, Finset.mem_filter, Finset.mem_univ,
        true_and, edgePairsUpto, Finset.mem_biUnion, Finset.mem_image]
      constructor
      · intro h
        refine ⟨fun i => (h i).1, ?_⟩
        rintro p ⟨i, _, e, rfl⟩ ℓ
        exact (polyGraph_adj_embed_iff F f dir ρ (ψ i) e).mp ((h i).2 e) ℓ
      · rintro ⟨hinj, hedge⟩ i
        refine ⟨hinj i, fun e => ?_⟩
        rw [polyGraph_adj_embed_iff]
        exact hedge (edgePair F dir ρ (ψ i) e) ⟨i, i.isLt, e, rfl⟩
    simp_rw [hpow, Finset.card_filter]
    rw [Finset.sum_comm]
  rw [hlhs]
  -- Partition `GoodPsi` by the canonical pattern `pat ψ`
  have hpart :
      ∑ ψ ∈ GoodPsi,
        (Finset.univ.filter (fun f : PolyTuple K a b d =>
          ∀ p ∈ edgePairsUpto F dir ρ ψ s, ∀ ℓ : Fin a,
            MvPolynomial.eval (Fin.append p.1 p.2) (toMvPoly (f ℓ)) = 0)).card =
      ∑ π : Fin (s * a) → Fin (s * a),
        ∑ ψ ∈ GoodPsi.filter (fun ψ => pat ψ = π),
          (Finset.univ.filter (fun f : PolyTuple K a b d =>
            ∀ p ∈ edgePairsUpto F dir ρ ψ s, ∀ ℓ : Fin a,
              MvPolynomial.eval (Fin.append p.1 p.2) (toMvPoly (f ℓ)) = 0)).card := by
    symm
    exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
  rw [hpart]
  have hq_pos : 0 < q := Fintype.card_pos
  -- Each pattern class contributes at most `P ^ a`
  have hper_pat : ∀ π : Fin (s * a) → Fin (s * a),
      ∑ ψ ∈ GoodPsi.filter (fun ψ => pat ψ = π),
        (Finset.univ.filter (fun f : PolyTuple K a b d =>
          ∀ p ∈ edgePairsUpto F dir ρ ψ s, ∀ ℓ : Fin a,
            MvPolynomial.eval (Fin.append p.1 p.2) (toMvPoly (f ℓ)) = 0)).card ≤ P ^ a := by
    intro π
    let vπ := (Finset.univ.image π).card
    have hqpow_pos : 0 < q ^ (b * vπ) := Nat.pow_pos hq_pos
    refine Nat.le_of_mul_le_mul_right ?_ hqpow_pos
    rw [Finset.sum_mul]
    have hterm : ∀ ψ ∈ GoodPsi.filter (fun ψ => pat ψ = π),
        (Finset.univ.filter (fun f : PolyTuple K a b d =>
          ∀ p ∈ edgePairsUpto F dir ρ ψ s, ∀ ℓ : Fin a,
            MvPolynomial.eval (Fin.append p.1 p.2) (toMvPoly (f ℓ)) = 0)).card *
          q ^ (b * vπ) ≤ P ^ a := by
      intro ψ hψ
      have hψ_good : ψ ∈ GoodPsi := (Finset.mem_filter.mp hψ).1
      have hψ_pat : pat ψ = π := (Finset.mem_filter.mp hψ).2
      have hinj : ∀ i : Fin s, Function.Injective (embed F dir ρ (ψ i)) :=
        (Finset.mem_filter.mp hψ_good).2
      have hE_ub : (edgePairsUpto F dir ρ ψ s).card ≤ d + 1 :=
        le_trans (card_edgePairsUpto_le F dir ρ ψ s le_rfl) (Nat.le_succ d)
      have hbal_s := balanced_upto F hbal dir ρ ψ hinj s le_rfl
      rw [hcard_V ψ, hψ_pat] at hbal_s
      have hq_le : q ^ (b * vπ) ≤ q ^ (a * (edgePairsUpto F dir ρ ψ s).card) :=
        Nat.pow_le_pow_right hq_pos hbal_s
      calc (Finset.univ.filter (fun f : PolyTuple K a b d =>
              ∀ p ∈ edgePairsUpto F dir ρ ψ s, ∀ ℓ : Fin a,
                MvPolynomial.eval (Fin.append p.1 p.2) (toMvPoly (f ℓ)) = 0)).card *
              q ^ (b * vπ)
          ≤ (Finset.univ.filter (fun f : PolyTuple K a b d =>
              ∀ p ∈ edgePairsUpto F dir ρ ψ s, ∀ ℓ : Fin a,
                MvPolynomial.eval (Fin.append p.1 p.2) (toMvPoly (f ℓ)) = 0)).card *
              q ^ (a * (edgePairsUpto F dir ρ ψ s).card) :=
            Nat.mul_le_mul_left _ hq_le
        _ = P ^ a := card_vanishing_pairs (edgePairsUpto F dir ρ ψ s) hE_ub
    calc ∑ ψ ∈ GoodPsi.filter (fun ψ => pat ψ = π),
            (Finset.univ.filter (fun f : PolyTuple K a b d =>
              ∀ p ∈ edgePairsUpto F dir ρ ψ s, ∀ ℓ : Fin a,
                MvPolynomial.eval (Fin.append p.1 p.2) (toMvPoly (f ℓ)) = 0)).card *
              q ^ (b * vπ)
        ≤ ∑ _ψ ∈ GoodPsi.filter (fun ψ => pat ψ = π), P ^ a := Finset.sum_le_sum hterm
      _ = (GoodPsi.filter (fun ψ => pat ψ = π)).card * P ^ a := by simp
      _ ≤ (Finset.univ.filter (fun ψ : Psi => pat ψ = π)).card * P ^ a :=
          Nat.mul_le_mul_right _ (Finset.card_le_card fun ψ hψ => by
            simp [(Finset.mem_filter.mp hψ).2])
      _ ≤ q ^ (b * vπ) * P ^ a := Nat.mul_le_mul_right _ (hcard_pat π)
      _ = P ^ a * q ^ (b * vπ) := mul_comm _ _
  calc ∑ π : Fin (s * a) → Fin (s * a),
          ∑ ψ ∈ GoodPsi.filter (fun ψ => pat ψ = π),
            (Finset.univ.filter (fun f : PolyTuple K a b d =>
              ∀ p ∈ edgePairsUpto F dir ρ ψ s, ∀ ℓ : Fin a,
                MvPolynomial.eval (Fin.append p.1 p.2) (toMvPoly (f ℓ)) = 0)).card
      ≤ ∑ _π : Fin (s * a) → Fin (s * a), P ^ a :=
        Finset.sum_le_sum fun π _ => hper_pat π
    _ = (s * a) ^ (s * a) * P ^ a := by
        simp [Fintype.card_fin]

/- ### Section 5: Vertex Deletion, Blowup-Freeness, and Existence of a Dense Graph -/

/-- Any graph homomorphism from a connected `BipartiteGraph` to a bipartite graph on `L ⊕ R`
maps `sideA` and `sideB` coherently to the two summands (up to a single boolean flip `dir`). -/
lemma connected_bipartite_hom_side (H : BipartiteGraph) {L R : Type*}
    {G : SimpleGraph (L ⊕ R)}
    (hLL : ∀ x₁ x₂ : L, ¬ G.Adj (Sum.inl x₁) (Sum.inl x₂))
    (hRR : ∀ y₁ y₂ : R, ¬ G.Adj (Sum.inr y₁) (Sum.inr y₂))
    (φ : H.graph →g G) :
    ∃ dir : Bool, ∀ v : H.V, (φ v).isLeft = (decide (v ∈ H.sideA) != dir) := by
  obtain ⟨v₀⟩ := H.connected.nonempty
  let dir : Bool := (decide (v₀ ∈ H.sideA)) != (φ v₀).isLeft
  refine ⟨dir, fun v => ?_⟩
  have hwalk : ∀ {u w : H.V} (q : H.graph.Walk u w),
      (φ u).isLeft = (decide (u ∈ H.sideA) != dir) →
      (φ w).isLeft = (decide (w ∈ H.sideA) != dir) := by
    intro u w q
    induction q with
    | nil => exact id
    | @cons u x w hadj _ ih =>
      intro hu
      apply ih
      have hGadj : G.Adj (φ u) (φ x) := φ.map_adj hadj
      have hside : decide (x ∈ H.sideA) = !decide (u ∈ H.sideA) := by
        rcases H.bipartite_adj u x hadj with ⟨hA, hB⟩ | ⟨hB, hA⟩
        · simp [hA, H.not_mem_sideA_of_mem_sideB hB]
        · simp [hA, H.not_mem_sideA_of_mem_sideB hB]
      have hphi : (φ x).isLeft = !(φ u).isLeft := by
        cases hφu : φ u with
        | inl xu =>
          cases hφx : φ x with
          | inl xx => rw [hφu, hφx] at hGadj; exact absurd hGadj (hLL xu xx)
          | inr yx => simp
        | inr yu =>
          cases hφx : φ x with
          | inl xx => simp
          | inr yx => rw [hφu, hφx] at hGadj; exact absurd hGadj (hRR yu yx)
      rw [hphi, hu, hside]
      cases decide (u ∈ H.sideA) <;> cases dir <;> decide
  obtain ⟨p⟩ := H.connected v₀ v
  refine hwalk p ?_
  dsimp only [dir]
  cases decide (v₀ ∈ H.sideA) <;> cases (φ v₀).isLeft <;> decide

/-- Extract the underlying coordinate vector in `K ^ b` from a vertex of `PolyVert K b`. -/
def getVec {K : Type} {b : ℕ} : PolyVert K b → (Fin b → K)
  | Sum.inl x => x
  | Sum.inr x => x

lemma toSide_getVec (F : RootedBipartiteGraph) {K : Type} {b : ℕ} (dir : Bool)
    (v : F.V) (z : PolyVert K b) (hz : z.isLeft = (decide (v ∈ F.sideA) != dir)) :
    toSide F dir v (getVec z) = z := by
  unfold toSide
  cases z <;> simp only [Sum.isLeft_inl, Sum.isLeft_inr] at hz <;>
    rw [← hz] <;> simp [getVec]

/-- Root embeddings `(dir, ρ)` with strictly more than `C_dich` extensions in `polyGraph f`. -/
noncomputable def badRoots (F : RootedBipartiteGraph) {K : Type} [Field K] [Fintype K]
    [DecidableEq K] {d : ℕ} (C_dich : ℕ)
    (f : PolyTuple K F.nonroots.card F.edgeCount d) :
    Finset (Bool × (RootV F → (Fin F.edgeCount → K))) :=
  Finset.univ.filter (fun dr => C_dich < (extSet F f dr.1 dr.2).card)

/-- Vertices to delete: the images of a fixed root `r₀` under all bad root embeddings. -/
noncomputable def delVerts (F : RootedBipartiteGraph) (r₀ : RootV F)
    {K : Type} [Field K] [Fintype K] [DecidableEq K] {d : ℕ} (C_dich : ℕ)
    (f : PolyTuple K F.nonroots.card F.edgeCount d) :
    Finset (PolyVert K F.edgeCount) :=
  (badRoots F C_dich f).image (fun dr => toSide F dr.1 r₀.1 (dr.2 r₀))

/-- Adjacency in the graph obtained from `polyGraph f` by isolating all vertices in `D`. -/
def cleanAdj {K : Type} [Field K] {a b d : ℕ} (f : PolyTuple K a b d)
    (D : Finset (PolyVert K b)) (u v : PolyVert K b) : Prop :=
  (polyGraph f).Adj u v ∧ u ∉ D ∧ v ∉ D

noncomputable instance {K : Type} [Field K] [DecidableEq K] {a b d : ℕ}
    (f : PolyTuple K a b d) (D : Finset (PolyVert K b)) :
    DecidableRel (cleanAdj f D) := by
  intro u v
  unfold cleanAdj
  infer_instance

/-- The cleaned graph obtained from `polyGraph f` by deleting all edges incident to `D`. -/
def cleanGraph {K : Type} [Field K] {a b d : ℕ} (f : PolyTuple K a b d)
    (D : Finset (PolyVert K b)) : SimpleGraph (PolyVert K b) where
  Adj := cleanAdj f D
  symm := ⟨fun _ _ ⟨h1, h2, h3⟩ => ⟨h1.symm, h3, h2⟩⟩
  loopless := ⟨fun u ⟨h1, _, _⟩ => (polyGraph f).loopless.irrefl u h1⟩

noncomputable instance {K : Type} [Field K] [DecidableEq K] {a b d : ℕ}
    (f : PolyTuple K a b d) (D : Finset (PolyVert K b)) :
    DecidableRel (cleanGraph f D).Adj :=
  inferInstanceAs (DecidableRel (cleanAdj f D))

/-- Deleting all edges incident to `D` removes at most `|K|^b * |D|` edges from `polyGraph f`. -/
lemma card_edgeFinset_polyGraph_le_cleanGraph_add {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {a b d : ℕ} (f : PolyTuple K a b d) (D : Finset (PolyVert K b)) :
    (polyGraph f).edgeFinset.card ≤
      (cleanGraph f D).edgeFinset.card + (Fintype.card K) ^ b * D.card := by
  rw [card_edgeFinset_bipartiteSum (polyGraph f) (fun _ _ h => h) (fun _ _ h => h)]
  rw [card_edgeFinset_bipartiteSum (cleanGraph f D) (fun _ _ h => h.1) (fun _ _ h => h.1)]
  let Epoly := Finset.univ.filter (fun p : (Fin b → K) × (Fin b → K) =>
    (polyGraph f).Adj (Sum.inl p.1) (Sum.inr p.2))
  let Eclean := Finset.univ.filter (fun p : (Fin b → K) × (Fin b → K) =>
    (cleanGraph f D).Adj (Sum.inl p.1) (Sum.inr p.2))
  change Epoly.card ≤ Eclean.card + (Fintype.card K) ^ b * D.card
  have hsub : Eclean ⊆ Epoly := by
    intro p hp
    simp only [Eclean, Epoly, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact hp.1
  rw [← Finset.card_sdiff_add_card_eq_card hsub, add_comm]
  refine Nat.add_le_add_left ?_ _
  let incPairs : PolyVert K b → Finset ((Fin b → K) × (Fin b → K)) := fun v =>
    match v with
    | Sum.inl x => Finset.univ.image (fun y : Fin b → K => (x, y))
    | Sum.inr y => Finset.univ.image (fun x : Fin b → K => (x, y))
  have hsdiff_sub : Epoly \ Eclean ⊆ D.biUnion incPairs := by
    intro p hp
    rw [Finset.mem_sdiff] at hp
    simp only [Epoly, Eclean, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hnot : ¬ (Sum.inl p.1 ∉ D ∧ Sum.inr p.2 ∉ D) :=
      fun h => hp.2 ⟨hp.1, h.1, h.2⟩
    by_cases h1 : Sum.inl p.1 ∈ D
    · exact Finset.mem_biUnion.mpr ⟨Sum.inl p.1, h1,
        Finset.mem_image.mpr ⟨p.2, Finset.mem_univ _, rfl⟩⟩
    · have h2 : Sum.inr p.2 ∈ D := by
        by_contra h2
        exact hnot ⟨h1, h2⟩
      exact Finset.mem_biUnion.mpr ⟨Sum.inr p.2, h2,
        Finset.mem_image.mpr ⟨p.1, Finset.mem_univ _, rfl⟩⟩
  have hinc_card : ∀ v : PolyVert K b, (incPairs v).card ≤ (Fintype.card K) ^ b := by
    intro v
    cases v with
    | inl x =>
      refine le_trans Finset.card_image_le ?_
      simp
    | inr y =>
      refine le_trans Finset.card_image_le ?_
      simp
  calc (Epoly \ Eclean).card
      ≤ (D.biUnion incPairs).card := Finset.card_le_card hsdiff_sub
    _ ≤ ∑ v ∈ D, (incPairs v).card := Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ D, (Fintype.card K) ^ b := Finset.sum_le_sum fun v _ => hinc_card v
    _ = (Fintype.card K) ^ b * D.card := by simp [mul_comm]

/-- After isolating `delVerts F r₀ C_dich f`, the graph `cleanGraph` contains no copy of
`F.blowup (C_dich + 1)`. -/
lemma cleanGraph_free_blowup (F : RootedBipartiteGraph) (r₀ : RootV F)
    {K : Type} [Field K] [Fintype K] [DecidableEq K] {d : ℕ} (C_dich : ℕ)
    (f : PolyTuple K F.nonroots.card F.edgeCount d) :
    (F.blowup (C_dich + 1)).Free (cleanGraph f (delVerts F r₀ C_dich f)) := by
  rintro ⟨φ⟩
  let H := F.blowupBipartite (C_dich + 1) (Nat.succ_pos C_dich)
  obtain ⟨dir, hdir⟩ := connected_bipartite_hom_side H
    (G := cleanGraph f (delVerts F r₀ C_dich f)) (fun _ _ h => h.1) (fun _ _ h => h.1) φ.toHom
  let ρ : RootV F → (Fin F.edgeCount → K) := fun r => getVec (φ (Sum.inl r))
  let ψ : Fin (C_dich + 1) → (NonRootV F → (Fin F.edgeCount → K)) :=
    fun i u => getVec (φ (Sum.inr (i, u)))
  have hlayer : ∀ (i : Fin (C_dich + 1)) (v : F.V),
      embed F dir ρ (ψ i) v = φ (F.blowupLayer i v) := by
    intro i v
    dsimp only [embed, vecOf, RootedBipartiteGraph.blowupLayer]
    by_cases hv : v ∈ F.roots
    · rw [dif_pos hv, dif_pos hv]
      have hside : (φ (Sum.inl ⟨v, hv⟩)).isLeft = (decide (v ∈ F.sideA) != dir) := by
        have h1 := hdir (Sum.inl ⟨v, hv⟩)
        have hiff : (Sum.inl ⟨v, hv⟩ : RootedBipartiteGraph.BlowupVert F (C_dich + 1)) ∈ H.sideA ↔
            v ∈ F.sideA := by
          dsimp only [H, RootedBipartiteGraph.blowupBipartite]
          rw [Finset.mem_filter]
          simp [RootedBipartiteGraph.blowupProj]
        simpa only [SimpleGraph.Copy.toHom_apply, hiff] using h1
      exact toSide_getVec F dir v (φ (Sum.inl ⟨v, hv⟩)) hside
    · rw [dif_neg hv, dif_neg hv]
      have hside : (φ (Sum.inr (i, ⟨v, hv⟩))).isLeft = (decide (v ∈ F.sideA) != dir) := by
        have h1 := hdir (Sum.inr (i, ⟨v, hv⟩))
        have hiff :
            (Sum.inr (i, ⟨v, hv⟩) : RootedBipartiteGraph.BlowupVert F (C_dich + 1)) ∈ H.sideA ↔
            v ∈ F.sideA := by
          dsimp only [H, RootedBipartiteGraph.blowupBipartite]
          rw [Finset.mem_filter]
          simp [RootedBipartiteGraph.blowupProj]
        simpa only [SimpleGraph.Copy.toHom_apply, hiff] using h1
      exact toSide_getVec F dir v (φ (Sum.inr (i, ⟨v, hv⟩))) hside
  have hproj_layer : ∀ (i : Fin (C_dich + 1)) (v : F.V),
      RootedBipartiteGraph.blowupProj (F.blowupLayer i v) = v := by
    intro i v
    unfold RootedBipartiteGraph.blowupLayer RootedBipartiteGraph.blowupProj
    split_ifs <;> rfl
  have hmem_ext : ∀ i : Fin (C_dich + 1), ψ i ∈ extSet F f dir ρ := by
    intro i
    simp only [extSet, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro u v huv
      rw [hlayer i u, hlayer i v] at huv
      have hle := φ.injective huv
      have hp := congr_arg RootedBipartiteGraph.blowupProj hle
      rwa [hproj_layer, hproj_layer] at hp
    · intro e
      rw [hlayer i e.1.1, hlayer i e.1.2]
      exact (φ.toHom.map_adj (F.blowupLayer_adj i e.2.2.2)).1
  obtain ⟨u₀, hu₀⟩ := F.nonrootsA_nonempty
  have hu₀_nr : u₀ ∉ F.roots := (Finset.mem_sdiff.mp hu₀).2
  have hψ_inj : Function.Injective ψ := by
    intro i j hij
    have h1 : φ (F.blowupLayer i u₀) = φ (F.blowupLayer j u₀) := by
      rw [← hlayer i u₀, ← hlayer j u₀, hij]
    have h2 := φ.injective h1
    simp only [RootedBipartiteGraph.blowupLayer, dif_neg hu₀_nr, Sum.inr.injEq,
      Prod.mk.injEq] at h2
    exact h2.1
  have hcard_ext : C_dich + 1 ≤ (extSet F f dir ρ).card := by
    have hsub : Finset.univ.image ψ ⊆ extSet F f dir ρ := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      exact hmem_ext i
    calc C_dich + 1
        = (Finset.univ : Finset (Fin (C_dich + 1))).card := by simp
      _ = (Finset.univ.image ψ).card := (Finset.card_image_of_injective _ hψ_inj).symm
      _ ≤ (extSet F f dir ρ).card := Finset.card_le_card hsub
  have hbad : (dir, ρ) ∈ badRoots F C_dich f := by
    simp only [badRoots, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hdel : toSide F dir r₀.1 (ρ r₀) ∈ delVerts F r₀ C_dich f :=
    Finset.mem_image.mpr ⟨(dir, ρ), hbad, rfl⟩
  -- Yet `r₀` has a neighbor in `F`, so `φ (Sum.inl r₀)` has an incident edge in `cleanGraph`,
  -- contradicting `φ (Sum.inl r₀) ∈ delVerts`.
  have hne : r₀.1 ≠ u₀ := fun h => hu₀_nr (h ▸ r₀.2)
  obtain ⟨p⟩ := F.connected r₀.1 u₀
  cases p with
  | nil => exact absurd rfl hne
  | @cons _ w _ hadj _ =>
    let i0 : Fin (C_dich + 1) := ⟨0, Nat.succ_pos C_dich⟩
    have hadj_blow : (F.blowup (C_dich + 1)).Adj (F.blowupLayer i0 r₀.1) (F.blowupLayer i0 w) :=
      F.blowupLayer_adj i0 hadj
    have hadj_clean := φ.toHom.map_adj hadj_blow
    have hnot_del : φ (F.blowupLayer i0 r₀.1) ∉ delVerts F r₀ C_dich f := hadj_clean.2.1
    have hphi_r0 : φ (F.blowupLayer i0 r₀.1) = toSide F dir r₀.1 (ρ r₀) := by
      rw [← hlayer i0 r₀.1]
      simp [embed, vecOf, r₀.2]
    exact hnot_del (hphi_r0 ▸ hdel)

/-- For every prime `p ≥ p₁` and field `K` of size `p ^ 2`, there exists an `F.blowup t`-free
graph on `PolyVert K F.edgeCount` (`2 * p ^ (2 * b)` vertices) with at least
`p ^ (2 * (2 * b - a)) / 2` edges. -/
lemma exists_good_cleanGraph (F : RootedBipartiteGraph)
    (hbal : F.IsBalanced) (hden : F.DensityGeOne) :
    ∃ (t p₁ : ℕ), 1 ≤ t ∧
      ∀ (p : ℕ), p.Prime → p₁ ≤ p →
        ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K], Fintype.card K = p ^ 2 →
          ∃ (G : SimpleGraph (PolyVert K F.edgeCount)) (_ : DecidableRel G.Adj),
            (F.blowup t).Free G ∧
            p ^ (2 * (2 * F.edgeCount - F.nonroots.card)) ≤ 2 * G.edgeFinset.card := by
  let a := F.nonroots.card
  let b := F.edgeCount
  let r := F.roots.card
  let s := 4 * b * r
  let d := s * b
  have hb_pos : 1 ≤ b := F.edgeCount_pos
  have hr_pos : 1 ≤ r := Finset.card_pos.mpr F.roots_nonempty
  have hab : a ≤ b := hden
  have hbr_pos : 1 ≤ b * r := Nat.mul_pos hb_pos hr_pos
  have hd_pos : 1 ≤ d := by
    have hs_pos : 1 ≤ s := Nat.mul_pos (Nat.mul_pos (by decide) hb_pos) hr_pos
    exact Nat.mul_pos hs_pos hb_pos
  obtain ⟨C_dich, p₀, hdich⟩ := extSet_dichotomy F d hd_pos
  let M_pat := (s * a) ^ (s * a)
  refine ⟨C_dich + 1, max p₀ (4 * M_pat + 2), Nat.succ_pos C_dich, fun p hp hp₁ K _ _ _ hcard => ?_⟩
  let q := Fintype.card K
  let P := Fintype.card (expSet (b + b) d → K)
  have hq_eq : q = p ^ 2 := hcard
  have hq_pos : 0 < q := Fintype.card_pos
  have hp_ge_p0 : p₀ ≤ p := le_trans (le_max_left _ _) hp₁
  have hp_ge_4M : 4 * M_pat + 2 ≤ p := le_trans (le_max_right _ _) hp₁
  obtain ⟨r₀_v, hr₀_mem⟩ := F.roots_nonempty
  let r₀ : RootV F := ⟨r₀_v, hr₀_mem⟩
  -- Step 5a: Markov + dichotomy bound on `∑ f, (badRoots F C_dich f).card`
  let S_bad := ∑ f : PolyTuple K a b d, (badRoots F C_dich f).card
  let S_G := ∑ f : PolyTuple K a b d, (polyGraph f).edgeFinset.card
  let S_clean := ∑ f : PolyTuple K a b d,
    (cleanGraph f (delVerts F r₀ C_dich f)).edgeFinset.card
  have hbad_pow : ∀ (f : PolyTuple K a b d)
      (dr : Bool × (RootV F → (Fin b → K))),
      dr ∈ badRoots F C_dich f →
      q ^ (3 * b * r) ≤ (extSet F f dr.1 dr.2).card ^ s := by
    intro f dr hdr
    have hgt : C_dich < (extSet F f dr.1 dr.2).card := (Finset.mem_filter.mp hdr).2
    have hcases := hdich p hp hp_ge_p0 K hcard f dr.1 dr.2
    have hsq : p ^ 3 ≤ (extSet F f dr.1 dr.2).card ^ 2 := by
      rcases hcases with hle | hge
      · omega
      · exact hge
    calc q ^ (3 * b * r)
        = (p ^ 2) ^ (3 * b * r) := by rw [hq_eq]
      _ = (p ^ 3) ^ (2 * b * r) := by rw [← pow_mul, ← pow_mul]; congr 1; ring
      _ ≤ ((extSet F f dr.1 dr.2).card ^ 2) ^ (2 * b * r) := Nat.pow_le_pow_left hsq _
      _ = (extSet F f dr.1 dr.2).card ^ s := by rw [← pow_mul]; congr 1; dsimp only [s]; ring
  have hbad_sum : S_bad * q ^ (3 * b * r) ≤ 2 * q ^ (b * r) * M_pat * P ^ a := by
    have h1 : ∀ f : PolyTuple K a b d,
        (badRoots F C_dich f).card * q ^ (3 * b * r) ≤
          ∑ dr : Bool × (RootV F → (Fin b → K)), (extSet F f dr.1 dr.2).card ^ s := by
      intro f
      calc (badRoots F C_dich f).card * q ^ (3 * b * r)
          = ∑ _dr ∈ badRoots F C_dich f, q ^ (3 * b * r) := by simp
        _ ≤ ∑ dr ∈ badRoots F C_dich f, (extSet F f dr.1 dr.2).card ^ s :=
            Finset.sum_le_sum fun dr hdr => hbad_pow f dr hdr
        _ ≤ ∑ dr : Bool × (RootV F → (Fin b → K)), (extSet F f dr.1 dr.2).card ^ s :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    calc S_bad * q ^ (3 * b * r)
        = ∑ f : PolyTuple K a b d, (badRoots F C_dich f).card * q ^ (3 * b * r) := by
            rw [Finset.sum_mul]
      _ ≤ ∑ f : PolyTuple K a b d,
            ∑ dr : Bool × (RootV F → (Fin b → K)), (extSet F f dr.1 dr.2).card ^ s :=
          Finset.sum_le_sum fun f _ => h1 f
      _ = ∑ dr : Bool × (RootV F → (Fin b → K)),
            ∑ f : PolyTuple K a b d, (extSet F f dr.1 dr.2).card ^ s := Finset.sum_comm
      _ ≤ ∑ _dr : Bool × (RootV F → (Fin b → K)), M_pat * P ^ a :=
          Finset.sum_le_sum fun dr _ => sum_card_extSet_pow_le F hbal s dr.1 dr.2
      _ = Fintype.card (Bool × (RootV F → (Fin b → K))) * (M_pat * P ^ a) := by simp
      _ = 2 * q ^ (b * r) * M_pat * P ^ a := by
          have hcard_dr : Fintype.card (Bool × (RootV F → (Fin b → K))) = 2 * q ^ (b * r) := by
            rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fun, Fintype.card_fun,
              Fintype.card_fin, card_rootV, ← pow_mul]
          rw [hcard_dr]
          ring
  -- Step 5b: Total edge sum and edge-loss bound
  have hSG_eq : S_G * q ^ a = P ^ a * q ^ (2 * b) := sum_card_edgeFinset_polyGraph a b d
  have hSG_le : S_G ≤ S_clean + q ^ b * S_bad := by
    calc S_G
        ≤ ∑ f : PolyTuple K a b d,
            ((cleanGraph f (delVerts F r₀ C_dich f)).edgeFinset.card +
              q ^ b * (badRoots F C_dich f).card) := by
          refine Finset.sum_le_sum fun f _ => ?_
          have hdel_le : (delVerts F r₀ C_dich f).card ≤ (badRoots F C_dich f).card :=
            Finset.card_image_le
          exact le_trans (card_edgeFinset_polyGraph_le_cleanGraph_add f _)
            (Nat.add_le_add_left (Nat.mul_le_mul_left _ hdel_le) _)
      _ = S_clean + q ^ b * S_bad := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  -- Step 5c: Compare error term `4 * M_pat * q^(b*r + b + a)` against `q^(3*b*r + 2*b)`
  have h4M_le_q : 4 * M_pat ≤ q := by
    have hp_le_sq : p ≤ p ^ 2 := by
      have hp1 : 1 ≤ p := hp.one_lt.le
      calc p = p * 1 := (mul_one p).symm
        _ ≤ p * p := Nat.mul_le_mul_left p hp1
        _ = p ^ 2 := (sq p).symm
    omega
  have herr_le : 4 * M_pat * q ^ (b * r + b + a) ≤ q ^ (3 * b * r + 2 * b) := by
    have hexp : 1 + (b * r + b + a) ≤ 3 * b * r + 2 * b := by
      have h3 : 3 * b * r = 3 * (b * r) := by ring
      omega
    calc 4 * M_pat * q ^ (b * r + b + a)
        ≤ q * q ^ (b * r + b + a) := Nat.mul_le_mul_right _ h4M_le_q
      _ = q ^ (1 + (b * r + b + a)) := by
          symm
          rw [pow_add, pow_one]
      _ ≤ q ^ (3 * b * r + 2 * b) := Nat.pow_le_pow_right hq_pos hexp
  -- Step 5d: Deduce `P ^ a * q ^ (2 * b - a) ≤ 2 * S_clean`
  have hmain1 : 2 * P ^ a * q ^ (3 * b * r + 2 * b) ≤
      2 * S_clean * q ^ a * q ^ (3 * b * r) + P ^ a * q ^ (3 * b * r + 2 * b) := by
    have hmul := Nat.mul_le_mul_right (2 * q ^ a * q ^ (3 * b * r)) hSG_le
    have hlhs_eq : S_G * (2 * q ^ a * q ^ (3 * b * r)) =
        2 * P ^ a * q ^ (3 * b * r + 2 * b) := by
      calc S_G * (2 * q ^ a * q ^ (3 * b * r))
          = 2 * (S_G * q ^ a) * q ^ (3 * b * r) := by ring
        _ = 2 * (P ^ a * q ^ (2 * b)) * q ^ (3 * b * r) := by rw [hSG_eq]
        _ = 2 * P ^ a * (q ^ (3 * b * r) * q ^ (2 * b)) := by ring
        _ = 2 * P ^ a * q ^ (3 * b * r + 2 * b) := by rw [← pow_add]
    have hrhs_le : (S_clean + q ^ b * S_bad) * (2 * q ^ a * q ^ (3 * b * r)) ≤
        2 * S_clean * q ^ a * q ^ (3 * b * r) + P ^ a * q ^ (3 * b * r + 2 * b) := by
      have hexpand : (S_clean + q ^ b * S_bad) * (2 * q ^ a * q ^ (3 * b * r)) =
          2 * S_clean * q ^ a * q ^ (3 * b * r) +
            2 * q ^ a * q ^ b * (S_bad * q ^ (3 * b * r)) := by ring
      rw [hexpand]
      refine Nat.add_le_add_left ?_ _
      calc 2 * q ^ a * q ^ b * (S_bad * q ^ (3 * b * r))
          ≤ 2 * q ^ a * q ^ b * (2 * q ^ (b * r) * M_pat * P ^ a) :=
            Nat.mul_le_mul_left _ hbad_sum
        _ = P ^ a * (4 * M_pat * (q ^ (b * r) * q ^ b * q ^ a)) := by ring
        _ = P ^ a * (4 * M_pat * q ^ (b * r + b + a)) := by rw [← pow_add, ← pow_add]
        _ ≤ P ^ a * q ^ (3 * b * r + 2 * b) := Nat.mul_le_mul_left _ herr_le
    exact hlhs_eq ▸ le_trans hmul hrhs_le
  have hmain2 : P ^ a * q ^ (3 * b * r + 2 * b) ≤ 2 * S_clean * q ^ a * q ^ (3 * b * r) := by
    have hsplit : 2 * P ^ a * q ^ (3 * b * r + 2 * b) =
        P ^ a * q ^ (3 * b * r + 2 * b) + P ^ a * q ^ (3 * b * r + 2 * b) := by ring
    omega
  have hmain3 : P ^ a * q ^ (2 * b) ≤ 2 * S_clean * q ^ a := by
    refine Nat.le_of_mul_le_mul_right ?_ (Nat.pow_pos hq_pos (n := 3 * b * r))
    calc P ^ a * q ^ (2 * b) * q ^ (3 * b * r)
        = P ^ a * (q ^ (3 * b * r) * q ^ (2 * b)) := by ring
      _ = P ^ a * q ^ (3 * b * r + 2 * b) := by rw [← pow_add]
      _ ≤ 2 * S_clean * q ^ a * q ^ (3 * b * r) := hmain2
  have hmain4 : P ^ a * q ^ (2 * b - a) ≤
      ∑ f : PolyTuple K a b d, 2 * (cleanGraph f (delVerts F r₀ C_dich f)).edgeFinset.card := by
    rw [← Finset.mul_sum]
    refine Nat.le_of_mul_le_mul_right ?_ (Nat.pow_pos hq_pos (n := a))
    have hsub_add : (2 * b - a) + a = 2 * b := by omega
    calc P ^ a * q ^ (2 * b - a) * q ^ a
        = P ^ a * (q ^ (2 * b - a) * q ^ a) := by ring
      _ = P ^ a * q ^ (2 * b) := by rw [← pow_add, hsub_add]
      _ ≤ 2 * S_clean * q ^ a := hmain3
  -- Step 5e: Pigeonhole to pick a concrete polynomial tuple `f`
  have hexists : ∃ f : PolyTuple K a b d,
      q ^ (2 * b - a) ≤ 2 * (cleanGraph f (delVerts F r₀ C_dich f)).edgeFinset.card := by
    by_contra hnone
    push Not at hnone
    have hne : (Finset.univ : Finset (PolyTuple K a b d)).Nonempty :=
      ⟨fun _ _ => 0, Finset.mem_univ _⟩
    have hlt := Finset.sum_lt_sum_of_nonempty hne (fun f _ => hnone f)
    have hcard_tuple : Fintype.card (PolyTuple K a b d) = P ^ a := by
      simp [PolyTuple, P]
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, hcard_tuple] at hlt
    omega
  obtain ⟨f, hf⟩ := hexists
  refine ⟨cleanGraph f (delVerts F r₀ C_dich f), inferInstance,
    cleanGraph_free_blowup F r₀ C_dich f, ?_⟩
  have hpow_eq : p ^ (2 * (2 * b - a)) = q ^ (2 * b - a) := by
    rw [hq_eq, ← pow_mul]
  exact hpow_eq ▸ hf

/- ### Section 6: Padding to `n` Vertices, Bertrand's Postulate, and Main Lower Bound -/

/-- Adjacency of `G` padded with `k` isolated vertices. -/
def padAdj {V : Type*} (G : SimpleGraph V) (k : ℕ) : V ⊕ Fin k → V ⊕ Fin k → Prop
  | Sum.inl u, Sum.inl v => G.Adj u v
  | _, _ => False

instance {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    DecidableRel (padAdj G k) := by
  intro x y
  cases x <;> cases y <;> unfold padAdj <;> infer_instance

/-- The graph `G` padded with `k` isolated vertices on `V ⊕ Fin k`. -/
def padGraph {V : Type*} (G : SimpleGraph V) (k : ℕ) : SimpleGraph (V ⊕ Fin k) where
  Adj := padAdj G k
  symm := ⟨by
    intro x y h
    cases x <;> cases y
    · exact h.symm
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨by
    intro x h
    cases x
    · exact G.loopless.irrefl _ h
    · exact h⟩

instance {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    DecidableRel (padGraph G k).Adj :=
  inferInstanceAs (DecidableRel (padAdj G k))

lemma card_edgeFinset_padGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    (padGraph G k).edgeFinset.card = G.edgeFinset.card := by
  symm
  refine Finset.card_bij (fun e _ => e.map Sum.inl) ?_ ?_ ?_
  · intro e he
    rw [SimpleGraph.mem_edgeFinset] at he ⊢
    induction e using Sym2.ind with
    | _ u v =>
      simpa [padGraph, padAdj] using he
  · intro e₁ _ e₂ _ h
    exact Sym2.map.injective Sum.inl_injective h
  · intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ x y =>
      cases x with
      | inl u =>
        cases y with
        | inl v =>
          refine ⟨s(u, v), ?_, rfl⟩
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
          exact he
        | inr _ => exact False.elim he
      | inr _ => exact False.elim he

lemma padGraph_free {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hfree : H.Free G) (hno_iso : ∀ w : W, ∃ w' : W, H.Adj w w') (k : ℕ) :
    H.Free (padGraph G k) := by
  rintro ⟨φ⟩
  have hleft : ∀ w : W, ∃ v : V, φ w = Sum.inl v := by
    intro w
    obtain ⟨w', hadj⟩ := hno_iso w
    have hpad : (padGraph G k).Adj (φ w) (φ w') := φ.toHom.map_adj hadj
    cases hφw : φ w with
    | inl v => exact ⟨v, rfl⟩
    | inr _ => rw [hφw] at hpad; exact False.elim hpad
  let ψ : W → V := fun w => Classical.choose (hleft w)
  have hψ : ∀ w : W, φ w = Sum.inl (ψ w) := fun w => Classical.choose_spec (hleft w)
  have hψ_inj : Function.Injective ψ := by
    intro w₁ w₂ h
    apply φ.injective
    change φ w₁ = φ w₂
    rw [hψ w₁, hψ w₂, h]
  have hψ_adj : ∀ {w₁ w₂ : W}, H.Adj w₁ w₂ → G.Adj (ψ w₁) (ψ w₂) := by
    intro w₁ w₂ hadj
    have hpad : (padGraph G k).Adj (φ w₁) (φ w₂) := φ.toHom.map_adj hadj
    rw [hψ w₁, hψ w₂] at hpad
    exact hpad
  exact hfree ⟨⟨⟨ψ, hψ_adj⟩, hψ_inj⟩⟩

lemma card_edgeFinset_le_extremalNumber_of_le {V W : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph W} {n : ℕ}
    (hfree : H.Free G) (hno_iso : ∀ w : W, ∃ w' : W, H.Adj w w')
    (hle : Fintype.card V ≤ n) :
    G.edgeFinset.card ≤ extremalNumber n H := by
  let k := n - Fintype.card V
  have hcard : Fintype.card (V ⊕ Fin k) = n := by
    rw [Fintype.card_sum, Fintype.card_fin]
    omega
  rw [← hcard, ← card_edgeFinset_padGraph G k]
  exact SimpleGraph.card_edgeFinset_le_extremalNumber (padGraph_free hfree hno_iso k)

lemma blowup_no_isolated (F : RootedBipartiteGraph) {t : ℕ} (ht : 1 ≤ t)
    (w : RootedBipartiteGraph.BlowupVert F t) :
    ∃ w', (F.blowup t).Adj w w' := by
  obtain ⟨r₀, hr₀⟩ := F.roots_nonempty
  obtain ⟨u₀, hu₀⟩ := F.nonrootsA_nonempty
  have hu₀_nr : u₀ ∉ F.roots := (Finset.mem_sdiff.mp hu₀).2
  let x₀ : RootedBipartiteGraph.BlowupVert F t := Sum.inl ⟨r₀, hr₀⟩
  let y₀ : RootedBipartiteGraph.BlowupVert F t := Sum.inr (⟨0, ht⟩, ⟨u₀, hu₀_nr⟩)
  have hxy : x₀ ≠ y₀ := by simp [x₀, y₀]
  have hex_ne : ∃ z, w ≠ z := by
    by_cases hwx : w = x₀
    · exact ⟨y₀, hwx ▸ hxy⟩
    · exact ⟨x₀, hwx⟩
  obtain ⟨z, hwz⟩ := hex_ne
  obtain ⟨p⟩ := F.blowup_connected ht w z
  cases p with
  | nil => exact absurd rfl hwz
  | @cons _ w' _ hadj _ => exact ⟨w', hadj⟩

end BukhConlon

/-- Bukh–Conlon random algebraic lower bound: for every balanced rooted bipartite graph `F`
with density `|V \ R| ≤ e(F)`, there exists a blowup multiplicity `t ≥ 1`, a constant `c > 0`,
and a threshold `n₀` such that `ex(n, F^t) ≥ c * n ^ (2 - |V \ R| / e(F))` for all `n ≥ n₀`. -/
theorem bukh_conlon_lower_bound (F : RootedBipartiteGraph)
    (hbal : F.IsBalanced) (hden : F.DensityGeOne) :
    ∃ t : ℕ, 1 ≤ t ∧ ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ,
      ∀ n : ℕ, n₀ ≤ n →
        c * (n : ℝ) ^ (2 - (F.nonroots.card : ℝ) / (F.edgeCount : ℝ)) ≤
          (extremalNumber n (F.blowup t) : ℝ) := by
  classical
  obtain ⟨t, p₁, ht, hgood⟩ := BukhConlon.exists_good_cleanGraph F hbal hden
  let a := F.nonroots.card
  let b := F.edgeCount
  have hb_pos : 1 ≤ b := F.edgeCount_pos
  have hab : a ≤ b := hden
  let p₂ := max p₁ 2
  have hp₁_le_p₂ : p₁ ≤ p₂ := le_max_left _ _
  have h2_le_p₂ : 2 ≤ p₂ := le_max_right _ _
  let α : ℝ := 2 - (a : ℝ) / (b : ℝ)
  have hb_real_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb_pos
  have hα_nonneg : 0 ≤ α := by
    have hdiv_le : (a : ℝ) / (b : ℝ) ≤ 1 := by
      rw [div_le_one hb_real_pos]
      exact_mod_cast hab
    dsimp only [α]
    linarith
  let B : ℕ := 2 * 2 ^ (2 * b)
  have hB_pos : (0 : ℝ) < (B : ℝ) := by positivity
  let c : ℝ := (2 * (B : ℝ) ^ α)⁻¹
  have hc_pos : 0 < c := by
    dsimp only [c]
    exact inv_pos.mpr (mul_pos two_pos (Real.rpow_pos_of_pos hB_pos α))
  let n₀ : ℕ := 2 * (2 * p₂) ^ (2 * b)
  refine ⟨t, ht, c, hc_pos, n₀, fun n hn => ?_⟩
  -- Pick the largest `m` with `2 * m ^ (2 * b) ≤ n`
  let S := (Finset.range (n + 1)).filter (fun x => 2 * x ^ (2 * b) ≤ n)
  have h2p₂_mem : 2 * p₂ ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_range]
    have hpow_ge : 2 * p₂ ≤ (2 * p₂) ^ (2 * b) :=
      Nat.le_self_pow (by omega) (2 * p₂)
    have hle_n : 2 * (2 * p₂) ^ (2 * b) ≤ n := hn
    exact ⟨by omega, hle_n⟩
  let m := S.max' ⟨2 * p₂, h2p₂_mem⟩
  have hm_mem : m ∈ S := Finset.max'_mem S ⟨2 * p₂, h2p₂_mem⟩
  have hm_le : 2 * m ^ (2 * b) ≤ n := (Finset.mem_filter.mp hm_mem).2
  have h2p₂_le_m : 2 * p₂ ≤ m := Finset.le_max' S (2 * p₂) h2p₂_mem
  have hm_succ_gt : n < 2 * (m + 1) ^ (2 * b) := by
    by_contra hle
    push Not at hle
    have hmem : m + 1 ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_range]
      have hpow_ge : m + 1 ≤ (m + 1) ^ (2 * b) :=
        Nat.le_self_pow (by omega) (m + 1)
      exact ⟨by omega, hle⟩
    have := Finset.le_max' S (m + 1) hmem
    omega
  -- Apply Bertrand's postulate to `k = m / 2`
  let k := m / 2
  have hk_ge_p₂ : p₂ ≤ k := by omega
  have hk_ne : k ≠ 0 := by omega
  obtain ⟨p, hp, hkp, hp2k⟩ := Nat.exists_prime_lt_and_le_two_mul k hk_ne
  have hp_ge_p₁ : p₁ ≤ p := by omega
  have hp_le_m : p ≤ m := by omega
  have hm1_le_2p : m + 1 ≤ 2 * p := by omega
  have h2p_le_n : 2 * p ^ (2 * b) ≤ n := by
    calc 2 * p ^ (2 * b)
        ≤ 2 * m ^ (2 * b) := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hp_le_m _)
      _ ≤ n := hm_le
  have hn_le_Bp : n ≤ B * p ^ (2 * b) := by
    have h1 : n ≤ 2 * (m + 1) ^ (2 * b) := le_of_lt hm_succ_gt
    calc n ≤ 2 * (m + 1) ^ (2 * b) := h1
      _ ≤ 2 * (2 * p) ^ (2 * b) := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hm1_le_2p _)
      _ = B * p ^ (2 * b) := by rw [mul_pow]; dsimp only [B]; ring
  -- Instantiate `K = GaloisField p 2` and apply `exists_good_cleanGraph` + padding
  have : Fact p.Prime := ⟨hp⟩
  let : Fintype (GaloisField p 2) := Fintype.ofFinite (GaloisField p 2)
  have hKcard : Fintype.card (GaloisField p 2) = p ^ 2 := by
    rw [Fintype.card_eq_nat_card]
    exact GaloisField.card p 2 (by decide)
  obtain ⟨G, hdecG, hfreeG, hedgeG⟩ := hgood p hp hp_ge_p₁ (GaloisField p 2) hKcard
  let : DecidableRel G.Adj := hdecG
  have hVcard : Fintype.card (BukhConlon.PolyVert (GaloisField p 2) b) ≤ n := by
    rw [BukhConlon.card_polyVert, hKcard, ← pow_mul]
    exact h2p_le_n
  have hex_ge : G.edgeFinset.card ≤ extremalNumber n (F.blowup t) :=
    BukhConlon.card_edgeFinset_le_extremalNumber_of_le hfreeG
      (BukhConlon.blowup_no_isolated F ht) hVcard
  have hnat_bound : p ^ (2 * (2 * b - a)) ≤ 2 * extremalNumber n (F.blowup t) :=
    le_trans hedgeG (Nat.mul_le_mul_left 2 hex_ge)
  -- Convert the natural-number bound into the desired real-power bound
  have hn_real : (n : ℝ) ≤ (B : ℝ) * (p : ℝ) ^ (2 * b) := by
    exact_mod_cast hn_le_Bp
  have hexp_eq : ((2 * b : ℕ) : ℝ) * α = ((2 * (2 * b - a) : ℕ) : ℝ) := by
    have hsub : ((2 * b - a : ℕ) : ℝ) = 2 * (b : ℝ) - (a : ℝ) := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    dsimp only [α]
    push_cast [hsub]
    have hb_ne : (b : ℝ) ≠ 0 := ne_of_gt hb_real_pos
    field_simp [hb_ne]
  have hp_rpow : ((p : ℝ) ^ (2 * b)) ^ α = ((p ^ (2 * (2 * b - a)) : ℕ) : ℝ) := by
    rw [← Real.rpow_natCast (p : ℝ) (2 * b), ← Real.rpow_mul (Nat.cast_nonneg p),
      hexp_eq, Real.rpow_natCast, Nat.cast_pow]
  have hbound_real : ((p ^ (2 * (2 * b - a)) : ℕ) : ℝ) ≤
      2 * (extremalNumber n (F.blowup t) : ℝ) := by
    exact_mod_cast hnat_bound
  have hrpow_le : (n : ℝ) ^ α ≤ (2 * (B : ℝ) ^ α) * (extremalNumber n (F.blowup t) : ℝ) := by
    calc (n : ℝ) ^ α
        ≤ ((B : ℝ) * (p : ℝ) ^ (2 * b)) ^ α :=
          Real.rpow_le_rpow (Nat.cast_nonneg n) hn_real hα_nonneg
      _ = (B : ℝ) ^ α * ((p : ℝ) ^ (2 * b)) ^ α :=
          Real.mul_rpow (le_of_lt hB_pos) (pow_nonneg (Nat.cast_nonneg p) _)
      _ = (B : ℝ) ^ α * ((p ^ (2 * (2 * b - a)) : ℕ) : ℝ) := by rw [hp_rpow]
      _ ≤ (B : ℝ) ^ α * (2 * (extremalNumber n (F.blowup t) : ℝ)) :=
          mul_le_mul_of_nonneg_left hbound_real (Real.rpow_nonneg (le_of_lt hB_pos) α)
      _ = (2 * (B : ℝ) ^ α) * (extremalNumber n (F.blowup t) : ℝ) := by ring
  have hdenom_pos : (0 : ℝ) < 2 * (B : ℝ) ^ α :=
    mul_pos two_pos (Real.rpow_pos_of_pos hB_pos α)
  calc c * (n : ℝ) ^ α
      ≤ c * ((2 * (B : ℝ) ^ α) * (extremalNumber n (F.blowup t) : ℝ)) :=
        mul_le_mul_of_nonneg_left hrpow_le (le_of_lt hc_pos)
    _ = (c * (2 * (B : ℝ) ^ α)) * (extremalNumber n (F.blowup t) : ℝ) := by ring
    _ = (extremalNumber n (F.blowup t) : ℝ) := by
        dsimp only [c]
        rw [inv_mul_cancel₀ (ne_of_gt hdenom_pos), one_mul]

end Erdos571
