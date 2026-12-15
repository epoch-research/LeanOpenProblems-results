import FormalConjecturesUtil
import Submission.RootedGraph
import Submission.EtaleBezout

/-!
# Algebraic Lower Bound for Rational Turán Exponents

This file proves the general algebraic lower bound on the extremal number of a blowup of any
balanced rooted bipartite graph `F : RootedBipartiteGraph r a`:
there exists `t ≥ 1` and `c₁ > 0` such that for all sufficiently large `n`,
`c₁ * n ^ (2 - a / b) ≤ extremalNumber n (F.blowupFin t)`, where `b = F.edgeFinset.card`.
-/

open SimpleGraph Finset Polynomial

namespace Erdos571

universe u

/- ### Section 1: Hall's Marriage Matching for Balanced Rooted Bipartite Graphs -/

namespace RootedBipartiteGraph

variable {r a : ℕ} (F : RootedBipartiteGraph r a)

/-- Canonical enumeration of `F.G.edgeFinset` by `Fin F.G.edgeFinset.card`. -/
noncomputable def edgeEnum : Fin F.G.edgeFinset.card ≃ F.G.edgeFinset :=
  F.G.edgeFinset.equivFin.symm

lemma card_fst_image_mul_le (S : Finset (Fin a × Fin F.G.edgeFinset.card)) :
    S.card ≤ F.G.edgeFinset.card * (S.image Prod.fst).card := by
  have hsub : S ⊆ (S.image Prod.fst) ×ˢ (Finset.univ : Finset (Fin F.G.edgeFinset.card)) := by
    intro x hx
    rw [Finset.mem_product]
    exact ⟨Finset.mem_image_of_mem Prod.fst hx, Finset.mem_univ x.2⟩
  calc S.card
    _ ≤ ((S.image Prod.fst) ×ˢ (Finset.univ : Finset (Fin F.G.edgeFinset.card))).card :=
      Finset.card_le_card hsub
    _ = (S.image Prod.fst).card * F.G.edgeFinset.card := by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    _ = F.G.edgeFinset.card * (S.image Prod.fst).card := mul_comm _ _

/-- Target set of incident edge-equation pairs `(i, j) : Fin b × Fin a` for a variable `(u, k)`. -/
noncomputable def incidentTarget (uk : Fin a × Fin F.G.edgeFinset.card) :
    Finset (Fin F.G.edgeFinset.card × Fin a) :=
  (Finset.univ.filter (fun i : Fin F.G.edgeFinset.card =>
    Sum.inr uk.1 ∈ (F.edgeEnum i).1)) ×ˢ (Finset.univ : Finset (Fin a))

lemma card_incidentEdges_eq_filter (U : Finset (Fin a)) :
    (F.incidentEdges U).card =
      (Finset.univ.filter (fun i : Fin F.G.edgeFinset.card =>
        ∃ u ∈ U, Sum.inr u ∈ (F.edgeEnum i).1)).card := by
  refine Finset.card_bij (fun e he => F.edgeEnum.symm ⟨e, (Finset.mem_filter.mp he).1⟩) ?_ ?_ ?_
  · intro e he
    simp only [incidentEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    simpa using he.2
  · intro e₁ he₁ e₂ he₂ h
    have hsub := F.edgeEnum.symm.injective h
    exact congrArg Subtype.val hsub
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    refine ⟨(F.edgeEnum i).1, ?_, ?_⟩
    · simp only [incidentEdges, Finset.mem_filter]
      exact ⟨(F.edgeEnum i).2, hi⟩
    · exact F.edgeEnum.symm_apply_apply i

lemma mul_card_incidentEdges_le_biUnion (S : Finset (Fin a × Fin F.G.edgeFinset.card)) :
    a * (F.incidentEdges (S.image Prod.fst)).card ≤
      (S.biUnion F.incidentTarget).card := by
  let U := S.image Prod.fst
  let I := Finset.univ.filter (fun i : Fin F.G.edgeFinset.card =>
    ∃ u ∈ U, Sum.inr u ∈ (F.edgeEnum i).1)
  have hsub : I ×ˢ (Finset.univ : Finset (Fin a)) ⊆ S.biUnion F.incidentTarget := by
    rintro ⟨i, j⟩ hij
    simp only [I, U, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image, Prod.exists] at hij
    rcases hij.1 with ⟨u, ⟨u', k, huk, rfl⟩, hmem⟩
    rw [Finset.mem_biUnion]
    refine ⟨(u', k), huk, ?_⟩
    simp [incidentTarget, hmem]
  calc a * (F.incidentEdges U).card
    _ = a * I.card := by rw [F.card_incidentEdges_eq_filter U]
    _ = (I ×ˢ (Finset.univ : Finset (Fin a))).card := by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]
    _ ≤ (S.biUnion F.incidentTarget).card := Finset.card_le_card hsub

/-- By `F.IsBalanced` and Hall's Marriage Theorem, there is a bijection matching each variable
`(u, k) : Fin a × Fin b` to an edge-equation `(i, j) : Fin b × Fin a` such that edge `i` is
incident to vertex `u`. -/
lemma exists_balanced_matching (hBal : F.IsBalanced) :
    ∃ μ : (Fin a × Fin F.G.edgeFinset.card) ≃ (Fin F.G.edgeFinset.card × Fin a),
      ∀ uk : Fin a × Fin F.G.edgeFinset.card,
        Sum.inr uk.1 ∈ (F.edgeEnum (μ uk).1).1 := by
  have hHall : ∀ S : Finset (Fin a × Fin F.G.edgeFinset.card),
      S.card ≤ (S.biUnion F.incidentTarget).card := by
    intro S
    calc S.card
      _ ≤ F.G.edgeFinset.card * (S.image Prod.fst).card := F.card_fst_image_mul_le S
      _ = (S.image Prod.fst).card * F.G.edgeFinset.card := mul_comm _ _
      _ ≤ a * (F.incidentEdges (S.image Prod.fst)).card := hBal (S.image Prod.fst)
      _ ≤ (S.biUnion F.incidentTarget).card := F.mul_card_incidentEdges_le_biUnion S
  obtain ⟨f, hf_inj, hf_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective F.incidentTarget).mp hHall
  have hf_bij : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hf_inj, ?_⟩
    simp [mul_comm]
  refine ⟨Equiv.ofBijective f hf_bij, fun uk => ?_⟩
  have hm := hf_mem uk
  simp only [incidentTarget, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
    true_and] at hm
  exact hm.1

end RootedBipartiteGraph

/- ### Section 2: Multivariate Lagrange Interpolation in `IterPoly` -/

namespace IterPoly

variable {K : Type u} [Field K] [DecidableEq K]

/-- 1-factor polynomial in `IterPoly K m` taking value `1` at `p₀` and `0` at `q` (for `p₀ ≠ q`). -/
noncomputable def lagrangeFactor {m : ℕ} (p₀ q : Fin m → K) : IterPoly K m :=
  if h : p₀ = q then
    1
  else
    let hk : ∃ k : Fin m, p₀ k ≠ q k := Function.ne_iff.mp h
    let k := Classical.choose hk
    constPoly ((p₀ k - q k)⁻¹) * (varPoly k - constPoly (q k))

lemma degBound_lagrangeFactor {m : ℕ} (p₀ q : Fin m → K) :
    DegBound 1 (lagrangeFactor p₀ q) := by
  dsimp [lagrangeFactor]
  split_ifs with h
  · exact degBound_one 1
  · have h1 : DegBound 0 (constPoly ((p₀ (Classical.choose (Function.ne_iff.mp h)) -
        q (Classical.choose (Function.ne_iff.mp h)))⁻¹) : IterPoly K m) :=
      degBound_constPoly 0 _
    have h2 : DegBound 1 (varPoly (Classical.choose (Function.ne_iff.mp h)) -
        constPoly (q (Classical.choose (Function.ne_iff.mp h))) : IterPoly K m) :=
      degBound_sub (degBound_varPoly le_rfl _) (degBound_constPoly 1 _)
    simpa only [zero_add] using degBound_mul h1 h2

lemma eval_lagrangeFactor_self {m : ℕ} (p₀ q : Fin m → K) (hne : p₀ ≠ q) :
    eval p₀ (lagrangeFactor p₀ q) = 1 := by
  dsimp [lagrangeFactor]
  rw [dif_neg hne]
  set hk := Function.ne_iff.mp hne
  set k := Classical.choose hk
  have hk_spec : p₀ k ≠ q k := Classical.choose_spec hk
  rw [map_mul, eval_constPoly, map_sub, eval_varPoly, eval_constPoly,
    inv_mul_cancel₀ (sub_ne_zero.mpr hk_spec)]

lemma eval_lagrangeFactor_other {m : ℕ} (p₀ q : Fin m → K) (hne : p₀ ≠ q) :
    eval q (lagrangeFactor p₀ q) = 0 := by
  dsimp [lagrangeFactor]
  rw [dif_neg hne]
  rw [map_mul, map_sub, eval_varPoly, eval_constPoly, eval_constPoly, sub_self, mul_zero]

/-- Multivariate Lagrange interpolant at index `α` for a family of points `pts : ι → (Fin m → K)`. -/
noncomputable def lagrangeInterp {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (pts : ι → (Fin m → K)) (α : ι) : IterPoly K m :=
  ∏ β ∈ Finset.univ.erase α, lagrangeFactor (pts α) (pts β)

lemma degBound_lagrangeInterp {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (pts : ι → (Fin m → K)) (α : ι) :
    DegBound (Fintype.card ι) (lagrangeInterp pts α) := by
  dsimp [lagrangeInterp]
  have h1 := degBound_prod (Finset.univ.erase α)
    (fun β => lagrangeFactor (pts α) (pts β)) 1
    (fun β _ => degBound_lagrangeFactor (pts α) (pts β))
  rw [mul_one] at h1
  have hcard : (Finset.univ.erase α).card ≤ Fintype.card ι := by
    simp
  exact degBound_mono hcard h1

lemma eval_lagrangeInterp {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {pts : ι → (Fin m → K)} (hinj : Function.Injective pts) (α β : ι) :
    eval (pts β) (lagrangeInterp pts α) = if β = α then 1 else 0 := by
  dsimp [lagrangeInterp]
  rw [map_prod]
  split_ifs with hβα
  · subst hβα
    apply Finset.prod_eq_one
    intro γ hγ
    have hne : γ ≠ β := (Finset.mem_erase.mp hγ).1
    exact eval_lagrangeFactor_self (pts β) (pts γ) (fun h => hne (hinj h.symm))
  · apply Finset.prod_eq_zero (i := β)
    · exact Finset.mem_erase.mpr ⟨hβα, Finset.mem_univ β⟩
    · exact eval_lagrangeFactor_other (pts α) (pts β) (fun h => hβα (hinj h.symm))

omit [DecidableEq K] in
lemma gradAt_constPoly_mul {m : ℕ} (z : Fin m → K) (c : K) (P : IterPoly K m) :
    gradAt z (constPoly c * P) = c • gradAt z P := by
  rw [gradAt_mul, gradAt_constPoly, smul_zero, add_zero, eval_constPoly]

end IterPoly

/- ### Section 3: Bipartite Algebraic Host Graph and 1-Point Edge Counting -/

section AlgGraph

variable {K : Type u} [Field K] [Fintype K] [DecidableEq K]

/-- Vertex type of the bipartite algebraic host graph: `Bool × (Fin b → K)`. -/
abbrev AlgVert (K : Type u) (b : ℕ) : Type u :=
  Bool × (Fin b → K)

/-- Space of `a`-tuples of polynomials in `b + b` variables of degree at most `D_poly`. -/
noncomputable abbrev PolySpace (K : Type u) [CommRing K] (a b D_poly : ℕ) : Type u :=
  Fin a → IterPoly.BoundedPoly K (b + b) D_poly

/-- Given two vertices `u v : AlgVert K b` in opposite parts, order their `Fin b → K` coordinates
so that the `false`-endpoint comes first and the `true`-endpoint comes second. -/
def edgePoint {b : ℕ} (u v : AlgVert K b) : Fin (b + b) → K :=
  Fin.append (cond u.1 v.2 u.2) (cond u.1 u.2 v.2)

omit [Field K] [Fintype K] [DecidableEq K] in
lemma edgePoint_symm {b : ℕ} {u v : AlgVert K b} (h : u.1 ≠ v.1) :
    edgePoint u v = edgePoint v u := by
  rcases u with ⟨bu, xu⟩
  rcases v with ⟨bv, xv⟩
  cases bu <;> cases bv <;> simp_all [edgePoint]

/-- Left `b` coordinates of `z : Fin (b + b) → K`. -/
def leftHalf {b : ℕ} (z : Fin (b + b) → K) : Fin b → K :=
  fun k => z (Fin.castAdd b k)

/-- Right `b` coordinates of `z : Fin (b + b) → K`. -/
def rightHalf {b : ℕ} (z : Fin (b + b) → K) : Fin b → K :=
  fun k => z (Fin.natAdd b k)

omit [Field K] [Fintype K] [DecidableEq K] in
@[simp]
lemma leftHalf_append {b : ℕ} (x y : Fin b → K) :
    leftHalf (Fin.append x y) = x := by
  ext k
  exact Fin.append_left x y k

omit [Field K] [Fintype K] [DecidableEq K] in
@[simp]
lemma rightHalf_append {b : ℕ} (x y : Fin b → K) :
    rightHalf (Fin.append x y) = y := by
  ext k
  exact Fin.append_right x y k

omit [Field K] [Fintype K] [DecidableEq K] in
@[simp]
lemma append_leftHalf_rightHalf {b : ℕ} (z : Fin (b + b) → K) :
    Fin.append (leftHalf z) (rightHalf z) = z :=
  Fin.append_castAdd_natAdd

/-- The bipartite algebraic host graph `algGraph f` on `AlgVert K b`. -/
noncomputable def algGraph {a b D_poly : ℕ} (f : PolySpace K a b D_poly) :
    SimpleGraph (AlgVert K b) where
  Adj u v := u.1 ≠ v.1 ∧ ∀ j : Fin a, IterPoly.eval (edgePoint u v) (f j).1 = 0
  symm := ⟨fun _ _ ⟨hne, hz⟩ => ⟨hne.symm, by rw [edgePoint_symm hne.symm]; exact hz⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

noncomputable instance {a b D_poly : ℕ} (f : PolySpace K a b D_poly) :
    DecidableRel (algGraph f).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

/-- Common zero set of `f : PolySpace K a b D_poly` in `Fin (b + b) → K`. -/
noncomputable def zeroSet {a b D_poly : ℕ} (f : PolySpace K a b D_poly) :
    Finset (Fin (b + b) → K) :=
  Finset.univ.filter (fun z => ∀ j : Fin a, IterPoly.eval z (f j).1 = 0)

/-- Bijection between `(algGraph f).edgeFinset` and `zeroSet f`. -/
lemma card_edgeFinset_algGraph {a b D_poly : ℕ} (f : PolySpace K a b D_poly) :
    (algGraph f).edgeFinset.card = (zeroSet f).card := by
  symm
  refine Finset.card_bij (fun z _ => s(((false, leftHalf z) : AlgVert K b), (true, rightHalf z)))
    ?_ ?_ ?_
  · intro z hz
    simp only [zeroSet, Finset.mem_filter, Finset.mem_univ, true_and] at hz
    rw [SimpleGraph.mem_edgeFinset]
    refine ⟨Bool.false_ne_true, ?_⟩
    simpa [edgePoint, append_leftHalf_rightHalf] using hz
  · intro z₁ _ z₂ _ h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, _⟩
    · injection h1 with _ hx
      injection h2 with _ hy
      rw [← append_leftHalf_rightHalf z₁, ← append_leftHalf_rightHalf z₂, hx, hy]
    · injection h1 with hbool _
      cases hbool
  · intro e he
    rcases e with ⟨u, v⟩
    rw [SimpleGraph.mem_edgeFinset] at he
    rcases u with ⟨bu, xu⟩
    rcases v with ⟨bv, xv⟩
    rcases he with ⟨hne, hz⟩
    cases bu <;> cases bv
    · exact False.elim (hne rfl)
    · refine ⟨Fin.append xu xv, ?_, ?_⟩
      · simp only [zeroSet, Finset.mem_filter, Finset.mem_univ, true_and]
        simpa [edgePoint] using hz
      · simp [leftHalf_append, rightHalf_append]
    · refine ⟨Fin.append xv xu, ?_, ?_⟩
      · simp only [zeroSet, Finset.mem_filter, Finset.mem_univ, true_and]
        simpa [edgePoint] using hz
      · rw [leftHalf_append, rightHalf_append, Sym2.eq_swap]
    · exact False.elim (hne rfl)

lemma card_edgeFinset_algGraph_le {a b D_poly : ℕ} (f : PolySpace K a b D_poly) :
    (algGraph f).edgeFinset.card ≤ (Fintype.card K) ^ (b + b) := by
  rw [card_edgeFinset_algGraph]
  calc (zeroSet f).card
    _ ≤ (Finset.univ : Finset (Fin (b + b) → K)).card := Finset.card_filter_le _ _
    _ = (Fintype.card K) ^ (b + b) := by simp

/-- Constant shift in `PolySpace K a b D_poly` by `c : Fin a → K`. -/
noncomputable def constShift {a b D_poly : ℕ} (c : Fin a → K) : PolySpace K a b D_poly :=
  fun j => ⟨IterPoly.constPoly (c j), IterPoly.degBound_constPoly D_poly (c j)⟩

lemma mem_zeroSet_add_constShift_iff {a b D_poly : ℕ} (f₀ : PolySpace K a b D_poly)
    (c : Fin a → K) (z : Fin (b + b) → K) :
    z ∈ zeroSet (f₀ + constShift c) ↔ c = fun j => -IterPoly.eval z (f₀ j).1 := by
  simp only [zeroSet, Finset.mem_filter, Finset.mem_univ, true_and, funext_iff]
  refine forall_congr' (fun j => ?_)
  change IterPoly.eval z ((f₀ j).1 + IterPoly.constPoly (c j)) = 0 ↔ c j = -IterPoly.eval z (f₀ j).1
  rw [map_add, IterPoly.eval_constPoly, add_comm, add_eq_zero_iff_eq_neg]

/-- By 1-point constant shift invariance, for any point `z : Fin (b + b) → K`,
`(card K) ^ a` times the number of `f` vanishing at `z` equals `card (PolySpace K a b D_poly)`. -/
lemma mul_card_zeroSet_point {a b D_poly : ℕ} (z : Fin (b + b) → K) :
    (Fintype.card K) ^ a *
      (Finset.univ.filter (fun f : PolySpace K a b D_poly => z ∈ zeroSet f)).card =
      Fintype.card (PolySpace K a b D_poly) := by
  have h1 : (Fintype.card K) ^ a *
      (Finset.univ.filter (fun f : PolySpace K a b D_poly => z ∈ zeroSet f)).card =
      ∑ c : Fin a → K, ∑ f₀ : PolySpace K a b D_poly,
        if z ∈ zeroSet (f₀ + constShift c) then 1 else 0 := by
    have hinner : ∀ c : Fin a → K,
        (∑ f₀ : PolySpace K a b D_poly, if z ∈ zeroSet (f₀ + constShift c) then 1 else 0) =
        (Finset.univ.filter (fun f : PolySpace K a b D_poly => z ∈ zeroSet f)).card := by
      intro c
      rw [Finset.card_filter]
      exact Fintype.sum_equiv (Equiv.addRight (constShift c)) _ _ (fun _ => rfl)
    simp [hinner]
  rw [h1, Finset.sum_comm]
  have h2 : ∀ f₀ : PolySpace K a b D_poly,
      (∑ c : Fin a → K, if z ∈ zeroSet (f₀ + constShift c) then 1 else 0) = 1 := by
    intro f₀
    simp_rw [mem_zeroSet_add_constShift_iff]
    simp
  simp [h2]

/-- Exact first-moment identity for edges across `PolySpace K a b D_poly`. -/
lemma mul_sum_card_edgeFinset_algGraph (a b D_poly : ℕ) :
    (Fintype.card K) ^ a * (∑ f : PolySpace K a b D_poly, (algGraph f).edgeFinset.card) =
      (Fintype.card K) ^ (b + b) * Fintype.card (PolySpace K a b D_poly) := by
  have hcard : ∀ f : PolySpace K a b D_poly,
      (algGraph f).edgeFinset.card = ∑ z : Fin (b + b) → K, if z ∈ zeroSet f then 1 else 0 := by
    intro f
    rw [card_edgeFinset_algGraph, ← Finset.card_filter]
    congr 1
    ext z
    simp [zeroSet]
  simp_rw [hcard]
  rw [Finset.sum_comm, Finset.mul_sum]
  have hpt : ∀ z : Fin (b + b) → K,
      (Fintype.card K) ^ a *
        (∑ f : PolySpace K a b D_poly, if z ∈ zeroSet f then 1 else 0) =
        Fintype.card (PolySpace K a b D_poly) := by
    intro z
    rw [← Finset.card_filter]
    exact mul_card_zeroSet_point z
  simp_rw [hpt]
  simp

end AlgGraph

/- ### Section 4: Polynomial System of a Rooted Copy, Regular Bound, and Singular Perturbation -/

namespace RootedBipartiteGraph

variable {r a : ℕ} (F : RootedBipartiteGraph r a)

/-- Number of edges `b = #F.G.edgeFinset` of `F`. -/
abbrev numEdges : ℕ := F.G.edgeFinset.card

/-- First endpoint of edge `i : Fin F.numEdges`. -/
noncomputable def edgeFst (i : Fin F.numEdges) : Fin r ⊕ Fin a :=
  ((F.edgeEnum i).1).out.1

/-- Second endpoint of edge `i : Fin F.numEdges`. -/
noncomputable def edgeSnd (i : Fin F.numEdges) : Fin r ⊕ Fin a :=
  ((F.edgeEnum i).1).out.2

lemma mk_edgeFst_edgeSnd (i : Fin F.numEdges) :
    s(F.edgeFst i, F.edgeSnd i) = (F.edgeEnum i).1 :=
  Quot.out_eq _

lemma edgeFst_adj_edgeSnd (i : Fin F.numEdges) :
    F.G.Adj (F.edgeFst i) (F.edgeSnd i) := by
  have he := (F.edgeEnum i).2
  rw [← F.mk_edgeFst_edgeSnd i, SimpleGraph.mem_edgeFinset] at he
  exact he

/-- Color in `Bool` of a vertex `x : Fin r ⊕ Fin a` given root placement `w` and coloring `χ`. -/
def vertColor {K : Type u} (w : Fin r → AlgVert K F.numEdges) (χ : Fin a → Bool)
    (x : Fin r ⊕ Fin a) : Bool :=
  match x with
  | Sum.inl r₀ => (w r₀).1
  | Sum.inr u => χ u

/-- Host graph vertex in `AlgVert K F.numEdges` of `x : Fin r ⊕ Fin a` at coordinates `z`. -/
def vertAt {K : Type u} (w : Fin r → AlgVert K F.numEdges) (χ : Fin a → Bool)
    (z : Fin (a * F.numEdges) → K) (x : Fin r ⊕ Fin a) : AlgVert K F.numEdges :=
  (F.vertColor w χ x, match x with
    | Sum.inl r₀ => (w r₀).2
    | Sum.inr u => fun k => z (finProdFinEquiv (u, k)))

/-- Ordered left endpoint of edge `i` under `(w, χ)`. -/
noncomputable def edgeLeftVert {K : Type u} (w : Fin r → AlgVert K F.numEdges)
    (χ : Fin a → Bool) (i : Fin F.numEdges) : Fin r ⊕ Fin a :=
  cond (F.vertColor w χ (F.edgeFst i)) (F.edgeSnd i) (F.edgeFst i)

/-- Ordered right endpoint of edge `i` under `(w, χ)`. -/
noncomputable def edgeRightVert {K : Type u} (w : Fin r → AlgVert K F.numEdges)
    (χ : Fin a → Bool) (i : Fin F.numEdges) : Fin r ⊕ Fin a :=
  cond (F.vertColor w χ (F.edgeFst i)) (F.edgeFst i) (F.edgeSnd i)

lemma mk_edgeLeftVert_edgeRightVert {K : Type u} (w : Fin r → AlgVert K F.numEdges)
    (χ : Fin a → Bool) (i : Fin F.numEdges) :
    s(F.edgeLeftVert w χ i, F.edgeRightVert w χ i) = (F.edgeEnum i).1 := by
  dsimp [edgeLeftVert, edgeRightVert]
  cases F.vertColor w χ (F.edgeFst i)
  · exact F.mk_edgeFst_edgeSnd i
  · exact Sym2.eq_swap.trans (F.mk_edgeFst_edgeSnd i)

lemma mem_edgeEnum_iff_left_or_right {K : Type u} (w : Fin r → AlgVert K F.numEdges)
    (χ : Fin a → Bool) (i : Fin F.numEdges) (v : Fin r ⊕ Fin a) :
    v ∈ (F.edgeEnum i).1 ↔ v = F.edgeLeftVert w χ i ∨ v = F.edgeRightVert w χ i := by
  rw [← F.mk_edgeLeftVert_edgeRightVert w χ i, Sym2.mem_iff]

/-- Coordinate polynomial in `IterPoly K (a * F.numEdges)` for vertex `x` and coordinate `k`. -/
noncomputable def vertCoordPoly {K : Type u} [CommRing K]
    (w : Fin r → AlgVert K F.numEdges) (x : Fin r ⊕ Fin a) (k : Fin F.numEdges) :
    IterPoly K (a * F.numEdges) :=
  match x with
  | Sum.inl r₀ => IterPoly.constPoly ((w r₀).2 k)
  | Sum.inr u => IterPoly.varPoly (finProdFinEquiv (u, k))

lemma eval_vertCoordPoly {K : Type u} [CommRing K] (w : Fin r → AlgVert K F.numEdges)
    (χ : Fin a → Bool) (z : Fin (a * F.numEdges) → K) (x : Fin r ⊕ Fin a) (k : Fin F.numEdges) :
    IterPoly.eval z (F.vertCoordPoly w x k) = (F.vertAt w χ z x).2 k := by
  cases x with
  | inl r₀ => exact IterPoly.eval_constPoly z ((w r₀).2 k)
  | inr u => exact IterPoly.eval_varPoly z (finProdFinEquiv (u, k))

lemma degBound_vertCoordPoly {K : Type u} [CommRing K] (w : Fin r → AlgVert K F.numEdges)
    (x : Fin r ⊕ Fin a) (k : Fin F.numEdges) :
    IterPoly.DegBound 1 (F.vertCoordPoly w x k) := by
  cases x with
  | inl r₀ => exact IterPoly.degBound_constPoly 1 ((w r₀).2 k)
  | inr u => exact IterPoly.degBound_varPoly le_rfl (finProdFinEquiv (u, k))

/-- Substitution tuple in `Fin (b + b) → IterPoly K (a * b)` for edge `i : Fin b`. -/
noncomputable def edgeSubstPoly {K : Type u} [CommRing K]
    (w : Fin r → AlgVert K F.numEdges) (χ : Fin a → Bool) (i : Fin F.numEdges) :
    Fin (F.numEdges + F.numEdges) → IterPoly K (a * F.numEdges) :=
  Fin.append (F.vertCoordPoly w (F.edgeLeftVert w χ i))
    (F.vertCoordPoly w (F.edgeRightVert w χ i))

lemma degBound_edgeSubstPoly {K : Type u} [CommRing K]
    (w : Fin r → AlgVert K F.numEdges) (χ : Fin a → Bool) (i : Fin F.numEdges)
    (idx : Fin (F.numEdges + F.numEdges)) :
    IterPoly.DegBound 1 (F.edgeSubstPoly w χ i idx) := by
  refine Fin.addCases (fun k => ?_) (fun k => ?_) idx
  · dsimp [edgeSubstPoly]
    rw [Fin.append_left]
    exact F.degBound_vertCoordPoly w (F.edgeLeftVert w χ i) k
  · dsimp [edgeSubstPoly]
    rw [Fin.append_right]
    exact F.degBound_vertCoordPoly w (F.edgeRightVert w χ i) k

/-- Evaluation point in `Fin (b + b) → K` for edge `i : Fin b` at copy coordinates `z`. -/
noncomputable def edgePt {K : Type u} [CommRing K]
    (w : Fin r → AlgVert K F.numEdges) (χ : Fin a → Bool)
    (z : Fin (a * F.numEdges) → K) (i : Fin F.numEdges) :
    Fin (F.numEdges + F.numEdges) → K :=
  fun idx => IterPoly.eval z (F.edgeSubstPoly w χ i idx)

lemma edgePt_eq_edgePoint {K : Type u} [CommRing K]
    (w : Fin r → AlgVert K F.numEdges) (χ : Fin a → Bool)
    (z : Fin (a * F.numEdges) → K) (i : Fin F.numEdges) :
    F.edgePt w χ z i =
      edgePoint (F.vertAt w χ z (F.edgeFst i)) (F.vertAt w χ z (F.edgeSnd i)) := by
  ext idx
  refine Fin.addCases (fun k => ?_) (fun k => ?_) idx
  · dsimp [edgePt, edgeSubstPoly, edgePoint, edgeLeftVert]
    rw [Fin.append_left, Fin.append_left, F.eval_vertCoordPoly w χ z]
    change (F.vertAt w χ z (cond (F.vertColor w χ (F.edgeFst i)) (F.edgeSnd i) (F.edgeFst i))).2 k =
      (cond (F.vertColor w χ (F.edgeFst i)) (F.vertAt w χ z (F.edgeSnd i)).2 (F.vertAt w χ z (F.edgeFst i)).2) k
    cases F.vertColor w χ (F.edgeFst i) <;> rfl
  · dsimp [edgePt, edgeSubstPoly, edgePoint, edgeRightVert]
    rw [Fin.append_right, Fin.append_right, F.eval_vertCoordPoly w χ z]
    change (F.vertAt w χ z (cond (F.vertColor w χ (F.edgeFst i)) (F.edgeFst i) (F.edgeSnd i))).2 k =
      (cond (F.vertColor w χ (F.edgeFst i)) (F.vertAt w χ z (F.edgeFst i)).2 (F.vertAt w χ z (F.edgeSnd i)).2) k
    cases F.vertColor w χ (F.edgeFst i) <;> rfl

lemma leftHalf_edgePt {K : Type u} [CommRing K]
    (w : Fin r → AlgVert K F.numEdges) (χ : Fin a → Bool)
    (z : Fin (a * F.numEdges) → K) (i : Fin F.numEdges) :
    leftHalf (F.edgePt w χ z i) = (F.vertAt w χ z (F.edgeLeftVert w χ i)).2 := by
  ext k
  dsimp [leftHalf, edgePt, edgeSubstPoly]
  rw [Fin.append_left, F.eval_vertCoordPoly w χ z]

lemma rightHalf_edgePt {K : Type u} [CommRing K]
    (w : Fin r → AlgVert K F.numEdges) (χ : Fin a → Bool)
    (z : Fin (a * F.numEdges) → K) (i : Fin F.numEdges) :
    rightHalf (F.edgePt w χ z i) = (F.vertAt w χ z (F.edgeRightVert w χ i)).2 := by
  ext k
  dsimp [rightHalf, edgePt, edgeSubstPoly]
  rw [Fin.append_right, F.eval_vertCoordPoly w χ z]

/-- Index in `Fin (b + b)` where variable `uk = (u, k)` appears in edge `i`. -/
noncomputable def matchedVarIdx {K : Type u}
    (w : Fin r → AlgVert K F.numEdges) (χ : Fin a → Bool)
    (uk : Fin a × Fin F.numEdges) (i : Fin F.numEdges) :
    Fin (F.numEdges + F.numEdges) :=
  if Sum.inr uk.1 = F.edgeLeftVert w χ i then
    Fin.castAdd F.numEdges uk.2
  else
    Fin.natAdd F.numEdges uk.2

lemma edgeSubstPoly_matchedVarIdx {K : Type u} [CommRing K]
    (w : Fin r → AlgVert K F.numEdges) (χ : Fin a → Bool)
    (uk : Fin a × Fin F.numEdges) (i : Fin F.numEdges)
    (hmem : Sum.inr uk.1 ∈ (F.edgeEnum i).1) :
    F.edgeSubstPoly w χ i (F.matchedVarIdx w χ uk i) =
      IterPoly.varPoly (finProdFinEquiv uk) := by
  dsimp [matchedVarIdx, edgeSubstPoly]
  split_ifs with hleft
  · rw [Fin.append_left, ← hleft]
    rfl
  · rw [Fin.append_right]
    have hor := (F.mem_edgeEnum_iff_left_or_right w χ i (Sum.inr uk.1)).mp hmem
    rcases hor with h1 | h2
    · exact False.elim (hleft h1)
    · rw [← h2]
      rfl

/-- System of `a * b` polynomial equations in `a * b` variables for a copy of `F` with root
placement `w` and non-root coloring `χ`, ordered by the matching `μ`. -/
noncomputable def sysPoly {K : Type u} [CommRing K] {D_poly : ℕ}
    (μ : (Fin a × Fin F.numEdges) ≃ (Fin F.numEdges × Fin a))
    (w : Fin r → AlgVert K F.numEdges) (χ : Fin a → Bool)
    (f : PolySpace K a F.numEdges D_poly) (m : Fin (a * F.numEdges)) :
    IterPoly K (a * F.numEdges) :=
  let ij := μ (finProdFinEquiv.symm m)
  IterPoly.substPoly (F.edgeSubstPoly w χ ij.1) (f ij.2).1

lemma degBound_sysPoly {K : Type u} [CommRing K] {D_poly : ℕ}
    (μ : (Fin a × Fin F.numEdges) ≃ (Fin F.numEdges × Fin a))
    (w : Fin r → AlgVert K F.numEdges) (χ : Fin a → Bool)
    (f : PolySpace K a F.numEdges D_poly) (m : Fin (a * F.numEdges)) :
    IterPoly.DegBound ((F.numEdges + F.numEdges) * D_poly) (F.sysPoly μ w χ f m) := by
  dsimp [sysPoly]
  exact IterPoly.degBound_substPoly
    (F.edgeSubstPoly w χ (μ (finProdFinEquiv.symm m)).1)
    (F.degBound_edgeSubstPoly w χ (μ (finProdFinEquiv.symm m)).1)
    (f (μ (finProdFinEquiv.symm m)).2).2

lemma eval_sysPoly {K : Type u} [CommRing K] {D_poly : ℕ}
    (μ : (Fin a × Fin F.numEdges) ≃ (Fin F.numEdges × Fin a))
    (w : Fin r → AlgVert K F.numEdges) (χ : Fin a → Bool)
    (f : PolySpace K a F.numEdges D_poly) (z : Fin (a * F.numEdges) → K)
    (m : Fin (a * F.numEdges)) :
    IterPoly.eval z (F.sysPoly μ w χ f m) =
      IterPoly.eval (F.edgePt w χ z (μ (finProdFinEquiv.symm m)).1)
        (f (μ (finProdFinEquiv.symm m)).2).1 :=
  IterPoly.eval_substPoly z _ _

lemma forall_eval_sysPoly_eq_zero_iff {K : Type u} [CommRing K] {D_poly : ℕ}
    (μ : (Fin a × Fin F.numEdges) ≃ (Fin F.numEdges × Fin a))
    (w : Fin r → AlgVert K F.numEdges) (χ : Fin a → Bool)
    (f : PolySpace K a F.numEdges D_poly) (z : Fin (a * F.numEdges) → K) :
    (∀ m : Fin (a * F.numEdges), IterPoly.eval z (F.sysPoly μ w χ f m) = 0) ↔
      (∀ i : Fin F.numEdges, ∀ j : Fin a, IterPoly.eval (F.edgePt w χ z i) (f j).1 = 0) := by
  simp_rw [F.eval_sysPoly]
  constructor
  · intro h i j
    have hm := h (finProdFinEquiv (μ.symm (i, j)))
    simpa using hm
  · intro h m
    exact h _ _

lemma sysPoly_add {K : Type u} [CommRing K] {D_poly : ℕ}
    (μ : (Fin a × Fin F.numEdges) ≃ (Fin F.numEdges × Fin a))
    (w : Fin r → AlgVert K F.numEdges) (χ : Fin a → Bool)
    (f₁ f₂ : PolySpace K a F.numEdges D_poly) (m : Fin (a * F.numEdges)) :
    F.sysPoly μ w χ (f₁ + f₂) m = F.sysPoly μ w χ f₁ m + F.sysPoly μ w χ f₂ m :=
  map_add (IterPoly.substPoly (F.edgeSubstPoly w χ (μ (finProdFinEquiv.symm m)).1)) _ _

lemma jacobianAt_sysPoly_add {K : Type u} [CommRing K] {D_poly : ℕ}
    (μ : (Fin a × Fin F.numEdges) ≃ (Fin F.numEdges × Fin a))
    (w : Fin r → AlgVert K F.numEdges) (χ : Fin a → Bool)
    (f₁ f₂ : PolySpace K a F.numEdges D_poly) (z : Fin (a * F.numEdges) → K) :
    IterPoly.jacobianAt (F.sysPoly μ w χ (f₁ + f₂)) z =
      IterPoly.jacobianAt (F.sysPoly μ w χ f₁) z + IterPoly.jacobianAt (F.sysPoly μ w χ f₂) z := by
  ext m m'
  change IterPoly.gradAt z (F.sysPoly μ w χ (f₁ + f₂) m) m' =
    IterPoly.gradAt z (F.sysPoly μ w χ f₁ m) m' + IterPoly.gradAt z (F.sysPoly μ w χ f₂ m) m'
  rw [F.sysPoly_add, IterPoly.gradAt_add, Pi.add_apply]

/-- By the Multivariate Étale Bézout Theorem, the number of regular copies of `F` with root
placement `w` and coloring `χ` is at most `etaleBezoutBound (a * b) ((b + b) * D_poly)`. -/
lemma card_regular_copies_le {K : Type u} [Field K] [Fintype K] [DecidableEq K] {D_poly : ℕ}
    (μ : (Fin a × Fin F.numEdges) ≃ (Fin F.numEdges × Fin a))
    (w : Fin r → AlgVert K F.numEdges) (χ : Fin a → Bool)
    (f : PolySpace K a F.numEdges D_poly) :
    (Finset.univ.filter (fun z : Fin (a * F.numEdges) → K =>
      (∀ m : Fin (a * F.numEdges), IterPoly.eval z (F.sysPoly μ w χ f m) = 0) ∧
        (IterPoly.jacobianAt (F.sysPoly μ w χ f) z).det ≠ 0)).card ≤
      IterPoly.etaleBezoutBound (a * F.numEdges) ((F.numEdges + F.numEdges) * D_poly) :=
  IterPoly.card_regular_zeros_le (a * F.numEdges) ((F.numEdges + F.numEdges) * D_poly)
    (F.sysPoly μ w χ f) (F.degBound_sysPoly μ w χ f)

/-- Lift a vertex `x : Fin r ⊕ Fin a` to the `s`-th copy in `Fin r ⊕ (Fin t × Fin a)`. -/
def liftCopy {t : ℕ} (s : Fin t) (x : Fin r ⊕ Fin a) : Fin r ⊕ (Fin t × Fin a) :=
  match x with
  | Sum.inl r₀ => Sum.inl r₀
  | Sum.inr u => Sum.inr (s, u)

/-- Erase the copy index from `Fin r ⊕ (Fin t × Fin a)` back to `Fin r ⊕ Fin a`. -/
def eraseCopy {t : ℕ} (v : Fin r ⊕ (Fin t × Fin a)) : Fin r ⊕ Fin a :=
  match v with
  | Sum.inl r₀ => Sum.inl r₀
  | Sum.inr (_, u) => Sum.inr u

@[simp]
lemma eraseCopy_liftCopy {t : ℕ} (s : Fin t) (x : Fin r ⊕ Fin a) :
    eraseCopy (liftCopy s x) = x := by
  cases x <;> rfl

/-- Combined vertex map `Fin r ⊕ (Fin K_sing × Fin a) → AlgVert K F.numEdges` of a `K_sing`-tuple
of copies `z` with shared roots `w` and coloring `χ`. -/
def tupleVert {K : Type u} {K_sing : ℕ} (w : Fin r → AlgVert K F.numEdges)
    (χ : Fin a → Bool) (z : Fin K_sing → (Fin (a * F.numEdges) → K))
    (v : Fin r ⊕ (Fin K_sing × Fin a)) : AlgVert K F.numEdges :=
  match v with
  | Sum.inl r₀ => w r₀
  | Sum.inr (s, u) => F.vertAt w χ (z s) (Sum.inr u)

lemma vertAt_eq_tupleVert_liftCopy {K : Type u} {K_sing : ℕ}
    (w : Fin r → AlgVert K F.numEdges) (χ : Fin a → Bool)
    (z : Fin K_sing → (Fin (a * F.numEdges) → K)) (s : Fin K_sing) (x : Fin r ⊕ Fin a) :
    F.vertAt w χ (z s) x = F.tupleVert w χ z (liftCopy s x) := by
  cases x with
  | inl r₀ =>
    cases w r₀
    rfl
  | inr u => rfl

lemma vertColor_edgeLeftVert {K : Type u} (w : Fin r → AlgVert K F.numEdges)
    (χ : Fin a → Bool) (i : Fin F.numEdges)
    (hcol : F.vertColor w χ (F.edgeFst i) ≠ F.vertColor w χ (F.edgeSnd i)) :
    F.vertColor w χ (F.edgeLeftVert w χ i) = false := by
  dsimp [edgeLeftVert]
  cases h1 : F.vertColor w χ (F.edgeFst i) <;>
    cases h2 : F.vertColor w χ (F.edgeSnd i) <;> simp_all

lemma vertColor_edgeRightVert {K : Type u} (w : Fin r → AlgVert K F.numEdges)
    (χ : Fin a → Bool) (i : Fin F.numEdges)
    (hcol : F.vertColor w χ (F.edgeFst i) ≠ F.vertColor w χ (F.edgeSnd i)) :
    F.vertColor w χ (F.edgeRightVert w χ i) = true := by
  dsimp [edgeRightVert]
  cases h1 : F.vertColor w χ (F.edgeFst i) <;>
    cases h2 : F.vertColor w χ (F.edgeSnd i) <;> simp_all

/-- If `F.tupleVert w χ z` is injective and `(w, χ)` properly colors the edges of `F`, then all
`K_sing * b` edge evaluation points `F.edgePt w χ (z s) i` are pairwise distinct. -/
lemma injective_edgePt {K : Type u} [CommRing K] {K_sing : ℕ}
    (w : Fin r → AlgVert K F.numEdges) (χ : Fin a → Bool)
    (z : Fin K_sing → (Fin (a * F.numEdges) → K))
    (hinj : Function.Injective (F.tupleVert w χ z))
    (hcol : ∀ i : Fin F.numEdges, F.vertColor w χ (F.edgeFst i) ≠ F.vertColor w χ (F.edgeSnd i)) :
    Function.Injective (fun si : Fin K_sing × Fin F.numEdges => F.edgePt w χ (z si.1) si.2) := by
  rintro ⟨s₁, i₁⟩ ⟨s₂, i₂⟩ hpt
  dsimp at hpt
  have hleft_vert : F.vertAt w χ (z s₁) (F.edgeLeftVert w χ i₁) =
      F.vertAt w χ (z s₂) (F.edgeLeftVert w χ i₂) := by
    apply Prod.ext
    · change F.vertColor w χ (F.edgeLeftVert w χ i₁) = F.vertColor w χ (F.edgeLeftVert w χ i₂)
      rw [F.vertColor_edgeLeftVert w χ i₁ (hcol i₁), F.vertColor_edgeLeftVert w χ i₂ (hcol i₂)]
    · rw [← F.leftHalf_edgePt, ← F.leftHalf_edgePt, hpt]
  have hright_vert : F.vertAt w χ (z s₁) (F.edgeRightVert w χ i₁) =
      F.vertAt w χ (z s₂) (F.edgeRightVert w χ i₂) := by
    apply Prod.ext
    · change F.vertColor w χ (F.edgeRightVert w χ i₁) = F.vertColor w χ (F.edgeRightVert w χ i₂)
      rw [F.vertColor_edgeRightVert w χ i₁ (hcol i₁), F.vertColor_edgeRightVert w χ i₂ (hcol i₂)]
    · rw [← F.rightHalf_edgePt, ← F.rightHalf_edgePt, hpt]
  rw [F.vertAt_eq_tupleVert_liftCopy, F.vertAt_eq_tupleVert_liftCopy] at hleft_vert hright_vert
  have hleft_lift := hinj hleft_vert
  have hright_lift := hinj hright_vert
  have hleft_eq : F.edgeLeftVert w χ i₁ = F.edgeLeftVert w χ i₂ := by
    simpa using congrArg eraseCopy hleft_lift
  have hright_eq : F.edgeRightVert w χ i₁ = F.edgeRightVert w χ i₂ := by
    simpa using congrArg eraseCopy hright_lift
  have hi : i₁ = i₂ := by
    apply F.edgeEnum.injective
    apply Subtype.ext
    rw [← F.mk_edgeLeftVert_edgeRightVert w χ i₁, ← F.mk_edgeLeftVert_edgeRightVert w χ i₂,
      hleft_eq, hright_eq]
  subst hi
  have hadj : s(F.edgeLeftVert w χ i₁, F.edgeRightVert w χ i₁) ∈ F.G.edgeFinset := by
    rw [F.mk_edgeLeftVert_edgeRightVert]
    exact (F.edgeEnum i₁).2
  rw [SimpleGraph.mem_edgeFinset] at hadj
  cases hL : F.edgeLeftVert w χ i₁ with
  | inl r₁ =>
    cases hR : F.edgeRightVert w χ i₁ with
    | inl r₂ =>
      rw [hL, hR] at hadj
      exact False.elim (F.root_indep r₁ r₂ hadj)
    | inr u =>
      rw [hR] at hright_lift
      injection hright_lift with hp
      injection hp with hs _
      exact Prod.ext hs rfl
  | inr u =>
    rw [hL] at hleft_lift
    injection hleft_lift with hp
    injection hp with hs _
    exact Prod.ext hs rfl

/-- Constant Lagrange interpolation perturbation in `PolySpace K a b (2 * K_sing * b + 1)`. -/
noncomputable def constLagrange {K : Type u} [Field K] [DecidableEq K] {K_sing : ℕ}
    (w : Fin r → AlgVert K F.numEdges) (χ : Fin a → Bool)
    (z : Fin K_sing → (Fin (a * F.numEdges) → K))
    (c : Fin K_sing → Fin F.numEdges → Fin a → K) :
    PolySpace K a F.numEdges (2 * K_sing * F.numEdges + 1) :=
  let pts : Fin K_sing × Fin F.numEdges → (Fin (F.numEdges + F.numEdges) → K) :=
    fun si => F.edgePt w χ (z si.1) si.2
  fun j => ⟨∑ s : Fin K_sing, ∑ i : Fin F.numEdges,
      IterPoly.constPoly (c s i j) * IterPoly.lagrangeInterp pts (s, i), by
    apply IterPoly.degBound_sum
    intro s _
    apply IterPoly.degBound_sum
    intro i _
    have hL := IterPoly.degBound_lagrangeInterp pts (s, i)
    simp only [Fintype.card_prod, Fintype.card_fin] at hL
    have h1 := IterPoly.degBound_mul (IterPoly.degBound_constPoly 0 (c s i j)) hL
    have hmul : 2 * K_sing * F.numEdges = 2 * (K_sing * F.numEdges) :=
      Nat.mul_assoc 2 K_sing F.numEdges
    exact IterPoly.degBound_mono (by omega) h1⟩

lemma eval_constLagrange {K : Type u} [Field K] [DecidableEq K] {K_sing : ℕ}
    (w : Fin r → AlgVert K F.numEdges) (χ : Fin a → Bool)
    (z : Fin K_sing → (Fin (a * F.numEdges) → K))
    (hinj : Function.Injective (fun si : Fin K_sing × Fin F.numEdges => F.edgePt w χ (z si.1) si.2))
    (c : Fin K_sing → Fin F.numEdges → Fin a → K)
    (s' : Fin K_sing) (i' : Fin F.numEdges) (j : Fin a) :
    IterPoly.eval (F.edgePt w χ (z s') i') ((F.constLagrange w χ z c j).1) = c s' i' j := by
  dsimp [constLagrange]
  rw [map_sum]
  rw [Finset.sum_eq_single s']
  · rw [map_sum, Finset.sum_eq_single i']
    · rw [map_mul, IterPoly.eval_constPoly,
        IterPoly.eval_lagrangeInterp hinj (s', i') (s', i'), if_pos rfl, mul_one]
    · intro i _ hi
      have hne : (s', i') ≠ (s', i) := fun h => hi (Prod.ext_iff.mp h).2.symm
      rw [map_mul, IterPoly.eval_lagrangeInterp hinj (s', i) (s', i'), if_neg hne, mul_zero]
    · intro hmem
      exact absurd (Finset.mem_univ i') hmem
  · intro s _ hs
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro i _
    have hne : (s', i') ≠ (s, i) := fun h => hs (Prod.ext_iff.mp h).1.symm
    rw [map_mul, IterPoly.eval_lagrangeInterp hinj (s, i) (s', i'), if_neg hne, mul_zero]
  · intro hmem
    exact absurd (Finset.mem_univ s') hmem

/-- Linear factor `A_poly` vanishing at copy `s` and having unit partial derivative in the variable
matched to `(i, j)` under `μ`. -/
noncomputable def hermiteLinear {K : Type u} [CommRing K] {K_sing : ℕ}
    (μ : (Fin a × Fin F.numEdges) ≃ (Fin F.numEdges × Fin a))
    (w : Fin r → AlgVert K F.numEdges) (χ : Fin a → Bool)
    (z : Fin K_sing → (Fin (a * F.numEdges) → K))
    (s : Fin K_sing) (i : Fin F.numEdges) (j : Fin a) :
    IterPoly K (F.numEdges + F.numEdges) :=
  let uk := μ.symm (i, j)
  IterPoly.varPoly (F.matchedVarIdx w χ uk i) - IterPoly.constPoly (z s (finProdFinEquiv uk))

lemma degBound_hermiteLinear {K : Type u} [CommRing K] {K_sing : ℕ}
    (μ : (Fin a × Fin F.numEdges) ≃ (Fin F.numEdges × Fin a))
    (w : Fin r → AlgVert K F.numEdges) (χ : Fin a → Bool)
    (z : Fin K_sing → (Fin (a * F.numEdges) → K))
    (s : Fin K_sing) (i : Fin F.numEdges) (j : Fin a) :
    IterPoly.DegBound 1 (F.hermiteLinear μ w χ z s i j) :=
  IterPoly.degBound_sub (IterPoly.degBound_varPoly le_rfl _) (IterPoly.degBound_constPoly 1 _)

lemma substPoly_hermiteLinear {K : Type u} [CommRing K] {K_sing : ℕ}
    (μ : (Fin a × Fin F.numEdges) ≃ (Fin F.numEdges × Fin a))
    (hμ : ∀ uk : Fin a × Fin F.numEdges, Sum.inr uk.1 ∈ (F.edgeEnum (μ uk).1).1)
    (w : Fin r → AlgVert K F.numEdges) (χ : Fin a → Bool)
    (z : Fin K_sing → (Fin (a * F.numEdges) → K))
    (s : Fin K_sing) (i : Fin F.numEdges) (j : Fin a) :
    IterPoly.substPoly (F.edgeSubstPoly w χ i) (F.hermiteLinear μ w χ z s i j) =
      IterPoly.varPoly (finProdFinEquiv (μ.symm (i, j))) -
        IterPoly.constPoly (z s (finProdFinEquiv (μ.symm (i, j)))) := by
  dsimp [hermiteLinear]
  have hmem : Sum.inr (μ.symm (i, j)).1 ∈ (F.edgeEnum i).1 := by
    have h := hμ (μ.symm (i, j))
    simpa using h
  rw [map_sub, IterPoly.substPoly_varPoly, IterPoly.substPoly_constPoly,
    F.edgeSubstPoly_matchedVarIdx w χ (μ.symm (i, j)) i hmem]

/-- Hermite-Lagrange perturbation in `PolySpace K a b (2 * K_sing * b + 1)` shifting the Jacobian
at copy `s` by `lam s • 1` while vanishing at all edge points of all `K_sing` copies. -/
noncomputable def hermiteLagrange {K : Type u} [Field K] [DecidableEq K] {K_sing : ℕ}
    (μ : (Fin a × Fin F.numEdges) ≃ (Fin F.numEdges × Fin a))
    (w : Fin r → AlgVert K F.numEdges) (χ : Fin a → Bool)
    (z : Fin K_sing → (Fin (a * F.numEdges) → K))
    (lam : Fin K_sing → K) :
    PolySpace K a F.numEdges (2 * K_sing * F.numEdges + 1) :=
  let pts : Fin K_sing × Fin F.numEdges → (Fin (F.numEdges + F.numEdges) → K) :=
    fun si => F.edgePt w χ (z si.1) si.2
  fun j => ⟨∑ s : Fin K_sing, ∑ i : Fin F.numEdges,
      IterPoly.constPoly (lam s) * (F.hermiteLinear μ w χ z s i j *
        (IterPoly.lagrangeInterp pts (s, i) * IterPoly.lagrangeInterp pts (s, i))), by
    apply IterPoly.degBound_sum
    intro s _
    apply IterPoly.degBound_sum
    intro i _
    have hL := IterPoly.degBound_lagrangeInterp pts (s, i)
    simp only [Fintype.card_prod, Fintype.card_fin] at hL
    have hLL := IterPoly.degBound_mul hL hL
    have hALL := IterPoly.degBound_mul (F.degBound_hermiteLinear μ w χ z s i j) hLL
    have hterm := IterPoly.degBound_mul (IterPoly.degBound_constPoly 0 (lam s)) hALL
    have hmul : 2 * K_sing * F.numEdges = 2 * (K_sing * F.numEdges) :=
      Nat.mul_assoc 2 K_sing F.numEdges
    exact IterPoly.degBound_mono (by omega) hterm⟩

lemma eval_hermiteLagrange {K : Type u} [Field K] [DecidableEq K] {K_sing : ℕ}
    (μ : (Fin a × Fin F.numEdges) ≃ (Fin F.numEdges × Fin a))
    (hμ : ∀ uk : Fin a × Fin F.numEdges, Sum.inr uk.1 ∈ (F.edgeEnum (μ uk).1).1)
    (w : Fin r → AlgVert K F.numEdges) (χ : Fin a → Bool)
    (z : Fin K_sing → (Fin (a * F.numEdges) → K))
    (hinj : Function.Injective (fun si : Fin K_sing × Fin F.numEdges => F.edgePt w χ (z si.1) si.2))
    (lam : Fin K_sing → K) (s' : Fin K_sing) (i' : Fin F.numEdges) (j : Fin a) :
    IterPoly.eval (F.edgePt w χ (z s') i') ((F.hermiteLagrange μ w χ z lam j).1) = 0 := by
  dsimp [hermiteLagrange]
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro s _
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hsi : (s', i') = (s, i)
  · rcases Prod.ext_iff.mp hsi with ⟨rfl, rfl⟩
    have hA : IterPoly.eval (F.edgePt w χ (z s') i') (F.hermiteLinear μ w χ z s' i' j) = 0 := by
      change IterPoly.eval (fun idx => IterPoly.eval (z s') (F.edgeSubstPoly w χ i' idx))
        (F.hermiteLinear μ w χ z s' i' j) = 0
      rw [← IterPoly.eval_substPoly (z s') (F.edgeSubstPoly w χ i'),
        F.substPoly_hermiteLinear μ hμ, map_sub, IterPoly.eval_varPoly, IterPoly.eval_constPoly,
        sub_self]
    rw [map_mul, map_mul, hA, zero_mul, mul_zero]
  · rw [map_mul, map_mul, map_mul,
      IterPoly.eval_lagrangeInterp hinj (s, i) (s', i'), if_neg hsi,
      mul_zero, mul_zero, mul_zero]

lemma jacobianAt_sysPoly_hermiteLagrange {K : Type u} [Field K] [DecidableEq K] {K_sing : ℕ}
    (μ : (Fin a × Fin F.numEdges) ≃ (Fin F.numEdges × Fin a))
    (hμ : ∀ uk : Fin a × Fin F.numEdges, Sum.inr uk.1 ∈ (F.edgeEnum (μ uk).1).1)
    (w : Fin r → AlgVert K F.numEdges) (χ : Fin a → Bool)
    (z : Fin K_sing → (Fin (a * F.numEdges) → K))
    (hinj : Function.Injective (fun si : Fin K_sing × Fin F.numEdges => F.edgePt w χ (z si.1) si.2))
    (lam : Fin K_sing → K) (s' : Fin K_sing) :
    IterPoly.jacobianAt (F.sysPoly μ w χ (F.hermiteLagrange μ w χ z lam)) (z s') =
      Matrix.scalar (Fin (a * F.numEdges)) (lam s') := by
  let pts : Fin K_sing × Fin F.numEdges → (Fin (F.numEdges + F.numEdges) → K) :=
    fun si => F.edgePt w χ (z si.1) si.2
  ext m m'
  let ij := μ (finProdFinEquiv.symm m)
  let sub := IterPoly.substPoly (F.edgeSubstPoly w χ ij.1)
  change IterPoly.gradAt (z s') (F.sysPoly μ w χ (F.hermiteLagrange μ w χ z lam) m) m' =
    Matrix.scalar (Fin (a * F.numEdges)) (lam s') m m'
  have hsys : F.sysPoly μ w χ (F.hermiteLagrange μ w χ z lam) m =
      ∑ s : Fin K_sing, ∑ i : Fin F.numEdges,
        IterPoly.constPoly (lam s) * (sub (F.hermiteLinear μ w χ z s i ij.2) *
          (sub (IterPoly.lagrangeInterp pts (s, i)) *
            sub (IterPoly.lagrangeInterp pts (s, i)))) := by
    dsimp [sysPoly, hermiteLagrange, sub, ij, pts]
    simp only [map_sum, map_mul, IterPoly.substPoly_constPoly]
  rw [hsys]
  have hgrad_term : ∀ (s : Fin K_sing) (i : Fin F.numEdges),
      IterPoly.gradAt (z s')
        (IterPoly.constPoly (lam s) * (sub (F.hermiteLinear μ w χ z s i ij.2) *
          (sub (IterPoly.lagrangeInterp pts (s, i)) *
            sub (IterPoly.lagrangeInterp pts (s, i))))) =
      if s = s' ∧ i = ij.1 then
        lam s' • IterPoly.gradAt (z s') (IterPoly.varPoly m - IterPoly.constPoly (z s' m))
      else 0 := by
    intro s i
    rw [IterPoly.gradAt_constPoly_mul]
    split_ifs with hsi
    · rcases hsi with ⟨rfl, rfl⟩
      refine congrArg (lam s • ·) ?_
      have hL_one : IterPoly.eval (z s) (sub (IterPoly.lagrangeInterp pts (s, ij.1))) = 1 := by
        rw [IterPoly.eval_substPoly]
        exact (IterPoly.eval_lagrangeInterp hinj (s, ij.1) (s, ij.1)).trans (if_pos rfl)
      have hA_eq : sub (F.hermiteLinear μ w χ z s ij.1 ij.2) =
          IterPoly.varPoly m - IterPoly.constPoly (z s m) := by
        have h1 := F.substPoly_hermiteLinear μ hμ w χ z s ij.1 ij.2
        have hij : finProdFinEquiv (μ.symm (ij.1, ij.2)) = m := by
          dsimp [ij]
          rw [Prod.mk.eta, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
        rw [hij] at h1
        exact h1
      have hA_zero : IterPoly.eval (z s) (sub (F.hermiteLinear μ w χ z s ij.1 ij.2)) = 0 := by
        rw [hA_eq, map_sub, IterPoly.eval_varPoly, IterPoly.eval_constPoly, sub_self]
      rw [IterPoly.gradAt_mul_sq_one (z s) _ _ hA_zero hL_one, hA_eq]
    · have hne : (s', ij.1) ≠ (s, i) := by
        intro h
        exact hsi ⟨(Prod.ext_iff.mp h).1.symm, (Prod.ext_iff.mp h).2.symm⟩
      have hL_zero : IterPoly.eval (z s') (sub (IterPoly.lagrangeInterp pts (s, i))) = 0 := by
        rw [IterPoly.eval_substPoly]
        exact (IterPoly.eval_lagrangeInterp hinj (s, i) (s', ij.1)).trans (if_neg hne)
      rw [IterPoly.gradAt_mul_sq_zero (z s') _ _ hL_zero, smul_zero]
  have hgrad_sum : IterPoly.gradAt (z s')
      (∑ s : Fin K_sing, ∑ i : Fin F.numEdges,
        IterPoly.constPoly (lam s) * (sub (F.hermiteLinear μ w χ z s i ij.2) *
          (sub (IterPoly.lagrangeInterp pts (s, i)) *
            sub (IterPoly.lagrangeInterp pts (s, i))))) =
      lam s' • IterPoly.gradAt (z s') (IterPoly.varPoly m - IterPoly.constPoly (z s' m)) := by
    rw [IterPoly.gradAt_sum]
    simp_rw [IterPoly.gradAt_sum, hgrad_term]
    rw [Finset.sum_eq_single s']
    · rw [Finset.sum_eq_single ij.1]
      · simp
      · intro i _ hi
        exact if_neg (fun h => hi h.2)
      · intro hmem
        exact absurd (Finset.mem_univ ij.1) hmem
    · intro s _ hs
      apply Finset.sum_eq_zero
      intro i _
      exact if_neg (fun h => hs h.1)
    · intro hmem
      exact absurd (Finset.mem_univ s') hmem
  rw [hgrad_sum]
  rw [IterPoly.gradAt_sub, IterPoly.gradAt_constPoly, sub_zero, Pi.smul_apply, smul_eq_mul]
  change lam s' * IterPoly.pderivAt (z s') m' (IterPoly.varPoly m) =
    Matrix.diagonal (fun _ => lam s') m m'
  rw [IterPoly.pderivAt_varPoly]
  dsimp [Matrix.diagonal]
  split_ifs with h₁ <;> simp_all

/-- For any `M × M` matrix `J₀` over a field `K`, at most `M` scalars `t ∈ K` satisfy
`(J₀ + Matrix.scalar (Fin M) t).det = 0`. -/
lemma card_det_scalar_add_eq_zero_le {K : Type u} [Field K] [Fintype K] [DecidableEq K]
    {M : ℕ} (J₀ : Matrix (Fin M) (Fin M) K) :
    (Finset.univ.filter (fun t : K => (J₀ + Matrix.scalar (Fin M) t).det = 0)).card ≤ M := by
  let P := (-J₀).charpoly
  have hsub : Finset.univ.filter (fun t : K => (J₀ + Matrix.scalar (Fin M) t).det = 0) ⊆
      P.roots.toFinset := by
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    rw [Multiset.mem_toFinset, Polynomial.mem_roots ((-J₀).charpoly_monic.ne_zero),
      Polynomial.IsRoot.def, Matrix.eval_charpoly, sub_neg_eq_add, add_comm]
    exact ht
  calc (Finset.univ.filter (fun t : K => (J₀ + Matrix.scalar (Fin M) t).det = 0)).card
    _ ≤ P.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ P.roots.card := Multiset.toFinset_card_le _
    _ ≤ P.natDegree := Polynomial.card_roots' P
    _ = M := by simp [P, Matrix.charpoly_natDegree_eq_dim]

/-- Singular perturbation bound: for any `K_sing`-tuple `z` whose `K_sing * b` edge points are
pairwise distinct, at most `(a * b) ^ K_sing * p ^ (- K_sing * b * a - K_sing) * |PolySpace|`
polynomials `f` have all `K_sing` copies in `z` as singular copies. -/
lemma mul_card_singular_tuple_le {K : Type u} [Field K] [Fintype K] [DecidableEq K] {K_sing : ℕ}
    (μ : (Fin a × Fin F.numEdges) ≃ (Fin F.numEdges × Fin a))
    (hμ : ∀ uk : Fin a × Fin F.numEdges, Sum.inr uk.1 ∈ (F.edgeEnum (μ uk).1).1)
    (w : Fin r → AlgVert K F.numEdges) (χ : Fin a → Bool)
    (z : Fin K_sing → (Fin (a * F.numEdges) → K))
    (hinj : Function.Injective (fun si : Fin K_sing × Fin F.numEdges => F.edgePt w χ (z si.1) si.2)) :
    (Fintype.card K) ^ (a * F.numEdges * K_sing + K_sing) *
      (Finset.univ.filter (fun f : PolySpace K a F.numEdges (2 * K_sing * F.numEdges + 1) =>
        ∀ s : Fin K_sing,
          (∀ m : Fin (a * F.numEdges), IterPoly.eval (z s) (F.sysPoly μ w χ f m) = 0) ∧
            (IterPoly.jacobianAt (F.sysPoly μ w χ f) (z s)).det = 0)).card ≤
      (a * F.numEdges) ^ K_sing *
        Fintype.card (PolySpace K a F.numEdges (2 * K_sing * F.numEdges + 1)) := by
  let D_poly := 2 * K_sing * F.numEdges + 1
  let ParamC := Fin K_sing → Fin F.numEdges → Fin a → K
  let ParamLam := Fin K_sing → K
  let IsSing (f : PolySpace K a F.numEdges D_poly) : Prop :=
    ∀ s : Fin K_sing,
      (∀ m : Fin (a * F.numEdges), IterPoly.eval (z s) (F.sysPoly μ w χ f m) = 0) ∧
        (IterPoly.jacobianAt (F.sysPoly μ w χ f) (z s)).det = 0
  let perturb (c : ParamC) (lam : ParamLam) : PolySpace K a F.numEdges D_poly :=
    F.constLagrange w χ z c + F.hermiteLagrange μ w χ z lam
  have hcard_param : Fintype.card (ParamC × ParamLam) =
      (Fintype.card K) ^ (a * F.numEdges * K_sing + K_sing) := by
    simp [ParamC, ParamLam, Fintype.card_prod, pow_mul, pow_add]
  have htrans : (Fintype.card K) ^ (a * F.numEdges * K_sing + K_sing) *
      (Finset.univ.filter IsSing).card =
      ∑ f₀ : PolySpace K a F.numEdges D_poly,
        ∑ c : ParamC, ∑ lam : ParamLam, if IsSing (f₀ + perturb c lam) then (1 : ℕ) else 0 := by
    rw [← hcard_param]
    have h1 : Fintype.card (ParamC × ParamLam) * (Finset.univ.filter IsSing).card =
        ∑ p : ParamC × ParamLam, ∑ f₀ : PolySpace K a F.numEdges D_poly,
          if IsSing (f₀ + perturb p.1 p.2) then (1 : ℕ) else 0 := by
      have hinner : ∀ p : ParamC × ParamLam,
          (∑ f₀ : PolySpace K a F.numEdges D_poly,
            if IsSing (f₀ + perturb p.1 p.2) then (1 : ℕ) else 0) =
          (Finset.univ.filter IsSing).card := by
        intro p
        rw [Finset.card_filter]
        exact Fintype.sum_equiv (Equiv.addRight (perturb p.1 p.2)) _ _ (fun _ => rfl)
      simp [hinner]
    rw [h1, Finset.sum_comm]
    exact Finset.sum_congr rfl (fun _ _ => Fintype.sum_prod_type _)
  rw [htrans]
  have h_per_f₀ : ∀ f₀ : PolySpace K a F.numEdges D_poly,
      (∑ c : ParamC, ∑ lam : ParamLam, if IsSing (f₀ + perturb c lam) then 1 else 0) ≤
        (a * F.numEdges) ^ K_sing := by
    intro f₀
    let c₀ : ParamC := fun s i j => -IterPoly.eval (F.edgePt w χ (z s) i) (f₀ j).1
    rw [Finset.sum_eq_single c₀]
    · let f₁ := f₀ + F.constLagrange w χ z c₀
      let S : Fin K_sing → Finset K := fun s =>
        Finset.univ.filter (fun t : K =>
          (IterPoly.jacobianAt (F.sysPoly μ w χ f₁) (z s) +
            Matrix.scalar (Fin (a * F.numEdges)) t).det = 0)
      have hcard_lam : (∑ lam : ParamLam, if IsSing (f₀ + perturb c₀ lam) then 1 else 0) =
          (Finset.univ.filter (fun lam : ParamLam => IsSing (f₀ + perturb c₀ lam))).card := by
        rw [Finset.card_filter]
      rw [hcard_lam]
      have hsub : Finset.univ.filter (fun lam : ParamLam => IsSing (f₀ + perturb c₀ lam)) ⊆
          Fintype.piFinset S := by
        intro lam hlam
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hlam
        rw [Fintype.mem_piFinset]
        intro s
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        have hdet := (hlam s).2
        have heq_f : f₀ + perturb c₀ lam = f₁ + F.hermiteLagrange μ w χ z lam := by
          dsimp [f₁, perturb]
          rw [add_assoc]
        rw [heq_f, F.jacobianAt_sysPoly_add,
          F.jacobianAt_sysPoly_hermiteLagrange μ hμ w χ z hinj lam s] at hdet
        exact hdet
      calc (Finset.univ.filter (fun lam : ParamLam => IsSing (f₀ + perturb c₀ lam))).card
        _ ≤ (Fintype.piFinset S).card := Finset.card_le_card hsub
        _ = ∏ s : Fin K_sing, (S s).card := Fintype.card_piFinset S
        _ ≤ ∏ _s : Fin K_sing, (a * F.numEdges) := by
          apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
          intro s _
          exact card_det_scalar_add_eq_zero_le _
        _ = (a * F.numEdges) ^ K_sing := by simp
    · intro c _ hc
      apply Finset.sum_eq_zero
      intro lam _
      rw [if_neg]
      intro hsing
      apply hc
      ext s i j
      have heval_zero : ∀ s' : Fin K_sing, ∀ m : Fin (a * F.numEdges),
          IterPoly.eval (z s') (F.sysPoly μ w χ (f₀ + perturb c lam) m) = 0 :=
        fun s' => (hsing s').1
      have hij_zero := (F.forall_eval_sysPoly_eq_zero_iff μ w χ (f₀ + perturb c lam) (z s)).mp
        (heval_zero s) i j
      change IterPoly.eval (F.edgePt w χ (z s) i)
        ((f₀ j).1 + ((F.constLagrange w χ z c j).1 + (F.hermiteLagrange μ w χ z lam j).1)) = 0
        at hij_zero
      rw [map_add, map_add, F.eval_constLagrange w χ z hinj c s i j,
        F.eval_hermiteLagrange μ hμ w χ z hinj lam s i j, add_zero,
        add_comm, add_eq_zero_iff_eq_neg] at hij_zero
      exact hij_zero
    · intro hmem
      exact absurd (Finset.mem_univ c₀) hmem
  calc (∑ f₀ : PolySpace K a F.numEdges D_poly,
        ∑ c : ParamC, ∑ lam : ParamLam, if IsSing (f₀ + perturb c lam) then 1 else 0)
    _ ≤ ∑ _f₀ : PolySpace K a F.numEdges D_poly, (a * F.numEdges) ^ K_sing :=
      Finset.sum_le_sum (fun f₀ _ => h_per_f₀ f₀)
    _ = (a * F.numEdges) ^ K_sing * Fintype.card (PolySpace K a F.numEdges D_poly) := by
      simp [mul_comm]

/-- If `algGraph f` is not `(F.blowup t)`-free for `t = 2 ^ a * (M_reg + K_sing)`, then there
exists a root placement `w`, a coloring `χ`, and a `K_sing`-tuple `z` of singular copies whose
`K_sing * b` edge evaluation points are pairwise distinct. -/
lemma exists_singular_tuple_of_not_free {K : Type u} [Field K] [Fintype K] [DecidableEq K]
    {K_sing : ℕ} (ha : 0 < a) (hK : 0 < K_sing)
    (μ : (Fin a × Fin F.numEdges) ≃ (Fin F.numEdges × Fin a))
    (f : PolySpace K a F.numEdges (2 * K_sing * F.numEdges + 1))
    (hnot_free : ¬ (F.blowup (2 ^ a * (IterPoly.etaleBezoutBound (a * F.numEdges)
      ((F.numEdges + F.numEdges) * (2 * K_sing * F.numEdges + 1)) + K_sing))).Free (algGraph f)) :
    ∃ (w : Fin r → AlgVert K F.numEdges) (χ : Fin a → Bool)
      (z : Fin K_sing → (Fin (a * F.numEdges) → K)),
      Function.Injective (fun si : Fin K_sing × Fin F.numEdges => F.edgePt w χ (z si.1) si.2) ∧
      ∀ s : Fin K_sing,
        (∀ m : Fin (a * F.numEdges), IterPoly.eval (z s) (F.sysPoly μ w χ f m) = 0) ∧
          (IterPoly.jacobianAt (F.sysPoly μ w χ f) (z s)).det = 0 := by
  let D_poly := 2 * K_sing * F.numEdges + 1
  let M_reg := IterPoly.etaleBezoutBound (a * F.numEdges) ((F.numEdges + F.numEdges) * D_poly)
  let t := 2 ^ a * (M_reg + K_sing)
  rw [SimpleGraph.Free, not_not] at hnot_free
  rcases hnot_free with ⟨φ⟩
  let w : Fin r → AlgVert K F.numEdges := fun r₀ => φ (Sum.inl r₀)
  let χ_of : Fin t → (Fin a → Bool) := fun τ u => (φ (Sum.inr (τ, u))).1
  let z_of : Fin t → (Fin (a * F.numEdges) → K) := fun τ m =>
    (φ (Sum.inr (τ, (finProdFinEquiv.symm m).1))).2 (finProdFinEquiv.symm m).2
  have hvertAt : ∀ (τ : Fin t) (x : Fin r ⊕ Fin a),
      F.vertAt w (χ_of τ) (z_of τ) x = φ (liftCopy τ x) := by
    intro τ x
    cases x with
    | inl r₀ =>
      dsimp [vertAt, vertColor, liftCopy, w]
    | inr u =>
      apply Prod.ext
      · rfl
      · ext k
        dsimp [vertAt, z_of, liftCopy]
        rw [Equiv.symm_apply_apply]
  have hcopy_adj : ∀ (τ : Fin t) (i : Fin F.numEdges),
      (algGraph f).Adj (F.vertAt w (χ_of τ) (z_of τ) (F.edgeFst i))
        (F.vertAt w (χ_of τ) (z_of τ) (F.edgeSnd i)) := by
    intro τ i
    rw [hvertAt, hvertAt]
    apply φ.toHom.map_adj
    have hadj := F.edgeFst_adj_edgeSnd i
    cases h1 : F.edgeFst i <;> cases h2 : F.edgeSnd i <;>
      simp_all [blowup, liftCopy, F.root_indep]
  have hpigeon : Fintype.card (Fin a → Bool) * (M_reg + K_sing) ≤ Fintype.card (Fin t) := by
    simp [t]
  obtain ⟨χ, hχ_card⟩ := Fintype.exists_le_card_fiber_of_mul_le_card χ_of hpigeon
  let T_χ := Finset.univ.filter (fun τ : Fin t => χ_of τ = χ)
  let T_sing := T_χ.filter (fun τ : Fin t =>
    (IterPoly.jacobianAt (F.sysPoly μ w χ f) (z_of τ)).det = 0)
  let T_reg := T_χ.filter (fun τ : Fin t =>
    ¬ (IterPoly.jacobianAt (F.sysPoly μ w χ f) (z_of τ)).det = 0)
  have hpart : T_sing.card + T_reg.card = T_χ.card :=
    Finset.card_filter_add_card_filter_not _
  have hinj_z : Set.InjOn z_of T_reg := by
    intro τ₁ hτ₁ τ₂ hτ₂ hz_eq
    have hχ₁ : χ_of τ₁ = χ := (Finset.mem_filter.mp (Finset.mem_filter.mp hτ₁).1).2
    have hχ₂ : χ_of τ₂ = χ := (Finset.mem_filter.mp (Finset.mem_filter.mp hτ₂).1).2
    let u₀ : Fin a := ⟨0, ha⟩
    have hv : F.vertAt w (χ_of τ₁) (z_of τ₁) (Sum.inr u₀) =
        F.vertAt w (χ_of τ₂) (z_of τ₂) (Sum.inr u₀) := by
      rw [hχ₁, hχ₂, hz_eq]
    rw [hvertAt, hvertAt] at hv
    have hinj_φ := φ.injective hv
    injection hinj_φ with hp
    exact (Prod.ext_iff.mp hp).1
  have hreg_sub : T_reg.image z_of ⊆
      Finset.univ.filter (fun z : Fin (a * F.numEdges) → K =>
        (∀ m : Fin (a * F.numEdges), IterPoly.eval z (F.sysPoly μ w χ f m) = 0) ∧
          (IterPoly.jacobianAt (F.sysPoly μ w χ f) z).det ≠ 0) := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨τ, hτ, rfl⟩
    have hτ_χ : χ_of τ = χ := (Finset.mem_filter.mp (Finset.mem_filter.mp hτ).1).2
    have hτ_det : (IterPoly.jacobianAt (F.sysPoly μ w χ f) (z_of τ)).det ≠ 0 :=
      (Finset.mem_filter.mp hτ).2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, hτ_det⟩
    rw [F.forall_eval_sysPoly_eq_zero_iff]
    intro i j
    rw [← hτ_χ, F.edgePt_eq_edgePoint]
    exact (hcopy_adj τ i).2 j
  have hreg_le : T_reg.card ≤ M_reg := by
    rw [← Finset.card_image_of_injOn hinj_z]
    exact le_trans (Finset.card_le_card hreg_sub) (F.card_regular_copies_le μ w χ f)
  have hsing_ge : K_sing ≤ T_sing.card := by
    change M_reg + K_sing ≤ T_χ.card at hχ_card
    omega
  let emb : Fin K_sing ↪ T_sing :=
    (Fin.castLEEmb hsing_ge).trans T_sing.equivFin.symm.toEmbedding
  let τ_s : Fin K_sing → Fin t := fun s => (emb s).1
  have hτ_inj : Function.Injective τ_s :=
    fun s₁ s₂ h => emb.injective (Subtype.ext h)
  have hτ_mem : ∀ s : Fin K_sing, τ_s s ∈ T_sing := fun s => (emb s).2
  let z : Fin K_sing → (Fin (a * F.numEdges) → K) := fun s => z_of (τ_s s)
  have hτ_χ : ∀ s : Fin K_sing, χ_of (τ_s s) = χ :=
    fun s => (Finset.mem_filter.mp (Finset.mem_filter.mp (hτ_mem s)).1).2
  have htuple_eq : ∀ v : Fin r ⊕ (Fin K_sing × Fin a),
      F.tupleVert w χ z v = φ (match v with
        | Sum.inl r₀ => Sum.inl r₀
        | Sum.inr (s, u) => Sum.inr (τ_s s, u)) := by
    intro v
    cases v with
    | inl r₀ => rfl
    | inr su =>
      change F.vertAt w χ (z_of (τ_s su.1)) (Sum.inr su.2) = φ (Sum.inr (τ_s su.1, su.2))
      rw [← hτ_χ su.1]
      exact hvertAt (τ_s su.1) (Sum.inr su.2)
  have htuple_inj : Function.Injective (F.tupleVert w χ z) := by
    intro v₁ v₂ hv
    rw [htuple_eq, htuple_eq] at hv
    have hφ := φ.injective hv
    cases v₁ with
    | inl r₁ =>
      cases v₂ with
      | inl r₂ =>
        injection hφ with hr
        rw [hr]
      | inr su₂ => cases hφ
    | inr su₁ =>
      cases v₂ with
      | inl r₂ => cases hφ
      | inr su₂ =>
        injection hφ with hp
        rcases Prod.ext_iff.mp hp with ⟨hτ, hu⟩
        exact congrArg Sum.inr (Prod.ext (hτ_inj hτ) hu)
  have hcol : ∀ i : Fin F.numEdges, F.vertColor w χ (F.edgeFst i) ≠ F.vertColor w χ (F.edgeSnd i) := by
    intro i
    let s₀ : Fin K_sing := ⟨0, hK⟩
    rw [← hτ_χ s₀]
    exact (hcopy_adj (τ_s s₀) i).1
  refine ⟨w, χ, z, F.injective_edgePt w χ z htuple_inj hcol, fun s => ⟨?_, ?_⟩⟩
  · rw [F.forall_eval_sysPoly_eq_zero_iff]
    intro i j
    change IterPoly.eval (F.edgePt w χ (z_of (τ_s s)) i) (f j).1 = 0
    rw [← hτ_χ s, F.edgePt_eq_edgePoint]
    exact (hcopy_adj (τ_s s) i).2 j
  · exact (Finset.mem_filter.mp (hτ_mem s)).2

/-- Number of singular copies required in the union bound: `b * r + a + 1`. -/
abbrev singCopiesCount : ℕ := F.numEdges * r + a + 1

/-- Degree bound for the interpolating polynomials: `2 * K_sing * b + 1`. -/
abbrev polyDegBound : ℕ := 2 * F.singCopiesCount * F.numEdges + 1

/-- Étale Bézout bound on the number of regular copies per `(w, χ)`. -/
abbrev regCopiesBound : ℕ :=
  IterPoly.etaleBezoutBound (a * F.numEdges) ((F.numEdges + F.numEdges) * F.polyDegBound)

/-- Blowup parameter `t = 2 ^ a * (M_reg + K_sing)` for the algebraic lower bound. -/
abbrev blowupParam : ℕ := 2 ^ a * (F.regCopiesBound + F.singCopiesCount)

/-- Constant threshold `2 * 2 ^ (r + a) * (a * b) ^ K_sing` for field size `|K|`. -/
abbrev fieldSizeThreshold : ℕ :=
  2 * (2 ^ (r + a) * (a * F.numEdges) ^ F.singCopiesCount)

noncomputable instance {K : Type u} [Field K] [Fintype K] [DecidableEq K] (p : ℕ) {D_poly : ℕ}
    (f : PolySpace K a F.numEdges D_poly) : Decidable ((F.blowup p).Free (algGraph f)) :=
  Classical.dec _

/-- Union bound over all valid `(w, χ, z)` tuples: the fraction of `f` for which `algGraph f`
contains a copy of `F.blowup F.blowupParam` is `O(|K| ^ -(a + 1))`. -/
lemma mul_card_not_free_le {K : Type u} [Field K] [Fintype K] [DecidableEq K]
    (ha : 0 < a)
    (μ : (Fin a × Fin F.numEdges) ≃ (Fin F.numEdges × Fin a))
    (hμ : ∀ uk : Fin a × Fin F.numEdges, Sum.inr uk.1 ∈ (F.edgeEnum (μ uk).1).1) :
    (Fintype.card K) ^ (a + 1) *
      (Finset.univ.filter (fun f : PolySpace K a F.numEdges F.polyDegBound =>
        ¬ (F.blowup F.blowupParam).Free (algGraph f))).card ≤
      2 ^ (r + a) * (a * F.numEdges) ^ F.singCopiesCount *
        Fintype.card (PolySpace K a F.numEdges F.polyDegBound) := by
  let K_sing := F.singCopiesCount
  let D_poly := F.polyDegBound
  let P := PolySpace K a F.numEdges D_poly
  let p := Fintype.card K
  let TupleType :=
    (Fin r → AlgVert K F.numEdges) × (Fin a → Bool) × (Fin K_sing → (Fin (a * F.numEdges) → K))
  let ValidTuples : Finset TupleType :=
    Finset.univ.filter (fun wxz : TupleType =>
      Function.Injective (fun si : Fin K_sing × Fin F.numEdges =>
        F.edgePt wxz.1 wxz.2.1 (wxz.2.2 si.1) si.2))
  let SingSet (wxz : TupleType) : Finset P :=
    Finset.univ.filter (fun f : P =>
      ∀ s : Fin K_sing,
        (∀ m : Fin (a * F.numEdges), IterPoly.eval (wxz.2.2 s) (F.sysPoly μ wxz.1 wxz.2.1 f m) = 0) ∧
          (IterPoly.jacobianAt (F.sysPoly μ wxz.1 wxz.2.1 f) (wxz.2.2 s)).det = 0)
  let BadF : Finset P :=
    Finset.univ.filter (fun f : P => ¬ (F.blowup F.blowupParam).Free (algGraph f))
  have hsub : BadF ⊆ ValidTuples.biUnion SingSet := by
    intro f hf
    simp only [BadF, Finset.mem_filter, Finset.mem_univ, true_and] at hf
    obtain ⟨w, χ, z, hinj, hsing⟩ :=
      F.exists_singular_tuple_of_not_free ha (by dsimp [singCopiesCount]; omega) μ f hf
    rw [Finset.mem_biUnion]
    refine ⟨(w, χ, z), ?_, ?_⟩
    · simp only [ValidTuples, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hinj
    · simp only [SingSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hsing
  have hbiUnion : BadF.card ≤ ∑ wxz ∈ ValidTuples, (SingSet wxz).card :=
    le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
  have hmul_sum : p ^ (a * F.numEdges * K_sing + K_sing) * BadF.card ≤
      ValidTuples.card * ((a * F.numEdges) ^ K_sing * Fintype.card P) := by
    calc p ^ (a * F.numEdges * K_sing + K_sing) * BadF.card
      _ ≤ p ^ (a * F.numEdges * K_sing + K_sing) * (∑ wxz ∈ ValidTuples, (SingSet wxz).card) :=
        Nat.mul_le_mul_left _ hbiUnion
      _ = ∑ wxz ∈ ValidTuples, p ^ (a * F.numEdges * K_sing + K_sing) * (SingSet wxz).card := by
        rw [Finset.mul_sum]
      _ ≤ ∑ _wxz ∈ ValidTuples, (a * F.numEdges) ^ K_sing * Fintype.card P := by
        apply Finset.sum_le_sum
        intro wxz hwxz
        simp only [ValidTuples, Finset.mem_filter, Finset.mem_univ, true_and] at hwxz
        exact F.mul_card_singular_tuple_le μ hμ wxz.1 wxz.2.1 wxz.2.2 hwxz
      _ = ValidTuples.card * ((a * F.numEdges) ^ K_sing * Fintype.card P) := by
        simp
  have hcard_valid : ValidTuples.card ≤
      p ^ (F.numEdges * r + a * F.numEdges * K_sing) * 2 ^ (r + a) := by
    calc ValidTuples.card
      _ ≤ (Finset.univ : Finset TupleType).card := Finset.card_filter_le _ _
      _ = (2 * p ^ F.numEdges) ^ r * (2 ^ a * (p ^ (a * F.numEdges)) ^ K_sing) := by
        simp [TupleType, AlgVert, p, Fintype.card_prod]
      _ = p ^ (F.numEdges * r + a * F.numEdges * K_sing) * 2 ^ (r + a) := by
        rw [mul_pow, ← pow_mul, ← pow_mul, pow_add, pow_add]
        ring
  have hexp : a * F.numEdges * K_sing + K_sing =
      (F.numEdges * r + a * F.numEdges * K_sing) + (a + 1) := by
    dsimp [K_sing, singCopiesCount]
    omega
  have hlhs : p ^ (F.numEdges * r + a * F.numEdges * K_sing) * (p ^ (a + 1) * BadF.card) =
      p ^ (a * F.numEdges * K_sing + K_sing) * BadF.card := by
    rw [hexp, pow_add p (F.numEdges * r + a * F.numEdges * K_sing) (a + 1), ← mul_assoc]
  have hrhs : p ^ (F.numEdges * r + a * F.numEdges * K_sing) *
      (2 ^ (r + a) * (a * F.numEdges) ^ K_sing * Fintype.card P) ≥
      ValidTuples.card * ((a * F.numEdges) ^ K_sing * Fintype.card P) := by
    calc ValidTuples.card * ((a * F.numEdges) ^ K_sing * Fintype.card P)
      _ ≤ (p ^ (F.numEdges * r + a * F.numEdges * K_sing) * 2 ^ (r + a)) *
          ((a * F.numEdges) ^ K_sing * Fintype.card P) :=
        Nat.mul_le_mul_right _ hcard_valid
      _ = p ^ (F.numEdges * r + a * F.numEdges * K_sing) *
          (2 ^ (r + a) * (a * F.numEdges) ^ K_sing * Fintype.card P) := by ring
  have hpos : 0 < p ^ (F.numEdges * r + a * F.numEdges * K_sing) :=
    pow_pos Fintype.card_pos _
  exact Nat.le_of_mul_le_mul_left (le_trans (le_of_eq hlhs) (le_trans hmul_sum hrhs)) hpos

/-- For any finite field `K` with `|K| ≥ F.fieldSizeThreshold`, there exists a polynomial tuple `f`
such that `algGraph f` is `(F.blowup F.blowupParam)`-free and has at least `|K| ^ (2b - a) / 2`
edges (stated in integer form as `|K| ^ (b + b) ≤ 2 * |K| ^ a * #(algGraph f).edgeFinset`). -/
theorem exists_free_algGraph_large_edges {K : Type u} [Field K] [Fintype K] [DecidableEq K]
    (hBal : F.IsBalanced) (ha : 0 < a) (hp : F.fieldSizeThreshold ≤ Fintype.card K) :
    ∃ f : PolySpace K a F.numEdges F.polyDegBound,
      (F.blowup F.blowupParam).Free (algGraph f) ∧
        (Fintype.card K) ^ (F.numEdges + F.numEdges) ≤
          2 * (Fintype.card K) ^ a * (algGraph f).edgeFinset.card := by
  obtain ⟨μ, hμ⟩ := F.exists_balanced_matching hBal
  let P := PolySpace K a F.numEdges F.polyDegBound
  let p := Fintype.card K
  let GoodF : Finset P :=
    Finset.univ.filter (fun f : P => (F.blowup F.blowupParam).Free (algGraph f))
  let BadF : Finset P :=
    Finset.univ.filter (fun f : P => ¬ (F.blowup F.blowupParam).Free (algGraph f))
  have hsum_split : (∑ f ∈ GoodF, (algGraph f).edgeFinset.card) +
      (∑ f ∈ BadF, (algGraph f).edgeFinset.card) =
      ∑ f : P, (algGraph f).edgeFinset.card :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  have htotal := mul_sum_card_edgeFinset_algGraph (K := K) a F.numEdges F.polyDegBound
  have hbad_edges : ∑ f ∈ BadF, (algGraph f).edgeFinset.card ≤
      BadF.card * p ^ (F.numEdges + F.numEdges) := by
    calc ∑ f ∈ BadF, (algGraph f).edgeFinset.card
      _ ≤ ∑ _f ∈ BadF, p ^ (F.numEdges + F.numEdges) :=
        Finset.sum_le_sum (fun f _ => card_edgeFinset_algGraph_le f)
      _ = BadF.card * p ^ (F.numEdges + F.numEdges) := by simp
  have hbad_card := F.mul_card_not_free_le (K := K) ha μ hμ
  have hbad_bound : 2 * p ^ (a + 1) * (∑ f ∈ BadF, (algGraph f).edgeFinset.card) ≤
      p * (p ^ (F.numEdges + F.numEdges) * Fintype.card P) := by
    calc 2 * p ^ (a + 1) * (∑ f ∈ BadF, (algGraph f).edgeFinset.card)
      _ ≤ 2 * p ^ (a + 1) * (BadF.card * p ^ (F.numEdges + F.numEdges)) :=
        Nat.mul_le_mul_left _ hbad_edges
      _ = 2 * (p ^ (a + 1) * BadF.card) * p ^ (F.numEdges + F.numEdges) := by ring
      _ ≤ 2 * (2 ^ (r + a) * (a * F.numEdges) ^ F.singCopiesCount * Fintype.card P) *
          p ^ (F.numEdges + F.numEdges) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hbad_card)
      _ = F.fieldSizeThreshold * (p ^ (F.numEdges + F.numEdges) * Fintype.card P) := by
        dsimp [fieldSizeThreshold]
        ring
      _ ≤ p * (p ^ (F.numEdges + F.numEdges) * Fintype.card P) :=
        Nat.mul_le_mul_right _ hp
  have htotal_scaled :
      p * (∑ f ∈ GoodF, 2 * p ^ a * (algGraph f).edgeFinset.card) +
        2 * p ^ (a + 1) * (∑ f ∈ BadF, (algGraph f).edgeFinset.card) =
        2 * (p * (p ^ (F.numEdges + F.numEdges) * Fintype.card P)) := by
    rw [← Finset.mul_sum]
    calc p * ((2 * p ^ a) * ∑ f ∈ GoodF, (algGraph f).edgeFinset.card) +
          2 * p ^ (a + 1) * (∑ f ∈ BadF, (algGraph f).edgeFinset.card)
      _ = 2 * p * (p ^ a * ((∑ f ∈ GoodF, (algGraph f).edgeFinset.card) +
          (∑ f ∈ BadF, (algGraph f).edgeFinset.card))) := by
        rw [pow_succ]
        ring
      _ = 2 * (p * (p ^ (F.numEdges + F.numEdges) * Fintype.card P)) := by
        rw [hsum_split, htotal]
        ring
  have hgood_sum_scaled :
      p * (p ^ (F.numEdges + F.numEdges) * Fintype.card P) ≤
        p * (∑ f ∈ GoodF, 2 * p ^ a * (algGraph f).edgeFinset.card) := by
    omega
  have hgood_sum :
      p ^ (F.numEdges + F.numEdges) * Fintype.card P ≤
        ∑ f ∈ GoodF, 2 * p ^ a * (algGraph f).edgeFinset.card :=
    Nat.le_of_mul_le_mul_left hgood_sum_scaled Fintype.card_pos
  have hP_pos : 0 < Fintype.card P :=
    @Fintype.card_pos P _ ⟨0⟩
  have hp2b_pos : 0 < p ^ (F.numEdges + F.numEdges) :=
    pow_pos Fintype.card_pos _
  by_contra hnone
  have hlt : ∑ f ∈ GoodF, 2 * p ^ a * (algGraph f).edgeFinset.card <
      p ^ (F.numEdges + F.numEdges) * Fintype.card P := by
    rcases GoodF.eq_empty_or_nonempty with hempty | hne
    · rw [hempty, Finset.sum_empty]
      exact Nat.mul_pos hp2b_pos hP_pos
    · have hsum_lt : ∑ f ∈ GoodF, 2 * p ^ a * (algGraph f).edgeFinset.card <
          ∑ _f ∈ GoodF, p ^ (F.numEdges + F.numEdges) := by
        apply Finset.sum_lt_sum_of_nonempty hne
        intro f hf
        simp only [GoodF, Finset.mem_filter, Finset.mem_univ, true_and] at hf
        exact lt_of_not_ge (fun hge => hnone ⟨f, hf, hge⟩)
      calc ∑ f ∈ GoodF, 2 * p ^ a * (algGraph f).edgeFinset.card
        _ < ∑ _f ∈ GoodF, p ^ (F.numEdges + F.numEdges) := hsum_lt
        _ = GoodF.card * p ^ (F.numEdges + F.numEdges) := by simp
        _ ≤ Fintype.card P * p ^ (F.numEdges + F.numEdges) :=
          Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
        _ = p ^ (F.numEdges + F.numEdges) * Fintype.card P := mul_comm _ _
  exact not_lt_of_ge hgood_sum hlt

end RootedBipartiteGraph

/- ### Section 5: Graph Embedding, Prime Density, and Extremal Number Lower Bound -/

section ExtremalLowerBound

/-- Pushing forward an `H`-free graph `G` along an embedding `emb : V ↪ U` preserves `H`-freeness
whenever `card W ≤ card V`. -/
lemma free_map_of_card_le {W V U : Type*} [Fintype W] [Fintype V]
    [DecidableEq W] [DecidableEq V] [DecidableEq U]
    {H : SimpleGraph W} {G : SimpleGraph V} (hcard : Fintype.card W ≤ Fintype.card V)
    (emb : V ↪ U) (hfree : H.Free G) :
    H.Free (G.map emb) := by
  intro ⟨φ⟩
  apply hfree
  let S : Finset W := Finset.univ.filter (fun w : W => ∃ v : V, emb v = φ w)
  let T : Finset V := Finset.univ.filter (fun v : V => ∃ w : W, emb v = φ w)
  have hT_le_S : T.card ≤ S.card := by
    rcases isEmpty_or_nonempty W with hW_empty | hW_ne
    · have hT_empty : T = ∅ := by
        ext v
        simp [T, IsEmpty.exists_iff]
      simp [hT_empty]
    · rcases hW_ne with ⟨w₀⟩
      let f_TS : V → W := fun v =>
        if hv : v ∈ T then Classical.choose ((Finset.mem_filter.mp hv).2) else w₀
      have hf_maps : ∀ v ∈ T, f_TS v ∈ S := by
        intro v hv
        have hspec : emb v = φ (Classical.choose ((Finset.mem_filter.mp hv).2)) :=
          Classical.choose_spec ((Finset.mem_filter.mp hv).2)
        simp only [S, f_TS, dif_pos hv, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨v, hspec⟩
      have hf_inj : Set.InjOn f_TS T := by
        intro v₁ hv₁ v₂ hv₂ hfeq
        have hv₁' : v₁ ∈ T := Finset.mem_coe.mp hv₁
        have hv₂' : v₂ ∈ T := Finset.mem_coe.mp hv₂
        have h₁ : emb v₁ = φ (f_TS v₁) := by
          dsimp [f_TS]
          rw [dif_pos hv₁']
          exact Classical.choose_spec ((Finset.mem_filter.mp hv₁').2)
        have h₂ : emb v₂ = φ (f_TS v₂) := by
          dsimp [f_TS]
          rw [dif_pos hv₂']
          exact Classical.choose_spec ((Finset.mem_filter.mp hv₂').2)
        apply emb.injective
        rw [h₁, h₂, hfeq]
      exact Finset.card_le_card_of_injOn f_TS hf_maps hf_inj
  have hcompl_le : (Sᶜ : Finset W).card ≤ (Tᶜ : Finset V).card := by
    rw [Finset.card_compl, Finset.card_compl]
    have hS_le : S.card ≤ Fintype.card W := Finset.card_le_univ S
    omega
  let e_compl : (Sᶜ : Finset W) ↪ (Tᶜ : Finset V) :=
    (Sᶜ.equivFin.toEmbedding.trans (Fin.castLEEmb hcompl_le)).trans
      Tᶜ.equivFin.symm.toEmbedding
  let ψ : W → V := fun w =>
    if hw : w ∈ S then
      Classical.choose ((Finset.mem_filter.mp hw).2)
    else
      (e_compl ⟨w, Finset.mem_compl.mpr hw⟩).1
  have hψ_emb : ∀ w : W, ∀ hw : w ∈ S, emb (ψ w) = φ w := by
    intro w hw
    dsimp [ψ]
    rw [dif_pos hw]
    exact Classical.choose_spec ((Finset.mem_filter.mp hw).2)
  have hψ_mem_T : ∀ w : W, w ∈ S → ψ w ∈ T := by
    intro w hw
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨w, hψ_emb w hw⟩
  have hψ_not_mem_T : ∀ w : W, w ∉ S → ψ w ∉ T := by
    intro w hw
    dsimp [ψ]
    rw [dif_neg hw]
    exact Finset.mem_compl.mp (e_compl ⟨w, Finset.mem_compl.mpr hw⟩).2
  have hψ_inj : Function.Injective ψ := by
    intro w₁ w₂ h
    by_cases hw₁ : w₁ ∈ S <;> by_cases hw₂ : w₂ ∈ S
    · apply φ.injective
      change φ w₁ = φ w₂
      rw [← hψ_emb w₁ hw₁, ← hψ_emb w₂ hw₂, h]
    · exfalso
      have hin := hψ_mem_T w₁ hw₁
      rw [h] at hin
      exact hψ_not_mem_T w₂ hw₂ hin
    · exfalso
      have hin := hψ_mem_T w₂ hw₂
      rw [← h] at hin
      exact hψ_not_mem_T w₁ hw₁ hin
    · dsimp [ψ] at h
      rw [dif_neg hw₁, dif_neg hw₂] at h
      have he := e_compl.injective (Subtype.ext h)
      exact congrArg Subtype.val he
  refine ⟨⟨⟨ψ, ?_⟩, hψ_inj⟩⟩
  intro w₁ w₂ hadj
  have hmap_adj := φ.toHom.map_adj hadj
  rw [SimpleGraph.map_adj] at hmap_adj
  rcases hmap_adj with ⟨v₁, v₂, hv_adj, hv₁, hv₂⟩
  have hw₁ : w₁ ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨v₁, hv₁⟩
  have hw₂ : w₂ ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨v₂, hv₂⟩
  have hψ₁ : ψ w₁ = v₁ := emb.injective ((hψ_emb w₁ hw₁).trans hv₁.symm)
  have hψ₂ : ψ w₂ = v₂ := emb.injective ((hψ_emb w₂ hw₂).trans hv₂.symm)
  rw [hψ₁, hψ₂]
  exact hv_adj

lemma card_edgeFinset_le_extremalNumber_of_card_le
    {W V : Type*} [Fintype W] [Fintype V] [DecidableEq W] [DecidableEq V]
    {H : SimpleGraph W} {G : SimpleGraph V} [DecidableRel G.Adj]
    {n : ℕ} (hW : Fintype.card W ≤ Fintype.card V) (hV : Fintype.card V ≤ n)
    (hfree : H.Free G) :
    G.edgeFinset.card ≤ extremalNumber n H := by
  classical
  let emb : V ↪ Fin n := (Fintype.equivFin V).toEmbedding.trans (Fin.castLEEmb hV)
  have hfree_map : H.Free (G.map emb) := free_map_of_card_le hW emb hfree
  have hle := SimpleGraph.card_edgeFinset_le_extremalNumber hfree_map
  rw [Fintype.card_fin, SimpleGraph.card_edgeFinset_map] at hle
  exact hle

/-- Using Bertrand's Postulate, for any `b > 0`, threshold `M₀`, and sufficiently large `n`,
there exists a prime `p > M₀` such that `2 * p ^ b ≤ n` and `n ≤ (2 * 4 ^ b) * p ^ b`. -/
lemma exists_prime_for_algGraph {b : ℕ} (hb : 0 < b) (M₀ : ℕ)
    {n : ℕ} (hn : 2 * (2 * max 1 M₀) ^ b ≤ n) :
    ∃ p : ℕ, Nat.Prime p ∧ M₀ < p ∧ 2 * p ^ b ≤ n ∧ n ≤ (2 * 4 ^ b) * p ^ b := by
  classical
  have hex : ∃ k : ℕ, n < 2 * (2 * (k + 1)) ^ b := by
    refine ⟨n, ?_⟩
    have h1 : n + 1 ≤ (2 * (n + 1)) ^ 1 := by rw [pow_one]; omega
    have h2 : (2 * (n + 1)) ^ 1 ≤ (2 * (n + 1)) ^ b :=
      Nat.pow_le_pow_right (by omega) hb
    omega
  let m := Nat.find hex
  have hm_spec : n < 2 * (2 * (m + 1)) ^ b := Nat.find_spec hex
  have hm_ge : max 1 M₀ ≤ m := by
    by_contra! hlt
    have h1 : 2 * (m + 1) ≤ 2 * max 1 M₀ := by omega
    have h2 : 2 * (2 * (m + 1)) ^ b ≤ 2 * (2 * max 1 M₀) ^ b :=
      Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left h1 b)
    omega
  have hm_pos : 1 ≤ m := le_trans (le_max_left 1 M₀) hm_ge
  have hm_M₀ : M₀ ≤ m := le_trans (le_max_right 1 M₀) hm_ge
  have hm_prev : 2 * (2 * m) ^ b ≤ n := by
    have hlt : m - 1 < m := Nat.sub_lt hm_pos zero_lt_one
    have hmin := Nat.find_min hex hlt
    rw [Nat.sub_add_cancel hm_pos] at hmin
    exact not_lt.mp hmin
  obtain ⟨p, hp_prime, hm_lt_p, hp_le_2m⟩ :=
    Nat.exists_prime_lt_and_le_two_mul m (by omega)
  refine ⟨p, hp_prime, lt_of_le_of_lt hm_M₀ hm_lt_p, ?_, ?_⟩
  · calc 2 * p ^ b
      _ ≤ 2 * (2 * m) ^ b := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hp_le_2m b)
      _ ≤ n := hm_prev
  · have h_m1_le_2p : 2 * (m + 1) ≤ 4 * p := by omega
    calc n
      _ ≤ 2 * (2 * (m + 1)) ^ b := le_of_lt hm_spec
      _ ≤ 2 * (4 * p) ^ b := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left h_m1_le_2p b)
      _ = (2 * 4 ^ b) * p ^ b := by rw [mul_pow, ← mul_assoc]

end ExtremalLowerBound

namespace RootedBipartiteGraph

variable {r a : ℕ} (F : RootedBipartiteGraph r a)

/-- Integer polynomial inequality relating `n ^ (2b - a)` and `(extremalNumber n (F.blowupFin t)) ^ b`. -/
theorem pow_le_mul_extremalNumber_pow (hBal : F.IsBalanced) (ha : 0 < a) (hb : 0 < F.numEdges)
    (ha_le : a ≤ F.numEdges + F.numEdges) :
    let M₀ := max F.fieldSizeThreshold (r + F.blowupParam * a)
    ∀ {n : ℕ}, 2 * (2 * max 1 M₀) ^ F.numEdges ≤ n →
      n ^ (F.numEdges + F.numEdges - a) ≤
        ((2 * 4 ^ F.numEdges) ^ (F.numEdges + F.numEdges - a) * 2 ^ F.numEdges) *
          (extremalNumber n (F.blowupFin F.blowupParam)) ^ F.numEdges := by
  intro M₀ n hn
  let b := F.numEdges
  obtain ⟨p, hp_prime, hM₀_lt_p, h2pb_le_n, hn_le_p⟩ :=
    exists_prime_for_algGraph hb M₀ hn
  have : Fact p.Prime := ⟨hp_prime⟩
  have hcard_K : Fintype.card (ZMod p) = p := ZMod.card p
  have hp_thresh : F.fieldSizeThreshold ≤ Fintype.card (ZMod p) := by
    rw [hcard_K]
    exact le_trans (le_max_left _ _) (le_of_lt hM₀_lt_p)
  obtain ⟨f, hfree_f, hedge_f⟩ :=
    F.exists_free_algGraph_large_edges (K := ZMod p) hBal ha hp_thresh
  rw [hcard_K] at hedge_f
  have hcard_algVert : Fintype.card (AlgVert (ZMod p) b) = 2 * p ^ b := by
    simp [AlgVert, hcard_K]
  have hcard_blowup : Fintype.card (Fin r ⊕ (Fin F.blowupParam × Fin a)) ≤
      Fintype.card (AlgVert (ZMod p) b) := by
    rw [hcard_algVert]
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have h1 : r + F.blowupParam * a ≤ p :=
      le_trans (le_max_right _ _) (le_of_lt hM₀_lt_p)
    have h2 : p ^ 1 ≤ p ^ b := Nat.pow_le_pow_right (Nat.Prime.pos hp_prime) hb
    rw [pow_one] at h2
    omega
  have hV_le_n : Fintype.card (AlgVert (ZMod p) b) ≤ n := by
    rw [hcard_algVert]
    exact h2pb_le_n
  have hedge_le_ex : (algGraph f).edgeFinset.card ≤
      extremalNumber n (F.blowup F.blowupParam) :=
    card_edgeFinset_le_extremalNumber_of_card_le hcard_blowup hV_le_n hfree_f
  rcases F.blowupFin_iso F.blowupParam with ⟨iso⟩
  have hex_eq : extremalNumber n (F.blowup F.blowupParam) =
      extremalNumber n (F.blowupFin F.blowupParam) :=
    SimpleGraph.extremalNumber_congr_right iso
  rw [hex_eq] at hedge_le_ex
  let ex := extremalNumber n (F.blowupFin F.blowupParam)
  have hp_2ba_mul : p ^ a * p ^ (b + b - a) ≤ p ^ a * (2 * ex) := by
    calc p ^ a * p ^ (b + b - a)
      _ = p ^ (a + (b + b - a)) := (pow_add p a (b + b - a)).symm
      _ = p ^ (b + b) := by rw [Nat.add_sub_of_le ha_le]
      _ ≤ 2 * p ^ a * (algGraph f).edgeFinset.card := hedge_f
      _ ≤ 2 * p ^ a * ex := Nat.mul_le_mul_left _ hedge_le_ex
      _ = p ^ a * (2 * ex) := by ring
  have hp_2ba : p ^ (b + b - a) ≤ 2 * ex :=
    Nat.le_of_mul_le_mul_left hp_2ba_mul (pow_pos (Nat.Prime.pos hp_prime) a)
  have hpb_2ba : (p ^ b) ^ (b + b - a) ≤ 2 ^ b * ex ^ b := by
    calc (p ^ b) ^ (b + b - a)
      _ = p ^ (b * (b + b - a)) := (pow_mul p b (b + b - a)).symm
      _ = p ^ ((b + b - a) * b) := by rw [mul_comm]
      _ = (p ^ (b + b - a)) ^ b := pow_mul p (b + b - a) b
      _ ≤ (2 * ex) ^ b := Nat.pow_le_pow_left hp_2ba b
      _ = 2 ^ b * ex ^ b := mul_pow 2 ex b
  calc n ^ (b + b - a)
    _ ≤ ((2 * 4 ^ b) * p ^ b) ^ (b + b - a) := Nat.pow_le_pow_left hn_le_p (b + b - a)
    _ = (2 * 4 ^ b) ^ (b + b - a) * (p ^ b) ^ (b + b - a) := mul_pow _ _ _
    _ ≤ (2 * 4 ^ b) ^ (b + b - a) * (2 ^ b * ex ^ b) := Nat.mul_le_mul_left _ hpb_2ba
    _ = ((2 * 4 ^ b) ^ (b + b - a) * 2 ^ b) * ex ^ b := by ring

/-- Main algebraic lower bound theorem: for any balanced rooted bipartite graph `F` with `a > 0`,
`b = #F.G.edgeFinset > 0`, and `a ≤ 2b`, there exist `t ≥ 1`, `c₁ > 0`, and `N₀` such that for
all `n ≥ N₀`, `c₁ * n ^ (2 - a / b) ≤ extremalNumber n (F.blowupFin t)`. -/
theorem exists_blowup_extremalNumber_lower_bound (hBal : F.IsBalanced) (ha : 0 < a)
    (hb : 0 < F.numEdges) (ha_le : a ≤ F.numEdges + F.numEdges) :
    ∃ (t : ℕ) (c₁ : ℝ) (N₀ : ℕ), 0 < t ∧ 0 < c₁ ∧
      ∀ n : ℕ, N₀ ≤ n →
        c₁ * (n : ℝ) ^ ((2 : ℝ) - (a : ℝ) / (F.numEdges : ℝ)) ≤
          (extremalNumber n (F.blowupFin t) : ℝ) := by
  let b := F.numEdges
  let t := F.blowupParam
  have ht_pos : 0 < t := by
    dsimp [t, blowupParam, singCopiesCount]
    have : 0 < 2 ^ a := pow_pos zero_lt_two a
    have : 0 < b * r + a + 1 := by omega
    positivity
  let M₀ := max F.fieldSizeThreshold (r + t * a)
  let N₀ := max 1 (2 * (2 * max 1 M₀) ^ b)
  let C₀ : ℕ := (2 * 4 ^ b) ^ (b + b - a) * 2 ^ b
  have hC₀_pos : (0 : ℝ) < (C₀ : ℝ) := by
    have : 0 < C₀ := by
      dsimp [C₀]
      positivity
    exact Nat.cast_pos.mpr this
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hb_ne : (b : ℝ) ≠ 0 := ne_of_gt hb_pos
  let c₁ : ℝ := ((C₀ : ℝ) ^ (1 / (b : ℝ)))⁻¹
  have hc₁_pos : 0 < c₁ := by
    dsimp [c₁]
    positivity
  refine ⟨t, c₁, N₀, ht_pos, hc₁_pos, fun n hn => ?_⟩
  have hn_alg : 2 * (2 * max 1 M₀) ^ b ≤ n := le_trans (le_max_right _ _) hn
  have hnat_ineq := F.pow_le_mul_extremalNumber_pow hBal ha hb ha_le hn_alg
  have hreal_ineq : ((n : ℝ) ^ (b + b - a : ℕ)) ≤
      (C₀ : ℝ) * ((extremalNumber n (F.blowupFin t) : ℝ) ^ b) := by
    exact_mod_cast hnat_ineq
  have hrpow_ineq := Real.rpow_le_rpow (by positivity) hreal_ineq (by positivity : (0 : ℝ) ≤ 1 / (b : ℝ))
  have hlhs : ((n : ℝ) ^ (b + b - a : ℕ)) ^ (1 / (b : ℝ)) =
      (n : ℝ) ^ ((2 : ℝ) - (a : ℝ) / (b : ℝ)) := by
    rw [← Real.rpow_natCast (n : ℝ) (b + b - a),
      ← Real.rpow_mul (Nat.cast_nonneg n)]
    congr 1
    rw [Nat.cast_sub ha_le, Nat.cast_add]
    field_simp [hb_ne]
    ring
  have hrhs : ((C₀ : ℝ) * ((extremalNumber n (F.blowupFin t) : ℝ) ^ b)) ^ (1 / (b : ℝ)) =
      ((C₀ : ℝ) ^ (1 / (b : ℝ))) * (extremalNumber n (F.blowupFin t) : ℝ) := by
    rw [Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast (extremalNumber n (F.blowupFin t) : ℝ) b,
      ← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div_cancel hb_ne, Real.rpow_one]
  rw [hlhs, hrhs] at hrpow_ineq
  calc c₁ * (n : ℝ) ^ ((2 : ℝ) - (a : ℝ) / (b : ℝ))
    _ ≤ c₁ * (((C₀ : ℝ) ^ (1 / (b : ℝ))) * (extremalNumber n (F.blowupFin t) : ℝ)) :=
      mul_le_mul_of_nonneg_left hrpow_ineq (le_of_lt hc₁_pos)
    _ = (extremalNumber n (F.blowupFin t) : ℝ) := by
      dsimp [c₁]
      rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

end RootedBipartiteGraph

end Erdos571
