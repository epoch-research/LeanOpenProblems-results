import Submission.Proof.Work.SkewWallHigh

/-! # Equation-free high trace test on the bare chart -/
namespace Erdos1083.SkewWall
open MvPolynomial Algebra Finset
open scoped Matrix
noncomputable section
variable {ι K L : Type*} [Field K] [Field L] [Algebra K L] [Fintype ι]

section Coordinates
variable [DecidableEq ι] (i j : ι)

/-- Coordinates on an elementary nonempty open in the cone of decomposable matrices. -/
abbrev Slots := Option (Free i j ⊕ Free i j)

def pairIndex : Slots i j → ι × ι
  | none => (i,j)
  | some (Sum.inl q) => (i,q)
  | some (Sum.inr q) => (j,q)

lemma card_slots (h : i ≠ j) : Fintype.card (Slots i j) = 2*(Fintype.card ι-2)+1 := by
  have h' : Fintype.card (Free i j) = Fintype.card ι-2 := by
    rw [Fintype.card_coe,Free,card_sdiff_of_subset (subset_univ _)]
    simp [h]
  simp only [Slots,Fintype.card_option,Fintype.card_sum,h',two_mul]

/-- Assign all `2n-3` free coordinates, with only the selected pivot required nonzero. -/
lemma realize_slots (hij : i ≠ j) (x : Slots i j → K) (hp : x none ≠ 0) :
    ∃ a b : ι → K, wedge a b ∘ pairIndex i j = x := by
  let a (k : ι) := if h : k ∈ Free i j then -x (some (.inr ⟨k,h⟩)) / x none else
    if k=i then 1 else 0
  let b (k : ι) := if h : k ∈ Free i j then x (some (.inl ⟨k,h⟩)) else
    if k=j then x none else 0
  refine ⟨a,b,?_⟩
  funext v
  rcases v with _ | (k|k)
  · simp [Function.comp,pairIndex,wedge,a,b,Free,hij,hij.symm]
  · have hk : k.val ≠ i ∧ k.val ≠ j := by simpa only [Free,mem_sdiff,mem_univ,true_and,mem_insert,mem_singleton,not_or] using k.property
    simp [Function.comp,pairIndex,wedge,a,b,Free,hij,hk.1,hk.2]
  · have hk : k.val ≠ i ∧ k.val ≠ j := by simpa only [Free,mem_sdiff,mem_univ,true_and,mem_insert,mem_singleton,not_or] using k.property
    simp [Function.comp,pairIndex,wedge,a,b,Free,hij.symm,hk.1,hk.2,hp]

/-- Every polynomial relation in these free coordinates comes from a
nontrivial equation on the full cone, over the ORIGINAL infinite field. -/
lemma nonzero_on_cone [Infinite K] (hij : i ≠ j) (p : MvPolynomial (Slots i j) K) (hp : p ≠ 0) :
    ∃ a b : ι → K, eval (wedge a b) (rename (pairIndex i j) p) ≠ 0 := by
  have hn : p * X none ≠ 0 := mul_ne_zero hp (X_ne_zero _)
  obtain ⟨x,hx⟩ : ∃ x, eval x (p * X none) ≠ 0 := by
    by_contra! ha
    exact hn (MvPolynomial.funext (fun x ↦ (ha x).trans (map_zero _).symm))
  rw [map_mul,eval_X,mul_ne_zero_iff] at hx
  obtain ⟨a,b,heq⟩ := realize_slots i j hij x hx.2
  use a,b
  rw [eval_rename,heq]; exact hx.1

end Coordinates

/-- A bounded-rank witness on ANY proper ambient wall automatically has some
relation nonzero on the cone. Its degree need not be bounded for this use:
uniformity is a separate elimination step on the original bounded input. -/
theorem proper_gate [Infinite K] (hn : 2 ≤ Fintype.card ι) (M : ι × ι → L)
    (hr : trdeg K (FieldOf K M) ≤ ((2*Fintype.card ι-4 : ℕ) : Cardinal)) :
    ∃ (P : MvPolynomial (ι × ι) K) (a b : ι → K), eval (wedge a b) P ≠ 0 ∧
      eval₂Hom (algebraMap K L) M P = 0 := by
  classical
  obtain ⟨i,j,hij⟩ := Fintype.one_lt_card_iff.mp (show 1 < Fintype.card ι by omega)
  let f := pairIndex i j
  let F := FieldOf K M
  let q (j : Slots i j) : F := ⟨M (f j),IntermediateField.subset_adjoin _ _ ⟨f j,rfl⟩⟩
  have hdep : ¬ AlgebraicIndependent K (M ∘ f) := by
    intro h
    have hh : AlgebraicIndependent K q := (F.val.algebraicIndependent_iff F.val.injective).1 h
    have hh' := hh.lift_cardinalMk_le_trdeg
    simp only [Cardinal.mk_fintype,Cardinal.lift_natCast,Cardinal.nat_le_lift_iff,card_slots i j hij] at hh'
    have H := hh'.trans hr
    norm_cast at H
    omega
  rw [algebraicIndependent_iff] at hdep
  push Not at hdep
  obtain ⟨p,hz,hp⟩ := hdep
  obtain ⟨a,b,hab⟩ := nonzero_on_cone i j hij p hp
  exact ⟨rename f p,a,b,hab,by change aeval M (rename f p) = _; rwa [aeval_rename]⟩

/-- The final bare-wall conclusion depends only on the two pointwise ranks,
not on any given equations, once the witness and projective label are realized.
The wall rank and relative witness rank may both be certified over extensions. -/
theorem bare_wall [Infinite K] (hn : 3 ≤ Fintype.card ι)
    (z : ℕ) (hz : z ≤ 2 * Fintype.card ι - 4) (l s w : ι → L) (hl : l ≠ 0)
    (horth : l ⬝ᵥ s = 0) (hnorm : ∃ i, l i = 1 ∨ s i = 1) (hw : s ⬝ᵥ w = 1)
    (hwall : trdeg K (FieldOf K (wedge l w)) ≤ z)
    (hhigh : (((z+1)/2 : ℕ) : Cardinal) ≤ trdeg (FieldOf K (projectCoords l s))
      (FieldOf (FieldOf K (projectCoords l s)) (wedge l w))) :
    trdeg K (FieldOf K (projectCoords l s)) ≤ ((2 * Fintype.card ι - 4 : ℕ) : Cardinal) :=
  high_wall_trdeg hn z hz l s w hl horth hnorm hw hwall hhigh (fun he ↦
    proper_gate (by omega) _ (he ▸ hwall))

end
end Erdos1083.SkewWall
