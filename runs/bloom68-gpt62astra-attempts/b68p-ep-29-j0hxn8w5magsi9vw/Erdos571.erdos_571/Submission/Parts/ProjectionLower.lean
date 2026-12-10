import Mathlib

/-! Finite grids of linear projections and the large-coordinate obstruction. -/
noncomputable section
namespace ET.LowerBound
open MvPolynomial

/-- A product detecting all pairwise collisions. -/
def collisionProduct {M R : Type} [Fintype M] [DecidableEq M] [CommRing R] (v : M → R) : R :=
  ∏ ij : M × M, if ij.1 = ij.2 then 1 else v ij.1 - v ij.2

theorem collisionProduct_ne_zero {M R : Type} [Fintype M] [DecidableEq M] [CommRing R] [IsDomain R]
    {v : M → R} : collisionProduct v ≠ 0 ↔ Function.Injective v := by
  rw [collisionProduct, Finset.prod_ne_zero_iff]
  constructor
  · intro h i j he
    by_contra hn
    simpa [hn, he] using h (i,j) (Finset.mem_univ _)
  · rintro h ⟨i,j⟩ _
    by_cases hij : i = j <;> simp [hij, sub_ne_zero, h.eq_iff]

theorem map_collisionProduct {M R T : Type} [Fintype M] [DecidableEq M] [CommRing R] [CommRing T]
    (f : R →+* T) (v : M → R) : f (collisionProduct v) = collisionProduct (f ∘ v) := by
  classical
  simp [collisionProduct, _root_.map_prod, apply_ite]

variable {K : Type} [Field K]

def project {T D : Type} [CommSemiring T] [Fintype D] (u v : D → T) : T := ∑ d, u d * v d

/-- A fixed finite list of linear forms separates every tuple of `m` distinct inputs.
 Each forbidden collision is a linear equation in the direction coefficients. -/
theorem finite_projections (D : Type) [Fintype D] [Infinite K] (m : ℕ) :
    ∃ (L : Type) (_ : Fintype L) (w : L → D → K),
    ∀ v : Fin m → D → K, Function.Injective v → ∃ l, Function.Injective (fun i => project (w l) (v i)) := by
  classical
  obtain ⟨S, hS⟩ := Infinite.exists_subset_card_eq K (m * m + 1)
  refine ⟨D → S, inferInstance, fun l d => (l d).val, fun v hv => ?_⟩
  let lin (i : Fin m) : MvPolynomial D K := ∑ d, X d * C (v i d)
  have he (u : D → K) (i : Fin m) : eval u (lin i) = project u (v i) := by simp [lin, project]
  have hi : Function.Injective lin := by
    intro i j h
    apply hv
    funext d
    have := congrArg (eval (fun k => if k = d then (1 : K) else 0)) h
    simpa [he, project, ite_mul] using this
  have hdeg (i : Fin m) : (lin i).totalDegree ≤ 1 :=
    totalDegree_finsetSum_le fun d _ => (totalDegree_mul _ _).trans (by simp)
  let p := collisionProduct lin
  have hp : p ≠ 0 := collisionProduct_ne_zero.mpr hi
  have hd : p.totalDegree ≤ m * m := by
    apply (totalDegree_finsetProd ..).trans
    calc
      _ ≤ ∑ _ij : Fin m × Fin m, 1 := by
        apply Finset.sum_le_sum; rintro ⟨i,j⟩ _; dsimp only
        split_ifs <;> first | simp | exact (totalDegree_sub _ _).trans (max_le (hdeg i) (hdeg j))
      _ = _ := by simp
  by_contra! hh
  apply hp (eq_zero_of_eval_zero_at_prod_finset p (fun _ => S)
    (fun i => (degreeOf_le_totalDegree _ _).trans_lt (by omega)) ?_)
  intro u hu
  have h := hh (fun d => ⟨u d, hu d⟩)
  rw [show eval u p = collisionProduct (fun i => project u (v i)) by
    rw [show p = collisionProduct lin from rfl, map_collisionProduct]; simp [Function.comp_def, he]]
  exact not_ne_iff.mp (fun hn => h (collisionProduct_ne_zero.mp hn))

omit [Field K] in
open scoped Classical in
/-- If too many distinct tagged vectors occur, a coordinate takes more than `d`
 values; the tag costs only the factor two. -/
theorem large_coordinate {B : Type} [Fintype B] {t d : ℕ} (ht : 2 * d ^ Fintype.card B < t)
    (v : Fin t → Bool × (B → K)) (hv : Function.Injective v) :
    ∃ b : B, d < (Finset.univ.image (fun i => (v i).2 b)).card := by
  classical
  by_contra! h
  let S (b : B) := Finset.univ.image (fun i => (v i).2 b)
  let f (i : Fin t) : Bool × ((b : B) → S b) := ⟨(v i).1, fun b => ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩⟩
  have hf : Function.Injective f := by
    intro i j he
    apply hv
    refine Prod.ext ?_ ?_
    · change (f i).1 = (f j).1; exact congrArg Prod.fst he
    funext b; exact congrArg (fun k => ((k.2 b : S b) : K)) he
  have hc := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_fin, Fintype.card_prod, Fintype.card_bool, Fintype.card_pi, Fintype.card_coe] at hc
  have hs : (∏ b, (S b).card) ≤ d ^ Fintype.card B := calc
    (∏ b, (S b).card) ≤ ∏ _b : B, d := Finset.prod_le_prod (by simp) (fun b _ => h b)
    _ = _ := by simp
  omega

open scoped Classical in
/-- On a large scalar range, some *distinct* representatives violate any fixed
 nontrivial relation. The collision product takes care of repeated coordinates. -/
theorem grid_escape {S : Type} [Fintype S] {q : MvPolynomial S K} (hq : q ≠ 0) :
    ∃ d : ℕ, ∀ {t : ℕ} (x : Fin t → K), d < (Finset.univ.image x).card →
      ∃ j : S ↪ Fin t, eval (fun i => x (j i)) q ≠ 0 := by
  classical
  let p := q * collisionProduct (X : S → MvPolynomial S K)
  have hp : p ≠ 0 := mul_ne_zero hq (collisionProduct_ne_zero.mpr X_injective)
  refine ⟨p.totalDegree, fun x hx => ?_⟩
  obtain ⟨y, hy, hne⟩ : ∃ y : S → K, (∀ i, y i ∈ Finset.univ.image x) ∧ eval y p ≠ 0 := by
    by_contra! hh
    exact hp (eq_zero_of_eval_zero_at_prod_finset p _ (fun _ => (degreeOf_le_totalDegree ..).trans_lt hx) hh)
  have hv : eval y q * collisionProduct y ≠ 0 := by
    simpa [p, map_collisionProduct, Function.comp_def] using hne
  have hyi := collisionProduct_ne_zero.mp (right_ne_zero_of_mul hv)
  have hy' (i) : ∃ j, x j = y i := by simpa using hy i
  choose j hj using hy'
  refine ⟨⟨j, fun a b h => hyi ((hj a).symm.trans ((congrArg x h).trans (hj b)))⟩, ?_⟩
  change eval (fun i => x (j i)) q ≠ 0
  simpa only [hj] using (left_ne_zero_of_mul hv)

end ET.LowerBound
