import Submission.DeepBall
import Submission.ShortPlace

/-! DeepPlace. -/

namespace Erdos101.DeepBall
open Finset Matrix TauCeti AlgebraicGeometry Erdos101.ShortSwitch
open scoped BigOperators Classical WithZero
variable {k F I A : Type*} [Field k] [Field F] [Algebra k F] [Fintype I] [Nonempty I]

noncomputable def cost (x : A → I → F) (v : Valuation F ℤᵐ⁰) (a b : A) : ℕ :=
  if a=b then 0 else (contact v (x a) (x b)).toNat

lemma cost_off (x : A → I → F) (hx : ∀ a, x a≠0) (hw : ∀ a b, a≠b → wedge (x a) (x b)≠0)
    (v : Valuation F ℤᵐ⁰) {a b : A} (hab : a≠b) : (cost x v a b : ℤ) = contact v (x a) (x b) := by
  rw [cost,if_neg hab,Int.toNat_of_nonneg (contact_nonneg _ _ _ (hx _) (hx _) (hw _ _ hab))]

lemma level_iff (x : A → I → F) (hx : ∀ a, x a≠0) (hw : ∀ a b, a≠b → wedge (x a) (x b)≠0)
    (v : Valuation F ℤᵐ⁰) (l : ℕ) (a b : A) :
    (b=a ∨ l ≤ cost x v a b) ↔ Near v (WithZero.exp (-(l:ℤ))) (x a) (x b) := by
  by_cases h : a=b
  · subst b; exact ⟨fun _ ↦ Near.refl v (WithZero.exp (-(l:ℤ))) (x a),fun _ ↦ Or.inl rfl⟩
  rw [or_iff_right (Ne.symm h),←contact_iff v _ _ (hx _) (hx _) (hw _ _ h),←cost_off x hx hw v h]; exact_mod_cast Iff.rfl

lemma cost_symm (x : A → I → F) (hx : ∀ a, x a≠0) (hw : ∀ a b, a≠b → wedge (x a) (x b)≠0)
    (v : Valuation F ℤᵐ⁰) (a b : A) : cost x v a b=cost x v b a := by
  by_cases he : a=b
  · subst b; rfl
  have hs {a b} (hne : a≠b) : cost x v a b ≤ cost x v b a := by
    apply Or.resolve_left _ hne
    rw [level_iff x hx hw v]
    exact ((level_iff x hx hw v _ a b).mp (Or.inr le_rfl)).symm
  exact (hs he).antisymm (hs (Ne.symm he))

lemma cost_ultra (x : A → I → F) (hx : ∀ a, x a≠0) (hw : ∀ a b, a≠b → wedge (x a) (x b)≠0)
    (v : Valuation F ℤᵐ⁰) (a b c : A) (hac : a≠c) :
    min (cost x v a b) (cost x v b c) ≤ cost x v a c := by
  apply Or.resolve_left _ hac.symm
  rw [level_iff x hx hw v]
  exact ((level_iff x hx hw v _ a b).mp (Or.inr (min_le_left ..))).trans
    ((level_iff x hx hw v _ b c).mp (Or.inr (min_le_right ..))) (hx b)

lemma recenter [Fintype A] (x : A → I → F) (hx : ∀ a, x a≠0) (hw : ∀ a b, a≠b → wedge (x a) (x b)≠0)
    (v : Valuation F ℤᵐ⁰) (l : ℕ) (a b : A) (hab : b=a ∨ l ≤ cost x v a b) :
    univ.filter (fun z ↦ z=b ∨ l ≤ cost x v b z) = univ.filter (fun z ↦ z=a ∨ l ≤ cost x v a z) := by
  ext z; simp only [mem_filter,mem_univ,true_and,level_iff x hx hw]
  have hh := (level_iff x hx hw v l a b).mp hab
  exact ⟨fun h ↦ hh.trans h (hx b),fun h ↦ hh.symm.trans h (hx a)⟩

theorem level_mask (x : A → I → F) (hx : ∀ a, x a≠0) (hw : ∀ a b, a≠b → wedge (x a) (x b)≠0)
    (v : Place k F) (l : ℕ) (hl : 0<l) (a : A) :
    ∃ G : (Matrix I I F)ˣ, ∃ j : I, ∀ b, (b=a ∨ l ≤ cost x v.valuation a b) ↔
      v.valuation ((G.val*ᵥx b) j)=box v.valuation (G.val*ᵥx b) := by
  obtain ⟨s,hs,hord⟩ := v.exists_ne_zero_ord_eq (l:ℤ)
  have he : v.valuation s = WithZero.exp (-(l:ℤ)) := hord ▸ v.valuation_eq_exp_neg_ord hs
  have hlt : v.valuation s < 1 := he.trans_lt (by rw [←WithZero.exp_zero,WithZero.exp_lt_exp]; omega)
  obtain ⟨G,j,hm⟩ := ball_mask v.valuation s hs hlt (x a) (hx a)
  exact ⟨G,j,fun b ↦ (level_iff x hx hw _ _ _ _).trans (he ▸ hm (x b) (hx b))⟩

lemma logBox_eq (x : I → F) (v : Place k F) (D : Divisor k F)
    (hbound : ∀ t, x t ∈ riemannRochSpace D)
    (hp : ∃ j, v.valuation (x j)=WithZero.exp (D.coeff v)) : (box v.valuation x).log = D.coeff v := by
  obtain ⟨j,hj⟩ := hp
  have h : box v.valuation x = WithZero.exp (D.coeff v) := le_antisymm
    (sup'_le _ _ (fun t _ ↦ mem_riemannRochSpace_iff.mp (hbound t) v)) (hj ▸ coord _ x j)
  rw [h,WithZero.log_exp]

lemma arrow_coeff (hF : IsFunctionField k F) (x : A → I → F) (hx : ∀ a, x a≠0)
    (hw : ∀ a b, a≠b → wedge (x a) (x b)≠0) (m : A → Divisor k F)
    (hm : ∀ (p : Place k F) a, (m a).coeff p = -(box p.valuation (x a)).log)
    (u v b : A) (hub : u≠b) (hvb : v≠b) (g : Fˣ) (h : F) (rel : x u = (g:F) • x v + h • x b) (p : Place k F) :
    (m u - m v - Divisor.principal hF g).coeff p = (cost x p.valuation b v : ℤ) - (cost x p.valuation b u : ℤ) := by
  rw [cost_symm x hx hw _ b v,cost_symm x hx hw _ b u,cost_off x hx hw _ hvb,cost_off x hx hw _ hub,
    WeilDivisor.coeff_sub,WeilDivisor.coeff_sub,Divisor.coeff_principal,hm,hm,p.ord_def]
  have he := arrow p.valuation (x u) (x v) (x b) (g:F) h g.ne_zero rel (hw v b hvb)
  linarith

theorem catalog_variation {E : Type*} (hF : IsFunctionField k F) (S : Finset E)
    (x : A → I → F) (hx : ∀ a, x a≠0) (hw : ∀ a b, a≠b → wedge (x a) (x b)≠0) (m : A → Divisor k F)
    (hm : ∀ (p : Place k F) a, (m a).coeff p = -(box p.valuation (x a)).log)
    (u v b : E → A) (h1 : ∀ e ∈ S,u e≠b e) (h2 : ∀ e ∈ S,v e≠b e) (g : E → Fˣ) (h : E → F)
    (rel : ∀ e ∈ S,x (u e) = (g e:F) • x (v e) + h e • x (b e)) :
    ∃ P : Finset (Place k F), ∀ e ∈ S, divCost hF m (u e) (g e) (v e) =
      ∑ p ∈ P, (p.degree:ℤ) * |(cost x p.valuation (b e) (u e):ℤ) - (cost x p.valuation (b e) (v e):ℤ)| := by
  classical
  let d e := m (u e) - m (v e) - Divisor.principal hF (g e)
  let P := S.biUnion (fun e ↦ |d e|.support)
  refine ⟨P,?_⟩; intro e he
  change Divisor.degree |d e| = _
  rw [Divisor.degree_eq_sum_support]
  have hs : |d e|.support ⊆ P := subset_biUnion_of_mem (fun a ↦ |d a|.support) he
  rw [sum_subset hs (by intro p hp hn; simp [Finsupp.notMem_support_iff.mp hn])]
  apply sum_congr rfl; intro p hp
  have hcoeff := arrow_coeff hF x hx hw m hm (u e) (v e) (b e) (h1 e he) (h2 e he) (g e) (h e) (rel e he) p
  change |d e p| * _ = _
  rw [show d e p = _ from hcoeff,abs_sub_comm,mul_comm]

lemma int_dist_eq_abs (a b : ℕ) : (Nat.dist a b : ℤ) = |(a:ℤ)-b| := by
  rcases le_total a b with h|h
  · rw [Nat.dist_eq_sub_of_le h,Int.natCast_sub h, abs_of_nonpos (by exact sub_nonpos.mpr (by omega))]; ring
  · rw [Nat.dist_eq_sub_of_le_right h,Int.natCast_sub h,abs_of_nonneg (by exact sub_nonneg.mpr (by omega))]

theorem catalog_dist {E : Type*} (hF : IsFunctionField k F) (S : Finset E)
    (x : A → I → F) (hx : ∀ a, x a≠0) (hw : ∀ a b, a≠b → wedge (x a) (x b)≠0) (m : A → Divisor k F)
    (hm : ∀ (p : Place k F) a, (m a).coeff p = -(box p.valuation (x a)).log)
    (u v b : E → A) (h1 : ∀ e ∈ S,u e≠b e) (h2 : ∀ e ∈ S,v e≠b e) (g : E → Fˣ) (h : E → F)
    (rel : ∀ e ∈ S,x (u e) = (g e:F) • x (v e) + h e • x (b e)) :
    ∃ P : Finset (Place k F), ∀ e ∈ S, divCost hF m (u e) (g e) (v e) =
      ((∑ p ∈ P, p.degree * Nat.dist (cost x p.valuation (b e) (u e)) (cost x p.valuation (b e) (v e)) : ℕ):ℤ) := by
  obtain ⟨P,hP⟩ := catalog_variation hF S x hx hw m hm u v b h1 h2 g h rel
  refine ⟨P,fun e he ↦ ?_⟩
  simpa only [Nat.cast_sum,Nat.cast_mul,int_dist_eq_abs] using hP e he

end Erdos101.DeepBall
