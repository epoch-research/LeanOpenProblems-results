import Submission.FeatureCarrier10

/-! # A finite affine intersection bound for irreducible plane curves

This intentionally nonsharp bound is enough to identify degree-bounded curve
carriers in a dense incidence design.  It is proved entirely with univariate
resultants, determinant degree bounds and counting roots on vertical fibers.
No algebraic closure, curve smoothness, or generic-coordinate lemma is used. -/

namespace Erdos101.PlaneOverlap
open Polynomial Finset
open scoped Polynomial.Bivariate Classical
variable {k : Type*} [Field k]

/-- Rectangular bidegree bound for a two-variable polynomial. -/
def Bounded (d : ℕ) (f : k[X][Y]) : Prop :=
  f.natDegree ≤ d ∧ ∀ i, (f.coeff i).natDegree ≤ d

theorem det_degree {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n k[X]) (d : ℕ)
    (h : ∀ i j, (M i j).natDegree ≤ d) : M.det.natDegree ≤ Fintype.card n * d := by
  classical
  rw [Matrix.det_apply]
  apply natDegree_sum_le_of_forall_le
  intro σ _
  calc
    _ = (∏ i, M (σ i) i).natDegree := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h
      · rw [h,one_smul]
      · rw [h,Units.neg_smul,one_smul,natDegree_neg]
    _ ≤ ∑ i, (M (σ i) i).natDegree := natDegree_prod_le _ _
    _ ≤ _ := by simpa using sum_le_card_nsmul univ _ d (fun (i : n) _ ↦ h (σ i) i)

/-- `2d²` bound suffices for the polynomial locating all projected common
zeros. Allows both polynomials to have less than their maximum bidegrees. -/
theorem res_degree (f g : k[X][Y]) (d : ℕ) (hf : Bounded d f) (hg : Bounded d g) :
    (f.resultant g).natDegree ≤ 2*d^2 := by
  have h : ∀ i j, ((sylvester f g f.natDegree g.natDegree) i j).natDegree ≤ d := by
    intro i j; induction j using Fin.addCases with
    | left j => simp only [sylvester,Matrix.of_apply,Fin.addCases_left]; split_ifs <;> simp [hg.2]
    | right j => simp only [sylvester,Matrix.of_apply,Fin.addCases_right]; split_ifs <;> simp [hf.2]
  calc
    _ ≤ (f.natDegree+g.natDegree)*d := by simpa [resultant] using det_degree _ d h
    _ ≤ (d+d)*d := Nat.mul_le_mul_right _ (Nat.add_le_add hf.1 hg.1)
    _ = _ := by ring

/-- Primitive equations have no whole vertical fiber. -/
theorem nonzero_fiber (f : k[X][Y]) (hf : f.IsPrimitive) (x : k) : f.map (evalRingHom x) ≠ 0 := by
  intro he
  apply not_isUnit_X_sub_C x
  apply (isPrimitive_iff_isUnit_of_C_dvd.mp hf)
  apply (C_dvd_iff_dvd_coeff _ _).mpr; intro i
  apply dvd_iff_isRoot.mpr
  have hz := congrArg (fun p : k[X] ↦ p.coeff i) he
  simpa [IsRoot] using hz

theorem res_nonzero (f g : k[X][Y]) (hf : Irreducible f) (hdeg : f.natDegree ≠ 0) (hnd : ¬ f ∣ g) :
    f.resultant g ≠ 0 := by
  let L := FractionRing k[X]
  let a := algebraMap k[X] L
  have ha : Function.Injective a := IsFractionRing.injective _ _
  have hprim := hf.isPrimitive hdeg
  have hirr : Irreducible (f.map a) := (hprim.irreducible_iff_irreducible_map_fraction_map).mp hf
  have hcop : IsCoprime (f.map a) (g.map a) := (hirr.isCoprime_or_dvd _).resolve_right (fun h ↦
    hnd ((hprim.dvd_iff_fraction_map_dvd_fraction_map L).mpr h))
  intro h
  apply resultant_ne_zero _ _ hcop
  rw [natDegree_map_eq_of_injective ha,natDegree_map_eq_of_injective ha,resultant_map_map,h,map_zero]

/-- A shared root remains a zero of the *padded* resultant, including fibers
where specialization lowers either exhibited degree. -/
theorem root_padded (p q : k[X]) (y : k) (m n : ℕ) (h0 : p ≠ 0)
    (hm : p.natDegree ≤ m) (hn : q.natDegree ≤ n) (hp : p.eval y = 0) (hq : q.eval y = 0) :
    p.resultant q m n=0 := by
  have hh : p.resultant q = 0 := resultant_eq_zero_iff.mpr ⟨Or.inl h0,fun h ↦ by
    rcases (h.map (evalRingHom y)).ne_zero_or_ne_zero with h|h
    · exact h hp
    · exact h hq⟩
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hm
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [resultant_add_left_deg p q _ _ _ le_rfl,resultant_add_right_deg p q _ _ _ le_rfl,hh,mul_zero,mul_zero]

/-- A Bézout-type one-sided bound: the other polynomial need not be
irreducible, just not divisible by the irreducible nonvertical equation. -/
theorem one_sided (f g : k[X][Y]) (d : ℕ) (hf : Bounded d f) (hg : Bounded d g)
    (hirr : Irreducible f) (hdeg : f.natDegree ≠ 0) (hnd : ¬ f ∣ g)
    (S : Finset (k × k)) (hs : ∀ z ∈ S, f.evalEval z.1 z.2 = 0 ∧ g.evalEval z.1 z.2 = 0) :
    S.card ≤ 2*d^3 := by
  classical
  have h0 := nonzero_fiber f (hirr.isPrimitive hdeg)
  have hR : f.resultant g ≠ 0 := res_nonzero f g hirr hdeg hnd
  let A := S.image Prod.fst
  have hA : A.card ≤ (f.resultant g).natDegree := by
    apply card_le_degree_of_subset_roots
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp (show x∈A from hx)
    apply (mem_roots hR).mpr
    change (evalRingHom z.1) (f.resultant g) = 0
    rw [← resultant_map_map]
    exact root_padded _ _ z.2 _ _ (h0 z.1) natDegree_map_le natDegree_map_le
      (by rw [map_evalRingHom_eval]; exact (hs z hz).1) (by rw [map_evalRingHom_eval]; exact (hs z hz).2)
  have hcnt : S.card ≤ d * A.card := by
    apply card_le_mul_card_image (f := Prod.fst)
    intro x hx
    let T := S.filter (fun z ↦ z.1=x)
    have hinj : Set.InjOn Prod.snd (T : Set (k × k)) := by
      intro a ha b hb hab; exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) hab
    calc
      _ = (T.image Prod.snd).card := (card_image_of_injOn hinj).symm
      _ ≤ (f.map (evalRingHom x)).natDegree := by
        apply card_le_degree_of_subset_roots
        intro y hy
        obtain ⟨z,hz,rfl⟩ := mem_image.mp (show y ∈ T.image Prod.snd from hy)
        apply (mem_roots (h0 x)).mpr; rw [IsRoot.def,map_evalRingHom_eval,← (mem_filter.mp hz).2]
        exact (hs z (mem_filter.mp hz).1).1
      _ ≤ _ := natDegree_map_le.trans hf.1
  calc
    _ ≤ d*(2*d^2) := hcnt.trans (Nat.mul_le_mul_left _ (hA.trans (res_degree _ _ d hf hg)))
    _ = _ := by ring

#print axioms res_degree
#print axioms one_sided

/-- Finite affine overlap for any two nonassociated irreducible equations,
including the vertical case. -/
theorem overlap (f g : k[X][Y]) (d : ℕ) (hf : Bounded d f) (hg : Bounded d g)
    (hirr : Irreducible f) (hgir : Irreducible g) (hdist : ¬Associated f g)
    (S : Finset (k × k)) (hs : ∀ z ∈ S, f.evalEval z.1 z.2 = 0 ∧ g.evalEval z.1 z.2 = 0) :
    S.card ≤ 2*d^3 := by
  classical
  by_cases hf' : f.natDegree=0
  · by_cases hg' : g.natDegree=0
    · by_cases hS : S.Nonempty
      · exfalso
        obtain ⟨z,hz⟩ := hS
        obtain ⟨a,rfl⟩ := natDegree_eq_zero.mp hf'
        obtain ⟨b,rfl⟩ := natDegree_eq_zero.mp hg'
        obtain ⟨ha,hb⟩ := hs z hz
        rw [evalEval_C] at ha hb
        let h : k[X] := X-C z.1
        have hda : h ∣ a := dvd_iff_isRoot.mpr ha
        have hdb : h ∣ b := dvd_iff_isRoot.mpr hb
        have hA : C h ∣ C a := map_dvd (C : k[X] →+* k[X][Y]) hda
        have hB : C h ∣ C b := map_dvd (C : k[X] →+* k[X][Y]) hdb
        have hh : ¬ IsUnit (C h) := fun hh ↦ not_isUnit_X_sub_C z.1 (isUnit_C.mp hh)
        exact hdist (((hirr.dvd_iff.mp hA).resolve_left hh).trans ((hgir.dvd_iff.mp hB).resolve_left hh).symm)
      · simp [not_nonempty_iff_eq_empty.mp hS]
    · exact one_sided g f d hg hf hgir hg'
        (fun h ↦ hdist (hgir.associated_of_dvd hirr h).symm) S (fun z hz ↦ (hs z hz).symm)
  · exact one_sided f g d hf hg hirr hf' (fun h ↦ hdist (hirr.associated_of_dvd hgir h)) S hs

/-- Degree-bounded equations use one finite vector of coefficients. -/
abbrev Ind (d : ℕ) := Fin (d+1) × Fin (d+1)

def veronese (d : ℕ) (z : k × k) (t : Ind d) : k := z.1^t.2.val * z.2^t.1.val

noncomputable def coeffs (d : ℕ) (F : k[X][Y]) (t : Ind d) : k := (F.coeff t.1.val).coeff t.2.val

lemma eval_eq_dot (d : ℕ) (f : k[X][Y]) (h : Bounded d f) (x y : k) :
    f.evalEval x y = (veronese d (x,y)) ⬝ᵥ (coeffs d f) := by
  classical
  rw [← map_evalRingHom_eval,eval_eq_sum_range' (lt_of_le_of_lt (natDegree_map_le.trans h.1) d.lt_succ_self)]
  simp only [coeff_map,coe_evalRingHom]
  rw [dotProduct,← univ_product_univ,Finset.sum_product]
  simp only [veronese,coeffs]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ ∑ j : Fin (d+1), x^j.val*y^i*(f.coeff i).coeff j.val) (d+1)]
  apply sum_congr rfl; intro i hi
  rw [eval_eq_sum_range' (lt_of_le_of_lt (h.2 i) d.lt_succ_self),sum_mul,
    Fin.sum_univ_eq_sum_range (fun j ↦ x^j*y^i*(f.coeff i).coeff j) (d+1)]
  apply sum_congr rfl; intros; ring

#print axioms overlap
#print axioms eval_eq_dot

section Visitors
open Erdos101.FeatureCarrier
variable {I P E : Type*} [Fintype I]

/-- Bounded-degree visiting equations on a rich family share one irreducible
curve after a positive-density restriction. Static sites are distinctly
embedded in the affine plane; the field can be arbitrary. The conclusion is
association of the defining polynomials, not just equality on sampled sites. -/
theorem common_curve (p : I → E → P) (F : Finset E) (N K d : ℕ) (static : I)
    (dyn : Finset I) (hv : dyn.Nonempty) (hs : static ∉ dyn)
    (pos : P ↪ k × k) (form : I → P → k[X][Y])
    (hform : ∀ j x, Irreducible (form j x) ∧ Bounded d (form j x))
    (hvis : ∀ j ∈ dyn, ∀ e ∈ F,
      (form j (p j e)).evalEval (pos (p static e)).1 (pos (p static e)).2 = 0)
    (hn : ∀ i, (F.image (p i)).card ≤ N)
    (hp : ∀ i j, i ≠ j → Set.InjOn (fun e ↦ (p i e,p j e)) (F : Set E))
    (hd : N^2 ≤ K*F.card)
    (hsize : 2*d^3 * shock^[Fintype.card I * (d+1)^2] K < N) :
    ∃ T ⊆ F, N^2 ≤ shock^[Fintype.card I * (d+1)^2] K * T.card ∧
      ∃ f : k[X][Y], Irreducible f ∧ Bounded d f ∧
        ∀ j ∈ dyn, ∀ e ∈ T, Associated (form j (p j e)) f := by
  classical
  let C' := {a : Associates k[X][Y] // ∃ f : k[X][Y], Irreducible f ∧ Bounded d f ∧ Associates.mk f = a}
  let rep : C' → k[X][Y] := fun c ↦ Classical.choose c.prop
  have hrep (a : C') : Irreducible (rep a) ∧ Bounded d (rep a) ∧ Associates.mk (rep a) = a.val :=
    Classical.choose_spec a.prop
  let label : I → P → C' := fun i x ↦ ⟨Associates.mk (form i x),form i x,(hform i x).1,(hform i x).2,rfl⟩
  let loc : C' → Set P := fun a ↦ {z | (rep a).evalEval (pos z).1 (pos z).2 = 0}
  let v : I → P → Ind d → k := fun j x ↦ if j = static then veronese d (pos x) else coeffs d (form j x)
  have hl (j : I) (y : P) : Associated (rep (label j y)) (form j y) :=
    Associates.mk_eq_mk_iff_associated.mp (hrep _).2.2
  have hloc (j : I) (x y : P) : x ∈ loc (label j y) ↔ (form j y).evalEval (pos x).1 (pos x).2 = 0 :=
    (Associated.map (evalEvalRingHom (pos x).1 (pos x).2) (hl j y)).eq_zero_iff
  have hcode (j : I) (hj : j ∈ dyn) (x y : P) :
      x ∈ loc (label j y) ↔ dotProductBilin k k (v static x) (v j y) = 0 := by
    have hne : j ≠ static := fun h ↦ hs (h ▸ hj)
    rw [hloc,eval_eq_dot d (form j y) (hform j y).2]; simp [v,hne]
  have hcap (a b : C') (hab : a ≠ b) (U : Finset P) (hU : ∀ x ∈ U, x ∈ loc a ∧ x ∈ loc b) :
      U.card ≤ 2*d^3 := by
    rw [← card_image_of_injOn (s := U) pos.injective.injOn]
    apply overlap (rep a) (rep b) d (hrep a).2.1 (hrep b).2.1 (hrep a).1 (hrep b).1
    · intro h; apply hab; apply Subtype.ext
      rw [← (hrep a).2.2,← (hrep b).2.2]; exact Associates.mk_eq_mk_iff_associated.mpr h
    · intro z hz; obtain ⟨x,hx,rfl⟩ := mem_image.mp hz; exact hU x hx
  have hdim : Module.finrank k (Ind d → k) = (d+1)^2 := by simp [Ind,pow_two]
  obtain ⟨T,hT,hN,c,hc⟩ := common_visiting_locus p v F N K (2*d^3) static dyn hv hs
    loc label (fun _ ↦ dotProductBilin k k) hcode (fun j hj e he ↦ (hloc j _ _).mpr (hvis j hj e he))
    hcap hn hp hd (by rwa [hdim])
  refine ⟨T,hT,by rwa [hdim] at hN,rep c,(hrep c).1,(hrep c).2.1,?_⟩
  intro j hj e he; rw [← hc j hj e he]; exact (hl _ _).symm
end Visitors

#print axioms common_curve
end Erdos101.PlaneOverlap
