import Submission.CarrierBridge

/-! # Single-discriminant carriers
A degree-one bound in the ordinate alone suffices on a carrier with many genuine
conjugate-pair points. Intersecting it with its conjugate reflection forces the
degree-one bound in both coordinates, and hence a bilinear support.
-/

noncomputable section
open Finset MvPolynomial
namespace Erdos104.SingleCarrier
open StaticCarriers CarrierBridge

variable {k L : Type*} [Field k] [Field L] [Algebra k L]

private def flip : Fin 2 ≃ Fin 2 := Equiv.swap 0 1

private def starPoly (σ : k ≃+* k) (p : Plane k) := rename flip (MvPolynomial.map σ.toRingHom p)

private lemma eval_star (σ : k ≃+* k) (hσ : Function.Involutive σ) (p : Plane k) (z : k) :
    eval ![z,σ z] (starPoly σ p) = σ (eval ![z,σ z] p) := by
  rw [starPoly,eval_rename]
  change _ = σ.toRingHom (eval ![z,σ z] p)
  rw [MvPolynomial.map_eval]
  congr 1
  congr 1
  funext i; fin_cases i <;> simp [flip,hσ z]

private lemma deg_star (σ : k ≃+* k) (p : Plane k) : (starPoly σ p).totalDegree ≤ p.totalDegree := by
  rw [starPoly, rename_eq_aeval]
  have ht : (MvPolynomial.map σ.toRingHom p).totalDegree = p.totalDegree := by
    simp only [totalDegree, support_map_of_injective (f := σ.toRingHom) _ σ.injective]
  exact (aeval_affine_degree _ (fun _ => totalDegree_X _ |>.le) _).trans_eq ht

lemma dim_le_of_dvd {p q : Plane k} (hq : q ≠ 0) (h : p ∣ q) (i : Fin 2) : p.degreeOf i ≤ q.degreeOf i := by
  obtain ⟨a,rfl⟩ := h
  rw [degreeOf_mul_eq (left_ne_zero_of_mul hq) (right_ne_zero_of_mul hq)]; omega

/-- Projective reality from finitely many conjugate-pair points. -/
theorem both_degrees (p : Plane k) (hp : Irreducible p) (S : Finset k) (σ : k ≃+* k) (hσ : Function.Involutive σ)
    (hsize : p.totalDegree^2 < S.card) (hs : ∀ z∈S, eval ![z,σ z] p = 0) : p.degreeOf 0 ≤ p.degreeOf 1 := by
  let q := starPoly σ p
  have hq : q ≠ 0 := fun h => hp.ne_zero <| MvPolynomial.map_injective _ σ.injective <|
    rename_injective _ flip.injective (by simpa [q,starPoly] using h)
  have hdiv : p ∣ q := by
    by_contra hh
    have hc := PlaneBezout.card_le_product (I := ↥S) (fun u => ![u.val,σ u.val])
      (fun u v h => Subtype.ext (congrFun h 0)) p q hp.ne_zero hq (hp.isRelPrime_iff_not_dvd.mpr hh)
      (fun u => hs u u.2) (fun z => by dsimp only [q]; simp [eval_star σ hσ,hs _ z.2])
    rw [Fintype.card_coe] at hc
    nlinarith only [hc,Nat.mul_le_mul_left p.totalDegree (deg_star σ p),hsize]
  have hdeg := degreeOf_rename_of_injective (p := MvPolynomial.map σ.toRingHom p) flip.injective (1 : Fin 2)
  have heq : q.degreeOf 0 = p.degreeOf 1 := by
    simpa only [q,starPoly,flip, Equiv.swap_apply_right, degreeOf, degrees_map_of_injective (f := σ.toRingHom) _ σ.injective] using hdeg
  exact (dim_le_of_dvd hq hdiv 0).trans_eq heq

private def expnt (a b : ℕ) : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![a,b]
@[simp] private lemma expnt_left (a b : ℕ) : expnt a b 0 = a := rfl
@[simp] private lemma expnt_right (a b : ℕ) : expnt a b 1 = b := rfl
@[simp] private lemma expnt_inj {a b a' b' : ℕ} : expnt a b = expnt a' b' ↔ a=a' ∧ b=b' :=
  ⟨fun h => ⟨DFunLike.congr_fun h 0, DFunLike.congr_fun h 1⟩, fun ⟨h,h'⟩ => congrArg₂ expnt h h'⟩

/-- Explicit four-term polynomial coefficient representation, compatible with
*all* evaluations and scalar extensions. -/
theorem bilinear (p : Plane k) (h₀ : p.degreeOf 0 ≤ 1) (h₁ : p.degreeOf 1 ≤ 1) :
    p = C (coeff (expnt 0 0) p) + C (coeff (expnt 1 0) p)*X 0 + C (coeff (expnt 0 1) p)*X 1
      + C (coeff (expnt 1 1) p)*X 0*X 1 := by
  classical
  let T : Finset (Fin 2 →₀ ℕ) := {expnt 0 0,expnt 1 0,expnt 0 1,expnt 1 1}
  have sub : p.support ⊆ T := by
    intro m hm
    have a := degreeOf_le_iff.mp h₀ m hm
    have b := degreeOf_le_iff.mp h₁ m hm
    have eq : m = expnt (m 0) (m 1) := by ext i; fin_cases i <;> rfl
    rw [eq]
    simp only [T,mem_insert,mem_singleton,expnt_inj]; omega
  have he : p = ∑ m ∈ T, monomial m (coeff m p) := p.as_sum.trans <| sum_subset sub (fun i _ hi => by simp [notMem_support_iff.mp hi])
  have hm (a b : ℕ) (c : k) : (monomial (expnt a b) c : Plane k) = C c * X 0 ^a * X 1 ^b := by
    rw [monomial_eq,Finsupp.prod_fintype _ _ (by simp),Fin.prod_univ_two]
    simp only [expnt_left,expnt_right]; ring
  conv_lhs => rw [he]
  simp [T,hm]; ring

/-- The four features are indexed in the order `1,z,w,zw`. -/
def word (c : Fin 4 → k) : Plane k := C (c 0) + C (c 1)*X 0 + C (c 2)*X 1 + C (c 3)*X 0*X 1

theorem word_repr (p : Plane k) (hp : p ≠ 0) (h₀ : p.degreeOf 0 ≤ 1) (h₁ : p.degreeOf 1 ≤ 1) :
    ∃ c : Fin 4 → k, c ≠ 0 ∧ p=word c := by
  let c : Fin 4 → k := ![coeff (expnt 0 0) p,coeff (expnt 1 0) p,coeff (expnt 0 1) p,coeff (expnt 1 1) p]
  have h : p = word c := bilinear p h₀ h₁
  exact ⟨c, fun he => hp (by simpa [word,he] using h),h⟩

omit [Algebra k L] in
@[simp] theorem eval₂_word (e : k →+* L) (c : Fin 4 → k) (x : Fin 2 → L) :
    eval₂ e x (word c) = e (c 0) + e (c 1)*x 0 + e (c 2)*x 1 + e (c 3)*x 0*x 1 := by simp [word]

private lemma real_roster {I : Type*} [DecidableEq k] (W : Finset I) (a : I → Fin 2 → k) (σ : k ≃+* k)
    (ha : ∀ i ∈ W, a i 1 = σ (a i 0)) :
    ∃ S : Finset k, ∃ x : S → W, S.card=(W.image a).card ∧ ∀ z, ![z.val,σ z.val] = a (x z) := by
  classical
  let S := (W.image a).image (· 0)
  have h (y) (hy : y ∈ W.image a) : y 1=σ (y 0) := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy; exact ha i hi
  have hc : S.card = (W.image a).card := card_image_of_injOn (by
    intro a ha b hb eq; ext i; fin_cases i
    · exact eq
    · exact (h _ ha).trans ((congrArg σ eq).trans (h _ hb).symm))
  have hm (z : S) : ∃ x : W, ![z.val,σ z.val] = a x := by
    obtain ⟨y,hy,he⟩ := mem_image.mp z.2
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    refine ⟨⟨i,hi⟩,?_⟩
    ext j
    fin_cases j
    · exact he.symm
    · exact (congrArg σ he.symm).trans (ha i hi).symm
  choose x hx using hm
  exact ⟨S,x,hc,hx⟩

/-- The entire finite single-square branch after degree-one unary rows have
been obtained. Both actual roles on the same support on a dense true subarray. -/
theorem single_square {I B : Type*} [DecidableEq k] [DecidableEq B]
    (E : Finset I) (a : I → Fin 2 → k) (b : I → B) (z : B → Fin 2 → L) {D : ℕ}
    (σ : k ≃+* k) (hσ : Function.Involutive σ) (har : ∀ i∈E, a i 1=σ (a i 0))
    (u : B → Entry k D) (hw : ∀ t, (u t).val.degreeOf 1 ≤ 1)
    {n J κ r : ℕ} (hJ : 0<J) (hκ : 0<κ) (hr : r=2*J*κ) (hbig : 4*r^2*D^2 < n)
    (ha : (E.image a).card ≤ n) (hb : (E.image b).card ≤ n) (hd : n^2 ≤ J*E.card)
    (hu : ∀ e∈E, eval (a e) (u (b e)).val=0 ∧ eval₂ (algebraMap k L) (z (b e)) (u (b e)).val=0)
    (hab : ∀ x y, (E.filter (fun i => a i=x ∧ b i=y)).card ≤ κ) :
    ∃ W ⊆ E, n^2 ≤ 8*J*r*W.card ∧ ∃ c : Fin 4 → k, c ≠ 0 ∧ ∀ e∈W,
      eval (a e) (word c) = 0 ∧ eval₂ (algebraMap k L) (z (b e)) (word c) = 0 := by
  obtain ⟨p,W,hWE,hW,hA,hB,_,hh⟩ := extract E a b b u u hJ hκ hr hbig ha hb hb hd
    (fun e he => ⟨(hu e he).1,(hu e he).1⟩) hab hab
  obtain ⟨S,x,hS,hx⟩ := real_roster W a σ (fun e he => har e (hWE he))
  obtain ⟨i,hi⟩ := card_pos.mp (Nat.zero_lt_of_lt hB)
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  have hy := (dim_le_of_dvd (u (b j)).2.1.ne_zero (hh j hj).2.1.dvd' 1).trans (hw _)
  have hsz : p.val.totalDegree^2 < S.card := hS ▸ (Nat.pow_le_pow_left p.2.2 _).trans_lt hA
  have hxy := both_degrees p.val p.2.1 S σ hσ hsz (fun t ht => by
    rw [hx ⟨t,ht⟩]; exact (hh _ (x ⟨t,ht⟩).2).1)
  obtain ⟨c,hc,hp⟩ := word_repr p.val p.2.1.ne_zero (hxy.trans hy) hy
  refine ⟨W,hWE,hW,c,hc,fun e he => ?_⟩
  rw [← hp]
  have hL := (hh e he).2.1.map (eval₂Hom (algebraMap k L) (z (b e)))
  exact ⟨(hh e he).1, zero_dvd_iff.mp ((hu e (hWE he)).2 ▸ hL.dvd)⟩

end Erdos104.SingleCarrier
