import FormalConjecturesUtil

/-! The four homogeneous branches of a folded unit-circle correspondence.
The double-incidence relation is unchanged under swapping its two moving
sites. This inverse finiteness will prevent a nonzero bivariate test
polynomial from vanishing identically on any of the four branches. -/

namespace Erdos104.FoldGeometry
noncomputable section
abbrev V (K : Type*) := Fin 2 → K

section Formulas
variable {K : Type*} [CommRing K]

def D (a b : V K) := (b 0-a 0)^2 + (b 1-a 1)^2

def Inc (a b : V K) := D a b = 1

theorem D_comm (a b : V K) : D a b = D b a := by unfold D; ring

theorem Inc.symm {a b : V K} (h : Inc a b) : Inc b a := (D_comm b a).trans h

def rad (a b : V K) := D a b * (4-D a b)

def turn (a b : V K) : V K := ![-(b 1-a 1), b 0-a 0]

def oriented (a b q : V K) := 2*((b 0-a 0)*(q 1-a 1) - (b 1-a 1)*(q 0-a 0))

def num (a b : V K) (r : K) (i : Fin 2) := D a b * (a i+b i) + r * turn a b i

theorem dot_eq (a b q : V K) (ha : Inc a q) (hb : Inc b q) :
    2*((b 0-a 0)*(q 0-a 0) + (b 1-a 1)*(q 1-a 1)) = D a b := by
  unfold Inc D at *; linear_combination ha-hb

theorem oriented_sq (a b q : V K) (ha : Inc a q) (hb : Inc b q) : (oriented a b q)^2 = rad a b := by
  have H := dot_eq _ _ _ ha hb
  have hs := congrArg (fun x : K => x^2) H
  unfold rad oriented
  dsimp [Inc,D] at *
  linear_combination 4*((b 0-a 0)^2 + (b 1-a 1)^2)*ha - hs

theorem oriented_num (a b q : V K) (ha : Inc a q) (hb : Inc b q) (i : Fin 2) :
    num a b (oriented a b q) i = 2*D a b*q i := by
  have hl := dot_eq _ _ _ ha hb
  have hi : i=0 ∨ i=1 := by fin_cases i <;> decide
  rcases hi with rfl|rfl <;> simp [num,oriented,turn,D] at hl ⊢
  · linear_combination -(b 0-a 0)*hl
  · linear_combination -(b 1-a 1)*hl

/-- Pull back a marked triple with owner `a`, ghost `g` and opposite sites
`b,c`. The common centers satisfy `c=q+s-b`, symmetrically `b=q+s-c`. -/
structure Fold (a g b c : V K) : Prop where
  exists_data : ∃ q s : V K, Inc a q ∧ Inc b q ∧ Inc g s ∧ Inc b s ∧ c = q+s-b

theorem reflected_hits (b q s : V K) (h : Inc b s) : Inc (q+s-b) q := by
  dsimp [Inc,D] at h ⊢; linear_combination h

theorem Fold.swap {a g b c : V K} (H : Fold a g b c) : Fold a g c b := by
  rcases H.exists_data with ⟨q,s,hq,hqb,hs,hsb,rfl⟩
  refine ⟨q,s,hq,reflected_hits b q s hsb,hs,?_,by abel⟩
  simpa [add_comm q s] using reflected_hits b s q hqb

def den (a g b : V K) := 2*D a b*D g b

def numerator (a g b : V K) (r t : K) (i : Fin 2) :=
  (a i+g i)*D a b*D g b + r*D g b*turn a b i + t*D a b*turn g b i

/-- Existence, without any root extraction, of two signed parameters with
the correct square and correct homogeneous output. -/
theorem Fold.parameters {a g b c : V K} (H : Fold a g b c) :
    ∃ r t : K, r^2 = rad a b ∧ t^2 = rad g b ∧ ∀ i, den a g b * c i = numerator a g b r t i := by
  rcases H.exists_data with ⟨q,s,hq,hqb,hs,hsb,rfl⟩
  refine ⟨_,_,oriented_sq _ _ _ hq hqb, oriented_sq _ _ _ hs hsb,?_⟩
  intro i
  have h1 := oriented_num _ _ _ hq hqb i
  have h2 := oriented_num _ _ _ hs hsb i
  dsimp [den,numerator,num] at h1 h2 ⊢
  linear_combination -D g b * h1 - D a b * h2

end Formulas

section Field
variable {K : Type*} [Field K] [CharZero K]

def center (a b : V K) (r : K) (i : Fin 2) := num a b r i / (2*D a b)

theorem center_hits {a b : V K} {r : K} (hd : D a b ≠ 0) (hr : r^2 = rad a b) :
    Inc a (center a b r) ∧ Inc b (center a b r) := by
  let H := 2*D a b
  have hH : H ≠ 0 := mul_ne_zero (by norm_num) hd
  have hmul (i) : center a b r i * H = num a b r i := div_mul_cancel₀ _ hH
  have aux (p : V K) : (num a b r 0 - p 0*H)^2 + (num a b r 1 - p 1*H)^2 = H^2 → Inc p (center a b r) := by
    intro he
    apply mul_right_cancel₀ (pow_ne_zero 2 hH)
    calc D p (center a b r) * H^2 =
            (center a b r 0*H - p 0*H)^2 + (center a b r 1*H-p 1*H)^2 := by unfold D; ring
         _ = _ := by rw [hmul,hmul,he,one_mul]
  constructor <;> apply aux <;> simp only [num,turn,H,Matrix.cons_val_zero,Matrix.cons_val_one,
    D] <;> dsimp [rad,D] at hr <;>
    linear_combination ((b 0-a 0)^2 + (b 1-a 1)^2)*hr

/-- Each branch with the prescribed squares genuinely yields a folded pair. -/
theorem branch_fold {a g b : V K} {r t : K} (ha : D a b ≠ 0) (hg : D g b ≠ 0)
    (hr : r^2 = rad a b) (ht : t^2 = rad g b) :
    let c := fun i => numerator a g b r t i / den a g b
    Fold a g b c := by
  obtain ⟨hqa,hqb⟩ := center_hits ha hr
  obtain ⟨hsg,hsb⟩ := center_hits hg ht
  refine ⟨center a b r,center g b t,hqa,hqb,hsg,hsb,?_⟩
  funext i
  dsimp [numerator,den,center,num]
  field_simp [ha,hg]
  ring

/-- A circle has no two different points at isotropic separation, even after
extending scalars to an algebraically closed field. -/
theorem eq_of_isotropic {a b q : V K} (ha : Inc a q) (hb : Inc b q) (h0 : D a b = 0) : a = b := by
  have hd := dot_eq a b q ha hb
  rw [h0] at hd
  have harea := oriented_sq a b q ha hb
  rw [rad,h0,zero_mul,sq_eq_zero_iff,oriented,mul_eq_zero] at harea
  replace harea := harea.resolve_left (by norm_num)
  have hnorm : (q 0-a 0)^2 + (q 1-a 1)^2 = 1 := ha
  funext i
  have hi : i=0 ∨ i=1 := by fin_cases i <;> decide
  rcases hi with rfl|rfl
  · linear_combination -(q 0-a 0)/2*hd - (q 1-a 1)*harea + (b 0-a 0)*hnorm
  · linear_combination -(q 1-a 1)/2*hd + (q 0-a 0)*harea + (b 1-a 1)*hnorm

end Field

section Exchange
variable {K L I : Type*} [Field K] [Field L] [Algebra K L]
open Set

/-- A finite tuple replacing an independent tuple of the same length cannot
be algebraically dependent if all the original entries are algebraic over it. -/
theorem indep_of_alg_recovery [Finite I] {b c : I → L} (hb : AlgebraicIndependent K b)
    (h : ∀ i, IsAlgebraic (IntermediateField.adjoin K (range c)) (b i)) : AlgebraicIndependent K c := by
  let M := AlgebraicIndependent.matroid K L
  have hsub : range b ⊆ M.closure (range c) := by
    change range b ⊆ (AlgebraicIndependent.matroid K L).closure _
    rw [AlgebraicIndependent.matroid_closure_eq]
    rintro _ ⟨i,rfl⟩
    exact IntermediateField.isAlgebraic_adjoin_iff.mp (h i)
  have hi : M.Indep (range b) := hb.to_subtype_range
  have lower := hb.injective.encard_range.trans ((hi.eRk_eq_encard.symm.le).trans (M.eRk_mono hsub))
  rw [M.eRk_closure_eq] at lower
  have up : (range c).encard ≤ ENat.card I := by simpa using encard_image_le c (univ : Set I)
  have ci : M.Indep (range c) := Matroid.indep_iff_eRk_eq_encard_of_finite (finite_range _ ) |>.2
    ((M.eRk_le_encard _).antisymm (up.trans lower))
  have hc : Function.Injective c := by
    rw [← injOn_univ]
    apply finite_univ.injOn_of_encard_image_eq
    rw [image_univ,encard_univ]
    exact up.antisymm (lower.trans (M.eRk_le_encard _))
  exact AlgebraicIndependent.of_subtype_range hc ci

def vm (f : K →+* L) (a : V K) (i : Fin 2) := f (a i)

omit [Algebra K L] in
@[simp] theorem map_D (f : K →+* L) (a b : V K) : f (D a b) = D (vm f a) (vm f b) := by
  simp only [D,vm,map_add,map_sub,map_pow]

omit [Algebra K L] in
@[simp] theorem map_rad (f : K →+* L) (a b : V K) : f (rad a b) = rad (vm f a) (vm f b) := by
  simp only [rad,map_mul,map_sub,map_ofNat,map_D]

omit [Algebra K L] in
theorem map_turn (f : K →+* L) (a b : V K) (i : Fin 2) : f (turn a b i) = turn (vm f a) (vm f b) i := by
  have hi : i=0 ∨ i=1 := by fin_cases i <;> decide
  rcases hi with rfl|rfl <;> simp only [turn,vm,Matrix.cons_val_zero,Matrix.cons_val_one,map_neg,map_sub]

/-- No algebraically independent pair lies on a circle defined over the
base (including a zero-radius isotropic circle after base extension). -/
theorem dist_ne_base {b : V L} (hb : AlgebraicIndependent K b) (a : V K) (j : K) :
    D (vm (algebraMap K L) a) b ≠ algebraMap K L j := by
  intro H
  let P : MvPolynomial (Fin 2) K := D (fun i => MvPolynomial.C (a i)) MvPolynomial.X - MvPolynomial.C j
  have hv : MvPolynomial.aeval b P = 0 := by
    simpa only [P,D,vm,map_sub,map_add,map_pow,MvPolynomial.aeval_X,MvPolynomial.aeval_C]
      using sub_eq_zero.mpr H
  have hp := algebraicIndependent_iff.mp hb P hv
  have h0 := congrArg (MvPolynomial.eval a) hp
  have h1 := congrArg (MvPolynomial.eval (![a 0+1,a 1] : V K)) hp
  simp [P,D] at h0 h1
  simp [h0] at h1

variable [CharZero L]

/-- Each coordinate of a finite two-circle hit is algebraic over the field
of the two sites: the single radical parameter satisfies a monic quadratic. -/
theorem center_mem {a b : V K} (hd : D a b ≠ 0) {q : V L}
    (ha : Inc (vm (algebraMap K L) a) q) (hb : Inc (vm (algebraMap K L) b) q) (i : Fin 2) :
    q i ∈ algebraicClosure K L := by
  let f := algebraMap K L
  let u := oriented (vm f a) (vm f b) q
  have hu : u^2 = f (rad a b) := (oriented_sq _ _ _ ha hb).trans (map_rad f a b).symm
  have hu' : u ∈ algebraicClosure K L := mem_algebraicClosure_iff.mpr <|
    IsAlgebraic.of_pow (by decide : 0 < 2) (hu ▸ isAlgebraic_algebraMap _)
  have h := oriented_num _ _ _ ha hb i
  change D (vm f a) (vm f b) * (f (a i)+f (b i)) + u * turn (vm f a) (vm f b) i = _ at h
  rw [← map_D, ← map_turn] at h
  let F := algebraicClosure K L
  have eqm (x : K) : f x ∈ F := F.algebraMap_mem _
  have hd' : 2*f (D a b) ≠ 0 := mul_ne_zero (by norm_num) (by simpa only [map_zero] using f.injective.ne hd)
  rw [show q i = (f (D a b) * (f (a i) + f (b i)) + u * f (turn a b i)) / (2*f (D a b)) from (eq_div_iff hd').mpr (by linear_combination -h)]
  exact F.div_mem (F.add_mem (F.mul_mem (eqm _) (F.add_mem (eqm _) (eqm _)))
    (F.mul_mem hu' (eqm _))) (F.mul_mem (show (2:L) ∈ F by simpa only [map_ofNat] using eqm 2) (eqm _))

omit [CharZero L] in
theorem generic_not_hit {q b : V L} (hb : AlgebraicIndependent K b)
    (hq : ∀ i, q i ∈ algebraicClosure K L) : ¬ Inc b q := by
  let F := algebraicClosure K L
  let Q : V F := fun i => ⟨q i, hq i⟩
  have hi : AlgebraicIndependent F b := (Algebra.IsAlgebraic.algebraicIndependent_iff K F).mp hb
  intro h
  apply dist_ne_base hi Q 1
  rw [map_one]
  exact h.symm

/-- Work over any intermediate coefficient field containing the two sites. -/
theorem center_mem_in (M : IntermediateField K L) {a c q : V L} (hm : ∀ i, a i ∈ M)
    (hn : ∀ i, c i ∈ M) (hd : D a c ≠ 0) (ha : Inc a q) (hc : Inc c q) (i : Fin 2) :
    q i ∈ algebraicClosure M L := by
  let A : V M := fun j => ⟨a j, hm j⟩
  let C : V M := fun j => ⟨c j, hn j⟩
  have h0 : D A C ≠ 0 := by
    intro e
    apply hd
    exact (map_D (algebraMap M L) A C).symm.trans ((congrArg (algebraMap M L) e).trans (map_zero _))
  exact center_mem h0 ha hc i

/-- Every generic folded output is itself a generic plane point. There is no
assumption on irreducibility, separateness or nondegeneracy of radical signs. -/
theorem Fold.independent {a g : V K} {b c : V L} (H : Fold (vm (algebraMap K L) a)
    (vm (algebraMap K L) g) b c) (hag : D a g ≠ 0) (hb : AlgebraicIndependent K b) :
    AlgebraicIndependent K c := by
  let f := algebraMap K L
  obtain ⟨q,s,haq,hcq,hgs,hcs,eb⟩ := H.swap.exists_data
  have hbq : Inc b q := eb ▸ reflected_hits c q s hcs
  have hbs : Inc b s := by rw [eb, add_comm q s]; exact reflected_hits c s q hcq
  have hda : D (vm f a) c ≠ 0 := by
    intro h
    have e := eq_of_isotropic haq hcq h
    exact generic_not_hit hb (center_mem hag (e ▸ hcs) hgs) hbs
  have hdg : D (vm f g) c ≠ 0 := by
    intro h
    have e := eq_of_isotropic hgs hcs h
    exact generic_not_hit hb (center_mem hag haq (e ▸ hcq)) hbq
  let M := IntermediateField.adjoin K (range c)
  let F := algebraicClosure M L
  have hm (i) : c i ∈ M := IntermediateField.subset_adjoin K _ (mem_range_self _)
  have am (v : V K) (i) : vm f v i ∈ M := M.algebraMap_mem _
  have hc (i) : c i ∈ F := F.algebraMap_mem (⟨c i, hm i⟩ : M)
  apply indep_of_alg_recovery hb
  intro i
  rw [← mem_algebraicClosure_iff, eb]
  exact F.sub_mem (F.add_mem (center_mem_in M (am a) hm hda haq hcq i)
    (center_mem_in M (am g) hm hdg hgs hcs i)) (hc i)

/-- Every radical branch carries a generic input to a generic output. -/
theorem branch_independent {a g : V K} {b : V L} (hag : D a g ≠ 0)
    (hb : AlgebraicIndependent K b) {r t : L}
    (hr : r^2 = rad (vm (algebraMap K L) a) b) (ht : t^2 = rad (vm (algebraMap K L) g) b) :
    let A := vm (algebraMap K L) a
    let G := vm (algebraMap K L) g
    AlgebraicIndependent K (fun i => numerator A G b r t i / den A G b) := by
  apply Fold.independent _ hag hb
  apply branch_fold _ _ hr ht
  · simpa only [map_zero] using dist_ne_base hb a 0
  · simpa only [map_zero] using dist_ne_base hb g 0

/-- Any nonzero partition test stays nonzero, with no choice restrictions on the roots. -/
theorem branch_aeval_ne_zero {a g : V K} {b : V L} (hag : D a g ≠ 0)
    (hb : AlgebraicIndependent K b) {r t : L}
    (hr : r^2 = rad (vm (algebraMap K L) a) b) (ht : t^2 = rad (vm (algebraMap K L) g) b)
    (p : MvPolynomial (Fin 2) K) (hp : p ≠ 0) :
    let A := vm (algebraMap K L) a
    let G := vm (algebraMap K L) g
    MvPolynomial.aeval (fun i => numerator A G b r t i / den A G b) p ≠ 0 :=
  fun he => hp (algebraicIndependent_iff.mp (branch_independent hag hb hr ht) p he)

end Exchange

section Real

theorem D_pos {a b : V ℝ} (h : a ≠ b) : 0 < D a b := by
  apply lt_of_le_of_ne (by unfold D; positivity)
  intro he
  apply h
  have hz : (b 0 - a 0)^2 + (b 1-a 1)^2 = 0 := he.symm
  have e0 : b 0 = a 0 := sub_eq_zero.mp <| sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (b 1-a 1)])
  have e1 : b 1 = a 1 := sub_eq_zero.mp <| sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (b 0-a 0)])
  funext i
  rcases (show i=0 ∨ i=1 by fin_cases i <;> decide) with rfl|rfl
  · exact e0.symm
  · exact e1.symm


def signedRoot (s : Bool) (u : ℝ) := if s then Real.sqrt u else - Real.sqrt u

theorem signedRoot_exists {u r : ℝ} (h : r^2 = u) : ∃ s : Bool, r = signedRoot s u := by
  have hu : 0 ≤ u := h ▸ sq_nonneg r
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (h.trans (Real.sq_sqrt hu).symm) with e|e
  · exact ⟨true,e⟩
  · exact ⟨false,e⟩

/-- In the ordinary real plane the formula includes tangent cases (zero radicals). -/
theorem Fold.real_branches {a g b c : V ℝ} (H : Fold a g b c) :
    0 ≤ rad a b ∧ 0 ≤ rad g b ∧ ∃ s t : Bool,
      ∀ i, den a g b * c i = numerator a g b (signedRoot s (rad a b))
        (signedRoot t (rad g b)) i := by
  obtain ⟨r,t,hr,ht,e⟩ := H.parameters
  obtain ⟨σ,hs⟩ := signedRoot_exists hr
  obtain ⟨τ,hv⟩ := signedRoot_exists ht
  exact ⟨hr ▸ sq_nonneg r, ht ▸ sq_nonneg t, σ,τ,hs ▸ hv ▸ e⟩

end Real
end
end Erdos104.FoldGeometry
