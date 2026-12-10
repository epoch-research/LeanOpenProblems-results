import Submission.CurvePlace9
import Submission.HeightFrame9

/-! FFProjection9. -/

namespace Erdos101.CurvePlace9
noncomputable section
open TauCeti TauCeti.AlgebraicGeometry Erdos101.HeightContact9 Finset Matrix Real
open scoped Matrix WithZero
variable {k F : Type*} [Field k] [Field F] [Algebra k F]

lemma val_le_abv_iff (p : Place k F) (x y : F) : p.valuation x ≤ p.valuation y ↔ abv p x ≤ abv p y := by
  by_cases hx : x=0
  · simp [hx,(abv p).nonneg]
  by_cases hy : y=0
  · simp [hy,not_le_of_gt ((abv p).pos hx),p.valuation.ne_zero_iff.mpr hx]
  have hh := Real.log_le_log_iff ((abv p).pos hx) ((abv p).pos hy)
  rw [←hh,log_abv,log_abv,p.valuation_eq_exp_neg_ord hx,p.valuation_eq_exp_neg_ord hy,
    WithZero.exp_le_exp,neg_le_neg_iff,neg_le_neg_iff,Int.cast_le]

section Ht
variable {I : Type*} [Fintype I] [Nonempty I]
def vht (p : Place k F) (x : I → F) : ℤᵐ⁰ := univ.sup' univ_nonempty (p.valuation ∘ x)

lemma vht_eq_pivot (p : Place k F) (x : I → F) : vht p x = p.valuation (x (pivot p x)) := by
  apply le_antisymm (sup'_le univ_nonempty _ fun i _ => ?_) (le_sup' _ (mem_univ _))
  exact (val_le_abv_iff p _ _).mpr ((coord_le _ _ i).trans_eq (pivot_attains p x).symm)

lemma log_vht (p : Place k F) (x : I → F) : (vht p x).log = -ordBox p x := by
  rw [vht_eq_pivot,ordBox,p.ord_def]; simp

lemma real_log_vht (p : Place k F) (x : I → F) : ((vht p x).log : ℝ) = log (box (abv p) x) := by
  rw [log_vht,log_box,Int.cast_neg]

lemma height_eq_finsum (hF : IsFunctionField k F) (x : I → F) :
    height hF x = ∑ᶠ p : Place k F, (vht p x).log * (p.degree : ℤ) := by
  let D := content hF x
  have H : Function.support (fun p : Place k F => (vht p x).log * ↑p.degree) ⊆ (D.support : Set (Place k F)) := by
    intro p hp
    apply WeilDivisor.mem_support_iff.mpr
    intro hg; apply hp
    change ordBox p x=0 at hg
    simp [log_vht,hg]
  rw [finsum_eq_sum_of_support_subset _ H,height,Divisor.degree_eq_sum_support]
  simp only [log_vht,neg_mul,sum_neg_distrib]
  rfl

lemma vht_ne_zero (p : Place k F) {x : I → F} (hx : x ≠ 0) : vht p x ≠ 0 := by
  rw [vht_eq_pivot]; exact p.valuation.ne_zero_iff.mpr (pivot_nonzero p hx)

def vop (p : Place k F) (M : Matrix I I F) : ℤᵐ⁰ := vht p fun ij : I×I => M ij.1 ij.2

lemma real_log_vop (p : Place k F) (M : Matrix I I F) : ((vop p M).log : ℝ) = log (matBox (abv p) M) :=
  real_log_vht p _

lemma frame_depth_le [DecidableEq I] (p : Place k F) {U V : Matrix I I F} (hVU : V*U = 1)
    (x y : I → F) (hw : wedge x y ≠ 0) :
    depth p (U *ᵥ x) (U *ᵥ y) ≤ depth p x y + 2 * (vop p U * vop p V).log := by
  have H := contact_frame_le (abv p) (nonarch p) hVU hw
  have hu : (fun ij : I × I => U ij.1 ij.2) ≠ 0 := by
    intro h; have h' : U = 0 := by ext i j; exact congrFun h (i,j)
    simp [h'] at hVU
  have hv : (fun ij : I × I => V ij.1 ij.2) ≠ 0 := by
    intro h; have h' : V = 0 := by ext i j; exact congrFun h (i,j)
    simp [h'] at hVU
  have Hu : vop p U ≠ 0 := vht_ne_zero p hu
  have Hv : vop p V ≠ 0 := vht_ne_zero p hv
  rw [WithZero.log_mul Hu Hv]
  simp only [contact_eq_depth, ←real_log_vop] at H
  exact_mod_cast H
end Ht

section Affine
lemma ordBox_comp {I J : Type*} [Finite I] [Nonempty I] [Finite J] [Nonempty J]
    (p : Place k F) (x : I → F) (e : J ≃ I) : ordBox p (x ∘ e) = ordBox p x := by
  have he : box (abv p) (x ∘ e) = box (abv p) x := e.iSup_comp (g := fun i => abv p (x i))
  have h := congrArg Real.log he
  simpa only [log_box,neg_inj,Int.cast_inj] using h

lemma depth_comp {I J : Type*} [Finite I] [Nonempty I] [Finite J] [Nonempty J]
    (p : Place k F) (x y : I → F) (e : J ≃ I) : depth p (x ∘ e) (y ∘ e) = depth p x y := by
  simp only [depth,ordBox_comp]
  rw [show wedge (x ∘ e) (y ∘ e) = (wedge x y) ∘ Equiv.prodCongr e e from rfl,ordBox_comp]

lemma ordBox_scaling {I : Type*} [Finite I] [Nonempty I] (p : Place k F) (x : I → F) (c : F)
    (hc : c ≠ 0) (hx : x ≠ 0) : ordBox p (c • x) = p.ord c + ordBox p x := by
  have e := log_box_scale (abv p) hx hc
  simp only [log_box,log_abv] at e
  exact_mod_cast (by linarith : (ordBox p (c • x) : ℝ) = p.ord c + ordBox p x)

private lemma wedge_scal {I : Type*} (x y : I → F) (c d : F) :
    wedge (c • x) (d • y) = (c*d) • wedge x y := by
  ext i; simp only [wedge,Pi.smul_apply,smul_eq_mul]; ring

lemma depth_scaling {I : Type*} [Finite I] [Nonempty I] (p : Place k F) (x y : I → F) (c d : F)
    (hc : c ≠ 0) (hd : d ≠ 0) (hw : wedge x y ≠ 0) : depth p (c • x) (d • y) = depth p x y := by
  have hu : x ≠ 0 := fun h => hw (by ext; simp [h,wedge]); have hv : y ≠ 0 := fun h => hw (by ext; simp [h,wedge])
  rw [depth,wedge_scal,ordBox_scaling p _ _ (mul_ne_zero hc hd) hw,ordBox_scaling p _ _ hc hu,
    ordBox_scaling p _ _ hd hv,p.ord_mul hc hd,depth]
  ring

def affine (q : Fin 3 → F) : Fin 3 → F := ![q 1/q 0, q 2/q 0, 1]

private lemma affine_eq (q : Fin 3 → F) (hq : q 0 ≠ 0) :
    affine q = ((q 0)⁻¹ • q) ∘ Equiv.addRight (1 : Fin 3) := by
  funext i; fin_cases i <;> simp [affine,Equiv.addRight,Fin.reduceAdd,div_eq_inv_mul,hq]

lemma affine_depth (p : Place k F) (q a : Fin 3 → F) (hq : q 0 ≠ 0) (ha : a 0 ≠ 0) (hw : wedge q a ≠ 0) :
    depth p (affine q) (affine a) = depth p q a := by
  rw [affine_eq _ hq,affine_eq _ ha,depth_comp,depth_scaling p _ _ _ _ (inv_ne_zero hq) (inv_ne_zero ha) hw]

def budget (hF : IsFunctionField k F) (q : Fin 3 → F) : Divisor k F := -content hF (affine q)

lemma coeff_budget (hF : IsFunctionField k F) (q : Fin 3 → F) (p : Place k F) : (budget hF q).coeff p = -ordBox p (affine q) := rfl

lemma degree_budget (hF : IsFunctionField k F) (q : Fin 3 → F) (hq : q 0 ≠ 0) : Divisor.degree (budget hF q) = height hF q := by
  let c := (Units.mk0 (q 0) hq)⁻¹
  have h : content hF (affine q) = content hF ((c:F) • q) := by
    ext p; change ordBox p _ = ordBox p _; rw [affine_eq _ hq,ordBox_comp]; rfl
  rw [budget,Divisor.degree_neg,h,←height]
  exact height_scaling hF _ _ (fun e => hq (congrFun e 0))

lemma budget_nonneg (hF : IsFunctionField k F) (q : Fin 3 → F) : 0 ≤ budget hF q := by
  have e : affine q 2 = 1 := rfl
  have hu : Units.mk0 (affine q 2) (e ▸ one_ne_zero) = 1 := by ext; rfl
  have h := content_le_principal hF (affine q) 2 (e ▸ one_ne_zero)
  rw [hu,Divisor.principal_one] at h; exact neg_nonneg.mpr h

lemma budget_pivot (hF : IsFunctionField k F) (q : Fin 3 → F) (p : Place k F) :
    ∃ i, p.valuation (affine q i) = WithZero.exp ((budget hF q).coeff p) := by
  refine ⟨pivot p (affine q),p.valuation_eq_exp_neg_ord (pivot_nonzero p ?_)⟩
  intro hz; have : (1:F)=0 := congrFun hz 2; exact one_ne_zero this

lemma budget_coord (hF : IsFunctionField k F) (q : Fin 3 → F) (i : Fin 3) :
    affine q i ∈ riemannRochSpace (budget hF q) := coord_mem_rr hF (affine q) i

lemma minor_bound (hF : IsFunctionField k F) (p : Place k F) (q a : Fin 3 → F) (z : ℕ)
    (h : (z : ℤ) ≤ depth p (affine q) (affine a)) (i j : Fin 3) :
    p.valuation (wedge (affine q) (affine a) (i,j)) ≤
      WithZero.exp ((budget hF q).coeff p + (budget hF a).coeff p - (z : ℤ)) := by
  by_cases he : wedge (affine q) (affine a) (i,j) = 0
  · simp [he]
  · rw [p.valuation_eq_exp_neg_ord he,WithZero.exp_le_exp,coeff_budget,coeff_budget]
    have hh := ordBox_le p (wedge (affine q) (affine a)) (i,j) he
    unfold depth at h; omega
end Affine
section Sieve
variable {d : ℕ} [Nonempty (Fin d)] {A k₀ : Type*} [Finite A] [DecidableEq A]
    [Field k₀] [Infinite k₀] [Algebra k₀ k] [Algebra k₀ F] [IsScalarTower k₀ k F]

def frameCost (x : A → Fin d → F) (U : Place k F → Matrix (Fin d) (Fin d) F)
    (q : A) (p : Place k F) (a : A) : ℕ := if a = q then 0 else (depth p (U p *ᵥ x q) (U p *ᵥ x a)).toNat

def frameErr (U V : Place k F → Matrix (Fin d) (Fin d) F) (p : Place k F) : ℕ :=
  (2 * (vop p (U p) * vop p (V p)).log).toNat

lemma affine_rank {A : Type*} (Q : A → Fin 3 → F) (h0 : ∀ a, Q a 0 ≠ 0) :
    LinearIndependent F (affine ∘ Q) ↔ LinearIndependent F Q := by
  let c (a : A) := (Units.mk0 (Q a 0) (h0 a))⁻¹
  let T := LinearEquiv.piCongrLeft' F (fun _ : Fin 3 => F) (Equiv.addRight (1:Fin 3)).symm
  have ee : affine ∘ Q = (T : (Fin 3 → F) →ₗ[F] (Fin 3 → F)) ∘ (c • Q) := by
    funext a; exact affine_eq _ (h0 a)
  rw [ee,←LinearIndependent.units_smul_iff Q c]
  exact ⟨LinearIndependent.of_comp _,fun h => h.map' _ T.ker⟩

theorem sieve_catalog (hF : IsFunctionField k F) (x : A → Fin d → F) (hx : ∀ a, x a ≠ 0)
    (hpairs : ∀ a b, a ≠ b → wedge (x a) (x b) ≠ 0)
    (U V : Place k F → Matrix (Fin d) (Fin d) F) (hVU : ∀ p, V p * U p = 1) :
    ∃ w : Fin 3 → k₀, let Q := Projection9.proj w ∘ x
      (∀ a, Q a 0 ≠ 0) ∧ Function.Injective (fun a => (Q a 1/Q a 0, Q a 2/Q a 0)) ∧
      (∀ j : Fin 3 → A, LinearIndependent F (affine ∘ (Q ∘ j)) ↔ LinearIndependent F (x ∘ j)) ∧
      (∀ a, 0 ≤ budget hF (Q a) ∧ Divisor.degree (budget hF (Q a)) = height hF (x a) ∧
        (∀ i, affine (Q a) i ∈ riemannRochSpace (budget hF (Q a))) ∧
        ∀ p, ∃ i, p.valuation (affine (Q a) i) = WithZero.exp ((budget hF (Q a)).coeff p)) ∧
      ∀ q (p : Place k F) a i j, p.valuation (wedge (affine (Q q)) (affine (Q a)) (i,j)) ≤
        WithZero.exp ((budget hF (Q q)).coeff p + (budget hF (Q a)).coeff p -
          ((frameCost x U q p a - frameErr U V p : ℕ) : ℤ)) := by
  obtain ⟨w,h0,hD,h2,h3,hcontact,_⟩ := plane_catalog (k₀:=k₀) hF x hx
  let Q := Projection9.proj w ∘ x
  refine ⟨w,h0,?_,?_,?_,?_⟩
  · intro a b e
    by_contra h
    have hw := (h2 a b).mpr (hpairs a b h)
    have e1 : Q a 1 / Q a 0 = Q b 1 / Q b 0 := congrArg Prod.fst e
    have e2 : Q a 2 / Q a 0 = Q b 2 / Q b 0 := congrArg Prod.snd e
    have ha : affine (Q a) = affine (Q b) := by simp only [affine,e1,e2]
    have hI : LinearIndependent F (affine ∘ (Q ∘ ![a,b])) := (affine_rank _ (fun j => h0 (![a,b] j))).mpr
      ((Projection9.independent_pair_iff_wedge (Q ∘ ![a,b])).mpr hw)
    exact (hI.injective.ne (by decide : (0:Fin 2) ≠ 1)) ha
  · intro j
    exact (affine_rank (Q ∘ j) (fun a => h0 (j a))).trans (h3 j)
  · intro a
    refine ⟨budget_nonneg _ _,(degree_budget _ _ (h0 a)).trans ?_,budget_coord _ _,budget_pivot _ _⟩
    exact congrArg (fun D => -Divisor.degree D) (hD a)
  · intro q p a i j
    by_cases h : a = q
    · subst a; simp [wedge,mul_comm]
    · have hw := hpairs q a (Ne.symm h)
      have hw' := (h2 q a).mpr hw
      have hn := depth_nonneg p hw
      have e := hcontact p q a hw
      rw [contact_eq_depth,contact_eq_depth,Int.cast_le] at e
      change depth p (x q) (x a) ≤ depth p (Projection9.proj w (x q)) (Projection9.proj w (x a)) at e
      have he := frame_depth_le p (hVU p) _ _ hw
      apply minor_bound
      simp only [Function.comp_apply]
      rw [affine_depth p _ _ (h0 q) (h0 a) hw']
      simp only [frameCost,if_neg h,frameErr]
      omega

lemma param_budget (hF : IsFunctionField k F) (t : F) :
    ∃ D : Divisor k F, 0 ≤ D ∧ (∀ i, (![t,1] : Fin 2 → F) i ∈ riemannRochSpace D) := by
  let z : Fin 2 → F := ![t,1]
  have hu : Units.mk0 (z 1) (show z 1 ≠ 0 by simp [z]) = 1 := by ext; rfl
  have h := content_le_principal hF z 1 (show z 1 ≠ 0 by simp [z])
  rw [hu,Divisor.principal_one] at h
  exact ⟨-content hF z,neg_nonneg.mpr h,coord_mem_rr hF z⟩
end Sieve
section Light
variable {I : Type*} [Fintype I] [Nonempty I] [Nontrivial I] [DecidableEq I]

omit [Nontrivial I] [DecidableEq I] in
lemma vht_eq_exp (p : Place k F) (x : I → F) (hx : x ≠ 0) : vht p x = WithZero.exp (-ordBox p x) := by
  rw [vht_eq_pivot]; exact p.valuation_eq_exp_neg_ord (pivot_nonzero p hx)

theorem ball_in_hyper (p : Place k F) (q : I → F) (hq : q ≠ 0) :
    ∃ r : I → F, r ≠ 0 ∧ ∀ x : I → F, x ≠ 0 → 0 < depth p q x →
      p.valuation (r ⬝ᵥ x) < vht p r * vht p x := by
  let j := pivot p q
  obtain ⟨i,hij⟩ := exists_ne j
  let r : I → F := (Pi.single i (q j) : I → F) - (Pi.single j (q i) : I → F)
  have hri : r i = q j := by simp [r,hij]
  have hrj : r j = -q i := by simp [r,Ne.symm hij]
  have hro (a : I) (hi : a ≠ i) (hj : a ≠ j) : r a = 0 := by simp [r,hi,hj]
  have hne : r ≠ 0 := fun he => pivot_nonzero p hq <| hri ▸ congrFun he i
  have H : vht p r = vht p q := by
    apply le_antisymm
    · apply sup'_le; intro a _
      change p.valuation (r a) ≤ _
      rcases eq_or_ne a i with rfl|ha
      · exact hri ▸ le_sup' (p.valuation ∘ q) (mem_univ j)
      rcases eq_or_ne a j with rfl|hb
      · rw [hrj,Valuation.map_neg]; exact le_sup' (p.valuation ∘ q) (mem_univ i)
      · simp [hro a ha hb]
    · rw [vht_eq_pivot p q]; change p.valuation (q j) ≤ _
      rw [←hri]; exact le_sup' (p.valuation ∘ r) (mem_univ i)
  refine ⟨r,hne,fun x hx h => ?_⟩
  rw [H,vht_eq_exp p q hq,vht_eq_exp p x hx,←WithZero.exp_add]
  have hd : r ⬝ᵥ x = wedge q x (j,i) := by simp [r,sub_dotProduct,single_dotProduct,wedge,mul_comm]
  rw [hd]
  by_cases hz : wedge q x (j,i) = 0
  · simp [hz]
  · rw [p.valuation_eq_exp_neg_ord hz,WithZero.exp_lt_exp]
    have hh := ordBox_le p (wedge q x) (j,i) hz
    unfold depth at h; omega

theorem hhit_of_hyperplanes {A : Type*} [DecidableEq A] (X : A → I → F) (p : Place k F) (S : Finset A) (M : ℕ)
    (hX : ∀ q ∈ S, X q ≠ 0) (hsmall : ∀ r : I → F, r ≠ 0 →
      M * (S.filter (fun a => p.valuation (r ⬝ᵥ X a) < vht p r * vht p (X a))).card ≤ S.card) (q : A) (hq : q ∈ S) :
    M * (S.filter (fun a => a ≠ q ∧ 0 < depth p (X q) (X a))).card ≤ S.card := by
  classical
  obtain ⟨r,hr,hball⟩ := ball_in_hyper p (X q) (hX q hq)
  refine (Nat.mul_le_mul_left _ (card_le_card ?_)).trans (hsmall r hr)
  intro a ha; obtain ⟨h1,_,h2⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨h1,hball (X a) (hX a h1) h2⟩
end Light
end
end Erdos101.CurvePlace9
