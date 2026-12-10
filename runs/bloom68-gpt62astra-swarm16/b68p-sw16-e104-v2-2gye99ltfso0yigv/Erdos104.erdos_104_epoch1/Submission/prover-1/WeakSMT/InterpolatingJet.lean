import Submission.WeakSMT.WeakTruncation

namespace Erdos104.Disc
open MvPolynomial
open Fuchs (val₂)
variable {K : Type*} [Field K]

abbrev Ind (d l : ℕ) := Fin (d+1) × Fin (l+1)
noncomputable def monoIdx {d l : ℕ} (ij : Ind d l) : Fin 2 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![(ij.1 : ℕ),(ij.2 : ℕ)]

@[simp] lemma mono_fst {d l : ℕ} (u : Ind d l) : monoIdx u 0 = u.1.val := by simp [monoIdx]
@[simp] lemma mono_snd {d l : ℕ} (u : Ind d l) : monoIdx u 1 = u.2.val := by simp [monoIdx]
lemma mono_inj (d l : ℕ) : Function.Injective (monoIdx (d:=d) (l:=l)) := by
  intro a b h
  apply Prod.ext <;> apply Fin.ext
  · simpa using DFunLike.congr_fun h 0
  · simpa using DFunLike.congr_fun h 1

noncomputable def template {d l : ℕ} (f : Ind d l → K) : Biv K :=
  ∑ i, monomial (monoIdx i) (f i)

lemma coeff_template {d l : ℕ} (f : Ind d l → K) (m : Fin 2 →₀ ℕ) :
    coeff m (template f) = ∑ i, if monoIdx i = m then f i else 0 := by
  classical
  simp [template,coeff_sum,coeff_monomial]

lemma template_inj {d l : ℕ} (f : Ind d l → K) (h : f≠0) : template f ≠ 0 := by
  classical
  intro ht
  apply h
  funext i
  have hcoord := congrArg (coeff (monoIdx i)) ht
  simpa [coeff_template, mono_inj d l |>.eq_iff] using hcoord

lemma rect_template {d l : ℕ} (f : Ind d l → K) : RectBound (template f) d l := by
  classical
  intro m hm
  obtain ⟨i,hi⟩ : ∃ i : Ind d l, monoIdx i=m := by
    by_contra! he
    rw [mem_support_iff, coeff_template] at hm
    simp [he] at hm
  rw [← hi, mono_fst,mono_snd]
  exact ⟨Nat.le_of_lt_succ i.1.isLt,Nat.le_of_lt_succ i.2.isLt⟩

noncomputable def evalMat (S : Finset K) (D : K → K) (d l : ℕ) : (Ind d l → K) →ₗ[K] (S → K) where
  toFun := fun f a => ∑ i : Ind d l, f i * (a.val^(i.1.val)*(D a.val)^(i.2.val))
  map_add' := by intro f g; ext a; simp [add_mul, Finset.sum_add_distrib]
  map_smul' := by intro u f; ext a; simp [mul_assoc,Finset.mul_sum]

lemma val_template {d l : ℕ} (S : Finset K) (D : K → K) (f : Ind d l → K) (a : S) :
    val₂ (template f) a.val (D a.val) = evalMat S D d l f a := by
  classical
  simp only [template,val₂,map_sum,eval_monomial,evalMat,LinearMap.coe_mk,AddHom.coe_mk]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finsupp.prod_fintype (monoIdx i) (fun n e => ![a.val,D a.val] n ^ e) (by simp),Fin.prod_univ_two]
  simp

lemma interpolation (S : Finset K) (D : K → K) (d l : ℕ) (hm : S.card < (d+1)*(l+1)) :
    ∃ p : Biv K, p≠0 ∧ RectBound p d l ∧ ∀ a∈S, val₂ p a (D a)=0 := by
  classical
  have hdim : Module.finrank K (S → K) < Module.finrank K (Ind d l → K) := by
    simpa [Ind,Module.finrank_pi_fintype,Fintype.card_prod] using hm
  have hn : ¬ Function.Injective (evalMat S D d l) :=
    fun h => (not_le_of_gt hdim) (LinearMap.finrank_le_finrank_of_injective h)
  have hker : (evalMat S D d l).ker ≠ ⊥ := fun h => hn (LinearMap.ker_eq_bot.mp h)
  obtain ⟨f,hf,hnz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  refine ⟨template f, template_inj f hnz,rect_template f,fun a ha => ?_⟩
  rw [show a=(⟨a,ha⟩ : S).val by rfl, val_template]
  exact congrFun (LinearMap.mem_ker.mp hf) ⟨a,ha⟩

/-- Weak truncated moving-target estimate on a fixed function field with an
explicit disc atlas. For `M` distinct specified targets one may take a
rectangle of area greater than `M`, e.g. `d=l=ceil(sqrt M)`. Multiplicities
in excess of one on all target fibers together cost at most `(d+2l)h(s)+O(1)`.
The additive constant may depend on all the targets, not just their heights. -/
theorem weak_SMT {F V : Type*} [Field F] [CharZero F] [CharZero K] (G : Atlas K F V)
    (S : Finset K) (d l : ℕ) (hS : S.card < (d+1)*(l+1)) :
    ∃ C₀ : ℕ, ∀ (s : K) (T : Finset V), G.bill s S T ≤ (d+2*l)*G.h s+C₀ := by
  obtain ⟨p,hp,hb,h⟩ := interpolation S G.D d l hS
  exact G.poly_bill p hp hb S h
end Erdos104.Disc
