import FormalConjecturesUtil

/-! VeroneseSampler11. -/

namespace Erdos101.LevelSample
open Finset Function BigOperators
noncomputable section
variable {I : Type*} [Fintype I] [Nonempty I]

def freq (C : Finset I) : ℝ := (C.card : ℝ) / Fintype.card I

omit [Nonempty I] in
lemma avg_mem [DecidableEq I] (C : Finset I) (z : ℝ) :
    (𝔼 i : I, if i ∈ C then z else 0) = freq C * z := by
  rw [Fintype.expect_eq_sum_div_card]
  simp only [Finset.sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul,freq]; ring

lemma freq_compl [DecidableEq I] (C : Finset I) : freq Cᶜ = 1-freq C := by
  rw [freq,freq,Finset.card_compl,Nat.cast_sub (Finset.card_le_univ _)]
  have hp : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

lemma avg_hit [DecidableEq I] (m : ℕ) (C : Finset I) :
    (𝔼 f : Fin m → I, if ∃ j, f j ∈ C then (1:ℝ) else 0) = 1-(1-freq C)^m := by
  classical
  let N := Fintype.piFinset (fun _ : Fin m => Cᶜ)
  have hneq : ∀ f : Fin m → I, (if ∃ j, f j ∈ C then (1:ℝ) else 0) =
      1 - (if f ∈ N then (1:ℝ) else 0) := by
    intro f; by_cases e : ∃ j, f j ∈ C
    · have hn : f ∉ N := by simpa [N,Fintype.mem_piFinset] using e
      simp [e,hn]
    · have hn : f ∈ N := by simpa [N,Fintype.mem_piFinset] using e
      simp [e,hn]
  simp_rw [hneq]; rw [expect_sub_distrib,Fintype.expect_const,avg_mem,mul_one,←freq_compl C]
  congr 1
  simp [freq,N,Fintype.card_piFinset,div_pow]

lemma light_hit (m : ℕ) (p : ℝ) (hp : 0 ≤ p) (h1 : p ≤ 1) (hl : (m:ℝ)*p ≤ 1/2) :
    (m:ℝ)*p ≤ 2*(1-(1-p)^m) := by
  have hber (j : ℕ) (hj : j ≤ m) : 1/2 ≤ (1-p)^j := by
    have h := one_add_mul_le_pow (a:=-p) (by linarith) j
    have jle : (j:ℝ) ≤ m := by exact_mod_cast hj
    rw [←sub_eq_add_neg] at h; nlinarith [mul_le_mul_of_nonneg_right jle hp]
  have su : ∀ j ≤ m, (j:ℝ)*p ≤ 2*(1-(1-p)^j) := by
    intro j; induction j with
    | zero => simp
    | succ j ih =>
      intro hj; have ej : j ≤ m := by omega
      have hh := hber j ej; rw [Nat.cast_succ,pow_succ]
      nlinarith [ih ej,mul_le_mul_of_nonneg_right hh hp]
  exact su m le_rfl

lemma exp_prod {A B : Type*} [Fintype A] [Fintype B] (f : A × B → ℝ) :
    (𝔼 a, f a) = 𝔼 x, 𝔼 y, f (x,y) := by
  rw [←univ_product_univ, expect_product]

lemma exp_coord {J : Type*} [Fintype J] [DecidableEq J] (j : J) (f : I → ℝ) :
    (𝔼 z : J → I, f (z j)) = 𝔼 x, f x := by
  classical
  let e := Equiv.funSplitAt j I
  trans (𝔼 p, f (p : I × ({k // k ≠ j} → I)).1)
  · exact Fintype.expect_equiv e (fun z => f (z j)) (fun p => f p.1) (fun _ => rfl)
  rw [exp_prod]
  simp

def pairMass (B : Finset I) : ℝ := freq B * ((B.card-1 : ℕ) / (Fintype.card I : ℝ))

noncomputable def seen {m : ℕ} (B : Finset I) (a : Fin m → I) (x : I) : ℝ := by
  classical exact if x ∈ B ∧ ∃ j, a j ∈ B.erase x then 1 else 0

lemma light_mean (m : ℕ) (B : Finset I) (hB : 2*m*B.card ≤ Fintype.card I) :
    (m:ℝ)*pairMass B ≤ 2*(𝔼 a : Fin m → I, 𝔼 x, seen B a x) := by
  classical
  rw [Finset.expect_comm,Finset.mul_expect]
  let p : ℝ := (B.card-1 : ℕ) / (Fintype.card I : ℝ)
  have ex : (m:ℝ)*pairMass B = 𝔼 x, if x ∈ B then m*p else 0 := by
    rw [avg_mem]; dsimp [pairMass,p]; ring
  rw [ex]
  apply expect_le_expect; intro x _
  by_cases h : x ∈ B
  · rw [if_pos h]
    have E : (𝔼 a : Fin m → I, seen B a x) = 1-(1-freq (B.erase x))^m := by
      simpa [seen,h] using avg_hit m (B.erase x)
    rw [E]
    have ep : freq (B.erase x) = p := by rw [freq,card_erase_of_mem h]
    rw [ep]
    have N : (0:ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
    have b₁ : (B.card-1 : ℕ) ≤ B.card := Nat.sub_le ..
    have b₂ : ((B.card-1 : ℕ):ℝ) ≤ B.card := by exact_mod_cast b₁
    have b₃ : (B.card:ℝ) ≤ Fintype.card I := by exact_mod_cast card_le_univ B
    have hb' : 2*(m:ℝ)*B.card ≤ Fintype.card I := by exact_mod_cast hB
    apply light_hit
    · dsimp [p]; positivity
    · dsimp [p]; exact (div_le_one N).mpr (b₂.trans b₃)
    · dsimp [p]; rw [mul_div, div_le_iff₀ N]; nlinarith [mul_le_mul_of_nonneg_left b₂ (Nat.cast_nonneg m : (0:ℝ) ≤ m)]
  · simp [seen,h]

lemma batch_lower {Z : Type*} [Fintype Z] (B : Z → Finset I) (wt : Z → ℕ) (m r : ℕ)
    (light : ∀ z, 2*m*(B z).card ≤ Fintype.card I) :
    (m:ℝ)*r*(∑ z, wt z * pairMass (B z)) ≤
      2*(𝔼 a : Fin m → I, 𝔼 b : Fin r → I, ∑ z, (wt z : ℝ)* ∑ j : Fin r, seen (B z) a (b j)) := by
  simp_rw [expect_sum_comm,←mul_expect]
  simp_rw [expect_sum_comm,exp_coord]
  simp only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum; intro z _
  have t := mul_le_mul_of_nonneg_left (light_mean m (B z) (light z))
    (mul_nonneg (Nat.cast_nonneg (wt z) : (0:ℝ)≤_) (Nat.cast_nonneg r))
  linarith

open Submodule LinearMap

def bad {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (w : I → V) {j : ℕ}
    (a : Fin j → I) : ℝ := by
  classical exact if LinearIndependent K (w ∘ a) then 0 else 1

omit [Nonempty I] in
lemma avg_snoc (j : ℕ) (f : (Fin (j+1) → I) → ℝ) :
    (𝔼 z, f z) = 𝔼 a, 𝔼 x, f (Fin.snoc a x) := by
  rw [expect_comm (s:=univ) (t:=univ) (f:=fun a x => f (Fin.snoc a x))]
  rw [←exp_prod (fun (p : I × (Fin j → I)) => f (Fin.snoc p.2 p.1))]
  exact (Fintype.expect_equiv (Fin.snocEquiv (fun _ : Fin (j+1) => I)) _ _ (fun _ => rfl)).symm

lemma avg_bad {K V : Type*} [Field K] [DecidableEq K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (w : I → V) (p : ℝ) (hp : 0 ≤ p)
    (sparse : ∀ f : V →ₗ[K] K, f ≠ 0 → (𝔼 i, if f (w i) = 0 then (1:ℝ) else 0) ≤ p)
    (j : ℕ) (hj : j ≤ Module.finrank K V) : (𝔼 a : Fin j → I, bad (K:=K) w a) ≤ j*p := by
  classical
  induction j with
  | zero => simp [bad]
  | succ j ih =>
    rw [avg_snoc]
    calc
      _ ≤ (𝔼 a : Fin j → I, (bad (K:=K) w a + p)) := by
        apply expect_le_expect; intro a _
        by_cases h : LinearIndependent K (w ∘ a)
        · let S := span K (Set.range (w ∘ a))
          have hs : S < ⊤ := by
            apply lt_top_iff_ne_top.mpr; intro he
            have hf := finrank_span_eq_card h
            change Module.finrank K S = _ at hf
            rw [he,finrank_top,Fintype.card_fin] at hf
            omega
          rcases S.exists_le_ker_of_lt_top hs with ⟨f,hf,hsf⟩
          rw [bad,if_pos h,zero_add]
          refine (expect_le_expect (g:=fun x => if f (w x) = 0 then (1:ℝ) else 0) ?_).trans (sparse f hf)
          intro x _
          simp only [bad,Fin.comp_snoc,linearIndependent_finSnoc,h,true_and]
          by_cases e : w x ∈ S
          · have ef : f (w x) = 0 := hsf e
            simp [ef,show w x ∈ span K (Set.range (w ∘ a)) from e]
          · simp [show w x ∉ span K (Set.range (w ∘ a)) from e]; split <;> norm_num
        · simp [bad,Fin.comp_snoc,linearIndependent_finSnoc,h,hp]
      _ = (𝔼 a : Fin j → I, bad (K:=K) w a) + p := by simp [expect_add_distrib]
      _ ≤ ↑(j+1) * p := by rw [Nat.cast_add_one]; linarith [ih (Nat.le_of_succ_le hj)]

open MvPolynomial

def key {d m : ℕ} (ex : Fin m → Fin (d+1) × Fin (d+1)) (j : Fin m) : Fin 2 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![(ex j).1.val,(ex j).2.val]

lemma key_inj {d m : ℕ} {ex : Fin m → Fin (d+1) × Fin (d+1)} (he : Injective ex) :
    Injective (key ex) := by
  intro a b e; apply he; ext
  · simpa [key] using DFunLike.congr_fun e (0 : Fin 2)
  · simpa [key] using DFunLike.congr_fun e (1 : Fin 2)

variable {K : Type*} [Field K]

def vec {d m : ℕ} (ex : Fin m → Fin (d+1) × Fin (d+1)) (x y : K) (j : Fin m) : K :=
  x^(ex j).1.val * y^(ex j).2.val

lemma poly_of_dual {d m : ℕ} {ex : Fin m → Fin (d+1) × Fin (d+1)} (he : Injective ex)
    (f : (Fin m → K) →ₗ[K] K) (hf : f ≠ 0) :
    ∃ g : MvPolynomial (Fin 2) K, g ≠ 0 ∧ g.totalDegree ≤ 2*d ∧
        ∀ x y : K, eval ![x,y] g = f (vec ex x y) := by
  classical
  let b := Pi.basisFun K (Fin m)
  let c := fun j => f (b j)
  let term := fun j => monomial (key ex j) (c j)
  refine ⟨∑ j, term j,?_,?_,?_⟩
  · intro hz; apply hf; apply b.ext; intro j
    have H := congrArg (coeff (key ex j)) hz
    simpa [term,coeff_sum,coeff_monomial,(key_inj he).eq_iff,c] using H
  · apply (totalDegree_finsetSum univ term).trans; apply Finset.sup_le; intro j _
    apply (totalDegree_monomial_le _ _).trans
    rw [Finsupp.sum_fintype _ _ (by simp),Fin.sum_univ_two]
    simp only [key,Finsupp.coe_equivFunOnFinite_symm,Matrix.cons_val_zero,Matrix.cons_val_one,
      id_eq]
    have h₁ := (ex j).1.isLt; have h₂ := (ex j).2.isLt; omega
  · intro x y
    have t (j : Fin m) : eval ![x,y] (term j) = vec ex x y j * f (b j) := by
      rw [show term j = _ from rfl,eval_monomial,Finsupp.prod_fintype _ _ (by simp),Fin.prod_univ_two]
      simp [vec,key,c,mul_comm]
    rw [map_sum]; simp_rw [t]; simpa [Pi.basisFun_repr,b,smul_eq_mul] using
      congrArg f (b.sum_repr (vec ex x y))

lemma avg_singular [DecidableEq K] {d m : ℕ} {ex : Fin m → Fin (d+1) × Fin (d+1)}
    (he : Injective ex) (x y : I → K) (p : ℝ) (hp : 0 ≤ p)
    (curve : ∀ g : MvPolynomial (Fin 2) K, g ≠ 0 → g.totalDegree ≤ 2*d →
      (𝔼 i, if eval ![x i,y i] g = 0 then (1:ℝ) else 0) ≤ p) :
    (𝔼 f : Fin m → I, if (Matrix.of (fun i => vec ex (x (f i)) (y (f i)))).det = 0 then (1:ℝ) else 0) ≤
      m*p := by
  classical
  let w := fun i => vec ex (x i) (y i)
  have h := avg_bad (K:=K) w p hp (by
    intro f hf; obtain ⟨g,hg,hd,heval⟩ := poly_of_dual he f hf
    simpa only [heval] using curve g hg hd) m (by simp)
  convert h using 1
  apply Finset.expect_congr rfl; intro a _
  let M := Matrix.of (w ∘ a)
  change (if M.det = 0 then (1:ℝ) else 0) = bad (K:=K) w a
  have hm : LinearIndependent K (w ∘ a) ↔ M.det ≠ 0 := by
    rw [←isUnit_iff_ne_zero,←Matrix.isUnit_iff_isUnit_det,←Matrix.linearIndependent_rows_iff_isUnit]; rfl
  by_cases e : M.det = 0 <;> simp [bad,hm,e]

end
end Erdos101.LevelSample
