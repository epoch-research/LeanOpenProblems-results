import FormalConjecturesUtil

/-! # A finite affine plane Bézout bound

A common set of affine zeros of relatively prime, nonzero bivariate polynomials
has cardinality at most the product of their total degrees. The proof
compares the dimensions of the filtered pieces of `(p)`, `(q)` and `(pq)`;
it does not require point multiplicities or an algebraic closure.
-/

open MvPolynomial Module LinearMap Submodule Finset

namespace Erdos104.PlaneBezout
variable {k : Type*} [Field k]

abbrev Poly (k : Type*) [Field k] := MvPolynomial (Fin 2) k
noncomputable abbrev Ball (k : Type*) [Field k] (n : ℕ) := restrictTotalDegree (Fin 2) k n
noncomputable abbrev Size (k : Type*) [Field k] (n : ℕ) := finrank k (Ball k n)

private lemma fsum (s : Fin 2 →₀ ℕ) : s.sum (fun _ e => e) = s 0+s 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl),Fin.sum_univ_two]

private noncomputable def tri (n : ℕ) :
    {s : Fin 2 →₀ ℕ | s.sum (fun _ e => e) ≤ n} ≃ Σ i:Fin (n+1),Fin (i.val+1) where
  toFun s := ⟨⟨_,Nat.lt_succ_of_le (by rw [← fsum]; exact s.property : s.val 0+s.val 1 ≤ n)⟩,
    ⟨s.val 0,by change s.val 0 < s.val 0+s.val 1+1; omega⟩⟩
  invFun := fun ⟨i,j⟩ => ⟨Finsupp.equivFunOnFinite.symm ![j.val,i.val-j.val],by
    simp [fsum]; omega⟩
  left_inv s := by apply Subtype.ext; ext i; fin_cases i <;> simp
  right_inv := by
    rintro ⟨⟨i,hi⟩,⟨j,hj⟩⟩
    change j < i+1 at hj
    have h : j + (i-j) = i := by omega
    apply Sigma.ext (Fin.ext h)
    apply (Fin.heq_ext_iff (congrArg (·+1) h)).2
    rfl

/-- Twice the dimension of bivariate polynomials with total degree at most n. -/
lemma twice_size (n : ℕ) : 2 * Size k n = (n+1)*(n+2) := by
  classical
  unfold Size Ball restrictTotalDegree
  rw [finrank_eq_nat_card_basis (basisRestrictSupport _ _),Nat.card_congr (tri n),
    Nat.card_eq_fintype_card,Fintype.card_sigma]
  simp only [Fintype.card_fin]
  induction n with
  | zero => simp
  | succ n ih => rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc,Fin.val_last]; nlinarith

/-- The filtered principal ideal `(p)_{≤n}`. -/
noncomputable def slice (p : Poly k) (n : ℕ) : Submodule k (Ball k n) :=
  { carrier := {q | p ∣ (q : Poly k)}
    zero_mem' := dvd_zero _
    add_mem' := fun hx hy => dvd_add hx hy
    smul_mem' := fun a x hx => by simpa [Algebra.smul_def] using dvd_mul_of_dvd_right hx (C a) }

lemma slice_dim {p : Poly k} (hp : p ≠ 0) {n : ℕ} (hn : p.totalDegree ≤ n) :
    finrank k (slice p n) = Size k (n-p.totalDegree) := by
  classical
  let f : Ball k (n-p.totalDegree) →ₗ[k] Ball k n :=
    { toFun := fun x => ⟨p*(x:Poly k), (mem_restrictTotalDegree ..).mpr (by
        have := (mem_restrictTotalDegree ..).mp x.2
        have := totalDegree_mul p (x:Poly k); omega)⟩
      map_add' := fun a b => Subtype.ext (mul_add _ _ _)
      map_smul' := fun a x => Subtype.ext (mul_smul_comm _ _ _) }
  have hi : Function.Injective f := fun x y he => Subtype.ext (mul_left_cancel₀ hp (congrArg Subtype.val he))
  suffices h : f.range = slice p n by rw [← h,finrank_range_of_inj hi]
  ext x
  change (∃ y, f y = x) ↔ p ∣ (x:Poly k)
  constructor
  · rintro ⟨y,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨w,hw⟩
    have hd := (mem_restrictTotalDegree ..).mp x.2
    rw [hw] at hd
    have hdeg : w.totalDegree ≤ n-p.totalDegree := by
      rcases eq_or_ne w 0 with rfl|h
      · simp
      rw [totalDegree_mul_of_isDomain hp h] at hd; omega
    exact ⟨⟨w,(mem_restrictTotalDegree ..).mpr hdeg⟩,Subtype.ext hw.symm⟩

lemma slice_inf (p q : Poly k) (h : IsRelPrime p q) (n : ℕ) :
    slice p n ⊓ slice q n = slice (p*q) n := by
  ext x
  change (p ∣ (x : Poly k) ∧ q ∣ (x : Poly k)) ↔ (p*q) ∣ (x: Poly k)
  exact ⟨fun ⟨a,b⟩ => h.mul_dvd a b, fun h => ⟨(dvd_mul_right p q).trans h,(dvd_mul_left q p).trans h⟩⟩

/-- Evaluation map on a filtered piece. -/
noncomputable def evaluate {I : Type*} (v : I → Fin 2 → k) (n : ℕ) :
    Ball k n →ₗ[k] (I → k) := (LinearMap.pi fun i => (MvPolynomial.aeval (R:=k) (v i)).toLinearMap).domRestrict _

lemma large_evaluation {I : Type*} [Fintype I] (v : I → Fin 2 → k) (hv : Function.Injective v) :
    ∃ m : ℕ, ∀ n ≥ m, Function.Surjective (evaluate v n) := by
  classical
  have hsep (i j : I) : ∃ p : Poly k, MvPolynomial.eval (v i) p = 1 ∧
      (i ≠ j → MvPolynomial.eval (v j) p = 0) := by
    rcases eq_or_ne i j with rfl|h
    · exact ⟨1,map_one _,fun h => (h rfl).elim⟩
    obtain ⟨u,hu⟩ := Function.ne_iff.mp (hv.ne h)
    refine ⟨C ((v i u-v j u)⁻¹)*(X u-C (v j u)),?_,?_⟩ <;> simp [sub_ne_zero.mpr hu]
  choose p hone hzero using hsep
  let D i := ∏ j, p i j
  have hδ (i j : I) : MvPolynomial.eval (v j) (D i) = if j=i then 1 else 0 := by
    dsimp only [D]; rw [map_prod]
    split_ifs with h
    · subst j; simp [hone]
    · exact Finset.prod_eq_zero (mem_univ j) (hzero i j (Ne.symm h))
  refine ⟨univ.sup (fun i => (D i).totalDegree),?_⟩
  intro n hn g
  refine ⟨⟨∑ i, g i • D i,?_⟩,?_⟩
  · apply Submodule.sum_mem; intro i _
    apply Submodule.smul_mem
    apply (mem_restrictTotalDegree ..).mpr
    exact (le_sup (f := fun i => (D i).totalDegree) (mem_univ i)).trans hn
  · ext j
    change MvPolynomial.aeval (v j) (∑ i, g i • D i) = g j
    simp [MvPolynomial.aeval_eq_eval,hδ,Algebra.smul_def]

lemma slice_le_ker {I : Type*} (v : I → Fin 2 → k) (p : Poly k)
    (hp : ∀ i, MvPolynomial.eval (v i) p = 0) (n : ℕ) : slice p n ≤ (evaluate v n).ker := by
  rintro x ⟨w,hw⟩
  apply _root_.funext; intro i
  change MvPolynomial.eval (v i) (x:Poly k) = 0
  rw [hw,map_mul,hp,zero_mul]

/-- The exact Bézout bound for distinct point labels on two coprime plane curves. -/
theorem card_le_product {I : Type*} [Fintype I] (v : I → Fin 2 → k) (hv : Function.Injective v)
    (p q : Poly k) (hp : p ≠ 0) (hq : q ≠ 0) (hr : IsRelPrime p q)
    (hzp : ∀ i, MvPolynomial.eval (v i) p = 0) (hzq : ∀ i, MvPolynomial.eval (v i) q = 0) :
    Fintype.card I ≤ p.totalDegree*q.totalDegree := by
  classical
  obtain ⟨M,hM⟩ := large_evaluation v hv
  let L := M+p.totalDegree+q.totalDegree
  have hsur := hM L (by dsimp [L]; omega)
  have hs := Submodule.finrank_sup_add_finrank_inf_eq (slice p L) (slice q L)
  have hincl : slice p L ⊔ slice q L ≤ (evaluate v L).ker :=
    sup_le (slice_le_ker v _ hzp L) (slice_le_ker v _ hzq L)
  have hmono := Submodule.finrank_mono hincl
  have hrn := (evaluate v L).finrank_range_add_finrank_ker
  rw [range_eq_top.mpr hsur,finrank_top,Module.finrank_pi] at hrn
  rw [slice_inf _ _ hr,slice_dim (mul_ne_zero hp hq) (by rw [totalDegree_mul_of_isDomain hp hq]; dsimp [L]; omega),
    slice_dim hp (by dsimp [L]; omega),slice_dim hq (by dsimp [L]; omega),totalDegree_mul_of_isDomain hp hq] at hs
  change _ + _ = Size k L at hrn
  have Hn : Fintype.card I + Size k (L-p.totalDegree) + Size k (L-q.totalDegree) ≤
      Size k L + Size k (L-(p.totalDegree+q.totalDegree)) := by omega
  have hdP : L-p.totalDegree = M+q.totalDegree := by dsimp [L]; omega
  have hdQ : L-q.totalDegree = M+p.totalDegree := by dsimp [L]; omega
  have hdPQ : L-(p.totalDegree+q.totalDegree) = M := by dsimp [L]; omega
  rw [hdP,hdQ,hdPQ] at Hn
  have h := Nat.mul_le_mul_left 2 Hn
  dsimp only [L] at h
  simp only [Nat.mul_add,twice_size] at h
  nlinarith

end Erdos104.PlaneBezout
