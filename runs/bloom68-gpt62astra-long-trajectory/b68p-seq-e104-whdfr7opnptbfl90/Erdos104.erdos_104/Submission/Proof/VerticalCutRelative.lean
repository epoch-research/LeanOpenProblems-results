import Submission.Proof.HamPartitionPool
import Mathlib

/-! Relative Ham partitions in dimension `a+1` (base curves `a=1`,
cylinders `a=3`). Monomial representatives use exponents below the degree
of the equation in one coordinate. They are a LINEAR space avoiding the
ideal, not a post-hoc replacement of a polynomial bisector by a remainder. -/
namespace Research104.VerticalCut.Relative
noncomputable section
open HamPartition MvPolynomial Finset
open scoped Classical
private abbrev B {n : ℕ} (k : Fin n → ℕ) := ∀ i, Fin (k i)
private def expn {n : ℕ} {k : Fin n → ℕ} (b : B k) : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun j ↦ (b j).val)
private theorem expn_inj {n : ℕ} {k : Fin n → ℕ} : Function.Injective (@expn n k) := by
  intro b c e; funext i; exact Fin.ext (DFunLike.congr_fun e i)
private def box {n : ℕ} (k : Fin n → ℕ) : (B k → ℝ) →ₗ[ℝ] HamPartition.Poly n := ∑ b, (monomial (expn b)).comp (LinearMap.proj b)
private theorem box_eq {n : ℕ} {k : Fin n → ℕ} (v : B k → ℝ) : box k v=∑ b, monomial (expn b) (v b) := by simp [box,LinearMap.sum_apply]
private theorem box_deg {n : ℕ} {k : Fin n → ℕ} (v : B k → ℝ) : (box k v).totalDegree ≤ ∑ i, k i := by
  rw [box_eq]; apply totalDegree_finsetSum_le; intro b _; apply (totalDegree_monomial_le ..).trans
  rw [Finsupp.sum_fintype _ _ (by simp)]; exact sum_le_sum fun i _ ↦ (b i).isLt.le
private theorem not_dvd_box {n : ℕ} {k : Fin n → ℕ} {v : B k → ℝ} (nv : v≠0) (Q : HamPartition.Poly n) (i : Fin n)
    (pos : 0<k i) (trunc : k i ≤ Q.degreeOf i) : ¬Q ∣ box k v := by
  have nz : box k v≠0 := by
    intro e; apply nv; funext b; simpa [box_eq,coeff_sum,coeff_monomial,expn_inj.eq_iff] using congrArg (coeff (expn b)) e
  have low : degreeOf i (box k v) ≤ k i-1 := by
    apply degreeOf_le_iff.mpr; intro s hs; by_contra! high
    apply mem_support_iff.mp hs; rw [box_eq,coeff_sum]; apply sum_eq_zero; intro b _
    have ne : expn b ≠ s := by intro eq; have h := DFunLike.congr_fun eq i; change (b i).val=s i at h; have := (b i).isLt; omega
    simp [coeff_monomial,ne]
  rintro ⟨p,ep⟩; have nq := left_ne_zero_of_mul (ep ▸ nz); have np := right_ne_zero_of_mul (ep ▸ nz)
  rw [ep,degreeOf_mul_eq nq np] at low; omega

variable {I : Type*} [Fintype I] {a : ℕ} {x : I → V (a+1)} {w : I → ℝ} {Q : HamPartition.Poly (a+1)}
private structure StageR (x : I → V (a+1)) (w : I → ℝ) (Q : HamPartition.Poly (a+1)) (s L : ℕ) extends Stage x w s L where
  good : ∀ j, ¬Q ∣ factor j

private theorem next {s L : ℕ} (S : StageR x w Q s L) (hw : ∀ i, 0≤w i) (k : Fin (a+1) → ℕ)
    (cut : Fin (a+1)) (pos : 0<k cut) (trunc : k cut ≤ Q.degreeOf cut) (room : 2^s < ∏ j,k j) :
    Nonempty (StageR x w Q (s+1) (L+∑ j,k j)) := by
  have dim : Fintype.card (Bin s) < Module.finrank ℝ (B k → ℝ) := by simpa [Bin,B,Module.finrank_pi,Fintype.card_pi] using room
  obtain ⟨v,nv,half⟩ := vector_bisection (fun i ↦ (aeval (x i)).toLinearMap.comp (box k)) (masked x w S.factor)
    (fun b i ↦ by dsimp [masked]; split <;> simp [hw i]) dim
  let p := box k v
  have good : ¬Q ∣ p := not_dvd_box nv Q cut pos trunc
  refine ⟨⟨⟨Fin.cons p S.factor,Fin.cases (show p ≠ 0 from fun e ↦ good (e ▸ dvd_zero Q)) S.nz,?_,?_⟩,Fin.cases good S.good⟩⟩
  · rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero,Fin.cons_succ]; have := S.deg; have := box_deg v; dsimp [p]; omega
  · intro b; rw [binMass_cons]; have h : 2*(∑ i, if OpenSign (b 0) (eval (x i) p) then masked x w S.factor (Fin.tail b) i else 0) ≤ binMass x w S.factor (Fin.tail b) := by
      cases he : b 0; exact (half (Fin.tail b)).2; exact (half (Fin.tail b)).1
    rw [pow_succ,mul_assoc]; exact (mul_le_mul_of_nonneg_left h (by positivity)).trans (S.cap _)

private def count (a h j : ℕ) := a*j + min h j
private theorem blocks (x : I → V (a+1)) (w : I → ℝ) (Q : HamPartition.Poly (a+1)) (hw : ∀ i, 0≤w i)
    (cut : Fin (a+1)) {h : ℕ} (tr : 2^h ≤ Q.degreeOf cut) (j : ℕ) :
    Nonempty (StageR x w Q (count a h j) (2*(a+1)^2*(2^j-1))) := by
  induction j with
  | zero =>
    simp only [count,mul_zero,_root_.min_zero,add_zero,pow_zero,Nat.sub_self]; exact ⟨⟨⟨Fin.elim0,fun j ↦ j.elim0,by simp,by simp [binMass,masked,leaf]⟩,fun j ↦ j.elim0⟩⟩
  | succ j ih =>
    let k (i : Fin (a+1)) := if i=cut then 2^min h (j+1) else 2^(j+1)
    have prod : ∏ i, k i = 2^count a h (j+1) := by
      rw [←prod_erase_mul _ _ (mem_univ cut)]; simp only [k,if_pos rfl]; rw [prod_congr rfl (g := fun _ ↦ 2^(j+1)) (fun i hi ↦ if_neg (mem_erase.mp hi).1),prod_const,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
      rw [Nat.add_sub_cancel,count,pow_add (2:ℕ) (a*(j+1)) (min h (j+1)),pow_mul']
    have sum : ∑ i,k i ≤ (a+1)*2^(j+1) := (sum_le_sum (g := fun _ ↦ 2^(j+1)) fun i _ ↦ by dsimp [k]; split; exact Nat.pow_le_pow_right (by decide) (min_le_right ..); exact le_rfl).trans_eq (by simp)
    let s := count a h j; let L := 2*(a+1)^2*(2^j-1)
    have build (m : ℕ) (hm : s+m ≤ count a h (j+1)) : Nonempty (StageR x w Q (s+m) (L+m*∑ i,k i)) := by
      induction m with
      | zero => simpa [s,L] using ih
      | succ m prev =>
        obtain ⟨S⟩ := prev (by omega); have b := next S hw k cut (by simp [k]) (by simp only [k,if_pos rfl]; exact (Nat.pow_le_pow_right (by decide) (min_le_left ..)).trans tr) (by rw [prod]; exact Nat.pow_lt_pow_right (by decide) (by omega))
        simpa only [Nat.succ_mul,Nat.add_assoc] using b
    let m := count a h (j+1)-s
    have lb : s≤count a h (j+1) := by dsimp [s,count]; rw [Nat.mul_succ]; omega
    have eq : s+m=count a h (j+1) := Nat.add_sub_of_le lb
    obtain ⟨S⟩ := build m eq.le; rw [eq] at S
    have hm : m≤a+1 := by dsimp [m,s,count]; rw [Nat.mul_succ]; omega
    have hp : 0<2^j := by positivity
    have e : 2^(j+1)-1=(2^j-1)+2^j := by rw [pow_succ]; omega
    refine ⟨{ S with deg := S.deg.trans ?_ }⟩
    calc L+m*(∑ i,k i) ≤ L+(a+1)*((a+1)*2^(j+1)) := Nat.add_le_add_left (Nat.mul_le_mul hm sum) _
         _ = _ := by dsimp only [L]; rw [e,pow_succ]; ring

omit [Fintype I] in
/-- Sharp degree ledger without fractional powers or floors in the cap.
`d` is the degree in one selected coordinate. For a base plane equation one
can take `2*d ≥ totalDegree`. `a=1` gives the coarse cut, `a=3` the relative
fine cut. The constants are independent of the requested occupancy. -/
theorem partition {a : ℕ} (ha : 0<a) (Q : HamPartition.Poly (a+1)) (prime : Prime Q) (cut : Fin (a+1))
    (X : Finset I) (x : I → V (a+1)) (t : ℕ) (ht : 0<t) (hd : 0<Q.degreeOf cut) :
    ∃ s L : ℕ, ∃ p : Fin s → HamPartition.Poly (a+1), ¬ Q ∣ wall p ∧ (∑ j,(p j).totalDegree) ≤ L ∧
      (∀ b, (leafPool X x p b).card ≤ t) ∧
      t*Q.degreeOf cut*(L+1)^a ≤ (4*(a+1)^2+2)^a * (2*(t*(Q.degreeOf cut)^(a+1)+X.card)) := by
  let d := Q.degreeOf cut; let h := Nat.log 2 d
  have low : 2^h ≤ d := Nat.pow_log_le_self _ hd.ne'
  have high : d≤2*2^h := by have := Nat.lt_pow_succ_log_self (by decide : 1<2) d; change d<2^(h+1) at this; rw [pow_succ] at this; omega
  have enough : ∃ j, X.card ≤ t*2^(count a h j) := by
    refine ⟨X.card,?_⟩; have le : X.card ≤ count a h X.card := (Nat.le_mul_of_pos_left _ ha).trans (Nat.le_add_right ..)
    exact le.trans ((Nat.lt_two_pow_self).le.trans (Nat.le_mul_of_pos_left _ ht))
  let j := Nat.find enough
  let L := 2*(a+1)^2*(2^j-1)
  obtain ⟨S⟩ := blocks (fun i : X ↦ x i) (fun _ ↦ (1:ℝ)) Q (fun _ ↦ zero_le_one) cut low j
  have scp := S.toStage.toPool (x := x) (w := fun _ ↦ 1) (by simp) (show 0<2^(count a h j) by positivity) le_rfl
  refine ⟨_,L,S.factor,?_,S.deg,?_,?_⟩
  · exact fun dvd ↦ by obtain ⟨i,_,hi⟩ := (prime.dvd_finsetProd_iff S.factor).mp dvd; exact S.good i hi
  · intro b; have hh := (le_div_iff₀ (by positivity)).mp (scp.cap b); simp only [sum_const,nsmul_eq_mul,mul_one] at hh
    have nat : (leafPool X x S.factor b).card * 2^count a h j ≤ X.card := by exact_mod_cast hh
    exact Nat.le_of_mul_le_mul_right (nat.trans (Nat.find_spec enough)) (by positivity)
  · have scale : L+1 ≤ (2*(a+1)^2+1)*2^j := by
      dsimp [L]
      have h1 := Nat.mul_le_mul_left (2*(a+1)^2) (Nat.sub_le (2^j) 1)
      have : 0<2^j := by positivity
      rw [Nat.add_mul,one_mul]; omega
    let H := (2*(a+1)^2+1)^a
    have hprod : t*d*(L+1)^a ≤ H*(t*d*(2^j)^a) := by
      apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left scale _)).trans_eq; dsimp [H]; rw [mul_pow]; ring
    apply hprod.trans
    have move : (4*(a+1)^2+2)^a = H*2^a := by dsimp [H]; rw [←mul_pow]; congr 1; ring
    rw [move,mul_assoc H]; apply Nat.mul_le_mul_left
    by_cases sm : j≤h
    · have z := Nat.mul_le_mul_left (t*d) (Nat.pow_le_pow_left ((Nat.pow_le_pow_right (by decide) sm).trans low) a)
      rw [show t*d*d^a=t*d^(a+1) by ring] at z
      exact z.trans ((Nat.le_mul_of_pos_left _ (by positivity : 0<2^a)).trans (Nat.mul_le_mul_left _ (by dsimp [d]; omega)))
    · obtain ⟨l,el⟩ := Nat.exists_eq_succ_of_ne_zero (show j≠0 by omega)
      have lh : h ≤ l := by omega
      have early : t*2^count a h l < X.card := lt_of_not_ge (Nat.find_min enough (show l<j by omega))
      rw [count,min_eq_left lh,pow_add,pow_mul'] at early
      rw [el,pow_succ,mul_pow]
      have z := Nat.mul_le_mul (Nat.mul_le_mul_left t high) (le_refl ((2^l)^a*2^a))
      apply z.trans
      calc t*(2*2^h)*((2^l)^a*2^a) = 2^a*(2*(t*((2^l)^a*2^h))) := by ring
           _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))

end
end Research104.VerticalCut.Relative
