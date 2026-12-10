import FormalConjecturesUtil
import Submission.Proof.FinalFaces13

/-! # A power-saving fourth moment from small reciprocal prime tags

Small prime reciprocals form a Sidon set modulo any modulus exceeding twice the cube of their
largest member. We give a bilinear inequality over such a tag bank, with the other index merely
required to have bounded multiplicities modulo the same modulus.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true


namespace Erdos970.Recip28
open Finset

private lemma rat_roots {a b c d : ℕ} (ha : Nat.Prime a) (hb : Nat.Prime b)
    (hc : Nat.Prime c) (hd : Nat.Prime d) (ha2 : a ≠ 2)
    (h : (a+b)*c*d = (c+d)*a*b) : (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  have hh : a ∣ c*d := by
    by_cases hab : a=b
    · subst b
      have H : a * (2*(c*d)) = a * ((c+d)*a) := by linear_combination h
      have hdv : a ∣ 2*(c*d) := (Nat.eq_of_mul_eq_mul_left ha.pos H) ▸ Nat.dvd_mul_left _ _
      exact (ha.dvd_mul.mp hdv).resolve_left (fun h2 ↦ ha2 ((Nat.prime_dvd_prime_iff_eq ha Nat.prime_two).mp h2))
    · have hdv : a ∣ (a+b)*(c*d) := by rw [← Nat.mul_assoc,h,Nat.mul_right_comm]; exact Nat.dvd_mul_left _ _
      have hn : ¬a ∣ a+b := fun hab' ↦ hab ((Nat.prime_dvd_prime_iff_eq ha hb).mp ((Nat.dvd_add_iff_right (dvd_refl a)).mpr hab'))
      exact (ha.dvd_mul.mp hdv).resolve_left hn
  have ext {k l z : ℕ} (hk : 0<k) (h' : (k+l)*k*z=(k+z)*k*l) : l=z := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hk hk)
    linear_combination -h'
  obtain h₁|h₁ := ha.dvd_mul.mp hh
  · have he := (Nat.prime_dvd_prime_iff_eq ha hc).mp h₁; subst c; exact Or.inl ⟨rfl,ext ha.pos h⟩
  · have he := (Nat.prime_dvd_prime_iff_eq ha hd).mp h₁; subst d
    exact Or.inr ⟨rfl,ext ha.pos (by linear_combination h)⟩

private lemma invsum {G : Type*} [CommRing G] (a b : Gˣ) :
    (a⁻¹.val+b⁻¹.val)*(a.val*b.val) = a.val+b.val := by
  calc
    _ = (a⁻¹.val*a.val)*b.val+(b⁻¹.val*b.val)*a.val := by ring
    _ = _ := by rw [show a⁻¹.val*a.val = 1 from a.inv_val,show b⁻¹.val*b.val = 1 from b.inv_val,one_mul,one_mul,add_comm]

variable {Q : ℕ}
local notation "F" => ZMod Q
local notation "χ" => @ZMod.stdAddChar Q _

noncomputable def iv (n : ℕ) (h : n.Coprime Q) : F := (ZMod.unitOfCoprime n h)⁻¹.val

/-- Congruent sums of two reciprocals of small primes agree up to interchange. -/
theorem sidon {a b c d P : ℕ} (hq : 2*P^3<Q)
    (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime) (ha2 : a ≠ 2)
    (h₁ : a≤P) (h₂ : b≤P) (h₃ : c≤P) (h₄ : d≤P)
    (hA : a.Coprime Q) (hB : b.Coprime Q) (hC : c.Coprime Q) (hD : d.Coprime Q)
    (he : iv a hA + iv b hB = iv c hC + iv d hD) : (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  have rs {x y : ℕ} (hx : x.Coprime Q) (hy : y.Coprime Q) :
      (iv x hx + iv y hy)*((x:F)*y) = (x:F)+y := by
    simpa only [iv,ZMod.coe_unitOfCoprime] using invsum (ZMod.unitOfCoprime x hx) (ZMod.unitOfCoprime y hy)
  have M : ((a:F)+b)*c*d = ((c:F)+d)*a*b := by
    rw [← rs hA hB, ← rs hC hD, he]; ring
  have hmod := (ZMod.natCast_eq_natCast_iff' ((a+b)*c*d) ((c+d)*a*b) Q).mp (by exact_mod_cast M)
  have bl {x y z t : ℕ} (xP : x≤P) (yP : y≤P) (zP : z≤P) (tP : t≤P) : (x+y)*z*t < Q := by
    calc
      _ ≤ (P+P)*P*P := by gcongr
      _ = 2*P^3 := by ring
      _ < Q := hq
  rw [Nat.mod_eq_of_lt (bl h₁ h₂ h₃ h₄), Nat.mod_eq_of_lt (bl h₃ h₄ h₁ h₂)] at hmod
  exact rat_roots ha hb hc hd ha2 hmod

section weighted
variable [NeZero Q]
variable {ι : Type*} [Fintype ι]

private lemma norm_ch (x : F) : ‖χ x‖ = 1 := Circle.norm_coe _
private lemma ch_conj (x : F) : (starRingEnd ℂ) (χ x) = χ (-x) := by
  rw [AddChar.map_neg_eq_inv,Complex.inv_eq_conj (norm_ch x)]

noncomputable def ft (x : ι → F) (w : ι → ℂ) (a : F) : ℂ := ∑ i, w i * χ (a*x i)

private lemma calc2 (x : ι → F) (w : ι → ℂ) (a : F) : ((‖ft x w a‖ ^ 2:ℝ):ℂ) =
    ∑ i, ∑ j, (w i * (starRingEnd ℂ) (w j)) * χ (a*(x i-x j)) := by
  rw [Complex.sq_norm, ← Complex.mul_conj, ft,map_sum,Fintype.sum_mul_sum]
  apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _
  rw [map_mul (starRingEnd ℂ),ch_conj,show a*(x i - x j)=a*x i + -(a*x j) by ring, AddChar.map_add_eq_mul]; ring

private def psum (x : ι → F) (ij : ι×ι) := x ij.1+x ij.2
private def pprod (w : ι → ℂ) (ij : ι×ι) := w ij.1*w ij.2

private lemma c2 (x : ι → F) (w : ι → ℂ) (a : F) : ft x w a ^ 2 = ft (psum x) (pprod w) a := by
  rw [ft,ft,sq,Fintype.sum_mul_sum,Fintype.sum_prod_type]
  apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _
  simp only [psum,pprod,mul_add,AddChar.map_add_eq_mul];ring

private lemma parseval (x : ι → F) (w : ι → ℂ) :
    (((∑ a : F, ‖ft x w a‖^2):ℝ):ℂ) =
      ∑ i, ∑ j, if x i = x j then (Q:ℂ)*(w i*(starRingEnd ℂ) (w j)) else 0 := by
  simp only [Complex.ofReal_sum,calc2]
  rw [sum_comm]; apply sum_congr rfl; intro i _; rw [sum_comm]; apply sum_congr rfl; intro j _
  rw [←mul_sum,AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar Q), ZMod.card];simp only [sub_eq_zero]
  split_ifs <;> push_cast <;> ring

/-- Any modular Sidon multiset has a sharp weighted fourth-moment upper estimate. -/
theorem fourth (x : ι → F) (w : ι → ℂ) (U : ℝ) (hU : ∀ i, ‖w i‖≤U)
    (hs : ∀ i j k l, x i + x j = x k + x l → (i=k ∧ j=l) ∨ (i=l ∧ j=k)) :
    ∑ a : F, ‖ft x w a‖^4 ≤ 2*(Q:ℝ)*(Fintype.card ι:ℝ)^2 * U^4 := by
  classical
  have pw (ij : ι×ι) : ‖pprod w ij‖≤U^2 := by
    rw [pprod,norm_mul,pow_two]; exact mul_le_mul (hU _) (hU _) (norm_nonneg _) ((norm_nonneg (w ij.1)).trans (hU ij.1))
  have H (a : F) : ‖ft x w a‖^4 = ‖ft (psum x) (pprod w) a‖^2 := by rw [←c2,norm_pow]; ring
  simp_rw [H]
  let W := pprod w
  let A := psum x
  have hn (i j : ι×ι) : ‖(Q:ℂ)*(W i*(starRingEnd ℂ) (W j))‖≤ (Q:ℝ)*U^4 := by
    rw [norm_mul,norm_mul,Complex.norm_conj,Complex.norm_natCast]
    have hu := mul_le_mul (pw i) (pw j) (norm_nonneg _) (sq_nonneg _)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity); convert hu using 1; ring
  have hg (i : ι×ι) : ∑ j, ‖(if A i = A j then (Q:ℂ)*(W i*(starRingEnd ℂ) (W j)) else 0)‖ ≤ 2*((Q:ℝ)*U^4) := by
    have hr : ({j | A i=A j} : Finset (ι×ι)) ⊆ {i,i.swap} := by
      intro j hj; have h := (mem_filter.mp hj).2
      rcases hs _ _ _ _ h with ⟨h1,h2⟩|⟨h1,h2⟩
      · rw [mem_insert]; exact Or.inl (Prod.ext h1.symm h2.symm)
      · rw [mem_insert,mem_singleton]; exact Or.inr (Prod.ext h2.symm h1.symm)
    calc
      _ ≤ ∑ j, if A i=A j then (Q:ℝ)*U^4 else 0 := by
        apply sum_le_sum; intro j _; split_ifs <;> first | exact hn i j | rw [norm_zero]
      _ = (({j | A i=A j}:Finset _).card:ℝ)*((Q:ℝ)*U^4) := by rw [← sum_filter,sum_const,nsmul_eq_mul]
      _ ≤ _ := by gcongr; exact_mod_cast (card_le_card hr).trans card_le_two
  have eq := parseval (psum x) (pprod w)
  have ne := congrArg (fun z : ℂ ↦ ‖z‖) eq
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)] at ne
  rw [ne]
  calc
    _ ≤ ∑ i, ∑ j, ‖(if A i = A j then (Q:ℂ)*(W i*(starRingEnd ℂ) (W j)) else 0)‖ :=
      (norm_sum_le ..).trans (sum_le_sum (by intros; apply norm_sum_le))
    _ ≤ ∑ _i : ι×ι, 2*((Q:ℝ)*U^4) := sum_le_sum (fun i _ ↦ hg i)
    _ = _ := by rw [sum_const,card_univ,Fintype.card_prod,nsmul_eq_mul,Nat.cast_mul];ring

/-- A fourth Hölder bound with explicit frequency multiplicities. -/
theorem bilinear {κ : Type*} (T : Finset κ) (r : κ → F) (z : κ → ℂ) (x : ι → F)
    (w : ι → ℂ) (U V : ℝ) (K : ℕ) (hu : ∀ i, ‖w i‖≤U) (hv : ∀ n ∈ T, ‖z n‖ ≤ V)
    (hK : ∀ a, (T.filter fun n ↦ r n=a).card ≤ K)
    (hs : ∀ i j k l, x i+x j=x k+x l → (i=k ∧ j=l) ∨ (i=l ∧ j=k)) :
    ‖∑ n ∈ T, z n* ft x w (r n)‖^4 ≤
      V^4 * (T.card:ℝ)^3 * K * (2*(Q:ℝ)*(Fintype.card ι:ℝ)^2 * U^4) := by
  classical
  let Z := fun n ↦ ‖ft x w (r n)‖
  have h0 : ‖∑ n ∈ T, z n* ft x w (r n)‖ ≤ V* ∑ n ∈ T, Z n := by
    refine (norm_sum_le ..).trans ?_; rw [mul_sum]; apply sum_le_sum; intro n hn
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hv n hn) (norm_nonneg _)
  have sqC : (∑ n ∈ T, Z n)^4 ≤ (T.card:ℝ)^3 * ∑ n ∈ T, (Z n)^4 := by
    have s1 := sq_sum_le_card_mul_sum_sq (f:=Z) (s:=T)
    have s2 := sq_sum_le_card_mul_sum_sq (f:=fun n ↦ (Z n)^2) (s:=T)
    simp only [← pow_mul, Nat.reduceMul] at s2
    calc
      _ = ((∑ n ∈ T, Z n)^2)^2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (sq_nonneg _) s1 2
      _ = (T.card:ℝ)^2*((∑ n ∈ T, Z n^2)^2) := by rw [mul_pow]
      _ ≤ (T.card:ℝ)^2*((T.card:ℝ)*∑ n ∈ T, Z n^4) := by gcongr
      _ = _ := by ring
  have hF : ∑ n ∈ T, Z n^4 ≤ K*(2*(Q:ℝ)*(Fintype.card ι:ℝ)^2*U^4) := by
    rw [← sum_fiberwise T r]
    calc
      _ ≤ ∑ t : F, (K:ℝ)*‖ft x w t‖^4 := by
        apply sum_le_sum; intro a _
        have s1 : (∑ n ∈ T with r n=a, Z n^4) = ∑ _n ∈ T with r _n=a, ‖ft x w a‖^4 := by
          apply sum_congr rfl; intro n hn; dsimp only [Z]; rw [(mem_filter.mp hn).2]
        rw [s1,sum_const,nsmul_eq_mul]; gcongr; exact_mod_cast hK a
      _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (fourth x w U hu hs) (Nat.cast_nonneg _)
  calc
    _ ≤ _ := pow_le_pow_left₀ (norm_nonneg _) h0 4
    _ = V^4 * (∑ n ∈ T, Z n)^4 := by rw [mul_pow]
    _ ≤ V^4*((T.card:ℝ)^3 * ∑ n ∈ T, Z n^4) := by gcongr
    _ ≤ V^4*((T.card:ℝ)^3 * (K*(2*(Q:ℝ)*(Fintype.card ι:ℝ)^2*U^4))) := by gcongr
    _ = _ := by ring

end weighted

private lemma inverse_fiber {T : Finset ℕ} {N : ℕ} (hT : T⊆range N)
    (c : (ZMod Q)ˣ) (u : ∀ n : T, n.val.Coprime Q) (a : F) :
    ((univ:Finset T).filter fun n ↦ c.val*iv n.val (u n)=a).card ≤ N/Q+1 := by
  classical
  have hz : ∀ i j : T, c.val*iv i.val (u i)=c.val*iv j.val (u j) → i.val%Q=j.val%Q := by
    intro i j h
    let e := ZMod.unitOfCoprime i.val (u i); let f := ZMod.unitOfCoprime j.val (u j)
    have hu : c*e⁻¹=c*f⁻¹ := Units.ext h
    have huv : e=f := inv_injective (mul_left_cancel hu)
    have hc := congrArg Units.val huv
    dsimp only [e,f] at hc; simp only [ZMod.coe_unitOfCoprime] at hc
    exact (ZMod.natCast_eq_natCast_iff' ..).mp hc
  simpa only [card_range] using card_le_card_of_injOn
    (s := (univ:Finset T).filter fun n ↦ c.val*iv n.val (u n)=a) (t := range (N/Q+1))
    (fun n ↦ n.val/Q) (fun i _ ↦ mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp (hT i.property)).le)))
    (by
      intro i hi j hj hdiv; have hmod := hz i j ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
      apply Subtype.ext; change i.val / Q=j.val/Q at hdiv
      rw [← Nat.div_add_mod i.val Q,hdiv,hmod,Nat.div_add_mod])

/-- The mixed-arm exponential sum estimate for prime tags. The other arm is an arbitrary
weighted set of units up to `N`, the modulus is unrestricted (it need not be prime). -/
theorem prime_bilinear [NeZero Q] (S T : Finset ℕ) (P N : ℕ) (hq : 2*P^3<Q)
    (hS : ∀ p ∈ S, Nat.Prime p ∧ p ≠ 2 ∧ p≤P) (hT : T⊆range N)
    (c : Fˣ) (u : ∀ n:T, n.val.Coprime Q) (v : ∀ p:S, p.val.Coprime Q)
    (z : T→ℂ) (w : S→ℂ) (U V : ℝ) (hu : ∀ p, ‖w p‖ ≤ U) (hv : ∀ n, ‖z n‖ ≤ V) :
    ‖∑ n : T, ∑ p : S, z n*w p*χ (c.val * iv n.val (u n) * iv p.val (v p))‖^4 ≤
      V^4*(T.card:ℝ)^3 * ((N/Q+1:ℕ):ℝ) * (2*(Q:ℝ)*(S.card:ℝ)^2*U^4) := by
  have hs (i j k l : S) (hi : iv i.val (v i) + iv j.val (v j) = iv k.val (v k)+iv l.val (v l)) :
      (i=k∧j=l) ∨ (i=l∧j=k) := by
    have h := sidon hq (hS i i.property).1 (hS j j.property).1 (hS k k.property).1 (hS l l.property).1
        (hS i i.property).2.1 (hS i i.property).2.2 (hS j j.property).2.2 (hS k k.property).2.2 (hS l l.property).2.2 _ _ _ _ hi
    simpa only [Subtype.ext_iff] using h
  have hh := bilinear univ (fun n : T ↦ c.val*iv n.val (u n)) z (fun p : S ↦ iv p.val (v p)) w U V (N/Q+1)
    hu (fun n _ ↦ hv n) (inverse_fiber hT c u) hs
  simpa only [ft,mul_sum,← mul_assoc,card_univ,Fintype.card_coe] using hh

end Erdos970.Recip28
