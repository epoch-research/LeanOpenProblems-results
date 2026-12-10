import Submission.Proof.SparseCore18

/-! A quantitative second-moment bound for mesoprime tags on natural rough interval arms. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Brun18.MesoVar
open Finset SparseCore
noncomputable section

/-- Arbitrary accuracy parameter in the true interval factorial moment. -/
lemma factorial_error (a : ℤ) (H b s : ℕ) {S A : Finset ℕ} (hb : 0<b)
    (hS : ∀ p∈S, p.Prime ∧ p≤b) (hA : ∀ p∈A,p.Prime) (hSA : Disjoint S A) (j : ℕ) :
    |actual a H S A j - (H:ℝ)*vol S recp*es A recp j| ≤
    (H:ℝ)*vol S recp*relerr s*es A recp j + (A.card:ℝ)^j*cost b s := by
  rw [actual_eq a H S A hA j, esPc]
  simp only [mul_sum, ←sum_sub_distrib]
  calc
    _ ≤ ∑ T∈A.powersetCard j, |obs a H (∏p∈T,p) S - (H:ℝ)*vol S recp*(∏p∈T,recp p)| :=
      abs_sum_le_sum_abs ..
    _ ≤ ∑ T∈A.powersetCard j, ((H:ℝ)*vol S recp*relerr s*(∏p∈T, recp p) + cost b s) := by
      apply sum_le_sum; intro T ht
      have hT := (mem_powersetCard.mp ht).1
      have hp := fun p hp ↦ hA p (hT hp)
      have hmod : (∏p∈T,p) ≠ 0 := ne_of_gt (prod_pos fun p hg ↦ (hp p hg).pos)
      have hcop : ∀ p∈S, p.Coprime (∏q∈T,q) := fun p hg ↦ Nat.Coprime.prod_right fun q hq ↦
        (Nat.coprime_primes (hS p hg).1 (hp q hq)).mpr (by rintro rfl; exact disjoint_left.mp hSA hg (hT hq))
      have h := fundamental a H b s hb S hS _ hmod hcop
      have hid : ((H:ℝ)/(∏p∈T,p : ℕ))*vol S recp = (H:ℝ)*vol S recp*(∏p∈T,recp p) := by
        simp only [Nat.cast_prod, div_eq_mul_inv, Finset.prod_inv_distrib,recp]; ring
      rw [hid] at h
      calc _ ≤ _ := h
           _ = _ := by ring
    _ ≤ _ := by
      simp only [sum_add_distrib,sum_const,nsmul_eq_mul,card_powersetCard]
      apply add_le_add le_rfl
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_pow A.card j) (by unfold cost; positivity)

def load (A : Finset ℕ) (x : ℤ) : ℕ := (A.filter fun p ↦ p ∣ x.natAbs).card
def mass (A : Finset ℕ) : ℝ := ∑ p∈A,recp p
def low (a : ℤ) (H : ℕ) (S A : Finset ℕ) : Finset ℤ := (Ico a (a+H)).filter fun x ↦
  (∀p∈S, ¬p∣x.natAbs) ∧ (load A x : ℝ) ≤ mass A / 2

lemma load_eq (x : ℤ) (A : Finset ℕ) : (load A x:ℝ) = es A (hit x) 1 := by
  simp [load,esOne,hit,sum_boole]

private lemma hit_sq (x : ℤ) (p : ℕ) : hit x p ^ 2 = hit x p := by
  unfold hit; split_ifs <;> norm_num

lemma low_variance (a : ℤ) (H : ℕ) (S A : Finset ℕ) :
    ((low a H S A).card:ℝ)*(mass A)^2 ≤ 4 *
      (2*actual a H S A 2 + actual a H S A 1 -2*mass A*actual a H S A 1+
         mass A^2 * actual a H S A 0) := by
  let I := Ico a (a+H)
  let c := mass A
  have hc : 0≤c := sum_nonneg fun p _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)
  have hid (x : ℤ) : (load A x:ℝ)^2 = 2*es A (hit x) 2 + es A (hit x) 1 := by
    have hh := esTwo A (hit x)
    rw [load_eq,esOne]; simp_rw [hit_sq] at hh; linarith
  let M (x : ℤ) := val x 1 S * ((load A x:ℝ)-c)^2
  have hn (x:ℤ) : 0≤M x := by dsimp only [M]; apply mul_nonneg _ (sq_nonneg _); unfold val; split_ifs <;> norm_num
  have hlow : ((low a H S A).card:ℝ)*c^2 ≤ 4*∑x∈I,M x := calc
    _ = ∑ _x∈low a H S A, c^2 := by simp
    _ ≤ ∑ x∈low a H S A, 4*M x := by
      apply sum_le_sum; intro x hx
      have hcond := (mem_filter.mp hx).2
      have hval : val x 1 S=1 := by simp [val]; exact hcond.1
      have hgap : 0 ≤ c-2*(load A x:ℝ) := by linarith [show (load A x:ℝ)≤c/2 from hcond.2]
      dsimp only [M]; rw [hval,one_mul]
      nlinarith [mul_nonneg hgap (show 0 ≤ 3*c-2*(load A x:ℝ) by linarith)]
    _ ≤ ∑ x∈I,4*M x := sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun x _ _ ↦ by positivity [hn x])
    _ = _ := by rw [mul_sum]
  have hm : ∑x∈I,M x= 2*actual a H S A 2 + actual a H S A 1 -2*c*actual a H S A 1+c^2*actual a H S A 0 := by
    unfold actual
    simp only [mul_sum,←sum_sub_distrib,←sum_add_distrib]
    apply sum_congr rfl; intro x _
    dsimp only [M]; rw [es_zero,←load_eq]
    have h2 := hid x
    rw [←load_eq] at h2
    linear_combination val x 1 S * h2
  simpa only [hm] using hlow

/-- Number of actual `W`-rough arm elements bearing at most half the harmonic mean
of tags, with all finite interval, truncation and diagonal errors retained. -/
theorem low_bound (a : ℤ) (H b s : ℕ) {S A : Finset ℕ} (hb : 0<b)
    (hS : ∀ p∈S,p.Prime ∧ p≤b) (hA : ∀ p∈A,p.Prime) (hSA : Disjoint S A) (hc1 : 1 ≤ mass A) :
    ((low a H S A).card:ℝ)*(mass A)^2 ≤
      ((H:ℝ)*vol S recp)*(4*mass A+20*relerr s*mass A^2) + 24*cost b s*(A.card+1 : ℝ)^2 := by
  let c := mass A
  let M := (H:ℝ)*vol S recp
  let δ := relerr s
  let K := cost b s
  let n : ℝ := A.card
  have hδ : 0≤δ := by dsimp [δ,relerr]; positivity
  have hK : 0≤K := by dsimp [K,cost]; positivity
  have hM : 0≤M := mul_nonneg (Nat.cast_nonneg _) (vol_nonneg fun p hp ↦ by linarith [(recp_small (hS p hp).1).2])
  change 1≤c at hc1
  have hc : 0≤c := zero_le_one.trans hc1
  have hn : 0≤n := Nat.cast_nonneg _
  have hcn : c≤n := by
    calc c ≤ ∑ _p∈A,(1:ℝ) := sum_le_sum fun p hp ↦ by linarith [(recp_small (hA p hp)).2]
         _ = _ := by simp [n]
  have h0 := (abs_le.mp (factorial_error a H b s hb hS hA hSA 0)).2
  have h1 := abs_le.mp (factorial_error a H b s hb hS hA hSA 1)
  have h2 := (abs_le.mp (factorial_error a H b s hb hS hA hSA 2)).2
  have hE : es A recp 1 = c := esOne ..
  simp only [es_zero,mul_one,pow_zero,one_mul] at h0
  simp only [hE,pow_one] at h1
  change actual a H S A 0-M ≤ M*δ+K at h0
  change -(M*δ*c+n*K) ≤ actual a H S A 1 - M*c ∧ actual a H S A 1 - M*c ≤ M*δ*c+n*K at h1
  change actual a H S A 2-M*es A recp 2 ≤ M*δ*es A recp 2+n^2*K at h2
  have he2 : 2*es A recp 2 ≤ c^2 := by
    rw [esTwo]; exact sub_le_self _ (sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hbound : 2*actual a H S A 2 ≤ M*c^2+M*δ*c^2+2*n^2*K := by
    linarith only [h2,mul_le_mul_of_nonneg_left he2 hM, mul_le_mul_of_nonneg_left he2 (mul_nonneg hM hδ)]
  have hlow1 := mul_le_mul_of_nonneg_left h1.1 hc
  have hu0 := mul_le_mul_of_nonneg_left h0 (sq_nonneg c)
  have hd : M*δ*c ≤ M*δ*c^2 := mul_le_mul_of_nonneg_left (by nlinarith only [hc1,sq_nonneg (c-1)]) (mul_nonneg hM hδ)
  have hcost : K*(2*n^2+n+2*c*n+c^2) ≤ 6*K*(n+1)^2 := by
    rw [show 6*K*(n+1)^2=K*(6*(n+1)^2) by ring]
    apply mul_le_mul_of_nonneg_left _ hK
    nlinarith only [mul_le_mul_of_nonneg_right hcn hn, pow_le_pow_left₀ hc hcn 2,hn,sq_nonneg n]
  have hl := low_variance a H S A
  change ((low a H S A).card:ℝ)*c^2 ≤ 4*(2*actual a H S A 2+actual a H S A 1-2*c*actual a H S A 1+c^2*actual a H S A 0) at hl
  change _ ≤ M*(4*c+20*δ*c^2)+24*K*(n+1)^2
  linarith only [hl,hu0,hlow1,hbound,h1.2,hcost,hd]

/-- Appropriate natural interval population, with no assumption on the squarefreeness
of its elements. -/
def rough (a : ℤ) (H : ℕ) (S : Finset ℕ) : Finset ℤ :=
  (Ico a (a+H)).filter fun x ↦ ∀p∈S,¬p∣x.natAbs

lemma obs_rough (a : ℤ) (H : ℕ) (S : Finset ℕ) : obs a H 1 S=(rough a H S).card := by
  simp only [obs,val,one_dvd,true_and,sum_boole,rough]

/-- Useful finite asymptotic interface, with the precision `s` chosen before every
arithmetic input. A power-sized interval beats the polynomial-in-`b` condition even
for subpower-sized tag families. -/
theorem relative (ε : ℝ) (he : 0<ε) (he1 : ε≤1) :
    ∃ s : ℕ, ∀ (a:ℤ) (H b:ℕ), ∀ (S A:Finset ℕ), 0<b →
      (∀ p∈S,p.Prime ∧ p≤b) → (∀p∈A,p.Prime) → Disjoint S A →
      32 ≤ ε*mass A → 200*cost b s*((A.card:ℝ)+1)^2 ≤ ε*(H*vol S recp) →
      ((low a H S A).card:ℝ) ≤ ε*(rough a H S).card := by
  obtain ⟨s,hs⟩ := exists_nat_gt (100/ε)
  have hδ : relerr s ≤ ε/100 := by
    unfold relerr
    have hp : (s:ℝ)≤(2:ℝ)^(12*s+2) := by
      exact_mod_cast (show s<2^s from Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by decide : 1≤2) (by omega : s≤12*s+2))
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<100),div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [(div_lt_iff₀ he).mp hs, mul_le_mul_of_nonneg_left hp he.le]
  have hδ0 : 0≤relerr s := by unfold relerr; positivity
  refine ⟨s,?_⟩
  intro a H b S A hb hS hA hSA hm hbudget
  let c := mass A
  let M : ℝ := H*vol S recp
  let K := cost b s
  let E := K*((A.card:ℝ)+1)^2
  change 32 ≤ ε*c at hm
  change 200*K*((A.card:ℝ)+1)^2 ≤ ε*M at hbudget
  have hc : 1≤c := by
    by_contra! hn
    linarith only [mul_lt_mul_of_pos_left hn he, hm,he1]
  have hM : 0≤M := mul_nonneg (by positivity) (vol_nonneg fun p hp ↦ by linarith [(recp_small (hS p hp).1).2])
  have hK : 0≤K := by unfold K cost; positivity
  have hE : K≤E := by
    dsimp only [E]; nth_rw 1 [←mul_one K]; apply mul_le_mul_of_nonneg_left _ hK
    nlinarith only [sq_nonneg (A.card:ℝ),Nat.cast_nonneg (α:=ℝ) A.card]
  have hrough := (abs_le.mp (fundamental a H b s hb S hS 1 one_ne_zero (by simp))).1
  simp only [Nat.cast_one,div_one,obs_rough] at hrough
  change -(M*relerr s+K) ≤ (rough a H S).card-M at hrough
  have hbase : M/2≤(rough a H S).card := by
    have hd := mul_le_mul_of_nonneg_left (show relerr s≤1/4 by linarith only [he1,hδ]) hM
    have hk : 200*E ≤ M := (show 200*E≤ε*M by simpa [E,mul_assoc] using hbudget).trans
      ((mul_le_mul_of_nonneg_right he1 hM).trans_eq (one_mul M))
    linarith only [hrough,hE,hd,hk,hK]
  have hl := low_bound a H b s hb hS hA hSA hc
  change ((low a H S A).card:ℝ)*c^2 ≤ M*(4*c+20*relerr s*c^2)+24*K*((A.card:ℝ)+1)^2 at hl
  have hc2 : 0<c^2 := sq_pos_of_pos (by linarith)
  have hlin : 4*c≤ε*c^2/8 := by nlinarith only [mul_le_mul_of_nonneg_right hm (show 0≤c by linarith)]
  have hquad := mul_le_mul_of_nonneg_right hδ hc2.le
  have hconst : ε*M ≤ ε*M*c^2 := by
    nth_rw 1 [←mul_one (ε*M)]; gcongr; nlinarith only [hc,sq_nonneg (c-1)]
  suffices (low a H S A).card ≤ ε*(M/2) from this.trans (mul_le_mul_of_nonneg_left hbase he.le)
  apply le_of_mul_le_mul_right _ hc2
  linarith only [hl,mul_le_mul_of_nonneg_left hlin hM, mul_le_mul_of_nonneg_left hquad hM,hconst,hbudget, mul_nonneg (mul_nonneg he.le hM) hc2.le]

/-- When the tag harmonic sum diverges, intervals which dominate every fixed power of
the small-prime cutoff times the squared tag cardinality have a vanishing proportion
of undertagged vertices relative to the *actual rough population*. -/
theorem eventually_rare {ι : Type*} {F : Filter ι} (a : ι → ℤ) (H b : ι → ℕ)
    (S A : ι → Finset ℕ) (hb : ∀ i,0<b i) (hS : ∀ i, ∀p∈S i,p.Prime ∧ p≤b i)
    (hA : ∀ i,∀p∈A i,p.Prime) (hSA : ∀i,Disjoint (S i) (A i))
    (hμ : Filter.Tendsto (fun i ↦ mass (A i)) F Filter.atTop)
    (hg : ∀ (r:ℕ) (C:ℝ),∀ᶠ i in F,
      C*((b i:ℝ)+1)^r * (((A i).card:ℝ)+1)^2 ≤ (H i:ℝ))
    (ε:ℝ) (he : 0<ε) : ∀ᶠ i in F, ((low (a i) (H i) (S i) (A i)).card:ℝ) ≤
      ε*(rough (a i) (H i) (S i)).card := by
  let e := min ε 1
  have he0 : 0<e := lt_min he zero_lt_one
  obtain ⟨s,hs⟩ := relative e he0 (min_le_right ..)
  filter_upwards [Filter.tendsto_atTop.mp hμ (32/e),hg (64*(s+2)+1) (200/e)] with i hi hprice
  apply le_trans _ (mul_le_mul_of_nonneg_right (min_le_left ε 1) (by positivity))
  apply hs (a i) (H i) (b i) (S i) (A i) (hb i) (hS i) (hA i) (hSA i) (by linarith only [(div_le_iff₀ he0).mp hi])
  have hSc : (S i).card≤b i := by
    have : S i ⊆ Ioc 0 (b i) := fun p hp ↦ mem_Ioc.mpr ⟨(hS i p hp).1.pos,(hS i p hp).2⟩
    exact (card_le_card this).trans_eq (by simp)
  have hV : 1/((b i:ℝ)+1) ≤ vol (S i) recp := le_trans (by gcongr : 1/((b i:ℝ)+1) ≤ 1/(((S i).card:ℝ)+1))
    (density_card _ (fun p hp ↦ (hS i p hp).1.two_le))
  have hk : cost (b i) s ≤ ((b i:ℝ)+1)^(64*(s+2)) := by unfold cost; gcongr; linarith
  have hbig := mul_le_mul_of_nonneg_left hprice he0.le
  have halg : 200*((b i:ℝ)+1)^(64*(s+2)+1)*(((A i).card:ℝ)+1)^2 ≤ e*H i := by
    calc _ = e*(200/e*((b i:ℝ)+1)^(64*(s+2)+1)*(((A i).card:ℝ)+1)^2) := by field_simp [he0.ne']
         _ ≤ _ := hbig
  have hx : 200*((b i:ℝ)+1)^(64*(s+2))*(((A i).card:ℝ)+1)^2 ≤ e*H i/((b i:ℝ)+1) := by
    rw [le_div_iff₀ (by positivity)]; rw [pow_succ] at halg; linarith only [halg]
  calc
    _ ≤ 200*((b i:ℝ)+1)^(64*(s+2))*(((A i).card:ℝ)+1)^2 := by gcongr
    _ ≤ _ := hx.trans (by
      have hv' := mul_le_mul_of_nonneg_left hV (mul_nonneg he0.le (Nat.cast_nonneg (H i)))
      calc _ = (e * H i) * (1/((b i:ℝ)+1)) := by ring
           _ ≤ _ := hv'.trans_eq (by ring))

end
end Brun18.MesoVar
#print axioms Brun18.MesoVar.eventually_rare
