import Submission.RangeEnergy31

/-! A polynomial bound for sets whose pair sums use a prescribed prime alphabet. -/

namespace Erdos126
open Finset

noncomputable abbrev exc31 (p a b : ℕ) : ℝ :=
  (((a+b).factorization p-(2*a).factorization p:ℕ):ℝ)*Real.log p

private theorem logFactors31 {S : Finset ℕ} {m : ℕ} (hm : m.primeFactors ⊆ S) :
    (∑ p∈S, (m.factorization p:ℝ)*Real.log p) = Real.log m := by
  rw [Real.log_nat_eq_sum_factorization]; symm
  exact Finsupp.sum_of_support_subset _ hm _ (by simp)

private theorem logFactors_le31 (S : Finset ℕ) (m : ℕ) :
    (∑ p∈S, (m.factorization p:ℝ)*Real.log p) ≤ Real.log m := by
  rw [← logFactors31 (S:=S∪m.primeFactors) subset_union_right]
  exact sum_le_sum_of_subset_of_nonneg subset_union_left (by intros; positivity)

private theorem sign31 {a b : ℕ} {S : Finset ℕ} (hne : a≠b) (hs : (a+b).primeFactors ⊆ S) :
    ∑ p∈S, pE31 p (a,b) ≤ 0 := by
  simp only [pE31,sub_mul,sum_sub_distrib,sub_nonpos]
  rw [logFactors31 hs]
  refine (logFactors_le31 S (Nat.dist a b)).trans (Real.log_le_log ?_ ?_)
  · exact_mod_cast Nat.dist_pos_of_ne hne
  · exact_mod_cast (show Nat.dist a b ≤ a+b by unfold Nat.dist; omega)

/-- Dividing `a+b` by its common part with `2a` loses at most half of the
logarithmic height, since the resulting quotient is at least two. -/
private theorem witness31 {a b : ℕ} {S : Finset ℕ} (ha : 0<a) (hb : 0<b) (hne : a≠b)
    (hs : (a+b).primeFactors ⊆ S) : ∃p∈S, h31 a b ≤ 2*S.card*exc31 p a b := by
  let g := a.gcd b
  let d := (2*a).gcd (a+b)
  let q := (a+b)/d
  have hg : 0<g := Nat.gcd_pos_of_pos_left b ha
  have hd : d ≤ 2*g := by
    apply Nat.le_of_dvd (by omega)
    simpa only [Nat.gcd_mul_left, Nat.gcd_self_add_right, g, d] using
      Nat.gcd_dvd_gcd_mul_left_right (2*a) (a+b) 2
  have hga : g ≤ a := Nat.gcd_le_left b ha
  have hgb : g ≤ b := Nat.gcd_le_right a hb
  have he : q*d = a+b := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have hq : 2 ≤ q := by
    by_contra! h
    have := Nat.mul_le_mul_right d (show q ≤ 1 by omega)
    omega
  have hr : a+b ≤ q^2*g := by
    calc a+b = q*d := he.symm
         _ ≤ q*(2*g) := Nat.mul_le_mul_left q hd
         _ ≤ q^2*g := by nlinarith [Nat.mul_le_mul_left (q*g) hq]
  have hlo : h31 a b ≤ 2*Real.log q := by
    rw [h31, ← show Real.log ((q:ℝ)^2) = 2*Real.log q by rw [Real.log_pow]; norm_num]
    apply Real.log_le_log (by positivity)
    apply (div_le_iff₀ (show 0<(g:ℝ) by exact_mod_cast hg)).mpr
    exact_mod_cast hr
  have hfac (p:ℕ) : q.factorization p = (a+b).factorization p - (2*a).factorization p := by
    dsimp [q,d]
    rw [Nat.factorization_div (Nat.gcd_dvd_right ..),Nat.factorization_gcd (by omega) (by omega),
      Finsupp.tsub_apply,Finsupp.inf_apply]; omega
  have hsub : q.primeFactors ⊆ S := (Nat.primeFactors_mono (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right ..))
    (show a+b ≠ 0 by omega)).trans hs
  obtain ⟨p,hp,hdp⟩ := Nat.exists_prime_and_dvd (show q ≠ 1 by omega)
  have hnp : S.Nonempty := ⟨p, hsub (Nat.mem_primeFactors.mpr ⟨hp,hdp,by omega⟩)⟩
  obtain ⟨r,hrS,hm⟩ := S.exists_max_image (fun r => exc31 r a b) hnp
  have hh := S.sum_le_card_nsmul _ _ hm
  have hz := logFactors31 hsub
  simp_rw [hfac] at hz
  refine ⟨r,hrS,?_⟩
  rw [←hz] at hlo; rw [nsmul_eq_mul] at hh
  change h31 a b ≤ 2*∑ p∈S, exc31 p a b at hlo
  linarith

private theorem cell31 {A B S : Finset ℕ} {a p : ℕ} {T D : ℝ} (ha : a∈A) (hp : p∈S)
    (hsub : B⊆A) (hT : 0<T) (hD : 0 ≤ D) (hpos : ∀x∈A,0<x) (hpr : ∀p∈S,p.Prime)
    (hbd : ∀x∈A,∀y∈A,h31 x y ≤ D) (hS : ∀x∈A,∀y∈A,x≠y → (x+y).primeFactors⊆S)
    (hboost : ∀x∈B, T ≤ exc31 p a x) :
    (B.card : ℝ)*T ≤ T + (S.card:ℝ)*(2*D) := by
  classical
  let E (q : ℕ) : ℝ := ∑ z ∈ B.offDiag, pE31 q z
  have hsum : ∑ q∈S,E q ≤ 0 := by
    dsimp [E]; rw [sum_comm]; apply sum_nonpos; intro ⟨b,c⟩ hbc
    obtain ⟨hb,hc,hn⟩ := mem_offDiag.mp hbc
    exact sign31 hn (hS _ (hsub hb) _ (hsub hc) hn)
  have hstamp (z) (hz : z ∈ B.offDiag) : T ≤ pE31 p z := by
    obtain ⟨b,c⟩ := z; obtain ⟨hb,hc,hne⟩ := mem_offDiag.mp hz
    exact opp_trans31 (hpr _ hp) (hpos _ ha) (hpos _ (hsub hb)) hne hT (hboost _ hb) (hboost _ hc)
  have hnum : (B.offDiag.card:ℝ) = (B.card:ℝ)*B.card-B.card := by
    rw [offDiag_card,Nat.cast_sub (Nat.le_mul_self _),Nat.cast_mul]
  have hep : ((B.card:ℝ)*B.card-B.card)*T ≤ E p := by
    rw [←hnum]; simpa only [sum_const,nsmul_eq_mul] using sum_le_sum hstamp
  have heo : -((S.card:ℝ)*B.card*(2*D)) ≤ ∑ q∈S.erase p,E q := by
    have hcard : ((S.erase p).card:ℝ) ≤ S.card := by exact_mod_cast Finset.card_erase_le
    calc -((S.card:ℝ)*B.card*(2*D)) ≤ -(((S.erase p).card:ℝ)*B.card*(2*D)) := by gcongr
         _ = ∑ _q∈S.erase p,-(B.card:ℝ)*(2*D) := by simp;ring
         _ ≤ _ := sum_le_sum fun q hq => prime_energy31 (hpr _ (Finset.mem_of_mem_erase hq)) hD
           (fun b hb => hpos _ (hsub hb)) (fun b hb c hc => hbd _ (hsub hb) _ (hsub hc))
  by_cases hz : B.card=0
  · simp only [hz,Nat.cast_zero,zero_mul]; positivity
  have hbp : 0 < (B.card:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
  apply (mul_le_mul_iff_right₀ hbp).mp
  have heq := Finset.sum_erase_add S E hp
  linarith only [hep,heo,heq,hsum]

theorem clique31 (A S : Finset ℕ) (hpos : ∀a∈A,0<a) (hpr : ∀p∈S,p.Prime)
    (hS : ∀a∈A,∀b∈A,a≠b → (a+b).primeFactors⊆S) :
    A.card ≤ 18 * (S.card+1)^3 := by
  classical
  by_cases hn : 1 < A.card
  · obtain ⟨D,hD,hbd,P,hPA,hpc,hdiam⟩ := diameter_h31 hpos hn
    obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp hn
    obtain ⟨q,hq,_⟩ := witness31 (hpos _ hx) (hpos _ hy) hxy (hS _ hx _ hy hxy)
    have hs : 0 < (S.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨q,hq⟩)
    have hd : 0 < D := (Real.log_pos (by norm_num : (1:ℝ)<2)).trans_le hD
    let T := D / (4*(S.card:ℝ))
    have ht : 0 < T := by dsimp [T]; positivity
    let B (i : ℕ × ℕ) := A.filter fun b => T ≤ exc31 i.2 i.1 b
    have hin : A ⊆ (P ×ˢ S).biUnion B := by
      intro b hb
      obtain ⟨a,ha,hab,hfar⟩ := hdiam _ hb
      obtain ⟨p,hp,hp'⟩ := witness31 (hpos _ (hPA ha)) (hpos _ hb) hab (hS _ (hPA ha) _ hb hab)
      apply mem_biUnion.mpr
      refine ⟨(a,p),mem_product.mpr ⟨ha,hp⟩,mem_filter.mpr ⟨hb,?_⟩⟩
      apply (div_le_iff₀ (by positivity : 0 < 4*(S.card:ℝ))).mpr
      nlinarith only [hfar,hp']
    have hcells (i) (hi : i∈P ×ˢ S) : (B i).card ≤ 1 + 8*S.card^2 := by
      obtain ⟨a,p⟩ := i; obtain ⟨ha,hp⟩ := mem_product.mp hi
      have h := cell31 (hPA ha) hp (filter_subset .. : B (a,p) ⊆ A) ht hd.le hpos hpr hbd hS
        (fun b hb => (mem_filter.mp hb).2)
      have hc : ((B (a,p)).card:ℝ) ≤ 1+8*(S.card:ℝ)^2 := by
        apply (mul_le_mul_iff_left₀ ht).mp
        have e : (1+8*(S.card:ℝ)^2)*T=T+ S.card*(2*D) := by
          dsimp [T]; field_simp; ring
        rw [e]; exact h
      exact_mod_cast hc
    have hc := (Finset.card_le_card hin).trans Finset.card_biUnion_le
    have hsum := sum_le_sum hcells
    simp only [sum_const, card_product, nsmul_eq_mul] at hsum
    have himp := Nat.mul_le_mul_right (1+8*S.card^2) (Nat.mul_le_mul_right S.card hpc)
    nlinarith only [hc,hsum,himp]
  · have hpow : 1 ≤ (S.card+1)^3 := Nat.pow_pos (Nat.succ_pos _) 
    omega

end Erdos126
