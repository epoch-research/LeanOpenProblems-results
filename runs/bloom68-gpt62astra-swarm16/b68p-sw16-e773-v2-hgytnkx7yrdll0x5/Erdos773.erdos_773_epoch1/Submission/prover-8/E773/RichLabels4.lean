import Submission.E773.GapEnergy4

/-! # Extraction of rich, separated, low-energy ternary labels

At the natural scales `N = Y² H`, the differentiated sum has mass at least
`N/(32 K⁴)`. We count (rather than weight) the exceptional labels before
restricting the height, keeping an arbitrary signed physical gap in the
intact heavy derivative. -/
noncomputable section
namespace E773.RichLabels
open Finset GapEnergy

def cost (K : ℕ) : ℕ := 2^20 * K^5

def Good (Y K : ℕ) (f : Wave) (S : ℕ → ℕ → ℤ → ℂ) (t : Triple) : Prop :=
  t.1 ∈ palette Y ∧ t.2.1 ∈ palette Y ∧ t.1 ≠ t.2.1 ∧
  t.2.2 ∈ intBox (8*gapH Y) ∧ t.2.2 ≠ 0 ∧
  Y ≤ cost K * Nat.dist t.1 t.2.1 ∧
  E Y f (gap3 2 t) ≤ (cost K:ℝ) ∧ 1/(cost K:ℝ) ≤ (S t.1 t.2.1 t.2.2).re

private def axes (Y : ℕ) := (palette Y ×ˢ palette Y).filter fun p => p.2 ≠ p.1
private def labels (Y : ℕ) : Finset Triple :=
  ((axes Y) ×ˢ intBox (8*gapH Y)).map (Equiv.prodAssoc ℕ ℕ ℤ).toEmbedding
private lemma in_axes {Y m n : ℕ} : (m,n) ∈ axes Y ↔ m∈palette Y ∧ n∈palette Y ∧ m≠n := by
  simp only [axes,mem_filter,mem_product]; tauto
private lemma in_labels {Y : ℕ} {t : Triple} : t ∈ labels Y ↔
    t.1∈palette Y ∧ t.2.1∈palette Y ∧ t.1≠t.2.1 ∧ t.2.2∈intBox (8*gapH Y) := by
  obtain ⟨m,n,d⟩ := t
  constructor
  · rintro hmem; obtain ⟨⟨⟨a,b⟩,c⟩,h,e⟩ := mem_map.mp hmem
    change (a,b,c)=(m,n,d) at e; cases e
    obtain ⟨hab,hc⟩ := mem_product.mp h
    obtain ⟨ha,hb,hne⟩ := in_axes.mp hab
    exact ⟨ha,hb,hne,hc⟩
  · rintro ⟨hm,hn,hne,hd⟩; exact mem_map.mpr ⟨((m,n),d),mk_mem_product (in_axes.mpr ⟨hm,hn,hne⟩) hd,rfl⟩

private lemma axes_sum {M : Type*} [AddCommMonoid M] (Y : ℕ) (F : ℕ → ℕ → M) :
    ∑ p ∈ axes Y, F p.1 p.2 = ∑ m ∈ palette Y, ∑ n ∈ (palette Y).erase m, F m n := by
  simp only [axes,sum_filter,sum_product,←filter_ne',sum_filter]

private lemma labels_sum {M : Type*} [AddCommMonoid M] (Y : ℕ) (S : Triple → M) :
    ∑ t ∈ labels Y, S t = ∑ p ∈ axes Y, ∑ d ∈ intBox (8*gapH Y), S (p.1,p.2,d) := by
  rw [labels,sum_map,sum_product]; rfl

private lemma scale (Y : ℕ) : rootN Y = Y^2 * gapH Y := by
  rw [rootN,gapH,←pow_add]
private lemma le_H (Y : ℕ) : Y ≤ gapH Y := Nat.le_pow (by decide)
private lemma pal_cap {Y : ℕ} (hy : 0<Y) : (palette Y).card ≤ 2*Y := by
  calc (palette Y).card ≤ (Icc 0 Y).card := card_filter_le ..
       _ ≤ _ := by rw [Nat.card_Icc]; omega
private lemma axes_card {Y : ℕ} : (axes Y).card ≤ (palette Y).card^2 := by
  exact (card_filter_le ..).trans_eq (by rw [card_product,pow_two])
private lemma box_card (b : ℕ) : (intBox b).card = 2*b+1 := by
  rw [intBox,Int.card_Icc]; omega
private lemma d_cap {Y : ℕ} (hy : 0<Y) : (intBox (8*gapH Y)).card ≤ 17*gapH Y := by
  rw [box_card]; have := le_H Y; omega
private lemma labels_cap {Y : ℕ} (hy : 0<Y) : (labels Y).card ≤ 68*rootN Y := by
  rw [labels,card_map,card_product,scale]; calc
    _ ≤ (2*Y)^2 * (17*gapH Y) := by gcongr; exact axes_card.trans (Nat.pow_le_pow_left (pal_cap hy) _); exact d_cap hy
    _ = _ := by ring

private lemma zero_cap {Y B : ℕ} (hb : 0<B) (hY : B≤Y) :
    ((labels Y).filter (fun t => t.2.2=0)).card*B ≤ 4*rootN Y := by
  have inj : ((labels Y).filter (fun t => t.2.2=0)).card ≤ (axes Y).card := by
    apply card_le_card_of_injOn (fun t => (t.1,t.2.1))
    · intro t ht; obtain ⟨a,b,c,_⟩ := in_labels.mp (mem_filter.mp ht).1
      exact in_axes.mpr ⟨a,b,c⟩
    · rintro ⟨m,n,d⟩ h ⟨m',n',d'⟩ h' e
      have ed := (mem_filter.mp h).2; have ed' := (mem_filter.mp h').2
      cases e; simp_all
  calc _ ≤ (2*Y)^2*gapH Y := Nat.mul_le_mul (inj.trans (axes_card.trans (Nat.pow_le_pow_left (pal_cap (hb.trans_le hY)) _))) (hY.trans (le_H _))
       _ = _ := by rw [scale]; ring

private lemma near_cap {Y B : ℕ} (hb : 0<B) (hY : B≤Y) :
    ((labels Y).filter (fun t => B*Nat.dist t.1 t.2.1 < Y)).card*B ≤ 102*rootN Y := by
  let D := intBox (8*gapH Y)
  let C := (palette Y) ×ˢ (intBox (Y/B) ×ˢ D)
  let encode (t : Triple) : ℕ × ℤ × ℤ := (t.1,(t.1:ℤ)-t.2.1,t.2.2)
  have hi : ((labels Y).filter (fun t => B*Nat.dist t.1 t.2.1<Y)).card ≤ C.card := by
    apply card_le_card_of_injOn encode
    · intro t ht
      obtain ⟨hl,hs⟩ := mem_filter.mp ht
      obtain ⟨hm,_,_,hd⟩ := in_labels.mp hl
      have hdist : Nat.dist t.1 t.2.1 ≤ Y/B := (Nat.le_div_iff_mul_le hb).mpr (by simpa only [mul_comm] using hs.le)
      have hz : |(t.1:ℤ)-t.2.1| ≤ ((Y/B:ℕ):ℤ) := by
        simp only [Nat.dist] at hdist; rw [abs_le]; omega
      exact mk_mem_product hm (mk_mem_product (mem_Icc.mpr (abs_le.mp hz)) hd)
    · rintro ⟨m,n,d⟩ _ ⟨m',n',d'⟩ _ e
      change (m,(m:ℤ)-n,d)=(m',(m':ℤ)-n',d') at e
      simp only [Prod.mk.injEq] at e ⊢; omega
  have hB : (intBox (Y/B)).card * B ≤ 3*Y := by
    rw [box_card,add_mul,mul_assoc,mul_comm (Y/B),one_mul]; have := Nat.mul_div_le Y B; omega
  have hc : C.card*B ≤ _ := calc
    C.card*B = (palette Y).card * ((intBox (Y/B)).card*B) * D.card := by dsimp [C]; simp only [card_product]; ring
    _ ≤ (2*Y)*(3*Y)*(17*gapH Y) := Nat.mul_le_mul (Nat.mul_le_mul (pal_cap (hb.trans_le hY)) hB) (d_cap (hb.trans_le hY))
    _ = 102*rootN Y := by rw [scale]; ring
  exact (Nat.mul_le_mul_right B hi).trans hc


-- Convert an aggregate starred response to unnormalized signed ternary mass.
private theorem mass_lower {Y K : ℕ} (hK : 0<K) (hH : 64*K≤gapH Y) (hY : 0<Y)
    (hP : Y ≤ K*(palette Y).card)
    (A R : ℕ → ℕ → ℂ) (S : ℕ → ℕ → ℤ → ℂ)
    (hresp : (1/(K:ℝ))*((palette Y).card:ℝ)^2 ≤ ∑ m ∈ palette Y, ∑ n ∈ (palette Y).erase m, ‖A m n‖)
    (hstar : ∀ m∈palette Y, ∀ n∈palette Y, m≠n → ‖A m n-R m n‖ ≤ 32/(gapH Y:ℝ))
    (hdiff : ∀ m∈palette Y, ∀ n∈palette Y, m≠n → ‖R m n‖^2 ≤ 8/(gapH Y:ℝ)*(∑ d ∈ intBox (8*gapH Y), (S m n d).re)) :
    (rootN Y:ℝ) ≤ 32*(K:ℝ)^4*(∑ t ∈ labels Y, (S t.1 t.2.1 t.2.2).re) := by
  let P : ℝ := (palette Y).card
  let a (t : ℕ × ℕ) := ‖A t.1 t.2‖
  let r (t : ℕ × ℕ) := ‖R t.1 t.2‖
  let sr := ∑ p ∈ axes Y, r p
  let qr := ∑ p ∈ axes Y, (r p)^2
  let ss := ∑ t ∈ labels Y, (S t.1 t.2.1 t.2.2).re
  have hk : 0<(K:ℝ) := by exact_mod_cast hK
  have hh : 0<(gapH Y:ℝ) := by exact_mod_cast hY.trans_le (le_H Y)
  have hn : (Y:ℝ)≤(K:ℝ)*P := by dsimp only [P]; exact_mod_cast hP
  have hp : 0<P := by by_contra! hp; have := mul_nonpos_of_nonneg_of_nonpos hk.le hp; linarith [show (0:ℝ)<Y by exact_mod_cast hY]
  have hc : ((axes Y).card:ℝ) ≤ P^2 := by dsimp only [P]; exact_mod_cast axes_card
  have hal : (1/(K:ℝ))*P^2 ≤ ∑ p ∈ axes Y, a p := by rw [←axes_sum Y (fun m n => ‖A m n‖)] at hresp; exact hresp
  have herr : 32/(gapH Y:ℝ) ≤ 1/(2*(K:ℝ)) := by
    rw [div_le_div_iff₀ hh (by positivity)]; linarith only [show 64*(K:ℝ)≤gapH Y by exact_mod_cast hH]
  have hr : (∑ p ∈ axes Y, a p) ≤ sr + ((axes Y).card:ℝ)/(2*(K:ℝ)) := by
    calc _ ≤ ∑ p ∈ axes Y, (r p+1/(2*(K:ℝ))) := by
           apply sum_le_sum; intro p h
           obtain ⟨hm,hn,hne⟩ := in_axes.mp h
           exact (norm_le_insert' ..).trans (add_le_add le_rfl ((hstar _ hm _ hn hne).trans herr))
         _ = _ := by rw [sum_add_distrib]; simp only [sum_const,nsmul_eq_mul,sr]; ring
  have hr' : P^2/(2*(K:ℝ)) ≤ sr := by
    have h1 := (hal.trans hr).trans (add_le_add (le_rfl (a:=sr)) ((div_le_div_iff_of_pos_right (by positivity : 0<2*(K:ℝ))).mpr hc))
    linarith only [h1,show (1/(K:ℝ))*P^2 = 2*(P^2/(2*(K:ℝ))) by ring]
  have hsq : P^2 ≤ 4*(K:ℝ)^2*qr := by
    have hr2 := pow_le_pow_left₀ (by positivity : 0≤P^2/(2*(K:ℝ))) hr' 2
    have hCS : sr^2 ≤ ((axes Y).card:ℝ)*qr := sq_sum_le_card_mul_sum_sq
    have hq : 0≤qr := by dsimp [qr]; positivity
    have h := (hr2.trans hCS).trans (mul_le_mul_of_nonneg_right hc hq)
    rw [div_pow,div_le_iff₀ (by positivity)] at h
    apply le_of_mul_le_mul_left (a := P^2) _ (by positivity)
    nlinarith only [h]
  have hsum : qr ≤ 8/(gapH Y:ℝ)*ss := by
    dsimp only [qr,ss]; rw [labels_sum,mul_sum]
    apply sum_le_sum; intro p hp
    obtain ⟨hm,hn,hne⟩ := in_axes.mp hp; exact hdiff _ hm _ hn hne
  have hhq : qr*(gapH Y:ℝ) ≤ 8*ss := by
    have h : qr ≤ 8*ss/(gapH Y:ℝ) := by simpa only [div_mul_eq_mul_div] using hsum
    exact (le_div_iff₀ hh).mp h
  have hp2 := pow_le_pow_left₀ (Nat.cast_nonneg Y) hn 2
  have hu : (Y:ℝ)^2 ≤ (K:ℝ)^2*(4*(K:ℝ)^2*qr) := by
    rw [mul_pow] at hp2; exact hp2.trans (mul_le_mul_of_nonneg_left hsq (sq_nonneg _))
  calc (rootN Y:ℝ) = (Y:ℝ)^2*(gapH Y:ℝ) := by rw [scale]; push_cast; rfl
       _ ≤ ((K:ℝ)^2*(4*(K:ℝ)^2*qr))*(gapH Y:ℝ) := mul_le_mul_of_nonneg_right hu hh.le
       _ = (4*(K:ℝ)^4)*(qr*(gapH Y:ℝ)) := by ring
       _ ≤ (4*(K:ℝ)^4)*(8*ss) := mul_le_mul_of_nonneg_left hhq (by positivity)
       _ = _ := by dsimp only [ss]; ring

private lemma charge {ι : Type*} (L : Finset ι) (v : ι → ℝ) (B : ℝ) (hB : 0<B)
    (p q r s : ι → Prop) [DecidablePred p] [DecidablePred q] [DecidablePred r] [DecidablePred s]
    (hcap : ∀ i∈L, v i ≤ 9) (hcover : ∀ i∈L, 1/B ≤ v i → p i ∨ q i ∨ r i ∨ s i) :
    B*(∑ i∈L, v i) ≤ (L.card:ℝ)+9*B*((L.filter p).card + (L.filter q).card + (L.filter r).card + ((L.filter s).card:ℝ)) := by
  let hit (i : ι) : ℝ := (if p i then 1 else 0)+(if q i then 1 else 0)+(if r i then 1 else 0)+(if s i then 1 else 0)
  have hu (i : ι) (hi : i∈L) : B*v i ≤ 1+9*B*hit i := by
    by_cases hv : 1/B ≤ v i
    · have hh : 1≤hit i := by
        dsimp only [hit]; have := hcover i hi hv
        split_ifs <;> norm_num; tauto
      nlinarith only [mul_le_mul_of_nonneg_left (hcap _ hi) hB.le,mul_le_mul_of_nonneg_left hh hB.le]
    · have hh : 0≤hit i := by dsimp only [hit]; split_ifs <;> norm_num
      have hv' := (lt_div_iff₀ hB).mp (lt_of_not_ge hv)
      nlinarith only [hv',mul_nonneg hB.le hh]
  calc B*∑ i∈L, v i = ∑ i∈L, B*v i := mul_sum ..
       _ ≤ ∑ i∈L, (1+9*B*hit i) := sum_le_sum hu
       _ = _ := by simp only [sum_add_distrib,←mul_sum,hit,sum_boole,sum_const,nsmul_eq_mul,mul_one]

/-- All losses in the front-end extraction are polynomial in `K`. The `A,R`
arguments are respectively the original and restored axes; `S` is their
actual differenced ternary statistic. No pointwise lower bounds or positivity
are assumed on the signed statistics. -/
theorem of_data {Y K : ℕ} {f : Wave} (hf : Supported Y f) (hf₂ : massSq Y f ≤ 1)
    (hK : 1 ≤ K) (hY : cost K ≤ Y) (hP : Y ≤ K*(palette Y).card)
    (hτ : ∀ n : ℕ, n ≤ 2*rootN Y → 4*(n.divisors.card:ℝ)^2 ≤ (K:ℝ))
    (A R : ℕ → ℕ → ℂ) (S : ℕ → ℕ → ℤ → ℂ)
    (hresp : (1/(K:ℝ))*((palette Y).card:ℝ)^2 ≤ ∑ m ∈ palette Y, ∑ n ∈ (palette Y).erase m, ‖A m n‖)
    (hstar : ∀ m∈palette Y, ∀ n∈palette Y, m≠n → ‖A m n-R m n‖ ≤ 32/(gapH Y:ℝ))
    (hdiff : ∀ m∈palette Y, ∀ n∈palette Y, m≠n → ‖R m n‖^2 ≤ 8/(gapH Y:ℝ)*(∑ d ∈ intBox (8*gapH Y), (S m n d).re))
    (hcap : ∀ m∈palette Y, ∀ n∈palette Y, m≠n → ∀ d, (S m n d).re ≤ 9) :
    ∃ T : Finset Triple, rootN Y ≤ cost K*T.card ∧ ∀ t∈T, Good Y K f S t := by
  classical
  let B := cost K
  let L := labels Y
  let good := Good Y K f S
  let near (t : Triple) := B*Nat.dist t.1 t.2.1 < Y
  let zero (t : Triple) := t.2.2=0
  let high (t : Triple) := gap3 2 t≠0 ∧ (B:ℝ) ≤ E Y f (gap3 2 t)
  let v (t : Triple) := (S t.1 t.2.1 t.2.2).re
  let T := L.filter good
  have hk : 0<K := hK
  have hk' : 1≤(K:ℝ) := by exact_mod_cast hK
  have hKB : 64*K≤B := by dsimp only [B,cost]; exact Nat.mul_le_mul (by decide) (Nat.le_pow (by decide))
  have hB : 0<B := by omega
  have hyr : 0<Y := hB.trans_le hY
  have hBr : 0<(B:ℝ) := by exact_mod_cast hB
  have hc := mass_lower hk (hKB.trans (hY.trans (le_H Y))) hyr hP A R S hresp hstar hdiff
  have hl : (L.card:ℝ) ≤ 68*(rootN Y:ℝ) := by exact_mod_cast labels_cap hyr
  have hh : ((L.filter high).card:ℝ)*(B:ℝ) ≤ (K:ℝ)*(rootN Y:ℝ) := by
    have h := triples hf L 2 (Nat.cast_nonneg K) hτ hBr
    have hn : 0 ≤ massSq Y f := by unfold massSq; positivity
    have hm : (massSq Y f)^2 ≤ 1 := by nlinarith only [sq_nonneg (massSq Y f),pow_le_pow_left₀ hn hf₂ 2]
    exact h.trans (mul_le_mul_of_nonneg_left (by simpa using mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (rootN Y))) (Nat.cast_nonneg K))
  have hz : ((L.filter zero).card:ℝ)*(B:ℝ) ≤ 4*(rootN Y:ℝ) := by exact_mod_cast zero_cap hB hY
  have ha : ((L.filter near).card:ℝ)*(B:ℝ) ≤ 102*(rootN Y:ℝ) := by exact_mod_cast near_cap hB hY
  have hU := charge L v (B:ℝ) hBr good zero near high (fun i hi => by
    obtain ⟨m,n,e,_⟩ := in_labels.mp hi; exact hcap _ m _ n e _)
  specialize hU fun t ht hv => by
    obtain ⟨hm,hn,hne,hd⟩ := in_labels.mp ht
    by_cases h0 : zero t
    · exact Or.inr (Or.inl h0)
    by_cases h1 : near t
    · exact Or.inr (Or.inr (Or.inl h1))
    by_cases h2 : high t
    · exact Or.inr (Or.inr (Or.inr h2))
    have hp {m : ℕ} (hm : m∈palette Y) : m ≠ 0 := (mem_filter.mp hm).2.1.ne_zero
    have hgap : gap3 2 t≠0 := by simpa only [gap3,mul_ne_zero_iff,Int.natCast_ne_zero] using And.intro (And.intro (And.intro (by decide : (2:ℤ)≠0) (hp hm)) (hp hn)) h0
    exact Or.inl ⟨hm,hn,hne,hd,h0,le_of_not_gt h1,(lt_of_not_ge (fun he => h2 ⟨hgap,he⟩)).le,hv⟩
  refine ⟨T,?_,fun t ht => (mem_filter.mp ht).2⟩
  by_contra! hbad
  have hbad' : (B:ℝ)*(T.card:ℝ) < (rootN Y:ℝ) := by exact_mod_cast hbad
  have hU' : (B:ℝ)*(∑ t ∈ L, v t) ≤ (68+9*(4+102+1+(K:ℝ)))*(rootN Y:ℝ) := by
    change _ ≤ (L.card:ℝ)+9*(B:ℝ)*((T.card:ℝ)+( (L.filter zero).card:ℝ) + ((L.filter near).card:ℝ) + ((L.filter high).card:ℝ)) at hU
    linarith only [hU,hl,hz,ha,hh,hbad']
  have hN : 0 < (rootN Y:ℝ) := by unfold rootN; positivity
  have hlt : 32*(K:ℝ)^4*(68+9*(4+102+1+(K:ℝ))) < (B:ℝ) := by
    dsimp only [B,cost]; push_cast; norm_num
    nlinarith only [mul_le_mul_of_nonneg_right hk' (by positivity : 0≤(K:ℝ)^4),show 0<(K:ℝ)^4 by positivity]
  have hc' : (rootN Y:ℝ) ≤ 32*(K:ℝ)^4*(∑ t ∈ L, v t) := hc
  nlinarith only [mul_le_mul_of_nonneg_left hc' hBr.le,
    mul_le_mul_of_nonneg_left hU' (by positivity : 0≤32*(K:ℝ)^4),mul_lt_mul_of_pos_right hlt hN]

end E773.RichLabels
#print axioms E773.RichLabels.of_data
