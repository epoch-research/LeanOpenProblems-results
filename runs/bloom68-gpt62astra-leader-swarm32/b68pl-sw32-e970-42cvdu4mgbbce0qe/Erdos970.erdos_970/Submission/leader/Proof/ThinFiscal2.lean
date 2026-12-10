import Submission.Proof.ThinCore16
import Submission.Proof.PeriodGate2

/-! Uniform numerical choices and detection probability for a genuine finite cost dictionary. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.ThinFiscal2
open Finset Filter Real ThinJoin16
noncomputable section

/-- The sampled Fubini price is supported by the row-length ticket. -/
lemma rate_price {w g n : ℝ} (G : ℕ) (hw : 0 < w) (hg : 0 ≤ g) (hn : n ≤ w^G)
    (ho : 1 ≤ n*g) : w^(-(G:ℝ)) ≤ g := by
  rw [rpow_neg hw.le,rpow_natCast,inv_le_iff_one_le_mul₀ (pow_pos hw G)]
  simpa only [mul_comm g] using ho.trans (mul_le_mul_of_nonneg_right hn hg)

private lemma exp_tail (M : ℕ) {η c : ℝ} (hη : 0<η) (hc : 0<c) (G : ℕ) :
    ∀ᶠ x : ℝ in atTop, 2*(M:ℝ)*exp (-(η^2)/(c*x^(-(0.997:ℝ)))) ≤ x^(-(G:ℝ)) := by
  have hlog := (isLittleO_log_rpow_atTop (by norm_num : 0<(0.997:ℝ))).bound
    (show 0 < η^2 / (c*((G:ℝ)+2*(M:ℝ)+1)) by positivity)
  filter_upwards [hlog,tendsto_log_atTop.eventually_ge_atTop 1,eventually_gt_atTop 1] with x hx hl hx1
  have hx0 := zero_lt_one.trans hx1
  have hc' : 0<c*((G:ℝ)+2*(M:ℝ)+1) := by positivity
  simp only [Real.norm_of_nonneg (log_nonneg hx1.le),Real.norm_of_nonneg (rpow_nonneg hx0.le _)] at hx
  have hl' : log x*(c*((G:ℝ)+2*(M:ℝ)+1)) ≤ η^2*x^(0.997:ℝ) := by
    apply (le_div_iff₀ hc').mp
    exact hx.trans_eq (by ring)
  have hneg : (2*(M:ℝ)) + -(η^2)/(c*x^(-(0.997:ℝ))) ≤ -(G:ℝ)*log x := by
    have he : -(η^2)/(c*x^(-(0.997:ℝ))) = -(η^2*x^(0.997:ℝ)/c) := by
      rw [rpow_neg hx0.le]; field_simp
    have hh : 2*(M:ℝ)+(G:ℝ)*log x ≤ η^2*x^(0.997:ℝ)/c := by
      apply (le_div_iff₀ hc).mpr
      nlinarith only [hl',mul_le_mul_of_nonneg_right hl (show 0 ≤ c*(2*(M:ℝ)) by positivity),
        mul_nonneg hc.le (log_nonneg hx1.le)]
    linarith only [he,hh]
  calc _ ≤ exp (2*(M:ℝ))*exp (-(η^2)/(c*x^(-(0.997:ℝ)))) := by
         apply mul_le_mul_of_nonneg_right _ (exp_nonneg _)
         linarith only [add_one_le_exp (2*(M:ℝ))]
       _ ≤ _ := by rw [←exp_add,rpow_def_of_pos hx0 (-(G:ℝ)),mul_comm (log x) (-(G:ℝ))]; exact exp_le_exp.mpr hneg

/-- A uniform fiscal certificate. `G` bounds the true per-row inverse sampling probability
in powers of the wheel. `K` bounds the true histogram length. -/
theorem bank (K G : ℕ) {ε B ηcap : ℝ} (hε : 0<ε) (hB : 1≤B) (hcap : 0<ηcap) :
    ∃ η : ℝ, 0 < η ∧ η ≤ ηcap ∧ ∀ᶠ x : ℝ in atTop,
    ∀ (r : List ℕ) (g : ℝ), r.length ≤ K → x^(-(G:ℝ)) ≤ g →
      centerCost r (x^(-(0.997:ℝ))) B η ≤ ε/8 ∧
      (r.toFinset.card:ℝ)*(2*exp (-(η^2)/(4*B*x^(-(0.997:ℝ))))) ≤ slack r ε B/4*g ∧
      x^(-((G+1:ℕ):ℝ)) + x^(-((G+1:ℕ):ℝ)) ≤ slack r ε B/4*g := by
  let C := 2*((K:ℝ)+1)^2*B^(K+1)
  have hB0 := zero_lt_one.trans_le hB
  have hC : 0<C := by dsimp [C]; positivity
  let η := min ηcap (ε/(16*C))
  have hη : 0<η := lt_min hcap (by positivity)
  let s := ε/(16*(2*B^K+ε))
  have hs : 0<s := by dsimp [s]; positivity
  have hsmall := (tendsto_rpow_neg_atTop (by norm_num : 0<(0.997:ℝ))).eventually (eventually_lt_nhds (by positivity : 0 < ε/(16*C)))
  refine ⟨η,hη,min_le_left ..,?_⟩
  filter_upwards [hsmall,exp_tail K hη (by positivity : 0<4*B) (G+1),eventually_gt_atTop (2/s), eventually_gt_atTop 1]
    with x hU hf hxs hx
  intro r g hr hg
  have hx0 := zero_lt_one.trans hx
  have hR : (r.length:ℝ) ≤ K := by exact_mod_cast hr
  have hR' : r.length+1 ≤ K+1 := by omega
  have hN : (0:ℝ) ≤ r.length := by positivity
  have hκ : (K:ℝ) ≤ (K:ℝ)+1 := by linarith
  have h1 : 2*(r.length:ℝ)^2*B^(r.length+1) ≤ C := by dsimp [C]; gcongr; linarith
  have h2 : (r.length:ℝ)*B^r.length ≤ C := by
    have hKK : (r.length:ℝ) ≤ 2*((K:ℝ)+1)^2 := by nlinarith only [hR,hN,sq_nonneg (K:ℝ),Nat.cast_nonneg (α:=ℝ) K]
    dsimp [C]; gcongr; omega
  have he := slack_floor r K ε B hr hε hB
  have hlower := mul_le_mul (show s ≤ slack r ε B/4 from he.2) hg (rpow_nonneg hx0.le _) (he.1.trans_le he.2).le
  have hfee : x^(-((G+1:ℕ):ℝ)) + x^(-((G+1:ℕ):ℝ)) ≤ s*x^(-(G:ℝ)) := by
    rw [Nat.cast_add_one,neg_add, rpow_add hx0, rpow_neg_one]
    have hh := (div_lt_iff₀ hs).mp hxs
    have hxi : x⁻¹+x⁻¹ ≤ s := by field_simp; linarith only [hh]
    calc _ = x^(-(G:ℝ))*(x⁻¹+x⁻¹) := by ring
         _ ≤ x^(-(G:ℝ))*s := by gcongr
         _ = _ := mul_comm _ _
  refine ⟨?_,?_,hfee.trans hlower⟩
  · have h₁ : 2*(r.length:ℝ)^2*x^(-(0.997:ℝ))*B^(r.length+1) ≤ C*(ε/(16*C)) := by
      calc _ = (2*(r.length:ℝ)^2*B^(r.length+1))*x^(-(0.997:ℝ)) := by ring
           _ ≤ _ := by gcongr
    have h₂ : (r.length:ℝ)*η*B^r.length ≤ C*(ε/(16*C)) := by
      calc _ = ((r.length:ℝ)*B^r.length)*η := by ring
           _ ≤ _ := by gcongr; exact min_le_right ..
    unfold centerCost; apply (add_le_add h₁ h₂).trans
    field_simp;linarith
  · apply le_trans _ (le_trans (le_add_of_nonneg_right (rpow_nonneg hx0.le _)) (hfee.trans hlower))
    rw [←mul_assoc,mul_comm _ 2]; apply le_trans _ hf
    gcongr; exact_mod_cast r.toFinset_card_le.trans hr

/-- A genuine full-data discrepancy is caught with fixed inverse-power probability
by a single natural prime mask, retaining its sign and simultaneously satisfying
all its distinct-bin mass tests and an actual `exp (4x)` CRT period bound. -/
theorem detect {ι : Type*} (K G : ℕ) {ε B ηcap : ℝ} (hε : 0<ε) (hB : 1≤B) (hcap : 0<ηcap) :
    ∃ η : ℝ, 0 < η ∧ η ≤ ηcap ∧ ∀ᶠ x : ℝ in atTop,
    ∀ (P : Finset ℕ) (c : ℕ→ℕ) (l : List P) (r : List ℕ) (J : Finset ι) (w : ι→ℝ)
      (z : ι→ℕ→ℝ) (h : ℕ→ℝ) (n : ℕ) (V : ℝ),
    l.Nodup → (∀p,p∈l) → l.Pairwise (fun p q : P ↦ c q ≤ c p) → r.Pairwise (·≥·) →
    r.length≤K → (n:ℝ) ≤ x^G → 1 ≤ (n:ℝ)*rate h r →
    (∀p∈P, 0<p ∧ (p:ℝ) ≤ x^2) → (∀k, 0 < h k) → (∀p∈P, h (c p) ≤ 1) →
    (∑p∈P,h (c p)) ≤ x^(0.999:ℝ) → (∀p∈P,recip p ≤ h (c p)*x^(-(0.997:ℝ))) →
    (∀k∈r, (∑p∈P,charge c k p)+ηcap ≤ B) →
    (∀j∈J, 0 ≤ w j) → (∀j∈J, ∀p∈P, 0 ≤ z j p) → 0 < (n:ℝ)*V → (∑j∈J,w j) ≤ 2*((n:ℝ)*V) →
    let d := Catalog16.defect (fun p : P ↦ c p) l r J w (fun j p ↦ z j p) (fun p ↦ recip p)
    ε*((n:ℝ)*V) ≤ |d| → x^(-((G+1:ℕ):ℝ)) ≤ CostMask.pr P (h ∘ c) (fun S ↦
      (S ⊆ P ∧ BinsOK P S c r h η ∧ Detects d (rate h r*(ε*((n:ℝ)*V)/2))
        (Catalog16.defect (fun p : P ↦ c p) l r J w (fun j ↦ Catalog16.mark P S (z j)) (Catalog16.mark P S recip))) ∧
        (PeriodGate2.modulus x S:ℝ) ≤ exp (4*x)) := by
  classical
  obtain ⟨η,hη,hηcap,hbank⟩ := bank K G hε hB hcap
  refine ⟨η,hη,hηcap,?_⟩
  filter_upwards [hbank,PeriodGate2.trim (by norm_num:0<(0.001:ℝ)) ((G+1:ℕ):ℝ),eventually_gt_atTop 1] with x hx hg hx1
  intro P c l r J w z h n V hl hfull ho hr hlen hn ho' hP hh hone hcount hatom hbin hw hz hscale hmass d hbad
  have hx0 := zero_lt_one.trans hx1
  have hpos : 0 ≤ rate h r := by dsimp [rate]; exact List.prod_nonneg (fun b hb ↦ by obtain ⟨k,_,rfl⟩ := List.mem_map.mp hb; exact (hh k).le)
  obtain ⟨hcenter,hpaid,hfloor⟩ := hx r (rate h r) hlen (rate_price G hx0 hpos hn ho')
  let E (S:Finset ℕ) := S ⊆ P ∧ BinsOK P S c r h η ∧ Detects d (rate h r*(ε*((n:ℝ)*V)/2))
        (Catalog16.defect (fun p : P ↦ c p) l r J w (fun j ↦ Catalog16.mark P S (z j)) (Catalog16.mark P S recip))
  have hthin := fixed_core P c l r J w z h n V ε (x^(-(0.997:ℝ))) B η (∅:Finset Empty) Empty.elim
    hl hfull ho hr hh hone hw hz hscale hmass hε (by positivity) hB hη.le hatom
    (fun k hk ↦ (add_le_add_right hηcap _).trans (hbin k hk)) (hcenter) (by simp) (by simpa only [sum_empty,add_zero] using hpaid) hbad
  have h₁ : slack r ε B/4*rate h r ≤ CostMask.pr P (h ∘ c) E := by
    simpa only [E,Finset.notMem_empty,IsEmpty.forall_iff,true_and] using hthin
  have hu : (∑ p∈P,(h ∘ c) p) ≤ x^((1:ℝ)-0.001) := by
    rw [show (1:ℝ)-0.001 = 0.999 by norm_num]
    exact hcount
  have h₂ := hg P (h ∘ c) hP (fun p _ ↦ (hh (c p)).le) hone hu E
  exact ((le_sub_iff_add_le).2 (hfloor.trans h₁)).trans h₂

end
end Erdos970.ThinFiscal2
