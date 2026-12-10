import Submission.Proof.ThinFiscal2
/-! Ticket-scale consumer: the *empirical* cardinal is used for the signed target and
is independent of the physical observation length `n` in the dilution ticket. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.AuditThin2
open ThinJoin16 ThinFiscal2 Finset Real Filter
noncomputable section

theorem empirical {ι : Type*} (K : ℕ) {ε : ℝ} (hε : 0<ε) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1/4 ∧ ∀ᶠ x : ℝ in atTop,
    ∀ (P : Finset ℕ) (c : ℕ→ℕ) (l : List P) (r : List ℕ) (J : Finset ι)
      (z : ι→ℕ→ℝ) (h : ℕ→ℝ) (n : ℕ),
    l.Nodup → (∀p,p∈l) → l.Pairwise (fun p q : P ↦ c q ≤ c p) → r.Pairwise (·≥·) →
    r.length≤K → 0<n → (n:ℝ) ≤ x^(K+1) → x^((1:ℝ)/1000) ≤ (n:ℝ)*rate h r →
    (∀p∈P, p.Prime ∧ (p:ℝ) ≤ x^2) → (∀k, 0 < h k) → (∀p∈P, h (c p) ≤ 1) →
    (∑p∈P,h (c p)) ≤ x^((999:ℝ)/1000) → (∀p∈P,recip p ≤ h (c p)*x^(-(997:ℝ)/1000)) →
    (∀k∈r, (∑p∈P,charge c k p) ≤ 3/4) →
    (∀j∈J, ∀p∈P, 0 ≤ z j p) → J.Nonempty →
    let d := Catalog16.defect (fun p : P ↦ c p) l r J (fun _ ↦ 1) (fun j p ↦ z j p) (fun p ↦ recip p)
    ε*(J.card:ℝ) ≤ |d| → x^(-((K+2:ℕ):ℝ)) ≤ CostMask.pr P (h ∘ c) (fun S ↦
      (S ⊆ P ∧ BinsOK P S c r h η ∧ Detects d (rate h r*(ε*(J.card:ℝ)/2))
        (Catalog16.defect (fun p : P ↦ c p) l r J (fun _ ↦ 1) (fun j ↦ Catalog16.mark P S (z j)) (Catalog16.mark P S recip))) ∧
        ((primorial ⌊x⌋₊*∏ p∈S,p:ℕ):ℝ) ≤ exp (4*x)) := by
  classical
  obtain ⟨η,hη,hcap,ht⟩ := detect (ι:=ι) K (K+1) hε (show 1 ≤ (1:ℝ) by norm_num) (by norm_num:0<(1/4:ℝ))
  refine ⟨η,hη,hcap,?_⟩
  filter_upwards [ht,eventually_gt_atTop 1] with x hx hx1
  intro P c l r J z h n hl hfull horder hr hlen hnpos hn hobs hP hh hone hcard hatom hbin hz hJ d hbad
  have hn0 : (0:ℝ) < n := Nat.cast_pos.mpr hnpos
  have hU := (Nat.cast_pos (α:=ℝ)).mpr hJ.card_pos
  have heq : (n:ℝ)*((J.card:ℝ)/n) = J.card := by field_simp
  have ht' := hx P c l r J (fun _ ↦ 1) z h n ((J.card:ℝ)/n) hl hfull horder hr hlen hn
    ((Real.one_le_rpow hx1.le (by norm_num)).trans hobs) (fun p hp ↦ ⟨(hP p hp).1.pos,(hP p hp).2⟩) hh hone
    (by rw [show (0.999:ℝ) = 999/1000 by norm_num]; exact hcard)
    (by rw [show -(0.997:ℝ) = -997/1000 by norm_num]; exact hatom)
    (fun k hk ↦ by linarith only [hbin k hk]) (by simp) hz (by rw [heq]; exact hU) (by rw [heq]; simp; linarith only [hU]) (by rwa [heq])
  simpa only [heq,PeriodGate2.modulus,d,Nat.add_assoc] using ht'

#print axioms empirical
#print axioms ThinFiscal2.detect
end
end Erdos970.AuditThin2
