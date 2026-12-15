import Submission.Flow
import Submission.MarkExpand
/-! Exceptional collisions in the scalar expansion. -/
noncomputable section
namespace E821.Band
open Finset Real
open scoped Classical
variable (b : Band) {ι : Type} [Fintype ι] [DecidableEq ι]

def clear (T : Finset ι) (s : b.Labels ι) (u x : ℕ) : Prop :=
  Disjoint (b.primes s Tᶜ) (b.marks u) ∧
  Disjoint (b.primes s Tᶜ ∪ b.marks u) (b.marks x)

def trouble (l : ℕ) (s : b.Labels ι) := if b.generic l s then (0:ℝ) else 1

def flags (l h : ℕ) (T I : Finset ι) (s z : b.Labels ι) (w u : ℕ) : ℝ :=
  b.trouble l s + (if (b.prod I s).Coprime (b.prod (T∪I) z) then b.trouble l z else 0) +
    (if b.clear T s u (b.dest h I s w u) then 0 else 1)

def tickets (h : ℕ) (T I : Finset ι) (s z : b.Labels ι) (w u : ℕ) :=
  b.ticket T s u * b.ticket (T∪I) z (b.dest h I s w u)

def loss (B h : ℕ) (T I : Finset ι) (J : Finset ℕ) (p : b.Bundle ι) : ℝ :=
  (b.labels ι).r fun s => (b.labels ι).r fun z => b.link (T∪I) s z *
    ∑ w ∈ b.shifts B I s, ‖b.coeff B I s w‖ * ∑ u ∈ J, b.tickets h T I s z w u * p T I s z w u

structure RiskOK (ι : Type) [Fintype ι] [DecidableEq ι] (P : ℝ) (l B h Z : ℕ) : Prop where
  big : 1000 ≤ P
  hZ : 1 ≤ Z
  hZ' : P^200 ≤ Z
  hh : 1 ≤ h
  hhz : h ≤ Z
  hmin : ∀ p ∈ b.P, P^200 ≤ (p:ℝ)
  hmh : ∀ p ∈ b.P, h < p
  hpr : ∀ (s : b.Labels ι) (T : Finset ι), b.prod T s ≤ Z
  hrs : ∀ (s : b.Labels ι) (I : Finset ι), I.Nonempty → P^150 ≤ (rad B (b.prod I s) : ℝ)
  hcoef : (B:ℝ)^40+1 ≤ P
  hc : (Fintype.card ι : ℝ) ≤ P
  hm : ∀ u : ℕ, 0 < u → u ≤ 8*Z^2 → (1+((b.marks u).card:ℝ))^(Fintype.card ι + 1) ≤ P
  hg : (b.labels ι).r (b.trouble l) ≤ 1/P^150

lemma trouble_nn (l : ℕ) (s : b.Labels ι) : 0 ≤ b.trouble l s := by unfold trouble; split <;> simp

lemma ticket_put (T A : Finset ι) (s z : b.Labels ι) (u : ℕ) (ha : T ⊆ A) :
    b.ticket T (Law.put A s z) u = b.ticket T z u := by
  have h : Set.InjOn (Law.put A s z) T ↔ Set.InjOn z T := by
    simp only [Set.InjOn, SetLike.mem_coe]
    constructor <;> intro hi i hi' j hj <;> simpa [Law.put,ha hi',ha hj] using hi hi' hj
  simp only [ticket,h,b.prod_put' ha]

variable {P : ℝ} {l B h Z : ℕ}

lemma RiskOK.dest_size (ok : b.RiskOK ι P l B h Z) (I : Finset ι) (s : b.Labels ι)
    (u w : ℕ) (hu : u ∈ Ico Z (2*Z)) (hw : w ∈ b.shifts B I s) :
    0 < b.dest h I s w u ∧ b.dest h I s w u ≤ 8*Z^2 := by
  have hp := b.prod_pos I s
  have ha := ok.hh
  have hb := ok.hhz
  have hz := ok.hZ
  have hu' := (mem_Ico.mp hu).2
  have hwm : w ≤ b.prod I s := by
    unfold shifts at hw
    split at hw
    · rw [mem_singleton.mp hw]; omega
    · exact (mem_Icc.mp hw).2.trans ((Nat.div_le_self ..).trans (Nat.log2_self_le hp.ne'))
  unfold dest
  refine ⟨by positivity,?_⟩
  have h0 := Nat.mul_le_mul (ok.hpr s I) (show u+h ≤ 3*Z by omega)
  nlinarith [ok.hpr s I]

lemma RiskOK.ticket (ok : b.RiskOK ι P l B h Z) (T : Finset ι) (u : ℕ)
    (hu : 0 < u) (hz : u ≤ 8*Z^2) : (b.labels ι).r (fun s => b.ticket T s u) ≤ P := by
  rw [ticket_mean]
  refine (div_le_self (by positivity) (one_le_pow₀ b.mass)).trans ?_
  have ht : ((b.marks u).card.descFactorial T.card : ℝ) ≤ ((b.marks u).card:ℝ)^T.card := by
    exact_mod_cast Nat.descFactorial_le_pow _ _
  refine ht.trans (le_trans ?_ (ok.hm _ hu hz))
  exact (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_left zero_le_one) _).trans
    (pow_le_pow_right₀ (by simp) (Nat.le_succ_of_le (card_le_univ _)))
end E821.Band
