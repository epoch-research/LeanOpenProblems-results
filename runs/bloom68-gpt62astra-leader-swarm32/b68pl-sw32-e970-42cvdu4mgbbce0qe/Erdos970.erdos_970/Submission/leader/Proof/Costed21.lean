import Submission.Proof.Panels21

/-! # Sequential cap propagation and the additive panel budget. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true


set_option maxHeartbeats 1200000
noncomputable section
open Finset
open scoped BigOperators Classical
namespace Erdos970.Panel21

lemma Pr_eq_zero {α : Type*} [Fintype α] {E : α → Prop} (h : ∀ x, ¬E x) : Pr E = 0 := by
  simp [Pr,avg,h]

lemma Pr_not_control {α ι : Type*} [Fintype α] [Fintype ι] {K : ι → Type*} [∀ i, Fintype (K i)]
    {A : α → Prop} {B : (i:ι) → K i → α → Prop} {e : ℝ}
    (hA : Pr (fun z => ¬ A z) ≤ e) (hB : ∀ i a, Pr (fun z => ¬ B i a z) ≤ e) :
    Pr (fun z => ¬(A z ∧ ∀ i a, B i a z)) ≤ (1+∑ i, (Fintype.card (K i):ℝ))*e := by
  have h₂ (i) : Pr (fun z => ∃ a, ¬B i a z) ≤ (Fintype.card (K i):ℝ)*e :=
    (Pr_exists _).trans (by grw [sum_le_sum (fun a _ => hB i a)]; simp)
  have h₁ : Pr (fun z => ∃ i a, ¬B i a z) ≤ ∑ i, (Fintype.card (K i):ℝ)*e :=
    (Pr_exists _).trans (sum_le_sum fun i _ => h₂ i)
  calc
    _ ≤ Pr (fun z => ¬A z ∨ ∃ i a, ¬B i a z) := Pr_mono (fun z h => by simpa only [not_and_or,not_forall] using h)
    _ ≤ _ := (Pr_or _ _).trans (le_trans (add_le_add hA h₁) (by rw [add_mul,one_mul,sum_mul]))

def cap (bs : List Bin) (D y : ℝ) : ℝ := (4*D)^bs.length * (1+y*price bs)

def prior (b : Bin) (bs : List Bin) (S : Finset ℕ) (D y : ℝ) (z : Env bs) : Prop :=
  row bs S z ≤ cap bs D y ∧ ∀ q a, row bs (fiber S b q a) z ≤ cap bs D (y/b.p q)

lemma control_prob (b : Bin) (bs : List Bin) (S : Finset ℕ) {D y e : ℝ}
    (hA : Pr (fun z => cap bs D y < row bs S z) ≤ e)
    (hB : ∀ q a, Pr (fun z => cap bs D (y/b.p q) < row bs (fiber S b q a) z) ≤ e) :
    Pr (fun z => ¬ prior b bs S D y z) ≤ (1+∑ q, (b.p q:ℝ))*e := by
  simpa only [prior, Fintype.card_fin] using (Pr_not_control (A:=fun z => row bs S z ≤ cap bs D y)
    (B:=fun q a z => row bs (fiber S b q a) z ≤ cap bs D (y/b.p q))
    (by simpa only [not_le] using hA) (fun q a => by simpa only [not_le] using hB q a))

lemma response {b : Bin} {bs : List Bin} {S : Finset ℕ} {K D y : ℝ} {z : Env bs}
    (hK : 0<K) (hD : 0≤D) (hy : 0≤y) (h : Allowed K (b::bs)) (hprior : prior b bs S D y z) :
    (∀ q a, 0 ≤ row bs (fiber S b q a) z ∧
      row bs (fiber S b q a) z ≤ (4*D)^bs.length * (1 + y*price (b::bs)/K)) ∧
    (∑ q, avg (fun a => row bs (fiber S b q a) z)) ≤ cap bs D y * b.s ∧
      cap bs D y * b.s ≤ (4*D)^bs.length * (1+y*price (b::bs)) := by
  have hb := h b (List.mem_cons_self ..)
  have hc : 0≤ (4*D)^bs.length := by positivity
  have ht := (price_pos (allowed_tail h)).le
  refine ⟨fun q a => ⟨row_nonneg .., (hprior.2 q a).trans ?_⟩, ?_, ?_⟩
  · unfold cap; refine mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) hc
    have hp : (0:ℝ)< b.p q := by exact_mod_cast b.pos _
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hp hK]
    change (y*price bs)*K ≤ (y*(b.h*price bs))*b.p q
    nlinarith [mul_le_mul_of_nonneg_left (hb.2.2.2 q) (mul_nonneg hy ht)]
  · rw [fiber_mean, mul_comm b.s]; exact mul_le_mul_of_nonneg_right hprior.1 b.s_nonneg
  · change (4*D)^bs.length*(1+y*price bs)*b.s ≤ (4*D)^bs.length*(1+y*(b.h*price bs))
    rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ hc
    nlinarith [mul_le_mul_of_nonneg_left hb.2.2.1 (mul_nonneg hy ht)]

lemma loose_slice {b : Bin} {bs : List Bin} {S : Finset ℕ} {K D y : ℝ} {z : Env bs}
    (hK : 1≤K) (hD : 1≤D) (hy : 0≤y) (h : Allowed K (b::bs)) (hp : prior b bs S D y z) :
    Pr (fun ξ : b.Label => cap (b::bs) D y < row (b::bs) S (z,ξ)) ≤ Real.exp (-D) := by
  obtain ⟨hX,h₁,h₂⟩ := response (by linarith : 0<K) (by linarith : 0≤D) hy h hp
  have hr := (price_pos h).le
  have hDC : 0 < (4*D)^bs.length := pow_pos (by linarith) _
  have hW : 0 < (4*D)^bs.length*(1+y*price (b::bs)) := by positivity
  have hrest := loose_panel (fun q a => row bs (fiber S b q a) z) hW hD (fun q a =>
    ⟨(hX q a).1, (hX q a).2.trans (by gcongr; exact div_le_self (by positivity) hK)⟩) (h₁.trans h₂)
  apply le_trans ?_ hrest; apply Pr_mono (α:=b.Label); intro ξ hc
  rw [row_cons,cap,List.length_cons,pow_succ] at hc; linarith

/-- Loose cap on any (possibly quite short) future cylinder; needed inside
subsequent conditional estimates. -/
theorem cap_prob {bs : List Bin} {S : Finset ℕ} {K D y : ℝ}
    (hK : 1≤K) (hD : 1≤D) (hy : 0≤y) (h : Allowed K bs) (hfit : Fits bs S y) :
    Pr (fun z => cap bs D y < row bs S z) ≤ families bs * Real.exp (-D) := by
  induction bs generalizing y S with
  | nil =>
    rw [Pr_eq_zero]; · simp [families, (Real.exp_pos _).le]
    intro z; simpa [Fits,cap,row,mult,price] using hfit
  | cons b bs ih =>
    have htail := allowed_tail h
    have hctl := control_prob b bs S (ih hy htail hfit.1)
      (fun q a => ih (div_nonneg hy (Nat.cast_nonneg _)) htail (hfit.2 q a))
    have hcond := Pr_slice (prior b bs S D y) (E := fun z => cap (b::bs) D y < row (b::bs) S z)
      (Real.exp_pos _).le (fun _ hz => loose_slice hK hD hy h hz)
    refine hcond.trans (le_trans (add_le_add_left hctl _) ?_)
    change (1+_)*(families bs*Real.exp (-D))+_ ≤ (4+_)*families bs*Real.exp (-D)
    nlinarith only [mul_le_mul_of_nonneg_right (one_le_families bs) (Real.exp_pos (-D)).le,(Real.exp_pos (-D)).le]


def drift (bs : List Bin) (S : Finset ℕ) (z : Env bs) : ℝ := row bs S z - S.card * intensity bs

def width (bs : List Bin) (D y : ℝ) : ℝ := bs.length * (y*price bs/D)

lemma drift_cons {b : Bin} {bs : List Bin} {S : Finset ℕ} {z : Env bs} {ξ : b.Label} :
    drift (b::bs) S (z,ξ) = (row (b::bs) S (z,ξ)-b.s*row bs S z) + b.s * drift bs S z := by
  simp only [drift,intensity]; ring

lemma width_cons {b : Bin} {bs : List Bin} {D y K : ℝ} (hy : 0≤y) (hD : 0≤D)
    (h : Allowed K (b::bs)) : y*price (b::bs)/D + b.s * width bs D y ≤ width (b::bs) D y := by
  rcases h b (List.mem_cons_self ..) with ⟨_,_,hs,_⟩
  have hn : 0 ≤ width bs D y := by
    unfold width; have := (price_pos (allowed_tail h)).le; positivity
  grw [mul_le_mul_of_nonneg_right hs hn]
  simp only [width,price,List.length_cons,Nat.cast_add,Nat.cast_one]; ring_nf; rfl

lemma close_slice {b : Bin} {bs : List Bin} {S : Finset ℕ} {K D y : ℝ} {z : Env bs}
    (hK : 0<K) (hD : 1≤D) (hy : 0≤y) (h : Allowed K (b::bs)) (hp : prior b bs S D y z)
    (hsize : 16*D^3*((4*D)^bs.length)^2 ≤ K) (hr : K≤y*price (b::bs))
    (hd : |drift bs S z| ≤ width bs D y) :
    Pr (fun ξ : b.Label => width (b::bs) D y < |drift (b::bs) S (z,ξ)|) ≤ 2*Real.exp (-D) := by
  obtain ⟨hX,h₁,h₂⟩ := response hK (by linarith : 0≤D) hy h hp
  have hrest := close_panel (fun q a => row bs (fiber S b q a) z) hD
    (one_le_pow₀ (by linarith : 1≤4*D)) hsize hr hX (h₁.trans h₂)
  refine (Pr_mono (α:=b.Label) (fun ξ hd' => ?_)).trans hrest
  rw [fiber_mean, ← row_cons b bs S z ξ]
  by_contra! hsmall
  have hbound : |drift (b::bs) S (z,ξ)| ≤ width (b::bs) D y := by
    rw [drift_cons]; refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_of_nonneg b.s_nonneg]; exact (add_le_add hsmall.le (mul_le_mul_of_nonneg_left hd b.s_nonneg)).trans (width_cons hy (by linarith) h)
  exact (not_lt_of_ge hbound) hd'

/-- Product-load concentration with the full additive sampling budget.
Choosing `D=w^δ` gives super-polynomial rarity even when several samples
have polynomially small reciprocal mass (`δ` may depend on the number of
panels). One also needs each individual modulus to exceed its panel cost
`1/b.h` by a factor `K`, as in ordinary sparse prime shelves. -/
theorem concentration {bs : List Bin} {S : Finset ℕ} {K D y : ℝ}
    (hD : 1≤D) (hy : 0≤y) (hfit : Fits bs S y) (h : Allowed K bs)
    (hsize : 16*D^3*((4*D)^bs.length)^2 ≤ K) (hr : K ≤ y*price bs) :
    Pr (fun z => width bs D y < |drift bs S z|) ≤ families bs * Real.exp (-D) := by
  induction bs generalizing S y with
  | nil =>
    rw [Pr_eq_zero]; · simp [families,(Real.exp_pos _).le]
    intro z; simp [row,drift,width,intensity,mult]
  | cons b bs ih =>
    have hbase : 1≤4*D := by linarith
    have hK : 1≤K := by
      refine le_trans ?_ hsize
      calc (1:ℝ) ≤ 16*(1:ℝ)^3*1^2 := by norm_num
           _ ≤ _ := by gcongr; exact one_le_pow₀ hbase
    have hl : (4*D)^bs.length ≤ (4*D)^(b::bs).length := pow_le_pow_right₀ hbase (by simp)
    have hsize' : 16*D^3*((4*D)^bs.length)^2 ≤ K := by grw [hl]; exact hsize
    have hb := h b (List.mem_cons_self ..)
    have hg := (price_pos (allowed_tail h)).le
    have hr' : K≤ y*price bs := by
      refine hr.trans ?_; change y*(b.h*price bs) ≤ y*price bs
      gcongr; exact mul_le_of_le_one_left hg hb.2.1
    have hctrl := control_prob b bs S
      (cap_prob hK hD hy (allowed_tail h) hfit.1)
      (fun q a => cap_prob hK hD (div_nonneg hy (Nat.cast_nonneg _)) (allowed_tail h) (hfit.2 q a))
    have hprev := ih hy hfit.1 (allowed_tail h) hsize' hr'
    let Good := fun z => prior b bs S D y z ∧ |drift bs S z| ≤ width bs D y
    have hbad : Pr (fun z => ¬Good z) ≤ (2+∑ q, (b.p q:ℝ))*(families bs*Real.exp (-D)) := by
      refine (Pr_mono (fun z hz => (not_and_or.mp hz).imp_right (fun hn => lt_of_not_ge hn))).trans ?_
      refine (Pr_or _ _).trans (le_trans (add_le_add hctrl hprev) ?_); ring_nf; rfl
    have hcond := Pr_slice Good (E:=fun z => width (b::bs) D y < |drift (b::bs) S z|)
      (by positivity : 0≤2*Real.exp (-D))
      (fun _ hg => close_slice (lt_of_lt_of_le zero_lt_one hK) hD hy h hg.1 hsize' hr hg.2)
    refine hcond.trans (le_trans (add_le_add_left hbad _) ?_)
    change (2+_)*(families bs*Real.exp (-D))+_ ≤ (4+_)*families bs*Real.exp (-D)
    nlinarith only [mul_le_mul_of_nonneg_right (one_le_families bs) (Real.exp_pos (-D)).le]

end Erdos970.Panel21
