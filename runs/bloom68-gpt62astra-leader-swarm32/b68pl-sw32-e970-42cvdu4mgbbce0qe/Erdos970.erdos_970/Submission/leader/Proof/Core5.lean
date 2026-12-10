import FormalConjecturesUtil
import Submission.Proof.ScalarBlock2

/-! # Low-price weights for the small-prime core via a block sieve
Explicit upper coefficients and upper-minus-lower coefficients have disjoint
absolute budget. Joining disjoint prime bands keeps the maximum coefficient at
one and adds both log-support cost and relative width.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true


namespace Erdos970.Core5

open Finset
noncomputable section

abbrev Coef := Finset ℕ → ℝ

def ev (P : Finset ℕ) (c : Coef) (h : ℕ → ℝ) := ∑ D ∈ P.powerset, c D * ∏ p ∈ D, h p

def mass (P : Finset ℕ) (h : ℕ → ℝ) := ∏ p ∈ P, (1-h p)

def join (P Q : Finset ℕ) (c e : Coef) : Coef := fun D => c (D∩P) * e (D∩Q)

lemma split {P Q D : Finset ℕ} (hs : D ⊆ P∪Q) : D∩P ∪ D∩Q = D := by
  rw [←inter_union_distrib_left, inter_eq_left.mpr hs]

lemma join_ev (P Q : Finset ℕ) (hdis : Disjoint P Q) (c e : Coef) (h : ℕ → ℝ) :
    ev (P∪Q) (join P Q c e) h = ev P c h * ev Q e h := by
  classical
  unfold ev
  rw [sum_mul]
  simp_rw [mul_sum]
  rw [←sum_product']
  apply sum_bij' (fun D _ => (D∩P,D∩Q)) (fun T _ => T.1∪T.2)
  · intro D _
    exact mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,mem_powerset.mpr inter_subset_right⟩
  · intro T hT
    simp only [mem_product,mem_powerset] at hT ⊢
    exact union_subset_union hT.1 hT.2
  · intro D hD
    exact split (mem_powerset.mp hD)
  · rintro ⟨i,j⟩ hij
    obtain ⟨hi,hj⟩ := mem_product.mp hij
    have hi' := mem_powerset.mp hi
    have hj' := mem_powerset.mp hj
    apply Prod.ext
    · simp [union_inter_distrib_right,inter_eq_left.mpr hi',
        disjoint_iff_inter_eq_empty.mp (hdis.symm.mono_left hj')]
    · simp [union_inter_distrib_right,inter_eq_left.mpr hj',
        disjoint_iff_inter_eq_empty.mp (hdis.mono_left hi')]
  · intro D hD
    have hsplit := split (mem_powerset.mp hD)
    have hDj := hdis.mono (show D∩P ⊆ P from inter_subset_right)
                          (show D∩Q ⊆ Q from inter_subset_right)
    unfold join
    rw [show ∏ p ∈ D, h p = (∏ p ∈ D∩P, h p) * ∏ p ∈ D∩Q, h p by
      conv_lhs => rw [←hsplit]; rw [prod_union hDj]]
    ring

lemma ev_plus (P : Finset ℕ) (c e : Coef) (h : ℕ → ℝ) :
    ev P (fun D => c D+e D) h = ev P c h + ev P e h := by simp [ev,add_mul,sum_add_distrib]

structure Bank where
  upper : Coef
  width : Coef

namespace Bank

def lower (v : Bank) : Coef := fun D => v.upper D - v.width D

def pair (P Q : Finset ℕ) (u v : Bank) : Bank where
  upper := join P Q u.upper v.upper
  width D := join P Q u.width v.upper D + join P Q u.upper v.width D

def Thin (v : Bank) := ∀ D, |v.upper D| + |v.width D| ≤ 1

def Supported (v : Bank) (P : Finset ℕ) (K : ℝ) :=
  ∀ D ⊆ P, v.upper D ≠ 0 ∨ v.width D ≠ 0 → (∑ p ∈ D, Real.log p) ≤ K

/-- For evaluation on any fixed phase model. -/
def Sand (v : Bank) (P : Finset ℕ) (h : ℕ → ℝ) :=
  mass P h ≤ ev P v.upper h ∧ ev P v.upper h - ev P v.width h ≤ mass P h

def Relative (v : Bank) (P : Finset ℕ) (h : ℕ → ℝ) (δ : ℝ) :=
  ev P v.width h ≤ δ * ev P v.upper h

lemma pair_thin {u v : Bank} {P Q : Finset ℕ} (hu : u.Thin) (hv : v.Thin) :
    (pair P Q u v).Thin := by
  intro D
  let A := D∩P
  let B := D∩Q
  have e := abs_add_le (u.width A*v.upper B) (u.upper A*v.width B)
  simp only [abs_mul] at e
  have h := mul_le_mul (hu A) (hv B) (by positivity) (by norm_num)
  change |u.upper A*v.upper B| + |u.width A*v.upper B+u.upper A*v.width B| ≤ 1
  rw [abs_mul]
  nlinarith only [e,h,mul_nonneg (abs_nonneg (u.width A)) (abs_nonneg (v.width B))]

lemma pair_support {u v : Bank} {P Q : Finset ℕ} (hPQ : Disjoint P Q) {A B : ℝ}
    (hu : u.Supported P A) (hv : v.Supported Q B) :
    (pair P Q u v).Supported (P∪Q) (A+B) := by
  intro D hD h
  set X := D∩P
  set Y := D∩Q
  have hx : X ⊆ P := inter_subset_right
  have hy : Y ⊆ Q := inter_subset_right
  have hs := split hD
  change X∪Y=D at hs
  change u.upper X * v.upper Y ≠ 0 ∨ u.width X * v.upper Y + u.upper X * v.width Y ≠ 0 at h
  have hx' : u.upper X ≠ 0 ∨ u.width X ≠ 0 := by
    by_contra! g
    simp [g] at h
  have hy' : v.upper Y ≠ 0 ∨ v.width Y ≠ 0 := by
    by_contra! g
    simp [g] at h
  rw [←hs, sum_union (hPQ.mono hx hy)]
  exact add_le_add (hu X hx hx') (hv Y hy hy')

lemma pair_sand {u v : Bank} {P Q : Finset ℕ} (hPQ : Disjoint P Q) {h : ℕ → ℝ}
    (h0 : 0 ≤ mass P h) (h1 : 0 ≤ mass Q h) (hu : u.Sand P h) (hv : v.Sand Q h) :
    (pair P Q u v).Sand (P∪Q) h := by
  have hu' : 0 ≤ ev P u.upper h := h0.trans hu.1
  have hv' : 0 ≤ ev Q v.upper h := h1.trans hv.1
  have hd := sub_nonneg.mpr hu.1
  have he := sub_nonneg.mpr hv.1
  have hm : mass (P∪Q) h = mass P h*mass Q h := prod_union hPQ
  unfold Sand
  rw [hm]
  constructor
  · exact (mul_le_mul hu.1 hv.1 h1 hu').trans_eq (join_ev _ _ hPQ _ _ _).symm
  · change ev (P∪Q) (join P Q u.upper v.upper) h - ev (P∪Q) (fun D => _+_) h ≤ _
    rw [ev_plus]
    simp only [join_ev P Q hPQ]
    nlinarith only [mul_nonneg hd he,mul_le_mul_of_nonneg_right hu.2 hv',
      mul_le_mul_of_nonneg_left hv.2 hu']

lemma pair_relative {u v : Bank} {P Q : Finset ℕ} (hPQ : Disjoint P Q) {h : ℕ → ℝ} {d e : ℝ}
    (h0 : 0 ≤ ev P u.upper h) (h1 : 0 ≤ ev Q v.upper h)
    (hu : u.Relative P h d) (hv : v.Relative Q h e) : (pair P Q u v).Relative (P∪Q) h (d+e) := by
  change ev (P∪Q) (fun D => _+_) h ≤ (d+e)*ev (P∪Q) (join P Q u.upper v.upper) h
  rw [ev_plus]
  simp only [join_ev P Q hPQ]
  nlinarith only [mul_le_mul_of_nonneg_right hu h1,mul_le_mul_of_nonneg_left hv h0]

end Bank

def tr (k : ℕ) : Coef := fun D => if D.card ≤ k then (-1)^D.card else 0

def layer (k : ℕ) : Coef := fun D => if D.card = k then 1 else 0

/-- An even Bonferroni upper and its first unretained term. -/
def block (k : ℕ) : Bank := ⟨tr (2*k), layer (2*k+1)⟩

lemma block_thin (k : ℕ) : (block k).Thin := by
  intro D
  simp only [block,tr,layer]
  split_ifs <;> simp_all

lemma block_support (P : Finset ℕ) (k : ℕ) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ p ∈ P, Real.log p ≤ K) : (block k).Supported P ((2*k+1)*K) := by
  intro D hD h'
  have hc : D.card ≤ 2*k+1 := by
    by_contra! hn
    simp [block,tr,layer,show ¬D.card ≤ 2*k by omega,hn.ne'] at h'
  calc ∑ p ∈ D, Real.log p ≤ (D.card : ℝ)*K := by
         simpa using sum_le_card_nsmul D (fun p : ℕ => Real.log p) K (fun p hp => h _ (hD hp))
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hK

lemma layer_nonneg (P : Finset ℕ) (k : ℕ) (h : ℕ → ℝ) (h0 : ∀ p ∈ P, 0 ≤ h p) : 0 ≤ ev P (layer k) h := by
  apply sum_nonneg
  intro D hD
  exact mul_nonneg (by simp [layer]; split_ifs <;> norm_num)
    (prod_nonneg fun p hp => h0 _ (mem_powerset.mp hD hp))

private lemma tr_step (k : ℕ) {p : ℕ} {D : Finset ℕ} (hp : p ∉ D) :
    tr k (insert p D) = -tr k D + (-1)^k * layer k D := by
  unfold tr layer
  rw [card_insert_of_notMem hp]
  rcases lt_trichotomy D.card k with h|h|h
  · simp [Nat.succ_le_of_lt h,h.le,h.ne,pow_succ]
  · simp [h]
  · simp [Nat.not_le.mpr h,show ¬D.card+1 ≤ k by omega,h.ne']

private lemma ev_insert (P : Finset ℕ) (c : Coef) (h : ℕ → ℝ) {p : ℕ} (hp : p ∉ P) :
    ev (insert p P) c h = ev P c h + ∑ D ∈ P.powerset, c (insert p D) * (h p * ∏ q ∈ D, h q) := by
  unfold ev
  rw [sum_powerset_insert hp]
  congr 1
  exact sum_congr rfl fun D hD => by rw [prod_insert <| notMem_mono (mem_powerset.mp hD) hp]

private lemma tr_insert (P : Finset ℕ) (h : ℕ → ℝ) (k : ℕ) {p : ℕ} (hp : p ∉ P) :
    ev (insert p P) (tr k) h = (1-h p)*ev P (tr k) h + h p*(-1)^k*ev P (layer k) h := by
  rw [ev_insert _ _ _ hp, show (1-h p)*ev P (tr k) h + h p*(-1)^k*ev P (layer k) h =
    ev P (tr k) h + (h p*(-1)^k*ev P (layer k) h-h p*ev P (tr k) h) by ring]
  unfold ev
  simp only [mul_sum, ←sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro D hD
  rw [tr_step k (notMem_mono (mem_powerset.mp hD) hp)]
  ring

lemma tr_sign (P : Finset ℕ) (h : ℕ → ℝ) (k : ℕ) (hx : ∀ p ∈ P, h p ∈ Set.Icc 0 1) :
    0 ≤ (-1:ℝ)^k * (ev P (tr k) h - mass P h) := by
  induction P using Finset.induction_on with
  | empty => simp [mass,ev,tr]
  | @insert p P hp ih =>
    have ha := hx p (mem_insert_self ..)
    have hd : ∀ q ∈ P, h q ∈ Set.Icc 0 1 := fun q hq => hx _ (mem_insert_of_mem hq)
    have hmass : mass (insert p P) h = (1-h p) * mass P h := prod_insert hp
    have hs : (-1:ℝ)^k * (-1)^k = 1 := by rw [←mul_pow]; norm_num
    rw [tr_insert P h k hp, hmass, show (-1:ℝ)^k * ((1-h p)*ev P (tr k) h +
        h p*(-1)^k*ev P (layer k) h - (1-h p)*mass P h) = (1-h p)*((-1)^k*(ev P (tr k) h-mass P h))+
        h p*((-1)^k*(-1)^k)*ev P (layer k) h by ring, hs, mul_one]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr ha.2) (ih hd))
      (mul_nonneg ha.1 (layer_nonneg P k h fun q hq => (hd q hq).1))

lemma block_sand (P : Finset ℕ) (h : ℕ → ℝ) (k : ℕ) (hx : ∀ p ∈ P, h p ∈ Set.Icc 0 1) :
    (block k).Sand P h := by
  have hU := tr_sign P h (2*k) hx
  have hL := tr_sign P h (2*k+1) hx
  have hpow : (-1:ℝ)^(2*k) = 1 := by simp [pow_mul]
  have hc (D) : tr (2*k+1) D = tr (2*k) D-layer (2*k+1) D := by
    unfold tr layer
    rcases le_or_gt D.card (2*k) with hh|hh
    · simp [hh,show D.card ≤ 2*k+1 by omega, show D.card ≠ 2*k+1 by omega]
    · by_cases hdd : D.card = 2*k+1
      · simp [hdd,pow_succ,hpow]
      · simp [hdd,Nat.not_le.mpr hh, show ¬D.card ≤ 2*k+1 by omega]
  have he : ev P (tr (2*k+1)) h = ev P (tr (2*k)) h - ev P (layer (2*k+1)) h := by
    simp [ev,hc,sub_mul,sum_sub_distrib]
  simp only [hpow,pow_succ,one_mul,he] at hU hL
  change mass P h ≤ ev P (tr (2*k)) h ∧ ev P (tr (2*k)) h - ev P (layer (2*k+1)) h ≤ mass P h
  exact ⟨by linarith,by linarith⟩

lemma layer_zero (P : Finset ℕ) (h : ℕ → ℝ) : ev P (layer 0) h = 1 := by
  unfold ev layer
  simp [ite_mul]

lemma layer_insert (P : Finset ℕ) (h : ℕ → ℝ) (k : ℕ) {p : ℕ} (hp : p ∉ P) :
    ev (insert p P) (layer (k+1)) h = ev P (layer (k+1)) h + h p*ev P (layer k) h := by
  rw [ev_insert _ _ _ hp]
  congr 1
  unfold ev layer
  rw [mul_sum]
  apply sum_congr rfl
  intro D hD
  rw [card_insert_of_notMem (notMem_mono (mem_powerset.mp hD) hp)]
  simp only [Nat.add_right_cancel_iff]
  ring

private lemma taylor (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (k : ℕ) :
    x^(k+1) + (k+1)*y*x^k ≤ (x+y)^(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := mul_le_mul_of_nonneg_right ih (add_nonneg hx hy)
    simp only [pow_succ, Nat.cast_add, Nat.cast_one] at *
    nlinarith only [h1,mul_nonneg (mul_nonneg (by positivity : 0 ≤ (k:ℝ)+1) (sq_nonneg y))
      (pow_nonneg hx k)]

theorem layer_bound (P : Finset ℕ) (h : ℕ → ℝ) (hx : ∀ p ∈ P, 0 ≤ h p) (k : ℕ) :
    ev P (layer k) h * k.factorial ≤ (∑ q ∈ P, h q)^k := by
  induction P using Finset.induction_on generalizing k with
  | empty => cases k <;> simp [ev,layer]
  | @insert p P hp ih =>
    have hp0 := hx p (mem_insert_self ..)
    have hd : ∀ q ∈ P, 0 ≤ h q := fun q hq => hx _ (mem_insert_of_mem hq)
    cases k with
    | zero => simp [layer_zero]
    | succ k =>
      rw [layer_insert P h k hp, sum_insert hp, add_comm (h p)]
      apply LE.le.trans _ (taylor _ _ (sum_nonneg hd) hp0 k)
      have ha := ih hd (k+1)
      have hb := mul_le_mul_of_nonneg_left (ih hd k) (by positivity : 0 ≤ ((k:ℝ)+1)*h p)
      rw [add_mul]
      apply add_le_add ha
      simpa [Nat.factorial_succ,mul_assoc,mul_left_comm,mul_comm] using hb

/-- Width in the independent congruence model for one harmonic-mass-capped prime block. -/
def recp (p : ℕ) : ℝ := 1 / (p:ℝ)

def σ (P : Finset ℕ) : ℝ := ∑ p ∈ P, recp p

lemma recp_half {p : ℕ} (hp : p.Prime) : recp p ∈ Set.Icc 0 (1/2 : ℝ) := by
  constructor
  · dsimp [recp]; positivity
  · exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hp.two_le)

lemma recp_unit {p : ℕ} (hp : p.Prime) : recp p ∈ Set.Icc 0 1 :=
  ⟨(recp_half hp).1,(recp_half hp).2.trans (by norm_num)⟩

lemma exp_lower (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) :
    Real.exp (-2 * σ P) ≤ mass P recp := by
  rw [σ,mul_sum,Real.exp_sum]
  apply prod_le_prod (fun _ _ => (Real.exp_pos _).le)
  intro p h
  obtain ⟨h0,h1⟩ := recp_half (hp p h)
  set x := recp p
  have hx : 0 < 1-x := by linarith
  rw [←Real.exp_log hx, Real.exp_le_exp]
  apply LE.le.trans _ (Real.one_sub_inv_le_log_of_pos hx)
  rw [le_sub_comm, ←one_div,div_le_iff₀ hx]
  nlinarith only [mul_nonneg h0 (sub_nonneg.mpr h1)]

lemma mass_nonneg (P : Finset ℕ) (h : ℕ → ℝ) (hx : ∀ p ∈ P, h p ∈ Set.Icc 0 1) : 0 ≤ mass P h :=
  prod_nonneg fun p hp => sub_nonneg.mpr (hx p hp).2

def rCost (k : ℕ) (P : Finset ℕ) : ℝ := Real.exp 4 * (σ P ^ (2*k+1)/(2*k+1).factorial)

lemma block_relative (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) (hs : σ P ≤ 2) (k : ℕ) :
    (block k).Relative P recp (rCost k P) := by
  have hu := (block_sand P recp k (fun p h => recp_unit (hp p h))).1
  have hlow : Real.exp (-4) ≤ ev P (block k).upper recp :=
    (Real.exp_le_exp.mpr (by linarith : (-4:ℝ) ≤ -2 * σ P)).trans ((exp_lower P hp).trans hu)
  have hmul : 1 ≤ Real.exp 4 * ev P (block k).upper recp := by
    rw [←show Real.exp 4 * Real.exp (-4) = 1 by rw [←Real.exp_add]; norm_num]
    exact mul_le_mul_of_nonneg_left hlow (Real.exp_pos 4).le
  have hband : 0 ≤ σ P := sum_nonneg fun p h => (recp_half (hp p h)).1
  set R : ℝ := σ P ^ (2*k+1)/(2*k+1).factorial
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hw : ev P (block k).width recp ≤ R :=
    (le_div_iff₀ (by positivity : 0 < ((2*k+1).factorial:ℝ))).mpr
      (layer_bound P recp (fun p h => (recp_half (hp p h)).1) _)
  change ev P (block k).width recp ≤ (Real.exp 4*R)*ev P (block k).upper recp
  calc _ ≤ R := hw
       _ = R*1 := (mul_one _).symm
       _ ≤ R*(Real.exp 4*_) := mul_le_mul_of_nonneg_left hmul hR
       _ = _ := by ring

/-- Descending geometric sequence of upper endpoints and its finite cumulative prime sets. -/
def edge (y : ℝ) (j : ℕ) := y ^ ((1/2 : ℝ)^j)
def cumulative (P : Finset ℕ) (y : ℝ) (j : ℕ) := P.filter (fun p : ℕ => edge y j < p)
def band (P : Finset ℕ) (y : ℝ) (j : ℕ) := P.filter (fun p : ℕ => edge y (j+1) < p ∧ (p:ℝ) ≤ edge y j)

lemma edge_antistep (y : ℝ) (hy : 1 ≤ y) (j : ℕ) : edge y (j+1) ≤ edge y j := by
  apply Real.rpow_le_rpow_of_exponent_le hy
  rw [pow_succ]
  linarith [show (0:ℝ) ≤ (1/2:ℝ)^j by positivity]

lemma finish_edge (y : ℝ) (hy : 1 < y) : ∃ M : ℕ, edge y M < 2 := by
  have hy' := Real.log_pos hy
  obtain ⟨M,hM⟩ := exists_pow_lt_of_lt_one (div_pos (Real.log_pos (show (1:ℝ) < 2 by norm_num)) hy')
      (show (1/2:ℝ) < 1 by norm_num)
  refine ⟨M,(Real.log_lt_log_iff (Real.rpow_pos_of_pos (zero_lt_one.trans hy) _) (by norm_num)).mp ?_⟩
  simpa only [edge,Real.log_rpow (zero_lt_one.trans hy)] using (lt_div_iff₀ hy').mp hM

lemma zero_cumulative (P : Finset ℕ) (y : ℝ) (hu : ∀ p ∈ P, (p:ℝ) ≤ y) : cumulative P y 0 = ∅ := by
  ext p
  simp only [cumulative, mem_filter,edge,pow_zero,Real.rpow_one,notMem_empty,iff_false,not_and]
  exact fun hp => (hu _ hp).not_gt

lemma last_cumulative (P : Finset ℕ) (y : ℝ) (M : ℕ) (hp : ∀ p ∈ P,p.Prime) (hM : edge y M < 2) :
    cumulative P y M = P := filter_true_of_mem fun p h => hM.trans_le (by exact_mod_cast (hp p h).two_le)

lemma cumulative_step (P : Finset ℕ) (y : ℝ) (hy : 1 ≤ y) (j : ℕ) :
    cumulative P y (j+1) = cumulative P y j ∪ band P y j := by
  ext p
  simp only [cumulative, band, mem_union, mem_filter]
  have hh := edge_antistep y hy j
  constructor
  · rintro ⟨h,t⟩
    rcases lt_or_ge (edge y j) (p:ℝ) with a|a
    · exact Or.inl ⟨h,a⟩
    · exact Or.inr ⟨h,t,a⟩
  · rintro (⟨h,t⟩|⟨h,t,_⟩)
    · exact ⟨h,hh.trans_lt t⟩
    · exact ⟨h,t⟩

lemma band_disj (P : Finset ℕ) (y : ℝ) (j : ℕ) : Disjoint (cumulative P y j) (band P y j) := by
  intro T hX hY p hp
  exact False.elim ((mem_filter.mp (hY hp)).2.2.not_gt (mem_filter.mp (hX hp)).2)

lemma band_cap (P : Finset ℕ) (y : ℝ) (hy : 0 ≤ y) (j : ℕ) (hp : ∀ p ∈ P,p.Prime) :
    σ (band P y j) ≤ 2 :=
  ScalarBlock2.block_recp y hy j _ fun _ h => ⟨hp _ (mem_filter.mp h).1,(mem_filter.mp h).2⟩

lemma band_support (P : Finset ℕ) (y : ℝ) (hy : 1 < y) (j k : ℕ) (hp : ∀ p ∈ P,p.Prime) :
    (block (k+j)).Supported (band P y j) (((1/2:ℝ)^j * ((2*(k+j)+1:ℕ):ℝ)) * Real.log y) := by
  have py := zero_lt_one.trans hy
  have l0 := (Real.log_pos hy).le
  convert block_support (band P y j) (k+j) (K := (1/2:ℝ)^j * Real.log y) (by positivity) (by
    intro p h
    obtain ⟨h',_,he⟩ := mem_filter.mp h
    have q := Real.log_le_log (by exact_mod_cast (hp p h').pos) he
    rwa [edge,Real.log_rpow py] at q) using 1; push_cast; ring

/-- Assembled support, pointwise sandwich and independent-model relative width. -/
structure Good (b : Bank) (P : Finset ℕ) (t δ : ℝ) : Prop where
  thin : b.Thin
  supp : b.Supported P t
  sand : ∀ h : ℕ → ℝ, (∀ p ∈ P,h p ∈ Set.Icc 0 1) → b.Sand P h
  model : b.Relative P recp δ

theorem Good.pair {b c : Bank} {P Q : Finset ℕ} {t z δ η : ℝ} (hPQ : Disjoint P Q)
    (hp : ∀ p ∈ P,p.Prime) (hq : ∀ q ∈ Q,q.Prime)
    (hb : Good b P t δ) (hc : Good c Q z η) : Good (b.pair P Q c) (P∪Q) (t+z) (δ+η) := by
  refine ⟨Bank.pair_thin hb.thin hc.thin,Bank.pair_support hPQ hb.supp hc.supp,?_,?_⟩
  · intro h hx
    have h1 : ∀ p ∈ P,h p ∈ Set.Icc 0 1 := fun _ h' => hx _ (mem_union_left _ h')
    have h2 : ∀ p ∈ Q,h p ∈ Set.Icc 0 1 := fun _ h' => hx _ (mem_union_right _ h')
    exact Bank.pair_sand hPQ (mass_nonneg _ _ h1) (mass_nonneg _ _ h2) (hb.sand _ h1) (hc.sand _ h2)
  · have h1 : ∀ p ∈ P,recp p ∈ Set.Icc 0 1 := fun p h => recp_unit (hp p h)
    have h2 : ∀ p ∈ Q,recp p ∈ Set.Icc 0 1 := fun p h => recp_unit (hq p h)
    exact Bank.pair_relative hPQ ((mass_nonneg _ _ h1).trans (hb.sand _ h1).1)
      ((mass_nonneg _ _ h2).trans (hc.sand _ h2).1) hb.model hc.model

lemma good_empty : Good (block 0) ∅ 0 0 := by
  refine ⟨block_thin 0,?_,fun h => block_sand _ h 0,?_⟩
  · intro D hD
    simp [subset_empty.mp hD]
  · simp [Bank.Relative,block,ev,layer]

def charge (y : ℝ) (k j : ℕ) : ℝ := ((1/2:ℝ)^j * ((2*(k+j)+1:ℕ):ℝ)) * Real.log y

theorem assemble (P : Finset ℕ) (y : ℝ) (hy : 1 < y) (hp : ∀ p ∈ P,p.Prime)
    (hu : ∀ p ∈ P,(p:ℝ) ≤ y) (k M : ℕ) : ∃ b : Bank, Good b (cumulative P y M)
      (∑ j ∈ range M, charge y k j) (∑ j ∈ range M, rCost (k+j) (band P y j)) := by
  induction M with
  | zero => simpa [zero_cumulative P y hu] using (show ∃ b : Bank, Good b ∅ 0 0 from ⟨_,good_empty⟩)
  | succ M ih =>
    obtain ⟨b,hb⟩ := ih
    have hp' : ∀ p ∈ band P y M,p.Prime := fun p h => hp p (mem_filter.mp h).1
    have hc : Good (block (k+M)) (band P y M) (charge y k M) (rCost (k+M) (band P y M)) :=
      ⟨block_thin _, band_support _ _ hy _ _ hp, fun h => block_sand _ h _,
        block_relative _ hp' (band_cap P y (zero_lt_one.trans hy).le M hp) _⟩
    rw [cumulative_step _ _ hy.le, sum_range_succ, sum_range_succ]
    exact ⟨_,Good.pair (band_disj P y M) (fun _ h => hp _ (mem_filter.mp h).1) hp' hb hc⟩

lemma Bank.ev_lower (b : Bank) (P : Finset ℕ) (h : ℕ → ℝ) :
    ev P b.lower h = ev P b.upper h - ev P b.width h := by
  simp [ev,lower,sub_mul,sum_sub_distrib]

lemma Bank.abs_upper {b : Bank} (hb : b.Thin) (D : Finset ℕ) : |b.upper D| ≤ 1 :=
  (le_add_of_nonneg_right (abs_nonneg _)).trans (hb D)

lemma Bank.abs_lower {b : Bank} (hb : b.Thin) (D : Finset ℕ) : |b.lower D| ≤ 1 :=
  (abs_sub _ _).trans (hb D)

/-- The two bounded polynomials envelope every hit vector in [0,1]^P, have
fixed-power denominator support, and in the independent model approximate the
true survival probability relatively to any prescribed accuracy. -/
theorem core {ε : ℝ} (hε : 0 < ε) : ∃ s : ℕ, 0 < s ∧ ∀ (y : ℝ), 1 < y → ∀ (P : Finset ℕ),
    (∀ p ∈ P,p.Prime ∧ (p:ℝ) ≤ y) → ∃ b : Bank,
    b.Thin ∧ b.Supported P ((s:ℝ)*Real.log y) ∧
    (∀ h : ℕ → ℝ,(∀ p ∈ P,h p ∈ Set.Icc 0 1) → b.Sand P h) ∧
    |ev P b.upper recp - mass P recp| ≤ ε*mass P recp ∧
    |ev P b.lower recp - mass P recp| ≤ ε*mass P recp := by
  set η := min (1/2:ℝ) (ε/2) with hh
  have hη : 0 < η := lt_min (by norm_num) (by linarith)
  obtain ⟨k,hk⟩ := ScalarBlock2.factorial_tail (by norm_num : 0 ≤ (2:ℝ)) (Real.exp_pos 4).le hη
  refine ⟨4*k+6,by omega,?_⟩
  intro y hy P hp
  have hp' : ∀ p ∈ P,p.Prime := fun p h => (hp p h).1
  obtain ⟨M,hM⟩ := finish_edge _ hy
  obtain ⟨b,hb⟩ := assemble P y hy hp' (fun p h => (hp p h).2) k M
  rw [last_cumulative _ _ _ hp' hM] at hb
  refine ⟨b,hb.thin,?_,hb.sand,?_⟩
  · intro D hD h
    apply (hb.supp D hD h).trans
    unfold charge
    rw [←sum_mul]
    apply mul_le_mul_of_nonneg_right _ (Real.log_pos hy).le
    exact_mod_cast ScalarBlock2.level_le k M
  · have hcap := hk k le_rfl (range M) (fun j => σ (band P y j)) (fun j _ =>
        ⟨sum_nonneg (fun p _ => by dsimp [recp]; positivity),band_cap P y (zero_lt_one.trans hy).le j hp'⟩)
    rw [mul_sum] at hcap
    change ∑ j ∈ range M, rCost (k+j) (band P y j) < η at hcap
    have h0 := exp_lower P hp'
    have hnon : 0 ≤ mass P recp := (Real.exp_pos _).le.trans h0
    have hS := hb.sand recp (fun p h => recp_unit (hp' p h))
    set U := ev P b.upper recp
    set V := mass P recp
    set W := ev P b.width recp
    have hU : V ≤ U := hS.1
    have hL : U-W ≤ V := hS.2
    have hU0 : 0 ≤ U := hnon.trans hU
    have hw : W ≤ η*U := hb.model.trans <| mul_le_mul_of_nonneg_right hcap.le hU0
    have hw' : W ≤ (1/2)*U := hw.trans <| mul_le_mul_of_nonneg_right (min_le_left _ _) hU0
    have hU2 : U ≤ 2*V := by linarith
    have hW : W ≤ ε*V := hw.trans (.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hU0) (by
      nlinarith only [mul_le_mul_of_nonneg_left hU2 hε.le]))
    rw [Bank.ev_lower]
    change |U-V| ≤ ε*V ∧ |U-W-V| ≤ ε*V
    rw [abs_of_nonneg (sub_nonneg.mpr hU),abs_of_nonpos (sub_nonpos.mpr hL)]
    constructor <;> linarith

/-- Converting the subset representation into ordinary squarefree divisor weights. -/
def den (P : Finset ℕ) : ℕ := ∏ p ∈ P, p

lemma den_pos (P : Finset ℕ) (hp : ∀ p ∈ P,p.Prime) : 0 < den P := prod_pos fun p h => (hp p h).pos

lemma den_squarefree (P : Finset ℕ) (hp : ∀ p ∈ P,p.Prime) : Squarefree (den P) := by
  refine Finset.squarefree_prod_of_pairwise_isCoprime (fun _ h _ h' hn => ?_) (fun p h => (hp p h).squarefree)
  exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hp _ h) (hp _ h')).mpr hn)

lemma subset_dvd {P T : Finset ℕ} (h : T ⊆ P) : den T ∣ den P := prod_dvd_prod_of_subset _ _ _ h

/-- Zero outside divisors of the block primorial. -/
def raw (P : Finset ℕ) (c : Coef) (d : ℕ) : ℝ := if d ∣ den P then c d.primeFactors else 0

lemma raw_den {P T : Finset ℕ} (hT : T ⊆ P) (hp : ∀ p ∈ P,p.Prime) (c : Coef) :
    raw P c (den T) = c T := by
  have he : (den T).primeFactors = T := Nat.primeFactors_prod fun p h => hp p (hT h)
  simp [raw,he,subset_dvd hT]

lemma sum_divs (P : Finset ℕ) (hp : ∀ p ∈ P,p.Prime) (f : ℕ → ℝ) :
    ∑ d ∈ (den P).divisors,f d = ∑ D ∈ P.powerset,f (den D) := by
  have hf : (den P).primeFactors=P := Nat.primeFactors_prod hp
  apply sum_bij' (fun d _ => d.primeFactors) (fun D _ => den D)
  · intro d hd
    apply mem_powerset.mpr
    rw [←hf]
    exact Nat.primeFactors_mono (Nat.mem_divisors.mp hd).1 (den_pos _ hp).ne'
  · exact fun _ h => Nat.mem_divisors.mpr ⟨subset_dvd (mem_powerset.mp h),(den_pos _ hp).ne'⟩
  · exact fun _ h => Nat.prod_primeFactors_of_squarefree ((den_squarefree P hp).squarefree_of_dvd
        (Nat.mem_divisors.mp h).1)
  · exact fun _ h => Nat.primeFactors_prod fun p h' => hp p (mem_powerset.mp h h')
  · exact fun _ h => (congrArg f (Nat.prod_primeFactors_of_squarefree ((den_squarefree P hp).squarefree_of_dvd
        (Nat.mem_divisors.mp h).1))).symm

lemma raw_model (P : Finset ℕ) (hp : ∀ p ∈ P,p.Prime) (c : Coef) :
    ∑ d ∈ (den P).divisors, raw P c d / d = ev P c recp := by
  rw [sum_divs _ hp]
  apply sum_congr rfl
  intro D hD
  rw [raw_den (mem_powerset.mp hD) hp, div_eq_mul_inv]
  simp [den,recp,one_div]

def hits (T : Finset ℕ) (p : ℕ) : ℝ := if p ∈ T then 1 else 0

lemma hit_unit (T : Finset ℕ) (p : ℕ) : hits T p ∈ Set.Icc 0 1 := by
  simp only [hits]; split <;> constructor <;> norm_num

lemma hit_mass {P T : Finset ℕ} (hT : T ⊆ P) : mass P (hits T) = if T=∅ then 1 else 0 := by
  by_cases h : T=∅
  · simp [h,mass,hits]
  · obtain ⟨p,hp⟩ := nonempty_iff_ne_empty.mpr h
    simp only [if_neg h]
    exact prod_eq_zero (hT hp) (by simp [hits,hp])

lemma raw_hit {P T : Finset ℕ} (hT : T ⊆ P) (hp : ∀ p ∈ P,p.Prime) (c : Coef) :
    ∑ d ∈ (den T).divisors,raw P c d = ev P c (hits T) := by
  rw [sum_divs T (fun p h => hp p (hT h)),ev]
  have hsub : T.powerset ⊆ P.powerset := powerset_mono.mpr hT
  calc _ = ∑ D ∈ T.powerset, c D * ∏ p ∈ D,hits T p := by
         apply sum_congr rfl
         intro D hD
         have hd := mem_powerset.mp hD
         rw [raw_den (hd.trans hT) hp,prod_eq_one fun p h => by simp [hits,hd h],mul_one]
       _ = _ := sum_subset hsub (by
         intro D _ h
         obtain ⟨p,hp',hT'⟩ := not_subset.mp (fun g => h (mem_powerset.mpr g))
         rw [prod_eq_zero hp' (by simp [hits,hT']),mul_zero])

lemma log_den (P : Finset ℕ) (hp : ∀ p ∈ P,p.Prime) : Real.log (den P) = ∑ p ∈ P,Real.log p := by
  rw [den, Nat.cast_prod,Real.log_prod]
  exact fun p h => by exact_mod_cast (hp p h).ne_zero

/-- Conventional finite-level upper and lower weights, simultaneously valid on every hit set. -/
structure Weights (P : Finset ℕ) (y : ℝ) (s : ℕ) (ε : ℝ) where
  high : ℕ → ℝ
  low : ℕ → ℝ
  cap : ∀ d, |high d| ≤ 1 ∧ |low d| ≤ 1
  sparse : ∀ d, high d ≠ 0 ∨ low d ≠ 0 → Squarefree d ∧ d ∣ den P ∧ (d:ℝ) ≤ y^s
  high_pt : ∀ T ⊆ P, (if T=∅ then (1:ℝ) else 0) ≤ ∑ d ∈ (den T).divisors,high d
  low_pt : ∀ T ⊆ P, (∑ d ∈ (den T).divisors,low d) ≤ if T=∅ then (1:ℝ) else 0
  high_mean : |(∑ d ∈ (den P).divisors,high d/d) - mass P recp| ≤ ε*mass P recp
  low_mean : |(∑ d ∈ (den P).divisors,low d/d) - mass P recp| ≤ ε*mass P recp

theorem weights {ε : ℝ} (hε : 0 < ε) : ∃ s : ℕ, 0<s ∧ ∀ (y : ℝ), 1<y → ∀ P : Finset ℕ,
    (∀ p ∈ P,p.Prime ∧ (p:ℝ) ≤ y) → Nonempty (Weights P y s ε) := by
  obtain ⟨s,hs,hc⟩ := core hε
  refine ⟨s,hs,?_⟩
  intro y hy P hp
  obtain ⟨b,hthin,hsupp,hsand,hhi,hlo⟩ := hc y hy P hp
  have hP : ∀ p ∈ P,p.Prime := fun p h => (hp p h).1
  let hi := raw P b.upper
  let lo := raw P b.lower
  refine ⟨⟨hi,lo,?_,?_,?_,?_,by simpa only [hi,raw_model P hP] using hhi,
    by simpa only [lo,raw_model P hP] using hlo⟩⟩
  · intro d
    by_cases h : d ∣ den P
    · simpa only [hi,lo,raw,if_pos h] using And.intro (Bank.abs_upper hthin d.primeFactors) (Bank.abs_lower hthin d.primeFactors)
    · simp [hi,lo,raw,h]
  · intro d h
    by_cases hd : d ∣ den P
    · have hSf := (den_squarefree P hP).squarefree_of_dvd hd
      refine ⟨hSf,hd,?_⟩
      have hD : d.primeFactors ⊆ P := by
        rw [←show (den P).primeFactors=P from Nat.primeFactors_prod hP]
        exact Nat.primeFactors_mono hd (den_pos _ hP).ne'
      have h' : b.upper d.primeFactors ≠ 0 ∨ b.width d.primeFactors ≠ 0 := by
        contrapose! h
        simp [hi,lo,raw,hd,Bank.lower,h]
      have hl := hsupp _ hD h'
      rw [←log_den _ (fun p h => hP p (hD h)),den,Nat.prod_primeFactors_of_squarefree hSf,
        ←Real.log_pow] at hl
      exact (Real.log_le_log_iff (by exact_mod_cast Nat.pos_of_ne_zero hSf.ne_zero)
        (pow_pos (zero_lt_one.trans hy) s)).mp hl
    · simp [hi,lo,raw,hd] at h
  · intro T hT
    rw [←hit_mass hT,show ∑ d ∈ (den T).divisors,hi d = ev P b.upper (hits T) from raw_hit hT hP _]
    exact (hsand _ fun p _ => hit_unit T p).1
  · intro T hT
    rw [←hit_mass hT,show ∑ d ∈ (den T).divisors,lo d = ev P b.lower (hits T) from raw_hit hT hP _,Bank.ev_lower]
    exact (hsand _ fun p _ => hit_unit T p).2
end
end Erdos970.Core5
