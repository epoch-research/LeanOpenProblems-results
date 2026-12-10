import Submission.Proof.Poly15
import Submission.Proof.Grid15

/-! Grouping the true no-hit budget widths over an entire bin of labels. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.CostPoly15
open Finset

noncomputable section

theorem W_nonneg (r : ℕ → ℕ) (g : ℕ → ℝ) (hg : ∀ i, 0 ≤ g i ∧ g i ≤ 1) (n t : ℕ) :
    0 ≤ W r g n t := by
  unfold W width
  have ⟨hl,hu⟩ := sandwich (fun i ↦ (r i:ℝ)) g hg n n ((t:ℕ):ℝ)
  linarith

theorem W_sum (r : ℕ → ℕ) (g : ℕ → ℝ) (n t : ℕ) (ht : ∀ i<n, r i ≤ t) :
    W r g n t = ∑ i ∈ range n, g i * W r g i (t-r i) := by
  induction n with
  | zero => simp [W,width,eval]
  | succ n ih =>
    rw [W_step,if_neg (not_lt.mpr (ht n (by omega))),sum_range_succ]
    rw [ih (fun i hi ↦ ht i (by omega))]

theorem W_le_one (r : ℕ → ℕ) (hr : Monotone r) (g : ℕ → ℝ) (hg : ∀ i, 0 ≤ g i)
    (n t : ℕ) (hσ : ∑ i∈range n, g i ≤ 1) : W r g n t ≤ 1 := by
  induction n using Nat.strong_induction_on generalizing t with
  | h n ih =>
    cases n with
    | zero => simp [W,width,eval]
    | succ n =>
      by_cases hx : t<r n
      · simp [W_step,hx]
      have ht : ∀ i < n+1, r i ≤ t := fun i hi ↦ (hr (by omega : i≤n)).trans (Nat.le_of_not_gt hx)
      rw [W_sum r g _ _ ht]
      refine le_trans (sum_le_sum (fun i hi ↦ ?_)) hσ
      have hlt := mem_range.mp hi
      have q := ih i hlt (t-r i) (le_trans (sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (Nat.le_of_lt hlt)) (fun j _ _ ↦ hg j)) hσ)
      exact (mul_le_mul_of_nonneg_left q (hg i)).trans (by simp)

theorem W_prefix (r : ℕ → ℕ) (hr : Monotone r) (g : ℕ → ℝ) (hg : ∀ i, 0 ≤ g i ∧ g i ≤ 1)
    (n m t : ℕ) (hm : n ≤ m) (hσ : ∑ i∈range m, g i ≤ 1) :
    W r g n t ≤ W r g m t := by
  induction m with
  | zero =>
    have : n=0 := by omega
    simp [this]
  | succ m ih =>
    by_cases hn : n=m+1
    · simp [hn]
    have hσ' : ∑ i∈range m, g i ≤ 1 := by rw [sum_range_succ] at hσ; linarith [(hg m).1]
    apply (ih (by omega) hσ').trans
    rw [W_step]
    split_ifs
    · exact W_le_one _ hr _ (fun i ↦ (hg i).1) _ _ hσ'
    · linarith [mul_nonneg (hg m).1 (W_nonneg r g hg m (t - r m))]

/-- Sums of increments in a single common-cost bin. One zero-mass sentinel can be
inserted before its genuine labels, including when the bin is otherwise empty. -/
theorem block_known (r : ℕ → ℕ) (hr : Monotone r) (g : ℕ → ℝ) (hg : ∀ i, 0 ≤ g i ∧ g i ≤ 1)
    (n m t R : ℕ) (hR : ∀ i < m, r (n+i)=R) (ht : R≤t) (hσ : ∑ i∈range (n+m), g i≤1) :
    W r g (n+m) t ≤ W r g n t + (∑ i∈range m, g (n+i)) * W r g (n+m) (t-R) := by
  suffices id : W r g (n+m) t = W r g n t + ∑ i∈range m, g (n+i) * W r g (n+i) (t-R) by
    rw [id,sum_mul]; gcongr with i hi
    · exact (hg _).1
    · have hh := mem_range.mp hi
      exact W_prefix r hr g hg (n+i) (n+m) _ (by omega) hσ
  induction m with
  | zero => simp
  | succ m ih =>
    have hσ' : ∑ i∈range (n+m), g i≤1 := by rw [show n+(m+1)=(n+m)+1 by omega, sum_range_succ] at hσ; linarith [(hg (n+m)).1]
    rw [show n+(m+1)=(n+m)+1 by omega,W_step,hR m (by omega),if_neg (not_lt.mpr ht),sum_range_succ,
      ih (fun i hi ↦ hR i (by omega)) hσ']; ring

/-- Pointwise majorant: the only error below `R` is the short strip since the prior reset;
above `R` it is a multiplicative shift. This is suitable for any nonnegative weight. -/
theorem block_price (r : ℕ → ℕ) (hr : Monotone r) (g : ℕ → ℝ) (hg : ∀ i, 0 ≤ g i ∧ g i ≤ 1)
    (n m t P R : ℕ) (b A : ℝ) (hR : ∀ i < m, r (n+i)=R) (hσ : ∑ i∈range (n+m), g i≤1)
    (hbase : t<P → 1 ≤ W r g n t)
    (hreset : P≤t → t<R → 1-A ≤ W r g n t) (hb : ∑ i∈range m, g (n+i) ≤ b) :
    W r g (n+m) t ≤ W r g n t + (if P≤t ∧ t<R then A else 0) +
      if R≤t then b * W r g (n+m) (t-R) else 0 := by
  split_ifs with hs fit fit
  · omega
  · linarith [W_le_one r hr g (fun i ↦ (hg i).1) (n+m) t hσ,hreset hs.1 hs.2]
  · have hk := block_known r hr g hg n m t R hR fit hσ
    linarith [mul_le_mul_of_nonneg_right hb (W_nonneg r g hg (n+m) (t-R))]
  · linarith [W_le_one r hr g (fun i ↦ (hg i).1) (n+m) t hσ,hbase (by omega)]

/-- Integrate the block price over a finite budget window. The last sum is a true
translation, not a truncation at the old label count. -/
theorem price_sum (U V K : ℕ → ℝ) {P R T : ℕ} (_pR : P≤R) (RT : R≤T)
    (A b : ℝ) (hK : ∀ t, 0≤K t)
    (h : ∀ t, V t ≤ U t + (if P≤t ∧ t<R then A else 0) + if R≤t then b*V (t-R) else 0) :
    ∑ t ∈ range T, K t * V t ≤ (∑ t ∈ range T, K t * U t) +
      A * (∑ t ∈ Ico P R, K t) + b * ∑ u ∈ range (T-R), K (R+u) * V u := by
  apply le_trans (sum_le_sum (s:=range T) (fun i _ ↦ mul_le_mul_of_nonneg_left (h i) (hK i)))
  simp only [mul_add,sum_add_distrib]
  have hs : (∑ t ∈ range T, K t * (if P≤t ∧ t<R then A else 0)) = A*∑ t ∈ Ico P R, K t := by
    rw [mul_sum]
    simp only [mul_ite,mul_zero,← sum_filter]
    convert! sum_congr rfl (fun i (_ : i ∈ Ico P R) ↦ mul_comm (K i) A) using 2
    ext i; simp only [mem_filter,mem_Ico,mem_range]; omega
  have hl : (∑ t ∈ range T, K t * (if R≤t then b*V (t-R) else 0)) = b*∑ u ∈ range (T-R), K (R+u)*V u := by
    conv_lhs => rw [← Nat.add_sub_of_le RT,sum_range_add]
    have hz : (∑ i ∈ range R, K i*(if R ≤ i then b*V (i-R) else 0))=0 := sum_eq_zero (fun i hi ↦ by simp [not_le.mpr (mem_range.mp hi)])
    rw [hz,zero_add,mul_sum]
    apply sum_congr rfl; intro u _; simp; ring
  rw [hs,hl]

/-- The three real moment inequalities on a rounded bin. Z and M are raw grid sums
(regardless of normalization); the exponential is also a left-endpoint sum. -/
theorem moments (U V : ℕ → ℝ) {P R T : ℕ} (pR : P≤R) (RT : R≤T)
    (A b η : ℝ) (A0 : 0≤A) (b0 : 0≤b) (η0 : 0≤η) (v0 : ∀ t, 0≤V t)
    (h : ∀ t, V t ≤ U t + (if P≤t ∧ t<R then A else 0) + if R≤t then b*V (t-R) else 0) :
    let Z := fun F : ℕ → ℝ => ∑ t ∈ range T, F t
    let M := fun F : ℕ → ℝ => ∑ t ∈ range T, (t+1:ℝ)*F t
    let E := fun F : ℕ → ℝ => ∑ t ∈ range T, Real.exp (η*t)*F t
    Z V * (1-b) ≤ Z U + (R-P:ℕ)*A ∧
      M V * (1-b) ≤ M U + (R-P:ℕ)*R*A + b*R*Z V ∧
      E V *(1-b*Real.exp (η*R)) ≤ E U + (R-P:ℕ)*Real.exp (η*R)*A := by
  dsimp
  have hsub := range_subset_range.mpr (Nat.sub_le T R)
  have zle := sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ ↦ v0 j)
  have zu := price_sum U V (fun _ ↦ 1) pR RT A b (fun i ↦ by norm_num) h
  simp only [one_mul,sum_const,Nat.card_Ico,nsmul_eq_mul,mul_one] at zu
  constructor
  · linarith [mul_le_mul_of_nonneg_left zle b0]
  constructor
  · have mcap : (∑ i ∈ Ico P R,(i+1:ℝ)) ≤ (R-P:ℕ)*R := by
      calc
        _ ≤ ∑ _i ∈ Ico P R, (R:ℝ) := sum_le_sum (fun i hi ↦ by exact_mod_cast Nat.succ_le_of_lt (mem_Ico.mp hi).2)
        _ = _ := by simp
    have shift : (∑ i ∈ range (T-R), (↑(R+i)+1:ℝ)*V i) ≤
        (R:ℝ)*(∑ i ∈ range T, V i) + ∑ i ∈ range T, (i+1:ℝ)*V i := by
      calc
        _ ≤ ∑ i ∈ range T, ((R:ℝ)+i+1)*V i := by simpa using sum_le_sum_of_subset_of_nonneg (f:=(fun i : ℕ => ((R:ℝ)+i+1)*V i)) hsub (fun i _ _ ↦ mul_nonneg (by positivity) (v0 i))
        _ = _ := by rw [mul_sum,←sum_add_distrib]; apply sum_congr rfl; intro i _; ring
    have hh := price_sum U V (fun i ↦ (i+1:ℝ)) pR RT A b (fun i ↦ by positivity) h
    linarith [mul_le_mul_of_nonneg_left mcap A0,mul_le_mul_of_nonneg_left shift b0]
  · have ecap : (∑ i ∈ Ico P R,Real.exp (η*i)) ≤ (R-P:ℕ)*Real.exp (η*R) := by
      calc
        _ ≤ ∑ _i ∈ Ico P R, Real.exp (η*R) := sum_le_sum (fun i hi ↦ by
          apply Real.exp_le_exp.mpr; gcongr; exact_mod_cast (mem_Ico.mp hi).2.le)
        _ = _ := by simp
    have shift : (∑ i ∈ range (T-R), Real.exp (η*(R+i:ℕ))*V i) ≤
        Real.exp (η*R)*(∑ i ∈ range T, Real.exp (η*i)*V i) := by
      calc
        _ ≤ ∑ i ∈ range T, Real.exp (η*(R+i:ℕ))*V i := sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ ↦ mul_nonneg (Real.exp_pos _).le (v0 i))
        _ = _ := by rw [mul_sum]; apply sum_congr rfl; intro i _; rw [Nat.cast_add,mul_add,Real.exp_add,mul_assoc]
    have hh := price_sum U V (fun i ↦ Real.exp (η*i)) pR RT A b (fun i ↦ (Real.exp_pos _).le) h
    linarith [mul_le_mul_of_nonneg_left ecap A0,mul_le_mul_of_nonneg_left shift b0]

open Erdos970.ShelfGrid15
def Pbin (j:ℕ) := if j=1 then 0 else j

/-- Direct link from microscopic true width controls at 500 coarse shelf prices to
the terminal integral estimate. The hypotheses are two mass conditions and the lower
price on the reset strip (which `W_lower` can discharge by a prior half-shelf mass).
`T` denotes the finite cutoff IN UNITS of 1/J. -/
theorem grid (r : ℕ → ℕ) (hr : Monotone r) (g : ℕ → ℝ) (hg : ∀ i, 0 ≤ g i ∧ g i ≤ 1)
    (cut : ℕ → ℕ) (c0 : cut 0=0) (cmp : Monotone cut) (σ : ∑ i∈range (cut J),g i ≤ 1)
    (T : ℕ) (hT : J+1≤T) (hc : ∀ j ∈ Icc 1 J, ∀ i < cut j - cut (j-1), r (cut (j-1)+i)=j+1)
    (hmass : ∀ j ∈ Icc 1 J, ∑ i∈range (cut j - cut (j-1)),g (cut (j-1)+i) ≤ 1/(parM j:ℝ))
    (hbase : ∀ j ∈ Icc 1 J, ∀ t < Pbin j, 1 ≤ W r g (cut (j-1)) t)
    (hreset : ∀ j ∈ Icc 1 J, ∀ t ∈ Ico (Pbin j) (j+1), 1-(parA j:ℝ)/parD j ≤ W r g (cut (j-1)) t) :
    (∑ t∈range T,(t+1:ℝ)*W r g (cut J) t) / J^2 ≤ 0.758 ∧
      (∑ t∈range T,Real.exp ((2/(J:ℝ))*t)*W r g (cut J) t) / J ≤ 15 := by
  let U (j:ℕ) := W r g (cut j)
  let z (j:ℕ) := ((∑ t∈range T,U j t)/J)*S
  let m (j:ℕ) := ((∑ t∈range T,(t+1:ℝ)*U j t)/J^2)*S
  let e (j:ℕ) := ((∑ t∈range T,Real.exp ((2/(J:ℝ))*t)*U j t)/J)*S
  have H := budget z m e (by simp [z,m,e,U,c0,W,width,eval]) (fun j hj ↦ by
    let M := parM j; let D:=parD j; let Q:=parQ j; let A:=parA j; let F:=parF;let V:=parE j
    have hJ : j≤J := (mem_Icc.mp hj).2
    have hj1 : 1≤j := (mem_Icc.mp hj).1
    have cp : cut (j-1) ≤ cut j := cmp (Nat.sub_le j 1)
    have len : cut (j-1) + (cut j - cut (j-1)) = cut j := Nat.add_sub_of_le cp
    have hσ : ∑ i∈range (cut (j-1)+(cut j-cut (j-1))), g i≤1 := by
      rw [len]; exact le_trans (sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (cmp hJ)) (fun i _ _ ↦ (hg i).1)) σ
    have hP : Pbin j ≤ j+1 := by dsimp [Pbin]; split <;> omega
    have Hlen : j+1 - Pbin j= parH j := by dsimp [Pbin,parH]; split <;> omega
    have hD : 0 < D := by dsimp [D,parD]; omega
    have hM : 1 < M := by dsimp [M,parM,J]; omega
    have hF : 0 < F := by norm_num [F,parF,J]
    have h0b : 0 ≤ (1:ℝ)/M := by positivity
    have hall (t : ℕ) := block_price r hr g hg (cut (j-1)) (cut j - cut (j-1)) t (Pbin j) (j+1)
      ((1:ℝ)/M) ((A:ℝ)/D) (hc j hj) hσ (hbase j hj t) (fun a b => hreset j hj t (mem_Ico.mpr ⟨a,b⟩)) (hmass j hj)
    simp only [len] at hall
    obtain ⟨az,am,ae⟩ := moments (U (j-1)) (U j) hP (show j+1≤T by omega) ((A:ℝ)/D) ((1:ℝ)/M) (2/(J:ℝ))
      (by positivity) h0b (by norm_num [J]) (W_nonneg r g hg _) hall
    simp only [Hlen] at az am ae
    have hp0 : M*F ≥ V := by
      have hN : j ≤ 500 := hJ
      have hMF : 499*F ≤ M*F := Nat.mul_le_mul_right _ (by dsimp [M,parM,J]; omega)
      have hV : V ≤ (5*J+9*501)^2 := by dsimp [V,parE,parQ]; gcongr ; omega
      have hball : (5*J+9*501)^2 < 499*F := by norm_num [F,parF,J]
      omega
    have eqexp : Real.exp (2/(J:ℝ)*(j+1:ℕ)) ≤ (V:ℝ)/F := by
      have hjr : (j:ℝ)≤500 := by exact_mod_cast hJ
      have hG := exp_gauge (((j:ℝ)+1)/J) (by positivity) (by change _/500 ≤ _; linarith)
      convert! hG using 1
      · congr 1; push_cast; ring
      · dsimp [V,F,parE,parF,parQ]; push_cast; ring
    have esum : 0≤∑ t∈range T, Real.exp (2/(J:ℝ)*t)*U j t := sum_nonneg (fun i _ ↦ mul_nonneg (Real.exp_pos _).le (W_nonneg r g hg _ _))
    have htt : 0≤(parH j:ℝ) := by positivity
    have ae' : (∑ t∈range T, Real.exp (2/(J:ℝ)*t)*U j t)*(1-(1/(M:ℝ))*((V:ℝ)/F)) ≤
        (∑ t∈range T, Real.exp (2/(J:ℝ)*t)*U (j-1) t) + (parH j:ℝ)*((V:ℝ)/F) := by
      calc
        _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_sub_left (mul_le_mul_of_nonneg_left eqexp h0b) _) esum
        _ ≤ _ := ae
        _ ≤ _ := add_le_add_right (le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left eqexp htt) (by positivity : 0 ≤ (A:ℝ)/D)) (mul_le_of_le_one_right (by positivity) ((div_le_one (by exact_mod_cast hD)).mpr (by exact_mod_cast Nat.sub_le D _)))) _
    change _ * (((M-1)*J*D:ℕ):ℝ) ≤ (z _ * _ + _)*M ∧ _ ≤ m _ *_ + (Q:ℝ)*z j* _ + _ ∧ _ ≤ (M:ℝ)*(e _ * _ + _)
    simp only [z,m,e,Nat.cast_mul,Nat.cast_sub (show 1≤M by omega),Nat.cast_one,Nat.cast_pow]
    have dh : (D:ℝ)>0 := by exact_mod_cast hD
    have mh : (M:ℝ)>0 := by exact_mod_cast (by omega : 0<M)
    have fh : (F:ℝ)>0 := by exact_mod_cast hF
    field_simp at az am ae' ⊢
    dsimp [M,D,Q,A,F,V,J,S,parF,parQ] at *
    push_cast at *
    constructor
    · nlinarith only [az]
    constructor
    · rw [Nat.cast_sub (by omega : 1≤parM j)]; push_cast; nlinarith only [am]
    · rw [Nat.cast_sub hp0]; push_cast; nlinarith only [ae'] )
  simpa only [m,e,U,mul_div_cancel_right₀ _ (by norm_num [S] : (S:ℝ)≠0)] using H

#print axioms grid
#print axioms moments
#print axioms block_price
end
end Erdos970.CostPoly15
