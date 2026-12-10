import FormalConjecturesUtil
import Submission.Proof.NatFloor4

/-! # Volume sums over frozen divisor data for rectangular estimates

After the lcm and common factors have been frozen, each nonempty rectangle obeys two
parent size constraints. Positive frozen factors are charged to their harmonic weights;
only the polynomially bounded auxiliary indices and dyadic exponents are counted outright.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.Volume27
noncomputable section
open Finset Real Filter

private lemma harmonic (R : ℕ) : ∑ i ∈ Icc 1 R, (i:ℝ)⁻¹ ≤ 1+log R := by
  have H := harmonic_le_one_add_log R
  rw [harmonic_eq_sum_Icc] at H
  simpa only [Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using H

/-- Harmonic weights in every positive integer coordinate cost at most `(1+log R)^d`. -/
theorem grid (R d : ℕ) :
    ∑ f ∈ Fintype.piFinset (fun _ : Fin d ↦ Icc 1 R), (∏ i, (f i : ℝ))⁻¹ ≤ (1+log R)^d := by
  calc _ = ∏ _ : Fin d, ∑ i ∈ Icc 1 R, (i:ℝ)⁻¹ := by rw [prod_univ_sum]; simp only [prod_inv_distrib]
       _ ≤ _ := by simpa only [prod_const,card_univ,Fintype.card_fin] using
          (prod_le_prod (s:=univ (α:=Fin d)) (f:=fun _ ↦ ∑ i ∈ Icc 1 R,(i:ℝ)⁻¹) (g:=fun _ ↦ 1+log R) (by intros; positivity) (fun _ _ ↦ harmonic R))

/-- Aggregate arbitrary real volumes. The additional `B` is exactly a genuine bound
on multiplicity after fixing the vector of positive integer parameters. -/
theorem frozen {ι : Type*} {D : Finset ι} {d : ℕ} (R : ℕ) (A : ℝ) (hA : 0 ≤ A)
    (f : ι → Fin d → ℕ) (vol : ι → ℝ) (B : ℕ) (hf : ∀ k∈D, ∀ i, f k i ∈ Icc 1 R)
    (hb : ∀ x : Fin d → ℕ, (D.filter (fun k ↦ f k = x)).card ≤ B)
    (h : ∀ k∈D, vol k * ∏ i, (f k i : ℝ) ≤ A) :
    ∑ k ∈ D, vol k ≤ B*A*(1+log R)^d := by
  classical
  let F := Fintype.piFinset (fun _ : Fin d ↦ Icc 1 R)
  have m (k) (hk : k∈D) : f k∈F := Fintype.mem_piFinset.mpr (hf k hk)
  calc _ = ∑ x ∈ F, ∑ k ∈ D with f k=x, vol k := (sum_fiberwise_of_maps_to m vol).symm
       _ ≤ ∑ x ∈ F, B*(A*(∏i,(x i:ℝ))⁻¹) := by
         apply sum_le_sum; intro x hx
         have hn : 0 < ∏ i, (x i : ℝ) := prod_pos fun i _ ↦ Nat.cast_pos.mpr (mem_Icc.mp (Fintype.mem_piFinset.mp hx i)).1
         calc _ ≤ ∑ k ∈ D with f k = x, A*(∏i,(x i:ℝ))⁻¹ := by
                apply sum_le_sum; intro k hk
                obtain ⟨hd,he⟩ := mem_filter.mp hk
                rw [← he,← div_eq_mul_inv]
                exact (le_div_iff₀ (he ▸ hn)).mpr (h k hd)
              _ ≤ _ := by
                simp only [sum_const,nsmul_eq_mul]
                exact mul_le_mul_of_nonneg_right (by exact_mod_cast hb x) (mul_nonneg hA (inv_nonneg.mpr hn.le))
       _ = (B*A) * ∑ x ∈ F, (∏i,(x i:ℝ))⁻¹ := by rw [mul_sum]; apply sum_congr rfl; intros; ring
       _ ≤ _ := mul_le_mul_of_nonneg_left (grid R d) (by positivity)

/-- Fiber multiplicity from two auxiliary bounded-vector indices. In applications these
are `j,j'` and the two dyadic exponents. -/
theorem encoded {ι : Type*} (D : Finset ι) {d s t : ℕ} (f : ι → Fin d → ℕ)
    (j : ι → Fin s → ℕ) (b : ι → Fin t → ℕ) (J T : ℕ)
    (hj : ∀ k∈D,∀ i,j k i ≤ J) (ht : ∀ k∈D,∀ i,b k i ≤ T)
    (hinj : Set.InjOn (fun k ↦ (f k,j k,b k)) D) (x : Fin d → ℕ) :
    (D.filter (fun k ↦ f k=x)).card ≤ (J+1)^s * (T+1)^t := by
  classical
  let A := Fintype.piFinset (fun _ : Fin s ↦ range (J+1))
  let B := Fintype.piFinset (fun _ : Fin t ↦ range (T+1))
  calc _ ≤ (A ×ˢ B).card := by
         apply card_le_card_of_injOn (fun k ↦ (j k,b k))
         · intro k hk
           apply mem_product.mpr
           have hd := (mem_filter.mp hk).1
           exact ⟨Fintype.mem_piFinset.mpr (fun i ↦ mem_range.mpr (Nat.lt_succ_of_le (hj k hd i))),Fintype.mem_piFinset.mpr (fun i ↦ mem_range.mpr (Nat.lt_succ_of_le (ht k hd i)))⟩
         · intro k hk l hl h
           obtain ⟨hD,he⟩ := mem_filter.mp hk
           obtain ⟨hD',he'⟩ := mem_filter.mp hl
           exact hinj hD hD' (Prod.ext (he.trans he'.symm) h)
       _ = _ := by simp [A,B]

/-- An address for the frozen-box sums. `a = ![g,r,E,E',p,p',t]`, where `p` and `p'`
are frozen tags (use `1` for an absent or varying tag), and `t` is the individually fixed
cofactor on the large-period second arm (use `1` otherwise). `j` stores the two opened
coefficient indices, and `h` stores the two dyadic exponents. -/
structure Rect where
  a : Fin 7 → ℕ
  j : Fin 2 → ℕ
  h : Fin 2 → ℕ
  deriving DecidableEq

namespace Rect

def pack (g r E E' p p' t j k u v : ℕ) : Rect :=
  ⟨![g,r,E,E',p,p',t],![j,k],![u,v]⟩

def M (b : Rect) := 2 ^ b.h 0
def N (b : Rect) := 2 ^ b.h 1
def vol (b : Rect) := b.M*b.N

/-- On a large-period box, both varying coordinates lie in the structured arm. On a
moderate-period box, the two coordinates belong to distinct arms. -/
def left (b : Rect) (large : Bool) := b.a 0*b.a 1*b.a 2*b.a 4*b.M*(if large then b.N else 1)
def right (b : Rect) (large : Bool) := b.a 0*b.a 1*b.a 3*b.a 5*b.a 6*(if large then 1 else b.N)

/-- Literal parent cutoffs for the varying prime tag and its cofactor, with the second
arm entirely frozen. Instantiating `p := 1` is the usual high-period case. -/
@[simp] theorem packed_high (g r E E' p p' t j k u v : ℕ) :
    (pack g r E E' p p' t j k u v).left true = g*r*E*p*2^u*2^v ∧
    (pack g r E E' p p' t j k u v).right true = g*r*E'*p'*t := by
  simp [left,right,M,N,pack]

/-- Literal parent cutoffs with both tags (`p`,`p'`) frozen and two varying long
cofactors; set `t := 1` when the second arm has no additional fixed factor. -/
@[simp] theorem packed_medium (g r E E' p p' t j k u v : ℕ) :
    (pack g r E E' p p' t j k u v).left false = g*r*E*p*2^u ∧
    (pack g r E E' p p' t j k u v).right false = g*r*E'*p'*t*2^v := by
  simp [left,right,M,N,pack]

@[simp] theorem packed_vol (g r E E' p p' t j k u v : ℕ) :
    (pack g r E E' p p' t j k u v).vol = 2^u * 2^v := by simp [vol,M,N,pack]

private lemma volume_id (b : Rect) (large : Bool) : b.left large * b.right large =
    (∏ i, b.a i)*b.vol*(b.a 0*b.a 1) := by
  have e : (∏ i, b.a i) = b.a 0*(b.a 1*(b.a 2*(b.a 3*(b.a 4*(b.a 5*b.a 6))))) := by
    simp [Fin.prod_univ_succ]
  rw [e]
  rcases large <;> simp [left,right,vol] <;> ring

/-- Charge one copy of each positive frozen factor to the product of the two parent
cutoffs. This still works when the varying prime is sparse, or its tag bank is a singleton. -/
theorem budget (b : Rect) (large : Bool) (R : ℕ) (h : ∀ i, 0 < b.a i) (h1 : b.left large ≤ R)
    (h2 : b.right large ≤ R) : (∏ i, b.a i)*b.vol ≤ R^2 := calc
  _ ≤ (∏ i, b.a i)*b.vol*(b.a 0*b.a 1) := Nat.le_mul_of_pos_right _ (Nat.mul_pos (h 0) (h 1))
  _ = _ := (volume_id b large).symm
  _ ≤ _ := by simpa [pow_two] using Nat.mul_le_mul h1 h2

private lemma coords (b : Rect) (R : ℕ) (h : ∀ i, 0<b.a i) (hh : (∏ i, b.a i)*b.vol ≤ R^2) :
    (∀i,b.a i∈Icc 1 (R^2)) ∧ (∀i,b.h i ≤ Nat.log 2 (R^2)) := by
  have hV : 0<b.vol := by dsimp [vol,M,N]; positivity
  have hP : 0<∏ i,b.a i := prod_pos fun i _ ↦ h i
  have hV' := (Nat.le_mul_of_pos_left _ hP).trans hh
  constructor
  · intro i
    exact mem_Icc.mpr ⟨h i,(single_le_prod' (fun n _ ↦ h n) (mem_univ i)).trans ((Nat.le_mul_of_pos_right _ hV).trans hh)⟩
  · intro i; apply Nat.le_log_of_pow_le (by decide)
    apply le_trans _ hV'
    fin_cases i
    · exact Nat.le_mul_of_pos_right _ (by dsimp [N]; positivity)
    · exact Nat.le_mul_of_pos_left _ (by dsimp [M]; positivity)

/-- Coarse upper price for both the large-period and moderate-period branches. -/
def price (R J : ℕ) : ℝ := (R:ℝ)^2 * ((J:ℝ)+1)^2 * ((Nat.log 2 (R^2):ℝ)+1)^2 * (1+log ((R^2:ℕ):ℝ))^7

theorem volumes {ι : Type*} (D : Finset ι) (b : ι → Rect) (hinj : Set.InjOn b D) (large : ι → Bool) (R J : ℕ)
    (ha : ∀k∈D,∀ i,0<(b k).a i) (hj : ∀ k∈D,∀ i,(b k).j i ≤ J)
    (h1 : ∀k∈D, (b k).left (large k) ≤ R) (h2 : ∀k∈D, (b k).right (large k) ≤ R) :
    ∑ k ∈ D, ((b k).vol:ℝ) ≤ price R J := by
  have hv k (hk : k∈D) := budget (b k) (large k) R (ha k hk) (h1 k hk) (h2 k hk)
  have hs k (hk : k∈D) := coords (b k) R (ha k hk) (hv k hk)
  have hi : Set.InjOn (fun k ↦ ((b k).a,(b k).j,(b k).h)) D := by
    intro k hk l hl H; apply hinj hk hl
    cases h : b k; cases h' : b l; simpa [h,h'] using H
  have HB := encoded D (fun k ↦ (b k).a) (fun k ↦ (b k).j) (fun k ↦ (b k).h) J (Nat.log 2 (R^2)) hj (fun k hk ↦ (hs k hk).2) hi
  have H := frozen (D:=D) (R^2) ((R:ℝ)^2) (by positivity) (fun k ↦ (b k).a) (fun k ↦ ((b k).vol:ℝ)) _ (fun k hk ↦ (hs k hk).1) HB (by
    intro k hk; rw [mul_comm]; exact_mod_cast hv k hk)
  convert H using 1; dsimp [price]; push_cast; ring

/-- From local signed or complex rectangle bounds to the bound on the full large/medium
sum. There is no need for a lower bound on the number of active primes in a box. -/
theorem errors {ι E : Type*} [SeminormedAddCommGroup E] (D : Finset ι) (b : ι → Rect) (hinj : Set.InjOn b D)
    (large : ι → Bool) (R J : ℕ) (ha : ∀k∈D,∀ i,0<(b k).a i) (hj : ∀ k∈D,∀ i,(b k).j i ≤ J)
    (h1 : ∀k∈D, (b k).left (large k) ≤ R) (h2 : ∀k∈D, (b k).right (large k) ≤ R)
    (err : ι → E) (C : ℝ) (hC : 0 ≤ C) (he : ∀k∈D, ‖err k‖ ≤ C*(b k).vol) :
    ‖∑ k ∈ D, err k‖ ≤ C*price R J := by
  apply (norm_sum_le ..).trans
  calc _ ≤ ∑ k ∈ D, C*((b k).vol:ℝ) := sum_le_sum he
       _ = _ := (mul_sum ..).symm
       _ ≤ _ := mul_le_mul_of_nonneg_left (volumes D b hinj large R J ha hj h1 h2) hC

/-- Explicit log-scale budget, uniform in the upper cutoff and in the two coefficient
indices. In particular a box error of this many inverse logarithms gives `O(Y)` total. -/
theorem eventually_price (B D : ℝ) (hD : 0 ≤ D) : ∀ᶠ Y : ℝ in atTop,
    ∀ R J : ℕ, (R:ℝ) ≤ √Y * (log Y)^B → (J:ℝ) ≤ (log Y)^D →
    price R J ≤ Y * (log Y)^(2*B+2*D+20) := by
  have hlittle := (isLittleO_log_rpow_rpow_atTop B (show 0 < (1/2:ℝ) by norm_num)).eventuallyLE
  filter_upwards [eventually_ge_atTop (1:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop 6,hlittle] with Y hY hlog hlim
  intro R J hR hJ
  let L := log Y
  change 6 ≤ L at hlog
  have hL : 1 ≤ L := by linarith
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hY0 := zero_le_one.trans hY
  have hs : L^B ≤ √Y := by
    change ‖L^B‖ ≤ ‖Y^(1/2:ℝ)‖ at hlim
    simpa only [Real.norm_of_nonneg (Real.rpow_nonneg hL0.le _),Real.norm_of_nonneg (Real.rpow_nonneg hY0 _),← Real.sqrt_eq_rpow,Real.norm_of_nonneg (Real.sqrt_nonneg Y)] using hlim
  have hRY : (R:ℝ) ≤ Y := hR.trans ((mul_le_mul_of_nonneg_left hs (sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt hY0))
  rcases eq_or_ne R 0 with rfl|hne
  · simp only [price, Nat.cast_zero, zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_mul]
    positivity
  have hR0 : 0<(R:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)
  have hlR := Real.log_le_log hR0 hRY
  change log R ≤ L at hlR
  have hlog2 := Real.natLog_le_logb (R^2) 2
  rw [Real.logb,Nat.cast_pow,Real.log_pow] at hlog2
  have htwo : (1:ℝ)/2 ≤ log 2 := by linarith [Real.log_two_gt_d9]
  have hjlog : ((Nat.log 2 (R^2):ℕ):ℝ)+1 ≤ L^2 := by
    have hx : ((Nat.log 2 (R^2):ℕ):ℝ) * log 2 ≤ 2*log R := by simpa using (le_div_iff₀ (Real.log_pos (show 1 < ((2:ℕ):ℝ) by norm_num))).mp hlog2
    have hz : 0 ≤ (Nat.log 2 (R^2):ℝ) := Nat.cast_nonneg _
    nlinarith only [hx,mul_le_mul_of_nonneg_left htwo hz,hlR,sq_nonneg (L-3),hlog]
  have hlogR : 1+log ((R^2:ℕ):ℝ) ≤ L^2 := by
    rw [Nat.cast_pow,Real.log_pow]; norm_num; nlinarith only [hlog,hlR,sq_nonneg (L-3)]
  have hj' : (J:ℝ)+1 ≤ L^(D+1) := by
    rw [Real.rpow_add hL0, Real.rpow_one]
    have hJ' := Real.one_le_rpow hL hD
    change (J:ℝ) ≤ L^D at hJ
    nlinarith only [hJ,hJ',mul_nonneg (Real.rpow_nonneg hL0.le D) (show 0 ≤ L-2 by linarith)]
  change price R J ≤ Y * L^(2*B+2*D+20)
  calc _ ≤ (√Y * L^B)^2 * (L^(D+1))^2 * (L^2)^2 * (L^2)^7 := by
          unfold price; gcongr
       _ = _ := by
         rw [mul_pow,Real.sq_sqrt hY0,mul_assoc,mul_assoc,mul_assoc]
         congr 1
         rw [← Real.rpow_two L, ← Real.rpow_mul_natCast hL0.le, ← Real.rpow_mul_natCast hL0.le,
           ← Real.rpow_mul_natCast hL0.le, ← Real.rpow_mul_natCast hL0.le,
           ← Real.rpow_add hL0,← Real.rpow_add hL0,← Real.rpow_add hL0]
         norm_cast; ring_nf

/-- Arbitrary aggregate saving in logarithms in the large/medium branches from sufficiently
many powers of logarithmic saving in each individual box. -/
theorem error_saving {E : Type*} [SeminormedAddCommGroup E] (A B D : ℝ) (hD : 0 ≤ D) :
    ∀ᶠ Y : ℝ in atTop, ∀ (R J : ℕ), (R:ℝ) ≤ √Y * (log Y)^B → (J:ℝ) ≤ (log Y)^D →
    ∀ (S : Finset Rect) (large : Rect → Bool) (err : Rect → E),
    (∀ k∈S, ∀i, 0 < k.a i) → (∀ k∈S,∀i,k.j i ≤ J) →
    (∀ k∈S, k.left (large k) ≤ R) → (∀ k∈S,k.right (large k) ≤ R) →
    (∀ k∈S, ‖err k‖ ≤ (log Y)^(-(2*B+2*D+20+A)) * k.vol) →
    ‖∑ k ∈ S, err k‖ ≤ Y * (log Y)^(-A) := by
  filter_upwards [eventually_price B D hD, Real.tendsto_log_atTop.eventually_ge_atTop 1] with Y h hL
  intro R J hR hJ S large err ha hj h1 h2 he
  have hp := h R J hR hJ
  have hL0 := zero_lt_one.trans_le hL
  have hC := Real.rpow_nonneg hL0.le (-(2*B+2*D+20+A))
  apply (errors S id (by exact Set.injOn_id _) large R J ha hj h1 h2 err _ hC he).trans
  calc _ ≤ (log Y)^(-(2*B+2*D+20+A))*(Y*(log Y)^(2*B+2*D+20)) := mul_le_mul_of_nonneg_left hp hC
       _ = _ := by rw [mul_left_comm,←Real.rpow_add hL0]; ring_nf

end Rect

end
end Erdos970.Volume27
