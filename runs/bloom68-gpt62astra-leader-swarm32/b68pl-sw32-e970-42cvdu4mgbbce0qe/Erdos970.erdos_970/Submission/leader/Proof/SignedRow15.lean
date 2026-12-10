import Submission.Proof.Row15

/-! The clipped kernel observer on the literal common-CRT-origin interval of the Selberg square. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.Row15
open Finset Filter Erdos970.PrimeBank15 Erdos970.CostPoly15 Erdos970.PrimeTable15 Erdos970.ShelfGrid15
open scoped Classical
noncomputable section

def first (a:ℤ) (q:ℕ) : ℤ := ⌈(a:ℚ)/(q:ℚ)⌉

def size (a:ℤ) (Y q:ℕ) := (first (a+Y) q - first a q).toNat

def slotHit (a:ℤ) (q j p:ℕ) : Prop := (p:ℤ) ∣ first a q+j

def Z (a:ℤ) (Y:ℕ) (P:Finset ℕ) := (Ico a (a+Y)).filter fun x ↦ ∀ p∈P, ¬(p:ℤ) ∣ x

/-- f320's `BinKernel1.discrepancy`, literally. -/
def disc (A:Finset ℤ) (M:ℝ) (q:ℕ) := ((A.filter fun x ↦ (q:ℤ)∣x).card:ℝ) - M/q

theorem slot_size (a:ℤ) (Y q:ℕ) (hq:0<q) : |(size a Y q:ℝ)-(Y:ℝ)/q|≤1 := by
  let A := (a:ℚ)/(q:ℚ)
  let B := ((a:ℚ)+(Y:ℚ))/(q:ℚ)
  have hp : 0<(q:ℚ) := by exact_mod_cast hq
  have hab : A≤B := by dsimp [A,B]; apply div_le_div_of_nonneg_right _ hp.le; simp
  have hAB : B-A=(Y:ℚ)/q := by dsimp [A,B]; ring
  have h : (size a Y q:ℤ) = ⌈B⌉ - ⌈A⌉ := by
    simp only [size,first,Int.cast_add,Int.cast_natCast]; exact Int.toNat_of_nonneg (sub_nonneg.mpr (Int.ceil_le_ceil hab))
  have h' : (size a Y q:ℚ) = (⌈B⌉:ℚ) - (⌈A⌉:ℚ) := by exact_mod_cast h
  have v : |(size a Y q:ℚ) - (Y:ℚ)/q| ≤ 1 := by
    rw [h',←hAB,abs_le]; constructor <;> linarith [Int.le_ceil A,Int.le_ceil B,Int.ceil_lt_add_one A,Int.ceil_lt_add_one B]
  have hv : ((|(size a Y q:ℚ) - (Y:ℚ)/q|:ℚ):ℝ) ≤ 1 := by exact_mod_cast v
  push_cast at hv; exact hv

/-- Position j=0 is the first multiple of q in the signed interval. On the required
rough moduli, testing actual tiny primes is exactly testing the unmultiplied quotient. -/
theorem window_eq (a:ℤ) (Y q:ℕ) (hq:0<q) (P:Finset ℕ) (hp:∀p∈P,p.Prime ∧ ¬p∣q) :
    ((Z a Y P).filter fun x ↦ (q:ℤ)∣x).card = (avoid (slotHit a q) P (size a Y q)).card := by
  let F := fun x:ℤ ↦ ∀p∈P,¬(p:ℤ)∣x
  have he : (Z a Y P).filter (fun x ↦ (q:ℤ)∣x) = ((Ico a (a+Y)).filter fun x ↦ (q:ℤ)∣x).filter F := by ext x; simp [Z,F,and_assoc,and_left_comm,and_comm]
  rw [he,Int.Ico_filter_dvd_eq _ _ (by exact_mod_cast hq : 0<(q:ℤ)),filter_map,card_map,Int.Ico_eq_finset_map,filter_map,card_map]
  congr 1; ext j
  simp only [avoid,mem_filter,mem_range,F,slotHit,size,first,Int.cast_add,Int.cast_natCast,Function.Embedding.coeFn_mk]
  apply and_congr_right'; constructor
  · intro hh p hs hd; exact hh p hs (dvd_mul_of_dvd_left hd _)
  · intro hh p hs hd
    obtain ⟨hpr,hnd⟩ := hp p hs
    obtain hd'|hd' := (Nat.prime_iff_prime_int.mp hpr).dvd_mul.mp hd
    · exact hh p hs hd'
    · exact hnd (Int.natCast_dvd_natCast.mp hd')

/-- Direct f320 diagnostic, with no typicality assumption: either the single signed
cofactor discrepancy is good, or the tiny Euler count is off, or one true medium
prime histogram is off, at a fixed tolerance and fixed positive row density. -/
theorem signed_diagnostic (K : ℕ) (δ c₀ : ℝ) (hd:0<δ) (hc0:0<c₀) :
    ∃ ε>0, ∀ᶠ w:ℝ in atTop, ∀ (a:ℤ) (Y q t:ℕ), 0<q → t≤K → w^c₀ ≤ size a Y q →
      (∀ p∈small (w^2), ¬p∣q) →
      |disc (Z a Y (small (w^2))) ((Y:ℝ)*V (small (w^2))) q| ≤ (Y:ℝ)*V (small w)*(clip w t+δ)/q ∨
      ε*(size a Y q)*V (small w) < |((avoid (slotHit a q) (small w) (size a Y q)).card:ℝ) - (size a Y q)*V (small w)| ∨
      ∃ l∈words K K, l≠[] ∧ l.sum≤t ∧ ε*(size a Y q)*V (small w) < |defect (slotHit a q) w (size a Y q) l| := by
  obtain ⟨ε,he,h⟩ := row_diagnostic K (min δ 1) (lt_min hd (by norm_num)) (min_le_right _ _)
  refine ⟨ε,he,?_⟩
  filter_upwards [h,(tendsto_rpow_atTop hc0).eventually_ge_atTop (1/ε+1)] with w h hlarge a Y q t hq ht hs hrough
  have hf := slot_size a Y q hq
  have hpos : 0≤(Y:ℝ)/q := by positivity
  have hsize : 1≤(Y:ℝ)/q*ε := by
    have := (abs_le.mp hf).2; have h1 : 1/ε≤(Y:ℝ)/q := by linarith [hlarge.trans hs]
    exact (div_le_iff₀ he).mp h1
  rcases h (size a Y q) ((Y:ℝ)/q) hpos hf hsize (slotHit a q) t ht with good|bad
  · left; unfold disc; rw [window_eq a Y q hq (small (w^2)) (fun p hp ↦ ⟨(mem_filter.mp hp).2,hrough _ hp⟩)]
    have hv : 0≤V (small w) := by
      apply prod_nonneg; intro p hp; apply sub_nonneg.mpr; exact inv_le_one_of_one_le₀ (by exact_mod_cast (show 1≤p from (mem_filter.mp hp).2.one_le))
    have e1 : (Y:ℝ)*V (small (w^2))/q = (Y:ℝ)/q*V (small (w^2)) := by ring
    rw [e1]; refine good.trans ?_; rw [show (Y:ℝ)*V (small w)*(clip w t+δ)/q=(Y:ℝ)/q*V (small w)*(clip w t+δ) by ring]
    exact mul_le_mul_of_nonneg_left (add_le_add_right (min_le_left _ _) _) (mul_nonneg hpos hv)
  · exact Or.inr bad

/-- Natural-window form for the mesoprime pivot. Physical offset c_q∈[0,q) is
(-a)%q and slot j has coordinate a+c_q+q*j in the original signed interval. -/
theorem slot_phase (a:ℤ) (q j p:ℕ) (hp:p.Prime) (hnd : ¬p∣q) :
    slotHit a q j p ↔ (p:ℤ)∣ a + (-a)%(q:ℤ)+(q:ℤ)*j := by
  have he : first a q * (q:ℤ) = a+(-a)%(q:ℤ) := by
    rw [first, Rat.ceil_intCast_div_natCast,neg_mul]; have := Int.emod_add_mul_ediv (-a) q; linarith
  rw [←he,mul_comm (q:ℤ) j,←add_mul, (Nat.prime_iff_prime_int.mp hp).dvd_mul]
  exact or_iff_left (fun h ↦ hnd (Int.natCast_dvd_natCast.mp h)) |>.symm

theorem width_reset (w:ℝ) (t:ℕ) (ht : t<501) : D w t=1 := by
  let B := stride w; have hB : 0<B := by dsimp [B,stride]; omega
  have hsum : 499*B+B=B*J := by dsimp [J]; ring
  have he : (B*J-1)/B=499 := Nat.div_eq_of_lt_le (by omega) (by change B*J-1<J*B; rw [Nat.mul_comm J B]; omega)
  have hn : B*J=(B*J-1)+1 := by omega
  change W (cost B) _ (B*J) t=1
  conv_lhs => rw [hn,W_step]
  simp only [cost,he]; rw [if_pos ht]

/-- f357 widths with every finite integration ceiling, including K=499. -/
theorem mid_width : ∀ᶠ w:ℝ in atTop,
    (∀ k, 0≤D w k) ∧ (∀ k<499,D w k=1) ∧ ∀ T:ℕ,
    (∑ t∈range T,(t+1:ℝ)*D w t)/J^2 ≤ 0.758 ∧
      (∑ t∈range T,Real.exp (2/(J:ℝ)*t)*D w t)/J≤15 := by
  filter_upwards [PrimeBank15.actual_grid] with w h
  have hg : ∀ i,0≤g w i ∧ g w i≤1 := by
    apply PrimeTable15.prob_lift; intro j p hp; exact ⟨by positivity, inv_le_one_of_one_le₀ (by exact_mod_cast (shell_prime _ _ _ hp).one_le)⟩
  have hnon (t:ℕ) : 0≤D w t := W_nonneg _ _ hg _ _
  refine ⟨hnon,fun k hk ↦ width_reset _ _ (by omega),?_⟩
  intro T; have he := h (max T (J+1)) (le_max_right ..)
  have hI : range T ⊆ range (max T (J+1)) := range_subset_range.mpr (le_max_left ..)
  constructor
  · refine le_trans (div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg hI (fun i _ _ ↦ mul_nonneg (by positivity) (hnon i))) (by positivity)) he.1
  · refine le_trans (div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg hI (fun i _ _ ↦ mul_nonneg (Real.exp_pos _).le (hnon i))) (by positivity)) he.2

#print axioms window_eq
#print axioms slot_phase
#print axioms signed_diagnostic
#print axioms mid_width
end
end Erdos970.Row15
