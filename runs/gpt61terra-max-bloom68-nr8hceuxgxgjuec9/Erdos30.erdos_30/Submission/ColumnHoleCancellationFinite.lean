import FormalConjecturesUtil

/-!
Kernel checks for the hole-cancellation refinement in
`ColumnFirstMomentResearch.md`.  This is an abstract finite/scalar argument;
it does not formalize the conversion from a Sidon digit graph, the sparse
column theorem, or either infinite countermodel.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace ColumnHoleCancellationFinite

open scoped BigOperators

/-- The *exact* hole contribution to the signed gradient, with both zero
    counts retained. -/
theorem exact_signed_gradient (s h p q z w holes : ℤ)
    (hcount : holes = h-s+w+q-p) :
    (2*q+w+h+1)-(2*p+z+h) = 2*holes+2*(s-h)+1-z-w := by
  omega

/-- The corresponding sparse identity and the bound using at most 2d lost
    pairs at each lag. -/
theorem sparse_gradient_with_holes
    (n s h d p q z w E F holes : ℤ)
    (hz : 0 ≤ z ∧ z ≤ 1) (hw : 0 ≤ w ∧ w ≤ 1)
    (hE : 0 ≤ E ∧ E ≤ 2*d) (hF : 0 ≤ F ∧ F ≤ 2*d)
    (hcount : holes = h-s+F+w+q-p) :
    (2*q-n+h+1+F+w) - (2*p-n+h+E+z) ≥
      2*holes+2*(s-2*d-h)-1 := by
  omega

/-- The integer block length has the exact bounds used in the optimization. -/
theorem optimized_block_choice (s : ℕ) (hs : 4 ≤ s) :
    let H := 2*(s-2)/3
    1 ≤ H ∧ 2*(s-3) ≤ 3*H ∧ 3*H ≤ 2*(s-2) := by
  dsimp
  omega

/-- Every later hole occurs in at least one of the H-by-H gradient sums.
    This is the extra input lost if the gradient is simplified by dropping
    the nonnegative hole terms. -/
theorem integrate_gradient_with_holes (H : ℕ) (s : ℝ)
    (D holes : ℕ → ℝ) (hH : 1 ≤ H)
    (hhole : ∀ h, 2 ≤ h → h ≤ 2*H → 0 ≤ holes h)
    (hgrad : ∀ h, 2 ≤ h → h ≤ 2*H →
      D (h+1)-D h ≥ 2*(s-(h:ℝ))-1+2*holes h) :
    (H:ℝ)^2*(2*s-2*H-3) +
      2*(∑ j ∈ Finset.range H, holes (j+H+1)) ≤
      ∑ j ∈ Finset.range H, (D (j+H+2)-D (j+2)) := by
  have hind : ∀ j ∈ Finset.range H,
      (∑ r ∈ Finset.range H, (2*(s-((j+r+2:ℕ):ℝ))-1)) +
        2*holes (j+H+1) ≤ D (j+H+2)-D (j+2) := by
    intro j hj
    have hj' : j < H := Finset.mem_range.mp hj
    have hs := Finset.sum_le_sum (s := Finset.range H)
      (f := fun r : ℕ => 2*(s-((j+r+2:ℕ):ℝ))-1+2*holes (j+r+2))
      (g := fun r : ℕ => D (j+r+3)-D (j+r+2)) (by
        intro r hr
        have hr' : r < H := Finset.mem_range.mp hr
        have hh1 : 2 ≤ j+r+2 := by omega
        have hh2 : j+r+2 ≤ 2*H := by omega
        simpa only [show j+r+2+1=j+r+3 by omega] using hgrad (j+r+2) hh1 hh2)
    have htel := Finset.sum_range_sub (fun r : ℕ => D (j+r+2)) H
    have ht : (∑ r ∈ Finset.range H, (D (j+r+3)-D (j+r+2))) =
        D (j+H+2)-D (j+2) := by
      simpa only [show ∀ r : ℕ, j+(r+1)+2=j+r+3 by omega] using htel
    have hlast : H-1 ∈ Finset.range H := Finset.mem_range.mpr (by omega)
    have hsingle : holes (j+H+1) ≤ ∑ r ∈ Finset.range H, holes (j+r+2) := by
      have h0 := Finset.single_le_sum (s := Finset.range H)
        (f := fun r : ℕ => holes (j+r+2)) (by
          intro r hr
          have hr' : r < H := Finset.mem_range.mp hr
          exact hhole (j+r+2) (by omega) (by omega)) hlast
      simpa only [show j+(H-1)+2=j+H+1 by omega] using h0
    have hcalc : (∑ r ∈ Finset.range H,
        (2*(s-((j+r+2:ℕ):ℝ))-1+2*holes (j+r+2))) =
        (∑ r ∈ Finset.range H, (2*(s-((j+r+2:ℕ):ℝ))-1)) +
          2*(∑ r ∈ Finset.range H, holes (j+r+2)) := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith
  have hsum := Finset.sum_le_sum (s := Finset.range H) hind
  have hidnat := Finset.sum_range_id_mul_two H
  have hid : (∑ i ∈ Finset.range H, (i:ℝ))*2 = (H:ℝ)*((H:ℝ)-1) := by
    have hc : ((H-1:ℕ):ℝ)=(H:ℝ)-1 := by
      simpa using (Nat.cast_sub hH : ((H-1:ℕ):ℝ) = (H:ℝ)-((1:ℕ):ℝ))
    have ht := congrArg (fun x : ℕ => (x:ℝ)) hidnat
    simpa only [Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat, hc] using ht
  have hcalc :
      (∑ j ∈ Finset.range H, ∑ r ∈ Finset.range H,
        (2*(s-((j+r+2:ℕ):ℝ))-1)) = (H:ℝ)^2*(2*s-2*H-3) := by
    simp only [Nat.cast_add, Nat.cast_ofNat, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum]
    nlinarith [hid]
  have hsplit : (∑ j ∈ Finset.range H,
        ((∑ r ∈ Finset.range H, (2*(s-((j+r+2:ℕ):ℝ))-1))+
          2*holes (j+H+1))) =
      (∑ j ∈ Finset.range H, ∑ r ∈ Finset.range H,
        (2*(s-((j+r+2:ℕ):ℝ))-1)) +
          2*(∑ j ∈ Finset.range H, holes (j+H+1)) := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith

/-- Telescoping of the nonnegative negative-increment potential. -/
theorem potential_block_bound
    (H : ℕ) (M : ℝ) (R : ℕ → ℝ)
    (hH : 1 ≤ H)
    (hb : ∀ h, 1 ≤ h → h ≤ 2*H+1 → 0 ≤ R h ∧ R h ≤ M*(M-1)/2) :
    (∑ j ∈ Finset.range H,
      ((R (j+H+1)-R (j+H+2))-(R (j+1)-R (j+2)))) ≤ M*(M-1) := by
  have hleft := Finset.sum_range_sub' (fun j : ℕ => R (j+H+1)) H
  have hright := Finset.sum_range_sub' (fun j : ℕ => R (j+1)) H
  have hl : (∑ j ∈ Finset.range H, (R (j+H+1)-R (j+H+2))) =
      R (H+1)-R (2*H+1) := by
    simpa only [show ∀ j : ℕ, j+1+H+1=j+H+2 by omega,
      show H+H+1=2*H+1 by omega, Nat.zero_add] using hleft
  have hr : (∑ j ∈ Finset.range H, (R (j+1)-R (j+2))) =
      R 1-R (H+1) := by
    simpa only [show ∀ j : ℕ, j+1+1=j+2 by omega, Nat.zero_add] using hright
  have hcalc : (∑ j ∈ Finset.range H,
      ((R (j+H+1)-R (j+H+2))-(R (j+1)-R (j+2)))) =
      2*R (H+1)-R (2*H+1)-R 1 := by
    rw [Finset.sum_sub_distrib, hl, hr]
    ring
  have hr0 := hb 1 (by omega) (by omega)
  have hr1 := hb (H+1) (by omega) (by omega)
  have hr2 := hb (2*H+1) (by omega) (by omega)
  linarith

/-- The upper block bound keeps the later hole sum explicit. -/
theorem dynamic_block_hole_upper
    (H : ℕ) (M s : ℝ) (D Z T R holes L : ℕ → ℝ)
    (hH : 1 ≤ H) (hM : 1 ≤ M)
    (hz : ∀ h, 2 ≤ h → h ≤ 2*H+1 → 0 ≤ Z h ∧ Z h ≤ 1)
    (hhole : ∀ h, 1 ≤ h → h ≤ 2*H → 0 ≤ holes h)
    (hR : ∀ h, 1 ≤ h → h ≤ 2*H+1 →
      0 ≤ R h ∧ R h ≤ M*(M-1)/2)
    (hT : ∀ j, 1 ≤ j → j ≤ H → T (j+H)-T j ≤ (H:ℝ)*(M-1))
    (hL : ∀ h, 1 ≤ h → h ≤ 2*H →
      0 ≤ L h ∧ L h ≤ (M-1)*holes h)
    (hmoment : ∀ h, 1 ≤ h → h ≤ 2*H →
      M*D (h+1) = M*(s-(h:ℝ)-Z (h+1))+2*(T h+R h-R (h+1)+L h)) :
    (∑ j ∈ Finset.range H, (D (j+H+2)-D (j+2))) ≤
      (H:ℝ)^2+H+2*(M-1)+2*(∑ j ∈ Finset.range H, holes (j+H+1)) := by
  let b : ℕ → ℝ := fun j =>
    (s-((j+H+1:ℕ):ℝ)-Z (j+H+2))-(s-((j+1:ℕ):ℝ)-Z (j+2))
  let t : ℕ → ℝ := fun j => T (j+H+1)-T (j+1)
  let r : ℕ → ℝ := fun j =>
    (R (j+H+1)-R (j+H+2))-(R (j+1)-R (j+2))
  let ell : ℕ → ℝ := fun j => L (j+H+1)-L (j+1)
  let B := ∑ j ∈ Finset.range H, b j
  let TT := ∑ j ∈ Finset.range H, t j
  let RR := ∑ j ∈ Finset.range H, r j
  let LL := ∑ j ∈ Finset.range H, ell j
  let E := ∑ j ∈ Finset.range H, (D (j+H+2)-D (j+2))
  let holesum := ∑ j ∈ Finset.range H, holes (j+H+1)
  have hBpt : ∀ j ∈ Finset.range H, b j ≤ -(H:ℝ)+1 := by
    intro j hj
    have hj' : j<H := Finset.mem_range.mp hj
    have h1 := hz (j+2) (by omega) (by omega)
    have h2 := hz (j+H+2) (by omega) (by omega)
    dsimp [b]
    push_cast
    linarith
  have hB : B ≤ -(H:ℝ)^2+H := by
    have ht := Finset.sum_le_sum (s:=Finset.range H) hBpt
    dsimp [B] at *
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at ht
    nlinarith [ht]
  have hTpt : ∀ j ∈ Finset.range H, t j ≤ (H:ℝ)*(M-1) := by
    intro j hj
    have hj' : j<H := Finset.mem_range.mp hj
    have ht := hT (j+1) (by omega) (by omega)
    simpa only [t, show j+1+H=j+H+1 by omega] using ht
  have hTT : TT ≤ (H:ℝ)^2*(M-1) := by
    have ht := Finset.sum_le_sum (s:=Finset.range H) hTpt
    dsimp [TT] at *
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at ht
    nlinarith [ht]
  have hRR : RR ≤ M*(M-1) := by
    dsimp [RR,r]
    exact potential_block_bound H M R hH hR
  have hLpt : ∀ j ∈ Finset.range H, ell j ≤ (M-1)*holes (j+H+1) := by
    intro j hj
    have hj' : j<H := Finset.mem_range.mp hj
    have h1 := hL (j+1) (by omega) (by omega)
    have h2 := hL (j+H+1) (by omega) (by omega)
    dsimp [ell]
    linarith
  have hLL : LL ≤ (M-1)*holesum := by
    have ht := Finset.sum_le_sum (s:=Finset.range H) hLpt
    dsimp [LL, holesum] at *
    rw [← Finset.mul_sum] at ht
    exact ht
  have he0 : 0 ≤ holesum := by
    dsimp [holesum]
    apply Finset.sum_nonneg
    intro j hj
    have hj' : j<H := Finset.mem_range.mp hj
    exact hhole (j+H+1) (by omega) (by omega)
  have hpoint : ∀ j ∈ Finset.range H,
      M*(D (j+H+2)-D (j+2)) = M*b j+2*(t j+r j+ell j) := by
    intro j hj
    have hj' : j<H := Finset.mem_range.mp hj
    have h1 := hmoment (j+H+1) (by omega) (by omega)
    have h2 := hmoment (j+1) (by omega) (by omega)
    simp only [show j+H+1+1=j+H+2 by omega,
      show j+1+1=j+2 by omega] at h1 h2
    dsimp [b,t,r,ell]
    linear_combination h1-h2
  have hE : M*E = M*B+2*(TT+RR+LL) := by
    calc
      M*E = ∑ j ∈ Finset.range H, M*(D (j+H+2)-D (j+2)) := by
        simp only [E, Finset.mul_sum]
      _ = ∑ j ∈ Finset.range H, (M*b j+2*(t j+r j+ell j)) :=
        Finset.sum_congr rfl hpoint
      _ = M*B+2*(TT+RR+LL) := by
        dsimp [B,TT,RR,LL]
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hB' := mul_le_mul_of_nonneg_left hB (by linarith : 0 ≤ M)
  have hA : M*E ≤ M*((H:ℝ)^2+H+2*(M-1)+2*holesum) := by
    nlinarith [sq_nonneg (H:ℝ)]
  have hres := le_of_mul_le_mul_left hA (by linarith : 0 < M)
  simpa only [E, holesum] using hres

/-- Cancelling holes between the two bounds. -/
theorem abstract_hole_cancellation
    (H : ℕ) (M s : ℝ) (D Z T R holes L : ℕ → ℝ)
    (hH : 1 ≤ H) (hM : 1 ≤ M)
    (hz : ∀ h, 2 ≤ h → h ≤ 2*H+1 → 0 ≤ Z h ∧ Z h ≤ 1)
    (hhole : ∀ h, 1 ≤ h → h ≤ 2*H → 0 ≤ holes h)
    (hR : ∀ h, 1 ≤ h → h ≤ 2*H+1 →
      0 ≤ R h ∧ R h ≤ M*(M-1)/2)
    (hT : ∀ j, 1 ≤ j → j ≤ H → T (j+H)-T j ≤ (H:ℝ)*(M-1))
    (hL : ∀ h, 1 ≤ h → h ≤ 2*H →
      0 ≤ L h ∧ L h ≤ (M-1)*holes h)
    (hmoment : ∀ h, 1 ≤ h → h ≤ 2*H →
      M*D (h+1) = M*(s-(h:ℝ)-Z (h+1))+2*(T h+R h-R (h+1)+L h))
    (hgrad : ∀ h, 2 ≤ h → h ≤ 2*H →
      D (h+1)-D h ≥ 2*(s-(h:ℝ))-1+2*holes h) :
    (H:ℝ)^2*(2*s-2*H-4) ≤ H+2*(M-1) := by
  have hlo := integrate_gradient_with_holes H s D holes hH (by
    intro h h1 h2; exact hhole h (by omega) h2) hgrad
  have hhi := dynamic_block_hole_upper H M s D Z T R holes L hH hM
    hz hhole hR hT hL hmoment
  linarith

/-- Optimized extraction, with the real H-bounds supplied by the integer
    choice H=floor(2(s-2)/3). -/
theorem optimized_cubic_extraction
    (M s H : ℝ) (hs : 6 ≤ s)
    (hlo : 2*(s-3)/3 ≤ H) (hhi : H ≤ 2*(s-2)/3)
    (hblock : H^2*(2*s-2*H-4) ≤ H+2*(M-1)) :
    (s-3)^3 ≤ (27/4)*(M-1) := by
  have hnon : 0 ≤ 2*(s-3)/3 := by linarith
  have hH : 0 ≤ H := by linarith
  have hsq : (2*(s-3)/3)^2 ≤ H^2 := by
    have hp := mul_nonneg (show 0 ≤ H-2*(s-3)/3 by linarith)
      (show 0 ≤ H+2*(s-3)/3 by linarith)
    nlinarith [hp]
  have hw : 0 ≤ 2*s-2*H-4 := by linarith
  have hweight : 2*(s-2)/3 ≤ 2*s-2*H-4 := by linarith
  have hp1 := mul_le_mul_of_nonneg_right hsq hw
  have hp2 := mul_le_mul_of_nonneg_left hweight (sq_nonneg (2*(s-3)/3))
  have hmain : (8/27:ℝ)*(s-3)^2*(s-2) ≤ H^2*(2*s-2*H-4) := by
    nlinarith [hp1,hp2]
  have hg0 : 0 ≤ (s-6)*(4*s-9) := by
    apply mul_nonneg <;> linarith
  have hgap : H ≤ (8/27:ℝ)*(s-3)^2 := by
    nlinarith [hg0]
  nlinarith [hmain,hgap,hblock]

/-- The optimized cubic bound from explicit per-lag scalar hypotheses.
    The conversion from a Sidon graph to these hypotheses remains a paper
    argument, not part of this theorem. -/
theorem abstract_optimized_cubic_bound
    (H : ℕ) (M s : ℝ) (D Z T R holes L : ℕ → ℝ)
    (hH : 1 ≤ H) (hM : 1 ≤ M) (hs : 6 ≤ s)
    (hlo : 2*(s-3)/3 ≤ (H:ℝ)) (hhi : (H:ℝ) ≤ 2*(s-2)/3)
    (hz : ∀ h, 2 ≤ h → h ≤ 2*H+1 → 0 ≤ Z h ∧ Z h ≤ 1)
    (hhole : ∀ h, 1 ≤ h → h ≤ 2*H → 0 ≤ holes h)
    (hR : ∀ h, 1 ≤ h → h ≤ 2*H+1 →
      0 ≤ R h ∧ R h ≤ M*(M-1)/2)
    (hT : ∀ j, 1 ≤ j → j ≤ H → T (j+H)-T j ≤ (H:ℝ)*(M-1))
    (hL : ∀ h, 1 ≤ h → h ≤ 2*H →
      0 ≤ L h ∧ L h ≤ (M-1)*holes h)
    (hmoment : ∀ h, 1 ≤ h → h ≤ 2*H →
      M*D (h+1) = M*(s-(h:ℝ)-Z (h+1))+2*(T h+R h-R (h+1)+L h))
    (hgrad : ∀ h, 2 ≤ h → h ≤ 2*H →
      D (h+1)-D h ≥ 2*(s-(h:ℝ))-1+2*holes h) :
    (s-3)^3 ≤ (27/4)*(M-1) := by
  have hblock := abstract_hole_cancellation H M s D Z T R holes L hH hM
    hz hhole hR hT hL hmoment hgrad
  exact optimized_cubic_extraction M s H hs hlo hhi hblock

/-- Sparse scalar cancellation; missing pairs add 10 d H. -/
theorem sparse_aggregate_hole_cancellation
    (M H t d B T R L E holes : ℝ)
    (hM : 1 ≤ M) (hH : 0 ≤ H) (hd : 0 ≤ d) (hh : 0 ≤ holes)
    (hB : B ≤ -H^2+H+2*d*H)
    (hT : T ≤ (H^2+4*d*H)*(M-1))
    (hR : R ≤ M*(M-1))
    (hL : L ≤ (M-1)*holes)
    (hE : M*E=M*B+2*(T+R+L))
    (hlower : H^2*(2*t-2*H-3)+2*holes ≤ E) :
    H^2*(2*t-2*H-4) ≤ H+2*(M-1)+10*d*H := by
  have hB' := mul_le_mul_of_nonneg_left hB (by linarith : 0 ≤ M)
  have hLo' := mul_le_mul_of_nonneg_left hlower (by linarith : 0 ≤ M)
  have hdh := mul_nonneg hd hH
  have hA : M*(H^2*(2*t-2*H-4)) ≤
      M*(H+2*(M-1)+10*d*H) := by
    nlinarith [sq_nonneg H, hdh]
  exact le_of_mul_le_mul_left hA (by linarith)

/-- Optimized sparse cubic extraction for t>=6. -/
theorem sparse_optimized_cubic_extraction
    (M t H d : ℝ) (ht : 6 ≤ t) (hd : 0 ≤ d)
    (hlo : 2*(t-3)/3 ≤ H) (hhi : H ≤ 2*(t-2)/3)
    (hblock : H^2*(2*t-2*H-4) ≤ H+2*(M-1)+10*d*H) :
    (t-3)^3 ≤ (27/4)*(M-1)+(45/2)*d*(t-2) := by
  have hnon : 0 ≤ 2*(t-3)/3 := by linarith
  have hH : 0 ≤ H := by linarith
  have hsq : (2*(t-3)/3)^2 ≤ H^2 := by
    have hp := mul_nonneg (show 0 ≤ H-2*(t-3)/3 by linarith)
      (show 0 ≤ H+2*(t-3)/3 by linarith)
    nlinarith [hp]
  have hw : 0 ≤ 2*t-2*H-4 := by linarith
  have hweight : 2*(t-2)/3 ≤ 2*t-2*H-4 := by linarith
  have hp1 := mul_le_mul_of_nonneg_right hsq hw
  have hp2 := mul_le_mul_of_nonneg_left hweight (sq_nonneg (2*(t-3)/3))
  have hmain : (8/27:ℝ)*(t-3)^2*(t-2) ≤ H^2*(2*t-2*H-4) := by
    nlinarith [hp1,hp2]
  have hg0 : 0 ≤ (t-6)*(4*t-9) := by
    apply mul_nonneg <;> linarith
  have hgap : H ≤ (8/27:ℝ)*(t-3)^2 := by
    nlinarith [hg0]
  have hdhi := mul_le_mul_of_nonneg_left hhi (show 0 ≤ 10*d by linarith)
  nlinarith [hmain,hgap,hblock,hdhi]


end ColumnHoleCancellationFinite
