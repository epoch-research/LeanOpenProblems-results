import Submission.P773LowComb
import Submission.P773HighPack
import Submission.P773GateData

/-! # Finite low moments on the native record times

A fixed permutation chooses the stride and the two complementary comb legs.
The time window and the record weight always use the original hypotenuse `q`.
-/

namespace P773Moments
noncomputable section
open Finset P773Native P773Fold P773LowComb P773HighPack P773Gate
open scoped BigOperators

/-- Multiplication by the positive stride embeds the record times into the full
stride box, even when the record window was cut out with a larger `q`. -/
private theorem times_le_stride {N q r : ℕ} (hr : 0 < r) (hrq : r ≤ q)
    (F : ℤ → ℝ) (hF : ∀ h, 0 ≤ F h) :
    (∑ t ∈ times N q, F ((r:ℤ)*t)) ≤ ∑ h ∈ stride N r, F h := by
  have hrz : (r:ℤ) ≠ 0 := by exact_mod_cast hr.ne'
  let e : ℤ ↪ ℤ := ⟨fun t => (r:ℤ)*t, fun _ _ h => mul_left_cancel₀ hrz h⟩
  have hbound : (r:ℤ)*((2*N/q:ℕ):ℤ) ≤ ((2*N:ℕ):ℤ) := by
    exact_mod_cast (Nat.mul_le_mul_right (2*N/q) hrq).trans (Nat.mul_div_le (2*N) q)
  have sub : (times N q).map e ⊆ stride N r := by
    intro h hh
    obtain ⟨t, ht, rfl⟩ := mem_map.mp hh
    have hb : t ∈ MidpointCombGram773.box (2*N/q) := (mem_sdiff.mp ht).1
    refine mem_filter.mpr ⟨mem_Icc.mpr (abs_le.mp ?_), dvd_mul_right _ _⟩
    change |(r:ℤ)*t| ≤ ((2*N:ℕ):ℤ)
    rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg r)]
    exact (mul_le_mul_of_nonneg_left (abs_le.mpr (mem_Icc.mp hb)) (Int.natCast_nonneg r)).trans hbound
  calc
    _ = ∑ h ∈ (times N q).map e, F h := (sum_map _ e F).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun h _ _ => hF h)

/-- The angular loss occurs once, on converting the record weight `q/N`
to the stride weight `r/N`. -/
private theorem record_bound {N q d r K : ℕ} (hN : 0 < N) (hd : 0 < d) (hr : 0 < r)
    (hdN : d ≤ N) (hrN : r ≤ N) (hrq : r ≤ q) (hangle : q ≤ K*r)
    (hτ : d.divisors.card ≤ K) (J : ℕ) (f : ℤ → ℂ) (hf : slot N f) (b : ℝ) :
    ((q:ℝ)/N) * (∑ t ∈ times N q, supLow N d f ((r:ℤ)*t) b ^ 2) ≤
      (K:ℝ)*(75*K*J*b^2 + (5/(2*(N:ℝ)^4))*sampledDiag N d r J f) := by
  let F (h : ℤ) := supLow N d f h b ^ 2
  have hF (h : ℤ) : 0 ≤ F h := sq_nonneg _
  have hqr : (q:ℝ) ≤ (K:ℝ)*r := by exact_mod_cast hangle
  have hτr : (d.divisors.card:ℝ) ≤ K := by exact_mod_cast hτ
  calc
    _ ≤ ((K:ℝ)*r/N) * (∑ h ∈ stride N r, F h) :=
      mul_le_mul (div_le_div_of_nonneg_right hqr (by positivity)) (times_le_stride hr hrq F hF)
        (sum_nonneg fun _ _ => hF _) (by positivity)
    _ = (K:ℝ)*(((r:ℝ)/N)*(∑ h ∈ stride N r, F h)) := by rw [mul_div_assoc, mul_assoc]
    _ ≤ (K:ℝ)*(75*d.divisors.card*J*b^2 + (5/(2*(N:ℝ)^4))*sampledDiag N d r J f) :=
      mul_le_mul_of_nonneg_left (per_stride_supLow hN hd hr hdN hrN J f hf b) (by positivity)
    _ ≤ _ := by gcongr

variable {α : Type*} {E : Finset α} {c : α → Dirs} {P N K : ℕ}

private theorem coord_bounds (H : Family E c P N K) {s : Dirs → ℕ}
    (hs : s ∈ [Dirs.q, Dirs.u, Dirs.v]) {i : α} (hi : i ∈ E) :
    s (c i) ∈ Ioc 0 (16*P^2) ∧ s (c i) ≤ (c i).q ∧ (c i).q ≤ K*s (c i) := by
  obtain ⟨hq,hu,hv,_,_,_,hpy⟩ := H.proper i hi
  have height := (H.heights i hi).2
  have huq : (c i).u ≤ (c i).q := (Nat.pow_le_pow_iff_left two_ne_zero).mp (by omega)
  have hvq : (c i).v ≤ (c i).q := (Nat.pow_le_pow_iff_left two_ne_zero).mp (by omega)
  have hK : 0 < K := lt_of_lt_of_le (by decide) H.bigK
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact ⟨mem_Ioc.mpr ⟨hq,height⟩, le_rfl, Nat.le_mul_of_pos_left _ hK⟩
  · exact ⟨mem_Ioc.mpr ⟨hu,huq.trans height⟩, huq, (H.angle i hi).1⟩
  · exact ⟨mem_Ioc.mpr ⟨hv,hvq.trans height⟩, hvq, (H.angle i hi).2⟩

private theorem coprime_of_perm {r a b : Dirs → ℕ}
    (hπ : [r,a,b].Perm [Dirs.q,Dirs.u,Dirs.v]) {x : Dirs} (hx : x.Proper) :
    (r x).Coprime (a x * b x) := by
  obtain ⟨_,_,_,hqu,hqv,huv,_⟩ := hx
  have hp : [x.q,x.u,x.v].Pairwise Nat.Coprime := by
    apply List.pairwise_cons.mpr
    exact ⟨by simpa using And.intro hqu hqv, List.pairwise_pair.mpr huv⟩
  have hp' : [r x,a x,b x].Pairwise Nat.Coprime :=
    (hπ.symm.map fun s => s x).pairwise hp Nat.Coprime.symm
  have hr := (List.pairwise_cons.mp hp').1
  exact (hr (a x) (by simp)).mul_right (hr (b x) (by simp))

/-- After cancellation the two terms are `75*m/k^62` and `96000*m/k^60`. -/
private theorem absorb {k n m : ℝ} (hk : 65536 ≤ k) (hn : 0 < n) (hm : 0 ≤ m) :
    k*(m*(75*k*k^128*(1/k^96)^2) + (5/(2*n^4))*(2400*16*m*n^4*k^3/k^64)) ≤ m/k^48 := by
  have hk1 : 1 ≤ k := by linarith
  have hk0 : 0 < k := zero_lt_one.trans_le hk1
  have h2 : 1 ≤ k^2 := one_le_pow₀ hk1
  have h12 : 96075 ≤ k^12 := calc
    _ ≤ (65536:ℝ)^2 := by norm_num
    _ ≤ k^2 := pow_le_pow_left₀ (by norm_num) hk _
    _ ≤ _ := pow_le_pow_right₀ hk1 (by decide)
  calc
    _ = (m/k^62)*(75+96000*k^2) := by field_simp; ring
    _ ≤ (m/k^62)*(k^12*k^2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (show 75+96000*k^2 ≤ 96075*k^2 by linarith only [h2]).trans
        (mul_le_mul_of_nonneg_right h12 (sq_nonneg _))
    _ = _ := by field_simp

/-- The finite second moment for any permutation of the three coordinates. -/
theorem moment_perm (H : Family E c P N K) {r a b : Dirs → ℕ}
    (hπ : [r,a,b].Perm [Dirs.q,Dirs.u,Dirs.v]) (f : ℤ → ℂ) (hf : slot N f) :
    (∑ i ∈ E, ((c i).q:ℝ)/N * ∑ t ∈ times N (c i).q,
      supLow N (a (c i)*b (c i)) f ((r (c i):ℤ)*t) (1/(K:ℝ)^96) ^ 2) ≤
        (E.card:ℝ)/(K:ℝ)^48 := by
  let J := K^128
  let cutoff := 1/(K:ℝ)^96
  let D (i : α) := sampledDiag N (a (c i)*b (c i)) (r (c i)) J f
  let B := 75*(K:ℝ)*J*cutoff^2
  let W := 5/(2*(N:ℝ)^4)
  have hK : 0 < K := lt_of_lt_of_le (by decide) H.bigK
  have h256 : 256 ≤ P := ((by decide : 256 ≤ 65536).trans H.bigK).trans
    ((Nat.le_self_pow (by decide) K).trans H.short)
  have hP : 0 < P := by omega
  have hN : 0 < N := H.scale ▸ pow_pos hP _
  have hlarge : (16:ℕ)^12 ≤ P^8 :=
    (by decide : (16:ℕ)^12 ≤ 256^8).trans (Nat.pow_le_pow_left h256 _)
  have hh : 16*P^2 ≤ P^3 := calc
    _ ≤ P*P^2 := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring
  have h3 : P^3 ≤ N := H.scale ▸ Nat.pow_le_pow_right hP (by decide)
  have h6 : P^6 ≤ N := H.scale ▸ Nat.pow_le_pow_right hP (by decide)
  have bounds (s : Dirs → ℕ) (hs : s ∈ [r,a,b]) (i : α) (hi : i ∈ E) :=
    coord_bounds H (hπ.subset hs) hi
  have cap (s : Dirs → ℕ) (hs : s ∈ [r,a,b]) := H.fiber s (by simpa using hπ.subset hs)
  have spread : Spread E (fun i => r (c i)) (fun i => a (c i)) (fun i => b (c i)) (16*P^2) K :=
    ⟨fun i hi => (bounds r (by simp) i hi).1, fun i hi => (bounds a (by simp) i hi).1,
     fun i hi => (bounds b (by simp) i hi).1, fun i hi => coprime_of_perm hπ (H.proper i hi),
     cap a (by simp), cap b (by simp)⟩
  have hJ : 1 ≤ J := Nat.one_le_pow _ _ hK
  have hsqrt : Real.sqrt (J:ℝ) = (K:ℝ)^64 := by
    rw [show (J:ℝ) = ((K:ℝ)^64)^2 by rw [←pow_mul]; exact Nat.cast_pow ..,
      Real.sqrt_sq (by positivity)]
  have high : (∑ i ∈ E, D i) ≤ 2400*16*(E.card:ℝ)*N^4*K^3/(K:ℝ)^64 := by
    simpa only [D, hsqrt, Nat.cast_ofNat] using
      (high_pack (C:=16) hP H.scale hlarge H.dens spread H.divisors hJ f hf)
  calc
    _ ≤ ∑ i ∈ E, (K:ℝ)*(B + W*D i) := by
      apply sum_le_sum
      intro i hi
      obtain ⟨hr,hrq,hangle⟩ := bounds r (by simp) i hi
      have ha := mem_Ioc.mp (spread.a_mem i hi)
      have hb := mem_Ioc.mp (spread.b_mem i hi)
      have hd := Nat.mul_pos ha.1 hb.1
      have hd6 : a (c i)*b (c i) ≤ P^6 := calc
        _ ≤ P^3*P^3 := Nat.mul_le_mul (ha.2.trans hh) (hb.2.trans hh)
        _ = _ := by ring
      have hτ := H.divisors _ hd (hd6.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 4096)))
      exact record_bound hN hd (mem_Ioc.mp hr).1 (hd6.trans h6) ((mem_Ioc.mp hr).2.trans (hh.trans h3))
        hrq hangle hτ J f hf cutoff
    _ = (K:ℝ)*((E.card:ℝ)*B + W*(∑ i ∈ E, D i)) := by
      rw [←mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, ←mul_sum]
    _ ≤ (K:ℝ)*((E.card:ℝ)*B + W*(2400*16*(E.card:ℝ)*N^4*K^3/(K:ℝ)^64)) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left high (show 0 ≤ W by dsimp only [W]; positivity))) (Nat.cast_nonneg _)
    _ ≤ _ := by
      dsimp only [B, cutoff, J, W]
      rw [Nat.cast_pow]
      exact absorb (by exact_mod_cast H.bigK) (Nat.cast_pos.mpr hN) (Nat.cast_nonneg _)

/-- Hypotenuse stride, with comb `u*v`. -/
theorem moment_q (H : Family E c P N K) (f : ℤ → ℂ) (hf : slot N f) :
    (∑ i ∈ E, ((c i).q:ℝ)/N * ∑ t ∈ times N (c i).q,
      supLow N ((c i).u*(c i).v) f (((c i).q:ℤ)*t) (1/(K:ℝ)^96) ^ 2) ≤
        (E.card:ℝ)/(K:ℝ)^48 :=
  moment_perm H (.refl _) f hf

/-- First leg stride, with comb `q*v`. -/
theorem moment_u (H : Family E c P N K) (f : ℤ → ℂ) (hf : slot N f) :
    (∑ i ∈ E, ((c i).q:ℝ)/N * ∑ t ∈ times N (c i).q,
      supLow N ((c i).q*(c i).v) f (((c i).u:ℤ)*t) (1/(K:ℝ)^96) ^ 2) ≤
        (E.card:ℝ)/(K:ℝ)^48 :=
  moment_perm H (.swap Dirs.q Dirs.u [Dirs.v]) f hf

/-- Second leg stride, with comb `q*u` (not `u*q`). -/
theorem moment_v (H : Family E c P N K) (f : ℤ → ℂ) (hf : slot N f) :
    (∑ i ∈ E, ((c i).q:ℝ)/N * ∑ t ∈ times N (c i).q,
      supLow N ((c i).q*(c i).u) f (((c i).v:ℤ)*t) (1/(K:ℝ)^96) ^ 2) ≤
        (E.card:ℝ)/(K:ℝ)^48 :=
  moment_perm H ((List.Perm.swap Dirs.q Dirs.v [Dirs.u]).trans (.cons _ (.swap _ _ []))) f hf

end
end P773Moments

namespace P773Gate
export P773Moments (moment_q moment_u moment_v)
end P773Gate
