import Submission.Proof.BinPrice1
import Submission.Proof.Frontier1

/-! Finite price for a masked Selberg remainder on any selected family of pairs.
There are independent harmonic envelopes for the common divisor (atom at 1)
and for the two `g`-divisible rough arms. No pair-independence is assumed. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace MaskedBins1
open Finset Frontier1 BinPrice1
open scoped Classical
noncomputable section

def level (b R : ℕ) (v : ℕ×ℕ) : ℕ := depth b R v + Nat.log b (gcdOf v)

/-- The cofactor `R²/[d,e]` is between the products of the three lower and
upper grid endpoints. -/
theorem scale (b R : ℕ) (hb : 1 < b) (v : ℕ×ℕ)
    (hd : 0 < v.1) (hdR : v.1 ≤ R) (he : 0 < v.2) (heR : v.2 ≤ R) :
    b ^ level b R v * lcmOf v ≤ R^2 ∧ R^2 < b^(level b R v + 3)*lcmOf v := by
  let i := bin b R v.1
  let j := bin b R v.2
  let l := Nat.log b (gcdOf v)
  have gl : gcdOf v * lcmOf v = v.1 * v.2 := Nat.gcd_mul_lcm ..
  have gl' := Nat.gcd_pos_of_pos_left v.2 hd
  have hl : 0 < lcmOf v := Nat.lcm_pos hd he
  have a : b^i*v.1 ≤ R := dyadic_prod_le hd hdR
  have c : b^j*v.2 ≤ R := dyadic_prod_le he heR
  have a' : R < b^(i+1)*v.1 := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_pow_succ_log_self hb _)
  have c' : R < b^(j+1)*v.2 := (Nat.div_lt_iff_lt_mul he).mp (Nat.lt_pow_succ_log_self hb _)
  have e : b^l ≤ gcdOf v := Nat.pow_log_le_self b gl'.ne'
  have e' : gcdOf v < b^(l+1) := Nat.lt_pow_succ_log_self hb _
  change b^(i+j+l)*lcmOf v ≤ R^2 ∧ R^2 < b^(i+j+l+3)*lcmOf v
  constructor
  · calc
      _ = b^i*b^j*(b^l*lcmOf v) := by simp only [pow_add]; ring
      _ ≤ b^i*b^j*(gcdOf v*lcmOf v) := by gcongr
      _ = (b^i*v.1)*(b^j*v.2) := by rw [gl]; ring
      _ ≤ R^2 := by rw [sq]; gcongr
  · have hb' : 0 < b := by omega
    calc
      _ < (b^(i+1)*v.1)*(b^(j+1)*v.2) := by rw [sq]; gcongr
      _ = b^(i+1)*b^(j+1) * (gcdOf v*lcmOf v) := by rw [gl]; ring
      _ < b^(i+1)*b^(j+1) * (b^(l+1)*lcmOf v) := by gcongr
      _ = _ := by simp only [pow_add]; ring

private lemma box {S : Finset (ℕ × ℕ)} {D : Finset ℕ} {b R g s i : ℕ}
    (hS : ∀ v ∈ S, v ∈ D ×ˢ D ∧ gcdOf v = g ∧ depth b R v = s ∧ bin b R v.1 = i)
    (hD : ∀ d ∈ D, 0 < d) (c : ℝ) (hc : 0 ≤ c) :
    ∑ v ∈ S, c / (lcmOf v:ℝ) ≤
      c / g * arm D b R g i * arm D b R g (s-i) := by
  let B := block D b R g i ×ˢ block D b R g (s-i)
  have hsub : S ⊆ B := by
    intro v hv
    obtain ⟨hmem,hg,hs,hi⟩ := hS v hv
    dsimp only [B]
    rw [← hg]
    exact mem_product.mpr ⟨mem_filter.mpr ⟨(mem_product.mp hmem).1,Nat.gcd_dvd_left ..,hi⟩,
      mem_filter.mpr ⟨(mem_product.mp hmem).2,Nat.gcd_dvd_right ..,by unfold depth at hs; omega⟩⟩
  have heval v (hv : v ∈ S) : c / (lcmOf v:ℝ) = c/g * (g/v.1:ℝ) * (g/v.2:ℝ) := by
    obtain ⟨hmem,hg,_⟩ := hS v hv
    have hd' := hD _ (mem_product.mp hmem).1
    have he' := hD _ (mem_product.mp hmem).2
    have hg' := Nat.gcd_pos_of_pos_left v.2 hd'
    have hl' := Nat.lcm_pos hd' he'
    have hgl : (g:ℝ) * ↑(lcmOf v) = (v.1:ℝ) * v.2 := by
      rw [← hg]; exact_mod_cast Nat.gcd_mul_lcm v.1 v.2
    have hg0 : (g:ℝ) ≠ 0 := by rw [← hg]; exact_mod_cast hg'.ne'
    have hl0 : (lcmOf v:ℝ) ≠ 0 := by exact_mod_cast hl'.ne'
    have hd0 : (v.1:ℝ) ≠ 0 := by exact_mod_cast hd'.ne'
    have he0 : (v.2:ℝ) ≠ 0 := by exact_mod_cast he'.ne'
    field_simp [hg0,hl0,hd0,he0]
    linear_combination -c * hgl
  rw [sum_congr rfl heval]
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ => by positivity)).trans_eq ?_
  simp only [B,sum_product,arm,mul_sum,sum_mul]
  rw [sum_comm]

private lemma Fc (L i : ℕ) : 0 ≤ coefCell L i := by unfold coefCell; split_ifs <;> positivity
private lemma Jc (L i : ℕ) : 0 ≤ gcdCell L i := by unfold gcdCell; split_ifs <;> positivity

/-- In one shell, two (possibly unequal) small-factor prices enter; factor the
reciprocal lcm before relaxing the gcd restriction. -/
theorem layer (D G : Finset ℕ) (b R L s : ℕ) (S : Finset (ℕ × ℕ)) (A Q : ℝ)
    (hD : ∀ d ∈ D, 0 < d) (hA0 : 0 ≤ A)
    (hS : ∀ v ∈ S, v ∈ D ×ˢ D ∧ level b R v = s ∧ gcdOf v ∈ G)
    (hA : ∀ g ∈ G, ∀ i ≤ s, arm D b R g i ≤ A)
    (hQ : ∀ l ≤ s, (∑ g ∈ G with Nat.log b g = l, (g:ℝ)⁻¹) ≤ Q*gcdCell L l) :
    ∑ v ∈ S, coefCell L (bin b R v.1)*coefCell L (bin b R v.2)/(lcmOf v:ℝ) ≤
      A^2 * Q * conv L s := by
  let w (v : ℕ × ℕ) := coefCell L (bin b R v.1)*coefCell L (bin b R v.2)/(lcmOf v:ℝ)
  let P i := ∑ j ∈ range (s-i+1),coefCell L j * coefCell L (s-i-j)
  let B l := S.filter fun v => Nat.log b (gcdOf v) = l
  let T l g := (B l).filter fun v => gcdOf v = g
  change ∑ v ∈ S, w v ≤ _
  have h1 v (hv : v ∈ S) : Nat.log b (gcdOf v) ∈ range (s+1) := by
    have := (hS v hv).2.1; unfold level at this; simp only [mem_range]; omega
  rw [← sum_fiberwise_of_maps_to h1]
  have hg l g (hm : g ∈ G) (hl : l ≤ s) : ∑ v ∈ T l g,w v ≤ A^2 * P l * (g:ℝ)⁻¹ := by
    have hT v (h : v ∈ T l g) : v ∈ D ×ˢ D ∧ gcdOf v = g ∧ depth b R v = s-l := by
      obtain ⟨h,hg⟩ := mem_filter.mp h
      obtain ⟨h,hl'⟩ := mem_filter.mp h
      have h' := (hS v h).2.1; unfold level at h'; rw [hl'] at h'
      exact ⟨(hS v h).1,hg,by omega⟩
    have hi v (h : v ∈ T l g) : bin b R v.1 ∈ range (s-l+1) := by
      have h' := (hT v h).2.2; unfold depth at h'; rw [mem_range]; omega
    rw [← sum_fiberwise_of_maps_to hi]
    calc
      _ ≤ ∑ i ∈ range (s-l+1), A^2 * (coefCell L i * coefCell L (s-l-i)) * (g:ℝ)⁻¹ := by
        apply sum_le_sum; intro i him
        let C := (T l g).filter fun v => bin b R v.1 = i
        have hC v (h : v ∈ C) : v ∈ D ×ˢ D ∧ gcdOf v = g ∧ depth b R v = s-l ∧ bin b R v.1 = i := by
          obtain ⟨h,hi⟩ := mem_filter.mp h
          exact ⟨(hT v h).1,(hT v h).2.1,(hT v h).2.2,hi⟩
        have hw v (h : v ∈ C) : w v = (coefCell L i * coefCell L (s-l-i))/(lcmOf v:ℝ) := by
          obtain ⟨_,_,h,hi⟩ := hC v h; unfold depth at h
          have hj : bin b R v.2 = s-l-i := by omega
          simp only [w,hi,hj]
        change (∑ v ∈ C,w v) ≤ _
        rw [sum_congr rfl hw]
        refine (box hC hD _ (mul_nonneg (Fc ..) (Fc ..))).trans ?_
        have hi0 : i ≤ s := by rw [mem_range] at him; omega
        have hj0 : s-l-i ≤ s := by omega
        have ha := hA g hm i hi0; have ha' := hA g hm _ hj0
        have hb0 : 0 ≤ arm D b R g i := sum_nonneg fun _ _ => by positivity
        have hb1 : 0 ≤ arm D b R g (s-l-i) := sum_nonneg fun _ _ => by positivity
        calc
          _ ≤ coefCell L i * coefCell L (s-l-i) / g * (A*A) := by
            rw [mul_assoc]; gcongr; exact div_nonneg (mul_nonneg (Fc ..) (Fc ..)) (by positivity)
          _ = _ := by ring
      _ = _ := by simp only [P,mul_sum,sum_mul]
  have h2 l (hl : l ∈ range (s+1)) : ∑ v ∈ B l,w v ≤ A^2 * Q * (gcdCell L l*P l) := by
    have hl' : l ≤ s := Nat.le_of_lt_succ (mem_range.mp hl)
    have ht v (h : v ∈ B l) : gcdOf v ∈ G.filter (fun g => Nat.log b g = l) :=
      mem_filter.mpr ⟨(hS v (mem_filter.mp h).1).2.2,(mem_filter.mp h).2⟩
    rw [← sum_fiberwise_of_maps_to ht]
    have hp : 0 ≤ P l := sum_nonneg fun i _ => mul_nonneg (Fc ..) (Fc ..)
    calc
      _ ≤ ∑ g ∈ G with Nat.log b g = l,A^2*P l*(g:ℝ)⁻¹ :=
        sum_le_sum fun g hm => hg l g (mem_filter.mp hm).1 hl'
      _ = (A^2*P l)*∑ g ∈ G with Nat.log b g = l,(g:ℝ)⁻¹ := by rw [← mul_sum]
      _ ≤ (A^2*P l)*(Q*gcdCell L l) := by gcongr; exact hQ _ hl'
      _ = _ := by ring
  exact (sum_le_sum h2).trans_eq (by simp only [P,conv,mul_sum])


/-- Arbitrarily signed coefficients and row errors on any selected family: the
result retains *all three* independent bin prices, reducing jointly to `rho`. -/
theorem priced (D G : Finset ℕ) (b R m K : ℕ) (hm : 0 < m) (S : Finset (ℕ × ℕ))
    (A Q B E : ℝ) (wt rem : ℕ → ℝ) (f : ℕ → ℝ)
    (hD : ∀ d ∈ D, 0 < d) (hA0 : 0 ≤ A) (hQ0 : 0 ≤ Q) (hB : 0 ≤ B) (hE : 0 ≤ E)
    (hS : ∀ v ∈ S, v ∈ D ×ˢ D ∧ level b R v ≤ K ∧ gcdOf v ∈ G)
    (hA : ∀ g ∈ G, ∀ i ≤ K, arm D b R g i ≤ A)
    (hQ : ∀ l ≤ K, (∑ g ∈ G with Nat.log b g = l,(g:ℝ)⁻¹) ≤ Q*gcdCell (2*m) l)
    (hw : ∀ v ∈ S, |wt v.1| ≤ B*coefCell (2*m) (bin b R v.1) ∧
      |wt v.2| ≤ B*coefCell (2*m) (bin b R v.2))
    (hf : ∀ s ≤ K, 0 ≤ f s)
    (he : ∀ v ∈ S, |rem (lcmOf v)| ≤ E*f (level b R v)/(lcmOf v:ℝ)) :
    |∑ v ∈ S, wt v.1 * wt v.2 * rem (lcmOf v)| ≤
      (B^2*E*A^2*Q) * ∑ s ∈ range (K+1), f s * (m * rho (((s:ℝ)+4)/m)) := by
  let L := 2*m
  let u d := coefCell L (bin b R d)
  let w (v : ℕ × ℕ) := u v.1*u v.2/(lcmOf v:ℝ)
  let I s := S.filter fun v => level b R v = s
  have hw' (v) (hv : v ∈ S) : |wt v.1*wt v.2*rem (lcmOf v)| ≤
      (B^2*E) * (f (level b R v)*w v) := by
    have hu d : 0 ≤ u d := Fc ..
    obtain ⟨h1,h2⟩ := hw v hv
    rw [abs_mul,abs_mul]
    calc
      _ ≤ B*u v.1 * (B*u v.2) * (E*f (level b R v)/(lcmOf v:ℝ)) :=
        mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg hB (hu _))) (he v hv)
          (abs_nonneg _) (mul_nonneg (mul_nonneg hB (hu _)) (mul_nonneg hB (hu _)))
      _ = _ := by dsimp [w]; ring
  have hi v (hv : v ∈ S) : level b R v ∈ range (K+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (hS v hv).2.1)
  have hc s (hs : s ∈ range (K+1)) : ∑ v ∈ I s, f (level b R v) * w v ≤
      (A^2 * Q) * (f s*(m*rho (((s:ℝ)+4)/m))) := by
    have hs' := Nat.le_of_lt_succ (mem_range.mp hs)
    have h' := layer D G b R L s (I s) A Q hD hA0 (fun v hv =>
      ⟨(hS v (mem_filter.mp hv).1).1,(mem_filter.mp hv).2,(hS v (mem_filter.mp hv).1).2.2⟩)
      (fun g hg i hi => hA g hg i (hi.trans hs')) (fun l hl => hQ l (hl.trans hs'))
    rw [sum_congr rfl (fun v hv => show f (level b R v)*w v = f s*w v by rw [(mem_filter.mp hv).2]),←mul_sum]
    calc
      _ ≤ f s*(A^2*Q*conv L s) := mul_le_mul_of_nonneg_left h' (hf s hs')
      _ ≤ f s*(A^2*Q*(m*rho (((s:ℝ)+4)/m))) := by gcongr; exacts [hf s hs',conv_le _ _ hm]
      _ = _ := by ring
  calc
    _ ≤ ∑ v ∈ S,|wt v.1*wt v.2*rem (lcmOf v)| := abs_sum_le_sum_abs ..
    _ ≤ ∑ v ∈ S,(B^2*E)*(f (level b R v)*w v) := sum_le_sum hw'
    _ = (B^2*E)*∑ s ∈ range (K+1),∑ v ∈ I s,f (level b R v)*w v := by
      rw [←mul_sum,←sum_fiberwise_of_maps_to hi]
    _ ≤ (B^2*E)*∑ s ∈ range (K+1),(A^2*Q)*(f s*(m*rho (((s:ℝ)+4)/m))) := by
      exact mul_le_mul_of_nonneg_left (sum_le_sum hc) (by positivity)
    _ = _ := by rw [←mul_sum]; ring

/-- The exact quotient-arm harmonic interval for the arithmetic rough density
input. It is uniform in the common divisor and loses no dyadic constant. -/
theorem arm_window (D : Finset ℕ) (b R g i : ℕ) (hb : 1 < b) (hg : 0 < g)
    (Good : ℕ → Prop) [DecidablePred Good] (hD : ∀ d ∈ D, 0 < d ∧ d ≤ R)
    (hgood : ∀ d ∈ D, g ∣ d → Good (d/g)) : arm D b R g i ≤
      ∑ n ∈ Ioc (R/(b^(i+1)*g)) (R/(b^i*g)) with Good n, (n:ℝ)⁻¹ := by
  let S := block D b R g i
  let T := (Ioc (R/(b^(i+1)*g)) (R/(b^i*g))).filter Good
  have hb' : 0 < b := by omega
  have hq (d) (hd : d ∈ S) : d/g ∈ T := by
    obtain ⟨hd,hg',hi⟩ := mem_filter.mp hd
    have hp := (hD d hd).1
    have hhi : b^i*d ≤ R := hi ▸ dyadic_prod_le (b:=b) hp (hD d hd).2
    have hlo : R < b^(i+1)*d := (Nat.div_lt_iff_lt_mul hp).mp (hi ▸ Nat.lt_pow_succ_log_self hb (R/d))
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul (by positivity)).mpr ?_,
      (Nat.le_div_iff_mul_le (by positivity)).mpr ?_⟩,hgood d hd hg'⟩
    · rwa [mul_left_comm,Nat.div_mul_cancel hg']
    · rwa [mul_left_comm,Nat.div_mul_cancel hg']
  have hin : Set.InjOn (·/g) S := by
    intro a ha b hb e
    simpa only [Nat.div_mul_cancel (mem_filter.mp ha).2.1,Nat.div_mul_cancel (mem_filter.mp hb).2.1] using congrArg (·*g) e
  have val d (hd : d ∈ S) : g/(d:ℝ) = ((d/g:ℕ):ℝ)⁻¹ := by
    have hm := Nat.div_mul_cancel (mem_filter.mp hd).2.1
    have hh : ((d/g:ℕ):ℝ)*(g:ℝ) = d := by exact_mod_cast hm
    rw [←hh]; field_simp
  change (∑ d ∈ S,g/(d:ℝ)) ≤ ∑ n ∈ T,(n:ℝ)⁻¹
  rw [sum_congr rfl val,←sum_image (f:=fun n:ℕ => (n:ℝ)⁻¹) hin]
  exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hq) (fun _ _ _ => by positivity)

end
end MaskedBins1
