import Submission.Proof.BinSplit1

/-! Arithmetic wiring of squarefree `1/φ` and natural harmonic bins to the
actual three Selberg measures. Uses only the two exported bin-estimate APIs. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace BinArms1
open Finset Filter Real KernelCoeff1 BinKernel1 Frontier1 MaskedBins1 BinPrice1
open scoped Classical
noncomputable section

/-- Literal small-factor input, independently supplied by `Rough10.squarefree_bins`. -/
def Small : Prop := ∃ C > (0:ℝ), ∀ (N : ℕ) (W : ℝ), 4 ≤ W → C ≤ log W →
    ∀ S : Finset ℕ, (∀ d ∈ S, Squarefree d) → (∀ d ∈ S, ∀ p ∈ d.primeFactors, W < (p:ℝ)) →
    (∀ t : ℝ, t ≤ N+1 → (∀ d ∈ S, log d / log W ≤ t) →
      (∑ d∈S, 1/(d.totient:ℝ)) ≤ max 1 t + 4^N*(C/log W)) ∧
    (∀ a t : ℝ, 1 ≤ a → a ≤ t → t ≤ a+1 → t ≤ N+1 →
      (∀ d ∈ S, a < log d / log W ∧ log d / log W ≤ t) →
      (∑ d∈S, 1/(d.totient:ℝ)) ≤ t-a+(1+2*4^N)*(C/log W))

/-- Literal natural-arm input, independently supplied by `Long10.power_bin`. -/
def Large : Prop := ∀ {e B τ η : ℝ}, 0 < e → 0 < B → 0 ≤ τ → 0 < η →
    ∀ᶠ w : ℝ in atTop, ∀ (X Y : ℝ), 1 ≤ X → X ≤ Y → w^e ≤ log X → log (Y/X) ≤ τ*log w →
      (∑ n ∈ (Ioc ⌊X⌋₊ ⌊Y⌋₊).filter (fun n => ∀ p ∈ ⌊w^B⌋₊.primesLE, ¬p ∣ n),(n:ℝ)⁻¹) ≤
        exp (-eulerMascheroniConstant)*τ/B + η

/-- On a fixed power grid, the real log-coordinate limits for a natural endpoint
are exact. -/
private lemma coord (b L i : ℕ) (hb : 1 < b) (hL : 0 < L) :
    log ((b^i:ℕ):ℝ) / log ((b^L:ℕ):ℝ) = (i:ℝ)/L := by
  have hb' : 1 < (b:ℝ) := by exact_mod_cast hb
  have hlog := log_pos hb'
  rw [Nat.cast_pow,Nat.cast_pow,log_pow,log_pow]; field_simp

private lemma apply_small (H : Small) (L T : ℕ) (hL : 0 < L) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ b : ℕ in atTop, ∀ S : Finset ℕ, (∀ d ∈ S, Squarefree d) →
      (∀ d ∈ S, 0 < d ∧ ∀ p : ℕ,p.Prime → p ∣ d → b^L < p) →
      (∀ i ≤ T, (∀ d ∈ S,d ≤ b^(i+1)) →
        (∑ d∈S,(d.totient:ℝ)⁻¹) ≤ max 1 (((i:ℝ)+1)/L)+ε) ∧
      (∀ i, L ≤ i → i ≤ T → (∀ d ∈ S, b^i < d ∧ d ≤ b^(i+1)) →
        (∑ d∈S,(d.totient:ℝ)⁻¹) ≤ (L:ℝ)⁻¹+ε/L) := by
  obtain ⟨C,hC,H⟩ := H
  have hL' : (1:ℝ) ≤ L := by exact_mod_cast hL
  let V : ℝ := (1+2*4^T)*C
  have hv : 0 < V := by positivity
  have hg : Tendsto (fun b:ℕ => log ((b^L:ℕ):ℝ)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop hL.ne'))
  filter_upwards [eventually_ge_atTop 4,hg.eventually_ge_atTop C,
      hg.eventually_ge_atTop (V*L/ε)] with b hb hCw hErr S hsf hS
  have hb' : 1 < b := by omega
  have hw : (4:ℝ) ≤ ((b^L:ℕ):ℝ) := by
    exact_mod_cast (show 4 ≤ b^L from hb.trans (by simpa using Nat.pow_le_pow_right (by omega : 0<b) (show 1 ≤ L from hL)))
  have hp : 0 < log ((b^L:ℕ):ℝ) := log_pos (by linarith)
  have hps (d) (hd:d∈S) (p) (hpd:p∈d.primeFactors) : ((b^L:ℕ):ℝ) < p := by
    exact_mod_cast ((hS d hd).2 p (Nat.prime_of_mem_primeFactors hpd) (Nat.dvd_of_mem_primeFactors hpd))
  have law := H T _ hw hCw S hsf hps
  have hδ : (1+2*4^T)*(C/log ((b^L:ℕ):ℝ)) ≤ ε/L := by
    rw [←mul_div_assoc,div_le_div_iff₀ hp (by positivity)]
    rw [div_le_iff₀ hε] at hErr; dsimp only [V] at hErr; linarith
  have hε' : ε/L ≤ ε := div_le_self hε.le hL'
  have hδ' : (4:ℝ)^T*(C/log ((b^L:ℕ):ℝ)) ≤ ε := by
    have hc0 : 0 ≤ C/log ((b^L:ℕ):ℝ) := by positivity
    exact (mul_le_mul_of_nonneg_right (by linarith [show (0:ℝ) ≤ 4^T by positivity]) hc0).trans (hδ.trans hε')
  have hiCap (i : ℕ) (hi : i ≤ T) : (((i:ℝ)+1)/L) ≤ (T:ℝ)+1 :=
    (div_le_self (by positivity) hL').trans (by exact_mod_cast Nat.succ_le_succ hi)
  have hup (i d : ℕ) (hd : d ∈ S) (he : d ≤ b^(i+1)) : log d/log ((b^L:ℕ):ℝ) ≤ ((i:ℝ)+1)/L := by
    rw [←Nat.cast_one (R:=ℝ),←Nat.cast_add,←coord b L (i+1) hb' hL]
    exact div_le_div_of_nonneg_right (log_le_log (Nat.cast_pos.mpr (hS _ hd).1) (by exact_mod_cast he)) hp.le
  constructor
  · intro i hi hEnd
    have h := law.1 _ (hiCap i hi) (fun d hd => hup i d hd (hEnd d hd))
    simpa only [one_div] using h.trans (add_le_add_right hδ' _)
  · intro i hi hi' hiS
    have hi0 : (1:ℝ) ≤ (i:ℝ)/L := by rw [le_div_iff₀ (by positivity),one_mul]; exact_mod_cast hi
    have h' := law.2 ((i:ℝ)/L) (((i:ℝ)+1)/L) hi0 (by gcongr; linarith)
      (by rw [add_div]; linarith [div_le_self (by norm_num : (0:ℝ) ≤ 1) hL']) (hiCap i hi')
      (fun d hd => ⟨by
          rw [←coord b L i hb' hL]
          exact div_lt_div_of_pos_right (log_lt_log (by positivity) (by exact_mod_cast (hiS d hd).1)) hp,
        hup i d hd (hiS d hd).2⟩)
    rw [add_div,add_sub_cancel_left] at h'
    simpa only [one_div] using h'.trans (add_le_add_right hδ _)

/-- Uniform arithmetic consumption of the cumulative and gcd-bin inputs on
all possible selected gcds, including the unit. -/
theorem short (H : Small) (L T : ℕ) (hL : 0 < L) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ b : ℕ in atTop, ∀ (P : Finset ℕ), (∀ p ∈ P,Nat.Prime p) → (∀ p ∈ P,b^L < p) →
      (∀ i ≤ T, (∑ n ∈ moduli P (b^(i+1)),(n.totient:ℝ)⁻¹) ≤ (1+ε)*coefCell L i) ∧
      (∀ G : Finset ℕ, (∀ g ∈ G, Squarefree g) → (∀ g ∈ G, 0 < g ∧ ∀ p : ℕ,p.Prime → p ∣ g → b^L < p) →
        ∀ l ≤ T, (∑ g ∈ G with Nat.log b g = l,(g:ℝ)⁻¹) ≤ (1+ε)*gcdCell L l) := by
  filter_upwards [eventually_ge_atTop 2,apply_small H L T hL ε hε] with b hb hl P hP hW
  constructor
  · intro i hi
    let D := moduli P (b^(i+1))
    have h := hl D (fun d hd => (moduli_arithmetic P _ _ hP hW hd).1) (fun d hd =>
      ⟨(moduli_spec P _ hP hd).1,(moduli_arithmetic P _ _ hP hW hd).2⟩)
    exact cumulative_price P b L i hL ε hε.le (h.1 i hi (fun d hd => (moduli_spec P _ hP hd).2.1))
  · intro G hs hg l hlt
    have hh := gcd_cells G b L T hb hL hg (ε/L) (by positivity) (fun i hi hi' => by
      let S := G.filter fun g => b^i < g ∧ g ≤ b^(i+1)
      exact (hl S (fun d hd => hs d (mem_filter.mp hd).1) (fun d hd => hg d (mem_filter.mp hd).1)).2 i hi hi'
        fun d hd => (mem_filter.mp hd).2) l hlt
    rwa [show (L:ℝ)*(ε/L)=ε by field_simp] at hh

/-- Long natural quotient arms in *actual* `Frontier1.arm`. The base tends to
infinity after `m,T` are fixed. Squaring the (fine) grid base is ample to leave
a power separation between natural-arm lengths and the fine sieve labels. -/
theorem long (H : Large) (m T : ℕ) (hm : 0 < m) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ b : ℕ in atTop, ∀ R : ℕ, 2*(b:ℝ)^2 ≤ log R →
      ∀ (P : Finset ℕ), (∀ p ∈ P,Nat.Prime p) → (∀ p ∈ P,b^(2*m) < p) →
      ∀ g : ℕ, 0 < g → g ≤ b^T → ∀ i ≤ T,
        arm (moduli P R) b R g i ≤ (exp (-eulerMascheroniConstant)/2 + ε)/m := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have H' := H (e:=1/(m:ℝ)) (B:=(2:ℝ)) (τ:=1/(m:ℝ)) (η:=ε/m) (by positivity)
    (by norm_num) (by positivity) (by positivity)
  have tend : Tendsto (fun b:ℕ => (b:ℝ)^m) atTop atTop :=
    (tendsto_pow_atTop hm.ne').comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (2*T+2),tend.eventually H'] with b hb hlaw R hR P hP hW g hg hgT i hI
  have hb' : 1 < b := by omega
  have hb0 : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hb1 : 1 < (b:ℝ) := by exact_mod_cast hb'
  have hg0 : 0 < (g:ℝ) := by exact_mod_cast hg
  have hR0 : 0 < (R:ℝ) := by by_contra! h; have := le_antisymm h (Nat.cast_nonneg R); rw [this,log_zero] at hR; nlinarith
  let X := (R:ℝ)/(b^(i+1)*g:ℕ)
  let Y := (R:ℝ)/(b^i*g:ℕ)
  have hx : 0 < X := by dsimp [X]; positivity
  have hy : 0 < Y := by dsimp [Y]; positivity
  have rat : Y/X = b := by dsimp [Y,X]; push_cast; rw [pow_succ]; field_simp
  have hup : b ≤ log X := by
    have hbT : 2*(T:ℝ)+2 ≤ b := by exact_mod_cast hb
    have hlng : log (g:ℝ) ≤ T*log b := by
      rw [←log_pow]; exact log_le_log hg0 (by exact_mod_cast hgT)
    have hI' : (i:ℝ) ≤ T := by exact_mod_cast hI
    have hlog : 0 ≤ log (b:ℝ) := (log_pos hb1).le
    have hid : log X = log R - (((i:ℝ)+1)*log b + log g) := by
      dsimp [X]; push_cast; rw [log_div hR0.ne' (by positivity),log_mul (by positivity) hg0.ne',log_pow,Nat.cast_add,Nat.cast_one]
    rw [hid]
    have hcap : (2*(T:ℝ)+2)*log b ≤ (b:ℝ)^2 := by rw [sq]; gcongr; exact log_le_self hb0.le
    nlinarith [mul_le_mul_of_nonneg_right hI' hlog,sq_nonneg ((b:ℝ)-1)]
  have hz : 1 ≤ X := (Real.log_le_log_iff (by norm_num) hx).mp (by rw [log_one]; exact hb0.le.trans hup)
  have hXY : X ≤ Y := (one_le_div hx).mp (by rw [rat]; exact hb1.le)
  have hh : ((b:ℝ)^m)^(1/(m:ℝ)) = b := by rw [←rpow_natCast_mul hb0.le,show (m:ℝ)*(1/m)=1 by field_simp,rpow_one]
  have H'' := hlaw X Y hz hXY
    (by rw [hh]; exact hup) (show log (Y/X) ≤ 1/(m:ℝ)*log ((b:ℝ)^m) by rw [rat,log_pow]; field_simp; rfl)
  have hfloor : ⌊((b:ℝ)^m)^(2:ℝ)⌋₊ = b^(2*m) := by rw [rpow_two,←pow_mul,Nat.mul_comm]; exact_mod_cast Nat.floor_natCast _
  rw [hfloor] at H''
  have hfloorX : ⌊X⌋₊ = R/(b^(i+1)*g) := Nat.floor_div_eq_div ..
  have hfloorY : ⌊Y⌋₊ = R/(b^i*g) := Nat.floor_div_eq_div ..
  rw [hfloorX,hfloorY] at H''
  let good (n:ℕ) := ∀ p ∈ (b^(2*m)).primesLE,¬p ∣ n
  have hd : ∀d∈moduli P R,0 < d ∧ d ≤ R := fun d hd => ⟨(moduli_spec P _ hP hd).1,(moduli_spec P _ hP hd).2.1⟩
  have qgood (d) (hd : d ∈ moduli P R) (hgd : g ∣ d) : good (d/g) := by
    intro p hp hpd
    exact (Nat.mem_primesLE.mp hp).1.not_gt ((moduli_arithmetic P _ _ hP hW hd).2 p
      (Nat.mem_primesLE.mp hp).2 (hpd.trans (Nat.div_dvd_of_dvd hgd)))
  exact (arm_window _ b R g i hb' hg good hd qgood).trans (H''.trans_eq (by ring))

end
end BinArms1
