import Submission.Proof.PivotInput21

/-! # Price an actual common-class sieve-row discrepancy on a compact window -/

set_option autoImplicit true
set_option relaxedAutoImplicit true


set_option maxHeartbeats 1100000
noncomputable section
open Finset Filter
open scoped BigOperators Classical
namespace Erdos970.Box21

def vol (W : ℕ) : ℝ := ∏ p∈W.primesLE, (1-(p:ℝ)⁻¹)

def sifted (A : ℤ) (X W : ℕ) : Finset ℤ := (Ico A (A+X)).filter (fun x => ∀ p∈W.primesLE, ¬ (p:ℤ) ∣ x)

def delta (A : ℤ) (X W q : ℕ) : ℝ := (((sifted A X W).filter (fun x => (q:ℤ) ∣ x)).card:ℝ)-(X*vol W)/(q:ℝ)

def dy (w s : ℕ) := Nat.log 2 w/s

lemma scale {w s : ℕ} (hw : 2≤w) (hs : 0<s) :
    (2:ℝ)^(dy w s) ≤ (w:ℝ)^(1/(s:ℝ)) ∧ 2^(dy w s) ≤ w ∧ Real.log (w:ℝ) ≤ s*(1+((dy w s : ℕ):ℝ)) := by
  let h := Nat.log 2 w
  have hp : 2^h ≤ w := Nat.pow_log_le_self _ (by omega)
  have hpos : 0<(s:ℝ) := by exact_mod_cast hs
  have hd : 2^(dy w s*s) ≤ w := (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self _ _)).trans hp
  refine ⟨?_,(Nat.pow_le_pow_right (by decide) (Nat.div_le_self _ _)).trans hp,?_⟩
  · rw [one_div,Real.le_rpow_inv_iff_of_pos (by positivity) (Nat.cast_nonneg _) hpos,Real.rpow_natCast,←pow_mul]
    exact_mod_cast hd
  · have hu : (w:ℝ) ≤ 2^(h+1) := by exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1<2) w).le
    have hw0 : 0<(w:ℝ) := by positivity
    have hl := Real.log_le_log hw0 hu
    have h₂ : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : 0<(2:ℝ))]
    rw [Real.log_pow] at hl
    have hs' : h+1 ≤ s*(1+dy w s) := by rw [add_comm 1,dy]; exact Nat.lt_mul_div_succ h hs
    apply (hl.trans _).trans (by exact_mod_cast hs' : ((h+1:ℕ):ℝ) ≤ (s:ℝ)*(1+dy w s))
    exact mul_le_of_le_one_right (by positivity) h₂

lemma avoids_lcm {d e} {S : Finset ℕ} (hq : ∀ p∈S, Nat.Prime p) (hd : avoids S d) (he : avoids S e) : avoids S (d.lcm e) := by
  intro p hp hv; obtain hor | hor := (hq _ hp).dvd_mul.mp (hv.trans (Nat.lcm_dvd_mul d e))
  · exact hd _ hp hor
  · exact he _ hp hor

/-- The finite common-class amplitude needed from an elementary upper
sieve. Actual `TinyRows19` supplies this from the interval; the bound here
is only requested for moduli coprime to the sieve. -/
def DyadicCap (K : ℝ) : Prop := ∀ (k W X q : ℕ) (A : ℤ), 0<q → avoids W.primesLE q →
    (2:ℝ)^k ≤ (X:ℝ)/q → 2^k ≤ W → |delta A X W q| ≤ K*((X:ℝ)/q)/(1+(k:ℝ))

/-- Applied at dyadic height `log₂(w)/s`, not necessarily the dyadic
height of the whole cofactor `X/q`. This is uniform even when `X/q` is
a much larger fixed power of `w` than the sieve cutoff `W`. -/
lemma compact_amplitude (K : ℝ) (hK : 0≤K) (hcap : DyadicCap K) {c : ℝ} (hc : 0<c) {w W : ℕ} (hw : 2≤w)
    (hW : w ≤ W) (hcw : c ≤ Real.log (w:ℝ)*vol w) (s : ℕ) (hs : 0<s) (X q : ℕ) (A : ℤ) (hq : 0<q)
    (hav : avoids W.primesLE q) (hn : (w:ℝ)^(1/(s:ℝ)) ≤ X/q) :
    |delta A X W q| ≤ (K*s/c) * (X*vol w)/(q:ℝ) := by
  obtain ⟨hk,hk',hlog⟩ := scale hw hs
  have hc' : 0<vol w := pos_of_mul_pos_right (hc.trans_le hcw) (Real.log_natCast_nonneg w)
  have hc'' : c ≤ (s:ℝ)*(1+dy w s)*vol w := hcw.trans (mul_le_mul_of_nonneg_right hlog hc'.le)
  have hq' : 0<(q:ℝ) := by exact_mod_cast hq
  have hden : 0<(1:ℝ)+dy w s := by positivity
  apply (hcap _ _ _ _ _ hq hav (hk.trans hn) (hk'.trans hW)).trans
  apply (div_le_iff₀ hden).mpr
  calc
    _ = K*(X:ℝ)*c/(c*q) := by field_simp
    _ ≤ K*(X:ℝ)*(s*(1+dy w s)*vol w)/(c*q) := by gcongr
    _ = _ := by ring

def LowerVolume : Prop := ∃ c> (0:ℝ), ∀ᶠ w:ℕ in atTop, c≤Real.log (w:ℝ)*vol w

theorem true_amplitude {K : ℝ} (hK : 0≤K) (hcap : DyadicCap K) (hvol : LowerVolume) (s : ℕ) (hs : 0<s) :
    ∃ C > (0:ℝ), ∀ᶠ w:ℕ in atTop, ∀ W≥w, ∀ (X q : ℕ) (A : ℤ), 0<q → avoids W.primesLE q →
      (w:ℝ)^(1/(s:ℝ)) ≤ X/q → |delta A X W q| ≤ C*(X*vol w)/(q:ℝ) := by
  obtain ⟨c,hc,he⟩ := hvol
  refine ⟨K*s/c+1,by positivity,?_⟩
  filter_upwards [he,eventually_ge_atTop 2] with w hw hw2 W hW X q A hq hv hn
  refine (compact_amplitude K hK hcap hc hw2 hW hw s hs X q A hq hv hn).trans ?_
  have hh : 0<vol w := pos_of_mul_pos_right (hc.trans_le hw) (Real.log_natCast_nonneg _)
  gcongr; linarith

end Erdos970.Box21
