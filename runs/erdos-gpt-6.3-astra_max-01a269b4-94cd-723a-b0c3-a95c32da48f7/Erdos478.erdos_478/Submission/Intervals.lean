import Submission.ChooseEdge

/-!
# A 9/17 lower bound in any interval

With one shorter mate per edge we keep all short gaps in the projection. When
many mates have equal gaps we can afford to fix a common gap and increase
both extension lengths. Constants below are chosen for the convenience of
using only natural number inequalities.
-/
namespace Erdos478
open Finset

namespace EdgePair
variable {B s p : ℕ} {A : Finset ℕ}

private lemma clash {T C Z R : ℕ} (ht : 0 < T)
    (hc : T^2 ≤ C * (T*Z + R)) (h₁ : 4*C*Z ≤ T) (h₂ : 4*C*R ≤ T^2) : False := by
  nlinarith only [hc, Nat.mul_le_mul_right T h₁, h₂, Nat.pow_pos (n := 2) ht]

private lemma bound_strict (hb : 2 ≤ B) {V m : ℕ} (hv : B*(8192*B^17) ≤ V) (hm : m ≤ B^9)
    (hc : (V*(8*B^4*(4*B^4)))^2 ≤ 65536*B^17*m*
      (V*(8*B^4*(4*B^4))*cost B 0 + 5*(8*B^4)^5*err B 0)) : False := by
  have ht : 262144*B^26 ≤ V*(8*B^4*(4*B^4)) := by
    exact (show 262144*B^26 = B*(8192*B^17)*(8*B^4*(4*B^4)) by ring).le.trans
      (Nat.mul_le_mul_right _ hv)
  simp only [cost,err,ite_true] at hc
  refine clash (lt_of_lt_of_le (by positivity) ht) hc ?_ ?_
  · calc
      _ ≤ 4*(65536*B^17*B^9)*1 := by gcongr
      _ = 262144*B^26 := by ring
      _ ≤ _ := ht
  · calc
      _ ≤ 4*(65536*B^17*B^9)*(5*(8*B^4)^5*B^6) := by gcongr
      _ = 42949672960 * B^52 := by ring
      _ ≤ 68719476736 * B^52 := by gcongr;decide
      _ = (262144*B^26)^2 := by ring
      _ ≤ _ := Nat.pow_le_pow_left ht _

private lemma bound_tied (hb : 2 ≤ B) {V m r : ℕ} (hr : r ≠ 0) (hv : 8192*B^17 ≤ V) (hm : m ≤ B^9)
    (hc : (V*(8*B^6*(4*B^6)))^2 ≤ 65536*B^17*m*
      (V*(8*B^6*(4*B^6))*cost B r + 5*(8*B^6)^5*err B r)) : False := by
  have ht : 262144*B^29 ≤ V*(8*B^6*(4*B^6)) := by
    exact (show 262144*B^29 = 8192*B^17*(8*B^6*(4*B^6)) by ring).le.trans
      (Nat.mul_le_mul_right _ hv)
  simp only [cost,err,if_neg hr] at hc
  refine clash (lt_of_lt_of_le (by positivity) ht) hc ?_ ?_
  · calc
      _ ≤ 4*(65536*B^17*B^9)*B^2 := by gcongr
      _ = 262144 * B^28 := by ring
      _ ≤ 262144 * B^29 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide))
      _ ≤ _ := ht
  · calc
      _ ≤ 4*(65536*B^17*B^9)*(5*(8*B^6)^5*B^2) := by gcongr
      _ = 42949672960 * B^58 := by ring
      _ ≤ 68719476736 * B^58 := by gcongr;decide
      _ = (262144*B^29)^2 := by ring
      _ ≤ _ := Nat.pow_le_pow_left ht _

/-- An interval contained in `[0,p)` whose labels are in `A` bounds `#A` below. -/
theorem interval (hp : p.Prime) (hb : 2 ≤ B) (hw : s+65536*B^17 ≤ p)
    (ha : ∀ n ∈ Ico s (s+65536*B^17), value p n ∈ A) : B^9 < #A := by
  by_contra! hm
  let R := 16384*B^17
  let E := Ico (s+R) (s+3*R) ×ˢ Ico 1 (B+1)
  have hB : 1 < B := hb
  have h₁ : B ≤ B^4 := Nat.le_self_pow (by decide) _
  have h₂ : B^4 ≤ B^6 := Nat.pow_le_pow_right (by omega) (by decide)
  have h₃ : B^6 ≤ B^17 := Nat.pow_le_pow_right (by omega) (by decide)
  have h₄ : B^2 < B^4 := Nat.pow_lt_pow_right hB (by decide)
  have hE (e : Edge) (h : e ∈ E) := (mem_product.mp h).2
  have hN {N : ℕ} (h : N ≤ 8*B^6) (e : Edge) (he : e ∈ E) :
      (s+N ≤ e.1 ∧ e.1+N ≤ s+65536*B^17) ∧ e.2 ∈ Ico 1 (B+1) := by
    have hu := mem_Ico.mp (mem_product.mp he).1
    dsimp [R] at hu
    exact ⟨by omega,hE e he⟩
  have hA (e : Edge) (he : e ∈ E) : ends p e ∈ A ×ˢ A := by
    have hh := hN le_rfl e he
    have hg := mem_Ico.mp hh.2
    exact mem_product.mpr ⟨ha _ (mem_Ico.mpr (by omega)),ha _ (mem_Ico.mpr (by omega))⟩
  have hl : #A*#A + 2*B*(8192*B^17) ≤ #E := by
    have hc : #E = (2*R)*B := by
      rw [card_product,Nat.card_Ico,Nat.card_Ico]
      congr 1; omega
    rw [hc]
    calc
      _ ≤ B^9*B^9 + 2*B*(8192*B^17) := by gcongr
      _ = 16385*B^18 := by ring
      _ ≤ 32768*B^18 := by gcongr;decide
      _ = _ := by unfold R;ring
  obtain ⟨r, hr, V, hV, hM⟩ := select hE hA hl (by positivity) (by omega)
  have hpow (n : ℕ) (hn : n ≤ 17) : 64*B^n ≤ p := by
    have := Nat.pow_le_pow_right (by omega : 0 < B) hn
    omega
  by_cases hr' : r = 0
  · subst r
    exact bound_strict hb (by simpa using hV : B*(8192*B^17) ≤ #V) hm
      (bound hp hw ha (hN (by omega : 8*B^4 ≤ 8*B^6)) hM (by omega) (by omega) (by omega) (by omega)
        (by omega) (by convert hpow 12 (by decide) using 1;ring)
        (by convert hpow 8 (by decide) using 1;ring))
  · exact bound_tied hb hr' (by simpa [hr'] using hV : 8192*B^17 ≤ #V) hm
      (bound hp hw ha (hN le_rfl) hM hr (by omega) (by omega) (by omega)
        (by omega) (by convert hpow 16 (by decide) using 1;ring)
        (by convert hpow 12 (by decide) using 1;ring))

end EdgePair

/-- In particular the 9/17 bound holds with a constant independent of the interval
and prime. The cut-off is just to ensure a scale of at least two. -/
theorem interval_power {s n p : ℕ} (hp : p.Prime) (hs : s+n ≤ p) (hn : 2^33 ≤ n) :
    n^9 < (2^33)^9 * (#((Ico s (s+n)).image (value p)))^17 := by
  let P := fun t : ℕ => 65536*t^17 ≤ n
  have h₂ : 2 ≤ n := le_trans (by decide) hn
  have hs₂ : P 2 := le_trans (by decide) hn
  let B := Nat.findGreatest P n
  have hb : 2 ≤ B := Nat.le_findGreatest (P := P) h₂ hs₂
  have hl : 65536*B^17 ≤ n := Nat.findGreatest_spec (P := P) h₂ hs₂
  have hu : n < 65536*(B+1)^17 := by
    by_contra! he
    have h' : B+1 ≤ n := (Nat.le_pow (by decide : 0 < 17)).trans (by omega)
    exact Nat.findGreatest_is_greatest (P := P) (Nat.lt_succ_self B) h' he
  have hA : B^9 < #((Ico s (s+n)).image (value p)) := by
    refine EdgePair.interval hp hb (by omega : s + 65536*B^17 ≤ p) ?_
    exact fun t ht => mem_image_of_mem _ (mem_Ico.mpr (by obtain ⟨_,_⟩ := mem_Ico.mp ht;omega))
  have h₀ : n ≤ 2^33 * B^17 := calc
    _ ≤ 65536*(B+1)^17 := hu.le
    _ ≤ 65536*(2*B)^17 := by gcongr; omega
    _ = _ := by rw [mul_pow];ring
  calc
    _ ≤ (2^33 * B^17)^9 := Nat.pow_le_pow_left h₀ _
    _ = (2^33)^9 * (B^9)^17 := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hA (by decide)) (by positivity)

/-- Uniform lower bound for the factorial set in the problem. -/
theorem factorial_power {p : ℕ} (hp : p.Prime) (hn : 2^33 ≤ p-1) :
    (p-1)^9 < (2^33)^9 * (#((Ico 1 p).image (fun k => Nat.factorial k % p)))^17 := by
  have ht : 1+(p-1) = p := by have := hp.one_lt; omega
  have h := interval_power hp ht.le hn
  rw [ht] at h
  exact h

end Erdos478
