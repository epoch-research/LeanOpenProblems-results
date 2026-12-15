import Submission.CubicRows
import Submission.Labels
import Mathlib.NumberTheory.FLT.Three

/-! Cubic products for four terms. -/

namespace Erdos672
namespace Cubic

variable {a b c e d n i j k u v w x q : ℕ}

private theorem bound (hn : 0 < n) (hc : n.Coprime d)
    (he : apProd n d 4 = q^3) (hi : i < 4) : label 3 (n+i*d) ∣ 36 := by
  rw [← Nat.factorization_le_iff_dvd (label_pos _ _).ne' (by decide : 36 ≠ 0)]
  intro p
  by_cases hp : p.Prime
  · by_cases h : p ∣ label 3 (n+i*d)
    · have hl := label_ap_bound hn hc he hi hp h
      have ht : p^2 ∣ 36 := by
        have : p = 2 ∨ p = 3 := by have := hp.two_le; omega
        rcases this with rfl|rfl <;> decide
      have hm := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hp.ne_zero) (by decide)).mpr ht p
      rw [hp.factorization_pow, Finsupp.single_eq_same] at hm
      rw [label_val]; omega
    · rw [Nat.factorization_eq_zero_of_not_dvd h]; exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]; exact Nat.zero_le _

private def choices (t : ℕ) := (List.range (t+1)).filter fun i => t % i == 0

private theorem mem_choices (hn : 0 < n) (ha : a ∣ n) : a ∈ choices n := by
  exact List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd hn ha)),
    beq_iff_eq.mpr (Nat.dvd_iff_mod_eq_zero.mp ha)⟩

private def localTest (M a b c e : ℕ) : Bool :=
  let L := List.range M
  let good := fun u v => L.any (fun x => u * x^3 % M == v % M)
  L.any fun n => L.any fun d =>
    (n.gcd (d.gcd M) == 1) && good a n && good b (n+d) && good c (n+2*d) && good e (n+3*d)

private theorem mod_ok {M : ℕ} (hm : 0 < M) (hc : n.Coprime d)
    (h0 : n = a * u^3) (h1 : n+d = b * v^3)
    (h2 : n+2*d = c * w^3) (h3 : n+3*d = e * x^3) : localTest M a b c e := by
  have mem (t : ℕ) : t%M ∈ List.range M := List.mem_range.mpr (Nat.mod_lt _ hm)
  have hd : (n%M).gcd ((d%M).gcd M) = 1 := by
    apply Nat.eq_one_of_dvd_one
    let r := (n%M).gcd ((d%M).gcd M)
    have hr : r ∣ (d%M).gcd M := Nat.gcd_dvd_right ..
    have hM := hr.trans (Nat.gcd_dvd_right ..)
    have hnr : r ∣ n := (Nat.dvd_mod_iff hM).mp (Nat.gcd_dvd_left ..)
    have hdr : r ∣ d := (Nat.dvd_mod_iff hM).mp (hr.trans (Nat.gcd_dvd_left ..))
    exact hc.gcd_eq_one ▸ Nat.dvd_gcd hnr hdr
  refine List.any_eq_true.mpr ⟨n%M,mem _,List.any_eq_true.mpr ⟨d%M,mem _,?_⟩⟩
  simp only [Bool.and_eq_true, beq_iff_eq]
  have hz (i a t : ℕ) (h : n+i*d = a*t^3) :
      (List.range M).any fun z => a*z^3%M == (n%M+i*(d%M))%M := by
    apply List.any_eq_true.mpr
    refine ⟨t%M,mem _,beq_iff_eq.mpr ?_⟩
    change a*(t%M)^3 ≡ n%M+i*(d%M) [MOD M]
    apply (((Nat.mod_modEq _ _).pow 3).mul_left a).trans
    rw [← h]
    exact ((Nat.mod_modEq n M).add ((Nat.mod_modEq d M).mul_left i)).symm
  exact ⟨⟨⟨⟨hd, by simpa using hz 0 a u (by simpa using h0)⟩,
    by simpa using hz 1 b v (by simpa using h1)⟩,hz 2 c w h2⟩,hz 3 e x h3⟩

private def pattern (a b c e : ℕ) : Bool :=
  (a == 1 && b == 1 && c == 1 && e == 1) ||
  (a == 1 && b == 4 && c == 1 && e == 2) ||
  (a == 3 && b == 2 && c == 1 && e == 36) ||
  (a == 9 && b == 4 && c == 1 && e == 6)

private def allTest : Bool :=
  let D := choices 36
  let C := (choices 216).map (· ^ 3)
  D.all fun a => D.all fun b => D.all fun c => D.all fun e =>
    !(C.contains (a*b*c*e) && localTest 2 a b c e && localTest 9 a b c e) ||
    (pattern a b c e || pattern e c b a)

private theorem cases_ok (ha : a ∣ 36) (hb : b ∣ 36) (hc : c ∣ 36) (he : e ∣ 36)
    (hu : a*b*c*e = q^3) (ht : localTest 2 a b c e) (ht' : localTest 9 a b c e)
    (hs : allTest) : pattern a b c e || pattern e c b a := by
  have hd : q ∣ 216 := by
    apply (Nat.pow_dvd_pow_iff (by decide : 3 ≠ 0)).mp
    rw [← hu]
    exact (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul ha hb) hc) he).trans (by decide)
  have hw : ((choices 216).map (· ^ 3)).contains (a*b*c*e) := by
    exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨q,mem_choices (by decide) hd,hu.symm⟩)
  have h1 := List.all_eq_true.mp hs a (mem_choices (by decide) ha)
  have h2 := List.all_eq_true.mp h1 b (mem_choices (by decide) hb)
  have h3 := List.all_eq_true.mp h2 c (mem_choices (by decide) hc)
  have h4 := List.all_eq_true.mp h3 e (mem_choices (by decide) he)
  rw [hw,ht,ht'] at h4
  exact h4

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
private theorem local_check : allTest := by decide +kernel

private theorem reject (hp : pattern i j k n) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (he : 0 < e)
    (h : Row ((i:ℤ)*a^3) ((j:ℤ)*b^3) ((k:ℤ)*c^3) ((n:ℤ)*e^3)) : False := by
  simp only [pattern, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hp
  rcases hp with ((⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩ | ⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩) |
      ⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩) | ⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩ <;> norm_num at h
  · exact pure h (by positivity) (by positivity) (by positivity) (by positivity)
  · apply fermatLastTheoremThree a c (2*b) ha.ne' hc.ne' (by positivity)
    have ht : (a:ℤ)^3+c^3 = (2*b)^3 := by linarith [h.rel]
    exact_mod_cast ht
  · exact threes h (by positivity)
  · exact mixed h (by positivity) (by positivity) (by positivity) (by positivity)

private theorem split (hn : 0 < n) (hc : n.Coprime d) (he : apProd n d 4 = q^3) :
    ∃ i j k l a b c e : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < e ∧
      n = i*a^3 ∧ n+d = j*b^3 ∧ n+2*d = k*c^3 ∧ n+3*d = l*e^3 ∧
      (pattern i j k l || pattern l k j i) := by
  have h (r : ℕ) (hr : r < 4) : ∃ t a, t ∣ 36 ∧ 0 < a ∧ n+r*d = t*a^3 := by
    obtain ⟨a,ha⟩ := label_spec 3 (Nat.add_pos_left hn (r*d))
    refine ⟨_,a,bound hn hc he hr,?_,ha⟩
    by_contra! ht
    rw [show a=0 by omega] at ha
    simp at ha; omega
  obtain ⟨i,a,hi,ha,h0⟩ := h 0 (by decide)
  obtain ⟨j,b,hj,hb,h1⟩ := h 1 (by decide)
  obtain ⟨k,c,hk,hc',h2⟩ := h 2 (by decide)
  obtain ⟨l,e,hl,he',h3⟩ := h 3 (by decide)
  simp only [zero_mul,add_zero] at h0
  simp only [one_mul] at h1
  have heq : i*j*k*l * (a*b*c*e)^3 = q^3 := by
    calc
      _ = i*a^3*(j*b^3)*(k*c^3)*(l*e^3) := by ring
      _ = _ := by rw [← h0, ← h1, ← h2, ← h3, ← apProd_four, he]
  obtain ⟨t,ht⟩ := cancel_power (by decide : 0 < 3) (by positivity) heq
  exact ⟨i,j,k,l,a,b,c,e,ha,hb,hc',he',h0,h1,h2,h3,cases_ok hi hj hk hl ht
    (mod_ok (by decide) hc h0 h1 h2 h3) (mod_ok (by decide) hc h0 h1 h2 h3) local_check⟩

end Cubic

open _root_.Erdos672.Cubic in
theorem four_cube : PrimeObstruction 4 3 := by
  intro n d hn hd hc q he
  obtain ⟨i,j,k,l,a,b,c,e,ha,hb,hc',he',h0,h1,h2,h3,hp⟩ := Cubic.split hn hc he
  have hrow : Row n (↑(n+d:ℕ)) (↑(n+2*d:ℕ)) (↑(n+3*d:ℕ)) := by
    refine ⟨by omega, by omega, by omega, by omega, by omega, Nat.isCoprime_iff_coprime.mpr ?_⟩
    exact (Nat.coprime_self_add_right).mpr hc
  conv at hrow => arg 1; rw [h0]
  rw [h1, h2, h3] at hrow
  push_cast at hrow
  rcases Bool.or_eq_true_iff.mp hp with hp | hp
  · exact Cubic.reject hp ha hb hc' he' hrow
  · exact Cubic.reject hp he' hc' hb ha hrow.rev

end Erdos672
