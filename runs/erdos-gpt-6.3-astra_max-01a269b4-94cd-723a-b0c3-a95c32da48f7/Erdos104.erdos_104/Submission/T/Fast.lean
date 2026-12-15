import Submission.T.Base

noncomputable section
namespace Erdos104.T
open Erdos104 D A M W Filter Topology
variable {s : Stream} {g : Pay}

namespace FastAux
open Finset

def part (a : Pair → Pair) (v : Pair → ℝ) (n : ℕ) (p : Pair) :=
  ∑ k ∈ range n, v (a^[k] p)

lemma part_step (a : Pair → Pair) (v : Pair → ℝ) (n : ℕ) (p : Pair) :
    part a v n p - part a v n (a p) = v p - v (a^[n] p) := by
  rw [part, part, ← sum_sub_distrib]
  exact sum_range_sub' (fun k => v (a^[k] p)) n

variable (c : Clock) (v : Pair → ℝ) (n : ℕ)

def potential (p : Pair) := (∑ k ∈ range n, part c.step v k p) / n

lemma residual (hn : 0 < n) (p : Pair) :
    v p - (potential c v n p - potential c v n (c.step p)) = part c.step v n p / n := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [potential, potential, div_sub_div_same, ← sum_sub_distrib]
  simp_rw [part_step]
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, part]
  field_simp
  ring

lemma potential_bound (hn : 0 < n) {M : ℝ} (hM : 0 < M)
    (hv : ∀ p ∈ c.P, |v p| ≤ M) (p : Pair) (hp : p ∈ c.P) :
    |potential c v n p| ≤ n * M := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hk : ∀ k ∈ range n, |part c.step v k p| ≤ (n:ℝ) * M := by
    intro k hkn
    have h := (abs_sum_le_sum_abs (fun j => v (c.step^[j] p)) (range k)).trans
      (sum_le_card_nsmul _ _ M (fun j _ => hv _ (c.bij.mapsTo.iterate j hp)))
    rw [card_range, nsmul_eq_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (mem_range.mp hkn).le) hM.le)
  rw [potential, abs_div, abs_of_pos hn', div_le_iff₀ hn', mul_comm (↑n * M)]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa only [card_range, nsmul_eq_mul] using
    sum_le_card_nsmul (range n) (fun k => |part c.step v k p|) _ hk

def back := Function.invFunOn c.step (↑c.P)

lemma back_step {p : Pair} (hp : p ∈ c.P) : back c (c.step p) = p :=
  c.bij.invOn_invFunOn.1 hp

lemma back_iterate {p : Pair} (hp : p ∈ c.P) (k : ℕ) :
    (back c)^[k] (c.step^[k] p) = p := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply' c.step,
      back_step c (c.bij.mapsTo.iterate k hp), ih]

lemma adjoint (w : Pair → ℝ) :
    ∑ p ∈ c.P, part (back c) w n p * v p = ∑ p ∈ c.P, w p * part c.step v n p := by
  simp only [part, sum_mul, mul_sum]
  rw [sum_comm, sum_comm (s := c.P)]
  refine sum_congr rfl fun k _ => ?_
  have hb := c.bij.iterate k
  symm
  refine sum_nbij (c.step^[k]) (fun _ hp => hb.mapsTo hp) hb.injOn hb.surjOn ?_
  intro p hp
  rw [back_iterate c hp]

def detect (p : Pair) : ℝ := if 0 < part c.step v n p / n then 1 else 0

def probe (p : Pair) := part (back c) (detect c v n) n p / n

lemma probe_eq (hn : 0 < n) :
    c.avg (fun p => probe c v n p * v p) =
    c.avg (fun p => max (v p - (potential c v n p - potential c v n (c.step p))) 0) := by
  simp only [Clock.avg, probe, div_mul_eq_mul_div, ← sum_div, adjoint, residual c v n hn]
  rw [sum_div _ _ (n:ℝ)]
  congr 1
  refine sum_congr rfl fun p _ => ?_
  rw [← mul_div_assoc', detect]
  split
  · next h => rw [one_mul, max_eq_left h.le]
  · next h => rw [zero_mul, max_eq_right (not_lt.mp h)]

lemma detect_unit (p : Pair) : detect c v n p ∈ Set.Icc (0:ℝ) 1 := by
  unfold detect
  split <;> simp

lemma probe_unit (hn : 0 < n) (p : Pair) : probe c v n p ∈ Set.Icc (0:ℝ) 1 := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [probe, part]
  refine ⟨div_nonneg (sum_nonneg fun k _ => (detect_unit c v n _).1) hn'.le,
    (div_le_iff₀ hn').mpr ?_⟩
  simpa using sum_le_card_nsmul (range n) (fun k => detect c v n ((back c)^[k] p))
    1 (fun k _ => (detect_unit c v n _).2)

lemma probe_variation (hn : 0 < n) {B : ℝ} (hc : (c.P.card:ℝ) ≤ B*c.m) :
    (n:ℝ) * c.avg (fun p => |probe c v n (c.step p) - probe c v n p|) ≤ B := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [Clock.avg, mul_div_assoc', div_le_iff₀ c.pos, mul_sum]
  refine le_trans ?_ hc
  calc
    _ ≤ ∑ _p ∈ c.P, (1:ℝ) := by
      refine sum_le_sum fun p hp => ?_
      have h := part_step (back c) (detect c v n) n (c.step p)
      rw [back_step c hp] at h
      rw [probe, probe, div_sub_div_same, abs_div, abs_of_pos hn', mul_div_cancel₀ _ hn'.ne', h]
      have hu := detect_unit c v n (c.step p)
      have hw := detect_unit c v n ((back c)^[n] (c.step p))
      exact abs_sub_le_iff.mpr ⟨(sub_le_self _ hw.1).trans hu.2, (sub_le_self _ hu.1).trans hw.2⟩
    _ = _ := by simp

end FastAux

open FastAux

theorem cheap_of_test (h : Limited s) (hg : Bounded s g)
    (ht : ∀ f : Pay, (∀ᶠ i in s.U, ∀ p ∈ (s i).P, f i p ∈ Set.Icc (0:ℝ) 1) →
      Slow s f → ∀ ε : ℝ, 0 < ε → ∀ᶠ i in s.U, (s i).avg (fun p => f i p * g i p) ≤ ε) :
    Cheap s g := by
  classical
  obtain ⟨B,hB,hlim⟩ := h
  obtain ⟨M,hM,hbound⟩ := hg
  intro ε he
  by_contra hneg
  let P := fun i n => ε < (s i).avg (fun p => probe (s i) (g i) n p * g i p)
  -- Every fixed averaging length eventually detects the failure of cheapness.
  have hP (n : ℕ) (hn : 0 < n) : ∀ᶠ i in s.U, P i n := by
    have hbad : ¬ ∀ᶠ i in s.U, ∃ b : Pair → ℝ, (∀ p ∈ (s i).P, |b p| ≤ n * M) ∧
        (s i).avg (fun p => max (g i p - (b p - b ((s i).step p))) 0) ≤ ε :=
      fun hgood => hneg ⟨n * M, by positivity, hgood⟩
    filter_upwards [Ultrafilter.eventually_not.mpr hbad, hbound] with i hnb hi
    dsimp [P]
    rw [probe_eq _ _ _ hn]
    exact lt_of_not_ge fun hle => hnb ⟨_, potential_bound _ _ _ hn hM hi, hle⟩
  -- Keep the longest successful length up to i, hence arbitrarily large along s.U.
  let N i := Nat.findGreatest (P i) i
  have hN (n : ℕ) (hn : 0 < n) : ∀ᶠ i in s.U, n ≤ N i ∧ P i (N i) := by
    filter_upwards [hP n hn, (eventually_ge_atTop n).filter_mono s.Utop] with i hi hni
    exact ⟨Nat.le_findGreatest hni hi, Nat.findGreatest_spec hni hi⟩
  let f : Pay := fun i => probe (s i) (g i) (N i)
  have hf : ∀ᶠ i in s.U, ∀ p ∈ (s i).P, f i p ∈ Set.Icc (0:ℝ) 1 := by
    filter_upwards [hN 1 one_pos] with i hi p _
    exact probe_unit _ _ _ hi.1 p
  have hs : Slow s f := by
    refine tendsto_order.mpr ⟨?_, ?_⟩
    · intro a ha
      exact Eventually.of_forall fun i => ha.trans_le
        (div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (s i).pos.le)
    · intro δ hδ
      obtain ⟨n,hn⟩ := exists_nat_gt (B / δ)
      have hn' : 0 < n := by exact_mod_cast ((div_pos hB hδ).trans hn)
      filter_upwards [hN n hn', hlim] with i hi hc
      have hlarge : B < (N i:ℝ) * δ :=
        (div_lt_iff₀ hδ).mp (hn.trans_le (by exact_mod_cast hi.1))
      exact lt_of_mul_lt_mul_left
        ((probe_variation (s i) (g i) (N i) (hn'.trans_le hi.1) hc).trans_lt hlarge)
        (by positivity)
  obtain ⟨i,hi,hle⟩ := ((hN 1 one_pos).and (ht f hf hs ε he)).exists
  exact not_lt_of_ge hle hi.2

namespace FastAux
open Finset

lemma parts_bound (c : Clock) (g f b w : Pair → ℝ) {M L δ : ℝ} (hδ : 0 < δ)
    (hf : ∀ p ∈ c.P, 0 ≤ f p) (hb : ∀ p ∈ c.P, |f p| ≤ M)
    (hw : ∀ p ∈ c.P, 1 ≤ w p)
    (hg : ∀ p ∈ c.P, |b p| ≤ L ∧ g p ≤ b p - b (c.step p) + δ * w p) :
    c.avg (fun p => f p * g p) ≤
      L * c.avg (fun p => |f (c.step p) - f p|) + M * δ * c.avg w := by
  have aux : ∀ p ∈ c.P, f p * g p ≤ f p * b p - f (c.step p) * b (c.step p) +
      (L * |f (c.step p) - f p| + M * δ * w p) := by
    intro p hp
    have hd : (f (c.step p) - f p) * b (c.step p) ≤ L * |f (c.step p) - f p| := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, mul_comm L]
      exact mul_le_mul_of_nonneg_left (hg _ (c.bij.mapsTo hp)).1 (abs_nonneg _)
    have hc : f p * δ * w p ≤ M * δ * w p :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        ((le_abs_self _).trans (hb p hp)) hδ.le) (zero_le_one.trans (hw p hp))
    calc
      _ ≤ f p * (b p - b (c.step p) + δ * w p) :=
        mul_le_mul_of_nonneg_left (hg p hp).2 (hf p hp)
      _ = f p * b p - f (c.step p) * b (c.step p) +
          ((f (c.step p) - f p) * b (c.step p) + f p * δ * w p) := by ring
      _ ≤ _ := add_le_add le_rfl (add_le_add hd hc)
  have hshift : ∑ p ∈ c.P, f (c.step p) * b (c.step p) = ∑ p ∈ c.P, f p * b p :=
    sum_nbij c.step (fun _ hp => c.bij.mapsTo hp) c.bij.injOn c.bij.surjOn (fun _ _ => rfl)
  unfold Clock.avg
  refine (div_le_div_of_nonneg_right (sum_le_sum aux) c.pos.le).trans ?_
  rw [sum_add_distrib, sum_sub_distrib, hshift, sub_self, zero_add, sum_add_distrib,
    ← mul_sum, ← mul_sum, add_div, ← mul_div_assoc', ← mul_div_assoc']

end FastAux

theorem Capped.test {C : Pay} (h : Capped s C g) (hc : Budget s C)
    {f : Pay} (hf : ∀ᶠ i in s.U, ∀ p ∈ (s i).P, 0 ≤ f i p)
    (hb : Bounded s f) (hs : Slow s f) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ i in s.U, (s i).avg (fun p => f i p * g i p) ≤ ε := by
  obtain ⟨B,hB,hC⟩ := hc
  obtain ⟨M,hM,hbound⟩ := hb
  have hB' : 0 < B := zero_lt_one.trans_le hB
  let δ := ε / 2 / B / M
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨L,hL,hg⟩ := h δ hδ
  have hv := Tendsto.eventually_le_const (show 0 < ε / 2 / L by positivity) hs
  filter_upwards [hf, hbound, hC, hg, hv] with i hf' hb' hc' hg' hv'
  obtain ⟨b,hb⟩ := hg'
  refine (parts_bound (s i) (g i) (f i) b (C i) hδ hf' hb' hc'.2 hb).trans ?_
  calc
    _ ≤ L * (ε / 2 / L) + M * δ * B := add_le_add (mul_le_mul_of_nonneg_left hv' hL.le)
      (mul_le_mul_of_nonneg_left hc'.1 (mul_pos hM hδ).le)
    _ = ε := by
      rw [mul_div_cancel₀ _ hL.ne', show M * δ = ε / 2 / B from mul_div_cancel₀ _ hM.ne',
        div_mul_cancel₀ _ hB'.ne']
      ring

end Erdos104.T
