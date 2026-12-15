import Submission.LevelEdges
import Submission.Moments

/-!
# A two-scale estimate for the second collision moment

The short gap is at most `B` for `B^41 ≤ p ≤ (2*B)^41`. The left and right
extension windows have length `B^11` for strict mates and `B^13` for tied
mates. Applied to the labels of multiplicity at least `2^100 * B^20`, this
gives an upper bound for their mass. At multiplicities beyond `B^21` the
short-return estimate suffices.
-/
namespace Erdos478
open Finset
variable {p B : ℕ} {S A : Finset ℕ}

namespace EdgePair

private lemma fail {T C Z R : ℕ} (ht : 0 < T)
    (hc : T^2 ≤ C*(T*Z + R)) (h₁ : 4*C*Z ≤ T) (h₂ : 4*C*R ≤ T^2) : False := by
  nlinarith only [hc,Nat.mul_le_mul_right T h₁,h₂,Nat.pow_pos (n := 2) ht]

private lemma fail_strict {T C : ℕ} (hb : 0 < B) (hC : C ≤ 2^41*B^61)
    (ht : 2^50*B^61 ≤ T) (hc : T^2 ≤ C*(T*cost B 0 + 5*(B^11)^5*err B 0)) : False := by
  simp only [cost,err,ite_true] at hc
  refine fail (lt_of_lt_of_le (by positivity) ht) hc ?_ ?_
  · omega
  calc
    _ ≤ 4*(2^41*B^61)*(5*(B^11)^5*B^6) := by gcongr
    _ ≤ (2^50*B^61)^2 := by ring_nf;gcongr;decide
    _ ≤ _ := Nat.pow_le_pow_left ht _

private lemma fail_tied {T C r : ℕ} (hb : 0 < B) (hr : r ≠ 0) (hC : C ≤ 2^41*B^61)
    (ht : 2^50*B^64 ≤ T) (hc : T^2 ≤ C*(T*cost B r + 5*(B^13)^5*err B r)) : False := by
  simp only [cost,err,if_neg hr] at hc
  refine fail (lt_of_lt_of_le (by positivity) ht) hc ?_ ?_
  · calc
      _ ≤ 4*(2^41*B^61)*B^2 := by gcongr
      _ ≤ 2^50*B^64 := by ring_nf;gcongr <;> decide
      _ ≤ _ := ht
  calc
    _ ≤ 4*(2^41*B^61)*(5*(B^13)^5*B^2) := by gcongr
    _ ≤ (2^50*B^64)^2 := by ring_nf;gcongr;decide
    _ ≤ _ := Nat.pow_le_pow_left ht _

/-- A sparse set of labels cannot capture many positions. -/
theorem sparse41 (hb : 2 ≤ B) (hp : p.Prime) (hl : B^41 ≤ p) (hu : p ≤ 2^41 * B^41)
    (hS : ∀ u ∈ S, u < p) (hA : ∀ u ∈ S, value p u ∈ A) (ha : #A ≤ B^20) :
    #S < 2^100 * B^40 := by
  have hB : 0 < B := by omega
  have hp' : B < p := (show B < B^41 by simpa using Nat.pow_lt_pow_right hb (show 1 < 41 by decide)).trans_le hl
  by_contra! hs
  let T := core S (4*B^2) (B^11) (B^10)
  let U := core T (4*B^2) (B^13) (B^12)
  have hT (u) (h : u ∈ T) := hS u (mem_core.mp h).1
  have hU (u) (h : u ∈ U) := hT u (mem_core.mp h).1
  have h₁ : #S ≤ #T + 2^44 * B^40 := core_size hb hu hS (by decide) (by decide)
  have h₂ : #T ≤ #U + 2^44 * B^40 := core_size hb hu hT (by decide) (by decide)
  have h₃ : 0 < B^40 := by positivity
  obtain ⟨E,hE,he⟩ := rich_edges hb hu hU (by omega)
  have hE' (e) (h : e ∈ E) := (he e h).2.2
  have ha' (u) (h : u ∈ T) := hA u (mem_core.mp h).1
  have ha'' (u) (h : u ∈ U) := ha' u (mem_core.mp h).1
  have hF (e) (h : e ∈ E) : ends p e ∈ A ×ˢ A :=
    mem_product.mpr ⟨ha'' _ (he _ h).1,ha'' _ (he _ h).2.1⟩
  have h₄ : #A*#A + 2*B*(2^50*B^39) ≤ #E := calc
    _ ≤ B^20*B^20 + 2*B*(2^50*B^39) := by gcongr
    _ ≤ 2^52*B^40 := by ring_nf;gcongr;decide
    _ ≤ _ := hE
  obtain ⟨r,hr,V,hV,hM⟩ := select hE' hF h₄ (by positivity) hB
  have hC : p*#A ≤ 2^41*B^61 := (Nat.mul_le_mul hu ha).trans (by ring_nf;exact le_rfl)
  have hpow (n : ℕ) (hn : n ≤ 41) : B^n ≤ p := (Nat.pow_le_pow_right hB hn).trans hl
  by_cases h : r = 0
  · subst r
    have ht : 2^50*B^61 ≤ #V*(B^11*B^10) := calc
      _ = B*(2^50*B^39)*(B^11*B^10) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by simpa using hV)
    apply fail_strict hB hC ht
    refine sparse_bound hp hS hA (fun e h => ⟨(mem_core.mp (he e h).1).1,hE' e h⟩)
      hM (by omega) (Nat.le_pow (by decide)) hp' ?_ ?_
    · convert hpow 26 (by decide) using 1;ring
    · convert hpow 22 (by decide) using 1;ring
  · have ht : 2^50*B^64 ≤ #V*(B^13*B^12) := calc
      _ = 2^50*B^39*(B^13*B^12) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by simpa [h] using hV)
    apply fail_tied hB h hC ht
    refine sparse_bound hp hT ha' (fun e h => ⟨(he e h).1,hE' e h⟩)
      hM hr (Nat.le_pow (by decide)) hp' ?_ ?_
    · convert hpow 30 (by decide) using 1;ring
    · convert hpow 26 (by decide) using 1;ring

end EdgePair

theorem pair_bound41 (hb : 2 ≤ B) (hp : p.Prime) (hl : B^41 ≤ p) (hu : p ≤ 2^41 * B^41) :
    pairEnergy p ≤ 2^102*p*B^20 := by
  have hB : 0 < B := by omega
  let t := 2^100 * B^20
  have h₁ (A : Finset ℕ) (ha : #A ≤ B^20) : ∑ b ∈ A, hits p b < 2^100 * B^40 := by
    rw [sum_hits]
    exact EdgePair.sparse41 hb hp hl hu (fun _ h => (mem_Ico.mp (mem_filter.mp h).1).2)
      (fun _ h => (mem_filter.mp h).2) ha
  have h₂ : #(large p t) ≤ B^20 := by
    by_contra! h
    obtain ⟨A,ha,hc⟩ := exists_subset_card_eq h.le
    apply (h₁ A hc.le).not_ge
    calc
      _ = #(A)*t := by rw [hc];unfold t;ring
      _ = ∑ _b ∈ A, t := by simp
      _ ≤ _ := sum_le_sum fun i hi => (mem_filter.mp (ha hi)).2
  have h₃ : mass p t ≤ 2^100 * B^40 := (h₁ _ h₂).le
  have h₄ : pairTail p (B^21) ≤ 200*2^41*p*B^20 := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := 21) hB)
    calc
      _ ≤ 200*p^2 := pairTail_bound hp (hb.trans (Nat.le_pow (by decide)))
      _ = 200*p*p := by ring
      _ ≤ 200*p*(2^41*B^41) := Nat.mul_le_mul_left _ hu
      _ = _ := by ring
  calc
    _ ≤ t*p+B^21*mass p t+pairTail p (B^21) := energy_split p _ _
    _ ≤ t*p+B^21*(2^100*B^40)+200*2^41*p*B^20 := by gcongr
    _ = t*p+t*B^41+200*2^41*p*B^20 := by unfold t;ring
    _ ≤ t*p+t*p+200*2^41*p*B^20 := by gcongr
    _ ≤ _ := by unfold t;ring_nf;gcongr;decide

/-- The pair count (including the diagonal) is `O(p^(61/41))`. -/
theorem second_moment_power (hp : p.Prime) (hp' : 2^41 ≤ p) :
    pairEnergy p ^ 41 ≤ (2^102)^41 * p^61 := by
  let P := fun t : ℕ => t^41 ≤ p
  let B := Nat.findGreatest P p
  have hb : 2 ≤ B := Nat.le_findGreatest (P := P) hp.two_le hp'
  have hl : B^41 ≤ p := Nat.findGreatest_spec (P := P) hp.two_le hp'
  have h : p < (B+1)^41 := by
    by_contra! he
    have h' : B+1 ≤ p := (Nat.le_pow (by decide : 0 < 41)).trans he
    exact Nat.findGreatest_is_greatest (P := P) (Nat.lt_succ_self B) h' he
  have hu : p ≤ 2^41*B^41 := by
    rw [←mul_pow]
    exact h.le.trans (Nat.pow_le_pow_left (by omega) _)
  calc
    _ ≤ (2^102*p*B^20)^41 := Nat.pow_le_pow_left (pair_bound41 hb hp hl hu) _
    _ = (2^102)^41*p^41*(B^41)^20 := by rw [mul_pow,mul_pow,←pow_mul B,←pow_mul B,Nat.mul_comm 20]
    _ ≤ (2^102)^41*p^41*p^20 := by gcongr
    _ = _ := by rw [mul_assoc,←pow_add]

end Erdos478
