import Submission.Proof.RoughMark10
import Submission.Proof.RoughPrime10

/-!
# Local harmonic mass of rough squarefree cofactors

In units `log W`, the nontrivial part of the weighted product measure of prime
subsets above `W` has upper density at most 1 on compact intervals.  This
argument only needs the elementary Chebyshev/von Mangoldt band estimate, not
a prime number theorem or convergence to a Buchstab density.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.Rough10
open Finset Filter

variable {α : Type*} [DecidableEq α]

/-- The unit is the only subset within the first unit of cost, including at its
upper endpoint. The statement is an upper bound to allow negative cutoffs. -/
theorem cum_le_one {P : Finset α} {c g : α → ℝ} {b : ℝ} (hb : b ≤ 1)
    (hc : ∀ p ∈ P, 1 < c p) : cum P c g b ≤ 1 := by
  classical
  have hsub : (P.powerset.filter (fun s ↦ price c s ≤ b)) ⊆ {∅} := by
    intro s hs
    obtain ⟨hsP, hcst⟩ := mem_filter.mp hs
    rw [mem_powerset] at hsP
    by_contra h
    have hsne : s.Nonempty := nonempty_iff_ne_empty.mpr (by simpa using h)
    obtain ⟨p,hp⟩ := hsne
    have hsum : c p ≤ price c s := single_le_sum (f:=c) (fun q hq ↦ by linarith [hc q (hsP hq)]) hp
    linarith [hc p (hsP hp)]
  calc
    _ ≤ ∑ s ∈ ({∅} : Finset (Finset α)), weight g s :=
      sum_le_sum_of_subset_of_nonneg hsub fun s hs _ ↦ by simp_all [weight]
    _ = _ := by simp [weight]

omit [DecidableEq α] in
/-- Splitting a cumulative cutoff at an intermediate real endpoint. -/
theorem cum_split {P : Finset α} {c g : α → ℝ} {a b : ℝ} (hab : a ≤ b) :
    cum P c g b = cum P c g a + band P c g a b := by
  classical
  simp only [cum,band,sum_filter,←sum_add_distrib]
  refine sum_congr rfl fun s _ ↦ ?_
  split_ifs <;> grind

/-- One cost band of width at most 1. Here `K ε` is the cumulative cofactor
error previously established for the lower endpoint `b-1`. -/
private theorem close_band {P : Finset α} {c g : α → ℝ} {a b ε K : ℝ}
    (hc : ∀ p ∈ P, 1 < c p) (hg : ∀ p ∈ P, 0 ≤ g p)
    (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ a+1) (hK : 0 ≤ K) (he : 0 ≤ ε) (he' : ε ≤ 1)
    (hm : ∀ x y : ℝ, 1 ≤ x → x ≤ y →
      (∑ p ∈ P with x < c p ∧ c p ≤ y, g p * c p) ≤ y - x + ε)
    (hprev : cum P c g (b-1) ≤ a + K*ε) :
    band P c g a b ≤ b-a + (1+2*K)*ε := by
  have hgap : 0 ≤ b-a+ε := by linarith
  have ha' : 0 < a := by linarith
  apply le_of_mul_le_mul_left (a:=a) _ ha'
  calc
    a * band P c g a b ≤ (b-a+ε)*cum P c g (b-1) := mark_bound P c g a b ε hc hg ha hab he hm
    _ ≤ (b-a+ε)*(a+K*ε) := mul_le_mul_of_nonneg_left hprev hgap
    _ = a*(b-a+ε) + (b-a+ε)*(K*ε) := by ring
    _ ≤ a*(b-a+ε) + 2*(K*ε) := by gcongr; linarith
    _ ≤ a*(b-a+ε) + a*(2*(K*ε)) := by
      exact add_le_add_right (le_mul_of_one_le_left (by positivity) ha) _
    _ = a*(b-a+(1+2*K)*ε) := by ring

/-- At bounded normalized cost the cumulative measure is at most 1 plus the
length of `[1,b]`, with an explicit local-error multiplier depending just on
the largest cutoff, not on how an interval is subdivided. -/
theorem cum_bound {P : Finset α} {c g : α → ℝ} {ε : ℝ}
    (hc : ∀ p ∈ P, 1 < c p) (hg : ∀ p ∈ P, 0 ≤ g p) (he : 0 ≤ ε) (he' : ε ≤ 1)
    (hm : ∀ x y : ℝ, 1 ≤ x → x ≤ y →
      (∑ p ∈ P with x < c p ∧ c p ≤ y, g p * c p) ≤ y - x + ε) :
    ∀ N : ℕ, ∀ b : ℝ, b ≤ N + 1 → cum P c g b ≤ max 1 b + 4^N*ε := by
  intro N; induction N with
  | zero =>
    intro b hb
    have hb' : b ≤ 1 := by simpa using hb
    have hc' := cum_le_one (g:=g) hb' hc
    rw [max_eq_left hb',pow_zero]
    linarith
  | succ N IH =>
    intro b hb
    have hbn : b - 1 ≤ N + 1 := by push_cast at hb; linarith
    by_cases hb1 : b ≤ 1
    · rw [max_eq_left hb1]
      exact (cum_le_one hb1 hc).trans (le_add_of_nonneg_right (by positivity))
    let a := max 1 (b-1)
    have ha : 1 ≤ a := le_max_left ..
    have ha' : b-1 ≤ a := le_max_right ..
    have hab : a ≤ b := max_le (by linarith) (by linarith)
    have haN : a ≤ N+1 := max_le (by linarith [Nat.cast_nonneg (α:=ℝ) N]) hbn
    have H := close_band hc hg ha hab (by linarith) (K:=(4:ℝ)^N) (by positivity) he he' hm (IH (b-1) hbn)
    have HC := IH a haN
    rw [max_eq_right ha] at HC
    rw [cum_split (a:=a) hab, max_eq_right (by linarith),pow_succ]
    have hK : 1 ≤ (4:ℝ)^N := one_le_pow₀ (by norm_num)
    nlinarith [add_le_add HC H,mul_le_mul_of_nonneg_right hK he]

/-- Uniform short-band upper-density estimate, with explicit finite-`N` loss. -/
theorem band_bound {P : Finset α} {c g : α → ℝ} {a b ε : ℝ} (N : ℕ)
    (hc : ∀ p ∈ P, 1 < c p) (hg : ∀ p ∈ P, 0 ≤ g p) (he : 0 ≤ ε) (he' : ε ≤ 1)
    (hm : ∀ x y : ℝ, 1 ≤ x → x ≤ y →
      (∑ p ∈ P with x < c p ∧ c p ≤ y, g p * c p) ≤ y - x + ε)
    (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ a+1) (hbN : b ≤ N+1) :
    band P c g a b ≤ b-a+(1+2*4^N)*ε := by
  apply close_band hc hg ha hab hb (by positivity) he he' hm
  apply (cum_bound hc hg he he' hm N _ (by linarith)).trans
  exact add_le_add_left (max_le ha (by linarith)) _

/-- The actual arithmetic weights and costs on primes. -/
noncomputable def rcost (W : ℝ) (p : ℕ) := Real.log p / Real.log W
noncomputable def rweight (p : ℕ) := 1 / ((p:ℝ)-1)

/-- Quantitative simultaneous cumulative and local mass for all subsets of any
finite prime palette above `W`. The loss is independent of the bin width. -/
theorem prime_bins : ∃ C > (0:ℝ), ∀ (N : ℕ) (W : ℝ), 4 ≤ W → C ≤ Real.log W →
    ∀ P : Finset ℕ, (∀ p ∈ P, Nat.Prime p) → (∀ p ∈ P, W < (p:ℝ)) →
    (∀ b : ℝ, b ≤ N+1 → cum P (rcost W) rweight b ≤ max 1 b + 4^N * (C/Real.log W)) ∧
    (∀ a b : ℝ, 1 ≤ a → a ≤ b → b ≤ a+1 → b ≤ N+1 →
      band P (rcost W) rweight a b ≤ b-a + (1+2*4^N)*(C/Real.log W)) := by
  obtain ⟨C,hC,h⟩ := prime_mark_cost
  refine ⟨C,hC,?_⟩
  intro N W hW hL P hp hrough
  have hlog : 0 < Real.log W := hC.trans_le hL
  have hc : ∀ p ∈ P, 1 < rcost W p := fun p hm ↦ by
    rw [rcost,one_lt_div hlog]
    exact Real.log_lt_log (by linarith) (hrough p hm)
  have hg : ∀ p ∈ P, 0 ≤ rweight p := fun p hm ↦ by
    unfold rweight
    have h' := hrough p hm
    exact div_nonneg zero_le_one (by linarith)
  have hε : 0 ≤ C/Real.log W := div_nonneg hC.le hlog.le
  have hε' : C/Real.log W ≤ 1 := (div_le_one hlog).mpr hL
  have hm := h W hW P hp hrough
  exact ⟨cum_bound hc hg hε hε' hm N,fun _ _ ↦ band_bound N hc hg hε hε' hm⟩

private theorem price_nat {n : ℕ} (hn : Squarefree n) (W : ℝ) :
    price (rcost W) n.primeFactors = Real.log n / Real.log W := by
  unfold price rcost
  rw [←sum_div,←Real.log_prod (by
    intro p h
    exact_mod_cast (Nat.prime_of_mem_primeFactors h).ne_zero :
    ∀ p∈n.primeFactors, (p:ℝ) ≠ 0),←Nat.cast_prod,Nat.prod_primeFactors_of_squarefree hn]

private theorem weight_nat {n : ℕ} (hn : Squarefree n) :
    weight rweight n.primeFactors = 1/(n.totient:ℝ) := by
  have ht : n.totient = ∏ p ∈ n.primeFactors, (p-1) := by
    rw [Nat.totient_eq_div_primeFactors_mul n,Nat.prod_primeFactors_of_squarefree hn,
      Nat.div_self (Nat.pos_of_ne_zero hn.ne_zero),one_mul]
  rw [ht,Nat.cast_prod,weight]
  simp only [rweight,one_div,prod_inv_distrib]
  apply congrArg Inv.inv
  apply prod_congr rfl
  intro p hp
  rw [Nat.cast_sub (by have := Nat.prime_of_mem_primeFactors hp; exact this.one_le),Nat.cast_one]

private theorem price_inj {S : Finset ℕ} (hsf : ∀ n ∈ S, Squarefree n) :
    Set.InjOn Nat.primeFactors S := fun d hd n hn he ↦ by
  rw [←Nat.prod_primeFactors_of_squarefree (hsf d hd),
    ←Nat.prod_primeFactors_of_squarefree (hsf n hn),he]

/-- Let the candidate prefix or cofactor `d` range over *any* subset of the
`W`-rough squarefree integers. The reciprocal totient mass below normalized
cost `b` is at most the unit atom plus `(b-1)₊`, and that of a short positive
band above the atom is at most its length, up to `O_N(1/log W)`.
The cost ceiling `N+1` is fixed before taking `W` large. -/
theorem squarefree_bins : ∃ C > (0:ℝ), ∀ (N : ℕ) (W : ℝ), 4 ≤ W → C ≤ Real.log W →
    ∀ S : Finset ℕ, (∀ d ∈ S, Squarefree d) → (∀ d ∈ S, ∀ p ∈ d.primeFactors, W < (p:ℝ)) →
    (∀ b : ℝ, b ≤ N+1 → (∀ d ∈ S, Real.log d / Real.log W ≤ b) →
      (∑ d∈S, 1/(d.totient:ℝ)) ≤ max 1 b + 4^N*(C/Real.log W)) ∧
    (∀ a b : ℝ, 1 ≤ a → a ≤ b → b ≤ a+1 → b ≤ N+1 →
      (∀ d ∈ S, a < Real.log d / Real.log W ∧ Real.log d / Real.log W ≤ b) →
      (∑ d∈S, 1/(d.totient:ℝ)) ≤ b-a+(1+2*4^N)*(C/Real.log W)) := by
  classical
  obtain ⟨C,hC,h⟩ := prime_bins
  refine ⟨C,hC,?_⟩
  intro N W hW hL S hsf hrough
  let P := S.biUnion Nat.primeFactors
  have hpr : ∀ p∈P,Nat.Prime p := by
    intro p hp
    obtain ⟨d,_,hp⟩ := mem_biUnion.mp hp
    exact Nat.prime_of_mem_primeFactors hp
  have hrt : ∀ p∈P,W<(p:ℝ) := by
    intro p hp
    obtain ⟨d,hd,hp⟩ := mem_biUnion.mp hp
    exact hrough d hd p hp
  have hsub {d} (hd : d ∈ S) : d.primeFactors ∈ P.powerset :=
    mem_powerset.mpr fun _ hp ↦ mem_biUnion.mpr ⟨d,hd,hp⟩
  have hw (s : Finset ℕ) (hs : s∈P.powerset) : 0 ≤ weight rweight s := by
    apply prod_nonneg; intro p hp
    have h' := hrt p (mem_powerset.mp hs hp)
    exact div_nonneg zero_le_one (by linarith)
  have hsum : (∑ d∈S, 1/(d.totient:ℝ)) = ∑ s ∈ S.image Nat.primeFactors, weight rweight s := by
    rw [sum_image (price_inj hsf)]
    exact sum_congr rfl fun n hn ↦ (weight_nat (hsf n hn)).symm
  obtain ⟨h1,h2⟩ := h N W hW hL P hpr hrt
  rw [hsum]
  constructor
  · intro b hb hd
    apply le_trans _ (h1 b hb)
    refine sum_le_sum_of_subset_of_nonneg ?_ fun s hs _ ↦ hw s (mem_filter.mp hs).1
    intro s hs
    obtain ⟨d,hm,rfl⟩ := mem_image.mp hs
    exact mem_filter.mpr ⟨hsub hm, by simpa [price_nat (hsf d hm)] using hd d hm⟩
  · intro a b ha hab hb hbN hd
    apply le_trans _ (h2 a b ha hab hb hbN)
    refine sum_le_sum_of_subset_of_nonneg ?_ fun s hs _ ↦ hw s (mem_filter.mp hs).1
    intro s hs
    obtain ⟨d,hm,rfl⟩ := mem_image.mp hs
    exact mem_filter.mpr ⟨hsub hm, by simpa [price_nat (hsf d hm)] using hd d hm⟩

#print axioms squarefree_bins

end Erdos970.Rough10
