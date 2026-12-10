import Submission.P773EndpointArith
import Submission.P773Dechirp
import Submission.P773FamilyStrip

/-! # Optional fully composed native-query consumer

Requires the actual unrounded joint queries and the gate density only.
Shows that both *original* slot functions have ordinary (real) quadratic
chirps, with one absolute polynomial separation/loss exponent. The production
arithmetic module itself does not import the polar-family-to-strip machinery.
-/
namespace P773EndpointArith
open Finset P773Records P773Native P773FamilyStrip
noncomputable section
set_option exponentiation.threshold 1024

/-- The negative Fourier sign used in the ordinary ambiguity conventions. -/
def HasChirp (N : ℕ) (f : ℤ → ℂ) (A : ℝ) : Prop :=
  ∃ s t : ℝ, (N:ℝ) ≤ A * ‖∑ n ∈ MidpointCombGram773.box N,
    f n * MidpointCombGram773.e (-(s*(n:ℝ)^2+t*n))‖

/-- Lightweight end-to-end consumer; no hypotheses after the unrounded gate
queries, except the elementary divisor budget and polynomial scale separation.
`false` is the difference leg and `true` the product leg. -/
theorem shell_queries_to_chirps : ∃ A : ℕ, 0<A ∧ ∀ {P N K : ℕ}, N=P^32 → 65536≤K → K^A≤P →
    ∀ (b : Bool) (R : Finset SignedRecord), (∀ r∈R, Valid N r) → (∀ r∈R, Heights P r) →
    DivisorBudget (2*N) K → N≤K^12*R.card → ∀ (f g : ℤ → ℂ), slot N f → slot N g →
    (∀ r∈R, Query N K b f g r) → HasChirp N f ((K:ℝ)^A) ∧ HasChirp N g ((K:ℝ)^A) := by
  obtain ⟨C,hC,bridge⟩ := polarFamily_to_strips 1584 (by decide)
  let A := 144300*(C*9)
  refine ⟨A,by dsimp [A]; positivity,?_⟩
  intro P N K hn hK hsep b R valid heights divs dense f g hf hg queries
  have hk : 0<K := by omega
  have hP := (pow_pos hk A).trans_le hsep
  have hN : 0<N := hn ▸ pow_pos hP 32
  have sep : (graphLoss K)^C≤P := by
    rw [graphLoss_eq,←pow_mul]
    exact (Nat.pow_le_pow_right hk (show 144300*C≤A by dsimp only [A]; omega)).trans hsep
  have hkB : K≤graphLoss K := (Nat.le_self_pow (by decide : 481≠0) K).trans (Nat.le_self_pow (by decide : 300≠0) (selectLoss K))
  have hb2 := (by omega : 2≤K).trans hkB
  obtain ⟨θ,Q,X,Y,sel,o,polar⟩ := shell_polar hP hN hK b R valid heights divs dense f g hf hg queries
  obtain ⟨hM,hs,ht,hcomp,hd⟩ := shell_strip_scales hn hK hC sep
  obtain ⟨sx,sy⟩ := bridge hb2 hM hs ht hcomp (sel.graph₀.orient o) (sel.graph₁.orient o) polar (divs.mono hd hkB)
  have thres : 2*K^96≤graphLoss K := calc
    _ ≤ K*K^96 := Nat.mul_le_mul_right _ (by omega)
    _ = K^97 := (pow_succ' K 96).symm
    _ ≤ _ := (Nat.pow_le_pow_right hk (by decide : 97≤481)).trans (Nat.le_self_pow (by decide : 300≠0) (selectLoss K))
  have shrink : 1/(graphLoss K:ℝ)≤1/(2*(K:ℝ)^96) := one_div_le_one_div_of_le (by positivity) (by exact_mod_cast thres)
  have finish (u : ℤ → ℂ) (hu : slot N u) (Z : Finset Point)
      (peak : ∀ p∈Z, 1/(2*(K:ℝ)^96)≤av N u p.1 p.2) (st : ManyStrip (orientGraph o Z) N (graphLoss K) C) :
      HasChirp N u ((K:ℝ)^A) := by
    obtain ⟨σ,lam,hit⟩ := st
    rw [strip_orient_card] at hit
    obtain ⟨t,ht⟩ := P773Dechirp.strip_chirp_of_power hN hb2 hC hu (fun p hp => shrink.trans (peak p hp)) hit
    refine ⟨(if o then -σ else σ)/2,t,?_⟩; simpa only [graphLoss_eq,Nat.cast_pow,←pow_mul,A] using ht
  exact ⟨finish f hf X sel.peak₀ sx,finish g hg Y sel.peak₁ sy⟩

/-- Literal gate-facing consumer, with native ordering `length*t` and no
`θ` constrained to be rational or nonnegative. The upper divisor domain can
be the advertised `(8*N)^2` instead of the smaller `2*N`. -/
example {P N K : ℕ} (hP : 0<P) (hN : 0<N) (hK : 65536≤K) (pl : Bool)
    (R : Finset (ℤ×(ℕ×ℕ))) (f g : ℤ → ℂ) (hf : slot N f) (hg : slot N g)
    (window : ∀ r∈R, (0<r.2.2 ∧ r.2.2<r.2.1) ∧ r.1∈ times N (r.2.1^2+r.2.2^2))
    (hs : ∀ r∈R, P^2≤r.2.1^2+r.2.2^2 ∧ r.2.1^2+r.2.2^2≤16*P^2)
    (cap : ∀ j : ℕ, 0<j → j≤(8*N)^2 → j.divisors.card≤K) (count : N≤K^12*R.card)
    (peaks : ∀ r∈R, ∃ θ : ℝ, 1/(K:ℝ)^96≤av N f (((r.2.1^2+r.2.2^2:ℕ):ℤ)*r.1) (((r.2.1^2+r.2.2^2:ℕ):ℝ)*θ) ∧
      1/(K:ℝ)^96≤av N g (((if pl then 2*r.2.1*r.2.2 else r.2.1^2-r.2.2^2:ℕ):ℤ)*r.1)
        (((if pl then 2*r.2.1*r.2.2 else r.2.1^2-r.2.2^2:ℕ):ℝ)*θ)) :
    ∃ θ Q X Y, Selected N K pl R f g θ Q X Y ∧ ∃ o : Bool,
      PolarFamily (orientGraph o X) (orientGraph o Y) (8*P) N (2*N/P^2) (graphLoss K) 1584 :=
  shell_polar hP hN hK pl R window hs (DivisorBudget.mono cap (by nlinarith [Nat.le_self_pow (by decide : 2≠0) (8*N)]) le_rfl)
    count f g hf hg peaks

#print axioms r2_le_four_divisors
#print axioms hyp_fiber_prime_pair
#print axioms direction_caps
#print axioms horizontal_fiber
#print axioms horizontal_cap
#print axioms point_near
#print axioms joint_mark
#print axioms image_peak
#print axioms raw_peak_bound
#print axioms endpoint_role
#print axioms shell_polar
#print axioms shell_strip_scales
#print axioms shell_queries_to_chirps
end
end P773EndpointArith
