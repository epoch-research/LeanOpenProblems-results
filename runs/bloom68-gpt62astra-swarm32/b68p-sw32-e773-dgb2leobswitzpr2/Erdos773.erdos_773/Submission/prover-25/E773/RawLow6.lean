import Submission.E773.RawCore6
import Submission.E773.LowAliasEnsemble13

/-! # Weighted fourth moment of the small bounded-slot entries

Use the physical lag fiber on trimmed angles and the empty fiber on all others.
This keeps the original angle denominator in the alias estimate. The sieve
cutoff is `Q = 2 * Y^5`; no integral or transposition estimate is an input.
-/

namespace E773.RawLow6
open Finset Raw6
noncomputable section

/-- Restricted packet fourth moment on one physical row. -/
abbrev lowRow (N : ℕ) (z : RF) (c : Ang → ℤ) (m : Ang → ℕ) (τ : ℝ) (r : Label) : ℝ :=
  ∑ b ∈ range (p N r.1), (lowSq (p N r.1) (m r.1) (amp N z c r) τ b)^2

/-- The unspecialized bound for either bounded slot. The angular trim `J`,
order parameter `Y`, and entry cutoff `τ` are independent. -/
theorem raw_bound {l K J Y : ℕ} (B : PrimeBand l) (hK : Budget l K)
    (henough : B.enough K) (hKl : K ≤ l) (hY : 0 < Y) {c : Ang → ℤ} {m : Ang → ℕ}
    (hslot : (c = D ∧ m = mD) ∨ (c = U ∧ m = mU)) {z : RF}
    (hs : supp (pos (bigN l)) z) (hz : ∀ n, |z n| ≤ 1) {τ : ℝ} (hτ : 0 ≤ τ) :
    (∑ r ∈ live B J, weight (bigN l) B.angles r * lowRow (bigN l) z c m τ r) ≤
      27*(J:ℝ)*(2*(Y:ℝ)^5+1)^2*τ^2 + 9*(J:ℝ)^2*(28*(4*(K:ℝ)^2)^2/Y) := by
  let N := bigN l
  let S := fun a => if trim l J a then lags N a else ∅
  have memS {a : Ang} {k : ℤ} : k ∈ S a ↔ trim l J a ∧ k ∈ lags N a := by
    by_cases ht : trim l J a <;> simp [S, ht]
  have data (a : Ang) (ha : a ∈ B.angles) : 0 ≤ c a ∧
      PacketScale13.slot (d a) (u a) (v a) (c a).toNat (m a) := by
    rcases hslot with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨add_nonneg (sq_nonneg _) (sq_nonneg _), Or.inl ⟨rfl,rfl⟩⟩
    · exact ⟨(B.frame_spec ha).pos_U.le, Or.inr (Or.inl ⟨rfl,rfl⟩)⟩
  have h := Alias13.low_alias_ensemble (J:=J) B hK henough hKl hY S (fun a => (c a).toNat) m
    (fun a ha _ => (data a ha).2) (fun _ _ ⟨_,hk⟩ => (memS.mp hk).1)
    (fun _ _ _ hk => ((mem_filter.mp (mem_erase.mp (memS.mp hk).2).2).2).le) hs hz hτ
  rw [sum_weighted]
  apply le_trans (le_of_eq ?_) h
  unfold avg
  apply congrArg (· / (B.angles.card : ℝ))
  refine sum_congr rfl fun a ha => ?_
  have hc : ((c a).toNat : ℤ) = c a := Int.toNat_of_nonneg (data a ha).1
  by_cases ht : trim l J a
  · simp only [ht, S, if_true, hc]; rfl
  · simp only [ht, S, if_false, sum_empty, mul_zero]

/-- For the chosen powers the two error terms separately cost at most
half of the target. The threshold is a cutoff on amplitudes, not squares. -/
theorem cutoff_cost {x : ℝ} (hx : 2 ≤ x) :
    27*x^30*(2*(x^10000)^5+1)^2*(1/x^100000)^2 +
      9*(x^30)^2*(28*(4*x^2)^2/x^10000) ≤ (1/x^300)^24 := by
  have hp : 0 < x := by linarith
  have h1 : 1 ≤ x := by linarith
  have hQ : 2*(x^10000)^5+1 ≤ 3*x^50000 := by
    rw [← pow_mul]
    change 2*x^50000+1 ≤ _
    linarith only [one_le_pow₀ h1 (n:=50000)]
  have hcoeff (n : ℕ) (hn : 13 ≤ n) : 8192 ≤ x^n := calc
    (8192 : ℝ) = 2^13 := by norm_num
    _ ≤ x^13 := pow_le_pow_left₀ (by norm_num) hx _
    _ ≤ x^n := pow_le_pow_right₀ h1 hn
  have hhalf {n : ℕ} {c : ℝ} (hc : 2*c ≤ x^n) :
      c/x^(n+7200) ≤ 1/(2*x^7200) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    rw [one_mul, pow_add, ← mul_assoc, mul_comm c (2:ℝ)]
    exact mul_le_mul_of_nonneg_right hc (by positivity)
  calc
    _ ≤ 27*x^30*(3*x^50000)^2*(1/x^100000)^2 +
        9*(x^30)^2*(28*(4*x^2)^2/x^10000) := by gcongr
    _ = 243/x^99970 + 4032/x^9936 := by field_simp; ring
    _ ≤ 1/(2*x^7200) + 1/(2*x^7200) := by
      exact add_le_add (hhalf (n:=92770) ((by norm_num : (2:ℝ)*243 ≤ 8192).trans (hcoeff _ (by decide))))
        (hhalf (n:=2736) ((by norm_num : (2:ℝ)*4032 ≤ 8192).trans (hcoeff _ (by decide))))
    _ = _ := by field_simp; ring

/-- Fixed cutoffs under the weaker level assumption `K ≤ l`. -/
theorem low_of_le {l K : ℕ} (B : PrimeBand l) (hK : Budget l K) (henough : B.enough K)
    (hKl : K ≤ l) {c : Ang → ℤ} {m : Ang → ℕ} (hslot : (c = D ∧ m = mD) ∨ (c = U ∧ m = mU))
    {z : RF} (hs : supp (pos (bigN l)) z) (hz : ∀ n, |z n| ≤ 1) :
    (∑ r ∈ live B (K^30), weight (bigN l) B.angles r *
      lowRow (bigN l) z c m (1/(K:ℝ)^100000) r) ≤ (1/(K:ℝ)^300)^24 := by
  have hp : 0 < K := (by decide : 0 < 2).trans_le hK.1
  have h := raw_bound (J:=K^30) (Y:=K^10000) B hK henough hKl (pow_pos hp _) hslot hs hz
    (τ:=1/(K:ℝ)^100000) (by positivity)
  exact h.trans (by simpa only [Nat.cast_pow] using cutoff_cost (by exact_mod_cast hK.1 : 2 ≤ (K:ℝ)))

set_option exponentiation.threshold 1000000 in
/-- Restricted fourth moment of the D slot on the canonical live rows. -/
theorem lowD {l K : ℕ} (B : PrimeBand l) (hK : Budget l K) (henough : B.enough K)
    (hlev : K^1000000 ≤ l) {z : RF} (hs : supp (pos (bigN l)) z) (hz : ∀ n, |z n| ≤ 1) :
    (∑ r ∈ live B (K^30), weight (bigN l) B.angles r *
      ∑ b ∈ range (p (bigN l) r.1), (lowSq (p (bigN l) r.1) (mD r.1)
        (amp (bigN l) z D r) (1/(K:ℝ)^100000) b)^2) ≤ (1/(K:ℝ)^300)^24 :=
  low_of_le B hK henough ((Nat.le_self_pow (by decide : 1000000 ≠ 0) K).trans hlev)
    (Or.inl ⟨rfl,rfl⟩) hs hz

set_option exponentiation.threshold 1000000 in
/-- Restricted fourth moment of the U slot on the same rows, with the same cutoffs. -/
theorem lowU {l K : ℕ} (B : PrimeBand l) (hK : Budget l K) (henough : B.enough K)
    (hlev : K^1000000 ≤ l) {z : RF} (hs : supp (pos (bigN l)) z) (hz : ∀ n, |z n| ≤ 1) :
    (∑ r ∈ live B (K^30), weight (bigN l) B.angles r *
      ∑ b ∈ range (p (bigN l) r.1), (lowSq (p (bigN l) r.1) (mU r.1)
        (amp (bigN l) z U r) (1/(K:ℝ)^100000) b)^2) ≤ (1/(K:ℝ)^300)^24 :=
  low_of_le B hK henough ((Nat.le_self_pow (by decide : 1000000 ≠ 0) K).trans hlev)
    (Or.inr ⟨rfl,rfl⟩) hs hz

end
end E773.RawLow6
