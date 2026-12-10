import Submission.Proof.Coherent128All

/-! # Actual countersequences, without a free residue word

`actual_sequence` works on the whole input, without passing to a subsequence
when the side tends to infinity. `unbounded_subsequence` treats merely
unbounded sides. `countersequence` starts from the negation of the official
quadratic conjecture and exhibits actual positive moduli and signed starts.
`full_squares` is the stronger simultaneous all-squares statement. -/
namespace Erdos970.Research.Coherent128
open Real Filter Finset Owners128 Supply126
open scoped Topology
noncomputable section

/-- Constants and chart selector chosen universally, before *any* input
path. The `Full` proof in `Z` is proof-irrelevant. -/
theorem all_paths : ∃ K > (0:ℝ), ∃ d > (0:ℝ), ∃ (J : ℕ) (F : Square → ℚ),
    ∀ {ι : Type*} (l : Filter ι) (Z : ι → Square), Tendsto (Square.x ∘ Z) l atTop →
      Conclusion l (Square.x ∘ Z) (Square.n ∘ Z) (Square.a ∘ Z) (F ∘ Z) K d J := by
  obtain ⟨K,kp,d,dp,J,F,t⟩ := full_squares
  exact ⟨K,kp,d,dp,J,F,fun l Z hg => t.pull (show Tendsto Z l large from tendsto_comap_iff.mpr hg)⟩

/-- Literal official input. `k` can be any upper budget between the actual
number of prime factors and the side; no uniform size control on `a` is necessary. -/
theorem actual_sequence (x n k : ℕ → ℕ) (a : ℕ → ℤ) (unb : Tendsto x atTop atTop)
    (pos : ∀ i, 0<n i) (cost : ∀ i, (n i).primeFactors.card ≤ k i) (cheap : ∀ i, k i≤x i)
    (installed : ∀ i, Nat.primesLE (x i) ⊆ (n i).primeFactors) (cover : ∀ i, IsCovered (n i) (x i) (a i)) :
    ∃ K > (0:ℝ), ∃ d > (0:ℝ), ∃ (J : ℕ) (F : ℕ → ℚ), Conclusion atTop x n a F K d J := by
  let Z (i : ℕ) : Square := ⟨x i,n i,a i,pos i,installed i,(cost i).trans (cheap i),cover i⟩
  obtain ⟨K,kp,d,dp,J,F,run⟩ := all_paths
  exact ⟨K,kp,d,dp,J,F ∘ Z,run atTop Z unb⟩

/-- Even for an oscillating sequence of sides, an increasing subsequence of
*the supplied words*, with increasing sides; no reassembly of masks or owners. -/
theorem unbounded_subsequence (x n k : ℕ → ℕ) (a : ℕ → ℤ) (unb : ∀ B, ∃ i, B≤x i)
    (pos : ∀ i, 0<n i) (cost : ∀ i, (n i).primeFactors.card ≤ k i) (cheap : ∀ i, k i≤x i)
    (installed : ∀ i, Nat.primesLE (x i) ⊆ (n i).primeFactors) (cover : ∀ i, IsCovered (n i) (x i) (a i)) :
    ∃ g : ℕ → ℕ, StrictMono g ∧ StrictMono (x ∘ g) ∧
    ∃ K > (0:ℝ), ∃ d > (0:ℝ), ∃ (J : ℕ) (F : ℕ → ℚ), Conclusion atTop (x ∘ g) (n ∘ g) (a ∘ g) F K d J := by
  have after (m : ℕ) : ∃ t>m, x m < x t := by
    obtain ⟨i,hi⟩ := unb ((range (m+1)).sup x + 1)
    have le {i : ℕ} (h : i ≤ m) := le_sup (f:=x) (mem_range.mpr (Nat.lt_succ_of_le h))
    exact ⟨i,lt_of_not_ge (fun h => (Nat.not_succ_le_self _) (hi.trans (le h))),Nat.lt_of_succ_le ((Nat.succ_le_succ (le (i:=m) le_rfl)).trans hi)⟩
  choose next nxt jump using after
  let g : ℕ → ℕ := Nat.rec 0 (fun _ j => next j)
  have sg := strictMono_nat_of_lt_succ (f:=g) (fun i => nxt (g i))
  have sx := strictMono_nat_of_lt_succ (f:=x ∘ g) (fun i => jump (g i))
  exact ⟨g,sg,sx,actual_sequence _ _ (k ∘ g) _ sx.tendsto_atTop (fun i => pos (g i)) (fun i => cost (g i))
    (fun i => cheap (g i)) (fun i => installed (g i)) (fun i => cover (g i))⟩

/-- For each fixed target exponent the *whole closed interval* consists of
installed primes. In combination with `interval_installed` this applies to
all three mass statements, not just the few targets on the initial line. -/
theorem targets_installed (M : ℝ) : ∀ᶠ z in large, interval (z.L^M) (z.L^(2*M)) ⊆ z.n.primeFactors := by
  filter_upwards [area_grows.eventually (log_power_gap (2*M) (by norm_num : (0:ℝ)<1/2)),log_grows.eventually_ge_atTop 0] with z gap hl
  intro t ht; obtain ⟨pr,_,up⟩ := (mem_interval (rpow_nonneg hl _)).mp ht
  change 2*z.L^(2*M)<(z.N:ℝ)^(1/2:ℝ) at gap
  rw [←sqrt_eq_rpow,show sqrt (z.N:ℝ)=(z.x:ℝ) by simp [sqrt_sq]] at gap
  exact z.full.installed (Nat.mem_primesLE.mpr ⟨Nat.cast_le.mp (by linarith only [gap,up,rpow_nonneg hl (2*M)] : (t:ℝ)≤z.x),pr⟩)

/-- Negating the *type* of the official assertion supplies a genuine
countersequence. At each index `k` is the actual post-installation price. -/
theorem countersequence (hneg : ¬ (Erdos970.Research.QuadraticBound)) :
    ∃ (x n k : ℕ → ℕ) (a : ℕ → ℤ), StrictMono x ∧ Tendsto x atTop atTop ∧
      (∀ i, 0<n i ∧ IsCovered (n i) (x i) (a i) ∧ Nat.primesLE (x i) ⊆ (n i).primeFactors ∧
        k i=(n i).primeFactors.card ∧ k i≤x i) ∧
      ∃ K > (0:ℝ), ∃ d > (0:ℝ), ∃ (J : ℕ) (F : ℕ → ℚ), Conclusion atTop x n a F K d J := by
  choose x hx n a full using exists_full hneg
  obtain ⟨g,_,strict⟩ := strictMono_subseq_of_id_le hx
  let k (i : ℕ) := (n (g i)).primeFactors.card
  exact ⟨x ∘ g,n ∘ g,k,a ∘ g,strict,strict.tendsto_atTop,
    fun i => ⟨(full (g i)).pos,(full (g i)).covered,(full (g i)).installed,rfl,(full (g i)).cost⟩,
    actual_sequence _ _ k _ strict.tendsto_atTop (fun i => (full (g i)).pos) (fun _ => le_rfl)
      (fun i => (full (g i)).cost) (fun i => (full (g i)).installed) (fun i => (full (g i)).covered)⟩

end
end Erdos970.Research.Coherent128
