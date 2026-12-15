import FormalConjecturesUtil

/-!
# A uniform counting bound for greedy Sidon sets

If one tests every positive integer in order, a rejected integer already has
an expression `b + c - a` in the previously chosen elements. This gives a
single infinite Sidon set with cubed counting function at least `N` at every `N`.
-/

namespace Erdos39.Greedy

open Filter

open Classical in
noncomputable def stage : ℕ → Set ℕ
  | 0 => ∅
  | n+1 => if IsSidon (stage n ∪ {n+1}) then stage n ∪ {n+1} else stage n

lemma step (n : ℕ) : stage n ⊆ stage (n+1) := by
  rw [stage]
  split
  · exact Set.subset_union_left
  · exact Set.Subset.rfl

lemma mono : Monotone stage := monotone_nat_of_le_succ step

lemma bounds (n : ℕ) : stage n ⊆ Set.Icc 1 n := by
  induction n with
  | zero => simp [stage]
  | succ n ih =>
    have h := ih.trans (Set.Icc_subset_Icc_right (Nat.le_succ n))
    rw [stage]
    split
    · exact Set.union_subset h (Set.singleton_subset_iff.mpr ⟨by omega, le_rfl⟩)
    · exact h

lemma sidon_stage (n : ℕ) : IsSidon (stage n) := by
  induction n with
  | zero => simp [stage, IsSidon]
  | succ n ih =>
    rw [stage]
    split
    · assumption
    · exact ih

def seq : Set ℕ := ⋃ n, stage n

lemma subset_seq (n : ℕ) : stage n ⊆ seq := Set.subset_iUnion stage n

lemma sidon : IsSidon seq := by
  intro a ha b hb c hc d hd e
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp ha
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hb
  obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hc
  obtain ⟨l,hl⟩ := Set.mem_iUnion.mp hd
  exact sidon_stage (i+j+k+l) a (mono (by omega) hi) b (mono (by omega) hj)
    c (mono (by omega) hk) d (mono (by omega) hl) e

lemma represent (n : ℕ) : ∃ a ∈ stage (n+1), ∃ b ∈ stage (n+1), ∃ c ∈ stage (n+1),
    n + 1 + a = b + c := by
  by_cases h : n+1 ∈ stage (n+1)
  · exact ⟨_, h, _, h, _, h, rfl⟩
  by_contra! he
  have hh : IsSidon (stage n ∪ {n+1}) := by
    apply (Set.IsSidon.insert (sidon_stage n)).mpr
    right
    intro a ha b hb
    have ha' := (bounds n ha).2
    have hb' := (bounds n hb).2
    exact ⟨by omega, fun c hc ↦ he a (step n ha) b (step n hb) c (step n hc)⟩
  rw [stage, if_pos hh] at h
  exact h (Or.inr rfl)

lemma count (N : ℕ) : N ≤ (Set.Icc 1 N ∩ seq).ncard ^ 3 := by
  let S := Set.Icc 1 N ∩ seq
  let f : ℕ × ℕ × ℕ → ℕ := fun p ↦ p.2.1 + p.2.2 - p.1
  have hS : S.Finite := (Set.finite_Icc 1 N).inter_of_left _
  have hT := hS.prod (hS.prod hS)
  have cov : Set.Icc 1 N ⊆ f '' (S ×ˢ S ×ˢ S) := by
    rintro (_ | n) ⟨h1,h2⟩
    · omega
    have incl : stage (n+1) ⊆ S := fun a ha ↦
      ⟨bounds N (mono h2 ha), subset_seq _ ha⟩
    obtain ⟨a,ha,b,hb,c,hc,he⟩ := represent n
    exact ⟨(a,b,c), ⟨incl ha,incl hb,incl hc⟩, show b+c-a = n+1 by omega⟩
  have h := (Set.ncard_le_ncard cov (hT.image f)).trans (Set.ncard_image_le hT)
  rw [Set.ncard_Icc_nat, Nat.add_sub_cancel, Set.ncard_prod, Set.ncard_prod] at h
  change N ≤ S.ncard ^ 3
  rw [pow_succ, sq, mul_assoc]
  exact h

lemma infinite : seq.Infinite := by
  intro h
  let n := seq.ncard ^ 3 + 1
  have e : (Set.Icc 1 n ∩ seq).ncard ≤ seq.ncard :=
    Set.ncard_le_ncard Set.inter_subset_right h
  exact (Nat.not_succ_le_self _) ((count n).trans (Nat.pow_le_pow_left e 3))

lemma growth {ε : ℝ} (hε : 1/6 ≤ ε) :
    (· ^ (1 / 2 - ε) : ℕ → ℝ) =O[atTop] fun N =>
      (((Set.Icc 1 N) ∩ seq).ncard : ℝ) := by
  apply Asymptotics.isBigO_iff.mpr
  refine ⟨1, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with N hN
  simp only [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
    Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  refine (Real.rpow_le_rpow_of_exponent_le h1 (show 1/2-ε ≤ 1/3 by linarith)).trans ?_
  apply (pow_le_pow_iff_left₀ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (Nat.cast_nonneg _) (show (3 : ℕ) ≠ 0 by decide)).mp
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _), show (1:ℝ) / 3 * ↑(3:ℕ) = 1 by norm_num,
    Real.rpow_one]
  exact_mod_cast count N

end Erdos39.Greedy
