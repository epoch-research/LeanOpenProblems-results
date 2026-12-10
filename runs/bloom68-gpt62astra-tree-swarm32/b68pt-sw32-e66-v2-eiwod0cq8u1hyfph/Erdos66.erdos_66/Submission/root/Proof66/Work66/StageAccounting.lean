import Submission.Proof66.Work66.PairAccounting

/-! Compare the strict canonical partition with the bounded stage windows. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

noncomputable section
namespace E66.Layout.Account
open Finset AdditiveCombinatorics
variable (L : Layout)

/-- These index windows are left in reduced form for use with either integer or real statistics. -/
def targetStages (n : ℕ) := (Ico (L.stage n - 1) (L.stage n + 1)).filter fun j ↦ n∈Ico (L.N j) (2*L.N (j+1))

def nearVal (n : ℕ) (F : ℕ → ℕ → ℕ) := ∑ j ∈ targetStages L n, ∑ i ∈ Ico (j-4) (j+1), F i j

def farVal (n : ℕ) (F : ℕ → ℕ → ℕ) := ∑ j ∈ targetStages L n, ∑ i ∈ Ico (L.bot j - 4) (j+1), F i j

lemma target_subset (n : ℕ) : targetStages L n ⊆ lateIDs L n := by
  intro j hj
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp (mem_filter.mp hj).1
  simp only [lateIDs,mem_insert,mem_singleton]; omega

lemma target_mem {n i j a b : ℕ} (hp : (a,b)∈L.truePairs i j n) (hab : a≤b) : j∈targetStages L n := by
  obtain ⟨hn,_,hb,_⟩ := L.mem_truePairs.mp hp
  have h : j∈({L.stage n,L.stage n-1}:Finset ℕ) := Geometry.late_stage L hn hab hb
  simp only [mem_insert,mem_singleton] at h
  exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,mem_Ico.mpr ⟨hb.1.trans (by omega),by have := hb.2; omega⟩⟩

lemma target_sum_trim (n : ℕ) (f : ℕ → ℕ → ℕ) (w : ℕ → ℕ)
    (hs : ∀ i j, j∈lateIDs L n → i≤j → f i j ≠ 0 → j∈targetStages L n ∧ w j ≤ i) :
    (∑ ij ∈ stagePairs L n, f ij.1 ij.2) = ∑ j ∈ targetStages L n, ∑ i ∈ Ico (w j) (j+1), f i j := by
  rw [sum_stagePairs]
  calc
    ∑ j ∈ lateIDs L n, ∑ i ∈ range (j+1), f i j = ∑ j ∈ targetStages L n, ∑ i ∈ range (j+1), f i j := by
      symm; apply sum_subset (target_subset L n)
      intro j hj hbad
      apply sum_eq_zero; intro i hi
      by_contra hne
      exact hbad (hs i j hj (Nat.le_of_lt_succ (mem_range.mp hi)) hne).1
    _ = _ := by
      apply sum_congr rfl; intro j hj; symm
      apply sum_subset (fun i hi ↦ mem_range.mpr (mem_Ico.mp hi).2)
      intro i hi hn
      by_contra hne
      exact hn (mem_Ico.mpr ⟨(hs i j (target_subset L n hj) (Nat.le_of_lt_succ (mem_range.mp hi)) hne).2,mem_range.mp hi⟩)

theorem chosen_witness (ω : L.Sample) {i j : ℕ} {T : Finset (ℕ×ℕ)}
    (hp : L.chosen i j T ω ≠ 0) : ∃ a b, (a,b) ∈ T := by
  classical
  obtain ⟨⟨a,b⟩,hab⟩ := card_pos.mp (Nat.pos_of_ne_zero hp)
  exact ⟨a,b,(mem_filter.mp hab).1⟩

theorem near_as_stat (ω : L.Sample) (n : ℕ) :
    nearCount L ω n = nearVal L n (fun i j ↦ L.chosen i j (L.nearPairs i j n) ω) := by
  classical
  apply target_sum_trim L n (fun i j ↦ L.chosen i j (L.nearPairs i j n) ω) (fun j ↦ j-4); intro i j _ _ hn
  obtain ⟨a,b,hx⟩ := chosen_witness L ω hn
  have ht : (a,b)∈L.truePairs i j n := filter_subset _ _ hx
  exact ⟨target_mem L ht (near_lt L hx).le,Nat.sub_le_of_le_add (near_stage_gap L hx)⟩

theorem far_exact (ω : L.Sample) (n : ℕ) :
    farCount L ω n = (∑ ij ∈ stagePairs L n, L.chosen ij.1 ij.2 (tinyPairs L ij.1 ij.2 n) ω) +
      farVal L n (fun i j ↦ L.chosen i j (middlePairs L i j n) ω) := by
  classical
  have hmid : (∑ ij ∈ stagePairs L n, L.chosen ij.1 ij.2 (middlePairs L ij.1 ij.2 n) ω) =
      farVal L n (fun i j ↦ L.chosen i j (middlePairs L i j n) ω) := by
    apply target_sum_trim L n (fun i j ↦ L.chosen i j (middlePairs L i j n) ω) (fun j ↦ L.bot j-4); intro i j _ _ hn
    obtain ⟨a,b,hx⟩ := chosen_witness L ω hn
    obtain ⟨hf,hm⟩ := mem_filter.mp hx
    have ht := (mem_filter.mp hf).1
    refine ⟨target_mem L ht (far_lt L hf).le, ?_⟩
    have hA := (L.mem_truePairs.mp ht).2.1.2
    by_contra! hnot
    have := L.M_strictMono.monotone (show (i+1)+4 ≤ L.bot j by omega)
    change L.N (i+1) ≤ L.D j at this
    exact hA.not_ge (this.trans hm)
  unfold farCount
  simp_rw [chosen_far_split L ω, sum_add_distrib, hmid]

theorem far_as_stat (ω : L.Sample) (n : ℕ) :
    farCount L ω n ≤ 4 + farVal L n (fun i j ↦ L.chosen i j (middlePairs L i j n) ω) := by
  rw [far_exact]
  simpa using tiny_le_four L ω n

theorem near_good_bad (ω : L.Sample) (n : ℕ) :
    nearCount L ω n = nearVal L n (fun i j ↦ L.chosen i j (L.goodPairs i j n) ω) +
      nearVal L n (fun i j ↦ L.chosen i j (L.badPairs i j n) ω) := by
  classical
  have hh (i j : ℕ) : L.chosen i j (L.nearPairs i j n) ω =
      L.chosen i j (L.goodPairs i j n) ω + L.chosen i j (L.badPairs i j n) ω := by
    have hgood : L.goodPairs i j n ⊆ L.nearPairs i j n := filter_subset _ _
    calc
      _ = L.chosen i j (L.goodPairs i j n ∪ L.badPairs i j n) ω := by
        unfold badPairs; rw [union_sdiff_of_subset hgood]
      _ = _ := chosen_union L ω _ _ _ _ (by
        apply disjoint_left.mpr; intro q h h'; exact (mem_sdiff.mp h').2 h)
  rw [near_as_stat]
  unfold nearVal
  simp_rw [hh,sum_add_distrib]

theorem sandwich (ω : L.Sample) (n K : ℕ)
    (hk : ∀ i ∈ lateIDs L n, ∀ h g u v, L.pairKernel i i (L.truePairs i i n) h g u v ≤ K) :
    let G := nearVal L n (fun i j ↦ L.chosen i j (L.goodPairs i j n) ω)
    let B := nearVal L n (fun i j ↦ L.chosen i j (L.badPairs i j n) ω)
    let M := farVal L n (fun i j ↦ L.chosen i j (middlePairs L i j n) ω)
    2*(G+B+M) ≤ sumRep (L.realization ω) n ∧ sumRep (L.realization ω) n ≤ 2*(G+B+M)+4*K+9 := by
  dsimp only
  have h := canonical_sumRep (L.realization ω) n
  rw [canonical_partition,near_good_bad] at h
  have hf := far_as_stat L ω n
  have he := far_exact L ω n
  have hc := centerCount_le_sharp L ω n K hk
  omega

end E66.Layout.Account
