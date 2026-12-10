import Submission.HierarchyCount

/-! # One recursive cut partition

A split with smaller side `X` spends `|X|` units of work. Along either single
branch this fits in the decrease in order. Over the whole tree it fits in the
decrease of the potential `m * floor(log₂ m)`. The former controls the exterior
certificate of each leaf, the latter the total energy loss. Small leaves cost
at most `a` per vertex and never have to enter anyone's exceptional set.
-/
namespace EG.Hierarchy
noncomputable section
open Finset
open scoped BigOperators
variable {V : Type*} [DecidableEq V]

def potential (P : Finset V) : ℝ := sz P * Nat.log 2 P.card

omit [DecidableEq V] in
theorem potential_nn (P : Finset V) : 0 ≤ potential P := mul_nonneg (size_nn P) (Nat.cast_nonneg _)

/-- The key amortized halving estimate, including the case of an empty right child. -/
theorem log_charge {k r p : ℕ} (hk : 0 < k) (hhalf : k ≤ p / 2) (hkr : k+r ≤ p) :
    k * Nat.log 2 k + r * Nat.log 2 r + k ≤ p * Nat.log 2 p := by
  have hl : Nat.log 2 k + 1 ≤ Nat.log 2 p := by
    rw [← Nat.log_mul_base (b := 2) (by decide) (by omega : k ≠ 0)]
    exact Nat.log_mono_right (by omega)
  calc k * Nat.log 2 k + r * Nat.log 2 r + k = k * (Nat.log 2 k + 1) + r * Nat.log 2 r := by ring
       _ ≤ k * Nat.log 2 p + r * Nat.log 2 p := Nat.add_le_add (Nat.mul_le_mul_left k hl)
         (Nat.mul_le_mul_left r (Nat.log_mono_right (by omega)))
       _ ≤ p * Nat.log 2 p := by rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ hkr

/-- Certificate of the retained leaves of a partition; `z,q` are common upper
bounds, but different leaves can have different exceptional sets. -/
structure Leaves (E : Edges V) (S P : Finset V) (a κ s z q : ℝ) (A : Finset (Finset V)) : Prop where
  leaf : ∀ K ∈ A, K ⊆ P ∧ a ≤ sz K ∧ Cut E K κ s ∧ Boundary E S K z q
  disj : (A : Set (Finset V)).PairwiseDisjoint id
  mass : ∑ K ∈ A, sz K ≤ sz P
  energy : inc E P P ≤ (∑ K ∈ A, inc E K K) + a*sz P + (2*sz S*κ+2*s)*potential P

/-- The cut test is on the induced **original** graph; in particular a failed
cut directly supplies the required small incidence count. -/
theorem partition (E : Edges V) (S : Finset V) {a κ s z q : ℝ} (ha : 0 < a)
    (hκ : 0 ≤ κ) (hs : 0 ≤ s) (P : Finset V) (hPS : P ⊆ S)
    (hb : Boundary E S P (z-κ*sz P) (q-s*sz P)) :
    ∃ A, Leaves E S P a κ s z q A := by
  classical
  have hc : 0 ≤ 2*sz S*κ+2*s := by have := size_nn S; positivity
  have hpen := mul_nonneg hc (potential_nn P)
  by_cases hsmall : sz P < a
  · refine ⟨∅, ?_, ?_, ?_, ?_⟩
    · simp
    · simp
    · simpa using size_nn P
    · simp only [sum_empty, zero_add]; linarith only [hpen, (inc_le_prod E P P).trans
        (mul_le_mul_of_nonneg_right hsmall.le (size_nn P))]
  by_cases hcut : Cut E P κ s
  · refine ⟨{P}, ?_, ?_, by simp, ?_⟩
    · simpa only [mem_singleton, forall_eq] using And.intro (Subset.rfl : P ⊆ P)
        ⟨le_of_not_gt hsmall, hcut, hb.mono (sub_le_self _ (mul_nonneg hκ (size_nn _)))
          (sub_le_self _ (mul_nonneg hs (size_nn _)))⟩
    · simp
    · simp only [sum_singleton]; linarith only [hpen, mul_nonneg ha.le (size_nn P)]
  unfold Cut ElementaryBucketSampling.CutOn at hcut
  push Not at hcut
  obtain ⟨X,hXP,W,hWP,hX,hhalf,hW,hcross⟩ := hcut
  let R := P \ (X ∪ W)
  let B := W \ X
  have hRP : R ⊆ P := sdiff_subset
  have hXR : Disjoint X R := disjoint_left.mpr fun _ hx hr => (mem_sdiff.mp hr).2 (mem_union_left _ hx)
  have hBX : B ⊆ S \ X := fun _ hb => mem_sdiff.mpr ⟨hPS (hWP (mem_sdiff.mp hb).1),(mem_sdiff.mp hb).2⟩
  have hBR : B ⊆ S \ R := fun _ hb => mem_sdiff.mpr ⟨hPS (hWP (mem_sdiff.mp hb).1),fun hr =>
    (mem_sdiff.mp hr).2 (mem_union_right _ (mem_sdiff.mp hb).1)⟩
  have hcov : P ⊆ (X ∪ R) ∪ B := by
    intro x hx; simp only [mem_union, mem_sdiff, R, B]; tauto
  have hXRp : X ∪ R ⊆ P := union_subset hXP hRP
  have hadd : X.card + R.card ≤ P.card := by
    simpa only [card_union_of_disjoint hXR] using card_le_card hXRp
  have hk : 0 < X.card := card_pos.mpr hX
  have hadd' : sz X + sz R ≤ sz P := by unfold sz ElementaryBucketSampling.sz; exact_mod_cast hadd
  have hhalf' : sz X + sz X ≤ sz P := by unfold sz ElementaryBucketSampling.sz; exact_mod_cast (by omega : X.card + X.card ≤ P.card)
  have hBsz : sz B ≤ κ*sz X := (size_mono (sdiff_subset : B ⊆ W)).trans hW.le
  have hinc : inc E X R ≤ s*sz X := (inc_eq_countTo E P X hRP).le.trans hcross
  have hB₁ : P \ (X ∪ B) ⊆ R := by intro x; simp only [R,B,mem_sdiff,mem_union]; tauto
  have hB₂ : P \ (R ∪ B) ⊆ X := by intro x; simp only [R,B,mem_sdiff,mem_union]; tauto
  have bound (T : Finset V) (hT : T ⊆ P) (hBT : B ⊆ S \ T) (hdec : sz X + sz T ≤ sz P)
      (hinc' : inc E T (P \ (T ∪ B)) ≤ s*sz X) : Boundary E S T (z-κ*sz T) (q-s*sz T) := by
    apply (hb.restrict hT hBT hBsz hinc').mono
    · linarith only [mul_le_mul_of_nonneg_left hdec hκ]
    · linarith only [mul_le_mul_of_nonneg_left hdec hs]
  have hbX := bound X hXP hBX hhalf' ((inc_mono E Subset.rfl hB₁).trans hinc)
  have hbR := bound R hRP hBR hadd' ((inc_mono E Subset.rfl hB₂).trans ((inc_comm E R X).le.trans hinc))
  have hltX : X.card < P.card := by omega
  have hltR : R.card < P.card := by omega
  obtain ⟨A, hA⟩ := partition E S ha hκ hs X (hXP.trans hPS) hbX
  obtain ⟨G, hG⟩ := partition E S ha hκ hs R (hRP.trans hPS) hbR
  have hAG {K H : Finset V} (hk : K ∈ A) (hh : H ∈ G) : Disjoint K H :=
    hXR.mono (hA.leaf K hk).1 (hG.leaf H hh).1
  have hd : Disjoint A G := by
    apply disjoint_left.mpr; intro K hk hh
    have hem := (disjoint_self_iff_empty _).mp (hAG hk hh)
    have hsz := (hA.leaf K hk).2.1; rw [hem,size_empty] at hsz; linarith
  refine ⟨A ∪ G, ?_, ?_, ?_, ?_⟩
  · intro K hK; rcases mem_union.mp hK with h | h
    · exact ⟨(hA.leaf K h).1.trans hXP, (hA.leaf K h).2⟩
    · exact ⟨(hG.leaf K h).1.trans hRP, (hG.leaf K h).2⟩
  · rw [coe_union]; exact hA.disj.union hG.disj fun _ hk _ hh _ => hAG hk hh
  · rw [sum_union hd]; exact (add_le_add hA.mass hG.mass).trans hadd'
  · rw [sum_union hd]
    have hcost : potential X + potential R + sz X ≤ potential P := by
      unfold potential sz ElementaryBucketSampling.sz; exact_mod_cast log_charge hk hhalf hadd
    have hpay := mul_le_mul_of_nonneg_left hcost hc
    have hBpay : 2*sz P*sz B ≤ 2*sz S*(κ*sz X) := by
      exact mul_le_mul (by linarith only [size_mono hPS]) hBsz (size_nn B) (by have := size_nn S; positivity)
    linarith only [energy_remove E hXRp hcov, energy_union E X R, hBpay, hinc,
      hA.energy, hG.energy, mul_le_mul_of_nonneg_left hadd' ha.le, hpay]
termination_by P.card
decreasing_by all_goals first | exact hltX | exact hltR

end
end EG.Hierarchy
