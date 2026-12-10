import Submission.Proof.Work1.PairTree
import Submission.Proof.W31.OmitMarker

/-! Local interface from the erased Boolean polynomial of `W31.OmitMarker`
back to actual path hits. No numerical sieve estimates enter. -/
noncomputable section
open scoped Classical
open Finset Pass31
open scoped ArithmeticFunction.Moebius
namespace PairTree1

def tails (D : ℝ) (Z q : ℕ) : Finset (List ℕ) :=
  (State.mk D Z false).paths.filter (fun l => q ∉ l)

/-- Turning off `q` as a hit *inside the new subtree* is exactly deleting
its monomials; the prefix's own `q` hit is not changed. -/
theorem eval_erase (D : ℝ) (Z q : ℕ) (H : ℕ → Prop) :
    eval ⟨D,Z,false⟩ (fun r => r ≠ q ∧ H r) =
      ∑ l ∈ tails D Z q, (-1 : ℝ)^l.length * hits H l := by
  classical
  rw [eval, tails, sum_filter]
  apply sum_congr rfl; intro l _
  by_cases h : q ∈ l
  · have hn : ¬ ∀ r ∈ l, r ≠ q ∧ H r := fun hs => (hs q h).1 rfl
    simp [h, hits, hn]
  · have he : (∀ r ∈ l, r ≠ q ∧ H r) ↔ ∀ r ∈ l, H r :=
      ⟨fun hs r hr => (hs r hr).2, fun hs r hr => ⟨fun e => h (e ▸ hr), hs r hr⟩⟩
    simp only [if_pos h, hits, he]

/-- List mask = nondivisibility mask on the actual path cofactor. -/
theorem tails_eq_filter_dvd (D : ℝ) {Z q : ℕ} (hq : q.Prime) :
    tails D Z q = (State.mk D Z false).paths.filter fun l => ¬ q ∣ l.prod := by
  apply filter_congr
  intro l hl
  simpa only [List.mem_toFinset] using (mem_paths.mp hl).notMem_toFinset_iff_not_dvd_prod hq

theorem sum_tails_product (D : ℝ) {Z q : ℕ} (hq : q.Prime) (f : ℕ → ℝ) :
    (∑ l ∈ tails D Z q, (-1 : ℝ)^l.length * f l.prod) =
      ∑ d ∈ (State.mk D Z false).pathProducts with ¬ q ∣ d, (μ d : ℝ) * f d := by
  rw [tails_eq_filter_dvd D hq, signed_sum_omit_eq_pathProducts]

theorem tails_notMem_left {D : ℝ} {Z q p : ℕ} {l : List ℕ} (hZp : Z ≤ p)
    (hl : l ∈ tails D Z q) : p ∉ l := by
  exact fun hp => (not_lt_of_ge hZp) ((mem_paths.mp (mem_filter.mp hl).1).lt_w _ hp)

/-- A point's full mask is restricted only for the purpose of building a finite hit set. -/
private theorem hits_eq_factors {s : State} {l : List ℕ} (hl : Passes s l) (H : ℕ → Prop) :
    hits H l = if l.prod.primeFactors ⊆ (below s.w).filter H
      then 1 else 0 := by
  classical
  have he : l.prod.primeFactors = l.toFinset := by
    simpa only [List.toFinset_reverse, Nat.toFinset_factors] using
      congrArg List.toFinset hl.eq_reverse_primeFactorsList.symm
  have iff' : (∀ r ∈ l, H r) ↔ l.toFinset ⊆ (below s.w).filter H := by
    refine ⟨fun h r hr => ?_,fun h r hr => (mem_filter.mp (h (List.mem_toFinset.mpr hr))).2⟩
    exact mem_filter.mpr ⟨mem_below.mpr ⟨hl.lt_w _ (List.mem_toFinset.mp hr),
      hl.prime _ (List.mem_toFinset.mp hr)⟩, h _ (List.mem_toFinset.mp hr)⟩
  simp only [hits, he, iff']

/-- The new lower polynomial, with the actual marker `q` artificially not hit,
minorizes survival below `q`, *not* survival below all of `Z` including `q`. -/
theorem masked_le {D : ℝ} {Z q : ℕ} (hD : (Z : ℝ)^2 ≤ D) (hq : q.Prime) (hqZ : q ≤ Z)
    (H : ℕ → Prop) : (∑ l ∈ tails D Z q, (-1 : ℝ)^l.length * hits H l) ≤ survive H q := by
  classical
  let F := (below Z).filter H
  let f (d : ℕ) : ℝ := if d.primeFactors ⊆ F then 1 else 0
  have conv : ∀ l ∈ tails D Z q, hits H l = f l.prod := by
    intro l hl
    exact hits_eq_factors (mem_paths.mp (mem_filter.mp hl).1) H
  calc
    _ = ∑ l ∈ tails D Z q, (-1 : ℝ)^l.length * f l.prod :=
      sum_congr rfl fun l hl => congrArg _ (conv l hl)
    _ = _ := sum_tails_product D hq f
    _ ≤ if Disjoint ((TreeBridge.primesBelow Z).erase q) F then 1 else 0 :=
      TreeBridge.signed_sum_omit_le_sift hD hq F
    _ ≤ survive H q := by
      by_cases h : Disjoint ((TreeBridge.primesBelow Z).erase q) F
      · have hh : ∀ r ∈ below q, ¬ H r := by
          intro r hr hrH
          rcases mem_below.mp hr with ⟨hrq, hrp⟩
          have hrZ : r ∈ TreeBridge.primesBelow Z := TreeBridge.mem_primesBelow.mpr ⟨hrp, hrq.trans_le hqZ⟩
          exact disjoint_left.mp h (mem_erase.mpr ⟨hrq.ne,hrZ⟩) (mem_filter.mpr ⟨hrZ,hrH⟩)
        rw [if_pos h, survive, if_pos hh]
      · rw [if_neg h]; exact survive_nonneg ..

/-- The passed *old* pair is itself a lower state with `q² ≤ E`. -/
theorem square_le_old {s : State} (hσ : s.σ = false) {p q : ℕ} (hp : p ∈ s.kids)
    (hq : q ∈ (s.child p).kids) : (q : ℝ)^2 ≤ (old s p q).E := by
  have hpass : Passes s [p,q] := ⟨hp,hq,trivial⟩
  exact TreeBridge.square_le_endState_of_lower hpass (by simp)
    (by simpa only [endState_cons, endState_nil, child_σ, Bool.not_not] using hσ)

theorem eval_old_le {s : State} (hσ : s.σ = false) {p q : ℕ} (hp : p ∈ s.kids)
    (hq : q ∈ (s.child p).kids) (H : ℕ → Prop) : eval (old s p q) H ≤ survive H q := by
  have hstate : (State.mk (old s p q).E q false) = old s p q := by simp [old, State.child, hσ]
  have ht : tails (old s p q).E q q = (old s p q).paths := by
    rw [tails,hstate,filter_eq_self]
    exact fun _ hl hm => (lt_irrefl q) ((mem_paths.mp hl).lt_w q hm)
  simpa only [ht, eval] using masked_le (square_le_old hσ hp hq) (mem_kids.mp hq).2.1 le_rfl H

end PairTree1
