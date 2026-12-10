import Submission.Proof.TagBank20

/-! Uniform dyadic Selberg-model gain from two independently narrow aligned shelves. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.Shell20

open Finset
open scoped Classical
noncomputable section

/-- Additional squarefree support above the square-root level. -/
def extra (R V : ℕ) (A E : Finset ℕ) (U : ℕ) := (Ioc R V).filter (Admit A E U R)

def totMass (S : Finset ℕ) := ∑ d∈S, ((d.totient:ℕ):ℝ)⁻¹

namespace Bank
variable {ι : Type*} [Fintype ι] (B : Bank ι)

lemma dyad_gain {X U R : ℕ} {E : Finset ℕ} (a : ι) (hx : 0<X)
    (hE : Disjoint B.tags E) (htag : ∀ p∈B.tags, p≤R) (hur : U≤R) (hN : ∀ f, B.prodTag f ≤ X)
    (hU : ∀ f, 2*(X/B.prodTag f)≤U) (hs : ∑ p∈B.tags, (p:ℝ)⁻¹ ≤ 1/200) :
    B.mass/160 ≤ totMass (dyad X (B.shelf a) E U R) := by
  let S := dyad X (B.shelf a) E U R
  have hp : (0:ℝ)<2*X := by positivity
  calc
    _ ≤ (S.card:ℝ)/(2*X) := (le_div_iff₀ hp).mpr (by linarith [B.tag_count a hE htag hur hN hU hs])
    _ = ∑ _d∈S, (2*(X:ℝ))⁻¹ := by simp [div_eq_mul_inv]
    _ ≤ _ := sum_le_sum fun d hd ↦ by
      obtain ⟨l,u⟩ := mem_Ioc.mp (mem_filter.mp hd).1
      exact inv_anti₀ (by exact_mod_cast (Nat.totient_pos.mpr (hx.trans l))) (by exact_mod_cast (Nat.totient_le d).trans u)

/-- In `(R,V]`, the support of the tagged radius extension contributes at least
`n/160` times the product of the shelf harmonic masses, for any `n` full dyads. -/
theorem extension_gain {R U V n : ℕ} {E : Finset ℕ} (a : ι) (hr : 0<R) (hV : 2^n*R≤V)
    (hE : Disjoint B.tags E) (htag : ∀ p∈B.tags, p≤R) (hur : U≤R) (hN : ∀ f, B.prodTag f≤R)
    (hU : ∀ f, 2*(V/B.prodTag f)≤U) (hs : ∑ p∈B.tags, (p:ℝ)⁻¹ ≤ 1/200) :
    n*(B.mass/160) ≤ totMass (extra R V (B.shelf a) E U) := by
  let x (i : ℕ) := 2^i*R
  let D (i : ℕ) := dyad (x i) (B.shelf a) E U R
  have mono : Monotone x := fun i j hij ↦ Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hij)
  have hrx (i) : R≤x i := by simpa [x] using mono (Nat.zero_le i)
  have xmax {i} (hi : i≤n) : x i≤V := (mono hi).trans hV
  have hsucc (i) : 2*x i=x (i+1) := by simp [x,pow_succ]; ring
  have fstep (i) (hi : i∈range n) : B.mass/160 ≤ totMass (D i) := by
    exact B.dyad_gain a (hr.trans_le (hrx i)) hE htag hur (fun f ↦ (hN f).trans (hrx i))
      (fun f ↦ (Nat.mul_le_mul_left 2 (Nat.div_le_div_right (xmax (mem_range.mp hi).le))).trans (hU f)) hs
  have tube {i d} (hd : d∈D i) : x i<d ∧ d≤x (i+1) := by
    simpa only [←hsucc] using mem_Ioc.mp (mem_filter.mp hd).1
  have hsub : (range n).biUnion D ⊆ extra R V (B.shelf a) E U := by
    intro d hd; obtain ⟨i,hi,hd⟩ := mem_biUnion.mp hd
    have h := tube hd
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(hrx i).trans_lt h.1, h.2.trans (xmax (mem_range.mp hi))⟩,(mem_filter.mp hd).2⟩
  have hdj : (range n : Set ℕ).PairwiseDisjoint D := by
    intro i _ j _ hij
    exact Finset.disjoint_left.mpr (fun d di dj ↦ hij.elim <| by
      apply le_antisymm <;> by_contra! hh
      · exact (tube dj).2.not_gt ((mono hh).trans_lt (tube di).1)
      · exact (tube di).2.not_gt ((mono hh).trans_lt (tube dj).1))
  calc
    _ = ∑ _i ∈ range n, B.mass/160 := by simp
    _ ≤ ∑ i∈range n, totMass (D i) := sum_le_sum fstep
    _ = totMass ((range n).biUnion D) := (sum_biUnion hdj).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ ↦ by positivity)

end Bank

/-- A sufficient sum of uniformly tiny atoms contains a subcollection whose
weight is between `a` and `a+e`. -/
lemma extract_band {ι : Type*} [DecidableEq ι] {S : Finset ι} (w : ι → ℝ)
    {a e : ℝ} (ha : 0 ≤ a) (he : 0 ≤ e) (hlo : a ≤ ∑ x∈S,w x) (hhi : ∀ x∈S,w x ≤ e) :
    ∃ T ⊆ S, a ≤ ∑ x∈T,w x ∧ ∑ x∈T,w x ≤ a+e := by
  induction S using Finset.induction_on with
  | empty => exact ⟨∅,Subset.rfl,hlo,by simp; linarith⟩
  | insert v s hv ih =>
    by_cases h : a ≤ ∑ x∈s, w x
    · obtain ⟨t,ht,hl,hu⟩ := ih h (fun x hx ↦ hhi _ (mem_insert_of_mem hx))
      exact ⟨t,ht.trans (subset_insert ..),hl,hu⟩
    · exact ⟨_,Subset.rfl,hlo,by rw [sum_insert hv]; linarith [hhi _ (mem_insert_self ..)]⟩

/-- Split a positive harmonic shelf of tiny atoms into any fixed number of
disjoint sectors. All losses depend only on the requested number of sectors. -/
theorem split_band {ι : Type*} [DecidableEq ι] (S : Finset ι) (w : ι → ℝ) (r : ℕ)
    {a e : ℝ} (ha : 0 ≤ a) (he : 0 ≤ e) (hlo : r*(a+e) ≤ ∑ x∈S,w x) (hhi : ∀ x∈S,w x ≤ e) :
    ∃ b : Fin r → Finset ι, (∀ i, b i ⊆ S) ∧ (∀ i, a ≤ ∑ x∈b i, w x ∧ ∑ x∈b i,w x ≤ a+e) ∧
      ∀ ⦃i j⦄, i≠j → Disjoint (b i) (b j) := by
  induction r generalizing S with
  | zero => exact ⟨Fin.elim0,fun i ↦ Fin.elim0 i,fun i ↦ Fin.elim0 i,fun {i} _ _ ↦ Fin.elim0 i⟩
  | succ r ih =>
    have hnr : 0 ≤ (r:ℝ)*(a+e) := by positivity
    obtain ⟨b,hb,hb₁,hb₂⟩ := extract_band w ha he (by push_cast at hlo; linarith : a ≤ ∑ x∈S, w x) hhi
    have hrest : (r:ℝ)*(a+e) ≤ ∑ x∈S\b, w x := by
      have := sum_sdiff hb (f:=w)
      push_cast at hlo; linarith
    obtain ⟨bs,hbs,hn,hd⟩ := ih (S\b) hrest (fun y hy ↦ hhi y (sdiff_subset hy))
    let f : Fin (r+1) → Finset ι := Fin.cons (α:=fun _ ↦ Finset ι) b bs
    refine ⟨f,fun i ↦ Fin.cases hb (fun j ↦ (hbs j).trans sdiff_subset) i, fun i ↦ Fin.cases ⟨hb₁,hb₂⟩ hn i,?_⟩
    intro i j hij
    induction i using Fin.cases <;> induction j using Fin.cases
    · exact (hij rfl).elim
    · exact Finset.disjoint_left.mpr (fun x hx hx' ↦ (mem_sdiff.mp (hbs _ hx')).2 hx)
    · exact Finset.disjoint_left.mpr (fun x hx hx' ↦ (mem_sdiff.mp (hbs _ hx)).2 hx')
    · exact hd (fun h ↦ hij (congrArg Fin.succ h))

end
end Erdos970.Shell20
