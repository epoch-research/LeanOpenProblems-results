import Mathlib

/-! # Origin-weighted packing on proper marked paths with arbitrary jump lengths -/
namespace Erdos104.FootCharge
open Finset

/-- Suppose disjoint sequences of tokens start inside a window and cannot leave it
until their spatial displacement exceeds their specified charge. Bound the total charge
by the costs of jumps at the *origins* inside that window. The endpoint may be arbitrarily
far outside; no length-clock interpolation or uniform gap bound is needed. -/
theorem exit_charge {ι β X : Type*} [PseudoMetricSpace X] (I : Finset ι) (W : Finset β)
    (tok : ι → ℕ → β) (pos : β → X) (ρ : ι → ℝ) (cost : β → ℝ)
    (hpos : ∀ t ∈ W, 0 ≤ cost t)
    (hinj : ∀ i ∈ I, Function.Injective (tok i))
    (hdis : ∀ i ∈ I, ∀ j ∈ I, ∀ n m, tok i n = tok j m → i = j)
    (hstep : ∀ i ∈ I, ∀ n, tok i n ∈ W → dist (pos (tok i n)) (pos (tok i (n+1))) ≤ cost (tok i n))
    (hclose : ∀ i ∈ I, ∀ n, dist (pos (tok i 0)) (pos (tok i n)) < ρ i → tok i n ∈ W) :
    ∑ i ∈ I, ρ i ≤ ∑ t ∈ W, cost t := by
  classical
  have hout i (hi : i ∈ I) : ∃ n, tok i n ∉ W := by
    by_contra! hn
    have := Finset.card_le_card_of_injOn (s := Finset.range (W.card+1)) (t := W) (tok i)
      (fun n _ => hn _) (hinj i hi).injOn
    simp at this
  let out (i : ι) := if hi : i ∈ I then Nat.find (hout i hi) else 0
  let pre (i : ι) := (range (out i)).image (tok i)
  have prev {i : ι} (hi : i ∈ I) {n : ℕ} (hn : n < out i) : tok i n ∈ W := by
    simp only [out,dif_pos hi] at hn
    exact not_not.mp (Nat.find_min (hout _ hi) hn)
  have hsub {i : ι} (hi : i ∈ I) : pre i ⊆ W := by
    intro t ht; obtain ⟨n,hn,rfl⟩ := mem_image.mp ht; exact prev hi (mem_range.mp hn)
  have hpay {i : ι} (hi : i ∈ I) : ρ i ≤ ∑ t ∈ pre i, cost t := by
    have ho : tok i (out i) ∉ W := by simpa [out,hi] using Nat.find_spec (hout i hi)
    have hd : ρ i ≤ dist (pos (tok i 0)) (pos (tok i (out i))) := le_of_not_gt (ho ∘ hclose _ hi _)
    calc
      ρ i ≤ dist (pos (tok i 0)) (pos (tok i (out i))) := hd
      _ ≤ ∑ n ∈ range (out i), dist (pos (tok i n)) (pos (tok i (n+1))) :=
        dist_le_range_sum_dist (fun n => pos (tok i n)) _
      _ ≤ ∑ n ∈ range (out i), cost (tok i n) := Finset.sum_le_sum fun n hn => hstep _ hi n (prev hi (mem_range.mp hn))
      _ = _ := (Finset.sum_image ((hinj _ hi).injOn)).symm
  have dis : (I:Set ι).PairwiseDisjoint pre := by
    intro i hi j hj hne
    apply Finset.disjoint_left.mpr
    intro t ha hb
    obtain ⟨n,_,h₁⟩ := Finset.mem_image.mp ha
    obtain ⟨m,_,h₂⟩ := Finset.mem_image.mp hb
    exact hne (hdis _ hi _ hj _ _ (h₁.trans h₂.symm))
  calc
    ∑ i ∈ I, ρ i ≤ ∑ i ∈ I, ∑ t ∈ pre i, cost t := Finset.sum_le_sum fun _ hi => hpay hi
    _ = ∑ t ∈ I.biUnion pre, cost t := (sum_biUnion dis).symm
    _ ≤ ∑ t ∈ W, cost t := Finset.sum_le_sum_of_subset_of_nonneg (by
      intro t ht; obtain ⟨i,hi,hit⟩ := mem_biUnion.mp ht; exact hsub hi hit) (fun t ht _ => hpos t ht)

/-- Time labels distinguish *all* visits, even at the same spatial rank. Multiple
orbits of one geometric primary may have distinct strand names. -/
structure Paths (ι β X : Type*) [PseudoMetricSpace X] where
  tok : ι → ℤ → β
  pos : β → X
  inj : ∀ i, Function.Injective (tok i)
  separate : ∀ {i j n m}, tok i n = tok j m → i = j
  cost : β → ℝ
  nonneg : ∀ t, 0 ≤ cost t
  jump_le : ∀ i n, dist (pos (tok i n)) (pos (tok i (n+1))) ≤ cost (tok i n)

/-- Charge any family of strands drawn with varying integral starting times. -/
theorem Paths.charge {ι β X : Type*} [PseudoMetricSpace X] (P : Paths ι β X) (I : Finset ι)
    (W : Finset β) (start : ι → ℤ) (ρ : ι → ℝ)
    (hclose : ∀ i ∈ I, ∀ n : ℕ, dist (P.pos (P.tok i (start i)))
        (P.pos (P.tok i (start i + n))) < ρ i → P.tok i (start i + n) ∈ W) :
    ∑ i ∈ I, ρ i ≤ ∑ t ∈ W, P.cost t := by
  let tok i (n : ℕ) := P.tok i (start i + n)
  apply exit_charge I W tok P.pos ρ P.cost (fun t _ => P.nonneg t)
  · intro i _ n m h
    have := P.inj _ h; omega
  · exact fun _ _ _ _ _ _ h => P.separate h
  · intro i _ n _; simpa [tok,add_assoc] using P.jump_le i (start i + n)
  · simpa [tok] using hclose

section Window
private theorem norm_le_norm_add_dist {X : Type*} [SeminormedAddCommGroup X] (u v : X) :
    ‖u‖ ≤ ‖v‖ + dist u v := by simpa [add_comm] using dist_triangle u v 0
variable {ι β X : Type*} [SeminormedAddCommGroup X] (P : Paths ι β X)

/-- A finite list of tokens containing all marked times in the indicated ball. -/
def Paths.CoversBall (W : Finset β) (R : ℝ) : Prop :=
  ∀ i k, ‖P.pos (P.tok i k)‖ ≤ R → P.tok i k ∈ W

/-- Distinct strands with some mark in the radius-`R` ball each charge `R`
outgoing mark lengths inside the radius-`2R` ball, even for unbounded jumps. -/
theorem Paths.ball_growth (I : Finset ι) (W : Finset β) {R : ℝ} (hW : P.CoversBall W (2*R))
    (hI : ∀ i ∈ I, ∃ k, ‖P.pos (P.tok i k)‖ ≤ R) :
    (I.card : ℝ) * R ≤ ∑ t ∈ W, P.cost t := by
  classical
  let start (i : ι) := if hi : i ∈ I then Classical.choose (hI i hi) else 0
  have hstart {i : ι} (hi : i ∈ I) : ‖P.pos (P.tok i (start i))‖ ≤ R := by
    simpa [start,hi] using Classical.choose_spec (hI i hi)
  have h := P.charge I W start (fun _ => R) (by
    intro i hi n hn; apply hW
    have := norm_le_norm_add_dist (P.pos (P.tok i (start i + n))) (P.pos (P.tok i (start i)))
    rw [dist_comm] at this
    linarith [hstart hi])
  simpa using h

/-- Each strand in the shell with no regular mark time even `(1+γ)` times its
foot radius from the origin charges `γR` to the costs of jumps at *bad* origins
in the radius-`4R` ball. Does not charge any distant endpoint. -/
theorem Paths.bad_feet {γ R : ℝ} (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) (I : Finset ι) (W : Finset β)
    (hW : P.CoversBall W (4*R)) (r : ι → ℝ) (foot : ι → ℤ) (good : β → Prop) [DecidablePred good]
    (shell : ∀ i ∈ I, R ≤ r i ∧ r i ≤ 2*R)
    (foot_eq : ∀ i ∈ I, ‖P.pos (P.tok i (foot i))‖ = r i)
    (no_near : ∀ i ∈ I, ¬ ∃ k, ‖P.pos (P.tok i k)‖ ≤ (1+γ)*r i ∧ good (P.tok i k)) :
    (I.card : ℝ) * (γ*R) ≤ ∑ t ∈ W, if good t then 0 else P.cost t := by
  classical
  let bad := W.filter (fun t => ¬good t)
  have h := P.charge I bad foot (fun _ => γ*R) (by
    intro i hi n hn
    have hr0 : 0 ≤ r i := (foot_eq i hi) ▸ norm_nonneg _
    have hn' : ‖P.pos (P.tok i (foot i+n))‖ ≤ (1+γ)*r i := by
      have hh := norm_le_norm_add_dist (P.pos (P.tok i (foot i+n))) (P.pos (P.tok i (foot i)))
      rw [dist_comm, foot_eq _ hi] at hh
      nlinarith [mul_le_mul_of_nonneg_left (shell _ hi).1 hγ]
    have hR : (1+γ)*r i ≤ 4*R := by nlinarith [mul_le_mul_of_nonneg_right hγ' hr0,(shell _ hi).2]
    exact mem_filter.mpr ⟨hW _ _ (hn'.trans hR), fun hg => (no_near _ hi) ⟨_,hn',hg⟩⟩)
  simpa [bad,Finset.sum_filter] using h

end Window
end Erdos104.FootCharge
