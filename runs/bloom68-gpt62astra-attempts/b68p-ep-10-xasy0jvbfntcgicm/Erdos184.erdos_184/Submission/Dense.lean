import Submission.Route
import Submission.ClosePaths
import Submission.CloseMatching
import Submission.InSchedule
import Submission.CrossSchedule
import Submission.PaySchedule

/-!
# Purchasing the edges internal to the retained marks

The designated blocks have one common rank. Edges inside a block are
partitioned into bounded-end paths and the paths are closed through the
returns. A batch of crossing edges between two fixed blocks is a matching;
it is bought by one cycle and, for odd batch size, one singleton. The large
gap between the two successive fault thresholds allows all the batches to
use the same return sets.
-/

open SimpleGraph Finset Filter
open scoped Classical
namespace EGSolve
open Pool Hierarchy Sampling
universe u

private lemma targets_disjoint {V : Type*} (G : SimpleGraph V) (T : Finset V)
    {P : Finset (Finset V)} (hP : (P : Set (Finset V)).PairwiseDisjoint id) :
    Disjoint (inside G T P) (across G T P) := by
  rw [SimpleGraph.disjoint_left]
  intro x y h₁ h₂
  obtain ⟨_, _, _, B, hB, hxB, hyB⟩ := h₁
  obtain ⟨⟨_, A, hA, C, hC, hne, hxA, hyC⟩, _, _⟩ := h₂
  exact hne ((eq_of_common_vertex hP hA hB hxA hxB).trans (eq_of_common_vertex hP hB hC hyB hyC))

private lemma target_adj {V : Type*} {G : SimpleGraph V} {T : Finset V}
    {P : Finset (Finset V)} (sub : T ⊆ cover P) {x y} :
    (inside G T P ⊔ across G T P).Adj x y ↔ G.Adj x y ∧ x ∈ T ∧ y ∈ T := by
  constructor
  · rintro (⟨h,hx,hy,_⟩ | ⟨⟨h,_⟩,hx,hy⟩) <;> exact ⟨h,hx,hy⟩
  · rintro ⟨h,hx,hy⟩
    obtain ⟨B,hB,hxB⟩ := mem_cover.mp (sub hx)
    obtain ⟨C,hC,hyC⟩ := mem_cover.mp (sub hy)
    by_cases he : B = C
    · subst C; exact Or.inl ⟨h,hx,hy,B,hB,hxB,hyC⟩
    · exact Or.inr ⟨⟨h,B,hB,C,hC,he,hxB,hyC⟩,hx,hy⟩

private lemma schedule_slack {n old D : ℕ} (sc : Scales n) (rk : RankBounds n old D) :
    200*((Q n)^12+(Q n)^14*old) ≤ D ∧ (Q n)^14*old ≤ n := by
  let q := Q n
  have hq : 10^9 ≤ q := sc.q_large
  have hq1 : 1 ≤ q := by omega
  have ho : 1 ≤ old := (Nat.one_le_pow 20 q (by omega)).trans rk.old_ge
  have h12 : q^12 ≤ q^14*old :=
    (pow_right_mono₀ hq1 (by decide : 12 ≤ 14)).trans (Nat.le_mul_of_pos_right _ ho)
  have h400 : 400 ≤ q^6 := (show 400 ≤ q by omega).trans (Nat.le_pow (by decide))
  have hgap : D = q^20*old := rk.gap
  have h14 : q^14*old ≤ D := hgap ▸ Nat.mul_le_mul_right _ (pow_right_mono₀ hq1 (by decide : 14 ≤ 20))
  change 200*(q^12+q^14*old) ≤ D ∧ q^14*old ≤ n
  constructor
  · calc 200*(q^12+q^14*old) ≤ 400*(q^14*old) := by omega
         _ ≤ q^6*(q^14*old) := Nat.mul_le_mul_right _ h400
         _ = D := by rw [hgap]; ring
  · apply ((h14.trans rk.big_le).trans ?_)
    calc topDegree n ≤ q^12*topDegree n := Nat.le_mul_of_pos_left _ (pow_pos (by omega) _)
         _ ≤ (q^12*topDegree n)^4 := Nat.le_pow (by decide)
         _ ≤ n := sc.tiny

/-- The dense marked kernel input with absolute purchase and retention constant four. -/
theorem dense_input : DenseInput.{u} := by
  classical
  obtain ⟨n₀, h₀⟩ := eventually_atTop.mp dense_sampled_hierarchy.{u}
  refine ⟨4,n₀,by decide,?_⟩
  intro V _ G U hn hu hdegree
  let n := Fintype.card V
  obtain ⟨old,D,P,R,sc,rk,_,blocks,pooled,hkeep⟩ := h₀ n hn G U rfl hu hdegree
  let T := terminals U P R
  have hT : T ⊆ cover P := sdiff_subset.trans inter_subset_right
  have outside {x} (hx : x ∈ T) : x ∉ R := (mem_sdiff.mp hx).2
  have route := canRoute_of_pooled sc pooled
  obtain ⟨a,ha,ha'⟩ := inside_schedule rfl sc blocks (canBuyPaths_of_canRoute route)
  obtain ⟨b,hb,hb'⟩ := across_schedule rfl sc rk blocks (canBuyMatching_of_canRoute route)
  obtain ⟨s,hm,hprice⟩ := a.append b (targets_disjoint G T blocks.pairwise)
  obtain ⟨h1,h2⟩ := schedule_slack sc rk
  have hf : 200*s.m ≤ D := by rw [hm]; exact (Nat.mul_le_mul_left _ (Nat.add_le_add ha hb)).trans h1
  obtain ⟨A,hto,hA,hpaid⟩ := s.pay (fun _ _ he => ((target_adj hT).mp he).1) (fun {_ _} he =>
    ⟨outside ((target_adj hT).mp he).2.1, outside ((target_adj hT).mp he).2.2⟩) hf
  refine ⟨T,A,sdiff_subset.trans inter_subset_left,hkeep,hA,fun {_ _} hx hy he => hto ((target_adj hT).mpr ⟨he,hx,hy⟩),?_⟩
  obtain ⟨F,hF,hd,hc⟩ := hpaid
  refine ⟨F,hF,hd,hc.trans ?_⟩
  rw [hprice]
  change _ ≤ 4*n
  exact (Nat.add_le_add ha' (hb'.trans (Nat.mul_le_mul_left 2 (hb.trans h2)))).trans (by omega)

end EGSolve
