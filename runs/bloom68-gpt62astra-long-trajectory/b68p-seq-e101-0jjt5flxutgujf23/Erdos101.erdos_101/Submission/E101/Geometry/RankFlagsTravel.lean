import Submission.E101.Geometry.RankFlagsBasic

/-!
# Rank travel paid by physical flags on one wire

On a closed segment of a wire, every bank label whose weak comparison
changes ties the wire somewhere on that segment. It cannot be the wire
itself. Its tie is a physical flag of the *moving* wire, even when several
partners meet at the same time. The physical cap bounds every fiber by four.
This proves the bounded-step estimate also for travel backwards in time,
for ranks at ties, and for non-vertex endpoints on the last ray.
-/

namespace E101
noncomputable section
open Finset
open scoped Classical

variable {W R : Type*} [Fintype W] {D : FourDiagram W R}
variable {n m : ℕ} {aLo aHi bLo bHi : ℝ} {A : WireBank n aLo aHi} {B : WireBank m bLo bHi}

namespace FourDiagram
variable (D)

/-- Flags of the named wire on the **closed** segment in either time order. -/
def flagsAlong (w : W) (s t : ℝ) : Finset (W × (ℝ × ℝ)) :=
  D.vertexFlags.filter fun f => f.1 = w ∧ f.2.1 ∈ Set.uIcc s t

/-- Same segment, omitting the terminal point (possibly not a vertex). -/
def flagsBefore (w : W) (s t : ℝ) : Finset (W × (ℝ × ℝ)) :=
  (D.flagsAlong w s t).filter fun f => f.2.1 ≠ t

@[simp] theorem mem_flagsAlong {w : W} {s t : ℝ} {f : W × (ℝ × ℝ)} : f ∈ D.flagsAlong w s t ↔
    f ∈ D.vertexFlags ∧ f.1 = w ∧ f.2.1 ∈ Set.uIcc s t := mem_filter

@[simp] theorem mem_flagsBefore {w : W} {s t : ℝ} {f : W × (ℝ × ℝ)} : f ∈ D.flagsBefore w s t ↔
    f ∈ D.flagsAlong w s t ∧ f.2.1 ≠ t := mem_filter

theorem flagsAlong_comm (w : W) (s t : ℝ) : D.flagsAlong w s t = D.flagsAlong w t s := by
  simp only [flagsAlong, Set.uIcc_comm s t]

/-- Omitting the terminal point costs at most one flag, not one per partner. -/
theorem card_flagsAlong_le (w : W) (s t : ℝ) :
    (D.flagsAlong w s t).card ≤ (D.flagsBefore w s t).card + 1 := by
  apply le_trans (card_le_card (t := insert (w, D.wirePoint w t) (D.flagsBefore w s t)) ?_) (card_insert_le ..)
  intro ⟨v,z⟩ hf
  obtain ⟨he,rfl,ht⟩ := mem_filter.mp hf
  by_cases hz : z.1 = t
  · exact mem_insert.mpr (Or.inl (Prod.ext rfl (hz ▸ (D.mem_vertexFlags.mp he).1.symm)))
  · exact mem_insert_of_mem (mem_filter.mpr ⟨hf,hz⟩)

end FourDiagram

namespace WireBank

/-- One-sided difference of the actual weak counts on a closed segment. -/
theorem InDiagram.countLE_travel (I : A.InDiagram D) (w : W) (s t : ℝ) :
    A.countLE t (D.wirePoint w t).2 ≤ A.countLE s (D.wirePoint w s).2 + 4*(D.flagsAlong w s t).card := by
  let below (u : ℝ) := univ.filter fun i => A.height i u ≤ (D.wirePoint w u).2
  let tied (f : W × (ℝ × ℝ)) := univ.filter fun i => A.height i f.2.1 = f.2.2
  let F := D.flagsAlong w s t
  have cover : below t ⊆ below s ∪ F.biUnion tied := by
    intro i hi
    by_cases hs : A.height i s ≤ (D.wirePoint w s).2
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hs⟩)
    have hne : I.label i ≠ w := by
      intro he
      exact hs ((I.height_eq i s).trans (by rw [he])).le
    let g (u : ℝ) := A.height i u - (D.wirePoint w u).2
    have hc : Continuous g := by dsimp [g,height,FourDiagram.wirePoint]; fun_prop
    have hzero : 0 ∈ Set.uIcc (g s) (g t) :=
      Set.mem_uIcc_of_ge (sub_nonpos.mpr (mem_filter.mp hi).2) (sub_nonneg.mpr (le_of_not_ge hs))
    obtain ⟨u,hu,he⟩ := intermediate_value_uIcc hc.continuousOn hzero
    have eqn : A.height i u = (D.wirePoint w u).2 := sub_eq_zero.mp he
    have flag : (w, D.wirePoint w u) ∈ D.vertexFlags := D.mem_vertexFlags.mpr
      ⟨rfl,I.label i,hne,Prod.ext rfl ((I.height_eq i u).symm.trans eqn)⟩
    exact mem_union_right _ (mem_biUnion.mpr ⟨(w,D.wirePoint w u),
      mem_filter.mpr ⟨flag,rfl,hu⟩,mem_filter.mpr ⟨mem_univ _,eqn⟩⟩)
  have cost : (F.biUnion tied).card ≤ 4*F.card := calc
    _ ≤ ∑ f ∈ F, (tied f).card := card_biUnion_le
    _ ≤ ∑ _ ∈ F, 4 := sum_le_sum fun f _ => I.card_tied_le f.2
    _ = _ := by simp [mul_comm]
  exact (card_le_card cover).trans ((card_union_le ..).trans (Nat.add_le_add_left cost _))

/-- The absolute change in a zero-based knot (also translated by `o`).
Clamping `countLE - 1` at zero can only decrease the change. -/
theorem InDiagram.upperKnot_travel (I : A.InDiagram D) (w : W) (s t : ℝ) (o : ℕ) :
    Nat.dist (o + (A.upperKnot (D.wirePoint w s)).val) (o + (A.upperKnot (D.wirePoint w t)).val) ≤
      4*(D.flagsAlong w s t).card := by
  have h := I.countLE_travel w s t
  have h' := I.countLE_travel w t s
  rw [D.flagsAlong_comm w t s] at h'
  change Nat.dist (o + (A.countLE s _ - 1)) (o + (A.countLE t _ - 1)) ≤ _
  unfold Nat.dist
  omega

/-- One finite bank is strictly on one side in slope of the traveling wire. -/
def OneSided (A : WireBank n aLo aHi) (v : ℝ) : Prop :=
  (∀ i, A.slope i < v) ∨ (∀ i, v < A.slope i)

/-- In particular the separated slow/fast chart needs no classification of
non-bank witnesses (e.g. from the third and fourth ports). -/
theorem oneSided_or_of_gap (A : WireBank n aLo aHi) (B : WireBank m bLo bHi)
    (gap : aHi < bLo) (v : ℝ) : A.OneSided v ∨ B.OneSided v := by
  rcases lt_or_ge aHi v with h | h
  · exact Or.inl (Or.inl fun i => (A.slope_mem i).2.trans_lt h)
  · exact Or.inr (Or.inr fun i => (h.trans_lt gap).trans_le (B.slope_mem i).1)

/-- At some finite time on the forward or backward ray the count is full.
Here `n` is the last knot, so this is the upper knot `n`, not `n+1`.
No asymptotic rank or extrapolation through padding is needed. -/
theorem OneSided.exists_full_knot {w : W} (side : A.OneSided (D.vel w)) :
    ∃ t : ℝ, (A.upperKnot (D.wirePoint w t)).val = n := by
  let τ (i : Fin (n+1)) := (A.offset i - D.off w) / (D.vel w - A.slope i)
  suffices ∃ t : ℝ, ∀ i, A.height i t ≤ (D.wirePoint w t).2 by
    obtain ⟨t,ht⟩ := this
    refine ⟨t, ?_⟩
    change A.countLE t (D.wirePoint w t).2 - 1 = n
    simp [countLE,ht]
  rcases side with h | h
  · obtain ⟨t,ht⟩ := (Set.finite_range τ).bddAbove
    refine ⟨t,fun i => ?_⟩
    have he := (div_le_iff₀ (sub_pos.mpr (h i))).mp (ht (Set.mem_range_self i))
    dsimp only [height,FourDiagram.wirePoint]; linarith only [he]
  · obtain ⟨t,ht⟩ := (Set.finite_range τ).bddBelow
    refine ⟨t,fun i => ?_⟩
    have he := (le_div_iff_of_neg (sub_neg.mpr (h i))).mp (ht (Set.mem_range_self i))
    dsimp only [height,FourDiagram.wirePoint]; linarith only [he]

end WireBank

namespace FourDiagram

/-- Sup norm of the actual shifted address difference. -/
theorem address_travel (I : A.InDiagram D) (J : B.InDiagram D) (o : ℕ × ℕ) (w : W) (s t : ℝ) :
    let p := o + A.knotAddress B (D.wirePoint w s)
    let q := o + A.knotAddress B (D.wirePoint w t)
    max (Nat.dist p.1 q.1) (Nat.dist p.2 q.2) ≤ 4*(D.flagsAlong w s t).card :=
  max_le (I.upperKnot_travel w s t o.1) (J.upperKnot_travel w s t o.2)

/-- In particular from a vertex to a consecutive vertex, or out along the
last ray, the step including endpoint ties costs at most eight. -/
theorem address_step (I : A.InDiagram D) (J : B.InDiagram D) (o : ℕ × ℕ) (w : W) (s t : ℝ)
    (step : (D.flagsBefore w s t).card ≤ 1) :
    let p := o + A.knotAddress B (D.wirePoint w s)
    let q := o + A.knotAddress B (D.wirePoint w t)
    max (Nat.dist p.1 q.1) (Nat.dist p.2 q.2) ≤ 8 := by
  apply (address_travel I J o w s t).trans
  have := D.card_flagsAlong_le w s t; omega

end FourDiagram
end
end E101
