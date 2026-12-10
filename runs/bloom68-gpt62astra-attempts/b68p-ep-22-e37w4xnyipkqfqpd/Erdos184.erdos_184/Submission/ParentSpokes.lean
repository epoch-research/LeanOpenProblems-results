import Submission.ParentSampling
import Submission.ClosureAssemble

/-! # Parent spoke lists

Use the internal candidate row on `C` and the inherited row on `Y`.
The incoming loads add, while only the internal rows matter for forbidding
opposite uses of a reservoir-to-reservoir edge.
-/
namespace EG.Parent
noncomputable section
open Finset Hierarchy Closure
variable {V : Type*} [DecidableEq V]

/-- All senders are tested on a single row map. `T` will be `C ∪ Y`. -/
structure Rows (F : Edges V) (C T : Finset V) (L : ℝ) where
  ports : V → Finset V
  valid : ∀ x ∈ T, ports x ⊆ nb F C x
  long : ∀ x ∈ T, listSize L ≤ (ports x).card
  arrivals : ∀ u ∈ C, (T.filter fun x => u ∈ ports x).card ≤ load L
  oriented : ∀ a ∈ C, ∀ b ∈ C, b ∈ ports a → a ∉ ports b

/-- The two load certificates concern different sets of senders. Counting
those senders separately suffices even if they list the very same port. -/
def Rows.ofCandidates {E F : Edges V} {S : Finset V} {L : ℝ} (w : Cluster E S L)
    (hlist : ∀ y ∈ w.Y, w.list y ⊆ nb F w.C y) (p : V → Finset V)
    (hp : ∀ x ∈ w.C, p x ⊆ nb F w.C x ∧ listSize L ≤ (p x).card)
    (hcap : ∀ u ∈ w.C, (w.C.filter fun x => u ∈ p x).card ≤ listCap L)
    (hdir : ∀ x ∈ w.C, ∀ y ∈ p x, x ∉ p y) : Rows F w.C (w.C ∪ w.Y) L := by
  let r (x : V) := if x ∈ w.C then p x else w.list x
  have h (x : V) (hx : x ∈ w.C ∪ w.Y) : r x ⊆ nb F w.C x ∧ listSize L ≤ (r x).card := by
    by_cases hc : x ∈ w.C
    · simpa only [r,if_pos hc] using hp x hc
    · have hy := (mem_union.mp hx).resolve_left hc
      simp only [r,if_neg hc]; exact ⟨hlist x hy,(w.list_card x hy).ge⟩
  refine ⟨r,fun x hx => (h x hx).1,fun x hx => (h x hx).2,?_,?_⟩
  · intro u hu
    have sub : ((w.C ∪ w.Y).filter fun x => u ∈ r x) ⊆
        (w.C.filter fun x => u ∈ p x) ∪ (w.Y.filter fun x => u ∈ w.list x) := by
      intro x hx; obtain ⟨hm,hr⟩ := mem_filter.mp hx
      by_cases hc : x ∈ w.C
      · exact mem_union_left _ (mem_filter.mpr ⟨hc,by simpa only [r,if_pos hc] using hr⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨(mem_union.mp hm).resolve_left hc,by simpa only [r,if_neg hc] using hr⟩)
    exact (card_le_card sub).trans ((card_union_le ..).trans (by
      simpa only [load,two_mul] using Nat.add_le_add (hcap u hu) (w.congestion u hu)))
  · intro a ha b hb; simpa only [r,if_pos ha,if_pos hb] using hdir a ha b

variable {F : Edges V} {C T : Finset V} {L : ℝ} {r : V → Finset V}

/-- `X` is all other vertices, including the entire listed exterior. -/
def Reservoirs.rest (z : Reservoirs F C T r L) := T \ (z.A ∪ z.B)

theorem Reservoirs.split (z : Reservoirs F C T r L) (hc : C ⊆ T) : Split T z.rest z.A z.B := by
  have hsub := union_subset (z.a_sub.trans hc) (z.b_sub.trans hc)
  refine ⟨?_,sdiff_disjoint.mono_right subset_union_left,sdiff_disjoint.mono_right subset_union_right,z.disj⟩
  rw [union_assoc]; exact (sdiff_union_of_subset hsub).symm

/-- Restrict each merged row to its destination reservoir. Dropping senders
or ports can only reduce load, and every possible opposite-direction conflict
would have already been present in two of the internal candidate rows. -/
def Rows.spokes (d : Rows F C T L) (z : Reservoirs F C T d.ports L) (hc : C ⊆ T) :
    Spokes F z.rest z.A z.B 2 (load L) := by
  let h := z.split hc
  have valid {U Q : Finset V} (hU : U ⊆ T) (x : V) (hx : x ∈ U) (u : V) (hu : u ∈ d.ports x ∩ Q) :
      u ∈ Q ∧ s(x,u) ∈ F :=
    ⟨(mem_inter.mp hu).2,(mem_filter.mp (d.valid x (hU hx) (mem_inter.mp hu).1)).2⟩
  have bound {U Q : Finset V} (hU : U ⊆ T) (hQ : Q ⊆ C) (u : V) (hu : u ∈ Q) :
      (U.filter fun x => u ∈ d.ports x ∩ Q).card ≤ load L :=
    (card_le_card (fun x hx => mem_filter.mpr ⟨hU (mem_filter.mp hx).1,(mem_inter.mp (mem_filter.mp hx).2).1⟩)).trans
      (d.arrivals u (hQ hu))
  refine Spokes.ofLists (fun x => d.ports x ∩ z.A) (fun x => d.ports x ∩ z.B)
    (valid h.supportA) (valid h.supportB) ?_ ?_ ?_ (bound h.supportA z.a_sub) (bound h.supportB z.b_sub) ?_
  · intro x hx; have hr := z.rows x (sdiff_subset hx)
    exact ⟨hr.1,(by decide : 2 ≤ 4).trans hr.2⟩
  · exact fun x hx => (by decide : 2 ≤ 4).trans (z.rows x (hc (z.a_sub hx))).2
  · exact fun x hx => (by decide : 2 ≤ 4).trans (z.rows x (hc (z.b_sub hx))).1
  · intro a ha b hb hab hba
    exact d.oriented a (z.a_sub ha) b (z.b_sub hb) (mem_inter.mp hab).1 (mem_inter.mp hba).1

end
end EG.Parent
