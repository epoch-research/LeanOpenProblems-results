import Submission.Upper.IntervalFees
import Submission.Upper.IntervalInterface
import Submission.Upper.IntervalTree

/-! # Basic graph data of the original path-of-hubs template

On the whole interval there are no cuts or switched arms. Thus the physical
interval tree on all its represented roles is exactly `Hub.template`. We use
that tree rather than assuming that a count of forward edge slots is exact.
-/

namespace Erdos571.Hub
open Finset SimpleGraph

variable {h k : ℕ} {a : Hubs h → ℕ}

instance decTemplateAdj (a : Hubs h → ℕ) (k : ℕ) : DecidableRel (template a k).Adj := by
  letI (x y : Role a k) : Decidable (forward a k x y) := by
    unfold forward
    exact @instDecidableOr _ _ (@Fintype.decidableExistsFintype _ _ (fun _ ↦ inferInstance) _)
      (@Fintype.decidableExistsFintype _ _ (fun _ ↦
        @Fintype.decidableExistsFintype _ _ (fun _ ↦ inferInstance) _) _)
  intro x y
  exact inferInstanceAs (Decidable (forward a k x y ∨ forward a k y x))

namespace Interval

/-- The inclusive interval of all `h+1` hubs, including for `h=0`. -/
def full (h : ℕ) : Interval h := ⟨0, Fin.last h, Fin.zero_le _⟩

@[simp] theorem full_inside : (full h).inside = univ := by
  ext i; simp [full, Fin.le_last]

@[simp] theorem full_u : (full h).u = h+1 := by simp [u, Hubs]

@[simp] theorem full_z (a : Hubs h → ℕ) : (full h).z a = Fintype.card (Link a) := by
  rw [z_eq, full_inside]
  simp [full, Link, Term, Fintype.card_sigma]

@[simp] theorem full_roles (hk : 2 ≤ k) : (full h).roles (a:=a) hk = univ := by
  apply eq_univ_of_card
  rw [card_roles, full_u, full_z, full_card hk, b]

private theorem not_left_full : ¬(full h).left := Nat.lt_irrefl 0
private theorem not_right_full : ¬(full h).right := Nat.lt_irrefl h

private theorem full_wire_surjective : Function.Surjective ((full h).wire (a:=a)) := by
  rintro (e | t)
  · exact ⟨.inl ⟨e.castSucc, (full h).mem_internal.mpr ⟨Fin.zero_le _, e.isLt⟩⟩, rfl⟩
  · refine ⟨.inr ⟨t, by simp⟩, ?_⟩
    change (full h).termWire t = .inr t
    simp [termWire, switched, both, not_left_full]

/-- On the full interval the physical graph is the original graph, on the
same role type and with its original names. -/
@[simp] theorem full_graph (hk : 2 ≤ k) : (full h).graph (a:=a) hk = template a k := by
  apply le_antisymm ((full h).physical hk)
  have draw {x y} : forward a k x y → (full h).drawn hk x y := by
    rintro (⟨i, rfl, rfl⟩ | ⟨l, j, rfl, rfl⟩)
    · exact Or.inl ⟨⟨i, by simp⟩, rfl, by simp [shortName, not_left_full, not_right_full]⟩
    · obtain ⟨w, rfl⟩ := full_wire_surjective l
      exact Or.inr ⟨w, j, rfl, rfl⟩
  intro x y e
  exact e.elim (Or.inl ∘ draw) (Or.inr ∘ draw)

end Interval

/-- The full short-rooted subdivision, before taking any powers. -/
theorem template_isTree (hk : 2 ≤ k) : (template a k).IsTree := by
  apply (induceUnivIso (template a k)).isTree_iff.mp
  have ht := (Interval.full h).isTree (a:=a) hk
  change (((Interval.full h).graph (a:=a) hk).induce (↑((Interval.full h).roles (a:=a) hk) : Set (Role a k))).IsTree at ht
  rwa [Interval.full_graph, Interval.full_roles hk, coe_univ] at ht

private lemma not_forward_root (r : Root a) (y : Role a k) : ¬ forward a k (.inl r) y := by
  rintro (⟨_, eq, _⟩ | ⟨l, j, eq, _⟩)
  · cases eq
  · by_cases hj : j.val = 0 <;> simp [atPos, hj, j.isLt] at eq

/-- In fact every forward edge starts at a private vertex. -/
theorem template_independent (r s : Root a) : ¬ (template a k).Adj (.inl r) (.inl s) :=
  fun e ↦ e.elim (not_forward_root r _) (not_forward_root s _)

theorem template_bipartite (hk : 2 ≤ k) : (template a k).IsBipartite :=
  (template_isTree hk).isBipartite

theorem template_no_isolates (hk : 2 ≤ k) : ∀ x, ∃ y, (template a k).Adj x y := by
  let : Nontrivial (Role a k) := ⟨⟨short 0, hub 0, Sum.inl_ne_inr⟩⟩
  exact (template_isTree hk).connected.preconnected.exists_adj_of_nontrivial

/-- The budget `Interval.b a k = k * card (Link a) + (h+1)` counts actual
undirected edges. This is independent of the choice of edge-set `Fintype`. -/
theorem template_edges [Fintype (template a k).edgeSet] (hk : 2 ≤ k) :
    (template a k).edgeFinset.card = Interval.b a k :=
  Nat.add_right_cancel ((template_isTree hk).card_edgeFinset.trans (Interval.full_card hk))

theorem card_inner (a : Hubs h → ℕ) (k : ℕ) :
    Fintype.card (Inner a k) = (k-1) * Fintype.card (Link a) + (h+1) := by
  simp only [Inner, Hubs, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring

theorem card_root (a : Hubs h → ℕ) : Fintype.card (Root a) = Fintype.card (Link a) + 1 := by
  simp only [Root, Link, Hubs, Fintype.card_sum, Fintype.card_fin]; omega

end Erdos571.Hub
