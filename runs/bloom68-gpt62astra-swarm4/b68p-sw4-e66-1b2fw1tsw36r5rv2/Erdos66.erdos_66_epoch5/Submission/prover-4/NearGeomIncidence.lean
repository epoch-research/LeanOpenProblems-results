import Submission.NearGeomDegree

/-! Passing from directional degrees to total degree without a factor two.
On the same stage one must keep only one copy of an edge and its reversal. -/
noncomputable section
namespace Erdos66.Geom.Layout
open Finset

def incidences (A : Layout) (s t : ℕ) (X : Finset (ℕ × ℕ)) (v : Key) := by
  classical exact X.filter fun z => A.keyAt s z.1 = v ∨ A.keyAt t z.2 = v

/-- Can be enforced by ordering *keys* on nonloops, which does not cost signature entropy. -/
def NoTwins (X : Finset (ℕ × ℕ)) := ∀ z ∈ X, z.swap ∈ X → z=z.swap

open Classical in
private lemma incidences_of_sides {A : Layout} {s t B : ℕ} {X Y : Finset (ℕ × ℕ)}
    (hX : X ⊆ Y) (hrev : s=t → ∀ z ∈ Y, z.swap ∈ Y) (hh : s=t → NoTwins X) (v : Key)
    (hl : (Y.filter (fun z => A.keyAt s z.1=v)).card ≤ B)
    (hr : (Y.filter (fun z => A.keyAt t z.2=v)).card ≤ B) : (A.incidences s t X v).card ≤ B := by
  by_cases st : s=t
  · subst t
    let turn := fun z : ℕ × ℕ => if A.keyAt s z.1=v then z else z.swap
    apply (card_le_card_of_injOn turn ?_ ?_).trans hl
    · intro z hz; obtain ⟨hx,he⟩ := mem_filter.mp hz
      dsimp only [turn]; split
      · rename_i hv; exact mem_filter.mpr ⟨hX hx,hv⟩
      · rename_i hv; exact mem_filter.mpr ⟨hrev rfl _ (hX hx),he.resolve_left hv⟩
    · intro z hz w hw h
      have hz' := (mem_filter.mp hz).1; have hw' := (mem_filter.mp hw).1
      dsimp only [turn] at h
      split at h <;> split at h
      · exact h
      · rw [h] at hz'; exact h.trans (hh rfl w hw' hz').symm
      · rw [←h] at hw'; exact (hh rfl z hz' hw').trans h
      · exact Prod.swap_injective h
  · by_cases sv : s=v.stage
    · apply (card_le_card ?_).trans hl
      intro z hz; obtain ⟨hx,he⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨hX hx,he.resolve_right (fun h => st (sv.trans (congrArg Key.stage h).symm))⟩
    · apply (card_le_card ?_).trans hr
      intro z hz; obtain ⟨hx,he⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨hX hx,he.resolve_left (fun h => sv (congrArg Key.stage h))⟩

theorem incidences_degree {A : Layout} {s t n : ℕ} (h : A.Near s t) (hb : A.CellDegree 4)
    {X : Finset (ℕ × ℕ)} (hX : X ⊆ A.edges s t n) (hh : s=t → NoTwins X) (v : Key) :
    (A.incidences s t X v).card ≤ 4^(min (A.hi s) (A.hi t)-max (A.lo s) (A.lo t)) := by
  classical
  refine incidences_of_sides hX (fun st z hz => ?_) hh v ((left_degree h hb v).trans ?_)
    ((right_degree h hb v).trans ?_)
  · subst t; exact swap_edges.mpr hz
  · exact Nat.pow_le_pow_right (by decide) h.hidden_count
  · apply Nat.pow_le_pow_right (by decide)
    simpa only [min_comm,max_comm] using h.symm.hidden_count

theorem good_incidences_degree {A : Layout} {s t n : ℕ} (h : A.Near s t)
    {X : Finset (ℕ × ℕ)} (hX : X ⊆ A.goodEdges s t n) (hh : s=t → NoTwins X) (v : Key) :
    (A.incidences s t X v).card ≤ 1 := by
  classical
  apply incidences_of_sides hX _ hh v (left_good_degree h v) (right_good_degree h v)
  rintro rfl z hz; obtain ⟨he,hg⟩ := A.mem_goodEdges.mp hz
  exact A.mem_goodEdges.mpr ⟨swap_edges.mpr he,swap_good.mpr hg⟩
end Erdos66.Geom.Layout
