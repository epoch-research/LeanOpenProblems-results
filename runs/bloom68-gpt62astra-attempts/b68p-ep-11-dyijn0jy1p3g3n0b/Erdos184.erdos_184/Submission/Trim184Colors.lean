import Submission.JobDefs
import Submission.Paths184

/-! # Partition into paths avoiding their assigned color

Assign a single unused color to each unordered edge, then apply the path
partition theorem once to each *whole* color class.
-/

namespace EG184.Routing

variable {V : Type*}

private theorem vertex_on_edge {p : List V} (hn : 2 ≤ p.length) {x : V} (hx : x ∈ p) :
    ∃ e ∈ edges p, x ∈ e := by
  induction p with
  | nil => simp at hn
  | cons a l ih =>
    cases l with
    | nil => simp at hn
    | cons b t =>
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨s(x,b), List.mem_cons_self, Sym2.mem_mk_left ..⟩
      cases t with
      | nil =>
        have : x = b := List.mem_singleton.mp hx
        exact ⟨s(a,b), List.mem_cons_self, this ▸ Sym2.mem_mk_right ..⟩
      | cons c t =>
        obtain ⟨e, he, hxe⟩ := ih (by simp) hx
        exact ⟨e, List.mem_cons_of_mem _ he, hxe⟩

private theorem absent_color (lab : V → Label) (e : Sym2 V) :
    ∃ c : Col, ∀ x ∈ e, (lab x).1 ≠ c := by
  have fresh : ∀ i j : Col, ∃ c : Col, i ≠ c ∧ j ≠ c := by decide
  induction e using Sym2.ind with
  | h a b =>
    obtain ⟨c, ha, hb⟩ := fresh (lab a).1 (lab b).1
    refine ⟨c, fun x hx ↦ ?_⟩
    rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption

/-- At most `3 * U.card` clean paths partition the edges, on any ambient vertex type. -/
theorem exists_colored_paths (E : Finset (Sym2 V)) (U : Finset V) (lab : V → Label)
    (hE : proper E) (hU : supported E U) :
    ∃ P : Multiset (Colored V), coloredSum P = E.val ∧ (∀ cp ∈ P, Clean E lab cp) ∧
      P.card ≤ 3 * U.card := by
  classical
  choose tag htag using absent_color lab
  let A (c : Col) := E.filter (tag · = c)
  have tagged (c : Col) : ∃ P : Multiset (Colored V), coloredSum P = (A c).val ∧
      (∀ cp ∈ P, Clean E lab cp) ∧ P.card ≤ U.card := by
    have sub : A c ⊆ E := Finset.filter_subset ..
    obtain ⟨D, hD, hp, hc⟩ := exists_path_partition (A c) U (fun e he ↦ hE e (sub he))
      (fun e he ↦ hU e (sub he))
    change wordSum D = (A c).val at hD
    refine ⟨D.map (Prod.mk c), by simpa only [coloredSum, Multiset.bind_map] using hD, ?_,
      by simpa only [Multiset.card_map] using hc⟩
    intro cp hcp
    obtain ⟨p, hmem, rfl⟩ := Multiset.mem_map.mp hcp
    have edges_in {e : Sym2 V} (he : e ∈ edges p) : e ∈ A c := by
      change e ∈ (A c).val
      rw [← hD]
      exact Multiset.mem_bind.mpr ⟨p, hmem, he⟩
    refine ⟨hp p hmem, fun _ he ↦ sub (edges_in (List.mem_toFinset.mp he)), ?_⟩
    intro x hx
    obtain ⟨e, he, hxe⟩ := vertex_on_edge (hp p hmem).2 hx
    exact (Finset.mem_filter.mp (edges_in he)).2 ▸ htag e x hxe
  obtain ⟨P₀, h₀, g₀, n₀⟩ := tagged 0
  obtain ⟨P₁, h₁, g₁, n₁⟩ := tagged 1
  obtain ⟨P₂, h₂, g₂, n₂⟩ := tagged 2
  refine ⟨P₀ + P₁ + P₂, ?_, ?_, by simp only [Multiset.card_add]; omega⟩
  · simp only [coloredSum, Multiset.add_bind] at h₀ h₁ h₂ ⊢
    rw [h₀, h₁, h₂]
    apply Multiset.ext.mpr
    intro e
    simp only [A, Multiset.count_add, Finset.filter_val, Multiset.count_filter]
    generalize tag e = i
    fin_cases i <;> simp
  · intro cp hm
    rcases Multiset.mem_add.mp hm with hm | hm
    · exact (Multiset.mem_add.mp hm).elim (g₀ cp) (g₁ cp)
    · exact g₂ cp hm

end EG184.Routing
