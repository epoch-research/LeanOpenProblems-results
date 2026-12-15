import Submission.Width

/-! ## Tests on the original graph rather than on all its subgraphs -/

open SimpleGraph Finset Filter Asymptotics

namespace Erdos713

variable {q k : ℕ} {G : SimpleGraph (Fin q)} {J : SimpleGraph (Fin k)}
  {α c : ℝ}

open scoped Classical in
private lemma neighbor_of_critical (hJ : Critical J α) (ha : 1 < α) (w : Fin k) :
    ∃ v, J.Adj w v := by
  classical
  have hh : 0 < (J.neighborFinset w).card := by
    rw [card_neighborFinset_eq_degree]
    exact lt_of_lt_of_le (by decide) (hJ.min_degree ha w)
  obtain ⟨v,hv⟩ := card_pos.mp hh
  exact ⟨v,(J.mem_neighborFinset _ _).mp hv⟩

/-- A critical copy meeting the interior of a piece attached at a cut vertex
has an attachment that fits into the same piece. If the cut vertex itself
is missing from the copy, a vertex inside the piece serves as a new root. -/
lemma Critical.pull_piece (hJ : Critical J α) (ha : 1 < α) (f : J.Copy G)
    {x : Fin q} {A : Set (Fin q)} (hA : Arm G x x A)
    {w : Fin k} (hw : f w ∈ A) :
    ∃ (z : Fin k) (B : Set (Fin k)), Arm J z z B ∧ tile J B z z ⊑ tile G A x x := by
  classical
  obtain ⟨z,hz,hx,u,hu,hne⟩ : ∃ z, (f z ∈ A ∨ f z = x) ∧ (∀ i, f i = x → i = z) ∧
      ∃ u, f u ∈ A ∧ u ≠ z := by
    by_cases h : ∃ i, f i = x
    · obtain ⟨z,hz⟩ := h
      refine ⟨z,Or.inr hz,fun i e => f.injective (e.trans hz.symm),w,hw,?_⟩
      rintro rfl
      exact hA.left (hz ▸ hw)
    · obtain ⟨u,hu⟩ := neighbor_of_critical hJ ha w
      refine ⟨w,Or.inl hw,fun i e => (h ⟨i,e⟩).elim,u,?_,hu.ne.symm⟩
      by_contra hn
      exact h ⟨u,or_self_iff.mp (hA.boundary _ hw _ (f.toHom.map_adj hu) hn)⟩
  let B := {i | f i ∈ A ∧ i ≠ z}
  have hz' : z ∉ B := fun h => h.2 rfl
  have hB : Arm J z z B := by
    refine ⟨⟨u,hu,hne⟩,hz',hz',?_⟩
    intro i hi j e hj
    left
    by_contra h
    exact h (hx _ (or_self_iff.mp (hA.boundary _ hi.1 _ (f.toHom.map_adj e)
      (fun he => hj ⟨he,h⟩))))
  refine ⟨z,B,hB,?_⟩
  let p : ↥(B ∪ {z,z}) → ↥(A ∪ {x,x}) := fun i => ⟨f i.val,by
    rcases i.property with h|h
    · exact Or.inl h.1
    · have e : i.val = z := by simpa using h
      rw [e]
      rcases hz with h|h
      · exact Or.inl h
      · simp [h]⟩
  refine ⟨⟨⟨p,?_⟩,?_⟩⟩
  · intro i j h
    exact induce_adj.mpr (f.toHom.map_adj (induce_adj.mp h))
  · intro i j h
    exact Subtype.ext (f.injective (congrArg Subtype.val h))

/-- A vertex in the interior of a piece whose upper bound is incompatible
with an irrational exponent of the whole graph. -/
def Covered (G : SimpleGraph (Fin q)) (v : Fin q) : Prop :=
  ∃ (x : Fin q) (A : Set (Fin q)), v ∈ A ∧ Arm G x x A ∧
    ∃ s t : ℕ, 0 < s ∧ 0 < t ∧ ¬ RequiredWidth G s ∧
      tile G A x x ⊑ completeBipartiteGraph (Fin s) (Fin t)

/-- A counterexample must have a critical copy avoiding *all* covered
vertices simultaneously, even when the pieces overlap. -/
theorem uncovered_reduction (hb : G.IsBipartite) (hα : α ∈ Set.Ico 1 2) (hc : 0 < c)
    (hf : (fun n : ℕ => (extremalNumber n G : ℝ)) ~[atTop]
      (fun n => c * (n : ℝ) ^ α)) (hi : α ∉ Set.range ((↑) : ℚ → ℝ)) :
    ∃ k ≤ q, ∃ J : SimpleGraph (Fin k), Critical J α ∧ Remaining J ∧ WidthTests G J ∧
      ∃ f : J.Copy G, ∀ w, ¬Covered G (f w) := by
  obtain ⟨k,hk,J,hj,ht,hr,hw⟩ := width_reduction hb hα hc hf hi
  obtain ⟨f⟩ := hj
  refine ⟨k,hk,J,ht,hr,hw,f,?_⟩
  rintro w ⟨x,A,ha,hA,s,t,hs,hp,hn,hf'⟩
  have h1 : 1 < α := hα.1.lt_of_ne fun h => hi ⟨1,by push_cast; exact h⟩
  obtain ⟨z,B,hB,hb'⟩ := ht.pull_piece h1 f hA ha
  exact hn (required_width hc hf hi hs
    (ht.arm_exponent h1 hB (Or.inr rfl) hs hp (hb'.trans hf')))

/-- A finite sufficient condition involving just a vertex cover of `G`. -/
theorem rational_of_cover (hb : G.IsBipartite)
    (hcover : ∀ u v, G.Adj u v → Covered G u ∨ Covered G v)
    (hα : α ∈ Set.Ico 1 2) (hc : 0 < c)
    (hf : (fun n : ℕ => (extremalNumber n G : ℝ)) ~[atTop]
      (fun n => c * (n : ℝ) ^ α)) : α ∈ Set.range ((↑) : ℚ → ℝ) := by
  by_contra hi
  obtain ⟨k,_,J,hJ,_,_,f,hf'⟩ := uncovered_reduction hb hα hc hf hi
  have h1 : 1 < α := hα.1.lt_of_ne fun h => hi ⟨1,by push_cast; exact h⟩
  obtain ⟨w⟩ := hJ.nonempty
  obtain ⟨v,e⟩ := neighbor_of_critical hJ h1 w
  exact (hcover _ _ (f.toHom.map_adj e)).elim (hf' w) (hf' v)

open scoped Classical in
/-- The order bound seven need only hold after all covered interiors have
been discarded. The lower witnesses used to discard them can lie anywhere. -/
theorem rational_seven_uncovered (hb : G.IsBipartite)
    (hu : (univ.filter fun w => ¬Covered G w).card ≤ 7)
    (hα : α ∈ Set.Ico 1 2) (hc : 0 < c)
    (hf : (fun n : ℕ => (extremalNumber n G : ℝ)) ~[atTop]
      (fun n => c * (n : ℝ) ^ α)) : α ∈ Set.range ((↑) : ℚ → ℝ) := by
  classical
  by_contra hi
  obtain ⟨k,_,J,_,hr,_,f,hf'⟩ := uncovered_reduction hb hα hc hf hi
  have hk : (univ.image f).card ≤ 7 := by
    refine le_trans (card_le_card ?_) hu
    intro w hw
    obtain ⟨v,_,rfl⟩ := mem_image.mp hw
    exact mem_filter.mpr ⟨mem_univ _,hf' v⟩
  rw [card_image_of_injective (f := (f : Fin k → Fin q)) _ f.injective, card_univ, Fintype.card_fin] at hk
  exact (by decide : ¬ (8 : ℕ) ≤ 7) (hr.order.trans hk)

end Erdos713
