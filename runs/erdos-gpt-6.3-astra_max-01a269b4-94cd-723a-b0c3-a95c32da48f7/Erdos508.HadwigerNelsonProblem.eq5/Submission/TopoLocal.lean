import Submission.TopoFlux

/-!
# Localization of the flux

The triple set is totally disconnected. Consequently we can split a cutoff
along an open cover of its support on that set, or replace it by a cutoff
supported in any prescribed neighborhood of this support.
-/

open Set Filter Topology
namespace HN.Topo.Lab

variable (D : Lab)

theorem cut_between {A U : Set ℂ} (ha : IsClosed A) (hu : IsOpen U) (hs : A ⊆ U) :
    ∃ f, D.Cut f ∧ (∀ x ∈ A, f x = 1) ∧ ∀ x ∉ U, ∀ᶠ y in 𝓝 x, f y = 0 := by
  refine cutoff D.compact_T ha hu hs ?_
  intro L hc hL x hx hxa y hy
  have he := D.thin L (fun _ hz ↦ (hL hz).2) hc hy hx
  exact he.symm ▸ hs hxa

/-- The flux of a fixed weight vanishes on `U` if it vanishes when tested by
any cutoff supported there on the triple set. -/
def Null (w : Weights) (U : Set ℂ) : Prop :=
  ∀ f, D.Cut f → D.spot f ⊆ U → D.Vanishes w f

variable {D} {w : Weights} {U V : Set ℂ}

lemma Null.union (h₁ : D.Null w U) (h₂ : D.Null w V) (ho₁ : IsOpen U) (ho₂ : IsOpen V) :
    D.Null w (U ∪ V) := by
  intro f hf hs
  have ha : D.spot f \ V ⊆ U := fun _ hx ↦ (hs hx.1).resolve_right hx.2
  obtain ⟨g, hg, hg₁, hg₀⟩ := D.cut_between (hf.compact_spot.isClosed.sdiff ho₂) ho₁ ha
  apply Vanishes.of_sub_cut (g := f * g)
  · apply h₂ _ (hf.sub (hf.mul hg))
    intro x hx
    by_contra hn
    apply hx.2
    by_cases he : f x = 0
    · simp [he]
    · simp [hg₁ x ⟨⟨hx.1, he⟩, hn⟩]
  · apply h₁ _ (hf.mul hg)
    intro x hx
    by_contra hn
    exact hx.2 (by simp [(hg₀ x hn).self_of_nhds])

/-- Vanishing on an open cover implies vanishing on the covered set. Only a
finite subcover is used for each test, so the eventual assertions glue. -/
lemma Valid.glue (hw : D.Valid w)
    (h : ∀ x ∈ U, x ∈ D.T → ∃ V, IsOpen V ∧ x ∈ V ∧ D.Null w V) : D.Null w U := by
  intro f hf hs
  have hcover : ∃ V, IsOpen V ∧ D.spot f ⊆ V ∧ D.Null w V := by
    refine hf.compact_spot.induction_on
      (p := fun K ↦ ∃ V, IsOpen V ∧ K ⊆ V ∧ D.Null w V) ?_ ?_ ?_ ?_
    · refine ⟨∅, isOpen_empty, Subset.rfl, ?_⟩
      intro g hg hg₀
      exact hw.vanish_gradient hg fun _ hx ↦ (hg₀ hx).elim
    · rintro K L hKL ⟨V, ho, hL, hV⟩
      exact ⟨V, ho, hKL.trans hL, hV⟩
    · rintro K L ⟨V, ho, hK, hV⟩ ⟨W, ho', hL, hW⟩
      exact ⟨V ∪ W, ho.union ho', union_subset_union hK hL, hV.union hW ho ho'⟩
    · intro x hx
      obtain ⟨V, ho, hV, hv⟩ := h x (hs hx) hx.1
      exact ⟨V, mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hV), V, ho, Subset.rfl, hv⟩
  obtain ⟨V, -, hV, hv⟩ := hcover
  exact hv f hf hV

/-- To prove vanishing on `U`, one may assume the cutoff vanishes in a
neighborhood of every point outside `U`. -/
lemma Valid.truncate (hw : D.Valid w) (ho : IsOpen U)
    (h : ∀ f, D.Cut f → (∀ x ∉ U, ∀ᶠ y in 𝓝 x, f y = 0) → D.Vanishes w f) : D.Null w U := by
  intro f hf hs
  obtain ⟨g, hg, hg₁, hg₀⟩ := D.cut_between hf.compact_spot.isClosed ho hs
  apply Vanishes.of_sub_cut (g := f * g)
  · apply hw.vanish_gradient (hf.sub (hf.mul hg))
    intro x hx
    exfalso
    apply hx.2
    by_cases he : f x = 0
    · simp [he]
    · simp [hg₁ x ⟨hx.1, he⟩]
  · apply h _ (hf.mul hg)
    intro x hx
    filter_upwards [hg₀ x hx] with y hy using by simp [hy]

/-- A common potential is only needed away from the triple set: the cutoff is
locally constant on it, and can be taken to change only inside `U`. -/
lemma Valid.null_off_triple (hw : D.Valid w) (ho : IsOpen U) (hi : U ⊆ inside)
    (p : C → ℤ) (h : ∀ x ∈ U, x ∉ triple D.S → D.Gradient w x p) : D.Null w U := by
  apply hw.truncate ho
  intro f hf hf₀
  apply hw.vanish_jump (fun x hx ↦ (hf₀ x (fun hU ↦ hx (hi hU))).self_of_nhds) p
  intro x hx hn
  apply h x
  · by_contra he
    have hz := hf₀ x he
    exact hn (hz.mono fun _ hy ↦ hy.trans hz.self_of_nhds.symm)
  · exact fun ht ↦ hn (hf x ⟨hx, ht⟩)

lemma Valid.null_near_gradient (hw : D.Valid w) {x : ℂ} (hx : x ∈ square) {p : C → ℤ}
    (hp : D.Gradient w x p) : ∃ U, IsOpen U ∧ x ∈ U ∧ D.Null w U := by
  obtain ⟨U, hs, ho, hU⟩ := mem_nhds_iff.mp (hw.gradient_near hx hp)
  refine ⟨U, ho, hU, ?_⟩
  intro f hf h
  exact hw.vanish_gradient hf fun _ hz ↦ ⟨p, hs (h hz)⟩

end HN.Topo.Lab
