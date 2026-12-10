import Submission.Packing

/-!
# Local deletion inside an ambient edge set

The global induction only needs the retirement hypothesis on subgraphs of one
fixed edge set and above one fixed order. Restricting to the closed neighborhood
of the rotation endpoints loses none of their incident edges.
-/

namespace EG.Global
open Finset
variable {V : Type*} [DecidableEq V]
variable {W U X T : Finset V} {E E₀ P : ES V}

/-- The local oracle needed by the induction on subgraphs of `E₀`, at orders at
least `N`. In the biclique-free application its dense premise is impossible. -/
def RetiresAbove (C N : ℕ) (E₀ : ES V) : Prop :=
  ∀ (U : Finset V) (F : ES V) (X : Finset V), F ⊆ E₀ → N ≤ U.card →
    On U F → X ⊆ U → U.card ≤ 4*X.card →
    (∀ x ∈ X, (U.card : ℝ)^(9999/10000 : ℝ) ≤ (nb U F x).card) →
    ∃ P ⊆ F, Pack P (C*U.card) ∧ ∃ T ⊆ X, U.card ≤ 10*T.card ∧
      ∀ x ∈ T, ∀ w, s(x,w) ∈ F → s(x,w) ∈ P

/-- The star of `x` can be deleted at cost at most its current degree. -/
theorem pack_star (h : On W E) (x : V) : ∃ P ⊆ E, Pack P (nb W E x).card ∧
    ∀ w, s(x,w) ∈ E → s(x,w) ∈ P := by
  let P := (nb W E x).image (fun w => s(x,w))
  have hP : P ⊆ E := by
    intro e he
    obtain ⟨w,hw,rfl⟩ := mem_image.mp he
    exact (mem_nb.mp hw).2
  exact ⟨P, hP, (pack_singles (h.subset hP)).mono card_image_le,
    fun w hw => mem_image.mpr ⟨w, h.mem_nb_iff.mpr hw, rfl⟩⟩

/-- After all edges incident with `T` have been removed, `T` is no longer
needed in the vertex set of the residual graph. -/
theorem on_after_retirement (h : On W E)
    (hiso : ∀ x ∈ T, ∀ w, s(x,w) ∈ E → s(x,w) ∈ P) : On (W \ T) (E \ P) := by
  intro e he
  have heE := (mem_sdiff.mp he).1
  refine ⟨(h e heE).1, fun x hx => mem_sdiff.mpr ⟨(h e heE).2 hx, ?_⟩⟩
  intro hxT
  obtain ⟨w,rfl⟩ := Sym2.mem_iff_exists.mp (Sym2.mem_toFinset.mp hx)
  exact (mem_sdiff.mp he).2 (hiso x hxT w heE)

/-- Apply the local oracle in the induced graph. Its isolated vertices really
can be retired from the ambient graph, because all their neighbors lie in `U`. -/
theorem retire_inside {C N : ℕ} (hr : RetiresAbove C N E₀) (hE : E ⊆ E₀) (h : On W E)
    (hsize : N ≤ U.card) (hX : X ⊆ U) (hnb : ∀ x ∈ X, nb W E x ⊆ U)
    (hfrac : U.card ≤ 4*X.card)
    (hd : ∀ x ∈ X, (U.card : ℝ)^(9999/10000 : ℝ) ≤ (nb W E x).card) :
    ∃ P ⊆ E, Pack P (C*U.card) ∧ ∃ T ⊆ X, U.card ≤ 10*T.card ∧
      ∀ x ∈ T, ∀ w, s(x,w) ∈ E → s(x,w) ∈ P := by
  classical
  let F := E.filter (fun e => e.toFinset ⊆ U)
  have hF : F ⊆ E := filter_subset ..
  have honF : On U F := fun e he => ⟨(h e (hF he)).1, (mem_filter.mp he).2⟩
  have hcap (x : V) (hx : x ∈ X) (w : V) (hw : s(x,w) ∈ E) : s(x,w) ∈ F := by
    refine mem_filter.mpr ⟨hw, ?_⟩
    rw [Sym2.toFinset_mk_eq]
    exact insert_subset (hX hx) (singleton_subset_iff.mpr (hnb x hx (h.mem_nb_iff.mpr hw)))
  have hdF (x : V) (hx : x ∈ X) : (U.card : ℝ)^(9999/10000 : ℝ) ≤ (nb U F x).card := by
    apply (hd x hx).trans
    have hle : nb W E x ⊆ nb U F x := fun w hw =>
      honF.mem_nb_iff.mpr (hcap x hx w (mem_nb.mp hw).2)
    exact_mod_cast card_le_card hle
  obtain ⟨P,hPF,hpack,T,hTX,hT,hiso⟩ := hr U F X (hF.trans hE) hsize honF hX hfrac hdF
  exact ⟨P,hPF.trans hF,hpack,T,hTX,hT,fun x hx w hw => hiso x hx w (hcap x (hTX hx) w hw)⟩

end EG.Global
