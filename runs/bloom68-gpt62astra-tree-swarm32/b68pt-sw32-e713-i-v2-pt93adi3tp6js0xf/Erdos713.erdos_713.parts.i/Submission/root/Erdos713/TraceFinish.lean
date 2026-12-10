import Submission.Erdos713.TraceBlocks
import Submission.Erdos713.LinkSupport
import Submission.Erdos713.MateAssembly

/-! Compile selected wired traces, mate picks, and original tester pools into a copy. -/

namespace E713.PPath

open Pattern
variable {F : Pattern} {k t : ℕ} {V W : Type*}

theorem image_coreLabel [DecidableEq V] [DecidableEq W] (ι : V ↪ W) (R : F.Role → V) (M : F.Role → W)
    (r : F.IEdge → Trace k V) :
    Finset.univ.image (coreLabel ι R M r) = preMateSet ι R r ∪ Finset.univ.image M := by
  ext w
  constructor
  · intro hw
    obtain ⟨c,-,rfl⟩ := Finset.mem_image.mp hw
    cases c with
    | role u =>
      exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨_,
        Finset.mem_union_left _ (Finset.mem_image_of_mem R (Finset.mem_univ u)), rfl⟩)
    | mate u => exact Finset.mem_union_right _ (Finset.mem_image_of_mem M (Finset.mem_univ u))
    | atCell e j c =>
      exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨_,
        Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ _,
          Finset.mem_image_of_mem (locals (r e)) (Finset.mem_univ (j,c))⟩), rfl⟩)
  · intro hw
    rcases Finset.mem_union.mp hw with hp|hm
    · obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hp
      rcases Finset.mem_union.mp hx with hR|hc
      · obtain ⟨u,-,rfl⟩ := Finset.mem_image.mp hR
        exact Finset.mem_image.mpr ⟨.role u, Finset.mem_univ _, rfl⟩
      · obtain ⟨e,-,he⟩ := Finset.mem_biUnion.mp hc
        obtain ⟨⟨j,c⟩,-,rfl⟩ := Finset.mem_image.mp he
        exact Finset.mem_image.mpr ⟨.atCell e j c, Finset.mem_univ _, rfl⟩
    · obtain ⟨u,-,rfl⟩ := Finset.mem_image.mp hm
      exact Finset.mem_image.mpr ⟨.mate u, Finset.mem_univ _, rfl⟩

variable [DecidableEq V] [DecidableEq W]

/-- Prepare all role-book and tester-book pools at their exact labelled anchors.
There is deliberately no condition that the two original testers in one block
are disjoint, and no condition that originals avoid all cores. Those are the
two issues resolved by the grouped ear compiler. -/
theorem compile_picks_of_grouped {G : SimpleGraph W} (ι : V ↪ W) (roles : F.Role ↪ V)
    (marks : V → V → Finset W) (near : W → Finset V) (μ : F.IEdge → Trace k V → ℝ)
    (r : F.IEdge → Trace k V) (sel : Selected roles marks near μ r)
    (hg : ∀ e, Good marks near (roles (.inr (F.right e))) (roles (.inl (F.left e))) (r e))
    (hw : ∀ e, Wired ι G (roles (.inr (F.right e))) (roles (.inl (F.left e))) (r e))
    (N : F.Role → Finset W) (hN : ∀ u z, z ∈ N u → G.Adj (ι (roles u)) z)
    (P : RoleMate.Picks N (fun u z l ↦ LinkConfig G l (ι (roles u)) z)
      (fun C ↦ C.supportList) ((8*t)/5+1) (preMateSet ι roles r) (testerUnion marks r))
    (q : ℕ) (hq : 2*(t+1)+1+Fintype.card (Core F k) ≤ q)
    (hcert : ∀ p : F.IEdge × Fin k, ∀ s : Bool, ∃ C : LinkConfig G q
      (ι (locals (r p.1) (p.2,.center))) (ι (locals (r p.1) (p.2,.wing s))),
      C.supportList ⊆ wingSet marks r p s)
    (grouped : ∀ (g : SimpleGraph.Copy (F.bareGraph k) G)
      (Q : ∀ u : F.Role, LinkConfig G ((8*t)/5+1) (g (.role u)) (g (.mate u)))
      (T : ∀ p : F.IEdge × Fin k, ∀ s : Bool, LinkConfig G q
        (g (.atCell p.1 p.2 .center)) (g (.atCell p.1 p.2 (.wing s)))),
      (∀ u, Disjoint (Q u).supportList (Finset.univ.image fun c ↦ g c)) →
      (Pairwise fun i j ↦ Disjoint (Q i).supportList (Q j).supportList) →
      (∀ u p s, Disjoint (Q u).supportList (T p s).supportList) →
      (∀ p₁ p₂, p₁ ≠ p₂ → ∀ s₁ s₂, Disjoint (T p₁ s₁).supportList (T p₂ s₂).supportList) →
      2*(t+1)+1+Fintype.card (Core F k) ≤ q → (F.graph k t).IsContained G) :
    (F.graph k t).IsContained G := by
  classical
  have hsep := sel.coreSeparated hg ι (fun u ↦ P.mate u) roles.injective P.mate.injective P.fresh
  have hm (u : F.Role) : G.Adj (ι (roles u)) (P.mate u) := hN u _ (P.candidate u)
  let g := traceBareCopy hsep hw hm
  let Q (u : F.Role) : LinkConfig G ((8*t)/5+1) (g (.role u)) (g (.mate u)) := P.cert u
  let T (p : F.IEdge × Fin k) (s : Bool) : LinkConfig G q (g (.atCell p.1 p.2 .center))
      (g (.atCell p.1 p.2 (.wing s))) := (hcert p s).choose
  have hT (p : F.IEdge × Fin k) (s : Bool) : (T p s).supportList ⊆ wingSet marks r p s :=
    (hcert p s).choose_spec
  have hCQ (u : F.Role) : Disjoint (Q u).supportList (Finset.univ.image fun c ↦ g c) := by
    change Disjoint (P.cert u).supportList (Finset.univ.image (coreLabel ι roles P.mate r))
    rw [image_coreLabel, Finset.disjoint_union_right]
    refine ⟨P.core u, Finset.disjoint_left.mpr ?_⟩
    intro w hw hMw
    obtain ⟨v,-,rfl⟩ := Finset.mem_image.mp hMw
    exact P.no_mate v u hw
  have hQT (u : F.Role) (p : F.IEdge × Fin k) (s : Bool) :
      Disjoint (Q u).supportList (T p s).supportList :=
    (P.spare u).mono_right ((hT p s).trans (wingSet_subset_testerUnion p s))
  have hTT (p₁ p₂ : F.IEdge × Fin k) (hne : p₁ ≠ p₂) (s₁ s₂ : Bool) :
      Disjoint (T p₁ s₁).supportList (T p₂ s₂).supportList :=
    ((sel.wings_disjoint hg hne s₁ s₂).mono_left (hT _ _)).mono_right (hT _ _)
  exact grouped g Q T hCQ P.sep hQT hTT hq

end E713.PPath
