import Submission.BudgetSample12

/-! Translate an actual list of discharged stencil tests into supported
physical hosts at the radii of the genuinely exhausting chart family.
An omitted event can spoil at most one root per distinct offset. -/
namespace Erdos101.Plot12
open Exhaust12 Finset Filter
open scoped Classical
variable {E L Γ I : Type*} [AddCommGroup Γ] [Fintype I] {A:E→Finset L} (loc:E→Γ) (off:I→Γ)

/-- A rich radius supplies only roots, a pointwise test at each root, and
one original event at every translated stencil coordinate. No per-word
choice of hosts, or uniformity on neighboring radii, is presupposed. -/
structure Rich (O:ℝ→Finset E) (test:Γ→Prop) where
  beta : ℝ
  pos : 0 < beta
  large : ∃ᶠ R : ℝ in atTop, ∃B:Finset Γ, beta*R^2 ≤ B.card ∧
    ∀z∈B, test z ∧ ∀i,∃e∈O R, loc e=z+off i

/-- The spatially faithful result on every member of a single cofinal
exhaustive family. All stencil endpoints have records in the actual kept
marks, and no chart or projective coefficient has been used. -/
structure Supported [DecidableEq L] {W:DenseWindows A} (S:Sample W) (test:Γ→Prop) where
  B : ℕ→Finset Γ
  use : ∀n, (B n)→I→(W.marks (S.radius n))
  position : ∀n r i, loc (use n r i).val = r.val + off i
  trueAt : ∀n (r:B n), test r.val
  beta : ℝ
  pos : 0 < beta
  count : ∀n, beta * ((W.sites (S.radius n)).card:ℝ)^2 ≤ (B n).card
  bounded : ∀n e, ((Finset.univ:Finset (B n)).filter fun z=>∃i,use n z i=e).card ≤ Fintype.card I

private theorem support_bound {R:Finset Γ} {T:Finset E} (u : R→I→T)
    (spec:∀z i,loc (u z i).val = z.val+off i) (e:T) :
    ((univ:Finset R).filter fun z=>∃i,u z i=e).card ≤ Fintype.card I := by
  let G := (univ:Finset R).filter fun z=>∃i,u z i=e
  let H := (univ:Finset I).image fun i=>loc e.val-off i
  have incl : G.map (Function.Embedding.subtype _) ⊆ H := by
    intro z hz
    obtain ⟨r,hr,rfl⟩ := mem_map.mp hz
    obtain ⟨i,hi⟩ := (mem_filter.mp hr).2
    apply mem_image.mpr; refine ⟨i,mem_univ _,?_⟩
    rw [←hi,spec]; abel
  exact ((card_map _).symm.le.trans (card_le_card incl)).trans (Finset.card_image_le.trans_eq (card_univ))

/-- Build windows and actual finite-ordinal host IDs. This includes the
before-core mark loss and chooses *only* radii at which sufficiently many
word roots exist, so arbitrarily late rank-stable subsequences are safe. -/
theorem windows {O:ℝ→Finset E} {V:ℝ→Finset L} {a b C:ℝ} {wid:ℕ}
    (scl:Seed.Ordinal.ScaleInputs A O V a b C wid) (test:Γ→Prop) (h:Rich loc off O test) :
    ∃ (W:DenseWindows A) (S:Sample W), (∀R,W.sites R⊆V R ∧ W.marks R=induced A (O R) (W.sites R)) ∧
      Nonempty (Supported loc off S test) := by
  let Good (R:ℝ) (B:Finset Γ) := h.beta*R^2 ≤ B.card ∧ ∀z∈B,test z ∧ ∀i,∃e∈O R,loc e=z+off i
  let F (R:ℝ) := if h':∃B,Good R B then h'.choose else ∅
  have spec {R} (h':∃B,Good R B) : Good R (F R) := by dsimp [F]; rw [dif_pos h']; exact h'.choose_spec
  let notes (R:ℝ) (z:Γ) := (O R).filter fun e=>∃i:I,loc e=z+off i
  let U (R:ℝ) := (F R).filter fun z=>test z ∧ ∀i,∃e∈O R,loc e=z+off i
  have clip (R:ℝ) (q:∃B,Good R B) : U R = F R := filter_true_of_mem fun z hz=>(spec q).2 _ hz
  have many : ∃ᶠ R in atTop,h.beta*R^2≤(U R).card ∧ (∀z∈U R,notes R z⊆O R) ∧
      ∀e∈O R,((U R).filter fun z=>e∈notes R z).card ≤ Fintype.card I := h.large.mono <| by
    intro R q; refine ⟨(clip R q).symm ▸ (spec q).1,fun z _=>filter_subset _ _,?_⟩; intro e _
    have incl : ((U R).filter fun z=>e∈notes R z) ⊆ univ.image (fun i=>loc e-off i) := by
      intro z hz; obtain ⟨i,hi⟩ := (mem_filter.mp (mem_filter.mp hz).2).2
      exact mem_image.mpr ⟨i,mem_univ _,by rw [hi]; abel⟩
    exact (card_le_card incl).trans (card_image_le.trans_eq card_univ)
  obtain ⟨W,S,c,hc,old,rich⟩ := keep_motifs scl U notes (Fintype.card I) h.pos many
  let R := S.radius
  let B (n:ℕ) := included (U (R n)) (notes (R n)) (W.marks (R n))
  have root (n) (z:B n) : test z.val ∧ ∀i,∃e∈O (R n),loc e=z.val+off i :=
    (mem_filter.mp (mem_filter.mp z.2).1).2
  have existsUse (n) (z:B n) (i:I) : ∃e:W.marks (R n), loc e.val=z.val+off i := by
    obtain ⟨e,he,eq⟩ := (root _ z).2 i
    exact ⟨⟨e,(rich n).2.1 _ z.2 (mem_filter.mpr ⟨he,i,eq⟩)⟩,eq⟩
  choose u hu using existsUse
  exact ⟨W,S,old,⟨⟨B,u,hu,fun n z=>(root n z).1,c,hc,fun n=>(rich n).1,
    fun n e=>support_bound loc off (u n) (hu n) e⟩⟩⟩

end Erdos101.Plot12
