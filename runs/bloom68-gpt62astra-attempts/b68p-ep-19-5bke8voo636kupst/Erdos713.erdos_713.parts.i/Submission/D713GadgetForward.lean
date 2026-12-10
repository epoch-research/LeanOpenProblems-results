import Submission.D713GadgetDefs

/-! Projection in an arbitrary square-free base, with no degree hypothesis. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace D713.Gadget
open SimpleGraph Function Finset

variable {L : ℕ} {V : Type*} {Q : SimpleGraph V}

abbrev proj (F : (H L).Copy (blow Q (k L))) (w : Vertex L) := (F w).1

theorem proj_edge (F : (H L).Copy (blow Q (k L))) {v w : Vertex L} (e : Edge v w) :
    Q.Adj (proj F v) (proj F w) := F.toHom.map_adj e.adj

/-- Which private book a role belongs to, including the two spine roles. -/
def owner : Vertex L → Option (BookID L)
  | .state _ | .other _ => none
  | .root r | .mate r | .near r _ | .far r _ => some r

private theorem fills_pair {A : Type*} [Fintype A] {K : ℕ} {a b : V} (hne : a ≠ b)
    (f : A → V × Fin K) (hf : Injective f) (hc : Fintype.card A = 2*K)
    (hp : ∀ i, (f i).1 = a ∨ (f i).1 = b) {z : V × Fin K} (hz : z.1 = a ∨ z.1 = b) :
    ∃ i, f i = z := by
  classical
  let T : Finset (V × Fin K) := {a,b} ×ˢ univ
  have memT (w : V × Fin K) : w ∈ T ↔ w.1 = a ∨ w.1 = b := by simp [T]
  have sub : univ.image f ⊆ T := by
    rintro _ hw; obtain ⟨i, -, rfl⟩ := mem_image.mp hw; exact (memT _).mpr (hp i)
  have eqT : univ.image f = T := eq_of_subset_of_card_le sub (by
    rw [card_image_of_injective _ hf, card_univ, hc]; simp [T,hne])
  have hz' := (memT z).mpr hz
  rw [← eqT] at hz'; simpa using hz'

/-- Each page pays a distinct interior in the two spine groups. Together with
both ends these names exhaust *all* host clones of either end. -/
theorem book_saturation (F : (H L).Copy (blow Q (k L))) (hsq : SquareFree Q) (r : BookID L)
    {z : V × Fin (k L)} (hz : z.1 = proj F (.root r) ∨ z.1 = proj F (.mate r)) :
    ∃ w, owner w = some r ∧ F w = z := by
  classical
  have spine := proj_edge F (.spine r)
  have pay (p : Page L) : proj F (.near r p) = proj F (.mate r) ∨
      proj F (.far r p) = proj F (.root r) := by
    by_cases h : proj F (.near r p) = proj F (.mate r)
    · exact Or.inl h
    · exact Or.inr (hsq h (proj_edge F (.middle r p)) (proj_edge F (.last r p)).symm
        (proj_edge F (.first r p)).symm spine.symm)
  let token (p : Page L) : Vertex L :=
    if proj F (.near r p) = proj F (.mate r) then .near r p else .far r p
  let spineEnd (i : Bool) : Vertex L := if i then .mate r else .root r
  let name : Bool ⊕ Page L → Vertex L := Sum.elim spineEnd token
  have hi : Injective name := by
    apply Sum.elim_injective.mpr
    refine ⟨?_, ?_, ?_⟩
    · rintro (_|_) (_|_) h <;> simp_all [spineEnd]
    · intro p q h; dsimp only [token] at h; split_ifs at h <;> simp_all
    · rintro (_|_) p <;> dsimp [spineEnd,token] <;> split_ifs <;> simp
  have hc : Fintype.card (Bool ⊕ Page L) = 2*k L := by simp [Page,k]; omega
  have hp (i) : proj F (name i) = proj F (.root r) ∨ proj F (name i) = proj F (.mate r) := by
    rcases i with (_|_) | p
    · exact Or.inl rfl
    · exact Or.inr rfl
    · change proj F (token p) = _ ∨ proj F (token p) = _
      dsimp only [token]; split_ifs with h
      · exact Or.inr h
      · exact Or.inl ((pay p).resolve_left h)
  obtain ⟨i,hi'⟩ := fills_pair spine.ne (fun i ↦ F (name i)) (F.injective.comp hi) hc hp hz
  refine ⟨name i, ?_, hi'⟩
  rcases i with (_|_) | p
  · rfl
  · rfl
  · change owner (token p) = some r; dsimp only [token]; split_ifs <;> rfl

/-- A role outside the book cannot occur over either end of its spine. -/
theorem book_excludes (F : (H L).Copy (blow Q (k L))) (hsq : SquareFree Q) {r : BookID L}
    {w : Vertex L} (hw : owner w ≠ some r) :
    proj F w ≠ proj F (.root r) ∧ proj F w ≠ proj F (.mate r) := by
  have hn : ¬(proj F w = proj F (.root r) ∨ proj F w = proj F (.mate r)) := by
    intro h; obtain ⟨u,hu,eq⟩ := book_saturation F hsq r (z := F w) h
    exact hw (F.injective eq ▸ hu)
  exact not_or.mp hn

theorem link_projects (F : (H L).Copy (blow Q (k L))) (hsq : SquareFree Q) (j : Link L) :
    proj F (afterLink j) = proj F (before j) :=
  hsq (book_excludes F hsq (r := .inr j) (w := d j) (by simp [owner])).1
    (proj_edge F (.afterD j)).symm (proj_edge F (.afterC j)).symm
    (proj_edge F (.beforeD j)).symm (proj_edge F (.beforeC j)).symm

theorem arm_projects (F : (H L).Copy (blow Q (k L))) (hsq : SquareFree Q) (f : Flag)
    (i : Fin (L+1)) : proj F (atStep f i) = proj F (point f.1) := by
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih => exact (link_projects F hsq (f,i)).trans ih

theorem state_projects (F : (H L).Copy (blow Q (k L))) (hsq : SquareFree Q) (x : Fin 7)
    (s : Slot L x) : proj F (state x s) = proj F (point x) := by
  rcases s with _ | ⟨y,i⟩
  · rfl
  · exact arm_projects F hsq ⟨x,y⟩ i.succ

/-- Two whole point clusters do not fit in one clone group. -/
theorem points_injective (F : (H L).Copy (blow Q (k L))) (hsq : SquareFree Q) :
    Injective (fun x ↦ proj F (point x)) := by
  intro x y he
  by_contra hxy
  let st : Slot L x ⊕ Slot L y → Vertex L := Sum.elim (state x) (state y)
  have inj (z : Fin 7) : Injective (state (L := L) z) :=
    fun _ _ h ↦ sigma_mk_injective (Vertex.state.inj h)
  have ist : Injective st := (inj x).sumElim (inj y) (fun _ _ h ↦
    hxy (congrArg Sigma.fst (Vertex.state.inj h)))
  have fixed (s) : proj F (st s) = proj F (point y) := by
    cases s with
    | inl i => exact (state_projects F hsq x i).trans he
    | inr i => exact state_projects F hsq y i
  have ic : Injective (fun s ↦ (F (st s)).2) := fun i j hij ↦
    ist (F.injective (Prod.ext ((fixed i).trans (fixed j).symm) hij))
  have bound := Fintype.card_le_of_injective _ ic
  rw [Fintype.card_sum, Fintype.card_fin] at bound
  have := slot_lower L x; have := slot_lower L y; dsimp [k] at bound; omega

/-- Read just the two sorts of names at the tips of the thin edges. -/
def splitCopy (F : (H L).Copy (blow Q (k L))) (hsq : SquareFree Q) : Split.Copy Q := by
  let pt (x : Fin 7) := proj F (point x)
  let ln (y : Fin 8) := proj F (line y)
  have flag {x : Fin 7} {y : Fin 8} (h : x ∈ side y) : Q.Adj (pt x) (ln y) := by
    let f : Flag := ⟨x,⟨y,h⟩⟩
    change Q.Adj (proj F (point f.1)) (proj F (line f.2.1))
    rw [← arm_projects F hsq f (Fin.last L)]; exact proj_edge F (.thin f)
  refine ⟨⟨Sum.elim pt ln, ?_⟩, (points_injective F hsq).sumElim ?_ ?_⟩
  · rintro (x|y) (z|w) h
    · simp [Split,fromRel] at h
    · exact flag (split_flag.mp h)
    · exact (flag (split_flag.mp h.symm)).symm
    · simp [Split,fromRel] at h
  · intro y w h; by_contra hn
    exact (book_excludes F hsq (w := line y) (r := .inl w) (by simp [owner,hn])).1 h
  · intro x y; exact (book_excludes F hsq (w := point x) (r := .inl y) (by simp [owner])).1

theorem forward (hsq : SquareFree Q) (h : H L ⊑ blow Q (k L)) : Split ⊑ Q :=
  h.elim fun F ↦ ⟨splitCopy F hsq⟩

end D713.Gadget
