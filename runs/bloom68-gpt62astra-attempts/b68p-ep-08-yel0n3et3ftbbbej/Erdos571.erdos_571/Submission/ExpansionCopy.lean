import Submission.ExpansionTemplate
import Submission.Realization

/-! Realizing the expanded template. The wiring supplies attachment edges even
at old roots; these edges are used for recoloring, not added to the template. -/

namespace Erdos571.Expansion

variable {P : Template} {t k : ℕ} {V : Type} {G : SimpleGraph V} (W : Wiring P t k G)

private def image : (template P k).V t → V
  | .inl (.inl r) => W.old (.inl r)
  | .inl (.inr b) => W.pole b
  | .inr (i,.inl u) => W.old (.inr (i,u))
  | .inr (i,.inr (e,j)) => W.mid ((i,e),j)

private theorem image_injective : Function.Injective (image W) := by
  rintro ((r | b) | ⟨i, (u | ⟨e,j⟩)⟩) ((s | a) | ⟨l, (v | ⟨d,q⟩)⟩) h <;>
    simp only [image] at h
  all_goals first
    | exact (W.pole_old _ _ h).elim | exact (W.pole_old _ _ h.symm).elim
    | exact (W.old_mid _ _ h).elim | exact (W.old_mid _ _ h.symm).elim
    | exact (W.pole_mid _ _ h).elim | exact (W.pole_mid _ _ h.symm).elim
    | simp at h <;> grind

private def place (i : Fin t) (x : Vertex P k) := image W ((template P k).lift i x)

@[simp] private theorem place_old (i x) : place W i (old P k x) = W.old (P.lift i x) := by
  cases x <;> rfl
@[simp] private theorem place_pole (i b) : place W i (pole P k b) = W.pole b := rfl
@[simp] private theorem place_mid (i e q) : place W i (mid P k e q) = W.mid ((i,e),q) := rfl

/-- The list in `W.chain` is exactly the image of the path read in index order. -/
private theorem segment_edge (i e) (j : Fin (k+1)) :
    G.Adj (place W i (point P k e j.castSucc)) (place W i (point P k e j.succ)) := by
  let p (a : Fin (k+2)) := place W i (point P k e a)
  have hp : (List.ofFn p).IsChain G.Adj := by
    rw [List.ofFn_succ, List.ofFn_succ_last (f := fun a : Fin (k+1) => p a.succ)]
    simpa only [p, point_zero, point_mid, Fin.succ_last, point_last, place_old, place_mid]
      using W.chain i e
  exact List.isChain_ofFn.mp hp j.val (by have := j.isLt; omega)

private theorem attachment_edge (i x) :
    G.Adj (place W i (pole P k (P.col x))) (place W i (old P k x)) := by
  simpa only [place_old, place_pole, Template.forget_lift] using W.attach (P.lift i x)

private theorem align (x y : Bool) : ∃ g : Bool → Bool, Function.Injective g ∧ y = g x := by
  by_cases h : y = x
  · exact ⟨id, Function.injective_id, h⟩
  · exact ⟨Bool.not, Bool.not_injective, Bool.eq_not_of_ne h⟩

private theorem exhaust {a b : Bool} (hab : a ≠ b) (x : Bool) : x = a ∨ x = b := by
  cases a <;> cases b <;> cases x <;> simp_all

private theorem recolor (ht : 0 < t) (he : Nonempty P.E) (c : V → Bool)
    (hc : ∀ x y, G.Adj x y → c x ≠ c y) : ∃ g : Bool → Bool, Function.Injective g ∧
      ∀ v, c (image W v) = g ((template P k).col ((template P k).forget v)) := by
  obtain ⟨e₀⟩ := he
  let i₀ : Fin t := ⟨0,ht⟩
  obtain ⟨g,hg,h₀⟩ := align (color P k (old P k (P.src e₀))) (c (place W i₀ (old P k (P.src e₀))))
  let agrees (i : Fin t) (x : Vertex P k) := c (place W i x) = g (color P k x)
  -- Agreement propagates across an edge: each coloring has to switch bits.
  have step {i x y} (ha : G.Adj (place W i x) (place W i y)) (hd : color P k x ≠ color P k y)
      (hx : agrees i x) : agrees i y := by
    calc
      c (place W i y) = !(c (place W i x)) := Bool.eq_not_of_ne (hc _ _ ha).symm
      _ = !(g (color P k x)) := congrArg Bool.not hx
      _ = g (color P k y) := (Bool.eq_not_of_ne (hg.ne hd.symm)).symm
  have path (i e) (h : agrees i (old P k (P.src e))) (j : Fin (k+2)) :
      agrees i (point P k e j) := by
    induction j using Fin.induction with
    | zero => simpa only [point_zero] using h
    | succ j ih => exact step (segment_edge W i e j) (segment_colors P k e j) ih
  -- The ends of one path anchor both poles, since their original colors differ.
  have h₁ : agrees i₀ (old P k (P.dst e₀)) := by
    simpa only [point_last] using path i₀ e₀ h₀ (Fin.last (k+1))
  have toPole (x) (hx : agrees i₀ (old P k x)) (i : Fin t) : agrees i (pole P k (P.col x)) :=
    step (i := i₀) (attachment_edge W i₀ x).symm (attachment_colors P k x).symm hx
  have poles (i b) : agrees i (pole P k b) := by
    rcases exhaust (P.proper e₀) b with h | h
    · rw [h]; exact toPole _ h₀ i
    · rw [h]; exact toPole _ h₁ i
  -- All old vertices, including roots, are attached in the wiring. Every
  -- remaining vertex lies on a path starting at one of these old vertices.
  have oldVerts (i x) : agrees i (old P k x) :=
    step (attachment_edge W i x) (attachment_colors P k x) (poles i (P.col x))
  have allVerts (i : Fin t) (x : Vertex P k) : agrees i x := by
    rcases x with (r | b) | (u | ⟨e,j⟩)
    · exact oldVerts i (.inl r)
    · exact poles i b
    · exact oldVerts i (.inr u)
    · simpa only [point_mid] using path i e (oldVerts i (P.src e)) j.castSucc.succ
  refine ⟨g,hg,?_⟩
  rintro (r | ⟨i,u⟩)
  · exact allVerts i₀ (.inl r)
  · exact allVerts i (.inr u)

include W in
theorem goodCopy (ht : 0 < t) (he : Nonempty P.E) : Nonempty (GoodCopy (template P k) t G) := by
  refine ⟨⟨⟨image W, image_injective W⟩, ?_, recolor W ht he⟩⟩
  rintro i (⟨e,j⟩ | u)
  · exact segment_edge W i e j
  · exact attachment_edge W i (.inr u)

end Erdos571.Expansion
