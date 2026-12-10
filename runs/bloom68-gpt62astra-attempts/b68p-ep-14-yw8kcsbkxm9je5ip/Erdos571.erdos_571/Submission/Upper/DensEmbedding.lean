import Submission.Upper.DensTemplate

/-! # Embedding clean powers in two-sided links -/

open SimpleGraph Finset Erdos571.Alg

namespace Erdos571.Densify

/-- A copy in a bipartite link, with its two (distinct, external) link vertices.
We need no edge between those vertices: the extension has independent new roots. -/
structure LinkedCopy {W V : Type*} (H : SimpleGraph W) (G : SimpleGraph V) where
  old : Copy H G
  color : H.Coloring Bool
  pivot : Bool ↪ V
  fresh : ∀ b w, pivot b ≠ old w
  hit : ∀ w, G.Adj (pivot (color w)) (old w)

/-- The difference of two bicolorings is constant along walks. -/
private theorem xor_eq_of_reachable {W : Type*} {H : SimpleGraph W} (f g : H.Coloring Bool)
    {x y : W} (h : H.Reachable x y) : (f x ^^ g x) = (f y ^^ g y) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | cons e _ ih =>
    apply Eq.trans _ ih
    exact (by decide : ∀ a b c d : Bool, a ≠ b → c ≠ d → (a ^^ c) = (b ^^ d)) _ _ _ _
      (f.valid e) (g.valid e)

private theorem select_same {t : ℕ} (f : Fin (2*t) → Bool) :
    ∃ (b : Bool) (e : Fin t ↪ Fin (2*t)), ∀ i, f (e i) = b := by
  classical
  obtain ⟨b, hb⟩ := Fintype.exists_le_card_fiber_of_mul_le_card f (n := t) (by simp)
  let S := univ.filter fun i ↦ f i = b
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin t) ≤ Fintype.card S by simpa only [Fintype.card_fin, Fintype.card_coe] using hb)
  exact ⟨b, e.trans (Function.Embedding.subtype _), fun i ↦ (mem_filter.mp (e i).2).2⟩

variable {R U : Type} {T : SimpleGraph (R ⊕ U)} (c : T.Coloring Bool)

/-- A vertex of a component can be encoded as either a side or an old powered vertex. -/
private def code {t : ℕ} : (R ⊕ Side T c) ⊕ (Fin t × U) → Bool ⊕ (R ⊕ (Fin t × U))
  | .inl (.inl r) => .inr (.inl r)
  | .inl (.inr a) => .inl a.val.2
  | .inr x => .inr (.inr x)

private theorem code_inj {t : ℕ} {x y : (R ⊕ Side T c) ⊕ (Fin t × U)}
    (hk : piece T c x = piece T c y) (h : code c x = code c y) : x = y := by
  rcases x with (r | a) | u <;> rcases y with (s | b) | v <;> simp_all [code, piece]
  exact Subtype.ext (Prod.ext hk h)

/-- From a link containing the `2*t`-power we can embed the `t`-power of the
apex extension on any one component. The factor two permits components without
roots: the link orientations of their different copies need not initially agree. -/
theorem piece_in_link {V : Type*} {G : SimpleGraph V} {t : ℕ}
    (h : LinkedCopy (cleanPower T (2*t)) G) (k : T.ConnectedComponent) :
    (cleanPower (apex T c) t).induce {x | piece T c x = k} ⊑ G := by
  classical
  induction k using ConnectedComponent.ind with | h z
  let C (i : Fin (2*t)) : T.Coloring Bool := h.color.comp (powerCopy T i).toHom
  obtain ⟨b, e, he⟩ := select_same fun i ↦ C i z ^^ c z
  have orient (i : Fin t) (u : U) (hk : T.connectedComponentMk (.inr u) = T.connectedComponentMk z) :
      (b ^^ c (.inr u)) = h.color (.inr (e i, u)) := by
    have heq := (xor_eq_of_reachable (C (e i)) c (ConnectedComponent.exact hk)).trans (he i)
    change (b ^^ c (.inr u)) = C (e i) (.inr u)
    rw [← heq]
    cases C (e i) (.inr u) <;> cases c (.inr u) <;> rfl
  let f := h.old.comp (power_select T e)
  let g (s : Bool) := h.pivot (b ^^ s)
  let m := Sum.elim g f
  have hm : Function.Injective m := by
    apply Function.Injective.sumElim _ f.injective (fun _ _ ↦ h.fresh _ _)
    exact h.pivot.injective.comp ((by decide : ∀ b : Bool, Function.Injective (b ^^ ·)) b)
  refine ⟨⟨⟨fun x ↦ m (code c x.val), ?_⟩, fun x y hxy ↦ Subtype.ext
    (code_inj c (x.property.trans y.property.symm) (hm hxy))⟩⟩
  rintro ⟨(r | a) | ⟨i,u⟩, hx⟩ ⟨(s | d) | ⟨j,v⟩, hy⟩ hadj
  · exact f.toHom.map_adj (v := .inl r) (w := .inl s) hadj
  · exact False.elim hadj.2
  · exact f.toHom.map_adj (v := .inl r) (w := .inr (j,v)) hadj
  · exact False.elim hadj.2
  · exact False.elim hadj.2
  · obtain rfl : a = sideOf T c v := hadj
    change G.Adj (h.pivot (b ^^ c (.inr v))) (h.old (.inr (e j,v)))
    rw [orient j v hy]; exact h.hit _
  · exact f.toHom.map_adj (v := .inr (i,u)) (w := .inl s) hadj
  · obtain rfl : d = sideOf T c u := hadj
    change G.Adj (h.old (.inr (e i,u))) (h.pivot (b ^^ c (.inr u)))
    rw [orient i u hx]; exact (h.hit _).symm
  · exact f.toHom.map_adj (v := .inr (i,u)) (w := .inr (j,v)) hadj

end Erdos571.Densify
