import Submission.LinkExtract
/-! Package the separated branch banks as a bipartite pattern: one edge per
surviving chain, with its own private block. -/
namespace TurEx.Link
open SimpleGraph Finset Function
open scoped Classical

variable {W : Type} [Fintype W] {G : SimpleGraph W} [DecidableRel G.Adj] {h K d : ℕ}

theorem family_pattern {z w : W} {c : W → Fin 5} {T : Finset (Chain W h)} (hne : T.Nonempty)
    (hok : ∀ p ∈ T, p.ok G) (he : ∀ p ∈ T, ends p = (z,w)) (hc : ∀ p ∈ T, Painted c p)
    (hsep : Separated T) (hd : Degrees G d K) :
    ∃ Q : Pat, Nonempty (Routing Q h G) ∧ Fintype.card Q.V ≤ 2*K*d ∧ Fintype.card Q.E = T.card := by
  classical
  let X := T.image left
  let Y := T.image right
  let l (p : T) : X := ⟨left p.val,mem_image_of_mem _ p.prop⟩
  let r (p : T) : Y := ⟨right p.val,mem_image_of_mem _ p.prop⟩
  let Q : Pat := {
    V := X ⊕ Y
    E := T
    side := Sum.isRight
    left p := .inl (l p)
    right p := .inr (r p)
    sl := fun _ ↦ rfl
    sr := fun _ ↦ rfl
    uniqueEdge := by
      intro p q hpq
      obtain ⟨hl,hr⟩ := Prod.mk.inj hpq
      exact Subtype.ext (hsep _ p.prop _ q.prop (Or.inl (Prod.ext
        (congrArg Subtype.val (Sum.inl.inj hl).symm) (congrArg Subtype.val (Sum.inr.inj hr).symm)))) }
  have hX (v : X) : G.Adj z v.val ∧ c v.val = 0 := by
    obtain ⟨p,hp,eq⟩ := mem_image.mp v.prop
    rw [←eq, ← (Prod.mk.inj (he p hp)).1]
    exact ⟨spoke_left (hok p hp), paint_left (hc p hp)⟩
  have hY (v : Y) : G.Adj w v.val ∧ c v.val = 1 := by
    obtain ⟨p,hp,eq⟩ := mem_image.mp v.prop
    rw [←eq, ← (Prod.mk.inj (he p hp)).2]
    exact ⟨spoke_right (hok p hp), paint_right (hc p hp)⟩
  have hxcard : X.card ≤ K*d := calc
    _ ≤ (G.neighborFinset z).card := card_le_card fun v hv ↦ (G.mem_neighborFinset ..).mpr (hX ⟨v,hv⟩).1
    _ ≤ _ := (G.card_neighborFinset_eq_degree _).le.trans (hd _).2
  have hycard : Y.card ≤ K*d := calc
    _ ≤ (G.neighborFinset w).card := card_le_card fun v hv ↦ (G.mem_neighborFinset ..).mpr (hY ⟨v,hv⟩).1
    _ ≤ _ := (G.card_neighborFinset_eq_degree _).le.trans (hd _).2
  obtain ⟨p₀,h₀⟩ := hne
  obtain ⟨hz,hw⟩ := Prod.mk.inj (he p₀ h₀)
  have hzcol : c z = 3 := hz ▸ paint_beg (hc p₀ h₀)
  have hwcol : c w = 4 := hw ▸ paint_tip (hc p₀ h₀)
  have hzw : z ≠ w := by intro hh; rw [hh,hwcol] at hzcol; contradiction
  let hub (b : Bool) := if b then w else z
  let f : X ⊕ Y → W := Sum.elim Subtype.val Subtype.val
  let m (ij : T × Fin h) := middle ij.1.val ij.2
  have hmcol (ij) : c (m ij) = 2 := paint_middle (hc _ ij.1.prop) _
  have hhub : Injective hub := by intro a b; cases a <;> cases b <;> simp [hub,hzw,hzw.symm]
  have hf : Injective f := Subtype.val_injective.sumElim Subtype.val_injective fun x y hh ↦ by
    have eq := congrArg c hh; rw [(hX x).2,(hY y).2] at eq; contradiction
  have hm : Injective m := by
    rintro ⟨p,i⟩ ⟨q,j⟩ eq
    have epq : p = q := Subtype.ext (hsep _ p.prop _ q.prop (Or.inr ⟨i,j,eq.symm⟩))
    subst q
    have hi : Injective (middle p.val) := ((body_ok (hok p.val p.prop)).1.comp
      (Fin.succ_injective _)).comp (Fin.castSucc_injective _)
    exact Prod.ext rfl (hi eq)
  have dis₁ (v : X ⊕ Y) (ij : T × Fin h) : f v ≠ m ij := by
    intro hh
    have eq := congrArg c hh
    cases v with
    | inl x => change c x.val = c (m ij) at eq; rw [(hX x).2,hmcol] at eq; contradiction
    | inr y => change c y.val = c (m ij) at eq; rw [(hY y).2,hmcol] at eq; contradiction
  have dis₂ (b) (u : (X ⊕ Y) ⊕ (T × Fin h)) : hub b ≠ Sum.elim f m u := by
    intro hh
    have eq := congrArg c hh
    cases b <;> rcases u with (x | y) | ij <;>
      simp [hub, f, hzcol, hwcol, (hX _).2, (hY _).2, hmcol] at eq
  let emb := (⟨Sum.elim hub (Sum.elim f m),hhub.sumElim (hf.sumElim hm dis₁) dis₂⟩ :
    (Bool ⊕ ((X ⊕ Y) ⊕ (T × Fin h))) ↪ W)
  refine ⟨Q, ⟨⟨emb,?_,?_⟩⟩, ?_, ?_⟩
  · rintro (x | y)
    · exact (hX x).1
    · exact (hY y).1
  · intro e i
    change G.Adj (stretch (left e.val) (right e.val) (middle e.val) i.castSucc)
      (stretch (left e.val) (right e.val) (middle e.val) i.succ)
    rw [body_eq]; exact (body_ok (hok _ e.prop)).2 i
  · change Fintype.card (X ⊕ Y) ≤ _
    simp only [Fintype.card_sum,Fintype.card_coe]
    calc X.card + Y.card ≤ K*d + K*d := Nat.add_le_add hxcard hycard
         _ = 2*K*d := by ring
  · exact Fintype.card_coe T

end TurEx.Link
