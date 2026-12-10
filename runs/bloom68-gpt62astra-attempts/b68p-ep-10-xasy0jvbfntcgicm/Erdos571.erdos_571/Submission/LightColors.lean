import Submission.LightGreedy

/-! Color retention and averaging over ordered endpoints. -/

namespace Erdos571.LightPathCount

open scoped Classical

variable {X : Type}

/-- Force the color at every path vertex, preserving all other colors. -/
private noncomputable def paint {I : Type} (w : I → X) (c : X → I) (x : X) :=
  if h : ∃ i, w i = x then h.choose else c x

private theorem paint_at {I : Type} {w : I → X} (hw : Function.Injective w) (c : X → I) (i : I) :
    paint w c (w i) = i := by
  have h : ∃ j, w j = w i := ⟨i,rfl⟩
  rw [paint, dif_pos h]; exact hw h.choose_spec

/-- Pair each survivor with an arbitrary coloring. Encode the pair by a retained path
in its new coloring and endpoint fiber, together with the old colors of the path
vertices. Taking the largest fiber yields the stated bound. -/
theorem color_count [Fintype X] [Nonempty X] (G : SimpleGraph X) (k M : ℕ) :
    ∃ (col : X → Fin (k+4)) (a b : X),
      Fintype.card (Survivor G k M) ≤
        (k+4)^(k+4) * Fintype.card X ^ 2 * Fintype.card (GoodSeq G k M col a b) := by
  let Color := X → Fin (k+4)
  let Key := Color × X × X
  let Fiber (q : Key) := GoodSeq G k M q.1 q.2.1 q.2.2
  let Data := (Σ q : Key, Fiber q) × (Fin (k+4) → Fin (k+4))
  let pack (p : Survivor G k M × Color) : Data :=
    let w := p.1.val
    let c := paint w.val p.2
    (⟨(c, w.val 0, w.val (Fin.last (k+3))), ⟨w, rfl, rfl, paint_at p.1.property.1 p.2, p.1.property.2⟩⟩,
     fun i => p.2 (w.val i))
  have hinj : Function.Injective pack := by
    rintro ⟨p,c⟩ ⟨q,e⟩ h
    have hw : p = q := Subtype.ext (congrArg (fun z : Data => z.1.2.val) h)
    subst q
    suffices he : c = e from congrArg (Prod.mk p) he
    funext x
    by_cases hx : ∃ i, p.val.val i = x
    · obtain ⟨i,rfl⟩ := hx
      exact congrArg (fun z : Data => z.2 i) h
    · have hc : paint p.val.val c x = paint p.val.val e x := congrArg (fun z : Data => z.1.1.1 x) h
      simpa only [paint, dif_neg hx] using hc
  let cnt (q : Key) := Fintype.card (Fiber q)
  obtain ⟨q, hq⟩ := Finite.exists_max cnt
  have hsum : Fintype.card (Σ z : Key, Fiber z) ≤ Fintype.card Key * cnt q := by
    calc
      _ = ∑ z, cnt z := Fintype.card_sigma
      _ ≤ ∑ _ : Key, cnt q := Finset.sum_le_sum fun z _ => hq z
      _ = _ := by simp
  have hc : Fintype.card (Survivor G k M) * Fintype.card Color ≤
      Fintype.card (Σ z : Key, Fiber z) * (k+4)^(k+4) := by
    simpa only [Data, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] using
      Fintype.card_le_of_injective pack hinj
  refine ⟨q.1,q.2.1,q.2.2,?_⟩
  apply Nat.le_of_mul_le_mul_right (c := Fintype.card Color) _ Fintype.card_pos
  calc
    _ ≤ Fintype.card (Σ z : Key, Fiber z) * (k+4)^(k+4) := hc
    _ ≤ (Fintype.card Key * cnt q) * (k+4)^(k+4) := Nat.mul_le_mul_right _ hsum
    _ = _ := by simp only [Key, Fintype.card_prod, cnt, Fiber, pow_two]; ac_rfl

end Erdos571.LightPathCount
