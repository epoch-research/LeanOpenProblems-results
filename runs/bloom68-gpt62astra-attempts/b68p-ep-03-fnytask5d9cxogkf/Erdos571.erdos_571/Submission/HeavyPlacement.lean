import Submission.HeavyAssembly

/-! # A common-rich terminal core forces the whole lift -/

namespace E571.Heavy

/-- Sufficient minimum degree for all planted roles, including excluded left nodes. -/
def width (H : Diagram) (ell : ℕ) := Fintype.card (LeftNodes H) + Fintype.card (Node H ell) + 1

/-- Uniform forbidden-interior budget over the successive rich-path choices. -/
def bypass (H : Diagram) (k ell f : ℕ) := (width H ell + Fintype.card H.E*k)*k*f^2

theorem core_lift {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (H : Diagram) (k ell f : ℕ) (A : Finset (Seq V (k+1))) (hA : A ⊆ paths G (k+1))
    (hb : SegBound A k f) (w : V) (x : H.V ↪ V) (hw : ∀ v, G.Adj w (x v))
    (Y : Finset V) (J : Core G Y (width H ell))
    (hrich : ∀ v, ∀ y ∈ Y, bypass H k ell f < (endsFiber A (x v) y).card) : Lift H (k+ell) G := by
  classical
  let l : LeftNodes H → V := Sum.elim (fun _ => w) x
  let F₀ := Finset.univ.image l
  have il : Function.Injective l :=
    (show Function.Injective (fun _ : Unit => w) from fun _ _ _ => Subsingleton.elim ..).sumElim
      x.injective (fun _ v => G.ne_of_adj (hw v))
  have hF₀ : F₀.card ≤ Fintype.card (LeftNodes H) := Finset.card_image_le.trans_eq Finset.card_univ
  obtain ⟨g,hg,hbr,harm,hY⟩ := plant H ell J F₀ (by dsimp [width]; omega)
  let F₁ := Finset.univ.image g
  let F := F₀ ∪ F₁
  have hF₁ : F₁.card ≤ Fintype.card (Node H ell) := Finset.card_image_le.trans_eq Finset.card_univ
  have hF : F.card ≤ width H ell := (Finset.card_union_le ..).trans ((Nat.add_le_add hF₀ hF₁).trans (Nat.le_succ _))
  let y (e : H.E) := g (armAt H ell e 0)
  obtain ⟨p,hp,hfree,im⟩ := pack_prefixes A hA hb (fun e => x (H.l e)) y F (fun e =>
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.add_le_add_right hF _))).trans_lt (hrich _ _ (hY e)))
  have hleft (u : LeftNodes H) : l u ∈ F₀ := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have htree (u : Node H ell) : g u ∈ F₁ := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have ir : Function.Injective (read l g p) := by
    apply il.sumElim
    · apply g.injective.sumElim im
      rintro n ⟨e,i⟩ he
      exact hfree e i (he ▸ Finset.mem_union_right _ (htree n))
    · rintro t (n | ⟨e,i⟩) he
      · change l t = g n at he
        exact hg n (he ▸ hleft t)
      · change l t = mid (p e) i at he
        exact hfree e i (he ▸ Finset.mem_union_left _ (hleft t))
  exact assemble H k ell l g p ir hw hbr harm
    (fun e => (Finset.mem_filter.mp (hA (hp e).1)).2) (fun e => (hp e).2.1) (fun e => (hp e).2.2)

end E571.Heavy
