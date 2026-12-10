import Submission.PinExist
import Submission.HeavyModel

/-! # Negligibility of exceptional endpoint fibers in a free host -/

namespace Erdos571
open SimpleGraph Finset

/-- If too many exceptional paths had the same second vertex, the rich paths at that
vertex would support a model of the anchored power. All degree and fiber thresholds
can be chosen before the host. -/
theorem few_of_anchored_free {R U I : Type} [Fintype R] [Fintype U] [Fintype I]
    [Nonempty R] (T : SimpleGraph (R ⊕ U)) (c : R ⊕ U → Bool) (m : ℕ) (hI : Nonempty I)
    (hc : ∀ ⦃x y⦄, T.Adj x y → c x ≠ c y) {K : ℕ} (hK : 1 ≤ K) :
    CleanAbund.FewExceptional (m+1) K (rootedPower (Anchor.graph T c m) I) := by
  classical
  let n := Fintype.card (PowV R U I)
  have hn : 0 < n := by
    let ⟨r⟩ := (inferInstance : Nonempty R)
    let _ : Nonempty (PowV R U I) := ⟨.inl r⟩
    exact Fintype.card_pos
  let A := n + 2 + Fintype.card I * Fintype.card T.edgeSet * (m+1)
  intro j hj hjm B r
  let L := K^j * r * (B*B)
  let f := (j+1) * pinnedBudget L n (m+1) A * (B*B)
  refine ⟨f, 4*L*n+1, ?_⟩
  intro V _ _ G _ _ hfree d hd hdeg S hw hb
  by_contra! hm
  obtain ⟨w, hp⟩ := pin_from_exceptional G j r B f d K hj S hw hb hm
  let P (x y : V) := f < (endFiber S x y).card
  have hbase (x y : V)
      (hxy : P x y) : RichPath G j x y (pinnedBudget L n (m+1) A) := by
    apply rich_of_endFiber_large hw _ x y hxy
    intro a t ha ht ht' u v
    exact hb a t ha (by omega) u v
  have hKd : d ≤ K*d := Nat.le_mul_of_pos_left _ hK
  have hd' : 0 < K*d := by omega
  have hsz : 4*L*n ≤ K*d := by omega
  obtain ⟨X,cx,hx,b,Y,hbw,hbX,cy,hwY,_,hdis,hy,hpath⟩ :=
    anchored_fat_of_pinned G w P j (m+1) n L (K*d) A hj hjm hn hd' hsz
      (fun v => by convert! (hdeg v).2) hp (fun x _ y _ hxy => hbase x y hxy)
  obtain ⟨M⟩ := Anchor.model_of_rich T c hc m G w b X Y hbw hbX hwY hdis hx hy cx.ge cy.ge le_rfl hpath
  exact hfree (M.contained hI)

end Erdos571
