import Submission.LowerHost

namespace E571.Lower

/-- Split the many copies into disjoint groups. In each group, independently
choose a coordinate with large image at the distinguished nonroot. A selection
of one copy in each group realizes the entire product grid without collisions. -/
theorem grid_forbids {A B F : Type} [Fintype A] [Fintype B]
    (T : Shape) (w : T.U) {s d : ℕ} (g : (Inp A B → F) → A → F)
    (bad : (Fin s → F) → Prop)
    (hgrid : ∀ S : Fin s → Finset F, (∀ i, d < (S i).card) →
      ∃ y, (∀ i, y i ∈ S i) ∧ ¬ bad y)
    (hr : ∀ (f : T.Vert s ↪ WV A B F),
      (∀ i e, (host g).Adj (f (T.liftV i (T.src e))) (f (T.liftV i (T.dst e)))) →
      ∀ j : Fin s → Ax A B, bad (fun i => (f (.inr (i,w))).2 (j i))) :
    ¬ T.Copy (s * (2 * d ^ Fintype.card (Ax A B) + 1)) (host g) := by
  classical
  let m := 2 * d ^ Fintype.card (Ax A B) + 1
  rintro ⟨emb, he⟩
  let v (i : Fin s) : Fin m ↪ WV A B F :=
    ⟨fun k => emb (.inr (finProdFinEquiv (i,k), w)), by
      intro k k' h
      exact congrArg Prod.snd (finProdFinEquiv.injective (congrArg Prod.fst (Sum.inr.inj (emb.injective h))))⟩
  choose j hj using fun i => many_values (d := d) (Nat.lt_succ_self _) (v i)
  let S (i : Fin s) := Finset.univ.image (fun k => ((v i) k).2 (j i))
  obtain ⟨y, hy, hnot⟩ := hgrid S hj
  have hsel (i : Fin s) : ∃ k : Fin m, ((v i) k).2 (j i) = y i := by
    obtain ⟨k,_,hk⟩ := Finset.mem_image.mp (hy i)
    exact ⟨k,hk⟩
  choose sel hs using hsel
  let ix : Fin s ↪ Fin (s * m) := ⟨fun i => finProdFinEquiv (i, sel i),
    fun _ _ h => congrArg Prod.fst (finProdFinEquiv.injective h)⟩
  let lift : T.Vert s ↪ T.Vert (s * m) := (Function.Embedding.refl T.R).sumMap
    (ix.prodMap (Function.Embedding.refl T.U))
  have hl (i : Fin s) (u : T.R ⊕ T.U) : lift (T.liftV i u) = T.liftV (ix i) u := by cases u <;> rfl
  have he' (i : Fin s) (e : T.E) := he (ix i) e
  have hcopy := hr (lift.trans emb) (by simpa only [Function.Embedding.trans_apply, hl] using he') j
  apply hnot
  have hy' : (fun i => ((lift.trans emb) (.inr (i,w))).2 (j i)) = y := funext hs
  rwa [hy'] at hcopy

end E571.Lower
