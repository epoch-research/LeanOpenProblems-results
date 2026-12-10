import Submission.Dense.PDPower
import Submission.Dense.PDUpper

/-! An optional orientation safeguard: the set of old roots is allowed to be
empty. Then the old power need not be connected. From `2*t` pages in a
window, select `t` whose images of a fixed base vertex have the same color;
base connectedness propagates the common orientation within each page. -/
namespace PP.PD
open SimpleGraph Finset Function BC
noncomputable section
open Classical
variable {r a t m : ℕ}

def selectSlots (p : Fin t ↪ Fin m) : Vertex r (t*a) ↪ Vertex r (m*a) :=
  (Function.Embedding.refl _).sumMap (finProdFinEquiv.symm.toEmbedding.trans
    ((p.prodMap (Function.Embedding.refl _)).trans finProdFinEquiv.toEmbedding))

@[simp] theorem select_slot (p : Fin t ↪ Fin m) (i : Fin t) (x : Vertex r a) :
    selectSlots p (slot i x)=slot (p i) x := by
  cases x with
  | inl => rfl
  | inr n => change Sum.inr (finProdFinEquiv (Prod.map p id (finProdFinEquiv.symm (finProdFinEquiv (i,n))))) = _; rw [Equiv.symm_apply_apply]; rfl

def selectCopy (T : SimpleGraph (Vertex r a)) (p : Fin t ↪ Fin m) : Copy (power T t) (power T m) := by
  refine ⟨⟨selectSlots p,?_⟩,(selectSlots p).injective⟩
  rintro _ _ ⟨i,x,y,h,rfl,rfl⟩; rw [select_slot,select_slot]; exact ⟨p i,x,y,h,rfl,rfl⟩

private theorem half_one_shade (k : Fin (2*t) → Bool) : ∃ b, ∃ p : Fin t ↪ Fin (2*t), ∀ i, k (p i)=b := by
  obtain ⟨b,hb⟩ := Fintype.exists_le_card_fiber_of_mul_le_card k (by simp : Fintype.card Bool*t ≤ Fintype.card (Fin (2*t)))
  obtain ⟨p⟩ : Nonempty (Fin t ↪ {j // k j=b}) := Embedding.nonempty_of_card_le (by simpa [Fintype.card_subtype] using hb)
  exact ⟨b,p.trans (Embedding.subtype _),fun i => (p i).prop⟩

/-- The full attachment of `power T t`, with the prescribed common
bicoloring, even for a rootless `T`. There is no same-orientation assumption
on the given `2*t`-page copy. -/
theorem power_window {T : SimpleGraph (Vertex r a)} {c : Vertex r a → Bool}
    (conn : T.Connected) (hc : Proper T c) (ht : 0 < t) :
    WindowLift (power T (2*t)) (join (power T t) (c ∘ foldVertex)) := by
  intro V G col hp u v huv f hf
  obtain ⟨x₀⟩ := conn.nonempty
  let k (i : Fin (2*t)) (x : Vertex r a) := col (f (slot i x))
  have hk (i) : Proper T (k i) := fun _ _ h => hp (f.toHom.map_adj ((slotCopy T i).toHom.map_adj h))
  obtain ⟨b,p,hp'⟩ := half_one_shade fun i => k i x₀
  let i₀ : Fin t := ⟨0,ht⟩
  obtain ⟨e,he⟩ := align conn hc (hk (p i₀))
  have hs (i : Fin t) (x : Vertex r a) : e (c x)=k (p i) x := by
    have h0 : e (c x₀)=k (p i) x₀ := (he x₀).trans ((hp' i₀).trans (hp' i).symm)
    exact (shade_agreement (c:=e ∘ c) (fun _ _ h => e.injective.ne (hc h)) (hk (p i)) (conn x₀ x)).mp h0
  let F := f.comp (selectCopy T p)
  apply extend_aligned hp huv F (fun w => hf (selectSlots p w)) e
  intro w; obtain ⟨i,x,rfl⟩ := slot_surjective ht w
  change e (c (foldVertex (slot i x)))=col (f (selectSlots p (slot i x)))
  rw [fold_slot,select_slot]; exact hs i x

end
end PP.PD
