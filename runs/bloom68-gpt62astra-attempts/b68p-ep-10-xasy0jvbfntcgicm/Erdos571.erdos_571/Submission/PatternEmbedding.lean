import Submission.HubPattern

/-! Label-preserving vertex and edge embeddings, including functoriality of the
full two-apex operation. Orientation preservation matters for subdividing again. -/

namespace Erdos571
open Function

structure Pat.LabelEmbedding (F D : Pat) where
  v : F.V ↪ D.V
  e : F.E ↪ D.E
  left : ∀ i, D.l (e i) = v (F.l i)
  right : ∀ i, D.r (e i) = v (F.r i)
  color : ∀ x, D.side (v x) = F.side x

namespace Pat.LabelEmbedding
variable {F D K : Pat}

protected def refl (F : Pat) : F.LabelEmbedding F where
  v := Embedding.refl _
  e := Embedding.refl _
  left _ := rfl
  right _ := rfl
  color _ := rfl

protected def trans (m : F.LabelEmbedding D) (n : D.LabelEmbedding K) : F.LabelEmbedding K where
  v := m.v.trans n.v
  e := m.e.trans n.e
  left i := (n.left (m.e i)).trans (congrArg n.v (m.left i))
  right i := (n.right (m.e i)).trans (congrArg n.v (m.right i))
  color x := (n.color (m.v x)).trans (m.color x)

theorem pull_in (m : F.LabelEmbedding D) {X : Type} {G : SimpleGraph X} (h : D.In G) : F.In G := by
  obtain ⟨f,hf,ha⟩ := h
  exact ⟨f ∘ m.v, hf.comp m.v.injective, fun i => by
    simpa only [Function.comp_apply, m.left, m.right] using ha (m.e i)⟩

theorem pull_simple (m : F.LabelEmbedding D) (h : D.Simple) : F.Simple := by
  intro i j hij
  apply m.e.injective; apply h; apply Prod.ext
  · exact (m.left i).trans ((congrArg m.v (Prod.mk.inj hij).1).trans (m.left j).symm)
  · exact (m.right i).trans ((congrArg m.v (Prod.mk.inj hij).2).trans (m.right j).symm)

variable (m : F.LabelEmbedding D) (k : ℕ)

def hubV : HubV F k ↪ HubV D k :=
  (Embedding.refl _).sumMap (m.v.sumMap (m.e.prodMap (Embedding.refl _)))

def hubE : HubE F k ↪ HubE D k := m.v.sumMap (m.e.prodMap (Embedding.refl _))

theorem hub_pos (i : F.E) (j : ℕ) :
    hubPos D k (m.e i) j = m.hubV k (hubPos F k i j) := by
  unfold hubPos
  split_ifs
  · rw [m.left]; rfl
  · rfl
  · rw [m.right]; rfl

theorem hub_color (x : HubV F k) : hubSide D k (m.hubV k x) = hubSide F k x := by
  rcases x with s | (x | ⟨e,i⟩)
  · rfl
  · change (D.side (m.v x) && _) = _; rw [m.color]; rfl
  · rfl

theorem hub_first (i : HubE F k) : hubFirst D k (m.hubE k i) = m.hubV k (hubFirst F k i) := by
  rcases i with x | ⟨e,j⟩
  · change Sum.inl (D.side (m.v x)) = _; rw [m.color]; rfl
  · exact m.hub_pos k e j.val

theorem hub_second (i : HubE F k) : hubSecond D k (m.hubE k i) = m.hubV k (hubSecond F k i) := by
  rcases i with x | ⟨e,j⟩
  · rfl
  · exact m.hub_pos k e (j.val+1)

/-- Lift an embedding by applying its edge map to the path index and leaving
all path positions and both apex labels unchanged. -/
def liftHub : (hub F k).LabelEmbedding (hub D k) where
  v := m.hubV k
  e := m.hubE k
  left i := by dsimp only [hub]; erw [m.hub_first k i, m.hub_second k i, m.hub_color]; split <;> rfl
  right i := by dsimp only [hub]; erw [m.hub_first k i, m.hub_second k i, m.hub_color]; split <;> rfl
  color := m.hub_color k

end Pat.LabelEmbedding
end Erdos571
