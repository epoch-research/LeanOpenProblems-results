import Submission.AnchorBase
import Submission.ColorReach

/-! # Boolean colouring and an internal edge of the rooted anchor transform -/

namespace Erdos571.Anchor
open SimpleGraph E571

variable {R U : Type} (T : SimpleGraph (R ⊕ U)) (c : R ⊕ U → Bool) (m : ℕ)

/-- Keep the old colour when the replacing path has odd length, and give all old vertices
colour `false` otherwise. Each oriented path starts with colour `false` and alternates. -/
def newColor : Vertex T m → Bool :=
  Sum.elim (Sum.elim (fun r => stretchedColor (m+1) (c (.inl r))) (fun b => !(stretchedColor (m+1) b)))
    (Sum.elim (fun u => stretchedColor (m+1) (c (.inr u))) (fun ⟨_,s⟩ => stepColor false (s.val+1)))

@[simp] theorem newColor_old (v : R ⊕ U) :
    newColor T c m (old T m v) = stretchedColor (m+1) (c v) := by cases v <;> rfl

@[simp] theorem newColor_hub (b : Bool) :
    newColor T c m (hub T m b) = !(stretchedColor (m+1) b) := rfl

@[simp] theorem newColor_inter (e : T.edgeSet) (i : Fin m) :
    newColor T c m (inter T m e i) = stepColor false (i.val+1) := rfl

theorem newColor_pt (hc : ∀ ⦃u v⦄, T.Adj u v → c u ≠ c v) (e : T.edgeSet)
    (i : Fin (m+2)) : newColor T c m (pt T c m e i) = stepColor false i.val := by
  obtain ⟨hsrc, hdst⟩ := color_src_dst T c hc e
  induction i using Fin.cases with
  | zero => simp [hsrc, stretchedColor]
  | succ i =>
    induction i using Fin.lastCases with
    | last =>
      change newColor T c m (pt T c m e (Fin.last (m+1))) = stepColor false (m+1)
      rw [pt_last, newColor_old, hdst]
      by_cases h : (m+1)%2 = 0 <;> simp [stretchedColor, stepColor, h]
    | cast i => rw [pt_mid]; rfl

theorem newColor_path_ne (hc : ∀ ⦃u v⦄, T.Adj u v → c u ≠ c v) (e : T.edgeSet)
    (i : Fin (m+1)) :
    newColor T c m (pt T c m e i.castSucc) ≠ newColor T c m (pt T c m e i.succ) := by
  rw [newColor_pt T c m hc, newColor_pt T c m hc, Fin.val_succ, Fin.val_castSucc, stepColor_succ]
  cases stepColor false i.val <;> decide

/-- The new colouring separates the endpoints of every transformed edge. -/
theorem newColor_proper (hc : ∀ ⦃u v⦄, T.Adj u v → c u ≠ c v) ⦃u v⦄
    (h : (graph T c m).Adj u v) : newColor T c m u ≠ newColor T c m v := by
  obtain ⟨a, ha⟩ := h.1
  rcases a with x | ⟨e,i⟩
  · change s(hub T m (c (.inr x)),old T m (.inr x)) = s(u,v) at ha
    rcases Sym2.eq_iff.mp ha with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp
  · change s(pt T c m e i.castSucc, pt T c m e i.succ) = s(u,v) at ha
    rcases Sym2.eq_iff.mp ha with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact newColor_path_ne T c m hc e i
    · exact (newColor_path_ne T c m hc e i).symm

lemma graph_isBipartite (hc : ∀ ⦃u v⦄, T.Adj u v → c u ≠ c v) :
    (graph T c m).IsBipartite := bipartite_of_boolColor _ (newColor_proper T c m hc)

/-- An edge between unrooted vertices ensures that both colour classes contain unrooted vertices. -/
lemma hasBothFreeColors_of_internalEdge (hc : ∀ ⦃u v⦄, T.Adj u v → c u ≠ c v)
    (hi : ∃ u v : U, T.Adj (.inr u) (.inr v)) (b : Bool) : ∃ u : U, c (.inr u) = b := by
  obtain ⟨u, v, huv⟩ := hi
  have hne := hc huv
  by_cases h : c (.inr u) = b
  · exact ⟨u, h⟩
  · exact ⟨v, by cases b <;> cases hu : c (.inr u) <;> cases hv : c (.inr v) <;> simp_all⟩

/-- At least one edge between free vertices is preserved in the transformed template. -/
lemma internalEdge_graph (hc : ∀ ⦃u v⦄, T.Adj u v → c u ≠ c v)
    (hi : ∃ u v : U, T.Adj (.inr u) (.inr v)) :
    ∃ u v : FreeV T m, (graph T c m).Adj (.inr u) (.inr v) := by
  obtain ⟨u,v,huv⟩ := hi
  let e : T.edgeSet := ⟨s(.inr u,.inr v),huv⟩
  have he := mk_src_dst T c e
  change s(src T c e,dst T c e) = s(.inr u,.inr v) at he
  have hs : ∃ u₀ v₀ : U, src T c e = .inr u₀ ∧ dst T c e = .inr v₀ := by
    rcases Sym2.eq_iff.mp he with h | h
    · exact ⟨u,v,h⟩
    · exact ⟨v,u,h⟩
  obtain ⟨u₀,v₀,hs,hd⟩ := hs
  let i : Fin (m+1) := 0
  have hp : (graph T c m).Adj (pt T c m e i.castSucc) (pt T c m e i.succ) :=
    ⟨⟨.inr (e,i),rfl⟩, fun h => newColor_path_ne T c m hc e i (congrArg _ h)⟩
  change (graph T c m).Adj (pt T c m e 0) (pt T c m e (0 : Fin (m+1)).succ) at hp
  rw [pt_zero, hs] at hp
  cases m with
  | zero =>
    change (graph T c 0).Adj _ (pt T c 0 e (Fin.last 1)) at hp
    rw [pt_last,hd] at hp
    exact ⟨.inl u₀,.inl v₀,hp⟩
  | succ m =>
    change (graph T c (m+1)).Adj _ (pt T c (m+1) e (0 : Fin (m+1)).castSucc.succ) at hp
    rw [pt_mid] at hp
    exact ⟨.inl u₀,.inr (e,0),hp⟩

end Erdos571.Anchor
