import Submission.HubReservoir

namespace Hub.RichPlace
open Function

variable {I E V : Type} {l h : ℕ} {G : SimpleGraph V}

/-- Join a rich `(l+1)`-link to a tail of length `h`, storing the common
endpoint just once, as the initial vertex of the tail. -/
def joinRoute (p : Seq V (l+1)) (t : Seq V h) : Seq V (l+h+1) :=
  fun i => if hi : i.val < l+1 then p ⟨i.val, by omega⟩
    else t ⟨i.val - (l+1), by omega⟩

private theorem join_left (p : Seq V (l+1)) (t : Seq V h) (hs : p (Fin.last _) = t 0)
    (i : Fin (l+h+1+1)) (a : Fin (l+1+1)) (hv : i.val = a.val) :
    joinRoute p t i = p a := by
  unfold joinRoute
  split <;> rename_i hi
  · congr 1; exact Fin.ext hv
  · have hal : a = Fin.last (l+1) := Fin.ext (by simp only [Fin.val_last]; omega)
    rw [hal, hs]
    congr 1; apply Fin.ext; simp only [Fin.val_zero]; omega

private theorem join_right (p : Seq V (l+1)) (t : Seq V h)
    (i : Fin (l+h+1+1)) (a : Fin (h+1)) (hv : i.val = l+1 + a.val) :
    joinRoute p t i = t a := by
  unfold joinRoute
  rw [dif_neg (by omega)]
  congr 1; apply Fin.ext; dsimp; omega

theorem join_start (p : Seq V (l+1)) (t : Seq V h) : joinRoute p t 0 = p 0 := by
  simp [joinRoute]

theorem join_end (p : Seq V (l+1)) (t : Seq V h) :
    joinRoute p t (Fin.last _) = t (Fin.last _) :=
  join_right _ _ _ _ (by simp only [Fin.val_last]; omega)

theorem join_walk (p : Seq V (l+1)) (t : Seq V h) (hs : p (Fin.last _) = t 0)
    (hp : IsWalk G p) (ht : IsWalk G t) : IsWalk G (joinRoute p t) := by
  intro i
  by_cases hi : i.val < l+1
  · let a : Fin (l+1) := ⟨i.val, hi⟩
    rw [join_left p t hs _ a.castSucc rfl, join_left p t hs _ a.succ rfl]
    exact hp a
  · let a : Fin h := ⟨i.val-(l+1), by omega⟩
    rw [join_right p t _ a.castSucc (by dsimp [a]; omega),
        join_right p t _ a.succ (by dsimp [a]; omega)]
    exact ht a

private theorem mid_left (p : Seq V (l+1)) (t : Seq V h) (hs : p (Fin.last _) = t 0)
    (i : Fin l) : mid (joinRoute p t) (i.castAdd h) = mid p i :=
  join_left _ _ hs _ _ rfl

private theorem mid_right (p : Seq V (l+1)) (t : Seq V h) (i : Fin h) :
    mid (joinRoute p t) (i.natAdd l) = t i.castSucc :=
  join_right _ _ _ _ (by simp; omega)

/-- Decode the packing order (stars, tails, rich interiors) into the slot
order used in `Placement`. This is onto even for empty edge sets and
zero-length tails. -/
private def decode : ((Bool ⊕ I) ⊕ (E × Fin h)) ⊕ (E × Fin l) →
    Bool ⊕ I ⊕ (E × Fin (l+h))
  | .inl (.inl (.inl b)) => .inl b
  | .inl (.inl (.inr i)) => .inr (.inl i)
  | .inl (.inr (e,a)) => .inr (.inr (e, a.natAdd l))
  | .inr (e,a) => .inr (.inr (e, a.castAdd h))

private theorem decode_surjective : Surjective (decode (I := I) (E := E) (l := l) (h := h)) := by
  rintro (b | (i | ⟨e,a⟩))
  · exact ⟨.inl (.inl (.inl b)), rfl⟩
  · exact ⟨.inl (.inl (.inr i)), rfl⟩
  · cases a using Fin.addCases with
    | left a => exact ⟨.inr (e,a), rfl⟩
    | right a => exact ⟨.inl (.inr (e,a)), rfl⟩

theorem join_injective (base : Bool ⊕ I → V) (p : E → Seq V (l+1)) (t : E → Seq V h)
    (hs : ∀ e, p e (Fin.last _) = t e 0)
    (hi : Injective (Sum.elim (Sum.elim base (fun q : E × Fin h => t q.1 q.2.castSucc))
      (fun q : E × Fin l => mid (p q.1) q.2))) :
    Injective (Sum.elim (fun b => base (.inl b)) (Sum.elim (fun i => base (.inr i))
      (fun q : E × Fin (l+h) => mid (joinRoute (p q.1) (t q.1)) q.2))) := by
  let eval := Sum.elim (fun b => base (.inl b)) (Sum.elim (fun i => base (.inr i))
      (fun q : E × Fin (l+h) => mid (joinRoute (p q.1) (t q.1)) q.2))
  let packed := Sum.elim (Sum.elim base (fun q : E × Fin h => t q.1 q.2.castSucc))
      (fun q : E × Fin l => mid (p q.1) q.2)
  have comm (s) : eval (decode s) = packed s := by
    rcases s with (((b | i) | ⟨e,a⟩) | ⟨e,a⟩)
    · rfl
    · rfl
    · exact mid_right _ _ _
    · exact mid_left _ _ (hs e) _
  intro a b he
  obtain ⟨u, rfl⟩ := decode_surjective a
  obtain ⟨v, rfl⟩ := decode_surjective b
  exact congrArg decode (hi ((comm u).symm.trans (he.trans (comm v))))

end Hub.RichPlace
