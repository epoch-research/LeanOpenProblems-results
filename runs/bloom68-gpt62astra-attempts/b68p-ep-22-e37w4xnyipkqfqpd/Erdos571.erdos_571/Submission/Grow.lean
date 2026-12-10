import Submission.GrowPower

/-! A routing of a positive old power in a properly two-colored host contains a
part-respecting copy of the corresponding grown power. No connectedness of the
old shape or its power is needed. -/

namespace E571

namespace Growth

private def paint (s b : Bool) := if b then !s else s

private theorem paint_not (s b : Bool) : paint s (!b) = !(paint s b) := by
  cases s <;> cases b <;> rfl

/-- Spokes synchronize all old vertices on each old side. One chain suffices
to synchronize the two sides, even if the old graph has isolated vertices. -/
theorem routed_side {H : Shape} {m : ℕ} (e₀ : H.E) (C : SV H m → Bool)
    (hs : ∀ v : H.V, C (.inl (H.side v)) ≠ C (.inr (.inl v)))
    (hp : ∀ (e : H.E) (i : Fin (m+1)), C (vertexAt e i.castSucc) ≠ C (vertexAt e i.succ)) :
    ∃ s : Bool, ∀ w, C w = (if side H m w then !s else s) := by
  let s := !(C (.inl false))
  have ho (v : H.V) : C (.inr (.inl v)) = !(C (.inl (H.side v))) := Bool.eq_not_of_ne (hs v).symm
  have path (e : H.E) (i : Fin (m+2)) : C (vertexAt e i) = paint s i.val.bodd := by
    refine Fin.induction ?_ (fun j ih => ?_) i
    · simpa [paint,s] using ho (H.src e)
    · rw [Bool.eq_not_of_ne (hp e j).symm, ih]
      change (!(paint s j.val.bodd)) = paint s j.val.succ.bodd
      rw [Nat.bodd_succ, paint_not]
  have hub (b : Bool) : (!(C (.inl b))) = paint s (oldSide m b) := by
    cases b
    · rfl
    · change (!(C (.inl true))) = paint s (m+1).bodd
      simpa only [at_last, Fin.val_last, ho, H.dst_side] using path e₀ (Fin.last (m+1))
  refine ⟨s,?_⟩
  rintro (b | v | ⟨e,j⟩)
  · change C (.inl b) = paint s (!(oldSide m b))
    rw [paint_not, ←hub, Bool.not_not]
  · exact (ho v).trans (hub _)
  · change C (.inr (.inr (e,j))) = paint s (j.val+1).bodd
    simpa only [at_inner, Fin.val_succ, Fin.val_castSucc] using path e j.castSucc.succ

end Growth

namespace Rooted
open Growth

/-- A routed skeleton contains the powered growth, with a single global choice
of host side. The two positivity hypotheses supply one powered edge; the
vertex identification itself is valid also at `t = 0`. -/
theorem fits_grow_of_routed (P : Rooted) {m t : ℕ} {W : Type} {G : SimpleGraph W} {c : W → Bool}
    (ht : 0 < t) (hb : 0 < P.b) (hc : ∀ ⦃u v⦄, G.Adj u v → c u ≠ c v)
    (hr : Routed (P.power t) m G) : ((P.grow m).power t).Fits G c := by
  obtain ⟨e₀⟩ : Nonempty P.E := Fintype.card_pos_iff.mp hb
  obtain ⟨f,hs,hp⟩ := hr
  obtain ⟨s,hcolor⟩ := routed_side (H := P.power t) (m := m) (⟨0,ht⟩,e₀)
    (fun w => c (f w)) (fun v => hc (hs v)) (fun e j => hc (hp e j))
  have had (k : Fin t) (x : Edge P m) :
      G.Adj (f (P.growLift m k (left P m x))) (f (P.growLift m k (right P m x))) := by
    rcases x with u | ⟨e,i⟩
    · have h := hs (P.place k u)
      change G.Adj (f (.inl (P.side (P.forget (P.place k u))))) _ at h
      rw [forget_place] at h; exact h
    · rw [left, right, growLift_at, growLift_at]; exact hp (k,e) i
  refine ⟨f ∘ P.growPowerEquiv m t, s, f.injective.comp (P.growPowerEquiv m t).injective, ?_, ?_⟩
  · intro v
    obtain ⟨k,w,rfl⟩ := (P.grow m).exists_place_of_pos ht v
    change c (f (P.growPowerEquiv m t ((P.grow m).place k w))) =
      (if (P.grow m).side ((P.grow m).forget ((P.grow m).place k w)) then !s else s)
    rw [(P.grow m).forget_place, P.growPowerEquiv_place m k w, hcolor, P.side_growLift m k w]
    rfl
  · rintro ⟨k,x⟩
    change G.Adj (f (P.growPowerEquiv m t ((P.grow m).place k (ends P m x).1)))
      (f (P.growPowerEquiv m t ((P.grow m).place k (ends P m x).2)))
    rw [growPowerEquiv_place, growPowerEquiv_place]
    unfold ends; split <;> first | exact had k x | exact (had k x).symm

end Rooted
end E571
