import FormalConjecturesUtil

/-! Join a left hand link to a right hand tail traversed in reverse. -/
namespace Erdos571.CK.HeavyJoin

open SimpleGraph Function
variable {V : Type*} {E : Type*} {G : SimpleGraph V} {s r : ℕ}

def route (p : Fin (s+2) → V) (q : Fin (r+1) → V) (i : Fin ((s+r)+2)) : V :=
  if h : i.val ≤ s+1 then p ⟨i.val, by omega⟩ else q ⟨s+r+1-i.val, by omega⟩

theorem route_left (p : Fin (s+2) → V) (q : Fin (r+1) → V) (i : Fin ((s+r)+2))
    (hi : i.val ≤ s+1) : route p q i = p ⟨i.val, by omega⟩ := dif_pos hi

theorem route_right (p : Fin (s+2) → V) (q : Fin (r+1) → V)
    (hgl : p (Fin.last (s+1)) = q (Fin.last r)) (i : Fin ((s+r)+2))
    (hi : s+1 ≤ i.val) : route p q i = q ⟨s+r+1-i.val, by omega⟩ := by
  unfold route
  split_ifs with h
  · convert hgl using 2 <;> apply Fin.ext <;> simp <;> omega
  · rfl

@[simp] theorem route_zero (p : Fin (s+2) → V) (q : Fin (r+1) → V) :
    route p q 0 = p 0 := by rw [route_left _ _ _ (by simp)] ; rfl

theorem route_last (p : Fin (s+2) → V) (q : Fin (r+1) → V)
    (hgl : p (Fin.last (s+1)) = q (Fin.last r)) : route p q (Fin.last (s+r+1)) = q 0 := by
  rw [route_right _ _ hgl _ (by simp)]
  congr 1; apply Fin.ext; simp

theorem route_step (p : Fin (s+2) → V) (q : Fin (r+1) → V)
    (hgl : p (Fin.last (s+1)) = q (Fin.last r))
    (hp : ∀ i : Fin (s+1), G.Adj (p i.castSucc) (p i.succ))
    (hq : ∀ i : Fin r, G.Adj (q i.castSucc) (q i.succ))
    (i : Fin (s+r+1)) : G.Adj (route p q i.castSucc) (route p q i.succ) := by
  by_cases hi : i.val < s+1
  · rw [route_left _ _ _ (by simpa using hi.le), route_left _ _ _ (by simp; omega)]
    exact hp ⟨i.val,hi⟩
  · rw [route_right _ _ hgl _ (by simp; omega),route_right _ _ hgl _ (by simp; omega)]
    convert (hq ⟨s+r-i.val, by omega⟩).symm using 2 <;> congr 1 <;> simp <;> omega

/-- Each interior site in the concatenation is either an interior link site or a
non-initial tail site.  In particular the glued joint is charged to the tail. -/
def routeSite (e : E) (i : Fin (s+r)) : (E × Fin s) ⊕ (E × Fin r) :=
  if h : i.val < s then .inl (e, ⟨i.val,h⟩) else .inr (e, ⟨s+r-1-i.val, by omega⟩)

lemma routeSite_inj : Function.Injective (fun ei : E × Fin (s+r) => routeSite ei.1 ei.2) := by
  rintro ⟨e,i⟩ ⟨f,k⟩ h
  simp only [routeSite] at h
  split_ifs at h with hi hk hk <;> simp_all [Prod.ext_iff]
  all_goals apply Fin.ext
  all_goals omega

lemma route_interior (p : E → Fin (s+2) → V) (q : E → Fin (r+1) → V)
    (hgl : ∀ e, p e (Fin.last (s+1)) = q e (Fin.last r)) (e : E) (i : Fin (s+r)) :
    route (p e) (q e) i.castSucc.succ = Sum.elim
      (fun a : E×Fin s => p a.1 a.2.castSucc.succ)
      (fun a : E×Fin r => q a.1 a.2.succ) (routeSite e i) := by
  unfold routeSite
  split_ifs with h
  · rw [route_left _ _ _ (by simp; omega)]; rfl
  · rw [route_right _ _ (hgl e) _ (by simp; omega)]
    simp only [Sum.elim_inr]
    congr 1; apply Fin.ext; simp; omega

end Erdos571.CK.HeavyJoin
