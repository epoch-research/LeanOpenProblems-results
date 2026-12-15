import Submission.Wings
import Submission.Paired

namespace EP713
open Finset
open scoped Classical
variable {V : Type}

-- A beat stores the positive position minus one. Thus joints (after
-- whole letters) have odd indices and midpoints have even indices.
private def jointKey : Joint → Beat
  | none => none
  | some (w,i,j) => some (w,i,⟨2*j.val + 1, by omega⟩)

private def centerKey (s : Letter) (o : Occ) : Beat :=
  let z := location s.1 o.1
  some (z.1,z.2,⟨2*(offset s.2 o.2).val, by omega⟩)

private lemma jointKey_inj : Function.Injective jointKey := by
  rintro (_ | ⟨w,i,j⟩) (_ | ⟨w',i',j'⟩) h
  · rfl
  · cases h
  · cases h
  · simp only [jointKey, Option.some.injEq, Prod.mk.injEq, Fin.mk.injEq] at h ⊢
    exact ⟨h.1,h.2.1,Fin.ext (by omega)⟩

private lemma centerKey_inj : Function.Injective (fun z : Letter × Occ => centerKey z.1 z.2) := by
  have loc : ∀ (a c : Fin 5) (i k : Bool), location a i = location c k → a = c ∧ i = k := by
    decide +kernel
  have off : ∀ (b d : Fin 3) (j l : Bool), offset b j = offset d l → b = d ∧ j = l := by
    decide +kernel
  rintro ⟨⟨a,b⟩,i,j⟩ ⟨⟨c,d⟩,k,l⟩ h
  simp only [centerKey, Option.some.injEq, Prod.mk.injEq, Fin.mk.injEq] at h
  obtain ⟨rfl,rfl⟩ := loc a c i k (Prod.ext h.1 h.2.1)
  obtain ⟨rfl,rfl⟩ := off b d j l (Fin.ext (by omega))
  rfl

private lemma key_ne (j : Joint) (s : Letter) (o : Occ) : jointKey j ≠ centerKey s o := by
  rcases j with _ | ⟨w,i,k⟩
  · simp [jointKey, centerKey]
  · intro h
    simp only [jointKey, centerKey, Option.some.injEq, Prod.mk.injEq, Fin.mk.injEq] at h
    omega

-- The local position zero is shared with the preceding stroke, or
-- with the other wing at the common start.
private def event (w : Bool) (i : Fin 5) : ℕ → Beat
  | 0 => if i = 0 then none else some (w,i-1,11)
  | n+1 => some (w,i,⟨n%12, Nat.mod_lt _ (by decide)⟩)

private lemma seen_event (x : V) (S : Bool → Fin 5 → Stroke V)
    (chain : ∀ w i, (S w i).p 0 = if i = 0 then x else (S w (i-1)).p 12)
    (w : Bool) (i : Fin 5) (n : ℕ) (hn : n ≤ 12) :
    seen x S (event w i n) = (S w i).p n := by
  cases n with
  | zero =>
    rw [event, chain]
    split <;> rfl
  | succ n =>
    simp only [event, seen, Nat.mod_eq_of_lt (show n < 12 by omega)]

private lemma jointKey_port : ∀ (s : Letter) (b : Bool) (o : Occ),
    jointKey (port s b o) = event (location s.1 o.1).1 (location s.1 o.1).2
      (entry (s.2,b) o.2) := by decide +kernel

private lemma centerKey_event : ∀ (s : Letter) (o : Occ),
    centerKey s o = event (location s.1 o.1).1 (location s.1 o.1).2
      (centerPos s.2 o.2) := by decide +kernel

theorem stage_block (F : Canvas V) (x : V) (S : Bool → Fin 5 → Stroke V)
    (chain : ∀ w i, (S w i).p 0 = if i = 0 then x else (S w (i-1)).p 12)
    (paired : ∀ a : Fin 5, let j := location a false; let k := location a true
      Stroke.Paired F (S j.1 j.2) (S k.1 k.2))
    (inj : Function.Injective (seen x S)) : False := by
  let T (a : Fin 5) (u : Bool) := S (location a u).1 (location a u).2
  have hp (a : Fin 5) : Stroke.Paired F (T a false) (T a true) := paired a
  let c (s : Letter) (b : Bool) := (T s.1 false).label (s.2,b)
  have hx (s : Letter) (b : Bool) (o : Occ) : seen x S (jointKey (port s b o)) =
      (T s.1 o.1).p (entry (s.2,b) o.2) := by
    rw [jointKey_port]
    exact seen_event x S chain _ _ _ (entry_le _ _)
  have hy (s : Letter) (o : Occ) : seen x S (centerKey s o) =
      (T s.1 o.1).p (centerPos s.2 o.2) := by
    rw [centerKey_event]
    exact seen_event x S chain _ _ _ (by unfold centerPos; omega)
  refine F.blocked (fun j => seen x S (jointKey j)) (fun s o => seen x S (centerKey s o)) c
    (inj.comp jointKey_inj) (inj.comp centerKey_inj)
    (fun j s o h => key_ne j s o (inj h)) ?_ ?_
  · rintro s b ⟨u,v⟩
    rw [hx, hy]
    cases u
    · exact (hp s.1).left.trace.arrow (s.2,b) v
    · have h := (hp s.1).right.trace.arrow (s.2,b) v
      rw [(hp s.1).same] at h
      exact h
  · intro s b
    simp only [bank_four, hx]
    exact (hp s.1).four (s.2,b)

end EP713
