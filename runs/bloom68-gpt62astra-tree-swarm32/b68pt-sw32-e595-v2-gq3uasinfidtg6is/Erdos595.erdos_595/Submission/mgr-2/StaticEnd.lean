import Submission.StaticRun

/-! # Endgame for the marker graph -/

namespace Erdos595.Static

open Erdos595.Sizes

universe u
variable {A I L J : Type u} [LinearOrder A] [LinearOrder I]

private theorem below_mark_key (f : A → Frame A I L J) {high low : A} (h : low < high)
    (s : Tag I) (m : Master A I L) (ha : Active f high m) (k : L) (j : J)
    (hk : k = m high s.src) : Below (markAt f low s m) (pointAt f high k j) := by
  exact ⟨h, fun _ _ => rfl, s, m, ha, rfl, rfl, hk⟩

/-- The two partition relations and the stage invariants force a monochromatic triangle. -/
theorem mono_of_run (c : Point A I L J → Point A I L J → ℕ) (f : A → Frame A I L J)
    (hrun : ∀ a, TwinGood c f a ∧ Rich c f a)
    (htri : ∀ q : A → A → ℕ, ∃ a b v, a < b ∧ b < v ∧ q v b = q b a ∧ q b a = q v a)
    (hsh : ∀ d : Tag I → (A → A → ℕ), ∃ t s, t.tgt = s.src ∧ d t = d s) :
    ∃ x y z : Point A I L J,
      (graph A I L J).Adj x y ∧ (graph A I L J).Adj y z ∧ (graph A I L J).Adj x z ∧
      c x y = c y z ∧ c y z = c x z := by
  classical
  let M : Master A I L := fun b => (f b).e
  have hM (b : A) : Active f b M := fun _ _ => rfl
  let d : Tag I → A → A → ℕ := fun t a b => ray c f a t M b
  obtain ⟨t,s,hts,heq⟩ := hsh d
  obtain ⟨a,b,v,hab,hbv,h1,h2⟩ := htri (d t)
  have hav := lt_trans hab hbv
  obtain ⟨m,hm,hcode,hkey⟩ := (hrun v).2 M (hM v) rfl t.src s.src
  have hmkey : M b t.tgt = m b s.src := by rw [hts, hm b hbv]
  let x := pointAt f v (M v t.src) ((f v).phi (t,M))
  let y := markAt f b t M
  let z := markAt f a s m
  have xy : Below y x := below_mark_key f hbv t M (hM v) _ _ rfl
  have yz : Below z y := below_mark_key f hab s m (fun l h => hm l (lt_trans h hbv)) _ _ hmkey
  have xz : Below z x := below_mark_key f hav s m hm _ _ hkey.symm
  have hrs (p q : A) (hp : p ≤ v) (hq : q < p) : ray c f p s m q = d t p q := by
    have h := congrFun (congrFun (congrFun hcode p) s) q
    have h' : ray c f p s m q = d s p q := by simpa [code, hp, hq, d] using h
    exact h'.trans (congrFun (congrFun heq.symm p) q)
  have hyz : c y z = d t b a := by
    calc
      c y z = c (pointAt f b (m b s.src) ((f b).phi (t,M))) z := by
        simp only [y, markAt, hmkey]
      _ = ray c f b s m a := (hrun b).1 (m b s.src) (t,M) (s,m) a s m hab
      _ = d t b a := hrs b a hbv.le hab
  have hxz : c x z = d t v a := by
    calc
      c x z = c (pointAt f v (m v s.src) ((f v).phi (t,M))) z := by rw [hkey]
      _ = ray c f v s m a := (hrun v).1 (m v s.src) (t,M) (s,m) a s m hav
      _ = d t v a := hrs v a le_rfl hav
  exact ⟨x,y,z,Or.inr xy,Or.inr yz,Or.inr xz,h1.trans hyz.symm,hyz.trans (h2.trans hxz.symm)⟩

end Erdos595.Static
