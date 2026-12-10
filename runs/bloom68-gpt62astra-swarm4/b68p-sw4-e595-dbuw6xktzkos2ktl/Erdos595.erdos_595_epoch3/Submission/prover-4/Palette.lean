import Submission.Cover
import Submission.WinBound

/-!
# Comparison at a late round

If no scheduled role can win now, each of them has a tape on which the probe's
code agrees with a past win. The winning batch from an earlier role contributes
an actual ticket to the pool of every later role. Its color at the probe must be
new, or the two matching codes would give a monochromatic triangle.
-/
namespace Erdos595.Protocol
open Cardinal Set
variable {I R B : Type} [LinearOrder I]

private theorem slot_adj (F : Frame I R) (p : Play I R B) {v : R} {t : Set I} {i j : I}
    (b : B) (tested : Active F p i v t) (hj : j ∈ pool F p v) :
    (Trace.graph F.geom).Adj (slot p j (v,t)) (vertex p i b) :=
  .inl ⟨{ lt := hj.1.trans_le tested.1, agrees := fun _ _ => rfl, addr := (v,t),
          tested := ⟨tested.1, tested.2.1, tested.2.2.1, tested.2.2.2⟩,
          beforeBirth := hj.1, source := hj.2, key := rfl }⟩

/-- Evidence of one matching earlier win, on one particular live tape. -/
private structure Match (F : Frame I R) (c : Paint I R B) (p : Play I R B) (a : I) (v : R) where
  tape : Set I
  row : I
  active : Active F p a v tape
  past : row < a
  won : (p row).winner = some v
  eqcode : code F c p a (p a).rep v tape = code F c p row (p row).rep v tape

private def palette (F : Frame I R) (c : Paint I R B) (p : Play I R B) (a : I) (v : R)
    (t : Set I) : Set ℕ :=
  {n | ∃ j, j < a ∧ j ∈ pool F p v ∧ c (vertex p a (p a).rep) (slot p j (v,t)) = n}

omit [LinearOrder I] in
private theorem pick_common {s t : Set I} (hs : s.Nonempty) (eq : pick s = pick t) :
    ∃ j, j ∈ s ∧ j ∈ t := by
  classical
  by_cases ht : t.Nonempty
  · have e : hs.choose = ht.choose := by simpa [pick, hs, ht] using eq
    exact ⟨hs.choose, hs.choose_spec, e ▸ ht.choose_spec⟩
  · simp [pick,hs,ht] at eq

private theorem palette_ne (F : Frame I R) (c : Paint I R B) (p : Play I R B)
    (hof : Follows F c p) (symm : ∀ x y, c x y = c y x)
    (safe : Cover.TriSafe (Trace.graph F.geom) c)
    {a : I} {v w : R} (mv : Match F c p a v) (mw : Match F c p a w)
    (hvw : F.pref v w ∧ ∀ j, (p j).winner = some v → j < F.birth w) :
    palette F c p a v mv.tape ≠ palette F c p a w mw.tape := by
  intro eq
  let b := slot p mv.row (w,mw.tape)
  let x := vertex p a (p a).rep
  let n := c x b
  have hb : mv.row ∈ pool F p w := ⟨hvw.2 _ mv.won, v, mv.won, hvw.1⟩
  have hn : n ∈ palette F c p a w mw.tape := ⟨mv.row, mv.past, hb, rfl⟩
  rw [←eq] at hn
  let S (i : I) : Set I := {s | s < i ∧ s ∈ pool F p v ∧
      c (vertex p i (p i).rep) (slot p s (v,mv.tape)) = n}
  have hs : (S a).Nonempty := hn
  have pick_eq : pick (S a) = pick (S mv.row) := congrFun mv.eqcode n
  obtain ⟨s, sa, sr⟩ := pick_common hs pick_eq
  have hn' := hof.novel _ _ mv.won
  have actr : Active F p mv.row v mv.tape :=
    ⟨hn'.1, hn'.2.1, (mv.active.2.2.2 _ hn'.1 mv.past).mpr mv.won,
      fun j bj hj => mv.active.2.2.2 j bj (hj.trans mv.past)⟩
  let k := slot p s (v,mv.tape)
  have hbs : c b k = n := (hof.batch mv.row (w,mw.tape) (v,mv.tape) s sr.1).trans sr.2.2
  have hks : c k x = n := (symm k x).trans sa.2.2
  exact safe x b k (slot_adj F p _ mw.active hb).symm
    (slot_adj F p _ actr sr.2.1).symm (slot_adj F p _ mv.active sa.2.1)
    hbs.symm (hbs.trans hks.symm)

/-- A complete play and the triangle-safe coloring that generated it are incompatible. -/
theorem impossible_play (F : Frame I R) (c : Paint I R B) (p : Play I R B)
    (hof : Follows F c p) (symm : ∀ x y, c x y = c y x)
    (safe : Cover.TriSafe (Trace.graph F.geom) c) : False := by
  classical
  obtain ⟨a, large, live, pair⟩ := F.late (fun j => (p j).winner) (win_bound F c p hof)
  have nonnovel (v : R) : ¬Novel F c p a (p a).rep v := by
    intro hn
    obtain ⟨u, hu⟩ := hof.chooseWinner a ⟨v, hn⟩
    exact (live u (hof.novel a u hu).2.1).2 hu
  have hasMatch (v : F.schedule a) : Nonempty (Match F c p a v.1) := by
    by_contra none
    apply nonnovel v
    refine ⟨(live v v.2).1, v.2, ?_⟩
    intro t ht j hj hw he
    exact none ⟨⟨t,j,ht,hj,hw,he⟩⟩
  let m (v : F.schedule a) := Classical.choice (hasMatch v)
  let P (v : F.schedule a) : Set ℕ := palette F c p a v (m v).tape
  have inj : Function.Injective P := by
    intro v w he
    by_contra h
    rcases pair v v.2 w w.2 (fun e => h (Subtype.ext e)) with h' | h'
    · exact palette_ne F c p hof symm safe (m v) (m w) h' he
    · exact palette_ne F c p hof symm safe (m w) (m v) h' he.symm
  exact large.not_ge ((mk_le_of_injective inj).trans_eq mk_set_nat)

end Erdos595.Protocol
