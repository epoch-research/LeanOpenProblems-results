import Submission.Upper.BounceCore

/-! # Bouncing by two and appending one at odd difference

All short edges here are actual host edges; fresh names ensure that the
resulting longer paths are simple. The inductive drawing statement is
simultaneous over all used ordered endpairs.
-/

namespace Erdos571.Local.Bounce
open Finset SimpleGraph Batch

variable {V : Type} {G : SimpleGraph V} {l m S : ℕ}

def Draw (G : SimpleGraph V) (l : ℕ) (x y : V) (T : Finset V) : Prop :=
  ∃ p : Segment G l, p.get 0 = x ∧ p.get l = y ∧ Avoid p T

private def snoc (p : Segment G l) (z : V) (e : G.Adj (p.get l) z)
    (fresh : ∀ i ≤ l, p.get i ≠ z) : Segment G (l+1) :=
  Segment.ofSeq (fun i ↦ if i ≤ l then p.get i else z)
    (by
      intro i hi b hb he
      split_ifs at he with h h' h'
      · exact Segment.inj h h' he
      · exact (fresh _ h he).elim
      · exact (fresh _ h' he.symm).elim
      · omega)
    (by
      intro i hi
      by_cases h : i < l
      · simpa only [if_pos h.le, if_pos (show i+1 ≤ l by omega)] using p.adj h
      · obtain rfl : i = l := by omega
        simpa using e)

open Classical in
/-- The old last vertex becomes internal, so it must be fresh for `T`;
the new last vertex was forbidden to the old interiors. -/
theorem draw_snoc {x y z : V} {T : Finset V} (path : Draw G l x y (insert z T))
    (hx : x ≠ z) (hy : y ∉ T) (e : G.Adj y z) : Draw G (l+1) x z T := by
  classical
  obtain ⟨p,hx₀,hy₀,avoid⟩ := path
  have fresh (i : ℕ) (hi : i ≤ l) : p.get i ≠ z := by
    rcases eq_or_ne i 0 with rfl | h₀
    · simpa [hx₀] using hx
    rcases hi.eq_or_lt with rfl | h'
    · simpa [hy₀] using e.ne
    · exact fun he ↦ avoid i (Nat.pos_of_ne_zero h₀) h' (he ▸ mem_insert_self z T)
  let q := snoc p z (hy₀ ▸ e) fresh
  have read (i : ℕ) (hi : i ≤ l+1) : q.get i = if i ≤ l then p.get i else z := Segment.get_ofSeq hi
  refine ⟨q,by simpa [read _ (Nat.zero_le _)] using hx₀,by simp [read _ le_rfl],?_⟩
  intro i hi hi'
  rw [read _ hi'.le,if_pos (by omega)]
  rcases (show i = l ∨ i < l by omega) with rfl | hh
  · simpa [hy₀] using hy
  · exact fun ht ↦ avoid i hi hh (mem_insert_of_mem ht)

variable {P : Finset (Segment G (m+1))}

/-- From a packed path take a fresh penultimate `z`; use the *same prefix*
with a fresh last vertex, draw recursively there, then append two edges. -/
theorem Core.draw_even (C : Core P S) (hm : 0 < m) (t : ℕ) {p : Segment G (m+1)}
    (hp : p ∈ P) (T : Finset V) (room : T.card + 2*t < S) :
    Draw G ((m+1)+2*t) (p.get 0) (p.get (m+1)) T := by
  classical
  induction t generalizing p T with
  | zero =>
    obtain ⟨q,⟨_,he⟩,hav⟩ := avoid_of_packed (C.pairs p hp) T (by omega)
    simp only [Nat.mul_zero,Nat.add_zero]
    exact ⟨q,congrArg Prod.fst he,congrArg Prod.snd he,hav⟩
  | succ t ih =>
    obtain ⟨q,⟨hq,he⟩,hav⟩ := avoid_of_packed (C.pairs p hp) T (by omega)
    let y := p.get (m+1)
    let z := q.get m
    have qe : q.get (m+1) = y := congrArg Prod.snd he
    have qs : q.get 0 = p.get 0 := congrArg Prod.fst he
    have zfresh : z ∉ T := hav m hm (by omega)
    have h₁ := card_insert_le y T
    have h₂ := card_insert_le z (insert y T)
    obtain ⟨u,hu,pre,ufresh⟩ := C.completion hq (insert y T) (by omega)
    have us : u.get 0 = p.get 0 := Eq.trans (by
      simpa only [initial_get _ (Nat.zero_le _)] using congrArg (fun r ↦ r.get 0) pre) qs
    have um : u.get m = z := by simpa only [initial_get _ le_rfl] using congrArg (fun r ↦ r.get m) pre
    have uz : u.get 0 ≠ z := fun e ↦ by
      have := Segment.inj (p := u) (Nat.zero_le _) (show m ≤ m+1 by omega) (e.trans um.symm); omega
    have uy : u.get 0 ≠ y := fun e ↦ by
      have := Segment.inj (p := p) (Nat.zero_le _) le_rfl (us.symm.trans e); omega
    have ez : G.Adj (u.get (m+1)) z := um ▸ (u.adj (by omega : m < m+1)).symm
    have ey : G.Adj z y := qe ▸ q.adj (by omega : m < m+1)
    have path := ih hu (insert z (insert y T)) (by omega)
    have lifted := draw_snoc (draw_snoc path uz ufresh ez) uy zfresh ey
    simpa only [us,show (m+1+2*t+1)+1 = m+1+2*(t+1) by omega] using lifted

/-- Turn repeated avoidable drawings into raw richness. -/
private theorem rich_of_draw {k Q : ℕ} {x y : V}
    (draw : ∀ T, T.card ≤ k*Q → Draw G k x y T) : RichEnds G k Q x y := by
  apply packed_of_avoid (ok := fun p ↦ p.get 0 = x ∧ p.get k = y)
  intro T hT
  obtain ⟨p,hs,he,hav⟩ := draw T hT
  exact ⟨p,⟨hs,he⟩,hav⟩

/-- Even difference: the support path is the whole retained path. -/
theorem Core.rich_even (C : Core P S) (hm : 0 < m) {k Q t : ℕ} (len : m+1+2*t = k)
    (room : k*Q+2*k+2 < S) {p : Segment G (m+1)} (hp : p ∈ P) :
    RichEnds G k Q (p.get 0) (p.get (m+1)) := by
  apply rich_of_draw
  intro T hT
  simpa only [len] using C.draw_even hm t hp T (by omega)

/-- Odd difference: the support is the prefix. Choose a fresh completion,
draw to it at length `k-1` avoiding the prefix end, and append its last edge
in reverse. -/
theorem Core.rich_odd (C : Core P S) (hm : 0 < m) {k Q t : ℕ} (len : m+1+2*t+1 = k)
    (room : k*Q+2*k+2 < S) {p : Segment G (m+1)} (hp : p ∈ P) :
    RichEnds G k Q ((initial p).get 0) ((initial p).get m) := by
  classical
  simp only [initial_get _ (Nat.zero_le _),initial_get _ le_rfl]
  apply rich_of_draw
  intro T hT
  obtain ⟨q,hq,pre,avoid⟩ := C.completion hp T (by omega)
  have qs : q.get 0 = p.get 0 := by simpa only [initial_get _ (Nat.zero_le _)] using congrArg (fun r ↦ r.get 0) pre
  have qm : q.get m = p.get m := by simpa only [initial_get _ le_rfl] using congrArg (fun r ↦ r.get m) pre
  have hne : q.get 0 ≠ p.get m := fun e ↦ by
    have := Segment.inj (p := q) (Nat.zero_le _) (show m ≤ m+1 by omega) (e.trans qm.symm); omega
  have hb := card_insert_le (p.get m) T
  have path := C.draw_even hm t hq (insert (p.get m) T) (by omega)
  have lifted := draw_snoc path hne avoid (qm ▸ (q.adj (by omega : m < m+1)).symm)
  simpa only [len,qs] using lifted

end Erdos571.Local.Bounce
