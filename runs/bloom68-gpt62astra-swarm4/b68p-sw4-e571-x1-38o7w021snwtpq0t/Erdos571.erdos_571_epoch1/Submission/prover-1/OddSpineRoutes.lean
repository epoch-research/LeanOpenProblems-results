import Submission.OddSpineSchedule

/-! # Reading all oriented links from a completed odd spine

The interleaved main rows are `L₀,R₀,L₁,…,R_{b-1},L_b`. Each has `q` naked
leaves on the opposite side. `Stubs` has an injective assignment of the
originals *and* every positive path coordinate. It exports the four fields of
a `SP.PrefixSystem` plus a rich-to-tip promise at the typed destination.
-/

namespace Erdos571.OddSpine
open Function Finset SimpleGraph OddStep
noncomputable section
variable {V : Type*} {G : SimpleGraph V} {S : Finset V} {R : V → V → Prop}

/-- `g` in the prefix-system interface is `orig`, not the embedding of all the
slots. `points` also witnesses freshness at the *last* coordinate of each stub. -/
structure Stubs {O E : Type*} (G : SimpleGraph V) (R : V → V → Prop) (src dst : E → O) (r : ℕ) where
  points : O ⊕ (E × Fin r) ↪ V
  routes : ∀ e, Routed G R (points (.inl (src e))) (points (.inl (dst e)))
    (fun z => points (.inr (e,z)))

namespace Stubs
variable {O E O' E' : Type*} {s d : E → O} {r : ℕ}
variable (P : Stubs G R s d r)

def orig : O ↪ V := Function.Embedding.inl.trans P.points
def tail (e : E) : SP.Path G r := (P.routes e).choose
theorem start (e) : (P.tail e).start = P.orig (s e) := (P.routes e).choose_spec.1
theorem coord (e) (z : Fin r) : (P.tail e).val z.succ = P.points (.inr (e,z)) :=
  (P.routes e).choose_spec.2.1 z
theorem red (e) : R (P.orig (d e)) (P.tail e).finish := (P.routes e).choose_spec.2.2

theorem fresh (e) (i : Fin (r+1)) (hi : 0 < i.val) (w) : (P.tail e).val i ≠ P.orig w := by
  cases i using Fin.cases with
  | zero => exact (Nat.lt_irrefl 0 hi).elim
  | succ z => rw [P.coord]; exact P.points.injective.ne Sum.inr_ne_inl

theorem sep {a b : E} (ne : a ≠ b) (i l : Fin (r+1)) (hi : 0 < i.val) (hl : 0 < l.val) :
    (P.tail a).val i ≠ (P.tail b).val l := by
  cases i using Fin.cases with
  | zero => exact (Nat.lt_irrefl 0 hi).elim
  | succ i => cases l using Fin.cases with
    | zero => exact (Nat.lt_irrefl 0 hl).elim
    | succ l => rw [P.coord,P.coord]; exact P.points.injective.ne (by simp [ne])

/-- Restrict originals and incidences, preserving their typed endpoints. -/
def pull {s' d' : E' → O'} (u : O' ↪ O) (v : E' ↪ E)
    (hs : ∀ e, u (s' e) = s (v e)) (hd : ∀ e, u (d' e) = d (v e)) : Stubs G R s' d' r where
  points := (u.sumMap (v.prodMap (.refl _))).trans P.points
  routes e := by
    change Routed _ _ (P.points (.inl (u (s' e)))) (P.points (.inl (u (d' e)))) _
    rw [hs,hd]; exact P.routes (v e)
end Stubs

/-- Left rows have indices `0,…,b`; right rows have indices `0,…,b-1`. -/
abbrev Row (b : ℕ) := Fin (b+1) ⊕ Fin b
abbrev Original (b q t : ℕ) := Row b × (Fin (t+1) ⊕ Fin q)
/-- A right main to its parent, successor, or leaf; or a naked R on a left main. -/
abbrev ShadowEdge (b q : ℕ) := (Fin b × Arm q) ⊕ (Fin (b+1) × Fin q)
abbrev Edge (b q t : ℕ) := Fin t × ShadowEdge b q

variable {b q t r : ℕ}

def src : Edge b q t → Original b q t
  | (l,.inl (k,_)) => (.inr k,.inl l.succ)
  | (_,.inr (k,a)) => (.inl k,.inr a)

def dst : Edge b q t → Original b q t
  | (l,.inl (k,.inl _)) => (.inl k.castSucc,.inl l.succ)
  | (l,.inl (k,.inr (.inl _))) => (.inl k.succ,.inl l.succ)
  | (_,.inl (k,.inr (.inr a))) => (.inr k,.inr a)
  | (l,.inr (k,_)) => (.inl k,.inl l.succ)

theorem src_ne_dst (e : Edge b q t) : src e ≠ dst e := by
  rcases e with ⟨l,⟨k,a|a|z⟩|⟨k,a⟩⟩ <;> simp [src,dst]

namespace Keys
abbrev Slots (b q t r : ℕ) := Slot b q q t r

def armL (k : Fin (b+1)) (a : Fin q) (z : NakedSlot t r) : Slots b q t r :=
  Fin.lastCases (.inr (.inr (a,z))) (fun k => .inr (.inl (k,.inl (a,z)))) k

def atPair (k : Fin b) (z : PairSlot q t r) : Slots b q t r := .inr (.inl (k,.inr z))

def node : Original b q t → Slots b q t r
  | (.inl k,.inl z) => Table.leftKey k z
  | (.inl k,.inr a) => armL k a (.inl ())
  | (.inr k,.inl z) => atPair k (.inl (.inl z))
  | (.inr k,.inr a) => atPair k (.inl (leaf a))

def pos : Edge b q t × Fin r → Slots b q t r
  | ((l,.inl (k,a)),z) => atPair k (.inr ((l,a),z))
  | ((l,.inr (k,a)),z) => armL k a (.inr (l,z))

private def decN (k : Fin (b+1)) (a : Fin q) : NakedSlot t r → Original b q t ⊕ (Edge b q t × Fin r)
  | .inl _ => .inl (.inl k,.inr a)
  | .inr (l,z) => .inr ((l,.inr (k,a)),z)

private def dec : Slots b q t r → Original b q t ⊕ (Edge b q t × Fin r)
  | .inl z => .inl (.inl 0,.inl z)
  | .inr (.inl (k,.inl (a,z))) => decN k.castSucc a z
  | .inr (.inl (k,.inr (.inl (.inl z)))) => .inl (.inr k,.inl z)
  | .inr (.inl (k,.inr (.inl (.inr (.inl z))))) => .inl (.inl k.succ,.inl z)
  | .inr (.inl (k,.inr (.inl (.inr (.inr a))))) => .inl (.inr k,.inr a)
  | .inr (.inl (k,.inr (.inr ((l,a),z)))) => .inr ((l,.inl (k,a)),z)
  | .inr (.inr (a,z)) => decN (Fin.last b) a z

private theorem dec_armL (k : Fin (b+1)) (a : Fin q) (z : NakedSlot t r) :
    dec (armL k a z) = decN k a z := by cases k using Fin.lastCases <;> simp [armL,dec]

/-- A single embedding into the storage chart for originals and positive
coordinates, constructed independently of the host graph. -/
def key : Original b q t ⊕ (Edge b q t × Fin r) ↪ Slots b q t r :=
  ⟨Sum.elim node pos,(show LeftInverse dec (Sum.elim node pos) from by
    rintro (⟨k|k,z|a⟩ | ⟨⟨l,⟨k,a⟩|⟨k,a⟩⟩,z⟩)
    · cases k using Fin.cases <;> rfl
    · exact dec_armL k a _
    · rfl
    · rfl
    · rfl
    · exact dec_armL k a _).injective⟩
end Keys

namespace Partial
variable (P : Partial G S R b q q t r)

private theorem routed_key (e : Edge b q t) : Routed G R
    (P.tab.read (Keys.node (src e))) (P.tab.read (Keys.node (dst e)))
    (fun z => P.tab.read (Keys.pos (e,z))) := by
  rcases e with ⟨l,⟨k,x|x|a⟩|⟨k,a⟩⟩
  · change Routed _ _ _ (P.tab.read (Table.leftKey k.castSucc l.succ)) _
    rw [Table.read_leftKey]; exact (P.pair k).route (l,.inl x)
  · exact (P.pair k).route (l,.inr (.inl x))
  · exact (P.pair k).route (l,.inr (.inr a))
  · change Routed _ _ (P.tab.read (Keys.armL k a (.inl ())))
      (P.tab.read (Table.leftKey k l.succ)) (fun z => P.tab.read (Keys.armL k a (.inr (l,z))))
    rw [Table.read_leftKey]
    cases k using Fin.lastCases with
    | last => simpa only [Keys.armL,Fin.lastCases_last,Table.read] using P.here a l
    | cast k => simpa only [Keys.armL,Fin.lastCases_castSucc,Table.read] using P.past k a l

def stubs : Stubs G R (src (b:=b) (q:=q) (t:=t)) dst r :=
  ⟨Keys.key.trans P.labels, P.routed_key⟩

theorem anchor (u : Row b) (l : Fin t) :
    G.Adj (P.stubs.orig (u,.inl 0)) (P.stubs.orig (u,.inl l.succ)) := by
  cases u with
  | inl k =>
    change G.Adj (P.tab.read (Table.leftKey k 0)) (P.tab.read (Table.leftKey k l.succ))
    simpa only [Table.read_leftKey] using (P.fits k).adj l
  | inr k => exact (P.pair k).right l
end Partial

/-- The full uniform skeleton has all `2*b+1` main stars and all their `q`
naked leaves, even the very last left row. Every incidence still knows its
actual original and which L-end is rich to its tip. -/
theorem Needs.uniform (need : Needs S R q r b q t G) :
    ∃ P : Stubs G R (src (b:=b) (q:=q) (t:=t)) dst r,
      ∀ u : Row b, ∀ l : Fin t, G.Adj (P.orig (u,.inl 0)) (P.orig (u,.inl l.succ)) := by
  obtain ⟨P⟩ := need.run
  exact ⟨P.stubs,P.anchor⟩

end
end Erdos571.OddSpine
