import Submission.SAT.Patch
import Mathlib.Tactic.Sat.FromLRAT

/-!
# Addressing the clauses by geometric witnesses

Mode zero is the single patch; mode `m+1` is cutoff `m`. A local name below 18
specifies the rotation `6*s+j`. The other names are sums: `18+18*i+j`.
A `Rule` for an edge names its two *local* sites and the copy in which to
perform the integer test. No table of edges is trusted.
-/

namespace SAT.Encoding
open Sat

def sOf (n : Nat) := Fin.ofNat 3 (n/6)
def jOf (n : Nat) := Fin.ofNat 6 n
def ray (n : Nat) := ring (sOf n) (jOf n)
def point (n : Nat) : Quad := if n < 18 then ray n else ray ((n-18)/18) + ray ((n-18)%18)

theorem point_mem (n) (h : point n ≠ 0) : point n ∈ V := by
  refine mem_V_iff.mpr ⟨h,?_⟩
  unfold point; split
  · exact Or.inl (ring_mem_U ..)
  · exact Or.inr ⟨_,ring_mem_U ..,_,ring_mem_U ..,rfl⟩

/-- Shared slot number on-ring, private sum address off-ring. -/
def addr (mode : Nat) (t : Fin 2) (p : Nat) : Nat :=
  if mode = 0 then p else if p < 18 then 6*t.val + p else 24 + 2*p + t.val

def var (n : Nat) (c : Color) : Nat := 5*n + c.val
abbrev At (v : Valuation) (mode : Nat) (t : Fin 2) (p : Nat) (c : Color) :=
  v (var (addr mode t p) c)

def anchorColor (j b : Fin 2) : Color := Fin.ofNat 5 (2*j.val+b.val)

/-- Semantic hypotheses for the proof replayer, before reduction to clauses. -/
structure Start (mode : Nat) (v : Valuation) : Prop where
  cover : ∀ t p, point p ≠ 0 → ∃ c, At v mode t p c
  rich : mode = 0 → ∀ p, p < 18 → ∃ c d, c ≠ d ∧ At v mode 0 p c ∧ At v mode 0 p d
  apart : ∀ t p q, point p ≠ 0 → point q ≠ 0 → Edge (point p) (point q) →
    ∀ c, At v mode t p c → ¬ At v mode t q c
  anchor : mode = 0 → ∀ j b : Fin 2, At v mode 0 (6+j.val) (anchorColor j b)
  zone : mode ≠ 0 → ∀ t p, p < 18 →
    let a := firstColor (Fin.ofNat 7 (mode-1)) t (sOf p) (jOf p)
    At v mode t p 4 ∨ (At v mode t p a ∧ At v mode t p (a+1))

abbrev Entails (mode : Nat) (cl : Clause) := ∀ v : Valuation, Start mode v → v.satisfies cl

def colors : List Color := [0,1,2,3,4]
theorem mem_colors (c : Color) : c ∈ colors := by fin_cases c <;> decide

def positive (n : Nat) (cs : List Color) : Clause := cs.map fun c => Literal.pos (var n c)

theorem positive_sound {v : Valuation} {n : Nat} {cs : List Color}
    (h : ∃ c ∈ cs, v (var n c)) : v.satisfies (positive n cs) := by
  induction cs with
  | nil => simp at h
  | cons a as ih =>
    change (¬ v (var n a)) → _
    intro ha; apply ih; obtain ⟨b,hb,hv⟩ := h
    rcases List.mem_cons.mp hb with h | h
    · subst b; exact (ha hv).elim
    · exact ⟨_,h,hv⟩

/-- The only allowed sources of SAT input clauses. -/
inductive Rule where
  | cover (t p : Nat)
  | rich (p missing : Nat)
  | apart (t p q c : Nat)
  | anchor (j b : Nat)
  | zone (t p side : Nat)

def Rule.ok (mode : Nat) : Rule → Bool
  | .cover _ p => decide (point p ≠ 0)
  | .rich p _ => decide (mode = 0 ∧ p < 18)
  | .apart _ p q _ => decide (point p ≠ 0 ∧ point q ≠ 0 ∧ Edge (point p) (point q))
  | .anchor .. => decide (mode = 0)
  | .zone _ p _ => decide (mode ≠ 0 ∧ p < 18)

def Rule.clause (mode : Nat) : Rule → Clause
  | .cover t p => positive (addr mode (Fin.ofNat 2 t) p) colors
  | .rich p missing => positive (addr mode 0 p) (colors.filter (· != Fin.ofNat 5 missing))
  | .apart t p q c =>
    [.neg (var (addr mode (Fin.ofNat 2 t) p) (Fin.ofNat 5 c)),
     .neg (var (addr mode (Fin.ofNat 2 t) q) (Fin.ofNat 5 c))]
  | .anchor j b => let i := Fin.ofNat 2 j
                   positive (addr mode 0 (6+i.val)) [anchorColor i (Fin.ofNat 2 b)]
  | .zone t p side => let i := Fin.ofNat 2 t
                      let a := firstColor (Fin.ofNat 7 (mode-1)) i (sOf p) (jOf p)
                      positive (addr mode i p) [4,if side = 0 then a else a+1]

theorem given (mode : Nat) (r : Rule) (h : r.ok mode = true) : Entails mode (r.clause mode) := by
  intro v g; cases r with
  | cover t p =>
    apply positive_sound
    obtain ⟨c,hc⟩ := g.cover (Fin.ofNat 2 t) p (of_decide_eq_true h)
    exact ⟨c,mem_colors c,hc⟩
  | rich p missing =>
    obtain ⟨hm,hp⟩ : mode = 0 ∧ p < 18 := of_decide_eq_true h
    obtain ⟨c,d,hcd,hc,hd⟩ := g.rich hm p hp
    apply positive_sound
    by_cases he : c = Fin.ofNat 5 missing
    · exact ⟨d,List.mem_filter.mpr ⟨mem_colors d, by simpa using (show d ≠ Fin.ofNat 5 missing from fun H => hcd (he.trans H.symm))⟩,hd⟩
    · exact ⟨c,List.mem_filter.mpr ⟨mem_colors c, by simpa using he⟩,hc⟩
  | apart t p q c =>
    obtain ⟨hp,hq,he⟩ : point p ≠ 0 ∧ point q ≠ 0 ∧ Edge (point p) (point q) := of_decide_eq_true h
    exact g.apart _ _ _ hp hq he _
  | anchor j b =>
    apply positive_sound
    exact ⟨_,List.mem_cons_self,g.anchor (of_decide_eq_true h) _ _⟩
  | zone t p side =>
    obtain ⟨hm,hp⟩ : mode ≠ 0 ∧ p < 18 := of_decide_eq_true h
    apply positive_sound
    rcases g.zone hm (Fin.ofNat 2 t) p hp with h4 | ⟨ha,hb⟩
    · exact ⟨_,List.mem_cons_self,h4⟩
    · refine ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,?_⟩
      split <;> assumption

end SAT.Encoding
