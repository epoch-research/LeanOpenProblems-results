import Submission.TemplateModel

/-! # A single strand of the successor template

The extra roots are indexed only by colours that occur on old nonroots.
Before orienting by colour, we give every edge an increasing direction: a
chain runs from its old left to its old right end, and an apex edge runs
from the old nonroot to its apex. Heights recover this direction even after
we sort the endpoints by colour.
-/

noncomputable section
namespace Erdos571.Template.NextAux
open Branch

variable (T : Pattern) (h : ℕ)

abbrev Used := {b : Bool // ∃ u : T.U, T.side (.inr u) = b}
abbrev Root := T.R ⊕ Used T
abbrev Nonroot := T.U ⊕ (T.E × Fin h)
abbrev Vertex := Root T ⊕ Nonroot T h
abbrev Edge := T.U ⊕ (T.E × Fin (h+1))

def used (u : T.U) : Used T := ⟨T.side (.inr u), u, rfl⟩

def old : T.R ⊕ T.U → Vertex T h
  | .inl r => .inl (.inl r)
  | .inr u => .inr (.inl u)

def apex (b : Used T) : Vertex T h := .inl (.inr b)
def mid (e : T.E) (j : Fin h) : Vertex T h := .inr (.inr (e,j))

private theorem old_injective : Function.Injective (old T h) := by
  rintro (r | u) (s | v) he <;> simp_all [old]

/-- The entire raw chain, including both old ends. -/
def word (e : T.E) : Word (Vertex T h) (h+1) :=
  Fin.cons (old T h (T.l e)) (Fin.snoc (mid T h e) (old T h (T.r e)))

@[simp] theorem word_zero (e : T.E) : word T h e 0 = old T h (T.l e) := Fin.cons_zero ..
@[simp] theorem word_last (e : T.E) : word T h e (Fin.last (h+1)) = old T h (T.r e) := by
  simp [word]
@[simp] theorem word_mid (e : T.E) (j : Fin h) : word T h e j.castSucc.succ = mid T h e j := by
  simp [word]

/-- The old left vertices have height zero; the old right vertices have
height equal to the length of a chain. -/
def oldHeight (b : Bool) : ℕ := if b then h+1 else 0

def height : Vertex T h → ℕ
  | .inl (.inl r) => oldHeight h (T.side (.inl r))
  | .inl (.inr b) => oldHeight h b.val + 1
  | .inr (.inl u) => oldHeight h (T.side (.inr u))
  | .inr (.inr (_,j)) => j.val + 1

@[simp] theorem height_old (v : T.R ⊕ T.U) : height T h (old T h v) = oldHeight h (T.side v) := by
  cases v <;> rfl

@[simp] theorem height_word (e : T.E) (i : Fin (h+2)) : height T h (word T h e i) = i.val := by
  cases i using Fin.cases with
  | zero => simp [T.sl, oldHeight]
  | succ i =>
    cases i using Fin.lastCases with
    | last =>
      change height T h (word T h e (Fin.last (h+1))) = h+1
      simp [T.sr, oldHeight]
    | cast j => rw [word_mid]; rfl

def parity (n : ℕ) : Bool := decide (n % 2 = 1)

theorem parity_succ (n : ℕ) : parity (n+1) = !(parity n) := by
  by_cases hn : n % 2 = 1
  · simp [parity, hn, show (n+1) % 2 = 0 by omega]
  · simp [parity, hn, show (n+1) % 2 = 1 by omega]

def color (v : Vertex T h) : Bool := parity (height T h v)

def ends : Edge T h → Vertex T h × Vertex T h
  | .inl u => (old T h (.inr u), apex T h (used T u))
  | .inr (e,i) => (word T h e i.castSucc, word T h e i.succ)

private theorem rise (d : Edge T h) :
    height T h (ends T h d).2 = height T h (ends T h d).1 + 1 := by
  rcases d with u | ⟨e,i⟩
  · rfl
  · simp [ends]

private theorem color_snd (d : Edge T h) : color T h (ends T h d).2 = !(color T h (ends T h d).1) := by
  simp only [color, rise, parity_succ]

/-- Left (false) endpoint first, right (true) endpoint second. -/
def oriented (d : Edge T h) : Vertex T h × Vertex T h :=
  if color T h (ends T h d).1 then (ends T h d).swap else ends T h d

/-- A symmetric edge property can be verified before sorting. -/
theorem of_raw {P : Vertex T h → Vertex T h → Prop} (hs : ∀ {x y}, P x y → P y x)
    (d : Edge T h) (hd : P (ends T h d).1 (ends T h d).2) :
    P (oriented T h d).1 (oriented T h d).2 := by
  unfold oriented
  split
  · exact hs hd
  · exact hd

private theorem word_ne_apex (e : T.E) (i : Fin (h+2)) (b : Used T) : word T h e i ≠ apex T h b := by
  have ho (v : T.R ⊕ T.U) : old T h v ≠ apex T h b := by cases v <;> simp [old, apex]
  cases i using Fin.cases with
  | zero => simpa only [word_zero] using ho (T.l e)
  | succ i =>
    cases i using Fin.lastCases with
    | last => exact word_last T h e ▸ ho (T.r e)
    | cast j => simp [mid, apex]

/-- Knowing both ends at a fixed step recovers the chain. At length one,
there is no private interior, so we use simplicity of the old template. -/
private theorem same_step {e d : T.E} (i : Fin (h+1))
    (hx : word T h e i.castSucc = word T h d i.castSucc)
    (hy : word T h e i.succ = word T h d i.succ) : e = d := by
  cases i using Fin.cases with
  | succ j =>
    change word T h e j.castSucc.succ = word T h d j.castSucc.succ at hx
    simpa [mid] using hx
  | zero =>
    cases h with
    | zero =>
      change word T 0 e 0 = word T 0 d 0 at hx
      change word T 0 e (Fin.last 1) = word T 0 d (Fin.last 1) at hy
      rw [word_zero, word_zero] at hx
      rw [word_last, word_last] at hy
      exact T.simple (Prod.ext (old_injective T 0 hx) (old_injective T 0 hy))
    | succ h =>
      change word T _ e ((0 : Fin (h+1)).castSucc.succ) = word T _ d ((0 : Fin (h+1)).castSucc.succ) at hy
      rw [word_mid, word_mid] at hy
      simpa [mid] using hy

private theorem ends_injective : Function.Injective (ends T h) := by
  rintro (u | ⟨e,i⟩) (v | ⟨d,j⟩) he
  · have hx := congrArg Prod.fst he
    simpa [ends, old] using hx
  · exact (word_ne_apex T h d j.succ (used T u) (congrArg Prod.snd he).symm).elim
  · exact (word_ne_apex T h e i.succ (used T v) (congrArg Prod.snd he)).elim
  · have hx : word T h e i.castSucc = word T h d j.castSucc := congrArg Prod.fst he
    have hy : word T h e i.succ = word T h d j.succ := congrArg Prod.snd he
    have hij : i = j := Fin.ext (by simpa only [height_word, Fin.val_castSucc] using congrArg (height T h) hx)
    subst j
    cases same_step T h i hx hy
    rfl

private theorem oriented_injective : Function.Injective (oriented T h) := by
  let recover (p : Vertex T h × Vertex T h) := if height T h p.1 < height T h p.2 then p else p.swap
  have hr (d : Edge T h) : recover (oriented T h d) = ends T h d := by
    cases hc : color T h (ends T h d).1 <;> simp [recover, oriented, hc, rise]
  intro d e he
  exact ends_injective T h ((hr d).symm.trans ((congrArg recover he).trans (hr e)))

private theorem raw_indep (d : Edge T h) :
    (∃ u, (ends T h d).1 = .inr u) ∨ (∃ u, (ends T h d).2 = .inr u) := by
  rcases d with u | ⟨e,i⟩
  · exact .inl ⟨.inl u, rfl⟩
  · change (∃ u, word T h e i.castSucc = .inr u) ∨ (∃ u, word T h e i.succ = .inr u)
    cases i using Fin.cases with
    | succ j => exact .inl ⟨.inr (e,j), word_mid T h e j⟩
    | zero =>
      cases h with
      | zero =>
        rcases T.indep e with ⟨u,hu⟩ | ⟨u,hu⟩
        · refine .inl ⟨.inl u, ?_⟩
          change word T 0 e 0 = _
          rw [word_zero, hu]; rfl
        · refine .inr ⟨.inl u, ?_⟩
          change word T 0 e (Fin.last 1) = _
          rw [word_last, hu]; rfl
      | succ h => exact .inr ⟨.inr (e,0), word_mid T (h+1) e 0⟩

private theorem raw_incident (v : Vertex T h) : ∃ d, (ends T h d).1 = v ∨ (ends T h d).2 = v := by
  rcases v with (r | b) | (u | ⟨e,j⟩)
  · rcases T.incident (.inl r) with ⟨e, he | he⟩
    · refine ⟨.inr (e,0), .inl ?_⟩
      change word T h e 0 = _
      rw [word_zero, he]; rfl
    · refine ⟨.inr (e,Fin.last h), .inr ?_⟩
      change word T h e (Fin.last (h+1)) = _
      rw [word_last, he]; rfl
  · obtain ⟨u,hu⟩ := b.property
    exact ⟨.inl u, .inr (congrArg (apex T h) (Subtype.ext hu))⟩
  · exact ⟨.inl u, .inl rfl⟩
  · exact ⟨.inr (e,j.succ), .inl (word_mid T h e j)⟩

open scoped Classical in
def pattern : Pattern where
  R := Root T
  U := Nonroot T h
  E := Edge T h
  l d := (oriented T h d).1
  r d := (oriented T h d).2
  side := color T h
  sl d := by cases hc : color T h (ends T h d).1 <;> simp [oriented, hc, color_snd]
  sr d := by cases hc : color T h (ends T h d).1 <;> simp [oriented, hc, color_snd]
  simple := oriented_injective T h
  indep d := of_raw T h (P := fun x y => (∃ u, x = .inr u) ∨ (∃ u, y = .inr u))
    Or.symm d (raw_indep T h d)
  incident v := by
    obtain ⟨d,hd⟩ := raw_incident T h v
    exact ⟨d, of_raw T h (P := fun x y => x = v ∨ y = v) Or.symm d hd⟩

end Erdos571.Template.NextAux
