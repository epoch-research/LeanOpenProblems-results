import Submission.Parts.Pattern

/-! The two-apex operation. Positions on an old edge are always measured from
its old `false` endpoint, independently of the direction of the new edge. -/
namespace ET
namespace Expansion

/-- Whether the distance from the start of a path is odd. -/
def parity : ℕ → Bool
  | 0 => false
  | n+1 => !(parity n)

@[simp] theorem parity_zero : parity 0 = false := rfl
@[simp] theorem parity_succ (n : ℕ) : parity (n+1) = !(parity n) := rfl

/-- The vertex at a path position: 0 is `x`, positions `j+1` are internal,
and `k+1` is `y`. All uses as a path are on the interval `[0,k+1]`. -/
def atPos {α : Type*} {k : ℕ} (x y : α) (m : Fin k → α) : ℕ → α
  | 0 => x
  | j+1 => if h : j < k then m ⟨j,h⟩ else y

@[simp] theorem atPos_zero {α : Type*} {k : ℕ} (x y : α) (m : Fin k → α) :
    atPos x y m 0 = x := rfl
@[simp] theorem atPos_mid {α : Type*} {k : ℕ} (x y : α) (m : Fin k → α) (j : Fin k) :
    atPos x y m (j.val+1) = m j := by simp [atPos, j.isLt]
@[simp] theorem atPos_last {α : Type*} {k : ℕ} (x y : α) (m : Fin k → α) :
    atPos x y m (k+1) = y := by simp [atPos]

theorem cases_pos {k n : ℕ} (h : n ≤ k+1) :
    n = 0 ∨ (∃ j : Fin k, n = j.val + 1) ∨ n = k+1 := by
  cases n with
  | zero => exact Or.inl rfl
  | succ n => by_cases hn : n < k
              · exact Or.inr (Or.inl ⟨⟨n,hn⟩,rfl⟩)
              · exact Or.inr (Or.inr (by omega))

abbrev V (P : Pat) (k : ℕ) := (P.R ⊕ Bool) ⊕ (P.A ⊕ P.E × Fin k)
abbrev Edge (P : Pat) (k : ℕ) := (P.E × Fin (k+1)) ⊕ P.A

variable (P : Pat) (k : ℕ)

def old : P.R ⊕ P.A → V P k
  | .inl r => .inl (.inl r)
  | .inr a => .inr (.inl a)

def apex (s : Bool) : V P k := .inl (.inr s)
def middle {k : ℕ} (e : P.E) (j : Fin k) : V P k := .inr (.inr (e,j))

theorem old_injective : Function.Injective (old P k) := by
  rintro (a|a) (b|b) h <;> simp_all [old]

@[simp] theorem old_ne_apex (v : P.R ⊕ P.A) (s : Bool) : old P k v ≠ apex P k s := by
  cases v <;> simp [old,apex]
@[simp] theorem old_ne_middle (v : P.R ⊕ P.A) (e : P.E) (j : Fin k) :
    old P k v ≠ middle P e j := by cases v <;> simp [old,middle]

def path (e : P.E) := atPos (old P k (P.ep e false)) (old P k (P.ep e true)) (middle P e)

@[simp] theorem path_zero (e : P.E) : path P k e 0 = old P k (P.ep e false) := rfl
@[simp] theorem path_mid (e : P.E) (j : Fin k) : path P k e (j.val+1) = middle P e j :=
  atPos_mid ..
@[simp] theorem path_last (e : P.E) : path P k e (k+1) = old P k (P.ep e true) := atPos_last ..

/-- Old vertices of color `s` receive color `s && parity (k+1)`. Thus old
vertices lie on the same side if the replacement path has even length. -/
def col : V P k → Bool
  | .inl (.inl r) => P.col (.inl r) && parity (k+1)
  | .inl (.inr s) => !(s && parity (k+1))
  | .inr (.inl a) => P.col (.inr a) && parity (k+1)
  | .inr (.inr (_,j)) => parity (j.val+1)

@[simp] theorem col_old (v : P.R ⊕ P.A) : col P k (old P k v) = (P.col v && parity (k+1)) := by
  cases v <;> rfl
@[simp] theorem col_apex (s : Bool) : col P k (apex P k s) = !(s && parity (k+1)) := rfl
@[simp] theorem col_middle (e : P.E) (j : Fin k) :
    col P k (middle P e j) = parity (j.val+1) := rfl

theorem col_path (e : P.E) {n : ℕ} (h : n ≤ k+1) : col P k (path P k e n) = parity n := by
  rcases cases_pos h with rfl | ⟨j,rfl⟩ | rfl <;> simp [P.ec]

/-- The two endpoints before orienting: path steps are read in order;
a spoke is read from the old nonroot to the corresponding apex. -/
def raw : Edge P k → Bool → V P k
  | .inl (e,j), false => path P k e j
  | .inl (e,j), true => path P k e (j.val+1)
  | .inr a, false => old P k (.inr a)
  | .inr a, true => apex P k (P.col (.inr a))

def ep (q : Edge P k) (s : Bool) := raw P k q (s ^^ col P k (raw P k q false))

theorem ep_raw (q : Edge P k) (d : Bool) :
    ep P k q (d ^^ col P k (raw P k q false)) = raw P k q d := by simp [ep]

theorem ec (q : Edge P k) (s : Bool) : col P k (ep P k q s) = s := by
  have hc : col P k (raw P k q true) = !(col P k (raw P k q false)) := by
    rcases q with ⟨e,j⟩ | a
    · simp only [raw, col_path P k e (show j.val ≤ k+1 by omega),
        col_path P k e (show j.val+1 ≤ k+1 by omega), parity_succ]
    · rfl
  cases h : col P k (raw P k q false) <;> cases s <;> simp [ep,h,hc]

/-- On a fixed path its chronological position can be read off the vertex alone,
even at an old endpoint (whose *old* color identifies the end). -/
private def pos : V P k → ℕ
  | .inl (.inl r) => if P.col (.inl r) then k+1 else 0
  | .inr (.inl a) => if P.col (.inr a) then k+1 else 0
  | .inr (.inr (_,j)) => j.val+1
  | .inl (.inr _) => 0

private theorem pos_path (e : P.E) {n : ℕ} (h : n ≤ k+1) : pos P k (path P k e n) = n := by
  have ho (v) : pos P k (old P k v) = (if P.col v then k+1 else 0) := by cases v <;> rfl
  rcases cases_pos h with rfl | ⟨j,rfl⟩ | rfl
  · simp [ho,P.ec]
  · simp [middle,pos]
  · simp [ho,P.ec]

theorem path_ne_apex (e : P.E) {n : ℕ} (h : n ≤ k+1) (s : Bool) :
    path P k e n ≠ apex P k s := by
  rcases cases_pos h with rfl | ⟨j,rfl⟩ | rfl
  · simpa only [path_zero] using old_ne_apex P k (P.ep e false) s
  · simp [middle,apex]
  · simpa only [path_last] using old_ne_apex P k (P.ep e true) s

/-- Every step of a nontrivially subdivided edge sees one of its tagged midpoints. -/
theorem step_has_middle (hk : k ≠ 0) (e : P.E) (i : Fin (k+1)) :
    ∃ j : Fin k, path P k e i = middle P e j ∨ path P k e (i.val+1) = middle P e j := by
  by_cases hi : i.val < k
  · exact ⟨⟨i.val,hi⟩, Or.inr (path_mid P k e ⟨_,hi⟩)⟩
  · let j : Fin k := ⟨i.val-1, by omega⟩
    have hj : i.val = j.val+1 := by dsimp [j]; omega
    exact ⟨j, Or.inl ((congrArg (path P k e) hj).trans (path_mid P k e j))⟩

private theorem path_eq_middle {e f : P.E} {n : ℕ} (hn : n ≤ k+1) {j : Fin k}
    (h : path P k f n = middle P e j) : f = e := by
  rcases cases_pos hn with rfl | ⟨a,rfl⟩ | rfl
  · exact (old_ne_middle P k _ _ _ h).elim
  · simp only [path_mid,middle,Sum.inr.injEq,Prod.mk.injEq] at h; exact h.1
  · rw [path_last] at h; exact (old_ne_middle P k _ _ _ h).elim

private theorem step_inj {e f : P.E} {i j : Fin (k+1)}
    (h : (path P k e i = path P k f j ∧ path P k e (i.val+1) = path P k f (j.val+1)) ∨
         (path P k e i = path P k f (j.val+1) ∧ path P k e (i.val+1) = path P k f j)) :
    (e,i) = (f,j) := by
  have read {u v : ℕ} (hu : u ≤ k+1) (hv : v ≤ k+1) (eq : path P k e u = path P k f v) : u = v :=
    (pos_path P k e hu).symm.trans ((congrArg (pos P k) eq).trans (pos_path P k f hv))
  rcases h with ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩
  · have hij : i = j := Fin.ext (read (by omega) (by omega) h₀)
    subst j
    suffices e = f by simp [this]
    by_cases hk : k = 0
    · subst k
      have hi : i.val = 0 := by omega
      rw [hi,path_zero,path_zero] at h₀
      rw [hi,path_last,path_last] at h₁
      exact P.simple (funext fun d => by cases d; exacts [(old_injective P 0 h₀),(old_injective P 0 h₁)])
    · obtain ⟨m,hm|hm⟩ := step_has_middle P k hk e i
      · exact (path_eq_middle P k (by omega) (h₀.symm.trans hm)).symm
      · exact (path_eq_middle P k (by omega) (h₁.symm.trans hm)).symm
  · have := read (by omega) (by omega) h₀
    have := read (by omega) (by omega) h₁
    omega

private theorem raw_eq_or_swap {q r : Edge P k} (h : ep P k q = ep P k r) :
    (raw P k q false = raw P k r false ∧ raw P k q true = raw P k r true) ∨
    (raw P k q false = raw P k r true ∧ raw P k q true = raw P k r false) := by
  have h₀ := congrFun h false
  have h₁ := congrFun h true
  cases hq : col P k (raw P k q false) <;> cases hr : col P k (raw P k r false) <;>
    simp [ep,hq,hr] at h₀ h₁ <;> tauto

theorem simple : Function.Injective (ep P k) := by
  intro q r h
  have hr := raw_eq_or_swap P k h
  clear h
  rcases q with ⟨e,i⟩|a <;> rcases r with ⟨f,j⟩|b
  · exact congrArg Sum.inl (step_inj P k hr)
  · rcases hr with ⟨_,h⟩ | ⟨h,_⟩ <;> exact (path_ne_apex P k e (by omega) _ h).elim
  · rcases hr with ⟨_,h⟩ | ⟨_,h⟩ <;> exact (path_ne_apex P k f (by omega) _ h.symm).elim
  · rcases hr with ⟨h,_⟩ | ⟨h,_⟩
    · simpa [raw,old] using h
    · exact (old_ne_apex P k (.inr a) (P.col (.inr b)) h).elim

theorem priv (q : Edge P k) : ∃ s a, ep P k q s = .inr a := by
  suffices h : ∃ d a, raw P k q d = .inr a by
    obtain ⟨d,a,ha⟩ := h
    exact ⟨_,a,(ep_raw P k q d).trans ha⟩
  rcases q with ⟨e,i⟩ | a
  · by_cases hk : k = 0
    · subst k
      obtain ⟨d,a,ha⟩ := P.priv e
      have hi : i.val = 0 := by omega
      cases d
      · exact ⟨false,.inl a,by simp [raw,ha,old]⟩
      · exact ⟨true,.inl a,by simp only [raw,hi,path_last,ha]; rfl⟩
    · obtain ⟨j,h|h⟩ := step_has_middle P k hk e i
      · exact ⟨false,.inr (e,j),h⟩
      · exact ⟨true,.inr (e,j),h⟩
  · exact ⟨false,.inl a,rfl⟩

end Expansion

namespace Pat

/-- Replace each edge by a length-`k+1` path, and attach an apex of each old
color to the old nonroots of that color. Both apices are retained as roots. -/
def expand (P : Pat) (k : ℕ) : Pat where
  R := P.R ⊕ Bool
  A := P.A ⊕ P.E × Fin k
  E := Expansion.Edge P k
  ep := Expansion.ep P k
  col := Expansion.col P k
  ec := Expansion.ec P k
  simple := Expansion.simple P k
  priv := Expansion.priv P k

@[simp] theorem card_expand_A (P : Pat) (k : ℕ) :
    Fintype.card (P.expand k).A = Fintype.card P.A + Fintype.card P.E * k := by
  change Fintype.card (P.A ⊕ P.E × Fin k) = _
  simp

@[simp] theorem card_expand_E (P : Pat) (k : ℕ) :
    Fintype.card (P.expand k).E = Fintype.card P.E * (k+1) + Fintype.card P.A := by
  change Fintype.card ((P.E × Fin (k+1)) ⊕ P.A) = _
  simp

@[simp] theorem card_expand_R (P : Pat) (k : ℕ) :
    Fintype.card (P.expand k).R = Fintype.card P.R + 2 := by
  change Fintype.card (P.R ⊕ Bool) = _
  simp

end Pat
end ET
