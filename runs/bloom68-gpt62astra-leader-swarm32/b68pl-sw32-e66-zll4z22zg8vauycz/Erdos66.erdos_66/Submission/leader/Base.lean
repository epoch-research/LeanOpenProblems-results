import FormalConjecturesUtil

namespace Erdos66.Roll
open Finset

/-- Physical mixed-radix chart. Factors are numbered starting with 0.
`hue c i x` colors the *raw* first coordinate x of the point on slope i
(the color construction normalizes the tangent internally). -/
structure Model where
  seed : ℕ
  seed_pos : 0 < seed
  p : ℕ → ℕ
  b : ℕ → ℕ
  prime_p : ∀ c, (p c).Prime
  b_pos : ∀ c, 0 < b c
  left : ℕ → ℕ
  left_le : ∀ t, left t ≤ t
  k : ℕ → ℕ
  k_pos : ∀ t, 0 < k t
  slope : ℕ → ℕ → ℕ
  hue : ℕ → ℕ → ℕ → ℕ
  palette : ℕ → ℕ
  hue_lt : ∀ c i x, hue c i x < palette c

variable (M : Model)

def Model.rad (c : ℕ) := (M.b c * M.p c)^2
/-- Product of factors strictly below t, including a free seed digit. -/
def Model.U (M : Model) : ℕ → ℕ
  | 0 => M.seed
  | t+1 => M.U t * M.rad t

def Model.L (t : ℕ) := M.U (M.left t)
def Model.N (t : ℕ) := M.U t * M.L t
def Model.wall (t : ℕ) := Ico (M.left t) t
def Model.den (t : ℕ) := ∏ c ∈ M.wall t, M.p c

/-- The chart epoch of the number; 0 also catches points before epoch 0. -/
noncomputable def Model.epoch (a : ℕ) : ℕ := sSup {t | M.N t ≤ a}

def Model.block (c a : ℕ) := a / M.U c
-- Factor format from least significant place: b, x, b, y.
def Model.buf₀ (c a : ℕ) := M.block c a % M.b c
def Model.x (c a : ℕ) := M.block c a / M.b c % M.p c
def Model.buf₁ (c a : ℕ) := M.block c a / (M.b c * M.p c) % M.b c
def Model.y (c a : ℕ) := M.block c a / (M.b c * M.p c * M.b c) % M.p c

def Model.label (t a : ℕ) := a % M.k t
/-- Chart membership with epoch parameter still free (hence periodic). -/
def Model.raw (t a : ℕ) : Prop := ∀ c ∈ M.wall t,
  (M.y c a * M.slope c (M.label t a)) % M.p c = (M.x c a)^2 % M.p c

def Model.tag (t c a : ℕ) : ℕ × ℕ × ℕ :=
  (M.buf₀ c a, M.buf₁ c a, M.hue c (M.label t a) (M.x c a))

structure Key where
  t : ℕ
  lo : ℕ
  hi : ℕ
  tags : List (ℕ × ℕ × ℕ)
  deriving DecidableEq

def Model.key (t a : ℕ) : Key :=
  ⟨t, a % M.L t, a / M.U t, (List.range' (M.left t) (t-M.left t)).map (fun c => M.tag t c a)⟩

/-- Selected subset. Ignore a finite initial segment below N 0. -/
noncomputable def Model.selected (on : Key → Bool) : Set ℕ :=
  {a | M.N 0 ≤ a ∧ M.raw (M.epoch a) a ∧ on (M.key (M.epoch a) a) = true}

/-- Ordered candidate pairs at specified epochs, with any additional local cut. -/
noncomputable def Model.pairs (n t s : ℕ) (keep : ℕ → ℕ → Prop) : Finset (ℕ × ℕ) := by
  classical
  exact (antidiagonal n).filter fun e : ℕ × ℕ =>
    M.N t ≤ e.1 ∧ e.1 < M.N (t+1) ∧ M.N s ≤ e.2 ∧ e.2 < M.N (s+1) ∧
    M.raw t e.1 ∧ M.raw s e.2 ∧ keep e.1 e.2

/-- Multiplicity of a pair of mask keys inside any given candidate set. -/
noncomputable def Model.edges (t s : ℕ) (E : Finset (ℕ × ℕ)) (i j : Key) : ℕ := by
  classical
  exact (E.filter (fun e => M.key t e.1 = i ∧ M.key s e.2 = j)).card

def Model.loop (t a b : ℕ) : Prop := a % M.L t = b % M.L t ∧ a / M.U t = b / M.U t

end Erdos66.Roll
