import Submission.Grid

/-! Finite tripartite systems and weights for the density arguments. -/
noncomputable section
namespace Erdos104.D

abbrev Edge := ℕ × ℕ × ℕ
abbrev System := Finset Edge
abbrev fst (e : Edge) := e.1
abbrev mid (e : Edge) := e.2.1
abbrev lst (e : Edge) := e.2.2

def Slim (E : System) : Prop :=
  Set.InjOn (fun e : Edge => (fst e, mid e)) ↑E ∧
  Set.InjOn (fun e : Edge => (mid e, lst e)) ↑E ∧
  Set.InjOn (fun e : Edge => (lst e, fst e)) ↑E

open Cu in
def Realized (E : System) : Prop :=
  ∃ A B C : ℕ → Point, ∃ P : Edge → Point,
    Set.InjOn A ↑(E.image fst) ∧ Set.InjOn B ↑(E.image mid) ∧ Set.InjOn C ↑(E.image lst) ∧
    Set.InjOn P ↑E ∧ ∀ e ∈ E, Regular (P e) (A (fst e)) (B (mid e)) (C (lst e))

abbrev N (E : System) := max (E.image fst).card (max (E.image mid).card (E.image lst).card)
abbrev size (E : System) := (E.image fst).card + (E.image mid).card + (E.image lst).card

def Large (δ : ℝ) (E : System) : Prop := δ * (N E : ℝ)^2 ≤ E.card

def hasMany (P : System → Prop) := ∃ δ : ℝ, 0 < δ ∧
  ∀ L : ℕ, ∃ E : System, Slim E ∧ Realized E ∧ P E ∧ L ≤ N E ∧ Large δ E

def labels (a b c : ℕ → ℝ) (E : System) : Prop :=
  ∀ e ∈ E, a (fst e) + b (mid e) = c (lst e)

abbrev Tag := ℝ × ℝ × ℝ

def tag (a b c : ℕ → ℝ) (e : Edge) : Tag := (a (fst e), b (mid e), c (lst e))

def part (E : System) (a b c : ℕ → ℝ) (t : Tag) := E.filter fun e => tag a b c e = t

def splits (E : System) : Prop := ∃ a b c, labels a b c E ∧ 1 < (E.image (tag a b c)).card

def hereditary (E : System) : Prop := ∀ F ⊆ E, 1 < F.card → splits F

/-- The geometric mean of the three pair sizes. -/
def gm (x y z : ℝ) := (x*y*z) ^ ((2:ℝ)/3)

def weight (E : System) : ℝ :=
  gm (E.image fst).card (E.image mid).card (E.image lst).card

theorem cube {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    (gm x y z)^3 = (x*y*z)^2 := by
  rw [gm, ← Real.rpow_mul_natCast (by positivity)]
  norm_num

lemma gm_nn {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ gm x y z := by
  unfold gm; positivity

lemma Slim.sub {E F : System} (h : Slim E) (hF : F ⊆ E) : Slim F :=
  ⟨h.1.mono hF, h.2.1.mono hF, h.2.2.mono hF⟩

lemma Realized.sub {E F : System} (h : Realized E) (hF : F ⊆ E) : Realized F := by
  obtain ⟨a,b,c,p,ha,hb,hc,hp,H⟩ := h
  exact ⟨a,b,c,p,ha.mono (Finset.image_subset_image hF),hb.mono (Finset.image_subset_image hF),
    hc.mono (Finset.image_subset_image hF),hp.mono hF,fun e he => H e (hF he)⟩

lemma hereditary.sub {E F : System} (h : hereditary E) (hF : F ⊆ E) : hereditary F :=
  fun _ hs => h _ (hs.trans hF)

end Erdos104.D
