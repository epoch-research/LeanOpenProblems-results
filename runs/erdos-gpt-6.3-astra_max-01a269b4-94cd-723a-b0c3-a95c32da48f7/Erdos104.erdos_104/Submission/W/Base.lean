import Submission.M.Stages

/-! Finite neighborhoods of transverse crossings. -/
noncomputable section
namespace Erdos104.W
open Erdos104 D A M

abbrev Pair := V × V

def pairs (L : Finset V) : Finset Pair := (L ×ˢ L).filter fun p => p.1.1 ≠ p.2.1

@[simp] lemma mem_pairs {L : Finset V} {a b : V} : (a,b) ∈ pairs L ↔ a ∈ L ∧ b ∈ L ∧ a.1 ≠ b.1 := by
  simp [pairs, and_assoc]

structure Net (D : ℝ) where
  L : Finset V
  x : Pair → Pt
  symm : ∀ a b, x (a,b) = x (b,a)
  cross : ∀ a b c d, (a,b) ∈ pairs L → (c,d) ∈ pairs L → a.1 ≠ c.1 →
    dist (x (a,b)) (x (a,c)) ≤ D * dist (x (a,b)) (x (c,d))

variable {D : ℝ}
abbrev Net.P (n : Net D) := pairs n.L

abbrev Net.p (n : Net D) (e : Edge) := n.x (v e 0,v e 1)
structure Marks (n : Net D) (E : System) : Prop where
  slim : Slim E
  line : ∀ e ∈ E, ∀ i, v e i ∈ n.L
  hit : ∀ e ∈ E, ∀ i j, i ≠ j → n.x (v e i,v e j) = n.p e
  unique : Set.InjOn n.p ↑E

variable {n : Net D} {E : System}
lemma Marks.pair (h : Marks n E) {e : Edge} (he : e ∈ E) {i j : R} (hij : i ≠ j) :
    (v e i,v e j) ∈ n.P := mem_pairs.mpr ⟨h.line e he i,h.line e he j,hij⟩
lemma Marks.sub (h : Marks n E) {F} (s : F ⊆ E) : Marks n F :=
  ⟨h.slim.sub s, fun e he => h.line e (s he), fun e he => h.hit e (s he), h.unique.mono s⟩

abbrev ChartD (K : ℝ) := 100 * K^3

def Contains {a : Frame} (b : Scene a) (n : Net (ChartD a.K)) : Prop :=
    n.L = verts b.E ∧ Marks n b.E ∧ (∀ e ∈ b.E, n.p e = b.p e) ∧
    ∀ l c d, (l,c) ∈ n.P → (l,d) ∈ n.P →
      |(n.x (l,c)).2 - (n.x (l,d)).2 - b.m l * ((n.x (l,c)).1 - (n.x (l,d)).1)| ≤
        b.ε * |(n.x (l,c)).1 - (n.x (l,d)).1|

open scoped Classical in
/-- Restriction of a population of located labels. -/
def cut {α : Type} (t : Finset α) (p : α → Pt) (S : Set Pt) : Finset α :=
  t.filter fun e => p e ∈ S

@[simp] lemma mem_cut {α : Type} {t : Finset α} {p : α → Pt} {S : Set Pt} {e : α} :
    e ∈ cut t p S ↔ e ∈ t ∧ p e ∈ S := by classical unfold cut; exact Finset.mem_filter

def mass {α : Type} (t : Finset α) (p : α → Pt) (S : Set Pt) : ℝ := (cut t p S).card

abbrev hits (n : Net D) (E : System) (e : Edge) (r : ℝ) : ℝ :=
  mass E n.p (Metric.closedBall (n.p e) r)

def Bad (n : Net D) (E : System) (L k m : ℝ) (e : Edge) : Prop :=
  ∃ r : ℝ, 0 < r ∧ hits n E e r ≤ k^2 ∧ m^2 ≤ hits n E e (L*r)

open scoped Classical in
def bad (n : Net D) (E : System) (L k m : ℝ) := E.filter (Bad n E L k m)
end Erdos104.W
