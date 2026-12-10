import Submission.Pattern
/-! Combinatorial bounds for anchored path replacements. -/
namespace E571
noncomputable section
open SimpleGraph Finset Fintype
open scoped Classical
variable {V E W : Type}
abbrev Seq (W : Type) (j : ℕ) := Fin (j+1) → W

def Path {j : ℕ} (G : SimpleGraph W) (p : Seq W j) : Prop :=
  Function.Injective p ∧ ∀ i : Fin j, G.Adj (p i.castSucc) (p i.succ)

def Plug [Fintype W] (G : SimpleGraph W) (j T : ℕ) (x y : W) : Prop :=
  ∀ s : Finset W, s.card ≤ T → ∃ p : Seq W j, Path G p ∧ p 0 = x ∧ p (Fin.last j) = y ∧
    ∀ i, 0 < i.val → i.val < j → p i ∉ s

structure Core [Fintype W] (G : SimpleGraph W) (M : ℕ) where
  A : Finset W
  B : Finset W
  hA : A.Nonempty
  hB : B.Nonempty
  dA : ∀ x ∈ A, M ≤ (B.filter (G.Adj x ·)).card
  dB : ∀ y ∈ B, M ≤ (A.filter (G.Adj y ·)).card

def FanLemma (P : Pat V E) (k : ℕ) : Prop := ∀ j, 2 ≤ j → j ≤ k+1 →
  ∃ M T : ℕ, ∀ (W : Type) [Fintype W] (G : SimpleGraph W) (w : W) (wing : V ↪ W)
    (D : Core G M), (∀ v, G.Adj w (wing v)) →
    (∀ v y, y ∈ D.A → Plug G j T (wing v) y) → P.JFound k G

def bounds [Fintype W] (G : SimpleGraph W) (K d : ℕ) := ∀ x, d ≤ G.degree x ∧ G.degree x ≤ K*d

def fiber₂ {j : ℕ} (S : Finset (Seq W j)) (x y : W) :=
  S.filter fun p => p 0 = x ∧ p (Fin.last j) = y

def fiber₃ {j : ℕ} (S : Finset (Seq W j)) (x y z : W) (i : Fin (j+1)) :=
  (fiber₂ S x y).filter fun p => p i = z

def HeavyStep (P : Pat V E) (k : ℕ) : Prop :=
  ∀ j, 2 ≤ j → j ≤ k+1 → ∀ K C F : ℕ,
    ∃ T d₀ : ℕ, ∀ (W : Type) [Fintype W] [Nonempty W] (G : SimpleGraph W) (c : W → Bool) (d : ℕ),
    d₀ ≤ d → Proper G c → bounds G K d → ¬ P.JFound k G →
    ∀ S : Finset (Seq W j), (∀ p ∈ S, Path G p) →
      (∀ x y z i, 0 < i.val → i.val < j → (fiber₃ S x y z i).card ≤ F) →
      C * (S.filter fun p => T < (fiber₂ S (p 0) (p (Fin.last j))).card).card ≤ Fintype.card W * d^j

def innerIdx {k : ℕ} (i : Fin k) : Fin ((k+3)+1) := ⟨i.val+2, by omega⟩
def penIdx (k : ℕ) : Fin ((k+3)+1) := ⟨k+2, by omega⟩

def NicePaths (P : Pat V E) (k : ℕ) : Prop :=
  ∀ K : ℕ, ∃ C d₀ : ℕ, 0 < C ∧ ∀ (W : Type) [Fintype W] [Nonempty W] (G : SimpleGraph W)
    (c : W → Bool) (d : ℕ), d₀ ≤ d → Proper G c → bounds G K d → ¬ P.JFound k G →
    ∃ u v : W, ∃ S : Finset (Seq W (k+3)),
      d^(k+3) ≤ Fintype.card W * C * S.card ∧
      (∀ p ∈ S, Path G p ∧ p 0 = u ∧ p (Fin.last _) = v) ∧
      (∀ x y, (S.filter fun p => p 1 = x ∧ p (penIdx k) = y).card ≤ C) ∧
      ∀ (i : Fin k) z, (S.filter fun p => p (innerIdx i) = z).card ≤ C

def RegJ (P : Pat V E) (k : ℕ) (η : ℝ) : Prop := ∀ K : ℕ, ∃ A : ℝ, 0 ≤ A ∧
  ∀ (W : Type) [Fintype W] [Nonempty W] (G : SimpleGraph W) (c : W → Bool) (d : ℕ),
    Proper G c → bounds G K d → ¬ P.JFound k G → (d : ℝ) ≤ A*(Fintype.card W : ℝ)^η

def UpperJ (P : Pat V E) (k : ℕ) (η : ℝ) : Prop := ∃ C : ℝ, 0 ≤ C ∧
  ∀ (W : Type) [Fintype W] (G : SimpleGraph W) (c : W → Bool),
    Proper G c → ¬ P.JFound k G → (G.edgeFinset.card : ℝ) ≤ C*(Fintype.card W : ℝ)^(1+η)

end
end E571
