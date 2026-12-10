import Submission.E713.Basic
import Submission.E713.Round

/-! # Predicates used in the asymptotic argument. -/

namespace E713
open Filter Asymptotics SimpleGraph
open scoped Classical
noncomputable section

abbrev Hosts := (n : ℕ) → SimpleGraph (Fin n)
def Avoids (G : Hosts) : Prop := ∀ n, J.Free (G n)
def FineDeg (G : Hosts) : Prop := ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
  ∀ v : Fin n, ((G n).degree v : ℝ) ≤ (n : ℝ) ^ ((1:ℝ)/2 + δ)
def Saved (G : Hosts) : Prop := ∀ l : ℝ, 0 < l → ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop,
  (tail (G n) ((n : ℝ) ^ l) : ℝ) ≤ (n : ℝ) ^ (2 - η)
def Small (s : ℕ) (f : ℕ → ℕ) : Prop := ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
  (f n : ℝ) ≤ ε * (n : ℝ)^s
def Sharp (G : Hosts) : Prop := ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
  (3 - ε) * (n : ℝ)^3 ≤ (2 * ((G n).edgeFinset.card : ℝ))^2

def Bdd32 : Prop := ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (extremalNumber n J : ℝ) ≤ C * (n : ℝ)^((3:ℝ)/2)
def Mild : Prop := ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
  (extremalNumber n J : ℝ) ≤ C * (n : ℝ)^((3:ℝ)/2 + δ)

def mates {V : Type*} [Fintype V] (G : SimpleGraph V) (a b : V) : Finset V :=
  G.neighborFinset a ∩ G.neighborFinset b
structure GoodTriple {V : Type*} [Fintype V] (G : SimpleGraph V) (a b c : V) : Prop where
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c
  three : (mates G a b).card = 3
  see : ∀ w ∈ mates G a b, G.Adj c w
  entire : ∀ w ∈ mates G a b, ∀ z ∈ mates G a b, w ≠ z → mates G w z = {a,b,c}

def shadow {V : Type*} [Fintype V] (G : SimpleGraph V) (t : ℝ) : ℕ :=
  (Finset.univ.filter fun P : V × V => P.1 ≠ P.2 ∧ ∃ a b : V, a ≠ b ∧
    t ≤ (cn G a b : ℝ) ∧ a ∈ mates G P.1 P.2 ∧ b ∈ mates G P.1 P.2).card
def ShadowSave (G : Hosts) : Prop := ∀ l : ℝ, 0 < l → ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop,
  (shadow (G n) ((n : ℝ) ^ l) : ℝ) ≤ (n : ℝ) ^ (2 - η)

abbrev Tables := (n : ℕ) → Round.Steiner (Fin n)
def Sound (G : Hosts) (D : Tables) : Prop := ∀ n a b c, (D n).op a b = some c → GoodTriple (G n) a b c

def PowerNear (n : ℕ) : Prop := ∃ (p k : ℕ), (p = 2 ∨ p = 3) ∧ 99*n ≤ 100*p^k ∧ 100*p^k ≤ 101*n

end
end E713
