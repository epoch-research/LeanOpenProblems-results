import FormalConjecturesUtil

namespace E97

structure Seed where
  L : Type
  R : Type
  finL : Fintype L
  finR : Fintype R
  nonemptyL : Nonempty L
  ok : R → L → Prop
  X : L → ℝ
  Y : R → ℝ
  U : L → ℝ
  V : R → ℝ
  law : ∀ r j, ok r j → (X j - Y r)^2 = U j + V r
  sepL : ∀ j k, j ≠ k → U k - U j < 2 * (X k - X j)^2
  sepR : ∀ r s, r ≠ s → V s - V r < 2 * (Y s - Y r)^2
  many : ∀ r, ∃ f : Fin 4 → L, Function.Injective f ∧ ∀ k, ok r (f k)
  init : R → L
  validInit : ∀ r, ok r (init r)
  balanced : ∀ j, ∃ f : Fin 4 → R, Function.Injective f ∧ ∀ k, init (f k) = j

attribute [instance] Seed.finL Seed.finR Seed.nonemptyL

noncomputable def weighted (D : Seed) (n : D.R × D.L → ℕ) (g : D.R → D.L → ℝ) : ℝ :=
  ∑ p, (n p : ℝ) * g p.1 p.2

structure Net (D : Seed) where
  A : Type
  B : Type
  finA : Fintype A
  finB : Fintype B
  nonemptyA : Nonempty A
  lab : A → D.L
  slot : B → D.R
  wA : A → D.R × D.L → ℕ
  wB : B → D.R × D.L → ℕ
  C : ℝ
  sumA : ∀ a, weighted D (wA a) (fun r j => D.X j - D.Y r) = C + D.X (lab a)
  sumB : ∀ b, weighted D (wB b) (fun r j => D.X j - D.Y r) = C + D.Y (slot b)
  adj : A → B → Prop
  valid : ∀ a b, adj a b → D.ok (slot b) (lab a)
  diff : ∀ a b, adj a b → ∀ g, weighted D (wA a) g - weighted D (wB b) g = g (slot b) (lab a)
  manyA : ∀ a, ∃ f : Fin 4 → B, Function.Injective (fun k => slot (f k)) ∧ ∀ k, adj a (f k)
  manyB : ∀ b, ∃ f : Fin 4 → A, Function.Injective (fun k => lab (f k)) ∧ ∀ k, adj (f k) b

attribute [instance] Net.finA Net.finB Net.nonemptyA

noncomputable def rad (u e : ℝ) : ℝ := (1 + u * e^2 / 4) / 2

end E97
