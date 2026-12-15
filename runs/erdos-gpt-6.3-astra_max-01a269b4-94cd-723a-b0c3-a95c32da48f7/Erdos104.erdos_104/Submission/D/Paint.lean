import Submission.D.Labels

/-! Discrete scale decompositions for local finite correspondences. -/
noncomputable section
namespace Erdos104.D

structure Paint where
  a : ℕ → ℕ
  b : ℕ → ℕ
  c : ℕ → ℕ

def Paint.showAt (p : Paint) (e : Edge) : Edge := (p.a e.1, p.b e.2.1, p.c e.2.2)

def oneTag (p : Paint) (E : System) : Prop := ∀ e ∈ E, ∀ f ∈ E, p.showAt e = p.showAt f

def bounded (D : ℕ) (E : System) (p : Paint) : Prop :=
  ∀ x y : ℕ,
    (((E.image p.showAt).filter (fun t => fst t = x ∧ mid t = y)).card ≤ D) ∧
    (((E.image p.showAt).filter (fun t => mid t = x ∧ lst t = y)).card ≤ D) ∧
    (((E.image p.showAt).filter (fun t => lst t = x ∧ fst t = y)).card ≤ D)

def refines (D : ℕ) (S : Finset ℕ) (f g : ℕ → ℕ) : Prop :=
  (∀ x ∈ S, ∀ y ∈ S, g x = g y → f x = f y) ∧
  (∀ i, ((S.filter (fun x => f x = i)).image g).card ≤ D)

structure Mosaic (D : ℕ) (E : System) where
  p : ℕ → Paint
  init : oneTag (p 0) E
  law : ∀ k, bounded D E (p k)
  step : ∀ k, refines D (E.image fst) (p k).a (p (k+1)).a ∧
    refines D (E.image mid) (p k).b (p (k+1)).b ∧
    refines D (E.image lst) (p k).c (p (k+1)).c

end Erdos104.D
