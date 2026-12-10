import FormalConjecturesUtil

/-! # The one-based packet-row interface -/
namespace Erdos1020.Packets
open Finset

structure Q where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  deriving DecidableEq, Repr
instance : LE Q := ⟨fun x y ↦ x.a ≤ y.a ∧ x.b ≤ y.b ∧ x.c ≤ y.c ∧ x.d ≤ y.d⟩
def Q.Valid (n : ℕ) (q : Q) := 0 < q.a ∧ q.a < q.b ∧ q.b < q.c ∧ q.c < q.d ∧ q.d ≤ n
instance (n : ℕ) (q : Q) : Decidable (Q.Valid n q) := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

def tupleEquiv : (ℕ × ℕ × ℕ × ℕ) ≃ Q where
  toFun p := ⟨p.1,p.2.1,p.2.2.1,p.2.2.2⟩
  invFun q := (q.a,q.b,q.c,q.d)
  left_inv _ := rfl
  right_inv _ := rfl

def allQ (n : ℕ) := (((range (n+1) ×ˢ range (n+1) ×ˢ range (n+1) ×ˢ range (n+1)).map tupleEquiv.toEmbedding)).filter (Q.Valid n)

@[simp] theorem mem_allQ {n : ℕ} {q : Q} : q ∈ allQ n ↔ Q.Valid n q := by
  rcases q with ⟨a,b,c,d⟩; rw [allQ,mem_filter]; refine and_iff_right_of_imp ?_; intro h
  exact mem_map.mpr ⟨(a,b,c,d), by simp only [mem_product,mem_range]; simp only [Q.Valid] at h; omega,rfl⟩

def weight (n w₁ w₂ : ℕ) (q : Q) : ℤ := if q.d = n then w₂ else w₁

def GlobalBound (k w₁ w₂ : ℕ) : Prop := ∀ h : Q → ℤ,
  (∀ q, Q.Valid (4*k) q → h q = 0 ∨ h q = 1) →
  (∀ p q, Q.Valid (4*k) p → Q.Valid (4*k) q → p ≤ q → h p ≤ h q) →
  (∀ rows : List Q, rows.length = k → (∀ q ∈ rows, Q.Valid (4*k) q) →
    (rows.flatMap (fun q ↦ [q.a,q.b,q.c,q.d])).Nodup → ∃ q ∈ rows, h q = 1) →
  h ⟨k,k+1,k+2,k+3⟩ = 0 → h ⟨1,2,3,4*k⟩ = 0 →
  (w₂ : ℤ) * (4*k-1).choose 3 ≤ ∑ q ∈ allQ (4*k), weight (4*k) w₁ w₂ q * h q
end Erdos1020.Packets
