import Submission.PacketLift
import Submission.PacketFlow

/-! Convert the oriented missing-row certificate into the sharp two-layer bound. -/
namespace Erdos1020.RankFourFlow
open RankFourBox Packets Finset

private def row : Tuple ≃ Q where
  toFun x := ⟨x.1,x.2.1,x.2.2.1,x.2.2.2⟩
  invFun q := (q.a,q.b,q.c,q.d)
  left_inv _ := rfl
  right_inv _ := rfl

private lemma row_valid {n} {p : Tuple} : valid n p ↔ Q.Valid n (row p) := by
  rcases p with ⟨a,b,c,d⟩; simp only [valid,asc,Q.Valid,row,Equiv.coe_fn_mk,and_assoc]

/-- The low-level kernel bounds are independent of `allQ`'s enumeration. -/
theorem global_of_model {k w₁ w₂ : ℕ}
    (hb : ∀ {v : Tuple → ℕ}, Model k v → w₂ * (4*k-1).choose 3 ≤
      ∑ q ∈ allRows (4*k), wt (4*k) w₁ w₂ q * v q) : GlobalBound k w₁ w₂ := by
  classical
  intro h hbin hup hcover hs ht
  let v := fun p : Tuple ↦ if h (row p) = 1 then 1 else 0
  have hv {p : Tuple} (hp : valid (4*k) p) : (v p : ℤ) = h (row p) := by
    rcases hbin _ (row_valid.mp hp) with H|H <;> simp [v,H]
  have hm : Model k v := by
    constructor
    · intro p; simp only [v]; split <;> decide
    · intro p q hp hq he; have H := hup _ _ (row_valid.mp hp) (row_valid.mp hq) he
      rwa [← hv hp, ← hv hq, Nat.cast_le] at H
    · intro rows hl hvv hn
      obtain ⟨q,hq,hq₁⟩ := hcover (rows.map row) (by simpa using hl)
        (by intro q hq; obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq; exact row_valid.mp (hvv p hp))
        (by rw [List.flatMap_map]; exact hn)
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
      exact ⟨p,hp,by simp [v,hq₁]⟩
    · simp only [v]; change (if h ⟨k,k+1,k+2,k+3⟩ = 1 then _ else _) = _; simp [hs]
    · simp only [v]; change (if h ⟨1,2,3,4*k⟩ = 1 then _ else _) = _; simp [ht]
  have aux : ∑ q ∈ allRows (4*k), ((wt (4*k) w₁ w₂ q * v q : ℕ) : ℤ) =
      ∑ q ∈ allQ (4*k), weight (4*k) w₁ w₂ q * h q := by
    apply sum_equiv row
    · intro p; simp only [mem_allRows,mem_allQ,row_valid]
    · intro p hp; rw [Nat.cast_mul,hv (mem_allRows.mp hp)]; by_cases hh : p.2.2.2 = 4*k <;> simp [wt,weight,row,hh]
  rw [←aux, ←Nat.cast_sum]; exact_mod_cast hb hm

/-- Public adapter to `TwoLayer`. Both scalar weights must be positive and
have the star coefficient ratio, checked by integer arithmetic in each case. -/
theorem twoLayer_of_model {k w₁ w₂ : ℕ} (hk : 2 ≤ k) (h₁ : 0 < w₁) (h₂ : 0 < w₂)
    (hratio : w₁ * (3*k).choose 4 = w₂ * ((4*k-1).choose 3 - (3*k).choose 3))
    (hb : ∀ {v : Tuple → ℕ}, Model k v → w₂ * (4*k-1).choose 3 ≤
      ∑ q ∈ allRows (4*k), wt (4*k) w₁ w₂ q * v q) : LayerReduction.TwoLayer 4 k :=
  twoLayer_of_globalBound hk h₁ h₂ hratio (global_of_model hb)
end Erdos1020.RankFourFlow
