import FormalConjecturesUtil

/-! Zero-based finite family of actual progressions for the table-protection theorem. -/

namespace Erdos138

abbrev ActualAP (N k : ℕ) :=
  {u : Fin N × Fin N // 0 < u.2.val ∧ u.1.val + (k - 1) * u.2.val < N}

namespace ActualAP
variable {N k : ℕ}

abbrev start (a : ActualAP N k) : ℕ := a.val.1.val
abbrev gap (a : ActualAP N k) : ℕ := a.val.2.val
abbrev point (a : ActualAP N k) (t : Fin k) : ℕ := a.start + t.val * a.gap

theorem gap_pos (a : ActualAP N k) : 0 < a.gap := a.property.1

theorem endpoint (a : ActualAP N k) : a.start + (k-1)*a.gap < N := a.property.2

theorem bound (a : ActualAP N k) (t : Fin k) : a.point t < N := by
  have ht : t.val ≤ k - 1 := by have := t.isLt; omega
  exact lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right a.gap ht) a.start) a.endpoint

abbrev finPoint (a : ActualAP N k) (t : Fin k) : Fin N := ⟨a.point t, a.bound t⟩

theorem card_le (N k : ℕ) : Fintype.card (ActualAP N k) ≤ N^2 := by
  calc _ ≤ Fintype.card (Fin N × Fin N) := Fintype.card_le_of_injective _ Subtype.val_injective
       _ = N^2 := by simp [pow_two]

def ofNat (hk : 2 ≤ k) (a d : ℕ) (hd : 0<d) (hend : a+(k-1)*d<N) : ActualAP N k :=
  ⟨(⟨a, by omega⟩, ⟨d, by
    have hi : d ≤ (k-1)*d := Nat.le_mul_of_pos_left _ (by omega)
    omega⟩), hd,hend⟩

theorem map_avoid {β : Type*} (hk : 2 ≤ k) (f : ℕ → β)
    (h : ∀ u : ActualAP N k, ∀ c, ¬∀ t : Fin k, f (u.point t) = c) :
    ∀ a d : ℕ, 0 < d → a+(k-1)*d < N → ¬ ∃ c : β, ∀ t : Fin k, f (a+t.val*d)=c := by
  rintro a d hd he ⟨c,hc⟩
  exact h (ofNat hk a d hd he) c hc

theorem extend_avoid (hk : 2 ≤ k) (f : Fin N → Bool)
    (h : ∀ u : ActualAP N k, ∀ c, ¬∀ t : Fin k, f (u.finPoint t) = c) :
    ∃ g : ℕ → Bool, ∀ a d : ℕ, 0 < d → a+(k-1)*d < N →
      ¬ ∃ c : Bool, ∀ t : Fin k, g (a+t.val*d)=c := by
  let g : ℕ → Bool := fun x => if hx : x < N then f ⟨x,hx⟩ else false
  refine ⟨g, map_avoid hk g (fun u c hf => h u c (fun t => ?_))⟩
  simpa only [g, dif_pos (u.bound t), finPoint] using hf t

end ActualAP
end Erdos138
