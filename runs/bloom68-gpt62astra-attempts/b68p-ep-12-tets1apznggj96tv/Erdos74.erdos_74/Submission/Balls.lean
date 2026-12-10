import Submission.Local

/-! # A binary coloring of a union of balls without short odd closed walks -/

namespace Erdos74Aux

open SimpleGraph

variable {V : Type*}

/-- Color by the parity of a witnessing walk. An edge between equally colored vertices
would give a short odd walk between their chosen centers. -/
private theorem color_of_even_between {G : SimpleGraph V} {S : Finset V} {r : ℕ}
    (he : ∀ a ∈ S, ∀ b ∈ S, ∀ w : G.Walk a b, w.length ≤ 2 * r + 1 → Even w.length) :
    ∃ c : V → Fin 2, ProperOn G (Near G S r) c := by
  classical
  choose z hz p hp using fun (v : V) (hv : Near G S r v) => hv
  let c (v : V) : Fin 2 := if hv : Near G S r v then Fin.ofNat 2 (p v hv).length else 0
  refine ⟨c, ?_⟩
  intro x y hx hy hxy hc
  let w := ((p x hx).concat hxy).append (p y hy).reverse
  have hw : w.length = (p x hx).length + 1 + (p y hy).length := by simp [w]
  have hwle : w.length ≤ 2 * r + 1 := by
    have := hp x hx
    have := hp y hy
    omega
  have heven := he _ (hz x hx) _ (hz y hy) w hwle
  rw [hw, Nat.even_iff] at heven
  have hpar : (p x hx).length % 2 = (p y hy).length % 2 := by
    simpa only [c, dif_pos hx, dif_pos hy, Fin.val_ofNat] using congrArg Fin.val hc
  omega

private theorem ballLimit_merge (m r : ℕ) :
    ballLimit m (3 * r + 1) ≤ ballLimit (m + 1) r := by
  unfold ballLimit
  rw [pow_succ 10 (m + 1), Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)

/-- If short closed walks are even, the radius-`r` neighborhood of at most `m` centers
admits a proper binary labeling. -/
theorem color_near (G : SimpleGraph V) (S : Finset V) (m r : ℕ) (hS : S.card ≤ m)
    (h : ShortEven G (ballLimit m r)) : ∃ c : V → Fin 2, ProperOn G (Near G S r) c := by
  classical
  induction m generalizing S r with
  | zero =>
    have h0 : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hS)
    exact ⟨fun _ => 0, by simp [ProperOn, Near, h0]⟩
  | succ m ih =>
    by_cases close : ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ ∃ q : G.Walk a b, q.length ≤ 2 * r + 1
    · obtain ⟨a, ha, b, hb, hab, q, hq⟩ := close
      have hcard : (S.erase b).card ≤ m := by
        have := Finset.card_erase_add_one hb
        omega
      obtain ⟨c, hc⟩ := ih (S.erase b) (3 * r + 1) hcard
        (fun v p hp => h v p (hp.trans (ballLimit_merge m r)))
      -- Walk from `a` to the erased center `b` to cover its entire old ball.
      have cover {v : V} : Near G S r v → Near G (S.erase b) (3 * r + 1) v := by
        rintro ⟨z, hz, p, hp⟩
        by_cases hzb : z = b
        · subst z
          refine ⟨a, Finset.mem_erase.mpr ⟨hab, ha⟩, q.append p, ?_⟩
          rw [Walk.length_append]
          omega
        · exact ⟨z, Finset.mem_erase.mpr ⟨hzb, hz⟩, p, by omega⟩
      exact ⟨c, fun {_ _} hx hy hxy => hc (cover hx) (cover hy) hxy⟩
    · apply color_of_even_between
      intro a ha b hb q hq
      -- With separated centers, every short walk between centers is already closed.
      have hab : a = b := by
        by_contra hne
        exact close ⟨a, ha, b, hb, hne, q, hq⟩
      subst b
      apply h a q ∘ hq.trans
      calc
        2 * r + 1 ≤ 10 * (r + 1) := by omega
        _ ≤ ballLimit (m + 1) r := Nat.mul_le_mul_right _ (Nat.le_self_pow (Nat.succ_ne_zero _) _)

end Erdos74Aux
