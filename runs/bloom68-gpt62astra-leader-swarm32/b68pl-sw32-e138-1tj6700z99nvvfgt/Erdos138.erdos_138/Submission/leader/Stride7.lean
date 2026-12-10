import Submission.Defs

/-! # From uniform strided local balance to interval balance -/

open scoped BigOperators

namespace E138

/-- Split `[0,k)` into consecutive full chunks of size `D*s`, each containing
`s` pairwise disjoint `D`-term progressions with step `s`. If every one of these
progressions is quarter-balanced and `k ≥ 2 D s`, then `[0,k)` is eighth-balanced. -/
theorem balanced_of_stride_blocks {k D s : ℕ} (hD : 0 < D) (hs : 0 < s)
    (hk : 2*(D*s) ≤ k) (f : ℕ → Bool)
    (hblk : ∀ (a : ℕ) (c : Bool), a+(D-1)*s < k →
      D ≤ 4 * (Finset.univ.filter fun j : Fin D ↦ f (a + j.val*s) = c).card) :
    Balanced (fun t : Fin k ↦ f t.val) := by
  classical
  intro c
  let L := D * s
  let n := k / L
  have hL : 0 < L := Nat.mul_pos hD hs
  have hcover : k ≤ 2 * (n * L) := by
    have h₁ := Nat.div_add_mod k L
    have h₂ := Nat.mod_lt k hL
    change k ≤ 2 * (k / L * L)
    change 2 * L ≤ k at hk
    rw [Nat.mul_comm (k / L) L]
    omega
  let base (p : Fin n × Fin s) : ℕ := p.1.val * L + p.2.val
  let S (p : Fin n × Fin s) := Finset.univ.filter fun j : Fin D ↦ f (base p + j.val * s) = c
  have hIdx (p : Fin n × Fin s) (j : ℕ) (hj : j < D) : base p + j*s < k := by
    have hjr : p.2.val + j*s < L :=
      calc
        _ < s + j*s := Nat.add_lt_add_right p.2.isLt _
        _ = (j+1)*s := by ring
        _ ≤ D*s := Nat.mul_le_mul_right s hj
    have hpL : p.1.val * L + (p.2.val + j*s) < (p.1.val+1)*L := by
      rw [Nat.add_one_mul]; exact Nat.add_lt_add_left hjr _
    have hbound := (Nat.mul_le_mul_right L p.1.isLt).trans (Nat.div_mul_le_self k L)
    exact (Nat.add_assoc ..).symm ▸ hpL.trans_le hbound
  have hScard (p : Fin n × Fin s) : D ≤ 4 * (S p).card :=
    hblk (base p) c (hIdx p _ (by omega))
  let enc (x : (p : Fin n × Fin s) × ↥(S p)) :
      ↥(Finset.univ.filter (fun t : Fin k ↦ f t.val = c)) :=
    ⟨⟨base x.1 + x.2.val.val*s, hIdx x.1 _ x.2.val.isLt⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp x.2.property).2⟩⟩
  have hen : Function.Injective enc := by
    rintro ⟨p,j⟩ ⟨p',j'⟩ h
    have hval := congrArg (fun t ↦ t.val.val) h
    have hmul : s*(D*p.1.val + j.val.val)+p.2.val =
        s*(D*p'.1.val+j'.val.val)+p'.2.val := by
      change p.1.val*(D*s)+p.2.val+j.val.val*s = p'.1.val*(D*s)+p'.2.val+j'.val.val*s at hval
      linear_combination hval
    have hb := congrArg (fun v ↦ v / s) hmul
    simp only [Nat.mul_add_div hs, Nat.div_eq_of_lt p.2.isLt, Nat.div_eq_of_lt p'.2.isLt,
      Nat.add_zero] at hb
    have hr := congrArg (fun v ↦ v % s) hmul
    simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt, Nat.mod_eq_of_lt p'.2.isLt] at hr
    have hq := congrArg (fun v ↦ v / D) hb
    simp only [Nat.mul_add_div hD, Nat.div_eq_of_lt j.val.isLt, Nat.div_eq_of_lt j'.val.isLt,
      Nat.add_zero] at hq
    have hj := congrArg (fun v ↦ v % D) hb
    simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt j.val.isLt, Nat.mod_eq_of_lt j'.val.isLt] at hj
    obtain rfl : p = p' := Prod.ext (Fin.ext hq) (Fin.ext hr)
    obtain rfl : j = j' := Subtype.ext (Fin.ext hj)
    rfl
  have hine := Fintype.card_le_of_injective enc hen
  simp only [Fintype.card_sigma, Fintype.card_coe] at hine
  have hh : n * L ≤ 4 * (∑ p : Fin n × Fin s, (S p).card) := by
    calc
      n * L = ∑ _p : Fin n × Fin s, D := by simp [L]; ring
      _ ≤ ∑ p : Fin n × Fin s, 4 * (S p).card := Finset.sum_le_sum fun p _ ↦ hScard p
      _ = _ := (Finset.mul_sum ..).symm
  change k ≤ 8 * (Finset.univ.filter (fun t : Fin k ↦ f t.val = c)).card
  exact hcover.trans (by omega)

end E138
