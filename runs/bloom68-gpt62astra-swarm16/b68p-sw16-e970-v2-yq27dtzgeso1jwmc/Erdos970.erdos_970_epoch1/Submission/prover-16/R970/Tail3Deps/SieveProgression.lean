import Submission.R970.Tail3Deps.SieveBound

/-! # Selberg upper-sieve estimates in a single residue class -/

namespace Erdos970.SieveUpper
open Finset
noncomputable section
attribute [local instance] Classical.propDecidable

private theorem cast_quotient {q : ℕ} (_hq : q.Prime) {x : ℕ} {b : ZMod q}
    (h : (x : ZMod q) = b) : b.val + q*(x / q) = x := by
  have hh : x % q = b.val := by simpa [ZMod.val_natCast] using congr_arg ZMod.val h
  simpa [hh] using Nat.mod_add_div x q

/-- Bound on the number of sifted points in any residue class whose modulus is a prime
larger than the auxiliary real level `z ≤ y`. -/
theorem sifted_progression_le (H q : ℕ) (hq : q.Prime) (b : ZMod q)
    (r : ∀ p : ℕ, ZMod p) (y z : ℝ) (hz : 1 < z) (hzy : z ≤ y) (hzq : z < q) :
    (((sifted H y r).filter (fun x : ℕ => (x : ZMod q) = b)).card : ℝ) ≤
      2 * ((H/q+1 : ℕ) : ℝ) / Real.log z + z * (1+Real.log z)^3 := by
  classical
  let L := H/q+1
  let r' (p : ℕ) : ZMod p := (r p - b.val) * (q : ZMod p)⁻¹
  have hinj : ((sifted H y r).filter (fun x : ℕ => (x : ZMod q) = b)).card ≤ (sifted L z r').card := by
    apply card_le_card_of_injOn (· / q)
    · rintro x hx
      have hxb := (mem_filter.mp hx).2
      obtain ⟨hxH,hxs⟩ := mem_filter.mp (mem_filter.mp hx).1
      have hqx := cast_quotient hq hxb
      apply mem_filter.mpr
      constructor
      · exact mem_range.mpr <| Nat.lt_succ_of_le <| Nat.div_le_div_right (mem_range.mp hxH).le
      · intro p hp hxmod
        obtain ⟨hpz,hpr⟩ := Nat.mem_primesLE.mp hp
        have hpz' : (p:ℝ) ≤ z := (Nat.le_floor_iff (by linarith)).mp hpz
        have hpy : p ∈ ⌊y⌋₊.primesLE := Nat.mem_primesLE.mpr ⟨Nat.le_floor (hpz'.trans hzy),hpr⟩
        let : Fact (p.Prime) := ⟨hpr⟩
        have hq0 : (q : ZMod p) ≠ 0 := by
          rw [ne_eq,ZMod.natCast_eq_zero_iff]
          intro hd
          have hh := (Nat.prime_dvd_prime_iff_eq hpr hq).mp hd
          exact (ne_of_lt (hpz'.trans_lt hzq)) (by exact_mod_cast hh)
        apply hxs p hpy
        have hh : (x : ZMod p) = (b.val : ZMod p) + (q : ZMod p)*(↑(x/q) : ZMod p) := by
          simpa only [Nat.cast_add, Nat.cast_mul] using congr_arg (fun v : ℕ => (v : ZMod p)) hqx.symm
        rw [hh, hxmod]
        dsimp [r']
        field_simp
        ring
    · intro x hx y hy hxy
      have h₁ := cast_quotient hq (mem_filter.mp hx).2
      have h₂ := cast_quotient hq (mem_filter.mp hy).2
      change x/q = y/q at hxy
      rwa [← h₁, hxy]
  exact (show ((_ : ℕ) : ℝ) ≤ _ by exact_mod_cast hinj).trans (sifted_card_le L z hz r')

/-- The Brun–Titchmarsh type corollary for positive primes `x < H` in a fixed class mod `q`.
At most one exceptional small prime `x ≤ z` must be added. -/
theorem prime_progression_le (H q : ℕ) (hq : q.Prime) (b : ZMod q)
    (z : ℝ) (hz : 1 < z) (hzq : z < q) :
    (((Nat.primesBelow H).filter (fun x : ℕ => (x : ZMod q) = b)).card : ℝ) ≤
      2 * ((H/q+1 : ℕ) : ℝ) / Real.log z + z * (1+Real.log z)^3 + 1 := by
  let A := (Nat.primesBelow H).filter fun x : ℕ => (x : ZMod q) = b
  let B := (sifted H z (fun _ => 0)).filter fun x : ℕ => (x : ZMod q) = b
  have hsub : A ⊆ B ∪ {b.val} := by
    intro x hx
    obtain ⟨hx',hxb⟩ := mem_filter.mp hx
    obtain ⟨hxH,hp⟩ := Nat.mem_primesBelow.mp hx'
    by_cases hz' : (x:ℝ) ≤ z
    · apply mem_union_right _
      exact mem_singleton.mpr <|
        (ZMod.val_natCast_of_lt (by exact_mod_cast hz'.trans_lt hzq)).symm.trans (congr_arg ZMod.val hxb)
    · apply mem_union_left _
      apply mem_filter.mpr
      refine ⟨mem_filter.mpr ⟨mem_range.mpr hxH, ?_⟩,hxb⟩
      intro p h hit
      obtain ⟨hpp,hpr⟩ := Nat.mem_primesLE.mp h
      have he := (Nat.prime_dvd_prime_iff_eq hpr hp).mp ((ZMod.natCast_eq_zero_iff _ _).mp hit)
      subst x
      exact hz' ((Nat.le_floor_iff (by linarith)).mp hpp)
  have h1 : A.card ≤ B.card + 1 := (card_le_card hsub).trans (by simpa using card_union_le B {b.val})
  have h2 : (A.card:ℝ) ≤ B.card + 1 := by exact_mod_cast h1
  exact h2.trans <| add_le_add_left (sifted_progression_le H q hq b (fun _ => 0) z z hz le_rfl hzq) _
end
end Erdos970.SieveUpper
