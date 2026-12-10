import Mathlib

/-! # A CRT cell count for posterior lists on integer abscissas

The map used in the count remembers the block of length `s` in `[P,2P)`
AND the simultaneous residues at the distinct target primes. It works for
an arbitrary (already selected) subset of abscissas and arbitrary lists. -/
namespace Erdos970.Research.Focus127
open Finset
open scoped BigOperators Classical
noncomputable section

/-- One specified set of columns, each with at most `S` residues. -/
theorem crt_cell {J T : Finset ℕ} {P S Y : ℕ} (A : (q : ℕ) → Finset (ZMod q))
    (box : ∀ p ∈ J, P ≤ p ∧ p < 2*P) (hy : 0<Y)
    (pr : ∀ q ∈ T, q.Prime) (lo : ∀ q ∈ T, Y≤q) (hi : ∀ q ∈ T, q≤2*Y)
    (width : ∀ q ∈ T, (A q).card ≤ S) (room : (2*Y)^T.card ≤ P) :
    ((J.filter fun p => ∀ q ∈ T, (p:ZMod q) ∈ A q).card : ℝ) ≤ 2*P*((S:ℝ)/Y)^T.card := by
  let s := ∏ i : T, (i:ℕ)
  have cs : Pairwise fun i j : T => (i:ℕ).Coprime (j:ℕ) := fun i j ne =>
    (Nat.coprime_primes (pr _ i.property) (pr _ j.property)).mpr (fun e => ne (Subtype.ext e))
  have sp : 0<s := prod_pos fun i _ => (pr _ i.property).pos
  have lower : Y^T.card ≤ s := by simpa [s] using
    (prod_le_prod' (s:= (univ : Finset T)) fun i _ => lo i i.property)
  have upper : s≤P := le_trans (by simpa [s] using
    (prod_le_prod' (s:= (univ : Finset T)) fun i _ => hi i i.property) : s ≤ (2*Y)^T.card) room
  let B := J.filter fun p => ∀ q ∈ T, (p:ZMod q) ∈ A q
  let f (p : ℕ) := ((p-P)/s,fun i : T => (p:ZMod (i:ℕ)))
  have count : B.card ≤ ((range (P/s+1)) ×ˢ (Fintype.piFinset fun i : T => A i)).card := by
    apply card_le_card_of_injOn f
    · intro p hp; obtain ⟨hpJ,ok⟩ := mem_filter.mp hp
      have hh := box p hpJ
      exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))),
        Fintype.mem_piFinset.mpr fun i => ok i i.property⟩
    · intro p hp t ht eqn
      have h₁ := box p (mem_filter.mp hp).1; have h₂ := box t (mem_filter.mp ht).1
      have divEq : (p-P)/s=(t-P)/s := congrArg Prod.fst eqn
      have residues : ∀ i : T, (p:ZMod (i:ℕ)) = (t:ZMod (i:ℕ)) := congrFun (congrArg Prod.snd eqn)
      have cr : (p:ZMod s)=(t:ZMod s) := by
        apply (ZMod.prodEquivPi (fun i : T => (i:ℕ)) cs).injective
        ext1 i; simp only [ZMod.prodEquivPi_apply,map_natCast,residues i]
      have md := Nat.ModEq.sub_right h₁.1 h₂.1 ((ZMod.natCast_eq_natCast_iff ..).mp cr)
      change (p-P)%s=(t-P)%s at md
      have same : p-P=t-P := by rw [← Nat.div_add_mod (p-P) s, divEq, md, Nat.div_add_mod]
      omega
  rw [card_product,card_range,Fintype.card_piFinset] at count
  have cards : (∏ i : T, (A i).card) ≤ S^T.card := by simpa using
    (prod_le_prod' (s:= (univ : Finset T)) fun i _ => width i i.property)
  have count' := count.trans (Nat.mul_le_mul_left _ cards)
  have dsp : (0:ℝ)<s := Nat.cast_pos.mpr sp
  have ds : ((P/s:ℕ):ℝ) ≤ (P:ℝ)/s := (le_div_iff₀ dsp).mpr (by exact_mod_cast Nat.div_mul_le_self P s)
  have one : (1:ℝ)≤(P:ℝ)/s := (one_le_div dsp).mpr (Nat.cast_le.mpr upper)
  have cap : (P:ℝ)/s ≤ (P:ℝ)/(Y:ℝ)^T.card := div_le_div_of_nonneg_left (Nat.cast_nonneg _)
    (pow_pos (Nat.cast_pos.mpr hy) _) (by exact_mod_cast lower)
  calc (B.card:ℝ) ≤ (((P/s:ℕ):ℝ)+1)*(S:ℝ)^T.card := by exact_mod_cast count'
       _ ≤ (2*((P:ℝ)/(Y:ℝ)^T.card))*(S:ℝ)^T.card := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
       _ = _ := by rw [div_pow]; ring

end
end Erdos970.Research.Focus127
