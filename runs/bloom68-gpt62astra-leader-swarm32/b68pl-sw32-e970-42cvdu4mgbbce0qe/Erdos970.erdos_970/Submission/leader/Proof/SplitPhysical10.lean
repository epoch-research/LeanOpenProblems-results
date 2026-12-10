import Submission.Proof.SplitActual10
import Submission.Proof.SignedRow15

/-!
# Public midpoint checks at the true physical row

Each retained bad pair from the signed split has precisely the inputs to the slot
diagnostic. The real reciprocal length has a two-integer buffer; the actual row
is measured on signed, unshifted multiples. The finite logarithm level is NOT
silently identified with the real cofactor logarithm.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.Split10
open Finset Filter Frontier1 KernelCoeff1 MaskedBins1 BinKernel1 GridPrice1 Third10
open scoped Classical

noncomputable abbrev realBad (b N K Y : ℕ) (a : ℤ) (c : ℝ) :=
  let w := b^(500*N); let W := w^2; let R := Y.sqrt; let P := R.primesLE \ W.primesLE
  bad P R Y b N K (Row15.D w) (Y*fullV w) (Y*fullV W) ((w:ℝ)^c) (rows W Y a)

private theorem small_nat (w : ℕ) : Row15.small (w:ℝ) = w.primesLE := by
  ext p; unfold Row15.small
  rw [Mertens10.mem_primeBand (by norm_num) (Nat.cast_nonneg _), Nat.mem_primesLE]
  constructor
  · rintro ⟨h,_,hle⟩; exact ⟨by exact_mod_cast hle,h⟩
  · rintro ⟨hl,hp⟩; exact ⟨hp,by exact_mod_cast hp.pos,by exact_mod_cast hl⟩

/-- Ceiling-safe cofactor cap from a strict fine-grid upper bound. -/
theorem physical_upper {Y b N K : ℕ} (hb : 4 ≤ b) (hN : 100 ≤ N) (hR : 0<Y.sqrt)
    {v : Pair} (hd : 0 < v.1) (he : 0 < v.2) (hRd : v.1≤Y.sqrt) (hRe : v.2≤Y.sqrt)
    (hcpt : level b Y.sqrt v < K*N) :
    (Y:ℝ)/(lcmOf v : ℝ) ≤ ((b^(500*N):ℕ):ℝ)^(K+1) := by
  let q := lcmOf v
  have hq : 0 < q := Nat.lcm_pos hd he
  have hr : (Y.sqrt)^2≤Y ∧ Y<(Y.sqrt+1)^2 := ⟨Nat.sqrt_le' _,Nat.lt_succ_sqrt' _⟩
  have hh := (BinSplit1.row_grid b Y.sqrt Y hb hR hr v hd hRd he hRe (Y/q+1) ⟨Nat.le_succ _,le_rfl⟩).2
  have ha : Y < (Y/q+1)*q := (Nat.div_lt_iff_lt_mul hq).1 (by omega)
  have hreal : (Y:ℝ)/(q:ℝ) ≤ ((Y/q+1:ℕ):ℝ) := (div_le_iff₀ (Nat.cast_pos.mpr hq)).2
    (by exact_mod_cast ha.le)
  have hexp : level b Y.sqrt v + 4 ≤ (500*N)*(K+1) := by
    calc _ ≤ (K+1)*N := by rw [Nat.add_mul,one_mul]; omega
         _ ≤ (K+1)*(500*N) := by gcongr; omega
         _ = _ := Nat.mul_comm ..
  exact hreal.trans (by exact_mod_cast (hh.trans ((Nat.pow_le_pow_right (by omega : 0 < b) hexp).trans_eq (Nat.pow_mul b (500*N) (K+1)))))

/-- All per-pair hypotheses, unfolded exactly in the signed-slot normalization. -/
theorem physical {b N K Y : ℕ} {a:ℤ} {c:ℝ} {v:Pair} (hb:4≤b) (hN:100≤N)
    (hv:v∈realBad b N K Y a c) :
    let w := b^(500*N); let _W := w^2; let R := Y.sqrt; let q := lcmOf v; let k := level b R v/N
    (0<v.1 ∧ v.1≤R) ∧ (0<v.2 ∧ v.2≤R) ∧ k≤K ∧
      ((w:ℝ)^c+2<(Y:ℝ)/q ∧ (Y:ℝ)/q ≤ (w:ℝ)^(K+1)) ∧ (w:ℝ)^c ≤ Row15.size a Y q ∧
      (∀p∈Row15.small ((w:ℝ)^2),¬p∣q) ∧
      (Y:ℝ)*Row15.V (Row15.small w)*(Row15.clip w k+Tolerant1.tolerance K)/q <
      |Row15.disc (Row15.Z a Y (Row15.small ((w:ℝ)^2))) ((Y:ℝ)*Row15.V (Row15.small ((w:ℝ)^2))) q| := by
  intro w W R q k
  let P := R.primesLE \ W.primesLE
  let Z := rows W Y a
  let M := (Y:ℝ)*fullV W
  let E := (Y:ℝ)*fullV w
  have hf : v∈bad P R Y b N K (Row15.D w) E M ((w:ℝ)^c) Z := hv
  obtain ⟨hs,hl,ht,hbad⟩ := mem_bad.mp hf
  obtain ⟨hd,he⟩ := mem_product.mp hs
  have hP (p : ℕ) (h : p∈P) := (Nat.mem_primesLE.mp (mem_sdiff.mp h).1).2
  have hr (p : ℕ) (h : p∈P) : W<p := Nat.lt_of_not_ge fun hle ↦ (mem_sdiff.mp h).2 (Nat.mem_primesLE.mpr ⟨hle,hP p h⟩)
  have d := moduli_spec P R hP hd
  have e := moduli_spec P R hP he
  have hq : 0<q := Nat.lcm_pos d.1 e.1
  have hR := d.1.trans_le d.2.1
  have hslot := (abs_le.mp (Row15.slot_size a Y q hq)).1
  have hW : Row15.small ((w:ℝ)^2) = W.primesLE := by rw [← Nat.cast_pow (α:=ℝ) w 2, small_nat]
  refine ⟨⟨d.1,d.2.1⟩,⟨e.1,e.2.1⟩,?_,⟨ht,physical_upper hb hN hR d.1 e.1 d.2.1 e.2.1 hl⟩,?_,?_,?_⟩
  · exact (Nat.div_lt_of_lt_mul (Nat.mul_comm .. ▸ hl)).le
  · change _+2 < (Y:ℝ)/q at ht; linarith
  · intro p hp hdiv
    obtain ⟨hpW,hp'⟩ := Nat.mem_primesLE.mp (hW ▸ hp)
    rcases hp'.dvd_lcm.mp hdiv with hd'|he'
    · exact hpW.not_gt ((moduli_arithmetic P R W hP hr hd).2 p hp' hd')
    · exact hpW.not_gt ((moduli_arithmetic P R W hP hr he).2 p hp' he')
  · have hZ : Z = Row15.Z a Y W.primesLE := by ext x; simp only [Z,rows,Row15.Z,mem_filter]
    rw [hW,small_nat]
    change E * (GridPrice1.clipped (Row15.D w) k + Tolerant1.tolerance K) / q <
      |BinKernel1.discrepancy (Row15.Z a Y W.primesLE) M q|
    rwa [←hZ]

#print axioms physical
end Erdos970.Split10
