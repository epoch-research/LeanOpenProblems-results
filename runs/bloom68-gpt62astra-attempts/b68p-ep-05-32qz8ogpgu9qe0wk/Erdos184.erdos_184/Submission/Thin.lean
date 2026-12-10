import Submission.Interfaces
import Submission.ThinRound

/-! # Power thinning from endpoint paths and a circumference partition

At order up to `s^100`, weak order shaving costs at most the order and leaves
at most `2*s^99` edges per vertex. First cutting long cycles, then shaving on
the bounded-order parts, makes this a reduction in *average* rather than in
order. Iterate at a fixed sequence of exponents. All constants, including the
number of rounds, are independent of the input graph and `p`. -/
namespace EG184.Thin
open Finset

private lemma factor_scale (c h b q e k : ℕ) : c*h*(b*q^e)^k = (c*b^k)*h*q^(e*k) := by
  rw [mul_pow,pow_mul]; ac_rfl

/-- Reduce `a*q^j` edges per vertex to `O(q^base)`. The exponent scale is
chosen so rounding to integer powers of `q` does not impede strict descent.
Only the absolute parameters `a` and `j` enter the new constant. -/
private theorem iterate (endp : EndPaths ℕ) (part : CircPartition) (base : ℕ) (hbase : 10000 ≤ base) (j a : ℕ) :
    ∃ C : ℕ, ∀ (E : ES) (A : Block) (q : ℕ), Simple E → verts E ⊆ A → 2 ≤ q →
      E.card ≤ a*A.card*q^j → ∃ R, Strip E R (C*A.card) ∧ R.card ≤ C*A.card*q^base := by
  by_cases hj : j ≤ base
  · refine ⟨a,?_⟩; intro E A q _ _ hq h
    exact ⟨E,strip_le (Strip.refl E) (Nat.zero_le _),h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hj))⟩
  · let e := j/100 + 1
    let b := 16*(a+2)
    have hdown : e*99 < j := by dsimp [e]; omega
    obtain ⟨C,ih⟩ := iterate endp part base hbase (e*99) (8*b^99)
    refine ⟨5+C,?_⟩
    intro E A q hE hA hq hstart
    let L := (a+2)*q^j
    let s := b*q^e
    have hqpos : 0 < q := by omega
    have hb : 16 ≤ b := by dsimp [b]; omega
    have hL : 2 ≤ L := (by omega : 2 ≤ a+2).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos hqpos))
    have hs : 16 ≤ s := hb.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos hqpos))
    have hLE : E.card ≤ A.card*L := calc
      _ ≤ a*A.card*q^j := hstart
      _ ≤ (a+2)*A.card*q^j := by gcongr; omega
      _ = _ := by dsimp [L]; ac_rfl
    have hscale : 4*L ≤ s^100 := calc
      _ = (4*(a+2))*q^j := by dsimp [L]; ac_rfl
      _ ≤ b^100*q^(e*100) := by
        apply Nat.mul_le_mul ((show 4*(a+2) ≤ b by dsimp [b]; omega).trans (Nat.le_self_pow (by decide) b))
        exact Nat.pow_le_pow_right hqpos (by dsimp [e]; omega)
      _ = _ := by rw [pow_mul, ← mul_pow]
    obtain ⟨F,hF,hc⟩ := round endp part E A L s hE hA hL hs hLE hscale
    have hentry : F.card ≤ (8*b^99)*A.card*q^(e*99) := calc
      _ ≤ 8*A.card*s^99 := hc
      _ = _ := factor_scale 8 A.card b q e 99
    obtain ⟨R,hR,hr⟩ := ih F A q (hE.mono hF.1) ((verts_mono hF.1).trans hA) hq hentry
    refine ⟨R,by rw [add_mul]; exact hF.trans hR,hr.trans ?_⟩
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
termination_by j

private lemma ceiling_power (p b : ℕ) (hp : 2 ≤ p) (hb : b ≠ 0) :
    ∃ q : ℕ, 2 ≤ q ∧ p ≤ q^b ∧ q^b ≤ 2^b*p := by
  have ex : ∃ q : ℕ, p ≤ q^b := ⟨p,Nat.le_self_pow hb p⟩
  let q := Nat.find ex
  have hq : p ≤ q^b := Nat.find_spec ex
  have h2 : 2 ≤ q := by
    by_contra! hh; have h := Nat.pow_le_pow_left (show q ≤ 1 by omega) b
    rw [one_pow] at h; omega
  have hmin : (q-1)^b < p := Nat.lt_of_not_ge (Nat.find_min ex (show q-1 < q by omega))
  refine ⟨q,h2,hq,?_⟩
  calc
    _ ≤ (2*(q-1))^b := Nat.pow_le_pow_left (by omega) _
    _ = 2^b*(q-1)^b := mul_pow ..
    _ ≤ _ := Nat.mul_le_mul_left _ hmin.le

/-- Adapt the base to the density on the *actual* ambient set. Rounding up
`n / |A|` in the input base costs at most a factor two in the output. -/
private theorem inflate (b M K : ℕ) (hb : b ≠ 0) (hM : M ≠ 0)
    (ih : ∀ (E : ES) (A : Block) (q : ℕ), Simple E → verts E ⊆ A → 2 ≤ q →
      E.card ≤ 1*A.card*q^(b*M) → ∃ R, Strip E R (K*A.card) ∧ R.card ≤ K*A.card*q^b) :
    ∃ C : ℕ, ∀ (E : ES) (A : Block) (n p : ℕ), Simple E → verts E ⊆ A → A.card ≤ n →
      2 ≤ p → E.card ≤ n*p^M → ∃ R, Strip E R (C*A.card) ∧ R.card ≤ C*n*p := by
  let C := (K*2^b)*2
  have hKC : K ≤ C := (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0 < 2) (n := b))).trans
    (Nat.le_mul_of_pos_right _ (by decide))
  refine ⟨C,?_⟩; intro E A n p hE hA hn hp hsize
  by_cases hzero : A.card = 0
  · have he := (card_le_card (all_cross hA)).trans (cross_size' ..)
    have hh : E.card = 0 := by simpa [hzero] using he
    exact ⟨E,strip_le (Strip.refl E) (Nat.zero_le _),by rw [hh]; exact Nat.zero_le _⟩
  let k := n/A.card + 1
  let t := k*p
  have ht : 2 ≤ t := hp.trans (by change p ≤ k*p; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have hk : n ≤ A.card*k := (Nat.lt_mul_div_succ n (Nat.pos_of_ne_zero hzero)).le
  have hupper : A.card*k ≤ 2*n := by
    have hh := Nat.div_mul_le_self n A.card
    dsimp [k]; rw [mul_add,mul_one,Nat.mul_comm A.card (n/A.card)]; omega
  obtain ⟨q,hq,hroot,htop⟩ := ceiling_power t b ht hb
  have hentry : E.card ≤ 1*A.card*q^(b*M) := calc
    _ ≤ n*p^M := hsize
    _ ≤ (A.card*k)*p^M := Nat.mul_le_mul_right _ hk
    _ ≤ (A.card*k^M)*p^M := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_self_pow hM k))
    _ = A.card*t^M := by rw [show t = k*p from rfl,mul_pow,Nat.mul_assoc]
    _ ≤ A.card*(q^b)^M := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hroot _)
    _ = _ := by rw [one_mul,pow_mul]
  obtain ⟨R,hR,hr⟩ := ih E A q hE hA hq hentry
  refine ⟨R,strip_le hR (Nat.mul_le_mul_right _ hKC),hr.trans ?_⟩
  calc
    _ ≤ (K*A.card)*(2^b*t) := Nat.mul_le_mul_left _ htop
    _ = ((K*2^b)*(A.card*k))*p := by change (K*A.card)*(2^b*(k*p)) = _; ac_rfl
    _ ≤ ((K*2^b)*(2*n))*p := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hupper)
    _ = _ := by change _ = K*2^b*2*n*p; ac_rfl

/-- The cut-density version of shaving does not need a rich-group hypothesis. -/
theorem powerThin (endp : EndPaths ℕ) (part : CircPartition) : PowerThin ℕ := by
  obtain ⟨K,ih⟩ := iterate endp part 10000 le_rfl (10000*1000000) 1
  exact inflate 10000 1000000 K (by decide) (by decide) ih

end EG184.Thin

namespace EG184

/-- Fixed-power thinning in the finite edge-set model. -/
theorem powerThin_of_inputs : EndPaths ℕ → CircPartition → RichSparse → PowerThin ℕ :=
  fun endp part _ => Thin.powerThin endp part

end EG184
