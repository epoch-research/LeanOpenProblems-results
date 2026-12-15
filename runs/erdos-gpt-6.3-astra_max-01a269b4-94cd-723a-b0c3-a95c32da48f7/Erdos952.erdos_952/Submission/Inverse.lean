import Submission.InvExtract
import Submission.InvCross
import Submission.InvSize
import Submission.Capture

/-! The inverse estimate: clipping the new test loses little mass. -/
noncomputable section
namespace Moat
namespace Inv
open Finset
open scoped BigOperators Pointwise
variable {K j h b d r : ℕ} {z : Path} {I : Finset SP} {S : Finset ℕ}

private theorem impossible_lists (p : Params K j h b d) (hr : r = b+5000*d)
    (w : Walk K (2^(2^r)) z) (hI : Band j I)
    (U : Finset (ℕ × ℕ)) (hu : U.Nonempty) (hus : U ⊆ times (2^r) ×ˢ times (2^r))
    (hbig : 2^(j+1) ≤ U.card) {m : ℕ} {c : GaussianInt}
    (he : ∀ t ∈ U, z t.1 + m • z t.2 = c)
    (A : (i : SP) → Finset (F i))
    (hA : ∀ i ∈ I, ((A i).card:ℝ) ≤ E ((j:ℤ) - 2*b + 52000000000*d))
    (hh : ∀ t ∈ U, E ((j:ℤ)-5000000000*d) ≤
        ((I.filter fun i ↦ red i (z t.2) ∈ A i).card:ℝ)) : False := by
  let Z (t : ℕ × ℕ) := z t.2
  have hj := p.hj
  have hhbig := p.hbig
  have h1 := p.dh
  have h2 := p.dlo
  have inj : Set.InjOn Z (U : Set (ℕ × ℕ)) := by
    intro x hx y hy heq
    obtain ⟨hx1,hx2⟩ := mem_product.mp (hus hx)
    obtain ⟨hy1,hy2⟩ := mem_product.mp (hus hy)
    change z x.2 = z y.2 at heq
    have eq := (he x hx).trans (he y hy).symm
    rw [heq] at eq
    exact Prod.ext (w.inj (times_mem.mp hx1) (times_mem.mp hy1) (add_right_cancel eq))
      (w.inj (times_mem.mp hx2) (times_mem.mp hy2) heq)
  have hb (x) (hx : x ∈ U) (y) (hy : y ∈ U) : nn (Z x-Z y) ≤ 2^(2*2^r+2*h+1) :=
    walk_nn p.toScale w x.2 (mem_product.mp (hus hx)).2 y.2 (mem_product.mp (hus hy)).2
  have hs := larger_list hI (by omega) hu inj hb A (E_nonneg _) hA
  rw [← expect_sum_comm] at hs
  simp_rw [sum_boole] at hs
  have hlow := pow_le_pow_left₀ (E_nonneg _) (le_expect hu hh) 2
  have hic := nat_E hI.card
  have hupp : (I.card:ℝ)/U.card + ↑(2*2^r+2*h+1:ℕ) ≤ E (r+3) := by
    have hratio : (I.card:ℝ)/U.card ≤ 1 :=
      div_le_one_of_le₀ (Nat.cast_le.mpr (hI.card.trans hbig)) (Nat.cast_nonneg _)
    refine (add_le_add_left hratio _).trans ?_
    rw [← show (↑(r+3:ℕ):ℤ) = ↑r + 3 by omega, ← E_natCast]
    have : h ≤ 2^r := le_trans (by omega) Nat.lt_two_pow_self.le
    norm_cast; rw [pow_add]; omega
  have htotal := (hlow.trans hs).trans (mul_le_mul
    (mul_le_mul_of_nonneg_right hic (E_nonneg _)) hupp (by positivity) (by positivity))
  rw [E_pow, E_mul, E_mul, E_le] at htotal
  omega

private theorem short_impossible (p : Params K j h b d) (hr : r = b+5000*d)
    (w : Walk K (2^(2^r)) z) (hI : Band j I)
    (hn : E ((j:ℤ)-5*d) ≤ (I.card:ℝ)) (hs : S ⊆ times (2^r)) (hne : S.Nonempty)
    (hS : E ((↑(2^r:ℕ):ℤ) - ((j:ℤ)+2)*↑(2^(b+2000*d):ℕ) - d) ≤ (S.card:ℝ))
    (A : (i : SP) → Finset (F i))
    (ha : ∀ i ∈ I, Short b j d (A i) ∧ E (-1000000000*(d:ℤ)) ≤ ∑ a ∈ A i, freq S z i a) : False := by
  obtain ⟨m,hm,T,hT,hneT,hTcard,ht⟩ := crossed p hI hn hne A ha
  obtain ⟨k,hk,hk',hsz⟩ := parameters p hr hS
  let W (t : ℕ × ℕ) := z t.1 + m • z t.2
  let R := E ((j:ℤ)-50000000000*d)
  let B (i : SP) := if ((slope (A i) m).card:ℝ) < R then slope (A i) m else ∅
  have hB (i) (_ : i ∈ I) : ((B i).card:ℝ) ≤ R := by
    unfold B; split
    · exact le_of_lt ‹_›
    · simp [R]
  have sub := hT.trans (product_subset_product hs hs)
  have hnorm (a) (ha' : a ∈ T) (c) (hc : c ∈ T) : nn (W a - W c) < 2^(j*k) :=
    lt_of_lt_of_le (lin_norm p w hm (sub ha') (sub hc)) (Nat.pow_le_pow_right (by decide) hk)
  have hgood (a) (ha' : a ∈ T) : E ((j:ℤ)-5000000000*d) ≤
      ((I.filter fun i ↦ red i (W a) ∈ B i).card:ℝ) := by
    refine (ht a ha').1.trans (Nat.cast_le.mpr (card_le_card ?_))
    intro i hi
    obtain ⟨hi,hit'⟩ := mem_filter.mp hi
    obtain ⟨hi,hx,hy⟩ := mem_filter.mp hi
    refine mem_filter.mpr ⟨hi, ?_⟩
    rw [show B i = slope (A i) m from if_pos hit']
    exact mem_image.mpr ⟨(red i (z a.1), red i (z a.2)), mem_product.mpr ⟨hx,hy⟩,
      by simp [W, nsmul_eq_mul]⟩
  obtain ⟨c,U,hU,hneU,he,hUcard⟩ := capture hI hneT W hnorm B hB hgood hk'
  have hbig : 2^(j+1) ≤ U.card := by
    have hx := hsz.trans (hTcard.trans (mul_le_mul_of_nonneg_left hUcard (E_nonneg _)))
    rw [← mul_assoc (E (2*(j:ℤ))), mul_comm (E ((j:ℤ)+1))] at hx
    rw [← Nat.cast_le (α:=ℝ), E_natCast, Int.natCast_add_one]
    exact le_of_mul_le_mul_left hx (by positivity)
  let C (i : SP) := if R ≤ ((slope (A i) (m+1)).card:ℝ) then fiber (A i) m (red i c) else ∅
  have hC (i) (hi : i ∈ I) : ((C i).card:ℝ) ≤ E ((j:ℤ)-2*b+52000000000*d) := by
    unfold C; split
    · exact small_fiber p (ha i hi).1 (by assumption) _
    · simp
  refine impossible_lists p hr w hI U hneU (hU.trans sub) hbig (m:=m) (c:=c) he C hC ?_
  intro a ha'
  refine (ht a (hU ha')).2.trans (Nat.cast_le.mpr (card_le_card ?_))
  intro i hi
  obtain ⟨hi,hit'⟩ := mem_filter.mp hi
  obtain ⟨hi,hx,hy⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨hi, ?_⟩
  rw [show C i = fiber (A i) m (red i c) from if_pos hit']
  refine mem_filter.mpr ⟨hy,?_⟩
  rw [← he a ha']; simpa [W, nsmul_eq_mul] using hx

end Inv
open Finset
open scoped BigOperators
variable {K j h b d r : ℕ} {z : Path} {I : Finset SP}

/-- Form the predictor chains. The expected mass lost in capping the translated
tests at height `2^(b−10000*d)` is exponentially small in `d`. -/
theorem choose_waste (p : Inv.Params K j h b d) (hr : r = b+5000*d)
    (w : Walk K (2^(2^r)) z) (hI : Band j I) (hn : E ((j:ℤ)-h) ≤ (I.card:ℝ))
    (f : Tests b) (M : Mask) :
    ∃ D : Pref, Groups I (2^(b+2000*d)) D ∧
      (𝔼 i ∈ I, 𝔼 t ∈ times (2^r),
          waste (b-10000*d) (f i) (predict (2^r) z M D i t)) ≤ E (2-(d:ℤ)) := by
  let pen (i : SP) (S : Finset ℕ) := waste (b-10000*d) (f i) (freq S z i)
  have hpen S (_ : S ⊆ times (2^r)) (hs : S.Nonempty) (i) (_ : i ∈ I) : pen i S ≤ 1 :=
    waste_le _ _ (law_nn S (pos z i)) (law_total hs (pos z i)).le
  have good (S) (hs : S ⊆ times (2^r)) (hne : S.Nonempty)
      (hS : E ((↑(2^r:ℕ):ℤ) - ((j:ℤ)+2)*↑(2^(b+2000*d):ℕ) - d) ≤ (S.card:ℝ))
      (U) (hu : U ⊆ I) (hU : E ((j:ℤ)-h-d) ≤ (U.card:ℝ)) :
      (𝔼 i ∈ U, pen i S) ≤ E (-(d:ℤ)) := by
    by_contra hh
    have hd := p.dh
    have h0 := p.hbig
    have hsz := cell_size p.toScale (m:=b+2000*d) (r:=r) (d:=d) (by omega)
      (le_trans (by omega) Nat.lt_two_pow_self.le) hS
    obtain ⟨J,hJ,hJ',A,hA⟩ := Inv.extract p hr w (hI.sub hu) hU hs hne hsz f (lt_of_not_ge hh)
    exact Inv.short_impossible p hr w ((hI.sub hu).sub hJ) hJ' hs hne hS A hA
  obtain ⟨D,gr,hd⟩ := choose_cells hI hn M (b+2000*d) d (2^r) z pen hpen good
  exact ⟨D,gr,le_trans (expect_le_expect fun i _ ↦
    expect_le_expect fun t _ ↦ waste_predict (2^r) z M D t (b-10000*d) (f i)) hd⟩

end Moat
