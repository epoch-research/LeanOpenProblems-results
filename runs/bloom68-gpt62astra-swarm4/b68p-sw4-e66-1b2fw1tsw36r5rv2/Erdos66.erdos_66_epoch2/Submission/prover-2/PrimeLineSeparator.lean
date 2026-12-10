import Submission.PrimeTapeBuild
import Submission.PrimeTapeCross
import Submission.PrimeTapeSeparate
import Submission.PrimeTapeSizes

/-!
# Small palettes for antipodal points on prime-field lines

Uniformly for all large primes to which a fixed integral order maps, a palette
of size `O(p^(2/n²))` separates all but `2*n-1` of the distinct multipliers
from any fixed finite set of nonzero integral coefficients.  Constants may
depend on the order, coefficient set and `n`, not on the target, evaluation,
or prime `p`. Norms and parity are hidden in the digit-tape lemmas.
-/

open Filter
open scoped Classical

namespace PrimeColor

variable {O : Type} [CommRing O] [IsDomain O] {d : ℕ}

/-- Reduction to a field of sufficiently large characteristic separates a fixed
finite set in a finite free domain. No splitting assumption at this prime. -/
theorem prime_eval_injective_on (b : Module.Basis (Fin d) ℤ O) (S : Finset O) :
    ∃ Q : ℕ, ∀ (q : ℕ), Q < q → ∀ (F : Type*) [Field F] [CharP F q] (g : O →+* F),
      Set.InjOn g S ∧ ∀ i ∈ S, i ≠ 0 → g i ≠ 0 := by
  classical
  let E := insert (0 : O) S
  let A := E.biUnion fun x ↦ E.image (fun y ↦ x-y)
  let Q := A.sup (fun x ↦ (Algebra.leftMulMatrix b x).det.natAbs)
  refine ⟨Q, ?_⟩
  intro q hq F _ _ g
  have sep : Set.InjOn g E := by
    intro x hx y hy heq
    by_contra hn
    have hne : x-y ≠ 0 := sub_ne_zero.mpr hn
    have hzero : g (x-y) = 0 := by simpa only [map_sub, sub_eq_zero] using heq
    have hzero' : (((Algebra.leftMulMatrix b (x-y)).det : ℤ) : F) = 0 := by
      simpa only [hzero, zero_dvd_iff, map_intCast] using
        map_dvd g (dvd_intCast_leftMulMatrix_det b (x-y))
    have hdvd : (q : ℤ) ∣ (Algebra.leftMulMatrix b (x-y)).det :=
      (CharP.intCast_eq_zero_iff F q _).mp hzero'
    have hmem : x-y ∈ A := Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_image.mpr ⟨y,hy,rfl⟩⟩
    have hle := Int.natAbs_le_of_dvd_ne_zero hdvd (leftMulMatrix_det_ne_zero b hne)
    have hle' : (Algebra.leftMulMatrix b (x-y)).det.natAbs ≤ Q :=
      Finset.le_sup_of_le hmem le_rfl
    omega
  exact ⟨fun x hx y hy ↦ sep (Finset.mem_insert_of_mem hx) (Finset.mem_insert_of_mem hy),
    fun i hi hn hz ↦ hn (sep (Finset.mem_insert_of_mem hi) (Finset.mem_insert_self ..)
      (hz.trans (map_zero g).symm))⟩

/-- Number of possible observations when the splitting evaluations take values
in the quadratic finite field of characteristic `q`. -/
theorem card_sep_palette {q : ℕ} [Fact q.Prime] (d e M T : ℕ) :
    Nat.card (Bucket d e M T × (Fin d → GaloisField q 2)) =
      (2 * (M / T + 1)) ^ (d*e) * q ^ (2*d) := by
  simp only [Bucket, Nat.card_prod, Nat.card_fun, Nat.card_fin,
    GaloisField.card q 2 (by decide : (2 : ℕ) ≠ 0), ← pow_mul, Nat.mul_comm (M/T+1) 2]

/-- Prime-order separation on an integral finite family of multipliers. -/
theorem exists_prime_line_separator (b : Module.Basis (Fin d) ℤ O) (hd : 0 < d)
    (S : Finset O) (hnz : (0 : O) ∉ S) (n : ℕ) (hn : 0 < n) (Q₀ : ℕ)
    (heval : ∀ (q : ℕ) [Fact q.Prime], Q₀ < q →
      ∃ E : Fin d → O →+* GaloisField q 2, ∀ x : O, (∀ k, E k x = 0) →
        ∀ j, (q : ℤ) ∣ b.repr x j) :
    ∃ L : ℕ, ∀ᶠ p : ℕ in atTop, ∀ (_ : p.Prime) (f : O →+* ZMod p),
      ∃ (k : ℕ) (col : ZMod p → Fin k), k^(n*n) ≤ L*p^2 ∧
        ∀ (c z : ZMod p), z ≠ 0 →
          (S.filter (fun i ↦ col (c + f i * z) = col (c - f i * z))).card ≤ 2*n-1 := by
  classical
  obtain ⟨C,_,hCross⟩ := exists_tape_crosses_of_sizes b S
  obtain ⟨Q, hQ⟩ := prime_eval_injective_on b S
  let Q' := max 2 (max Q Q₀)
  obtain ⟨L,hs⟩ := exists_tape_sizes hd (Nat.mul_pos hn hn) (tapeCrossK b S) C
    (shortSectionConstant b) Q'
  refine ⟨L, ?_⟩
  filter_upwards [hs, eventually_gt_atTop (max Q 2)] with p hsz hp'
  intro hp f
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨q,M,T,W,sz,hPal⟩ := hsz
  let _ : Fact q.Prime := ⟨sz.qp⟩
  have hq' : Q' < q := lt_of_le_of_lt (le_max_left ..) sz.qlarge
  have hq2 : 2 < q := (le_max_left ..).trans_lt hq'
  have hp2 : 2 < p := (le_max_right ..).trans_lt hp'
  have hqQ : Q < q := (show Q ≤ Q' from le_trans (le_max_left ..) (le_max_right ..)).trans_lt hq'
  have hq₀ : Q₀ < q := (show Q₀ ≤ Q' from le_trans (le_max_right ..) (le_max_right ..)).trans_lt hq'
  obtain ⟨E,hE⟩ := heval q hq₀
  obtain ⟨r,hr,hshort,hmid⟩ := zmod_short_midpoint_section b f sz.admissible
  obtain ⟨t⟩ := exists_tape b r sz.Mbig sz.Tpos hshort (by simpa only [Nat.mul_assoc] using sz.fits)
  -- Palette observations are coded by a finite ordinal.
  let P := Bucket d (n*n) M T × (Fin d → GaloisField q 2)
  let _ : Fintype P := Fintype.ofFinite _
  let enc : P ≃ Fin (Fintype.card P) := Fintype.equivFin _
  refine ⟨Fintype.card P, enc ∘ sepColor t E, ?_, ?_⟩
  · have hCard : Fintype.card P = _ := (Nat.card_eq_fintype_card.symm : Fintype.card P = Nat.card P).trans
        (card_sep_palette d (n*n) M T)
    simpa only [hCard] using hPal
  intro c z hz
  let v (i : O) := c + f i*z
  let w (i : O) := c - f i*z
  let U := S.filter fun i ↦ t.bucket (v i) = t.bucket (w i)
  have hb : ∀ i ∈ U, t.bucket (v i) = t.bucket (w i) := fun _ hi ↦ (Finset.mem_filter.mp hi).2
  have hUS : U ⊆ S := Finset.filter_subset ..
  have hsums : ∀ i ∈ U, ∀ j ∈ U, v i + w i = v j + w j := by intros; dsimp [v,w]; ring
  have hcross : ∀ i ∈ U, ∀ j ∈ U, f j * (v i - w i) = f i * (v j - w j) := by
    intros; dsimp [v,w]; ring
  have hlines : PairLines U t.digit v w := ⟨tape_sums (hp.odd_of_ne_two hp2.ne') f hr hmid
      t U v w hsums hb, hCross hp sz f hr t U hUS v w hb hcross⟩
  have hfS := hQ p ((le_max_left ..).trans_lt hp') (ZMod p) f
  have hdif : ∀ i ∈ S, t.digit (v i) ≠ t.digit (w i) := by
    intro i hi
    apply (t.digit_injective (Function.LeftInverse.injective hr)).ne
    intro h
    have ht : (2:ZMod p)*(f i*z)=0 := by dsimp [v,w] at h; linear_combination h
    exact mul_ne_zero (Ring.two_ne_zero (by rw [ringChar.eq (ZMod p) p]; exact hp2.ne'))
      (mul_ne_zero (hfS.2 i hi (fun he ↦ hnz (he ▸ hi))) hz) ht
  have bound := sepColor_collision_bound t E (sz.qp.odd_of_ne_two hq2.ne')
      ((le_max_right ..).trans_lt sz.qlarge) hE S
      (fun k ↦ (hQ q hqQ _ (E k)).1)
      (fun k i hi ↦ (hQ q hqQ _ (E k)).2 i hi (fun h ↦ hnz (h ▸ hi))) v w hdif hlines
  simpa only [Function.comp_apply, enc.apply_eq_iff_eq] using bound

end PrimeColor
#print axioms PrimeColor.exists_prime_line_separator
