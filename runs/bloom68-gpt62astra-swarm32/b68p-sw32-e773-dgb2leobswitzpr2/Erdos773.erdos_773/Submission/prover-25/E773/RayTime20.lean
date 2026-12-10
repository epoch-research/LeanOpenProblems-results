import Submission.E773.Ensemble

/-!
# Time cardinality after adding one ray

Count distinct old times, not points of the cloud. For a pair `(h,e)` with
sum time `t = h + g*e`, the quotient `(h+B)/g` determines `e` within the
fiber of `t`, since `(t+B)/g = (h+B)/g + e`. Only `h` needs to be bounded.
-/

namespace E773.Ray

open scoped Pointwise Classical
open Finset

/-- With old times in `[-B,B]`, a sum time has at most `2*B/g + 1`
representations by an old time and a ray index. -/
theorem timeCard_add_ray_raw (S : Finset Plane) (C : Finset ℤ) (x : ℤ → T) {g B : ℕ}
    (hg : 0 < g) (hS : ∀ z ∈ S, |z.1| ≤ (B : ℤ)) :
    timeCard S * C.card ≤
      timeCard (S + C.image (fun e => ((g : ℤ) * e, x e))) * (2 * B / g + 1) := by
  let E : Finset Plane := C.image fun e => ((g : ℤ) * e, x e)
  let J := Icc (0 : ℤ) ((2 * B / g : ℕ) : ℤ)
  have hJ : J.card = 2 * B / g + 1 := by
    simp only [J, Int.card_Icc, sub_zero, Int.toNat_natCast_add_one]
  have hg' : 0 < (g : ℤ) := by exact_mod_cast hg
  let enc (p : ℤ × ℤ) := (p.1 + (g : ℤ) * p.2, (p.1 + B) / g)
  have decode (h e : ℤ) : (h + (g : ℤ) * e + B) / g = (h + B) / g + e := by
    rw [add_right_comm h, Int.add_mul_ediv_left _ _ hg'.ne']
  have hinj : Function.Injective enc := by
    rintro ⟨h, e⟩ ⟨h', e'⟩ heq
    have ht : h + (g : ℤ) * e = h' + (g : ℤ) * e' := congrArg Prod.fst heq
    have hq : (h + B) / g = (h' + B) / g := congrArg Prod.snd heq
    have he : e = e' := by
      simpa only [decode, hq, add_right_inj] using congrArg (fun t : ℤ => (t + B) / g) ht
    subst e'
    exact Prod.ext (add_right_cancel ht) rfl
  change (S.image Prod.fst).card * C.card ≤ ((S + E).image Prod.fst).card * _
  rw [← hJ, ← card_product, ← card_product]
  refine card_le_card_of_injOn enc ?_ hinj.injOn
  rintro ⟨h, e⟩ hp
  obtain ⟨hh, he⟩ := mem_product.mp hp
  obtain ⟨z, hz, rfl⟩ := mem_image.mp hh
  obtain ⟨hl, hu⟩ := abs_le.mp (hS z hz)
  refine mem_product.mpr ⟨?_, mem_Icc.mpr ⟨?_, ?_⟩⟩
  · exact mem_image.mpr ⟨z + ((g : ℤ) * e, x e), add_mem_add hz (mem_image_of_mem _ he), rfl⟩
  · exact Int.ediv_nonneg (by omega) hg'.le
  · change (z.1 + B) / g ≤ ((2 * B / g : ℕ) : ℤ)
    rw [Int.natCast_ediv, Nat.cast_mul, Nat.cast_ofNat]
    exact Int.ediv_le_ediv hg' (by omega)

/-- Adding the ray preserves the target number of distinct times up to `K^6`.
No spacing or location hypothesis on the indices in `C` is needed. -/
theorem timeCard_add_ray (S : Finset Plane) (C : Finset ℤ) (x : ℤ → T) {g n R M K : ℕ}
    (hK : 2 ≤ K) (hg : 0 < g) (hgR : g ≤ R) (hR : R ≤ K * timeCard S)
    (hS : ∀ z ∈ S, |z.1| ≤ ((K * R : ℕ) : ℤ)) (hM : M ≤ K * C.card)
    (hn : n * R ≤ K * g * M) :
    n * R ≤ K ^ 6 * timeCard (S + C.image (fun e => ((g : ℤ) * e, x e))) := by
  let A := timeCard (S + C.image (fun e => ((g : ℤ) * e, x e)))
  let L := 2 * (K * R) / g + 1
  have hcount : timeCard S * C.card ≤ A * L := timeCard_add_ray_raw S C x hg hS
  have hpow : 2 * K + 1 ≤ K ^ 3 := calc
    _ ≤ 4 * K := by omega
    _ ≤ K ^ 2 * K := Nat.mul_le_mul_right K (Nat.pow_le_pow_left hK 2)
    _ = _ := (pow_succ K 2).symm
  have hL : L * g ≤ K ^ 3 * R := calc
    _ = (2 * (K * R) / g) * g + g := by simp only [L, add_mul, one_mul]
    _ ≤ 2 * (K * R) + R := Nat.add_le_add (Nat.div_mul_le_self _ _) hgR
    _ = (2 * K + 1) * R := by ring
    _ ≤ _ := Nat.mul_le_mul_right R hpow
  change n * R ≤ K ^ 6 * A
  apply (Nat.mul_le_mul_right_iff (hg.trans_le hgR)).mp
  calc
    n * R * R ≤ (K * g * (K * C.card)) * (K * timeCard S) :=
      Nat.mul_le_mul (hn.trans (Nat.mul_le_mul_left _ hM)) hR
    _ = K ^ 3 * g * (timeCard S * C.card) := by ring
    _ ≤ K ^ 3 * g * (A * L) := Nat.mul_le_mul_left _ hcount
    _ = (K ^ 3 * A) * (L * g) := by ac_rfl
    _ ≤ (K ^ 3 * A) * (K ^ 3 * R) := Nat.mul_le_mul_left _ hL
    _ = K ^ 6 * A * R := by ring

end E773.Ray
