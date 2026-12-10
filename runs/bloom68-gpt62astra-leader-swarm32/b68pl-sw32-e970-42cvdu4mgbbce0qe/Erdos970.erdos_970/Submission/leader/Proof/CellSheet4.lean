import Submission.Proof.Sheet4
import Submission.Proof.KeyCrt29
import Submission.Proof.Dyad27

/-! # Genuine CRT sheets for the two occupied cell shapes

The unary bank tests suffice for the coprimality assertions on the axes. In contrast,
the bounded lift is used only after the two actual `pairBank` tests, including their
size slabs, have been verified. The non-direct route then removes the clipped anchor
*exactly*, giving the unmodified `jointErr` on each contributing pair.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.Cell4
open Finset HostFreeze29 Volume27 Dyad27 BoxCRT4
open scoped Classical
noncomputable section

variable {C : Palette} {D D' : Arm} {R M v Y : ℕ} {A c : ℤ} {P : Finset ℕ}

/-- The unfiltered arithmetic is valid on independent axis slots; it needs neither
an upper bound on their product nor a coprimality condition between the two axes. -/
private structure UnitSlots (v w s m n : ℕ) (A c : ℤ) : Prop where
  pos : 0 < w ∧ 0 < s
  fixed : s.Coprime (v*w)
  first : m.Coprime (v*w)
  second : n.Coprime (v*w)
  bad : ∀ p : ℕ, p.Prime → p ∣ w → ¬(p:ℤ) ∣ A-(v:ℤ)*c

private theorem units_of_slots {z : Shell} {p u p' t s m n : ℕ}
    (data : CRT23.Data v A c P C.F)
    (hD : D.allowed ⊆ (P : Set ℕ)) (hD' : D'.allowed ⊆ (P : Set ℕ))
    (he : z.E ∈ offBank C D z.j z.K (z.X R)) (he' : z.E' ∈ offBank C D' z.k z.K (z.X R))
    (hp : p ∈ tagBank C D z.j z.K) (hu : u ∈ restBank C D z.j z.K (z.X R))
    (hp' : p' ∈ tagBank C D' z.k z.K) (ht : t ∈ restBank C D' z.k z.K (z.X R))
    (hs : matchMod C z.g z.r p u p' t = s*m*n) :
    UnitSlots v (offMod C z.g z.r z.E z.E') s m n A c := by
  obtain ⟨hw,hS,_,_,hA,hunit⟩ :=
    KeyCrt29.arithmetic (g:=z.g) (r:=z.r) data hD hD' he he' hp hu hp' ht
  rw [hs] at hS hunit
  obtain ⟨husm,hun⟩ := Nat.coprime_mul_iff_left.mp hunit
  obtain ⟨hus,hum⟩ := Nat.coprime_mul_iff_left.mp husm
  refine ⟨⟨hw,Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right hS)⟩,hus,hum,hun,?_⟩
  intro q hq hqw hd
  have hqvw : q ∣ v*offMod C z.g z.r z.E z.E' := hqw.trans (dvd_mul_left ..)
  exact (Nat.prime_iff_prime_int.mp hq).not_isUnit
    (hA.isUnit_of_dvd' hd (Int.natCast_dvd_natCast.mpr hqvw))

/-- Unlike `units_of_slots`, this equality uses *joint support*: the lift queries
`w` and the full matching modulus only for a pair of actually admissible parents. -/
private theorem full_of_pairs {z : Shell} {x : Quad} {s m n : ℕ}
    (data : CRT23.Data v A c P C.F) (L : CRT23.Lift M v A c P C.F) (hM : R^2 ≤ M)
    (hD : D.allowed ⊆ (P : Set ℕ)) (hD' : D'.allowed ⊆ (P : Set ℕ))
    (he : z.E ∈ offBank C D z.j z.K (z.X R)) (he' : z.E' ∈ offBank C D' z.k z.K (z.X R))
    (hv : 0 < v) (hroute : v*offMod C z.g z.r z.E z.E' ≠ 1 ∨ (v:ℤ)*Y < max |A| |(v:ℤ)*Y-A|)
    (hx : x ∈ quads C D D' R z)
    (hs : matchMod C z.g z.r x.1.1 x.1.2 x.2.1 x.2.2 = s*m*n) :
    test C z (fun q ↦ Masked23.clippedErr 1 Y (CRT23.anchor 1 A v) q L.c) x =
      jointErr (offMod C z.g z.r z.E z.E') s v c A 0 Y m n := by
  obtain ⟨hl,hr⟩ := mem_product.mp hx
  have legal := KeyCrt29.pair_legal (g:=z.g) (r:=z.r) data hD hD' hM he he' hl hr
  have h := legal.full data L hv hroute
  unfold test jointErr
  rw [hs] at h ⊢
  simpa only [Int.cast_natCast, Int.cast_zero, sub_zero] using h

private theorem bins_dyad {S : Finset ℕ} (u : ℕ) (hS : ∀ a ∈ S, 0 < a) :
    bins S u ⊆ Ico (2^u) (2*2^u) := fun _ hm ↦ mem_Ico.mpr ((bins_iff_of_pos hS).mp hm).2

private theorem full_window {m n B T : ℕ} (hm : m ∈ Ico B (2*B)) (hn : n ∈ Ico T (2*T)) :
    0 ≤ m*n ∧ m*n < 4*B*T := by
  refine ⟨Nat.zero_le _, (Nat.mul_lt_mul_of_lt_of_lt (mem_Ico.mp hm).2 (mem_Ico.mp hn).2).trans_eq ?_⟩
  ring

/-- A designated tag gives a prime on the high axis; the hypothesis on `T` excludes 2. -/
theorem tag_bins_prime_of_tagged {j K h : ℕ} (ht : D.tagged = true) (hT : ∀ p ∈ C.T, 2 < p) :
    ∀ p ∈ bins (tagBank C D j K) h, p.Prime ∧ p ≠ 2 := by
  intro p hp
  have hm : p ∈ bank C D := (mem_filter.mp (show p ∈ tagBank C D j K from (mem_filter.mp hp).1)).1
  have hmem : p ∈ C.T := by simpa [bank,ht] using hm
  exact ⟨C.prime p hmem, (hT p hmem).ne'⟩

/-- Alternatively the lower dyadic endpoint alone excludes both the dummy tag 1 and 2. -/
theorem tag_bins_prime_of_two_lt {j K h : ℕ} (hM : 2 < 2^h) :
    ∀ p ∈ bins (tagBank C D j K) h, p.Prime ∧ p ≠ 2 := by
  intro p hp
  have ht : p ∈ tagBank C D j K := (mem_filter.mp hp).1
  have hlarge := hM.trans_le ((bins_iff (tagBank_on ht).1.1).mp hp).2.1
  have hm : p ∈ bank C D := (mem_filter.mp ht).1
  refine ⟨?_, hlarge.ne'⟩
  cases h : D.tagged with
  | false => simp [bank,h] at hm; omega
  | true => exact C.prime _ (by simpa [bank,h] using hm)

variable {b : Rect} {U V : ℝ}
-- These notations expand to the original frozen factors in the public statements.
local notation "zᵦ" => shell b
local notation "wᵦ" => offMod C (Shell.g zᵦ) (Shell.r zᵦ) (Shell.E zᵦ) (Shell.E' zᵦ)
local notation "s₀" => baseMod C (Shell.g zᵦ) (Shell.r zᵦ)
local notation "sₕ" => s₀*(b.a 5*b.a 6)
local notation "sₗ" => s₀*(b.a 4*b.a 5)
local notation "tag₁" => tagBank C D (Shell.j zᵦ) (Shell.K zᵦ)
local notation "rest₁" => restBank C D (Shell.j zᵦ) (Shell.K zᵦ) (Shell.X zᵦ R)
local notation "rest₂" => restBank C D' (Shell.k zᵦ) (Shell.K zᵦ) (Shell.X zᵦ R)

/-- The actual high sheet: the first tag and its cofactor vary inside the mixed
product window, while the entire admissible second pair is frozen. -/
theorem high_sheet (hb : b ∈ active C D D' R zᵦ true)
    (he : (zᵦ).E ∈ offBank C D (zᵦ).j (zᵦ).K ((zᵦ).X R))
    (he' : (zᵦ).E' ∈ offBank C D' (zᵦ).k (zᵦ).K ((zᵦ).X R))
    (data : CRT23.Data v A c P C.F) (L : CRT23.Lift M v A c P C.F) (hM : R^2 ≤ M)
    (hD : D.allowed ⊆ (P : Set ℕ)) (hD' : D'.allowed ⊆ (P : Set ℕ)) (hv : 0 < v)
    (hroute : v*wᵦ ≠ 1 ∨ (v:ℤ)*Y < max |A| |(v:ℤ)*Y-A|)
    (hU : 0 ≤ U) (hV : 0 ≤ V) (ha : ∀ m ∈ tag₁, |weight m| ≤ U)
    (hbnd : ∀ n ∈ rest₁, |weight n| ≤ V)
    (hprime : ∀ m ∈ bins tag₁ (b.h 0), m.Prime ∧ m ≠ 2) :
    Nonempty (Sheet true b.M b.N wᵦ sₕ v Y A c
      (cell C D D' R b true (test C zᵦ (fun q ↦ Masked23.clippedErr 1 Y (CRT23.anchor 1 A v) q L.c))) U V) := by
  obtain ⟨p₀,n₀,p',t,_,_,hA,hB,_,_,_,_,ep',et⟩ := large_witness hb
  subst p'; subst t
  let I := bins tag₁ (b.h 0)
  let K := bins rest₁ (b.h 1)
  let lo := slabLo D (zᵦ).j (zᵦ).K (zᵦ).E + 1
  let hi := slabHi D (zᵦ).j (zᵦ).K ((zᵦ).X R) (zᵦ).E + 1
  have hI {m : ℕ} (hm : m ∈ I) : m ∈ tag₁ := (mem_filter.mp hm).1
  have hK {n : ℕ} (hn : n ∈ K) : n ∈ rest₁ := (mem_filter.mp hn).1
  have hS (m n : ℕ) : matchMod C (zᵦ).g (zᵦ).r m n (b.a 5) (b.a 6) = sₕ*m*n := by
    unfold matchMod; ac_rfl
  have slots (m n : ℕ) (hm : m ∈ tag₁) (hn : n ∈ rest₁) :=
    units_of_slots (z:=zᵦ) data hD hD' he he' hm hn hB.1 hB.2.1 (hS m n)
  have fixed := slots p₀ n₀ hA.1 hA.2.1
  refine ⟨{ I := I, K := K, L := lo, H := hi, a := weight, b := weight,
            pos := fixed.pos, unitS := fixed.fixed, red := data.red, bad := fixed.bad,
            dyadI := bins_dyad _ (fun _ hm ↦ (tagBank_on hm).1.1),
            dyadK := bins_dyad _ (fun _ hn ↦ (restBank_on hn).1.1),
            unitI := fun m hm ↦ (slots m n₀ (hI hm) hA.2.1).first,
            unitK := fun n hn ↦ (slots p₀ n hA.1 (hK hn)).second,
            primeI := fun _ ↦ hprime, cpos := ⟨hU,hV⟩,
            ha := fun m hm ↦ ha m (hI hm), hb := fun n hn ↦ hbnd n (hK hn), count := ?_ }⟩
  rw [high_window hb, sumBox]
  simp only [sum_filter]
  apply sum_congr rfl; intro m hm
  apply sum_congr rfl; intro n hn
  change (if lo ≤ m*n ∧ m*n < hi then _ else (0:ℝ)) = (if lo ≤ m*n ∧ m*n < hi then _ else 0)
  by_cases hw : lo ≤ m*n ∧ m*n < hi
  · simp only [if_pos hw]
    obtain ⟨hj,hgr,hE,_⟩ := factors_pos_of_slab hA.2.2
    have hs := (slab_iff D ((zᵦ).X R) (m*n) hj hgr hE).mpr
      ⟨Nat.lt_of_succ_le hw.1, Nat.le_of_lt_succ hw.2⟩
    have hq : ((m,n),(b.a 5,b.a 6)) ∈ quads C D D' R zᵦ :=
      mem_quads_iff_banks.mpr ⟨⟨hI hm,hK hn,hs⟩,hB⟩
    exact congrArg (weight m * weight n * ·) (full_of_pairs data L hM hD hD' he he' hv hroute hq (hS m n))
  · simp only [if_neg hw]

/-- The actual low sheet: both tags are frozen and each cofactor is clipped by
its own parent. The interval `[0,4*M*N)` contains the entire resulting rectangle. -/
theorem low_sheet (hb : b ∈ active C D D' R zᵦ false)
    (he : (zᵦ).E ∈ offBank C D (zᵦ).j (zᵦ).K ((zᵦ).X R))
    (he' : (zᵦ).E' ∈ offBank C D' (zᵦ).k (zᵦ).K ((zᵦ).X R))
    (data : CRT23.Data v A c P C.F) (L : CRT23.Lift M v A c P C.F) (hM : R^2 ≤ M)
    (hD : D.allowed ⊆ (P : Set ℕ)) (hD' : D'.allowed ⊆ (P : Set ℕ)) (hv : 0 < v)
    (hroute : v*wᵦ ≠ 1 ∨ (v:ℤ)*Y < max |A| |(v:ℤ)*Y-A|)
    (hU : 0 ≤ U) (hV : 0 ≤ V) (ha : ∀ m ∈ rest₁, |weight m| ≤ U)
    (hbnd : ∀ n ∈ rest₂, |weight n| ≤ V) :
    Nonempty (Sheet false b.M b.N wᵦ sₗ v Y A c
      (cell C D D' R b false (test C zᵦ (fun q ↦ Masked23.clippedErr 1 Y (CRT23.anchor 1 A v) q L.c))) U V) := by
  obtain ⟨p,m₀,p',n₀,_,_,hA,hB,_,_,_,ep,ep',_⟩ := low_witness hb
  subst p; subst p'
  let I := clipped rest₁ (b.h 0) D (zᵦ).j (zᵦ).K ((zᵦ).X R) (zᵦ).E (b.a 4)
  let K := clipped rest₂ (b.h 1) D' (zᵦ).k (zᵦ).K ((zᵦ).X R) (zᵦ).E' (b.a 5)
  have binI {m : ℕ} (hm : m ∈ I) : m ∈ bins rest₁ (b.h 0) := (mem_filter.mp hm).1
  have binK {n : ℕ} (hn : n ∈ K) : n ∈ bins rest₂ (b.h 1) := (mem_filter.mp hn).1
  have hI {m : ℕ} (hm : m ∈ I) : m ∈ rest₁ := (mem_filter.mp (binI hm)).1
  have hK {n : ℕ} (hn : n ∈ K) : n ∈ rest₂ := (mem_filter.mp (binK hn)).1
  have dyI : I ⊆ Ico b.M (2*b.M) := fun _ hm ↦ bins_dyad _ (fun _ h ↦ (restBank_on h).1.1) (binI hm)
  have dyK : K ⊆ Ico b.N (2*b.N) := fun _ hn ↦ bins_dyad _ (fun _ h ↦ (restBank_on h).1.1) (binK hn)
  have hS (m n : ℕ) : matchMod C (zᵦ).g (zᵦ).r (b.a 4) m (b.a 5) n = sₗ*m*n := by
    unfold matchMod; ac_rfl
  have slots (m n : ℕ) (hm : m ∈ rest₁) (hn : n ∈ rest₂) :=
    units_of_slots (z:=zᵦ) data hD hD' he he' hA.1 hm hB.1 hn (hS m n)
  have fixed := slots m₀ n₀ hA.2.1 hB.2.1
  refine ⟨{ I := I, K := K, L := 0, H := 4*b.M*b.N, a := weight, b := weight,
            pos := fixed.pos, unitS := fixed.fixed, red := data.red, bad := fixed.bad,
            dyadI := dyI, dyadK := dyK,
            unitI := fun m hm ↦ (slots m n₀ (hI hm) hB.2.1).first,
            unitK := fun n hn ↦ (slots m₀ n hA.2.1 (hK hn)).second,
            primeI := by simp, cpos := ⟨hU,hV⟩,
            ha := fun m hm ↦ ha m (hI hm), hb := fun n hn ↦ hbnd n (hK hn), count := ?_ }⟩
  rw [low_product, sumBox]
  apply sum_congr rfl; intro m hm
  apply sum_congr rfl; intro n hn
  rw [if_pos (full_window (dyI hm) (dyK hn))]
  have hq : ((b.a 4,m),(b.a 5,n)) ∈ quads C D D' R zᵦ :=
    mem_quads_iff_banks.mpr ⟨⟨hA.1,hI hm,(mem_filter.mp hm).2⟩,hB.1,hK hn,(mem_filter.mp hn).2⟩
  exact congrArg (weight m * weight n * ·) (full_of_pairs data L hM hD hD' he he' hv hroute hq (hS m n))

end
end Erdos970.Cell4
