import Submission.E773.TwoColsGraph
import Submission.E773.ColumnGcd

/-! # Two distinct square-difference columns with many common row neighbors

`E773.TwoCols.select` is the cross-multiplied bound for integer column and row
indices. `select_rational` states the same bounds with rational division and
an explicit common row set. Neither selection requires primes, coprimality, or
any restriction on the position of the anchor within the column set.
-/
namespace E773.TwoCols
open Finset

/-- Ordered pairs of non-anchor columns whose two signed square differences have
large gcd.  `W` is the bound on the gcd itself (not its fourth root). -/
noncomputable def badGcdPairs (Y : ℕ) (a : ℤ) (W : ℕ) : Finset (ℤ × ℤ) :=
  ((Icc (0:ℤ) Y) ×ˢ (Icc (0:ℤ) Y)).filter fun p => p.1 ≠ a ∧ p.2 ≠ a ∧
    W < Int.gcd (p.1^2-a^2) (p.2^2-a^2)

private theorem square_gap {a n : ℤ} {K Y : ℕ} (ha : 0 ≤ a) (hn : 0 ≤ n) (hK : 0 < K)
    (hnfar : n ∉ Icc (a-((Y / (32*K):ℕ):ℤ)) (a+((Y / (32*K):ℕ):ℤ))) :
    n ≠ a ∧ (Y:ℤ)^2 ≤ (32*(K:ℤ))^2 * |n^2-a^2| := by
  let R := Y / (32*K)
  have hd : (R:ℤ) < |n-a| := by
    by_contra! ht
    apply hnfar; apply mem_Icc.mpr
    obtain ⟨h₁,h₂⟩ := abs_sub_le_iff.mp ht
    change a-(R:ℤ) ≤ n ∧ n ≤ a+(R:ℤ); omega
  refine ⟨?_, ?_⟩
  · rintro rfl; simp at hd; exact (Int.natCast_nonneg R).not_gt hd
  have hfloor : Y ≤ 32*K*(R+1) := (Nat.lt_mul_div_succ Y (by positivity)).le
  have hv : (Y:ℤ) ≤ 32*(K:ℤ)*|n-a| := calc
    _ ≤ 32*(K:ℤ)*((R:ℤ)+1) := by exact_mod_cast hfloor
    _ ≤ _ := mul_le_mul_of_nonneg_left (by omega) (by positivity)
  have hs : |n-a|^2 ≤ |n^2-a^2| := by
    rw [show n^2-a^2=(n-a)*(n+a) by ring, abs_mul, abs_of_nonneg (add_nonneg hn ha), sq]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by omega, by omega⟩) (abs_nonneg _)
  calc
    _ ≤ (32*(K:ℤ)*|n-a|)^2 := pow_le_pow_left₀ (by positivity) hv _
    _ = (32*(K:ℤ))^2 * |n-a|^2 := mul_pow ..
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (sq_nonneg _)

/-- Selection with an explicit exceptional-pair budget. Remove columns close to
the arbitrary anchor *before* the Cauchy estimate, so that the gap costs only
`(32*K)^2`. The diagonal is charged separately from the gcd exceptions. -/
theorem select_of_bad_count (M S : Finset ℤ) (T : Finset (ℤ × ℤ)) {Y K W : ℕ} {a : ℤ}
    (hM : M ⊆ Icc (0:ℤ) Y) (hS : S ⊆ Icc (0:ℤ) Y) (hT : T ⊆ M ×ˢ S)
    (hdense : Y^2 ≤ K*T.card) (ha : a ∈ S) (hK : 0 < K) (hlarge : 512*K^2 ≤ Y)
    (hbad : 256*K^2*(badGcdPairs Y a W).card ≤ Y^2) :
    ∃ n ∈ S, ∃ q ∈ S, n ≠ q ∧ (Y:ℤ)^2 ≤ (32*(K:ℤ))^2 * |n^2-a^2| ∧
      (Y:ℤ)^2 ≤ (32*(K:ℤ))^2 * |q^2-a^2| ∧ Int.gcd (n^2-a^2) (q^2-a^2) ≤ W ∧
      Y ≤ 128*K^2*(commonRows M T n q).card := by
  classical
  have h32 : 32*K ≤ Y := le_trans (by nlinarith [Nat.le_self_pow (n := 2) (by decide : 2 ≠ 0) K]) hlarge
  have hY : 0 < Y := lt_of_lt_of_le (by positivity) h32
  have hbox : (Icc (0:ℤ) Y).card ≤ 2*Y := by rw [Int.card_Icc]; omega
  have hm := (card_le_card hM).trans hbox
  have hs := (card_le_card hS).trans hbox
  let R := Y / (32*K)
  let U := Icc (a-(R:ℤ)) (a+(R:ℤ))
  let F := S \ U
  let D := T.filter (fun p => p.2 ∈ F)
  have hU : U.card = 2*R+1 := by dsimp [U]; rw [Int.card_Icc]; omega
  have hR : 32*K*R ≤ Y := Nat.mul_div_le ..
  have hwidth : 4*K*U.card ≤ Y := by rw [hU]; nlinarith only [hR,h32]
  have hmissing : 2*K*(M.card*U.card) ≤ Y^2 := calc
    _ ≤ 2*K*((2*Y)*U.card) := by gcongr
    _ = (4*K*U.card)*Y := by ring
    _ ≤ Y*Y := Nat.mul_le_mul_right _ hwidth
    _ = Y^2 := by ring
  have hD : D ⊆ M ×ˢ F := by
    intro p hp
    obtain ⟨ht,hf⟩ := mem_filter.mp hp
    exact mem_product.mpr ⟨(mem_product.mp (hT ht)).1,hf⟩
  have hcover : T ⊆ D ∪ (M ×ˢ U) := by
    intro p hp
    obtain ⟨hm',hs'⟩ := mem_product.mp (hT hp)
    by_cases hu : p.2 ∈ U
    · exact mem_union_right _ (mem_product.mpr ⟨hm',hu⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hp,mem_sdiff.mpr ⟨hs',hu⟩⟩)
  have htotal : T.card ≤ D.card + M.card*U.card :=
    (card_le_card hcover).trans (by simpa only [card_product] using card_union_le D (M ×ˢ U))
  have hden : Y^2 ≤ (2*K)*D.card := by
    have hh := Nat.mul_le_mul_left (2*K) htotal
    nlinarith only [Nat.mul_le_mul_left 2 hdense, hh, hmissing]
  let B := badGcdPairs Y a W ∪ S.diag
  have hdiag : 256*K^2*S.diag.card ≤ Y^2 := calc
    _ ≤ 256*K^2*(2*Y) := Nat.mul_le_mul_left _ (by simpa using hs)
    _ = (512*K^2)*Y := by ring
    _ ≤ Y*Y := Nat.mul_le_mul_right _ hlarge
    _ = Y^2 := by ring
  have hsparse : 32*(2*K)^2*B.card ≤ Y^2 := by
    have hb : B.card ≤ (badGcdPairs Y a W).card + S.diag.card := card_union_le ..
    have hh := Nat.mul_le_mul_left (256*K^2) hb
    nlinarith only [hh, hbad, hdiag]
  have hF : F ⊆ S := sdiff_subset
  obtain ⟨n,hn,q,hq,hb,hcount⟩ := select_of_sparse M F D B hY (by positivity : 0<2*K) hm
    ((card_le_card hF).trans hs) hD hden hsparse
  have hnS := hF hn
  have hqS := hF hq
  have hnbox := hS hnS
  have hqbox := hS hqS
  obtain ⟨hna,hns⟩ := square_gap (mem_Icc.mp (hS ha)).1 (mem_Icc.mp hnbox).1 hK (mem_sdiff.mp hn).2
  obtain ⟨hqa,hqs⟩ := square_gap (mem_Icc.mp (hS ha)).1 (mem_Icc.mp hqbox).1 hK (mem_sdiff.mp hq).2
  refine ⟨n,hnS,q,hqS,?_,hns,hqs,?_,?_⟩
  · intro e; exact hb (mem_union_right _ (mem_diag.mpr ⟨hnS,e⟩))
  · by_contra! hg
    exact hb (mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr ⟨hnbox,hqbox⟩,hna,hqa,hg⟩))
  · have hsub : commonRows M D n q ⊆ commonRows M T n q := by
      intro m hm'
      obtain ⟨hmM,hmn,hmq⟩ := mem_commonRows.mp hm'
      exact mem_commonRows.mpr ⟨hmM,(mem_filter.mp hmn).1,(mem_filter.mp hmq).1⟩
    calc
      Y ≤ 32*(2*K)^2*(commonRows M D n q).card := hcount
      _ ≤ 32*(2*K)^2*(commonRows M T n q).card := Nat.mul_le_mul_left _ (card_le_card hsub)
      _ = _ := by ring

/-- From absolute edge density `1/K`, choose two columns with separated squares,
controlled gcd of the signed square differences from `a`, and rich common
neighbors in the original edge set. The size condition is only `512*K² ≤ Y`. -/
theorem select (M S : Finset ℤ) (T : Finset (ℤ × ℤ)) {Y K : ℕ} {a : ℤ}
    (hM : M ⊆ Icc (0:ℤ) Y) (hS : S ⊆ Icc (0:ℤ) Y) (hT : T ⊆ M ×ˢ S)
    (hdense : Y^2 ≤ K*T.card) (ha : a ∈ S) (hK : 0 < K) (hlarge : 512*K^2 ≤ Y) :
    ∃ n ∈ S, ∃ q ∈ S, n ≠ q ∧ (Y:ℤ)^2 ≤ (32*(K:ℤ))^2 * |n^2-a^2| ∧
      (Y:ℤ)^2 ≤ (32*(K:ℤ))^2 * |q^2-a^2| ∧ Int.gcd (n^2-a^2) (q^2-a^2) ≤ (9216*K^2)^4 ∧
      Y ≤ 128*K^2*(commonRows M T n q).card := by
  apply select_of_bad_count M S T hM hS hT hdense ha hK hlarge
  have hsieve : (badGcdPairs Y a ((9216*K^2)^4)).card * (9216*K^2) ≤ 36*Y^2 :=
    ColumnGcd.bad_sqdiff_int_card (hS ha) (by positivity)
  nlinarith only [hsieve]

/-- Rational numerical readout and an explicit row subset carrying both edges. -/
theorem select_rational (M S : Finset ℤ) (T : Finset (ℤ × ℤ)) {Y K : ℕ} {a : ℤ}
    (hM : M ⊆ Icc (0:ℤ) Y) (hS : S ⊆ Icc (0:ℤ) Y) (hT : T ⊆ M ×ˢ S)
    (hdense : Y^2 ≤ K*T.card) (ha : a ∈ S) (hK : 0 < K) (hlarge : 512*K^2 ≤ Y) :
    ∃ n ∈ S, ∃ q ∈ S, n ≠ q ∧ (Y:ℚ)^2 / (32*(K:ℚ))^2 ≤ |(n:ℚ)^2-(a:ℚ)^2| ∧
      (Y:ℚ)^2 / (32*(K:ℚ))^2 ≤ |(q:ℚ)^2-(a:ℚ)^2| ∧
      Int.gcd (n^2-a^2) (q^2-a^2) ≤ (9216*K^2)^4 ∧
      ∃ A ⊆ M, (Y:ℚ) / (128*(K:ℚ)^2) ≤ A.card ∧ ∀ m ∈ A, (m,n) ∈ T ∧ (m,q) ∈ T := by
  obtain ⟨n,hn,q,hq,hne,h₁,h₂,hg,hrows⟩ := select M S T hM hS hT hdense ha hK hlarge
  refine ⟨n,hn,q,hq,hne,?_,?_,hg,commonRows M T n q,fun _ h => (mem_commonRows.mp h).1,?_,
    fun _ h => (mem_commonRows.mp h).2⟩
  all_goals apply (div_le_iff₀ (by positivity)).mpr; rw [mul_comm]
  · exact_mod_cast h₁
  · exact_mod_cast h₂
  · exact_mod_cast hrows

end E773.TwoCols
