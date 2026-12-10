import Submission.E138.Common

/-! # Counting coarse cell words

In one coordinate the lift of a word imposes an open interval of slopes.
Its endpoints have denominators less than `k`; their mediant has denominator
less than `2*k`. This gives an exact integer-division code, even for a word
that was originally sampled on a wall. A single repeat then constrains the
slope numerator independently of the side count `M`.
-/

namespace E138

private theorem mediant_between {a b c d : ℝ} (hb : 0 < b) (hd : 0 < d)
    (h : a / b < c / d) :
    a / b < (a+c) / (b+d) ∧ (a+c) / (b+d) < c / d := by
  have h' := (div_lt_div_iff₀ hb hd).mp h
  rw [div_lt_div_iff₀ hb (add_pos hb hd), div_lt_div_iff₀ (add_pos hb hd) hd]
  constructor <;> linarith only [h']

/-- One coordinate can be lifted exactly with integer coefficients and a small denominator. -/
private theorem integer_lift {k : ℕ} (hk : 2 ≤ k) (a d : ℝ) :
    ∃ q p s : ℤ, 0 < q ∧ q < 2 * (k : ℤ) ∧
      ∀ i : Fin k, (p + (i.val : ℤ)*s) / q = ⌊a + (i.val : ℝ)*d⌋ := by
  classical
  let c (i : Fin k) : ℤ := ⌊a + (i.val : ℝ)*d⌋
  let P := (Finset.univ : Finset (Fin k × Fin k)).filter (fun v => v.1.val < v.2.val)
  have inP (i j : Fin k) : (i,j) ∈ P ↔ i.val < j.val := by simp [P]
  let i₀ : Fin k := ⟨0, by omega⟩
  let i₁ : Fin k := ⟨1, by omega⟩
  have hP : P.Nonempty := ⟨(i₀, i₁), (inP _ _).mpr (by change 0 < 1; decide)⟩
  let g (v : Fin k × Fin k) : ℤ := (v.2.val : ℤ) - v.1.val
  let n (v : Fin k × Fin k) : ℤ := c v.2 - c v.1
  let L (v : Fin k × Fin k) := ((n v - 1 : ℤ) : ℝ) / (g v : ℝ)
  let U (v : Fin k × Fin k) := ((n v + 1 : ℤ) : ℝ) / (g v : ℝ)
  have hg {v} (hv : v ∈ P) : 0 < g v := by
    have := (Finset.mem_filter.mp hv).2
    dsimp [g]; omega
  have hgR {v} (hv : v ∈ P) : (0 : ℝ) < g v := by exact_mod_cast hg hv
  have hd {v} (hv : v ∈ P) : L v < d ∧ d < U v := by
    dsimp only [L, U]
    rw [div_lt_iff₀ (hgR hv), lt_div_iff₀ (hgR hv)]
    dsimp only [g, n, c]; push_cast
    constructor
    · linarith only [Int.floor_le (a + (v.2.val : ℝ)*d), Int.lt_floor_add_one (a + (v.1.val : ℝ)*d)]
    · linarith only [Int.floor_le (a + (v.1.val : ℝ)*d), Int.lt_floor_add_one (a + (v.2.val : ℝ)*d)]
  obtain ⟨lo, hlo, hL⟩ := P.exists_max_image L hP
  obtain ⟨hi, hhi, hU⟩ := P.exists_min_image U hP
  let q := g lo + g hi
  let s := (n lo - 1) + (n hi + 1)
  have hq : 0 < q := add_pos (hg hlo) (hg hhi)
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have hqk : q < 2 * (k : ℤ) := by
    dsimp [q, g]; have := lo.2.isLt; have := hi.2.isLt; omega
  have hm : L lo < (s : ℝ)/q ∧ (s : ℝ)/q < U hi := by
    simpa only [L, U, s, q, Int.cast_add] using
      mediant_between (hgR hlo) (hgR hhi) ((hd hlo).1.trans (hd hhi).2)
  have hs {v} (hv : v ∈ P) :
      (n v - 1) * q < s * g v ∧ s * g v < (n v + 1) * q := by
    constructor
    · exact_mod_cast (div_lt_div_iff₀ (hgR hv) hqR).mp ((hL _ hv).trans_lt hm.1)
    · exact_mod_cast (div_lt_div_iff₀ hqR (hgR hv)).mp (hm.2.trans_le (hU _ hv))
  let f (i : Fin k) := c i * q - (i.val : ℤ) * s
  have hf (i j : Fin k) : f j < f i + q := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · have h := (hs ((inP i j).mpr hij)).1
      dsimp only [f, n, g] at h ⊢; linarith only [h]
    · omega
    · have h := (hs ((inP j i).mpr hji)).2
      dsimp only [f, n, g] at h ⊢; linarith only [h]
  obtain ⟨t, _, ht⟩ := (Finset.univ : Finset (Fin k)).exists_max_image f ⟨i₀, Finset.mem_univ _⟩
  refine ⟨q, f t, s, hq, hqk, fun i => (Int.ediv_eq_iff_of_pos hq).mpr ?_⟩
  change c i * q ≤ f t + i.val * s ∧ f t + i.val * s < c i * q + q
  constructor
  · have h := ht i (Finset.mem_univ _); dsimp only [f] at h ⊢; linarith only [h]
  · have h := hf i t; dsimp only [f] at h ⊢; linarith only [h]

private theorem ediv_mod_congr {q M x y : ℤ} (hq : q ≠ 0) (h : x ≡ y [ZMOD q*M]) :
    x / q % M = y / q % M := by
  obtain ⟨t, rfl⟩ := Int.modEq_iff_add_fac.mp h
  rw [show q*M*t = (t*M)*q by ring, Int.add_mul_ediv_right _ _ hq, Int.add_mul_emod_self_right]

/-- Both integer numerators may be reduced modulo `q*M`. -/
private theorem normalized_lift {k M : ℕ} (hk : 2 ≤ k) (hM : 2 ≤ M) (a d : ℝ) :
    ∃ q p s : ℤ, 0 < q ∧ q < 2 * (k : ℤ) ∧ 0 ≤ p ∧ p < q*M ∧ 0 ≤ s ∧ s < q*M ∧
      ∀ i : Fin k, (p + (i.val : ℤ)*s) / q % M = ⌊a + (i.val : ℝ)*d⌋ % (M : ℤ) := by
  obtain ⟨q, p, s, hq, hqk, h⟩ := integer_lift hk a d
  have hN : 0 < q*(M : ℤ) := mul_pos hq (by omega)
  refine ⟨q, p % (q*M), s % (q*M), hq, hqk, Int.emod_nonneg _ hN.ne', Int.emod_lt_of_pos _ hN,
    Int.emod_nonneg _ hN.ne', Int.emod_lt_of_pos _ hN, fun i => ?_⟩
  rw [← h]
  exact ediv_mod_congr hq.ne' ((Int.mod_modEq _ _).add ((Int.mod_modEq _ _).mul_left _))

/-- A repeat at gap `y-x` determines the slope using only a wrap count and an
error of absolute value less than `q`. -/
private theorem slope_from_repeat {M q p s x y : ℤ}
    (hM : 1 ≤ M) (hq : 0 < q) (hs₀ : 0 ≤ s) (hs₁ : s < q*M) (hxy : x < y)
    (hr : (p+x*s)/q % M = (p+y*s)/q % M) :
    ∃ u e : ℤ, 0 ≤ u ∧ u ≤ y-x ∧ -q < e ∧ e < q ∧ (q*M*u + e) / (y-x) = s := by
  obtain ⟨u, hu⟩ := Int.modEq_iff_dvd.mp (show (p+x*s)/q ≡ (p+y*s)/q [ZMOD M] from hr)
  let e := (p+y*s) % q - (p+x*s) % q
  have hstep : (y-x)*s = q*M*u + e := by
    dsimp only [e]
    linear_combination Int.emod_add_mul_ediv (p+x*s) q - Int.emod_add_mul_ediv (p+y*s) q + q*hu
  have he₀ : -q < e := by
    dsimp only [e]; linarith only [Int.emod_nonneg (p+y*s) hq.ne', Int.emod_lt_of_pos (p+x*s) hq]
  have he₁ : e < q := by
    dsimp only [e]; linarith only [Int.emod_nonneg (p+x*s) hq.ne', Int.emod_lt_of_pos (p+y*s) hq]
  have hqN : q ≤ q*M := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hM hq.le
  have hN := (hq.trans_le hqN).le
  have hu₀ : 0 ≤ u := by
    by_contra! H
    have hl := mul_le_mul_of_nonneg_left (show u ≤ -1 by omega) hN
    linarith only [hl, hstep, he₁, hqN, mul_nonneg (sub_nonneg.mpr hxy.le) hs₀]
  have hu₁ : u ≤ y-x := by
    by_contra! H
    have hl := mul_le_mul_of_nonneg_left (show y-x+1 ≤ u by omega) hN
    linarith only [hl, hstep, he₀, hqN, mul_lt_mul_of_pos_left hs₁ (sub_pos.mpr hxy)]
  exact ⟨u, e, hu₀, hu₁, he₀, he₁, Int.ediv_eq_of_eq_mul_right (sub_pos.mpr hxy).ne' hstep.symm⟩

private theorem recenter (M q p s t i : ℤ) (hq : q ≠ 0) :
    ((p+t*s)/q % M + ((p+t*s)%q + (i-t)*s)/q) % M = (p+i*s)/q % M := by
  have he : p+i*s = ((p+t*s)%q + (i-t)*s) + ((p+t*s)/q)*q := by
    linear_combination (Int.emod_add_ediv_mul (p+t*s) q).symm
  rw [Int.emod_add_emod, he, Int.add_mul_ediv_right _ _ hq, add_comm ((p+t*s)/q)]

private theorem int_in_fin (N : ℕ) {z : ℤ} (hz : 0 ≤ z) (hn : z < N) :
    ∃ t : Fin N, (t.val : ℤ) = z :=
  ⟨⟨z.toNat, by omega⟩, Int.toNat_of_nonneg hz⟩

private abbrev GlobalCode (k M : ℕ) := Fin (2*k) × Fin (2*k*M) × Fin (2*k*M)

private def evalGlobal {k M : ℕ} (v : GlobalCode k M) (i : Fin k) : ℤ :=
  ((v.2.1.val : ℤ) + (i.val : ℤ) * v.2.2.val) / v.1.val % M

private theorem global_param {k M : ℕ} (hk : 2 ≤ k) (hM : 2 ≤ M) (a d : ℝ) :
    ∃ v : GlobalCode k M, ∀ i : Fin k,
      evalGlobal v i = ⌊a + (i.val : ℝ)*d⌋ % (M : ℤ) := by
  obtain ⟨q,p,s,hq,hqk,hp₀,hp₁,hs₀,hs₁,hw⟩ := normalized_lift hk hM a d
  have hB := mul_le_mul_of_nonneg_right hqk.le (Nat.cast_nonneg (α := ℤ) M)
  obtain ⟨vq, eq_q⟩ := int_in_fin (2*k) hq.le (by push_cast; exact hqk)
  obtain ⟨vp, eq_p⟩ := int_in_fin (2*k*M) hp₀ (by push_cast; exact hp₁.trans_le hB)
  obtain ⟨vs, eq_s⟩ := int_in_fin (2*k*M) hs₀ (by push_cast; exact hs₁.trans_le hB)
  exact ⟨(vq,vp,vs), fun i => by simpa only [evalGlobal, eq_q, eq_p, eq_s] using hw i⟩

private abbrev LocalCode (k : ℕ) := Fin (2*k) × Fin (2*k) × Fin k × Fin (4*k)

private def evalLocal {k : ℕ} (M : ℕ) (c : ℤ) (t h : Fin k) (v : LocalCode k) (i : Fin k) : ℤ :=
  let q : ℤ := v.1.val
  let r : ℤ := v.2.1.val
  let u : ℤ := v.2.2.1.val
  let e : ℤ := (v.2.2.2.val : ℤ) - 2*k
  let s := (q*M*u + e) / (h.val : ℤ)
  (c + (r + ((i.val : ℤ)-t.val)*s)/q) % M

private theorem local_param {k M : ℕ} (hk : 2 ≤ k) (hM : 2 ≤ M) (a d : ℝ)
    (t x y h : Fin k) (hxy : x < y) (hh : (h.val : ℤ) = (y.val : ℤ) - x.val)
    (hr : ⌊a + (x.val : ℝ)*d⌋ % (M : ℤ) = ⌊a + (y.val : ℝ)*d⌋ % (M : ℤ)) :
    ∃ v : LocalCode k, ∀ i : Fin k,
      evalLocal M (⌊a + (t.val : ℝ)*d⌋ % (M : ℤ)) t h v i = ⌊a + (i.val : ℝ)*d⌋ % (M : ℤ) := by
  obtain ⟨q,p,s,hq,hqk,_,_,hs₀,hs₁,hw⟩ := normalized_lift hk hM a d
  obtain ⟨u,e,hu₀,hu₁,he₀,he₁,hse⟩ := slope_from_repeat (show 1 ≤ (M : ℤ) by omega) hq hs₀ hs₁
    (show (x.val : ℤ) < y.val by exact_mod_cast hxy) ((hw x).trans (hr.trans (hw y).symm))
  obtain ⟨vq, eq_q⟩ := int_in_fin (2*k) hq.le (by push_cast; exact hqk)
  obtain ⟨vr, eq_r⟩ := int_in_fin (2*k) (Int.emod_nonneg (p+(t.val : ℤ)*s) hq.ne')
    (by push_cast; exact (Int.emod_lt_of_pos _ hq).trans hqk)
  obtain ⟨vu, eq_u⟩ := int_in_fin k hu₀ (by have := y.isLt; omega)
  obtain ⟨ve, eq_e⟩ := int_in_fin (4*k) (show 0 ≤ e+2*k by omega) (by push_cast; omega)
  have eq_e' : (ve.val : ℤ) - 2*k = e := by omega
  refine ⟨(vq,vr,vu,ve), fun i => ?_⟩
  simp only [evalLocal, eq_q, eq_r, eq_u, eq_e', hh, hse, ← hw t]
  exact (recenter M q p s t.val i.val hq.ne').trans (hw i)

/-- The finite family of global schedules. For `2 ≤ k,M` this is exactly the
set of all schedules with arbitrary real start and step. -/
noncomputable def coarseWords (m k M : ℕ) : Finset (Fin k → Fin m → ℤ) := by
  classical
  exact Finset.univ.image fun v : Fin m → GlobalCode k M => fun i j => evalGlobal (v j) i

theorem cellWord_mem_coarseWords {m k M : ℕ} (hk : 2 ≤ k) (hM : 2 ≤ M) (a d : Fin m → ℝ) :
    cellWord k M a d ∈ coarseWords m k M := by
  classical
  choose v hv using fun j => global_param hk hM (a j) (d j)
  exact Finset.mem_image.mpr ⟨v, Finset.mem_univ _, funext fun i => funext fun j => hv j i⟩

private theorem evalGlobal_real {k M : ℕ} (v : GlobalCode k M) (i : Fin k) :
    evalGlobal v i = ⌊(v.2.1.val : ℝ)/v.1.val + (i.val : ℝ)*((v.2.2.val : ℝ)/v.1.val)⌋ % (M : ℤ) := by
  rw [← mul_div_assoc, ← add_div, ← Nat.cast_mul, ← Nat.cast_add, Int.floor_div_natCast, Int.floor_natCast]
  simp only [evalGlobal, Nat.cast_add, Nat.cast_mul]

theorem mem_coarseWords_iff {m k M : ℕ} (hk : 2 ≤ k) (hM : 2 ≤ M) {w : Fin k → Fin m → ℤ} :
    w ∈ coarseWords m k M ↔ ∃ a d : Fin m → ℝ, w = cellWord k M a d := by
  classical
  constructor
  · intro hw
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hw
    exact ⟨fun j => ((v j).2.1.val : ℝ)/(v j).1.val,
      fun j => ((v j).2.2.val : ℝ)/(v j).1.val,
      funext fun i => funext fun j => evalGlobal_real (v j) i⟩
  · rintro ⟨a,d,rfl⟩; exact cellWord_mem_coarseWords hk hM a d

/-- Global cardinality bound: only two powers of the side count per coordinate. -/
theorem card_coarseWords (m k M : ℕ) : (coarseWords m k M).card ≤ (8*k^3*M^2)^m := by
  classical
  calc
    _ ≤ (Finset.univ : Finset (Fin m → GlobalCode k M)).card := Finset.card_image_le
    _ = _ := by simp only [Finset.card_univ, Fintype.card_fun, GlobalCode, Fintype.card_prod,
                  Fintype.card_fin]; congr 1; ring

/-- The exact subfamily of schedules through a given cell having *any* repeat.
The repeated cell need not be the prescribed cell. -/
noncomputable def anchoredRepeatedWords {m : ℕ} (k M : ℕ) (c : Fin m → ℤ) :
    Finset (Fin k → Fin m → ℤ) := by
  classical
  exact (coarseWords m k M).filter fun w => (∃ t, w t = c) ∧ ¬ Function.Injective w

theorem mem_anchoredRepeatedWords {m k M : ℕ} {c : Fin m → ℤ} {w : Fin k → Fin m → ℤ} :
    w ∈ anchoredRepeatedWords k M c ↔
      w ∈ coarseWords m k M ∧ (∃ t, w t = c) ∧ ¬ Function.Injective w := by
  classical
  exact Finset.mem_filter

private abbrev AnchoredCode (m k : ℕ) := Fin k × Fin k × (Fin m → LocalCode k)

private noncomputable def localCover {m : ℕ} (k M : ℕ) (c : Fin m → ℤ) : Finset (Fin k → Fin m → ℤ) := by
  classical
  exact Finset.univ.image fun v : AnchoredCode m k => fun i j => evalLocal M (c j) v.1 v.2.1 (v.2.2 j) i

private theorem anchored_subset {m k M : ℕ} (hk : 2 ≤ k) (hM : 2 ≤ M) (c : Fin m → ℤ) :
    anchoredRepeatedWords k M c ⊆ localCover k M c := by
  classical
  intro w hw
  obtain ⟨hglobal, ⟨t, ht⟩, hr⟩ := mem_anchoredRepeatedWords.mp hw
  obtain ⟨a,d,rfl⟩ := (mem_coarseWords_iff hk hM).mp hglobal
  have hordered : ∃ x y, x < y ∧ cellWord k M a d x = cellWord k M a d y := by
    obtain ⟨x,y,heq,hne⟩ := Function.not_injective_iff.mp hr
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨x,y,h,heq⟩
    · exact ⟨y,x,h,heq.symm⟩
  obtain ⟨x,y,hxy,heq⟩ := hordered
  let h : Fin k := ⟨y.val - x.val, by have := y.isLt; omega⟩
  have hh : (h.val : ℤ) = (y.val : ℤ) - x.val := by
    dsimp only [h]; have : x.val < y.val := hxy; omega
  choose v hv using fun j : Fin m => local_param hk hM (a j) (d j) t x y h hxy hh (congrFun heq j)
  refine Finset.mem_image.mpr ⟨(t,h,v), Finset.mem_univ _, ?_⟩
  funext i j
  change evalLocal M (c j) t h (v j) i = cellWord k M a d i j
  rw [← ht]; exact hv j i

/-- Anchored repeat bound, uniform in both the side count `M` and the prescribed cell `c`. -/
theorem card_anchoredRepeatedWords {m k M : ℕ} (hk : 2 ≤ k) (hM : 2 ≤ M) (c : Fin m → ℤ) :
    (anchoredRepeatedWords k M c).card ≤ k^2 * (16*k^4)^m := by
  classical
  calc
    _ ≤ (localCover k M c).card := Finset.card_le_card (anchored_subset hk hM c)
    _ ≤ (Finset.univ : Finset (AnchoredCode m k)).card := Finset.card_image_le
    _ = _ := by
      simp only [Finset.card_univ, AnchoredCode, Fintype.card_prod, Fintype.card_fun,
        LocalCode, Fintype.card_fin]
      ring

end E138
