import Submission.Spec

/-!
# A covering criterion for the real similarity problem

Includes the case of subexponential relative spacing and, for arbitrary infinite
sets, avoidance outside a null set of dilation factors.
-/

open Set MeasureTheory
open scoped ENNReal NNReal

namespace Erdos120

/-- It suffices to hit the copies lying inside the unit interval, restricted to
any bounded range of absolute scale factors that is bounded away from zero. -/
theorem of_bounded_holes {A : Set ℝ}
    (h : ∀ R : ℕ, 1 ≤ R → ∀ ε : ℝ, 0 < ε → ∃ G : Set ℝ,
      MeasurableSet G ∧ volume G ≤ ENNReal.ofReal ε ∧
      ∀ a b : ℝ, |a| ≤ R → 1 ≤ |a| * R →
      (∀ x ∈ A, a * x + b ∈ Icc (0 : ℝ) 1) → ∃ x ∈ A, a * x + b ∈ G) :
    Erdos120For A := by
  obtain ⟨δ, hδ, hsum⟩ := ENNReal.exists_pos_sum_of_countable (one_ne_zero : (1 : ℝ≥0∞) ≠ 0) ℕ
  choose G hGm hGv hGh using fun n : ℕ =>
    h (n+1) (Nat.succ_pos n) (δ n) (by exact_mod_cast hδ n)
  let E := Icc (0 : ℝ) 1 \ ⋃ n, G n
  have hu : volume (⋃ n, G n) < 1 := by
    refine (measure_iUnion_le G).trans_lt (lt_of_le_of_lt (ENNReal.tsum_le_tsum ?_) hsum)
    intro i
    simpa using hGv i
  refine ⟨E, measurableSet_Icc.diff (MeasurableSet.iUnion hGm), ?_, ?_⟩
  · by_contra! hn
    have hcov : Icc (0 : ℝ) 1 ⊆ E ∪ ⋃ n, G n := by
      intro x hx
      by_cases hg : x ∈ ⋃ n, G n
      · exact Or.inr hg
      · exact Or.inl ⟨hx, hg⟩
    have hc := (measure_mono (μ := volume) hcov).trans (measure_union_le _ _)
    rw [nonpos_iff_eq_zero.mp hn, zero_add, Real.volume_Icc] at hc
    exact hu.not_ge (by simpa using hc)
  · intro a b ha hsub
    have hp : 0 < |a| := abs_pos.mpr ha
    obtain ⟨n, hn⟩ := exists_nat_gt (max |a| (1 / |a|))
    have ht (x : ℝ) (hx : x ∈ A) : a * x + b ∈ E := hsub ⟨x, hx, rfl⟩
    have hl : |a| ≤ (↑(n+1 : ℕ) : ℝ) := by push_cast; linarith [le_max_left |a| (1/|a|)]
    have hr : 1 ≤ |a| * (↑(n+1 : ℕ) : ℝ) := by
      rw [mul_comm, ← div_le_iff₀ hp]
      push_cast
      linarith [le_max_right |a| (1/|a|)]
    obtain ⟨x, hx, hhit⟩ := hGh n a b hl hr (fun y hy => (ht y hy).1)
    exact (ht x hx).2 (mem_iUnion.mpr ⟨n, hhit⟩)

/-- For an unbounded set the unit interval suffices. -/
theorem of_unbounded_abs {A : Set ℝ} (h : ∀ r : ℝ, ∃ x ∈ A, r < |x|) :
    Erdos120For A := by
  refine ⟨Icc 0 1, measurableSet_Icc, by simp [Real.volume_Icc], ?_⟩
  intro a b ha hsub
  obtain ⟨x, hx, hbig⟩ := h ((1 + |b|) / |a|)
  have hy : a * x + b ∈ Icc (0 : ℝ) 1 := hsub ⟨x, hx, rfl⟩
  have hl := (div_lt_iff₀ (abs_pos.mpr ha)).mp hbig
  have hh := abs_sub (a * x + b) b
  rw [add_sub_cancel_right, abs_mul, abs_of_nonneg hy.1] at hh
  linarith [hy.2]

namespace TraceCover

private theorem count_bad {N m k : ℕ} (f : Fin k ↪ Fin N) (c : Fin m) :
    Fintype.card {g : Fin N → Fin m // ∀ i, g (f i) ≠ c} ≤
      (m-1)^k * m^(N-k) := by
  classical
  let s : Set (Fin N) := range f
  have hs : Fintype.card s = k := by
    simpa [s] using Fintype.card_congr (Equiv.ofInjective f f.injective).symm
  let φ : {g : Fin N → Fin m // ∀ i, g (f i) ≠ c} →
      (Fin k → {x : Fin m // ¬ x = c}) × ({x : Fin N // ¬ x ∈ s} → Fin m) :=
    fun g => (fun i => ⟨g.val (f i), g.property i⟩, fun x => g.val x.val)
  have hp : Function.Injective φ := by
    intro g h he
    apply Subtype.ext
    funext x
    by_cases hx : x ∈ s
    · obtain ⟨i, rfl⟩ := hx
      exact congrArg Subtype.val (congrFun (congrArg Prod.fst he) i)
    · exact congrFun (congrArg Prod.snd he) ⟨x, hx⟩
  have he : Fintype.card {x : Fin m // x = c} = 1 := by simp
  have h1 := Fintype.card_subtype_compl (fun x : Fin m => x = c)
  have h2 := Fintype.card_subtype_compl (fun x => x ∈ s)
  have hbound := Fintype.card_le_of_injective _ hp
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, h1, h2, he, hs] at hbound
  simpa using hbound

/-- An elementary union bound: color the N bins so each of the given k-point
traces meets every color, then return a smallest color class. -/
theorem small_hitting_set {N k m : ℕ} [NeZero m] {ι : Type} [Fintype ι]
    (f : ι → Fin k ↪ Fin N)
    (size : Fintype.card ι * m * (m-1)^k < m^k) :
    ∃ s : Finset (Fin N), (s.card : ℝ) ≤ (N : ℝ) / m ∧ ∀ j : ι, ∃ i : Fin k, f j i ∈ s := by
  classical
  let bad (x : ι × Fin m) := {g : Fin N → Fin m // ∀ i, g (f x.1 i) ≠ x.2}
  let φ : (Σ x, bad x) → (Fin N → Fin m) := fun p => p.2.val
  have hn : ¬ Function.Surjective φ := by
    by_cases hi : Nonempty ι
    · have hk : k ≤ N := by simpa using Fintype.card_le_of_injective _ (f hi.some).injective
      have hc : Fintype.card (Σ x, bad x) < Fintype.card (Fin N → Fin m) := by
        rw [Fintype.card_sigma, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
        calc
          _ ≤ ∑ _x : ι × Fin m, (m-1)^k * m^(N-k) := by
            exact Finset.sum_le_sum (fun x _ => count_bad (f x.1) x.2)
          _ = Fintype.card ι * m * (m-1)^k * m^(N-k) := by
            simp [Fintype.card_prod, mul_assoc]
          _ < m^k * m^(N-k) := Nat.mul_lt_mul_of_pos_right size (pow_pos (NeZero.pos m) _)
          _ = _ := by rw [← pow_add, Nat.add_sub_of_le hk]
      exact fun h => hc.not_ge (Fintype.card_le_of_surjective φ h)
    · intro h
      obtain ⟨x, _⟩ := h (fun _ => (0 : Fin m))
      exact hi ⟨x.1.1⟩
  unfold Function.Surjective at hn
  push Not at hn
  obtain ⟨g, hg⟩ := hn
  have hm : 0 < (m : ℝ) := by exact_mod_cast NeZero.pos m
  obtain ⟨c, _, hc⟩ := Finset.exists_card_fiber_le_of_card_le_nsmul
    (s := (Finset.univ : Finset (Fin N))) (t := (Finset.univ : Finset (Fin m)))
    (f := g) (b := (N : ℝ) / m) Finset.univ_nonempty (by
      simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [mul_div_cancel₀ _ hm.ne'])
  refine ⟨_, hc, fun j => ?_⟩
  by_contra! h
  have hb : ∀ i, g (f j i) ≠ c := by simpa using h
  exact hg ⟨(j,c),g,hb⟩ rfl

private noncomputable def bin {M : ℕ} (x : ℝ) (hx : x ∈ Icc 0 (M : ℝ)) : Fin (M+1) :=
  ⟨⌊x⌋₊, (Nat.floor_lt hx.1).mpr (by push_cast; linarith [hx.2])⟩

private theorem bin_close {M : ℕ} {x y : ℝ} {hx : x ∈ Icc 0 (M : ℝ)}
    {hy : y ∈ Icc 0 (M : ℝ)} (e : bin x hx = bin y hy) : |x-y| < 1 := by
  have h : (⌊x⌋₊ : ℝ) = (⌊y⌋₊ : ℝ) := by exact_mod_cast (show ⌊x⌋₊ = ⌊y⌋₊ from congrArg Fin.val e)
  rw [abs_lt]
  constructor <;> linarith [Nat.floor_le hx.1, Nat.floor_le hy.1,
    Nat.lt_floor_add_one x, Nat.lt_floor_add_one y]

private theorem discrete_net {k N R m : ℕ} [NeZero m] (hR : 1 ≤ R) (hN : 1 ≤ N)
    (y : Fin k → ℝ) (hy : ∀ i, |y i| ≤ 1)
    (hsep : ∀ i j, i ≠ j → (R : ℝ) ≤ |y i - y j| * N)
    (hsz : ((2*R+1)*N+1)^2 * m * (m-1)^k < m^k) :
    ∃ s : Finset (Fin ((2*R+1)*N+1)), (s.card : ℝ) ≤ (↑((2*R+1)*N+1 : ℕ) : ℝ) / m ∧
      ∀ a c : ℝ, |a| ≤ R → 1 ≤ |a| * R → c ∈ Icc (0 : ℝ) 1 →
        ∃ i : Fin k, ∃ j ∈ s, |(a * y i + c + R) * N - j.val| ≤ 3 := by
  classical
  let M := (2*R+1)*N
  have hR' : 1 ≤ (R : ℝ) := by exact_mod_cast hR
  have hN' : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  let P := {p : ℝ × ℝ // |p.1| ≤ R ∧ 1 ≤ |p.1| * R ∧ p.2 ∈ Icc (0 : ℝ) 1}
  have hb (z : ℝ) (hz : z ∈ Icc 0 (2*(R:ℝ)+1)) : z*N ∈ Icc 0 (M : ℝ) := by
    dsimp [M]
    push_cast
    exact ⟨mul_nonneg hz.1 (by positivity), mul_le_mul_of_nonneg_right hz.2 (by positivity)⟩
  have ha (p : P) : p.val.1 + R ∈ Icc 0 (2*(R:ℝ)+1) := by
    have hp := abs_le.mp p.property.1
    constructor <;> linarith
  have hc (p : P) : p.val.2 ∈ Icc 0 (2*(R:ℝ)+1) :=
    ⟨p.property.2.2.1, by linarith [p.property.2.2.2]⟩
  let key (p : P) : Fin (M+1) × Fin (M+1) :=
    (bin _ (hb _ (ha p)), bin _ (hb _ (hc p)))
  let z (p : P) (i : Fin k) := (p.val.1 * y i + p.val.2 + R) * N
  have hz (p : P) (i : Fin k) : z p i ∈ Icc 0 (M : ℝ) := by
    apply hb
    have hp : |p.val.1 * y i| ≤ R := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hy i)).trans p.property.1
    have hp' := abs_le.mp hp
    constructor <;> linarith [p.property.2.2.1, p.property.2.2.2]
  let trace (p : P) : Fin k ↪ Fin (M+1) :=
    ⟨fun i => bin _ (hz p i), by
      intro i j he
      by_contra hij
      have hlt : |z p i - z p j| < 1 := bin_close he
      rw [show z p i - z p j = p.val.1 * ((y i-y j) * N) from by dsimp [z]; ring,
        abs_mul, abs_mul, abs_of_nonneg (show (0:ℝ) ≤ (N:ℝ) by positivity)] at hlt
      exact hlt.not_ge (p.property.2.1.trans
        (mul_le_mul_of_nonneg_left (hsep i j hij) (abs_nonneg _)))⟩
  choose rep hr using (fun q : range key => q.property)
  have hh : Fintype.card (range key) ≤ (M+1)^2 := by
    simpa only [sq, Fintype.card_prod, Fintype.card_fin] using Fintype.card_le_of_injective
      (Subtype.val : range key → _) Subtype.val_injective
  obtain ⟨s, hs, hit⟩ := small_hitting_set (m := m) (fun q => trace (rep q))
    (lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right m hh)) hsz)
  refine ⟨s, hs, ?_⟩
  intro a c hac hlo hcc
  let p : P := ⟨(a,c), hac,hlo,hcc⟩
  let q : range key := ⟨key p, p, rfl⟩
  obtain ⟨i, hi⟩ := hit q
  let r := rep q
  have he : key r = key p := hr q
  have he₁ : |(r.val.1 + R) * N - (a + R) * N| < 1 := bin_close (hx := hb _ (ha r)) (hy := hb _ (ha p)) (congrArg Prod.fst he)
  have he₂ : |r.val.2 * N - c * N| < 1 := bin_close (hx := hb _ (hc r)) (hy := hb _ (hc p)) (congrArg Prod.snd he)
  have he₃ : |((r.val.1 + R) * N - (a + R) * N) * y i| < 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hy i)).trans_lt he₁
  refine ⟨i, trace r i, hi, ?_⟩
  change |(a * y i + c + R) * N - (⌊z r i⌋₊ : ℝ)| ≤ 3
  have h1 := Nat.floor_le (hz r i).1
  have h2 := Nat.lt_floor_add_one (z r i)
  dsimp [z] at h1 h2 ⊢
  rw [abs_le]
  constructor <;> linarith only [abs_lt.mp he₂, abs_lt.mp he₃, h1, h2]

private theorem tile {N R m : ℕ} [NeZero m] (hN : 1 ≤ N)
    (s : Finset (Fin ((2*R+1)*N+1)))
    (hs : (s.card : ℝ) ≤ (↑((2*R+1)*N+1 : ℕ) : ℝ) / m)
    {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1) :
    ∃ G : Set ℝ, MeasurableSet G ∧ volume G ≤ ENNReal.ofReal (12*(2*(R:ℝ)+2)/m) ∧
      ∀ l : ℕ, l ≤ ⌊1/d⌋₊ → ∀ j ∈ s, ∀ u : ℝ, |(u+R)*N-j.val| ≤ 3 → d*(l+u) ∈ G := by
  let L := Finset.range (⌊1/d⌋₊+1)
  let center (l : ℕ) (j : Fin ((2*R+1)*N+1)) := d*((l:ℝ) + (j.val:ℝ)/N - R)
  let cell (l : ℕ) j := Icc (center l j - 3*d/N) (center l j + 3*d/N)
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hn : (0:ℝ) < N := by linarith
  have hm : (0:ℝ) < m := by exact_mod_cast NeZero.pos m
  refine ⟨⋃ l ∈ L, ⋃ j ∈ s, cell l j, ?_, ?_, ?_⟩
  · exact L.measurableSet_biUnion (fun l _ => s.measurableSet_biUnion
      (fun _ _ => measurableSet_Icc))
  · have hvol (l : ℕ) (j : Fin ((2*R+1)*N+1)) :
        volume (cell l j) = ENNReal.ofReal (6*d/N) := by
      dsimp only [cell]
      rw [Real.volume_Icc]
      congr 1
      ring
    have hL : (L.card : ℝ) * d ≤ 2 := by
      simp only [L, Finset.card_range, Nat.cast_add, Nat.cast_one]
      have hf := (le_div_iff₀ hd).mp (Nat.floor_le (show (0:ℝ) ≤ 1/d by positivity))
      linarith
    have hs' : (s.card : ℝ) ≤ (2*(R:ℝ)+2)*N/m := by
      apply hs.trans
      apply div_le_div_of_nonneg_right _ hm.le
      push_cast
      linarith
    calc
      _ ≤ ∑ l ∈ L, volume (⋃ j ∈ s, cell l j) := measure_biUnion_finset_le _ _
      _ ≤ ∑ l ∈ L, ∑ j ∈ s, volume (cell l j) :=
        Finset.sum_le_sum (fun _ _ => measure_biUnion_finset_le _ _)
      _ = ENNReal.ofReal ((L.card:ℝ)*(s.card:ℝ)*(6*d/N)) := by
        simp only [hvol, Finset.sum_const, nsmul_eq_mul]
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
        simp [mul_assoc]
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        calc
          _ = (L.card * d : ℝ) * s.card * (6/N) := by ring
          _ ≤ 2 * ((2*(R:ℝ)+2)*N/m) * (6/N) := by gcongr
          _ = _ := by field_simp; ring
  · intro l hl j hj u hu
    refine mem_iUnion₂.mpr ⟨l, Finset.mem_range.mpr (Nat.lt_succ_of_le hl),
      mem_iUnion₂.mpr ⟨j,hj,?_⟩⟩
    have h' := abs_le.mp hu
    change d * (l+u) ∈ Icc (d*((l:ℝ) + (j.val:ℝ)/N - R) - 3*d/N)
      (d*((l:ℝ) + (j.val:ℝ)/N - R) + 3*d/N)
    constructor <;> field_simp <;> nlinarith [mul_le_mul_of_nonneg_left h'.1 hd.le,
      mul_le_mul_of_nonneg_left h'.2 hd.le]

end TraceCover

/-- The points are normalized by a common scale `d` and origin `t`. For each
scale bound `R` and number of colors `m` we need a finite subset sufficiently
large compared to the logarithm of the inverse separation. -/
theorem of_separated_patterns {A : Set ℝ}
    (h : ∀ R m : ℕ, 1 ≤ R → 1 ≤ m → ∃ (k N : ℕ) (t d : ℝ) (y : Fin k → ℝ),
      1 ≤ N ∧ t ∈ A ∧ 0 < d ∧ d ≤ 1 ∧ (∀ i, t + d * y i ∈ A) ∧ (∀ i, |y i| ≤ 1) ∧
      (∀ i j, i ≠ j → (R : ℝ) ≤ |y i - y j| * N) ∧
      ((2*R+1)*N+1)^2 * m * (m-1)^k < m^k) : Erdos120For A := by
  apply of_bounded_holes
  intro R hR ε hε
  obtain ⟨m,hm⟩ := exists_nat_gt (12*(2*(R:ℝ)+2)/ε)
  have hm' : 0 < (m:ℝ) := lt_trans (by positivity) hm
  have hm₀ : 0 < m := by exact_mod_cast hm'
  have : NeZero m := ⟨hm₀.ne'⟩
  obtain ⟨k,N,t,d,y,hN,ht,hd,hd',hA,hy,hsep,hsz⟩ := h R m hR hm₀
  obtain ⟨s,hs,hit⟩ := TraceCover.discrete_net hR hN y hy hsep hsz
  obtain ⟨G,hG,hμ,hcov⟩ := TraceCover.tile hN s hs hd hd'
  have hε' : 12*(2*(R:ℝ)+2)/m ≤ ε := by
    rw [div_le_iff₀ hm', mul_comm ε]
    exact ((div_lt_iff₀ hε).mp hm).le
  refine ⟨G,hG,hμ.trans (ENNReal.ofReal_le_ofReal hε'),?_⟩
  intro a b ha ha' hab
  have h0 := hab t ht
  let l := ⌊(a*t+b)/d⌋₊
  let c := (a*t+b)/d-l
  have hl : l ≤ ⌊1/d⌋₊ := Nat.floor_mono (div_le_div_of_nonneg_right h0.2 hd.le)
  have hc : c ∈ Icc (0:ℝ) 1 := by
    dsimp [c,l]
    exact ⟨sub_nonneg.mpr (Nat.floor_le (div_nonneg h0.1 hd.le)),
      by linarith [Nat.lt_floor_add_one ((a*t+b)/d)]⟩
  obtain ⟨i,j,hj,hu⟩ := hit a c ha ha' hc
  refine ⟨_, hA i, ?_⟩
  rw [show a*(t+d*y i)+b = d*(l+(a*y i+c)) by dsimp [c]; field_simp; ring]
  exact hcov l hl j hj _ hu

/-- Subexponential inverse spacing of finite configurations, with no fixed
lower bound on their diameters, suffices for non-universality. -/
theorem of_subexponential_spacing {A : Set ℝ}
    (h : ∀ r C : ℝ, 1 < r → 0 < C → ∃ (k L : ℕ) (t d : ℝ) (x : Fin k → ℝ),
      1 ≤ L ∧ t ∈ A ∧ 0 < d ∧ d ≤ 1 ∧ (∀ i, x i ∈ A) ∧ (∀ i, |x i - t| ≤ d) ∧
      (∀ i j, i ≠ j → d ≤ |x i - x j| * L) ∧ C * (L:ℝ)^2 < r^k) : Erdos120For A := by
  apply of_separated_patterns
  intro R m hR hm
  have hr : (0:ℝ) < R := by exact_mod_cast Nat.lt_of_succ_le hR
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  let r : ℝ := (m+1:ℝ)/m
  let C : ℝ := ((2*R+1)*R+1:ℝ)^2 * m
  have hr' : 1 < r := by
    dsimp [r]
    rw [lt_div_iff₀ (by linarith : (0:ℝ) < m)]
    linarith
  obtain ⟨k,L,t,d,x,hL,ht,hd,hd',hx,hxt,hsep,hsz⟩ := h r C hr' (by dsimp [C]; positivity)
  refine ⟨k,R*L,t,d,fun i => (x i-t)/d, Nat.mul_pos hR hL,
    ht,hd,hd',?_,?_,?_,?_⟩
  · intro i
    rw [mul_div_cancel₀ _ hd.ne', add_sub_cancel]
    exact hx i
  · intro i
    rw [abs_div, abs_of_pos hd, div_le_iff₀ hd, one_mul]
    exact hxt i
  · intro i j hij
    rw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos hd]
    push_cast
    field_simp
    nlinarith [hsep i j hij]
  · have hmpos : (0:ℝ) < m := by linarith
    have hL' : (1:ℝ) ≤ L := by exact_mod_cast hL
    have hsc : r * (m-1:ℝ) ≤ m := by
      dsimp [r]
      rw [div_mul_eq_mul_div, div_le_iff₀ hmpos]
      nlinarith
    have hM : (↑((2*R+1)*(R*L)+1 : ℕ) : ℝ) ≤ ((2*R+1)*R+1:ℝ)*L := by
      push_cast
      linarith
    have hsmall : (↑((2*R+1)*(R*L)+1 : ℕ) : ℝ)^2 * m < r^k := by
      apply lt_of_le_of_lt _ hsz
      dsimp only [C]
      rw [mul_right_comm, ← mul_pow]
      gcongr
    have hc : (↑((2*R+1)*(R*L)+1 : ℕ) : ℝ)^2 * m * (m-1:ℝ)^k < (m:ℝ)^k := by
      rcases hm'.eq_or_lt with he|hlt
      · by_cases hk : k = 0
        · simpa [hk] using hsmall
        · rw [← he, sub_self, zero_pow hk, mul_zero, one_pow]; norm_num
      · apply lt_of_lt_of_le (mul_lt_mul_of_pos_right hsmall
          (pow_pos (sub_pos.mpr hlt) k))
        rw [← mul_pow]
        exact pow_le_pow_left₀ (mul_nonneg (by linarith) (by linarith)) hsc _
    rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub hm] at hc
    exact_mod_cast hc

end Erdos120

/-
# Frequency selection for exceptional dilations

For a fixed finite measure on the dilation parameter, a single comb with
arbitrarily small relative width blocks all translations of a prescribed
infinite pattern, except at dilations of arbitrarily small measure in any
fixed compact range away from zero. The frequency selection below uses a
finite net and induction, not Fourier analysis.
-/
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal
namespace Erdos120.Frequencies

private def scales (R : ℝ) : Set ℝ := {a | |a| ≤ R ∧ 1 ≤ |a| * R}

private theorem scales_measurable (R : ℝ) : MeasurableSet (scales R) :=
  (measurableSet_le measurable_abs measurable_const).inter
    (measurableSet_le measurable_const (measurable_abs.mul_const R))

private def Hit (A : Set ℝ) (c δ a u θ : ℝ) :=
  ∃ x ∈ A, ∃ z : ℤ, |u * ((x-c)*a) - θ - z| < δ

private theorem mesh {R δ : ℝ} (hr : 1 ≤ R) (hd : 0 < δ) :
    ∃ (M : ℕ) (t : Fin (M+1) → ℝ), (∀ i, |t i| ≤ R) ∧
      ∀ a ∈ scales R, ∀ y ∈ Icc (0:ℝ) 1, ∃ i, |t i*a-y| < δ := by
  obtain ⟨M, hM⟩ := exists_nat_gt (2*R*R/δ)
  have hr' : 0 < R := by linarith
  have hp : 0 < (M:ℝ) := lt_trans (by positivity) hM
  let t (i : Fin (M+1)) := (i.val:ℝ)* (2*R) / M - R
  refine ⟨M,t,?_,?_⟩
  · intro i
    have hi : (i.val:ℝ) ≤ M := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    dsimp [t]
    rw [abs_le]
    constructor <;> field_simp <;> nlinarith [Nat.cast_nonneg (α:=ℝ) i.val]
  · intro a ha y hy
    have hap : 0 < |a| := lt_of_not_ge (fun h => by
      have := mul_nonpos_of_nonpos_of_nonneg h hr'.le
      linarith [ha.2])
    have hya : |y/a| ≤ R := by
      rw [abs_div, abs_of_nonneg hy.1, div_le_iff₀ hap]
      nlinarith [hy.2, ha.2]
    let z := (y/a+R)*M/(2*R)
    have hz : 0 ≤ z := by
      exact div_nonneg (mul_nonneg (by linarith [abs_le.mp hya]) hp.le) (by positivity)
    have hz' : z ≤ M := by
      unfold z
      rw [div_le_iff₀ (by positivity : (0:ℝ)<2*R)]
      nlinarith [abs_le.mp hya]
    let i : Fin (M+1) := ⟨⌊z⌋₊,Nat.lt_succ_of_le (Nat.floor_le_of_le hz')⟩
    refine ⟨i,?_⟩
    have he : t i * a - y = ((⌊z⌋₊:ℝ)-z) * (2*R/M) * a := by
      have ha0 := abs_pos.mp hap
      simp only [t,i]
      unfold z
      field_simp
      ring
    have hz'' : |(⌊z⌋₊:ℝ)-z| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [Nat.floor_le hz, Nat.lt_floor_add_one z]
    rw [he, abs_mul, abs_mul, abs_of_pos (show 0 < 2*R/M by positivity)]
    calc
      _ ≤ 1 * (2*R/M) * R := by gcongr; exact ha.1
      _ < _ := by
        have hh := (div_lt_iff₀ hd).mp hM
        field_simp
        nlinarith

variable {A : Set ℝ} {c R δ : ℝ} (μ : Measure ℝ) [IsFiniteMeasure μ]

private theorem one_phase (hc : AccPt c (𝓟 A)) (hR : 1 ≤ R) (hδ : 0 < δ)
    (θ ε : ℝ) (hε : 0 < ε) (L : ℝ) (hL : 0 ≤ L) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u : ℝ, ∃ (v : ℝ) (T : Set ℝ), |v-u| ≤ K ∧ μ.real T ≤ ε ∧
      ∀ a ∈ scales R, a ∉ T → ∀ w : ℝ, |w-v| ≤ L → Hit A c δ a w θ := by
  obtain ⟨M,t,ht,hmesh⟩ := mesh hR (half_pos hδ)
  let q := (M:ℝ)+1
  let r := 1 - 1/q
  have hq : 1 ≤ q := by dsimp [q]; simp
  have hq' : 0 < q := by linarith
  have hr : 0 ≤ r := sub_nonneg.mpr (by rw [div_le_iff₀ hq']; linarith)
  have hr' : r < 1 := sub_lt_self _ (by positivity)
  have hR' : 0 < R := by linarith
  have hn (n : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (u : ℝ) (S : Set ℝ), S ⊆ scales R →
      MeasurableSet S → ∃ (v : ℝ) (T : Set ℝ), |v-u| ≤ K ∧ μ.real T ≤ r^n * μ.real S ∧
        ∀ a ∈ S, a ∉ T → ∀ w : ℝ, |w-v| ≤ L → Hit A c δ a w θ := by
    induction n with
    | zero =>
      refine ⟨0,le_rfl,fun u S _ _ => ⟨u,S,by simp,by simp,?_⟩⟩
      exact fun _ ha ha' => (ha' ha).elim
    | succ n ih =>
      obtain ⟨K,hK,ih⟩ := ih
      have hrad : 0 < δ/2/((L+K+1)*R) := by positivity
      obtain ⟨x,⟨hx,hxA⟩,hx'⟩ := ((accPt_iff_frequently.mp hc).and_eventually
        (Metric.ball_mem_nhds c hrad)).exists
      have hxc : 0 < |x-c| := abs_pos.mpr (sub_ne_zero.mpr hx)
      rw [Real.dist_eq, lt_div_iff₀ (by positivity : 0 < (L+K+1)*R)] at hx'
      refine ⟨K+R/|x-c|, by positivity, ?_⟩
      intro u S hS hSm
      let v (i : Fin (M+1)) := u + t i/(x-c)
      let P (i : Fin (M+1)) := S ∩ ⋃ z : ℤ, {a : ℝ | |v i * ((x-c)*a) - θ - z| < δ/2}
      have hPm (i) : MeasurableSet (P i) := by
        apply hSm.inter
        apply MeasurableSet.iUnion
        intro z
        exact (isOpen_lt (by fun_prop) continuous_const).measurableSet
      have hcov : S ⊆ ⋃ i, P i := by
        intro a ha
        let y := θ-u*((x-c)*a)
        obtain ⟨i,hi⟩ := hmesh a (hS ha) (Int.fract y)
          ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
        refine mem_iUnion.mpr ⟨i,ha,mem_iUnion.mpr ⟨-⌊y⌋,?_⟩⟩
        change |v i * ((x-c)*a) - θ - ((↑(-⌊y⌋ : ℤ)):ℝ)| < _
        convert hi using 2
        dsimp [v]
        rw [Int.cast_neg]
        have h1 := Int.fract_add_floor y
        have h2 := div_mul_cancel₀ (t i) (sub_ne_zero.mpr hx)
        change _ = t i * a - Int.fract y
        unfold y at *
        linear_combination a*h2 + h1
      have hmean : ∑ _i : Fin (M+1), μ.real S/q ≤ ∑ i, μ.real (P i) := by
        apply le_trans _ ((measureReal_mono (μ := μ) hcov).trans
          (measureReal_iUnion_fintype_le P))
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_add, Nat.cast_one]
        change q * _ ≤ _
        rw [mul_div_cancel₀ _ hq'.ne']
      obtain ⟨i,_,hi⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hmean
      obtain ⟨v',T,hv,hT,hgood⟩ := ih (v i) (S \ P i) (sdiff_subset.trans hS) (hSm.diff (hPm i))
      refine ⟨v',T,?_,?_,?_⟩
      · apply (abs_sub_le _ (v i) _).trans
        apply add_le_add hv
        dsimp only [v]
        rw [add_sub_cancel_left,abs_div]
        exact div_le_div_of_nonneg_right (ht i) hxc.le
      · apply hT.trans
        rw [measureReal_sdiff (show P i ⊆ S from inter_subset_left) (hPm i),pow_succ,mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg hr n)
        dsimp [r]
        rw [sub_mul, one_mul, one_div, ← div_eq_inv_mul]
        exact sub_le_sub_left hi _
      · intro a ha haT w hw
        by_cases hp : a ∈ P i
        · obtain ⟨z,hz⟩ := mem_iUnion.mp hp.2
          refine ⟨x,hxA,z,?_⟩
          have hdiff : |w-v i| ≤ L+K+1 := (abs_sub_le w v' _).trans (by linarith)
          have hsmall : |(w-v i)*((x-c)*a)| < δ/2 := by
            rw [abs_mul,abs_mul]
            apply lt_of_le_of_lt (mul_le_mul hdiff
              (mul_le_mul_of_nonneg_left (hS ha).1 hxc.le) (by positivity) (by positivity))
            linarith
          change |v i * ((x-c)*a) - θ - z| < δ/2 at hz
          rw [abs_lt]
          constructor <;> linarith only [abs_lt.mp hz,abs_lt.mp hsmall]
        · exact hgood a ⟨ha,hp⟩ haT w hw
  have hm : 0 < μ.real (scales R) + 1 := by positivity
  obtain ⟨n,hn'⟩ := exists_pow_lt_of_lt_one (div_pos hε hm) hr'
  obtain ⟨K,hK,h⟩ := hn n
  refine ⟨K,hK,fun u => ?_⟩
  obtain ⟨v,T,hv,hT,hg⟩ := h u (scales R) Subset.rfl (scales_measurable R)
  exact ⟨v,T,hv,hT.trans (by nlinarith [(lt_div_iff₀ hm).mp hn', pow_nonneg hr n]),hg⟩


private theorem phases (hc : AccPt c (𝓟 A)) (hR : 1 ≤ R) (hδ : 0 < δ)
    {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u : ℝ, ∃ (v : ℝ) (T : Set ℝ), |v-u| ≤ K ∧ μ.real T ≤ n*ε ∧
      ∀ a ∈ scales R, a ∉ T → ∀ j : ℕ, j < n → Hit A c δ a v (j*δ) := by
  induction n with
  | zero =>
    exact ⟨0,le_rfl, fun u => ⟨u,∅,by simp,by simp,by simp⟩⟩
  | succ n ih =>
    obtain ⟨K,hK,h⟩ := ih
    obtain ⟨L,hL,h'⟩ := one_phase μ hc hR hδ (n*δ) ε hε K hK
    refine ⟨K+L,add_nonneg hK hL,fun u => ?_⟩
    obtain ⟨w,S,hw,hS,hw'⟩ := h' u
    obtain ⟨v,T,hv,hT,hv'⟩ := h w
    refine ⟨v,T ∪ S,(abs_sub_le _ w _).trans (add_le_add hv hw),?_,?_⟩
    · push_cast
      exact (measureReal_union_le _ _).trans (by linarith)
    · intro a ha hnot j hj
      rcases (Nat.le_of_lt_succ hj).eq_or_lt with rfl|hlt
      · exact hw' a ha (fun hh => hnot (Or.inr hh)) v hv
      · exact hv' a ha (fun hh => hnot (Or.inl hh)) _ hlt

private theorem comb {v : ℝ} (hv : 1 ≤ v) (hδ : 0 < δ) (hδ' : δ ≤ 1/2) :
    ∃ G : Set ℝ, MeasurableSet G ∧ volume G ≤ ENNReal.ofReal (16*δ) ∧
      ∀ y ∈ Icc (0:ℝ) 1, ∀ z : ℤ, |v*y - z| < 2*δ → y ∈ G := by
  have hv' : 0 < v := by linarith
  let s := Finset.range (⌊v⌋₊+3)
  let cell (j : ℕ) := Icc ((j-2*δ)/v) ((j+2*δ)/v)
  refine ⟨⋃ i ∈ s, cell i,s.measurableSet_biUnion (fun _ _ => measurableSet_Icc),?_,?_⟩
  · have hvol (i) : volume (cell i) = ENNReal.ofReal (4*δ/v) := by
      dsimp only [cell]; rw [Real.volume_Icc]; congr 1; ring
    apply (measure_biUnion_finset_le s cell).trans
    simp only [hvol, Finset.sum_const, nsmul_eq_mul]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    simp only [s, Finset.card_range, Nat.cast_add, Nat.cast_ofNat]
    field_simp
    nlinarith [Nat.floor_le hv'.le]
  · intro y hy z hz
    have hzl : (0:ℝ) ≤ z := by
      have : (-1:ℝ) < z := by nlinarith [abs_lt.mp hz,hy.1]
      have : (-1:ℤ) < z := by exact_mod_cast this
      exact_mod_cast (show 0 ≤ z by omega)
    have hz' : (z.toNat:ℝ) = z := by
      exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ z by exact_mod_cast hzl)
    have hzu : z.toNat < ⌊v⌋₊ + 3 := by
      suffices (z.toNat : ℝ) < (⌊v⌋₊:ℝ) + 3 by exact_mod_cast this
      nlinarith [abs_lt.mp hz,hy.2,Nat.lt_floor_add_one v]
    refine mem_iUnion₂.mpr ⟨z.toNat,Finset.mem_range.mpr hzu,?_⟩
    dsimp only [cell,mem_Icc]
    rw [mem_Icc]
    rw [hz',div_le_iff₀ hv',le_div_iff₀ hv']
    constructor <;> linarith [abs_lt.mp hz]

private theorem block (hc : AccPt c (𝓟 A)) (hR : 1 ≤ R) {ε : ℝ} (hε : 0 < ε) :
    ∃ G T : Set ℝ, MeasurableSet G ∧ volume G ≤ ENNReal.ofReal ε ∧ μ T ≤ ENNReal.ofReal ε ∧
      ∀ a ∈ scales R, a ∉ T → ∀ b : ℝ,
        (∀ x ∈ A, a*x+b ∈ Icc (0:ℝ) 1) → ∃ x ∈ A, a*x+b ∈ G := by
  let d := min (ε/16) (1/2)
  have hd : 0 < d := by dsimp [d]; positivity
  obtain ⟨N,hN⟩ := exists_nat_gt (1/d)
  have hp : 0 < (N:ℝ) := lt_trans (by positivity) hN
  obtain ⟨K,hK,h⟩ := phases μ hc hR hd (div_pos hε hp) N
  obtain ⟨v,T,hv,hT,hit⟩ := h (K+1)
  obtain ⟨G,hm,hg,hg'⟩ := comb (show 1 ≤ v by linarith [abs_le.mp hv]) hd (min_le_right _ _)
  refine ⟨G,T,hm,hg.trans (ENNReal.ofReal_le_ofReal ?_),?_,?_⟩
  · dsimp [d]; linarith [min_le_left (ε/16) (1/2:ℝ)]
  · rw [mul_div_cancel₀ _ hp.ne'] at hT
    rw [← ofReal_measureReal (measure_ne_top μ T)]
    exact ENNReal.ofReal_le_ofReal hT
  intro a ha ha' b hb
  let u := -(v*(a*c+b))
  let j := ⌊Int.fract u/d⌋₊
  have hj : j < N := (Nat.floor_lt (div_nonneg (Int.fract_nonneg _) hd.le)).mpr
    ((div_lt_div_of_pos_right (Int.fract_lt_one _) hd).trans hN)
  obtain ⟨x,hx,z,hz⟩ := hit a ha ha' j hj
  refine ⟨x,hx,hg' _ (hb x hx) (z-⌊u⌋) ?_⟩
  rw [Int.cast_sub]
  have hl : j*d ≤ Int.fract u := (le_div_iff₀ hd).mp
    (Nat.floor_le (div_nonneg (Int.fract_nonneg _) hd.le))
  have hu : Int.fract u < ((j:ℝ)+1)*d := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one _)
  have he := Int.fract_add_floor u
  change Int.fract u + (⌊u⌋:ℝ) = -(v*(a*c+b)) at he
  rw [abs_lt]
  constructor <;> linarith only [he,hl,hu,abs_lt.mp hz,hd]

end Erdos120.Frequencies

namespace Erdos120
open Frequencies

/-- The exceptional-dilation argument works inside any prescribed measurable
positive-measure subset of the unit interval, not just in the interval itself. -/
theorem thin_inside {A B : Set ℝ} (hA : A.Infinite) (hBm : MeasurableSet B)
    (hB : 0 < volume B) (hsubB : B ⊆ Icc (0:ℝ) 1)
    (μ : Measure ℝ) [IsFiniteMeasure μ] :
    ∃ E : Set ℝ, E ⊆ B ∧ MeasurableSet E ∧ 0 < volume E ∧ ∀ᵐ a ∂μ,
      ∀ b : ℝ, a ≠ 0 → ¬ (fun x => a*x+b) '' A ⊆ E := by
  by_cases h : ∀ r : ℝ, ∃ x ∈ A, r < |x|
  · refine ⟨B,Subset.rfl,hBm,hB,ae_of_all _ ?_⟩
    intro a b ha hsub
    obtain ⟨x,hx,hbig⟩ := h ((1+|b|)/|a|)
    have hy : a*x+b ∈ Icc (0:ℝ) 1 := hsubB (hsub ⟨x,hx,rfl⟩)
    have hl := (div_lt_iff₀ (abs_pos.mpr ha)).mp hbig
    have hh := abs_sub (a*x+b) b
    rw [add_sub_cancel_right,abs_mul,abs_of_nonneg hy.1] at hh
    linarith [hy.2]
  push Not at h
  obtain ⟨r,hr⟩ := h
  obtain ⟨c,_,hc⟩ := hA.exists_accPt_of_subset_isCompact (isCompact_Icc (a := -r) (b := r))
    (fun x hx => abs_le.mp (hr x hx))
  obtain ⟨δ,hδ,hsum⟩ := ENNReal.exists_pos_sum_of_countable
    hB.ne' ℕ
  choose G T hm hg ht hhit using fun n : ℕ =>
    block μ hc (show 1 ≤ (n:ℝ)+1 by simp) (show 0 < (δ n:ℝ) by exact_mod_cast hδ n)
  have hu : volume (⋃ n,G n) < volume B := by
    refine (measure_iUnion_le G).trans_lt (lt_of_le_of_lt (ENNReal.tsum_le_tsum ?_) hsum)
    intro i; simpa using hg i
  have hs : ∑' n, μ (T n) < volume B := by
    refine lt_of_le_of_lt (ENNReal.tsum_le_tsum ?_) hsum
    intro i; simpa using ht i
  let E := B \ ⋃ n,G n
  refine ⟨E, sdiff_subset, hBm.diff (MeasurableSet.iUnion hm),?_,?_⟩
  · by_contra! hn
    have hcov : B ⊆ E ∪ ⋃ n,G n := by
      intro x hx
      by_cases hg' : x ∈ ⋃ n,G n
      · exact Or.inr hg'
      · exact Or.inl ⟨hx,hg'⟩
    have hh := (measure_mono (μ := volume) hcov).trans (measure_union_le _ _)
    rw [nonpos_iff_eq_zero.mp hn,zero_add] at hh
    exact hu.not_ge (by simpa using hh)
  · filter_upwards [ae_eventually_notMem (hs.trans_le le_top).ne] with a hT
    intro b ha hsub
    obtain ⟨n,hn,hlarge⟩ := (hT.and (tendsto_natCast_atTop_atTop.eventually
      (eventually_gt_atTop (max |a| (1/|a|))))).exists
    have hp : a ∈ scales ((n:ℝ)+1) := by
      constructor
      · linarith [le_max_left |a| (1/|a|)]
      · rw [mul_comm,← div_le_iff₀ (abs_pos.mpr ha)]
        linarith [le_max_right |a| (1/|a|)]
    have hmem (x : ℝ) (hx : x ∈ A) : a*x+b ∈ E := hsub ⟨x,hx,rfl⟩
    obtain ⟨x,hx,hx'⟩ := hhit n a hp hn b (fun x hx => hsubB (hmem x hx).1)
    exact (hmem x hx).2 (mem_iUnion.mpr ⟨n,hx'⟩)

/-- An arbitrary fixed finite Borel measure may be used to measure the
exceptional dilations. All translations are excluded simultaneously for
each non-exceptional dilation. -/
private theorem almost_all_dilations_finite {A : Set ℝ} (hA : A.Infinite)
    (μ : Measure ℝ) [IsFiniteMeasure μ] :
    ∃ E : Set ℝ, MeasurableSet E ∧ 0 < volume E ∧ ∀ᵐ a ∂μ,
      ∀ b : ℝ, a ≠ 0 → ¬ (fun x => a*x+b) '' A ⊆ E := by
  obtain ⟨E,_,hm,hv,hh⟩ := thin_inside hA measurableSet_Icc
    (by simp [Real.volume_Icc]) Subset.rfl μ
  exact ⟨E,hm,hv,hh⟩

end Erdos120

namespace Erdos120
open MeasureTheory.Measure

/-- The exceptional set of scale factors can be made null for any one
prescribed s-finite measure, in particular for Lebesgue measure. -/
theorem almost_all_dilations {A : Set ℝ} (hA : A.Infinite)
    (μ : Measure ℝ) [SFinite μ] :
    ∃ E : Set ℝ, MeasurableSet E ∧ 0 < volume E ∧ ∀ᵐ a ∂μ,
      ∀ b : ℝ, a ≠ 0 → ¬ (fun x => a*x+b) '' A ⊆ E := by
  obtain ⟨ν,hν,hμ,_⟩ := exists_isFiniteMeasure_absolutelyContinuous μ
  obtain ⟨E,hm,hv,ha⟩ := almost_all_dilations_finite hA ν
  exact ⟨E,hm,hv,ae_iff.mpr (hμ (ae_iff.mp ha))⟩

/-- For any countable collection of dilations, a single positive-measure
set avoids the image for every one of those dilations and every translate. -/
theorem countable_dilations {A D : Set ℝ} (hA : A.Infinite) (hD : D.Countable) :
    ∃ E : Set ℝ, MeasurableSet E ∧ 0 < volume E ∧ ∀ a ∈ D,
      ∀ b : ℝ, a ≠ 0 → ¬ (fun x => a*x+b) '' A ⊆ E := by
  have : Countable D := hD.to_subtype
  obtain ⟨E,hm,hv,ha⟩ := almost_all_dilations hA (Measure.sum (fun d : D => dirac d.val))
  refine ⟨E,hm,hv,?_⟩
  intro a h
  have hh := ae_sum_iff.mp ha (⟨a,h⟩ : D)
  rw [ae_dirac_eq] at hh
  exact hh

end Erdos120

namespace Erdos120
open MeasureTheory.Measure

/-- A universal infinite pattern must occur with uncountably many scale
factors inside every positive-measure subset of the unit interval. -/
theorem uncountably_many_scales {A B : Set ℝ} (hA : A.Infinite)
    (hu : ¬ Erdos120For A) (hBm : MeasurableSet B) (hB : 0 < volume B)
    (hs : B ⊆ Icc (0:ℝ) 1) :
    ¬ {a : ℝ | a ≠ 0 ∧ ∃ b : ℝ, (fun x => a*x+b) '' A ⊆ B}.Countable := by
  intro hd
  let D := {a : ℝ | a ≠ 0 ∧ ∃ b : ℝ, (fun x => a*x+b) '' A ⊆ B}
  have : Countable D := hd.to_subtype
  let μ := Measure.sum (fun d : D => dirac d.val)
  obtain ⟨ν,hν,hμ,_⟩ := exists_isFiniteMeasure_absolutelyContinuous μ
  obtain ⟨E,he,hm,hv,hg⟩ := thin_inside hA hBm hB hs ν
  apply hu
  refine ⟨E,hm,hv,?_⟩
  intro a b ha hab
  let d : D := ⟨a,ha,b,hab.trans he⟩
  have hh := ae_sum_iff.mp (ae_iff.mpr (hμ (ae_iff.mp hg))) d
  rw [ae_dirac_eq] at hh
  exact (show ∀ b : ℝ, a ≠ 0 → ¬ (fun x => a*x+b) '' A ⊆ E from hh) b ha hab

end Erdos120

