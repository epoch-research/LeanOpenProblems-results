import Mathlib

/-!
# Polynomial catalogs of scalar torus traces

The membership tests use weak inequalities, so crossings, ties, and points on a
cut are included. The lines and cuts need not be in general position.
-/

namespace SC138

noncomputable section

/-- The number of cuts at or to the left of `x`. -/
def cutTag (S : Finset ℝ) (x : ℝ) : ℕ := (S.filter (· ≤ x)).card

theorem cutTag_mono (S : Finset ℝ) : Monotone (cutTag S) := by
  intro x y h
  exact Finset.card_le_card (fun _ ha => by
    obtain ⟨ha, hax⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨ha, hax.trans h⟩)

theorem cutTag_le_cutTag_iff {S : Finset ℝ} {a x : ℝ} (ha : a ∈ S) :
    cutTag S a ≤ cutTag S x ↔ a ≤ x := by
  refine ⟨fun h => ?_, fun h => cutTag_mono S h⟩
  by_contra! hxa
  have hsub : S.filter (· ≤ x) ⊆ S.filter (· ≤ a) := fun _ hv => by
    obtain ⟨hv, hvx⟩ := Finset.mem_filter.mp hv
    exact Finset.mem_filter.mpr ⟨hv, hvx.trans hxa.le⟩
  have he := Finset.eq_of_subset_of_card_le hsub h
  have ham : a ∈ S.filter (· ≤ a) := Finset.mem_filter.mpr ⟨ha, le_rfl⟩
  rw [← he] at ham
  exact hxa.not_ge (Finset.mem_filter.mp ham).2

/-- The two possible orientations of the crossings with a pivot line are
encoded by ranks of `w` and `-w`. A pivot is a highest line below `u`; if
there is no such line the pattern is identically false. -/
theorem affineLE_catalog {ι : Type*} [Fintype ι] (a b : ι → ℝ) :
    ∃ lib : Finset (ι → Bool), lib.card ≤ (Fintype.card ι + 1)^3 ∧
      ∀ u w : ℝ, (fun i => decide (a i + b i * w ≤ u)) ∈ lib := by
  classical
  let n := Fintype.card ι
  let c (i j : ι) := (a i - a j) / (b j - b i)
  let C (i : ι) (s : ℝ) := Finset.univ.image (fun j => s * c i j)
  let rank (i : ι) (s w : ℝ) : Fin (n+1) :=
    ⟨cutTag (C i s) (s * w), Nat.lt_succ_of_le
      ((Finset.card_filter_le _ _).trans (Finset.card_image_le.trans_eq Finset.card_univ))⟩
  let decode (p : Option ι × Fin (n+1) × Fin (n+1)) (j : ι) : Bool :=
    match p.1 with
    | none => false
    | some i =>
      if b j < b i then decide (cutTag (C i 1) (c i j) ≤ p.2.1.val)
      else if b i < b j then decide (cutTag (C i (-1)) (-c i j) ≤ p.2.2.val)
      else decide (a j ≤ a i)
  refine ⟨Finset.univ.image decode, Finset.card_image_le.trans ?_, ?_⟩
  · simp [n, pow_succ, Nat.mul_assoc]
  intro u w
  let f (j : ι) := a j + b j * w
  let A := Finset.univ.filter (fun j => f j ≤ u)
  by_cases hA : A.Nonempty
  · obtain ⟨i, hi, hmax⟩ := A.exists_max_image f hA
    have hcut (j : ι) : f j ≤ u ↔ f j ≤ f i :=
      ⟨fun hj => hmax j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩),
        fun h => h.trans (Finset.mem_filter.mp hi).2⟩
    refine Finset.mem_image.mpr ⟨(some i, rank i 1 w, rank i (-1) w), Finset.mem_univ _, ?_⟩
    funext j
    have hpos : c i j ∈ C i 1 := by simp [C]
    have hneg : -c i j ∈ C i (-1) := by simp [C]
    by_cases hji : b j < b i
    · simp only [decode, hji, if_true, rank, one_mul, decide_eq_decide,
        cutTag_le_cutTag_iff hpos]
      change c i j ≤ w ↔ f j ≤ u
      rw [hcut, show c i j ≤ w ↔ w * (b j - b i) ≤ a i - a j from
        div_le_iff_of_neg (sub_neg.mpr hji)]
      dsimp [f]; constructor <;> intro h <;> linarith only [h]
    by_cases hij : b i < b j
    · simp only [decode, hji, if_false, hij, if_true, rank, neg_one_mul,
        decide_eq_decide, cutTag_le_cutTag_iff hneg, neg_le_neg_iff]
      change w ≤ c i j ↔ f j ≤ u
      rw [hcut, show w ≤ c i j ↔ w * (b j - b i) ≤ a i - a j from
        le_div_iff₀ (sub_pos.mpr hij)]
      dsimp [f]; constructor <;> intro h <;> linarith only [h]
    · have hb : b j = b i := le_antisymm (le_of_not_gt hij) (le_of_not_gt hji)
      simp only [decode, hji, hij, if_false, decide_eq_decide]
      change a j ≤ a i ↔ f j ≤ u
      rw [hcut]; simp [f, hb]
  · refine Finset.mem_image.mpr ⟨(none, 0, 0), Finset.mem_univ _, ?_⟩
    funext j
    have hj : ¬f j ≤ u := fun h => hA ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
    simpa [decode, f] using (decide_eq_false hj).symm

/-- Thresholds for shifted affine lines in the convenient `c ≤ u + v*w` orientation. -/
theorem planar_catalog {ι : Type*} [Fintype ι] (c v : ι → ℝ) :
    ∃ lib : Finset (ι → Bool), lib.card ≤ (Fintype.card ι + 1)^3 ∧
      ∀ u w : ℝ, (fun i => decide (c i ≤ u + v i * w)) ∈ lib := by
  obtain ⟨lib, hn, h⟩ := affineLE_catalog c (-v)
  refine ⟨lib, hn, fun u w => ?_⟩
  convert h u w using 1
  funext i
  apply decide_eq_decide.mpr
  simp only [Pi.neg_apply, neg_mul]; constructor <;> intro h <;> linarith only [h]

/-- A finite catalog for `code` gives one of no larger size for any observable
`word` it determines on the allowed domain `P`. Neither codomain need be finite. -/
theorem catalog_transport {X A B : Type*} (lib : Finset A) (P : X → Prop)
    (code : X → A) (word : X → B) (hc : ∀ x, P x → code x ∈ lib)
    (hd : ∀ x y, P x → P y → code x = code y → word x = word y) :
    ∃ out : Finset B, out.card ≤ lib.card ∧ ∀ x, P x → word x ∈ out := by
  classical
  let hits := lib.filter (fun a => ∃ x, P x ∧ code x = a)
  have hr (a : hits) : ∃ x, P x ∧ code x = a := (Finset.mem_filter.mp a.property).2
  let read (a : hits) := word (hr a).choose
  refine ⟨Finset.univ.image read, Finset.card_image_le.trans ?_, ?_⟩
  · rw [Finset.card_univ, Fintype.card_coe]; exact Finset.card_filter_le _ _
  intro x hx
  have hm : code x ∈ hits := Finset.mem_filter.mpr ⟨hc x hx, x, hx, rfl⟩
  let a : hits := ⟨code x, hm⟩
  exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _,
    hd _ x (hr a).choose_spec.1 hx (hr a).choose_spec.2⟩

private theorem floor_eq_of_tests {x y : ℝ} {D : Finset ℤ}
    (hx : ⌊x⌋ ∈ D) (hy : ⌊y⌋ ∈ D) (h : ∀ n ∈ D, (n : ℝ) ≤ x ↔ (n : ℝ) ≤ y) :
    ⌊x⌋ = ⌊y⌋ :=
  le_antisymm (Int.le_floor.mpr ((h _ hx).mp (Int.floor_le _)))
    (Int.le_floor.mpr ((h _ hy).mpr (Int.floor_le _)))

/-- `h` and `v` are arbitrary known arrays of shifts and velocities. If the
perturbation `u + v i * w` is bounded by `B` at every site, the size does not
depend on the shifts or velocities. -/
theorem floor_box_catalog {ι : Type*} [Fintype ι] (h v : ι → ℝ) (B : ℕ) :
    ∃ lib : Finset (ι → ℤ), lib.card ≤ (Fintype.card ι * (2*B+1) + 1)^3 ∧
      ∀ u w : ℝ, (∀ i, |u + v i * w| ≤ (B : ℝ)) →
        (fun i => ⌊u + h i + v i * w⌋) ∈ lib := by
  classical
  let D (i : ι) := Finset.Icc (⌊h i⌋ - (B:ℤ)) (⌊h i⌋ + (B:ℤ))
  let J := (i : ι) × ↥(D i)
  let c (j : J) := (j.2.val : ℝ) - h j.1
  let V (j : J) := v j.1
  obtain ⟨L, hL, hLc⟩ := planar_catalog c V
  let P (p : ℝ × ℝ) := ∀ i, |p.1 + v i * p.2| ≤ (B:ℝ)
  let y (p : ℝ × ℝ) (i : ι) := p.1 + h i + v i * p.2
  let code (p : ℝ × ℝ) (j : J) := decide (c j ≤ p.1 + V j * p.2)
  let word (p : ℝ × ℝ) (i : ι) := ⌊y p i⌋
  have hD (p) (hp : P p) (i) : ⌊y p i⌋ ∈ D i := by
    obtain ⟨hl, hu⟩ := abs_le.mp (hp i)
    have hlo : ⌊h i⌋ - (B:ℤ) ≤ ⌊y p i⌋ := by
      apply Int.le_floor.mpr
      dsimp [y]; push_cast; linarith [Int.floor_le (h i)]
    have hhi : ⌊y p i⌋ < ⌊h i⌋ + (B:ℤ) + 1 := by
      apply Int.floor_lt.mpr
      dsimp [y]; push_cast; linarith [Int.lt_floor_add_one (h i)]
    exact Finset.mem_Icc.mpr ⟨hlo, by omega⟩
  obtain ⟨lib, hl, hm⟩ := catalog_transport L P code word (fun p _ => hLc p.1 p.2) (by
    intro p r hp hr he
    funext i
    apply floor_eq_of_tests (hD p hp i) (hD r hr i)
    intro n hn
    have e := decide_eq_decide.mp (congrFun he (⟨i, n, hn⟩ : J))
    dsimp [c, V] at e
    dsimp [y]
    constructor <;> intro h' <;> [have := e.mp (by linarith only [h']);
                                  have := e.mpr (by linarith only [h'])] <;> linarith only [this])
  have hcard (i : ι) : Fintype.card ↥(D i) = 2*B + 1 := by
    rw [Fintype.card_coe, Int.card_Icc]; omega
  have hJ : Fintype.card J = Fintype.card ι * (2*B+1) := by simp [J, Fintype.card_sigma, hcard]
  exact ⟨lib, hl.trans (hJ ▸ hL), fun u w hb => hm (u,w) hb⟩

/-- Shifted integer schedules; no dependence on `h`. Both endpoints for `u`
and `w` are allowed. -/
theorem shiftedFloor_catalog (k : ℕ) (h : Fin k → ℝ) :
    ∃ lib : Finset (Fin k → ℤ), lib.card ≤ (k * (2*(k+1)+1) + 1)^3 ∧
      ∀ u w : ℝ, u ∈ Set.Icc (0:ℝ) 1 → |w| ≤ 1 →
        (fun t : Fin k => ⌊u + h t + (t:ℝ)*w⌋) ∈ lib := by
  obtain ⟨lib, hl, hm⟩ := floor_box_catalog h (fun t : Fin k => (t:ℝ)) (k+1)
  refine ⟨lib, by simpa using hl, fun u w hu hw => hm u w ?_⟩
  intro t
  have ht : (t:ℝ) ≤ (k:ℝ) := by exact_mod_cast t.isLt.le
  calc |u + (t:ℝ)*w| ≤ |u| + |(t:ℝ)*w| := abs_add_le _ _
    _ = u + (t:ℝ)*|w| := by rw [abs_of_nonneg hu.1, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (t:ℝ))]
    _ ≤ (k+1:ℕ) := by push_cast; nlinarith [hu.2, mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ (t:ℝ))]

/-- Shell words for a finite set of real cuts, with no separation assumptions
on the cuts and no exception when a phase is exactly at a cut. -/
theorem cutTag_catalog (k : ℕ) (S : Finset ℝ) :
    ∃ lib : Finset (Fin k → ℕ), lib.card ≤ (k*(k+1)*(S.card+1)+1)^3 ∧
      ∀ x z : ℝ, x ∈ Set.Ico (0:ℝ) 1 → z ∈ Set.Ico (0:ℝ) 1 →
        (fun t : Fin k => cutTag S (Int.fract (x + (t:ℝ)*z))) ∈ lib := by
  classical
  let D := Finset.Icc (0:ℤ) (k:ℤ)
  let T := insert (0:ℝ) S
  let J := Fin k × ↥D × ↥T
  let c (j : J) := (j.2.1.val : ℝ) + j.2.2.val
  let v (j : J) := (j.1 : ℝ)
  obtain ⟨L, hL, hLc⟩ := planar_catalog c v
  let P (p : ℝ × ℝ) := p.1 ∈ Set.Ico (0:ℝ) 1 ∧ p.2 ∈ Set.Ico (0:ℝ) 1
  let y (p : ℝ × ℝ) (t : Fin k) := p.1 + (t:ℝ)*p.2
  let code (p : ℝ × ℝ) (j : J) := decide (c j ≤ p.1 + v j * p.2)
  let word (p : ℝ × ℝ) (t : Fin k) := cutTag S (Int.fract (y p t))
  have hD (p) (hp : P p) (t) : ⌊y p t⌋ ∈ D := by
    obtain ⟨⟨hx₀,hx₁⟩,⟨hz₀,hz₁⟩⟩ := hp
    have ht : (t:ℝ) ≤ k := by exact_mod_cast t.isLt.le
    have hy : ⌊y p t⌋ < (k:ℤ)+1 := by
      apply Int.floor_lt.mpr
      dsimp [y]; push_cast
      linarith [mul_le_mul_of_nonneg_left hz₁.le (by positivity : 0 ≤ (t:ℝ))]
    exact Finset.mem_Icc.mpr ⟨Int.floor_nonneg.mpr (by dsimp [y]; positivity), by omega⟩
  obtain ⟨lib, hl, hm⟩ := catalog_transport L P code word (fun p _ => hLc p.1 p.2) (by
    intro p r hp hr he
    funext t
    have hit (n : ℤ) (hn : n ∈ D) (s : ℝ) (hs : s ∈ T) :
        (n:ℝ) + s ≤ y p t ↔ (n:ℝ) + s ≤ y r t :=
      decide_eq_decide.mp (congrFun he (t, ⟨n,hn⟩, ⟨s,hs⟩))
    have hf := floor_eq_of_tests (hD p hp t) (hD r hr t) (fun n hn => by
      simpa only [add_zero] using hit n hn 0 (Finset.mem_insert_self _ _))
    apply congrArg Finset.card (Finset.filter_congr ?_)
    intro s hs
    have H := hit _ (hD p hp t) s (Finset.mem_insert_of_mem hs)
    change s ≤ y p t - (⌊y p t⌋:ℝ) ↔ s ≤ y r t - (⌊y r t⌋:ℝ)
    rwa [← hf, le_sub_iff_add_le', le_sub_iff_add_le'])
  have hJ : Fintype.card J ≤ k*(k+1)*(S.card+1) := by
    have hDcard : D.card = k+1 := by rw [Int.card_Icc]; omega
    simp only [J, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, hDcard, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Finset.card_insert_le _ _))
  exact ⟨lib, hl.trans (hL.trans (Nat.pow_le_pow_left (by omega) 3)),
    fun x z hx hz => hm (x,z) ⟨hx,hz⟩⟩

/-- Normalization of a real torus line at integer times. -/
theorem fract_line_normalize (x z : ℝ) (t : ℕ) :
    Int.fract (x + (t:ℝ)*z) = Int.fract (Int.fract x + (t:ℝ)*Int.fract z) := by
  apply Int.fract_eq_fract.mpr
  refine ⟨⌊x⌋ + (t:ℤ)*⌊z⌋, ?_⟩
  unfold Int.fract; push_cast; ring

/-- The same finite library works with arbitrary real representatives. -/
theorem cutTag_catalog_all (k : ℕ) (S : Finset ℝ) :
    ∃ lib : Finset (Fin k → ℕ), lib.card ≤ (k*(k+1)*(S.card+1)+1)^3 ∧
      ∀ x z : ℝ, (fun t : Fin k => cutTag S (Int.fract (x + (t:ℝ)*z))) ∈ lib := by
  obtain ⟨lib, hl, hm⟩ := cutTag_catalog k S
  refine ⟨lib, hl, fun x z => ?_⟩
  simpa only [← fract_line_normalize] using hm _ _
    ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩ ⟨Int.fract_nonneg z, Int.fract_lt_one z⟩

/-- A raw torus grid cell can be computed by a single integer remainder.
This also holds at `q=0` under the integer remainder convention. -/
theorem floor_mul_fract (q : ℕ) (a : ℝ) : ⌊(q:ℝ) * Int.fract a⌋ = ⌊(q:ℝ)*a⌋ % (q:ℤ) := by
  by_cases hq : q = 0
  · simp [hq]
  rw [Int.emod_def, Int.natCast_mul_floor_div_cancel hq, Int.fract, mul_sub]
  simpa only [Int.cast_mul, Int.cast_natCast] using Int.floor_sub_intCast ((q:ℝ)*a) ((q:ℤ)*⌊a⌋)

/-- Raw grid schedules. All real representatives are allowed; in particular the
bound holds on `[0,1)²`. -/
theorem rawCell_catalog (k q : ℕ) :
    ∃ lib : Finset (Fin k → ℤ), lib.card ≤ (k * (2*(q*(k+1))+1) + 1)^3 ∧
      ∀ x z : ℝ, (fun t : Fin k => ⌊(q:ℝ) * Int.fract (x + (t:ℝ)*z)⌋) ∈ lib := by
  classical
  obtain ⟨L, hL, hLc⟩ := floor_box_catalog (fun _ : Fin k => 0) (fun t : Fin k => (q:ℝ)*(t:ℝ)) (q*(k+1))
  let read (a : Fin k → ℤ) (t : Fin k) := a t % (q:ℤ)
  refine ⟨L.image read, Finset.card_image_le.trans (by simpa using hL), fun x z => ?_⟩
  let X := Int.fract x
  let Z := Int.fract z
  have hX : X ∈ Set.Ico (0:ℝ) 1 := ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩
  have hZ : Z ∈ Set.Ico (0:ℝ) 1 := ⟨Int.fract_nonneg z, Int.fract_lt_one z⟩
  have hb (t : Fin k) : |(q:ℝ)*X + ((q:ℝ)*(t:ℝ))*Z| ≤ (q*(k+1):ℕ) := by
    rw [abs_of_nonneg (by have := hX.1; have := hZ.1; positivity)]
    push_cast
    calc _ = (q:ℝ)*(X+(t:ℝ)*Z) := by ring
         _ ≤ (q:ℝ)*((k:ℝ)+1) := by
           apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg q)
           have ht : (t:ℝ) ≤ (k:ℝ) := by exact_mod_cast t.isLt.le
           linarith [hX.2, mul_le_mul_of_nonneg_left hZ.2.le (by positivity : 0 ≤ (t:ℝ))]
  refine Finset.mem_image.mpr ⟨_, hLc ((q:ℝ)*X) Z hb, ?_⟩
  funext t
  rw [fract_line_normalize x z t, floor_mul_fract]
  dsimp [read, X, Z]; congr 2; ring

/-- The raw word, with integer labels (automatically in `0,...,q-1` for `q>0`). -/
def rawTrace (k q : ℕ) (x z : ℝ) (t : Fin k) : ℤ := ⌊(q:ℝ) * Int.fract (x + (t:ℝ)*z)⌋

theorem rawTrace_normalize (k q : ℕ) (x z : ℝ) :
    rawTrace k q x z = rawTrace k q (Int.fract x) (Int.fract z) := by
  funext t; simp only [rawTrace, ← fract_line_normalize]

/-- At a specified return of gap `j-i`, the scaled rotation is within `1`
of `q*c` after `j-i` steps, with numerator between zero and the gap. -/
theorem rawTrace_return {k q : ℕ} {x z : ℝ} (hz : z ∈ Set.Ico (0:ℝ) 1)
    {i j : Fin k} (hij : i < j) (he : rawTrace k q x z i = rawTrace k q x z j) :
    ∃ c : ℤ, 0 ≤ c ∧ c ≤ (j:ℤ) - (i:ℤ) ∧ |(q:ℝ) * (((j:ℝ)-(i:ℝ))*z - (c:ℝ))| < 1 := by
  let y (s : Fin k) := x + (s:ℝ)*z
  let v : ℤ := (j:ℤ)-(i:ℤ)
  have hv : (v:ℝ) = (j:ℝ)-(i:ℝ) := by simp [v]
  have hij' : (i:ℝ) ≤ (j:ℝ) := by exact_mod_cast (show i.val ≤ j.val from hij.le)
  have hlo : ⌊y i⌋ ≤ ⌊y j⌋ := by
    apply Int.floor_le_floor; dsimp [y]; gcongr; exact hz.1
  have hhi : ⌊y j⌋ ≤ ⌊y i⌋ + v := by
    rw [← Int.floor_add_intCast]; apply Int.floor_le_floor
    dsimp [y]; rw [hv]
    linarith only [mul_le_mul_of_nonneg_left hz.2.le (sub_nonneg.mpr hij')]
  refine ⟨⌊y j⌋ - ⌊y i⌋, sub_nonneg.mpr hlo, (sub_le_iff_le_add').mpr hhi, ?_⟩
  have hdist : |(q:ℝ)*Int.fract (y j) - (q:ℝ)*Int.fract (y i)| < 1 :=
    Int.abs_sub_lt_one_of_floor_eq_floor he.symm
  convert hdist using 2; dsimp only [Int.fract, y]; push_cast; ring

private theorem rawTrace_shape (k q : ℕ) (x z d : ℝ) (t : Fin k) :
    rawTrace k q x z t = (⌊(q:ℝ)*x⌋ + ⌊Int.fract ((q:ℝ)*x) + (t:ℝ)*d +
      (t:ℝ)*((q:ℝ)*z-d)⌋) % (q:ℤ) := by
  rw [rawTrace, floor_mul_fract, ← Int.floor_intCast_add]
  congr 2; unfold Int.fract; ring

/-- Scalar count *through a fixed raw key*, for words which have any repeat.
Unlike the global raw-cell count, this bound is independent of `q`. -/
theorem rawRepeatThrough_catalog (k q : ℕ) (b : ℤ) :
    ∃ lib : Finset (Fin k → ℤ),
      lib.card ≤ (k+1)*(k+1)*k * (k*(2*(k+1)+1)+1)^3 ∧
      ∀ x z : ℝ, b ∈ Set.range (rawTrace k q x z) → ¬ Function.Injective (rawTrace k q x z) →
        rawTrace k q x z ∈ lib := by
  classical
  let D := Finset.Icc (0:ℤ) (k:ℤ)
  let J := (↥D × ↥D) × Fin k
  let d (p : J) : ℝ := (q:ℝ)*(p.1.2.val:ℝ)/(p.1.1.val:ℝ)
  let h (p : J) (t : Fin k) := (t:ℝ)*d p
  choose L hL hLc using fun p : J => shiftedFloor_catalog k (h p)
  let read (p : J) (a : Fin k → ℤ) (t : Fin k) := (b + (a t - a p.2)) % (q:ℤ)
  let bucket (p : J) := (L p).image (read p)
  have hcardD : D.card = k+1 := by rw [Int.card_Icc]; omega
  refine ⟨Finset.univ.biUnion bucket, ?_, ?_⟩
  · have hc := Finset.card_biUnion_le_card_mul Finset.univ bucket _
        (fun p _ => Finset.card_image_le.trans (hL p))
    simpa [J, Fintype.card_prod, hcardD] using hc
  intro x z
  rw [rawTrace_normalize k q x z]
  let X := Int.fract x
  let Z := Int.fract z
  rintro ⟨a, ha⟩ hrep
  have ho : ∃ i j : Fin k, i < j ∧ rawTrace k q X Z i = rawTrace k q X Z j := by
    obtain ⟨i,j,he,hn⟩ := Function.not_injective_iff.mp hrep
    rcases lt_or_gt_of_ne hn with hij|hji
    · exact ⟨i,j,hij,he⟩
    · exact ⟨j,i,hji,he.symm⟩
  obtain ⟨i,j,hij,he⟩ := ho
  obtain ⟨c,hc₀,hcv,hnear⟩ := rawTrace_return ⟨Int.fract_nonneg z, Int.fract_lt_one z⟩ hij he
  let v : ℤ := (j:ℤ)-(i:ℤ)
  have hv₁ : (1:ℤ) ≤ v := by dsimp [v]; omega
  have hvk : v ≤ (k:ℤ) := by dsimp [v]; omega
  let p : J := ((⟨v,Finset.mem_Icc.mpr ⟨by omega,hvk⟩⟩,
      ⟨c,Finset.mem_Icc.mpr ⟨hc₀,hcv.trans hvk⟩⟩), a)
  let w := (q:ℝ)*Z - d p
  have hv₁' : (1:ℝ) ≤ (v:ℝ) := by exact_mod_cast hv₁
  have hv' : (v:ℝ) ≠ 0 := by linarith only [hv₁']
  have hw : |w| ≤ 1 := by
    calc |w| ≤ |w| * (v:ℝ) := le_mul_of_one_le_right (abs_nonneg _) hv₁'
      _ = |w*(v:ℝ)| := by rw [abs_mul, abs_of_nonneg (by linarith only [hv₁'] : 0 ≤ (v:ℝ))]
      _ = |(q:ℝ)*(((j:ℝ)-(i:ℝ))*Z-(c:ℝ))| := by
        change |((q:ℝ)*Z - (q:ℝ)*(c:ℝ)/(v:ℝ))*(v:ℝ)| = _
        rw [sub_mul, div_mul_cancel₀ _ hv']; dsimp [v]; push_cast; ring_nf
      _ ≤ 1 := hnear.le
  let u := Int.fract ((q:ℝ)*X)
  let s (t : Fin k) := ⌊u + h p t + (t:ℝ)*w⌋
  have hs : s ∈ L p := hLc p u w ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩ hw
  have hr (t : Fin k) : rawTrace k q X Z t = (⌊(q:ℝ)*X⌋ + s t) % (q:ℤ) :=
    rawTrace_shape k q X Z (d p) t
  have hb : (⌊(q:ℝ)*X⌋ + s a) % (q:ℤ) = b := (hr a).symm.trans ha
  refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, Finset.mem_image.mpr ⟨s,hs,?_⟩⟩
  funext t
  change (b + (s t - s a)) % (q:ℤ) = rawTrace k q X Z t
  rw [← hb, Int.emod_add_emod, hr]; congr 1; abel

/-- Turn a covering library into exactly the realized words, if an exact finite
set rather than a covering catalog is desired. -/
theorem exact_catalog {X A : Type*} (L : Finset A) (P : X → Prop) (f : X → A)
    (hL : ∀ x, P x → f x ∈ L) :
    ∃ lib : Finset A, lib.card ≤ L.card ∧ ∀ a, a ∈ lib ↔ ∃ x, P x ∧ f x = a := by
  classical
  refine ⟨L.filter (fun a => ∃ x, P x ∧ f x = a), Finset.card_filter_le _ _, fun a => ?_⟩
  rw [Finset.mem_filter, and_iff_right_of_imp]
  rintro ⟨x,hx,rfl⟩; exact hL x hx

/-- Take a coordinate product of word catalogs and transpose to time-major order. -/
theorem coordinates_catalog {ι τ β : Type*} [Fintype ι] (L : ι → Finset (τ → β))
    (B : ι → ℕ) (hB : ∀ i, (L i).card ≤ B i) :
    ∃ lib : Finset (τ → ι → β), lib.card ≤ ∏ i, B i ∧
      ∀ f : τ → ι → β, (∀ i, (fun t => f t i) ∈ L i) → f ∈ lib := by
  classical
  let flip (f : ι → τ → β) (t : τ) (i : ι) := f i t
  refine ⟨(Fintype.piFinset L).image flip, Finset.card_image_le.trans ?_, fun f hf => ?_⟩
  · rw [Fintype.card_piFinset]
    exact Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun i _ => hB i)
  · exact Finset.mem_image.mpr ⟨fun i t => f t i, Fintype.mem_piFinset.mpr hf, rfl⟩

/-- Pair two trace libraries, allowing arbitrary dependence between their parameters. -/
theorem zip_catalog {τ A B : Type*} (L : Finset (τ → A)) (M : Finset (τ → B)) :
    ∃ lib : Finset (τ → A × B), lib.card ≤ L.card * M.card ∧
      ∀ f ∈ L, ∀ g ∈ M, (fun t => (f t,g t)) ∈ lib := by
  classical
  let read (p : (τ → A) × (τ → B)) (t : τ) := (p.1 t,p.2 t)
  refine ⟨(L ×ˢ M).image read, Finset.card_image_le.trans_eq (Finset.card_product _ _), ?_⟩
  intro f hf g hg
  exact Finset.mem_image.mpr ⟨(f,g), Finset.mem_product.mpr ⟨hf,hg⟩, rfl⟩

/-- Uniform scalar polynomial for the repeat-through-key estimate. -/
abbrev repeatBound (k : ℕ) : ℕ := (k+1)*(k+1)*k * (k*(2*(k+1)+1)+1)^3

/-- Time-major, vector-valued raw trace. -/
def rawTraceVec {m : ℕ} (k q : ℕ) (x z : Fin m → ℝ) (t : Fin k) (i : Fin m) : ℤ :=
  rawTrace k q (x i) (z i) t

/-- Global vector-valued raw library. -/
theorem rawCell_vec_catalog (m k q : ℕ) :
    ∃ lib : Finset (Fin k → Fin m → ℤ), lib.card ≤ ((k * (2*(q*(k+1))+1) + 1)^3)^m ∧
      ∀ x z : Fin m → ℝ, rawTraceVec k q x z ∈ lib := by
  obtain ⟨L,hL,hm⟩ := rawCell_catalog k q
  obtain ⟨lib,hl,hc⟩ := coordinates_catalog (fun _ : Fin m => L) _ (fun _ => hL)
  exact ⟨lib, by simpa using hl, fun x z => hc _ (fun i => hm (x i) (z i))⟩

/-- Global shell library, with separate cut sets allowed in each coordinate. -/
theorem cutTag_vec_catalog (m k : ℕ) (S : Fin m → Finset ℝ) :
    ∃ lib : Finset (Fin k → Fin m → ℕ), lib.card ≤ ∏ i, (k*(k+1)*((S i).card+1)+1)^3 ∧
      ∀ x z : Fin m → ℝ, (fun (t : Fin k) (i : Fin m) =>
        cutTag (S i) (Int.fract (x i + (t:ℝ)*z i))) ∈ lib := by
  classical
  choose L hL hm using fun i => cutTag_catalog_all k (S i)
  obtain ⟨lib,hl,hc⟩ := coordinates_catalog L _ hL
  exact ⟨lib, hl, fun x z => hc _ (fun i => hm i (x i) (z i))⟩

/-- The number of repeating vector-valued raw schedules through `b` is at
most `repeatBound k ^ m`, independently of the mesh `q` and the key `b`.
A vector return and a visit to `b` give the two scalar hypotheses at every coordinate. -/
theorem rawRepeatThrough_vec_catalog (m k q : ℕ) (b : Fin m → ℤ) :
    ∃ lib : Finset (Fin k → Fin m → ℤ), lib.card ≤ repeatBound k ^ m ∧
      ∀ x z : Fin m → ℝ, b ∈ Set.range (rawTraceVec k q x z) →
        ¬ Function.Injective (rawTraceVec k q x z) → rawTraceVec k q x z ∈ lib := by
  classical
  choose L hL hm using fun i => rawRepeatThrough_catalog k q (b i)
  obtain ⟨lib,hl,hc⟩ := coordinates_catalog L (fun _ => repeatBound k) hL
  refine ⟨lib, by simpa using hl, ?_⟩
  rintro x z ⟨a,ha⟩ hrep
  apply hc
  intro i
  apply hm i (x i) (z i) ⟨a,congrFun ha i⟩
  intro hinj
  exact hrep (fun _ _ he => hinj (congrFun he i))

/-- An actual cardinality inequality for any finite collection of repeating
vector words through the prescribed raw key. -/
theorem rawRepeatThrough_card_le {m k q : ℕ} (b : Fin m → ℤ) (E : Finset (Fin k → Fin m → ℤ))
    (hE : ∀ f ∈ E, (∃ x z, rawTraceVec k q x z = f) ∧ b ∈ Set.range f ∧ ¬ Function.Injective f) :
    E.card ≤ repeatBound k ^ m := by
  obtain ⟨lib,hl,hm⟩ := rawRepeatThrough_vec_catalog m k q b
  apply (Finset.card_le_card (t := lib) ?_).trans hl
  intro f hf
  obtain ⟨⟨x,z,rfl⟩, hhit,hrep⟩ := hE f hf
  exact hm x z hhit hrep

/-- The slack form `10 (k+1)² (|S|+2)` to the eighth power, if preferred. -/
theorem cutTag_catalog_loose (k : ℕ) (S : Finset ℝ) :
    ∃ lib : Finset (Fin k → ℕ), lib.card ≤ (10*(k+1)*(k+1)*(S.card+2))^8 ∧
      ∀ x z : ℝ, x ∈ Set.Ico (0:ℝ) 1 → z ∈ Set.Ico (0:ℝ) 1 →
        (fun t : Fin k => cutTag S (Int.fract (x + (t:ℝ)*z))) ∈ lib := by
  obtain ⟨lib,hl,hm⟩ := cutTag_catalog k S
  have hb : k*(k+1)*(S.card+1)+1 ≤ 10*(k+1)*(k+1)*(S.card+2) := by ring_nf; omega
  exact ⟨lib, (hl.trans (Nat.pow_le_pow_left hb 3)).trans
    (Nat.pow_le_pow_right (by positivity) (by decide : 3 ≤ 8)), hm⟩

/-- Global joint raw/shell word library. The shell rotation can be any function
of the raw rotation, or even chosen independently. -/
theorem rawShell_catalog (m k q : ℕ) (S : Fin m → Finset ℝ) :
    ∃ lib : Finset (Fin k → (Fin m → ℤ) × (Fin m → ℕ)),
      lib.card ≤ ((k*(2*(q*(k+1))+1)+1)^3)^m * ∏ i, (k*(k+1)*((S i).card+1)+1)^3 ∧
      ∀ x z y w : Fin m → ℝ, (fun t : Fin k => (rawTraceVec k q x z t,
        fun i => cutTag (S i) (Int.fract (y i + (t:ℝ)*w i)))) ∈ lib := by
  obtain ⟨R,hR,hmR⟩ := rawCell_vec_catalog m k q
  obtain ⟨T,hT,hmT⟩ := cutTag_vec_catalog m k S
  obtain ⟨lib,hl,hm⟩ := zip_catalog R T
  exact ⟨lib, hl.trans (Nat.mul_le_mul hR hT), fun x z y w => hm _ (hmR x z) _ (hmT y w)⟩

/-- Joint raw/shell words with a raw return, through a prescribed raw key. In
particular this covers all such words through a prescribed *joint* key. -/
theorem rawShellRepeatThrough_catalog (m k q : ℕ) (b : Fin m → ℤ) (S : Fin m → Finset ℝ) :
    ∃ lib : Finset (Fin k → (Fin m → ℤ) × (Fin m → ℕ)),
      lib.card ≤ repeatBound k ^ m * ∏ i, (k*(k+1)*((S i).card+1)+1)^3 ∧
      ∀ x z y w : Fin m → ℝ, b ∈ Set.range (rawTraceVec k q x z) →
        ¬ Function.Injective (rawTraceVec k q x z) →
        (fun t : Fin k => (rawTraceVec k q x z t,
          fun i => cutTag (S i) (Int.fract (y i + (t:ℝ)*w i)))) ∈ lib := by
  obtain ⟨R,hR,hmR⟩ := rawRepeatThrough_vec_catalog m k q b
  obtain ⟨T,hT,hmT⟩ := cutTag_vec_catalog m k S
  obtain ⟨lib,hl,hm⟩ := zip_catalog R T
  exact ⟨lib, hl.trans (Nat.mul_le_mul hR hT), fun x z y w ha hn => hm _ (hmR x z ha hn) _ (hmT y w)⟩

end

end SC138
