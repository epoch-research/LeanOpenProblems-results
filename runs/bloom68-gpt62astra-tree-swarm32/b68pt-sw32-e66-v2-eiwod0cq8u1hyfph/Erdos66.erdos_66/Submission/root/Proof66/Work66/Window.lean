import FormalConjecturesUtil

/-! # Generation of arrays with finitary constraints on FIFO windows. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos66.Window

/-- An array can be generated one row at a time with conditions depending on all earlier rows. -/
theorem exists_rows {Row : ℕ → Type*}
    (ok : ∀ s, ((i : Fin s) → Row i) → Row s → Prop)
    (extend : ∀ s past, ∃ row, ok s past row) :
    ∃ X : (s : ℕ) → Row s, ∀ s, ok s (fun i ↦ X i) (X s) := by
  classical
  let step (s : ℕ) (ih : ∀ i < s, Row i) : Row s :=
    (extend s (fun i ↦ ih i i.isLt)).choose
  let X (s : ℕ) : Row s := Nat.strongRecOn s step
  refine ⟨X, fun s ↦ ?_⟩
  have his : X s = (extend s (fun i ↦ X i)).choose := Nat.strongRecOn_eq step s
  rw [his]
  exact (extend s _).choose_spec

/-- For a FIFO window, the birth index of a subset is its maximum. Its other indices were
all already present then, even for changing window sizes, as long as the left edge is monotone. -/
theorem of_at_latest {lo : ℕ → ℕ} (hlo : Monotone lo) (P : Finset ℕ → Prop)
    (localStep : ∀ m (T : Finset ℕ), T ⊆ Finset.Ico (lo m) m → P (insert m T)) :
    ∀ s T, T.Nonempty → T ⊆ Finset.Icc (lo s) s → P T := by
  intro s T hT hwindow
  let m := T.max' hT
  have hm : m ∈ T := T.max'_mem hT
  have hms : m ≤ s := (Finset.mem_Icc.mp (hwindow hm)).2
  rw [← Finset.insert_erase hm]
  apply localStep
  intro t ht
  obtain ⟨htm, htT⟩ := Finset.mem_erase.mp ht
  exact Finset.mem_Ico.mpr ⟨(hlo hms).trans (Finset.mem_Icc.mp (hwindow htT)).1,
    lt_of_le_of_ne (Finset.le_max' T t htT) htm⟩

/-- Extend a finite history by repeating the new row. Only its restriction through `s` matters. -/
def splice {Row : Type*} {s : ℕ} (past : Fin s → Row) (row : Row) (i : ℕ) : Row :=
  if hi : i < s then past ⟨i, hi⟩ else row

/-- Generate an infinite row array valid for every nonempty subset of each FIFO window.
The geometric configurations demanded at time `s` may vary: when choosing the row at `m`,
one must allow configurations in every future window still containing this row. -/
theorem exists_rows_window {Row κ : Type*} {lo : ℕ → ℕ} (hlo : Monotone lo)
    {bound : ℕ → ℝ} (hb : Monotone bound) (birth target : ℕ → κ → Prop)
    (cover : ∀ s m, lo s ≤ m → m ≤ s → ∀ c, target s c → birth m c)
    (F : (ℕ → Row) → Finset ℕ → κ → ℝ)
    (locality : ∀ x y T c, (∀ i ∈ T, x i = y i) → F x T c = F y T c)
    (extend : ∀ s (past : Fin s → Row), ∃ row : Row,
      ∀ T ⊆ Finset.Ico (lo s) s, ∀ c, birth s c →
        F (splice past row) (insert s T) c ≤ bound s) :
    ∃ X : ℕ → Row, ∀ s T, T.Nonempty → T ⊆ Finset.Icc (lo s) s →
      ∀ c, target s c → F X T c ≤ bound s := by
  obtain ⟨X, hX⟩ := exists_rows (Row := fun _ ↦ Row)
    (fun s past row ↦ ∀ T ⊆ Finset.Ico (lo s) s, ∀ c, birth s c →
      F (splice past row) (insert s T) c ≤ bound s) extend
  refine ⟨X, fun s T hT hw c hc ↦ ?_⟩
  let m := T.max' hT
  have hmT : m ∈ T := T.max'_mem hT
  obtain ⟨hmlo, hms⟩ := Finset.mem_Icc.mp (hw hmT)
  have hsub : T.erase m ⊆ Finset.Ico (lo m) m := by
    intro i hi
    obtain ⟨him, hiT⟩ := Finset.mem_erase.mp hi
    exact Finset.mem_Ico.mpr ⟨(hlo hms).trans (Finset.mem_Icc.mp (hw hiT)).1,
      lt_of_le_of_ne (Finset.le_max' T i hiT) him⟩
  have h := hX m _ hsub c (cover s m hmlo hms c hc)
  rw [Finset.insert_erase hmT] at h
  apply le_trans _ (hb hms)
  convert! h using 1
  apply locality
  intro i hi
  dsimp only [splice]
  split_ifs with him
  · rfl
  · exact congrArg X (le_antisymm (Finset.le_max' T i hi) (le_of_not_gt him))

/-- A row of signs, represented by real numbers for direct use with real-valued inequalities. -/
abbrev SignRow := {x : ℕ → ℝ // ∀ u, x u = 1 ∨ x u = -1}

/-- A truncated pair-sum statistic for the label fiber `u+v=h`. -/
def pairCorr (x : ℕ → SignRow) (T : Finset ℕ) (h A B : ℕ) : ℝ :=
  |∑ u ∈ (Finset.range A).filter (fun u ↦ u ≤ h ∧ h-u < B),
    ∏ i ∈ T, (x i).1 u * (x i).1 (h-u)|

/-- The sign statistic depends only on rows in the indicated finite set. -/
theorem pairCorr_congr {x y : ℕ → SignRow} (T : Finset ℕ) (h A B : ℕ)
    (hxy : ∀ i ∈ T, x i = y i) : pairCorr x T h A B = pairCorr y T h A B := by
  unfold pairCorr
  congr 1
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.prod_congr rfl
  intro i hi
  rw [hxy i hi]

/-- The finite matching estimate needed by the sign scheduler. -/
abbrev SignChooser (V I : Type*) [Fintype V] [Fintype I] :=
  ∀ (s : I → Finset V) (v : I → V → V) (a : I → V → ℝ),
  (∀ i, ∀ u ∈ s i, ∀ w ∈ s i, u ≠ v i w) →
  ∀ {L Q : ℝ}, (∀ i, ∑ u ∈ s i, (a i u)^2 ≤ Q) → 0 < Q → 0 ≤ L →
  2 * (Fintype.card I : ℝ) * Real.exp (-L^2 / (2*Q)) < 1 →
    ∃ x : V → ℝ, (∀ u, x u = 1 ∨ x u = -1) ∧
      ∀ i, |∑ u ∈ s i, a i u * x u * x (v i u)| ≤ L

private lemma signSq (r : SignRow) (u : ℕ) : (r.1 u)^2 = 1 := by
  rcases r.2 u with h|h <;> norm_num [h]

private lemma coeffSq (X : ℕ → SignRow) (T : Finset ℕ) (u v : ℕ) :
    (∏ i ∈ T, (X i).1 u * (X i).1 v)^2 = 1 := by
  rw [← Finset.prod_pow]; simp only [mul_pow, signSq, mul_one, Finset.prod_const_one]

/-- The old rows used, which half of a reflection line, and the three integer cutoffs. -/
abbrev Config (lo s N : ℕ) := (↑(Finset.Ico lo s).powerset) × Bool × Fin (2*N+1) × Fin (N+1) × Fin (N+1)

private lemma cardConfig (a s N : ℕ) :
    Fintype.card (Config a s N) = 2 * (2*N+1) * (N+1)^2 * 2^(s-a) := by
  simp [Config, sq, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]

private def smallSet {lo s N : ℕ} (c : Config lo s N) : Finset (Fin N) :=
  Finset.univ.filter (fun u ↦
    let h : ℕ := c.2.2.1
    let A : ℕ := c.2.2.2.1
    let B : ℕ := c.2.2.2.2
    (u:ℕ) < A ∧ (u:ℕ) ≤ h ∧ h-u < B ∧ if c.2.1 then (u:ℕ) < h-u else h-u < (u:ℕ))

private def partner {lo s N : ℕ} (c : Config lo s N) (u : Fin N) : Fin N :=
  if hv : c.2.2.1.val-u < N then ⟨c.2.2.1.val-u, hv⟩ else u

private def coeff {lo s N : ℕ} (X : ℕ → SignRow) (c : Config lo s N) (u : Fin N) : ℝ :=
  ∏ i ∈ c.1.val, (X i).1 u * (X i).1 (c.2.2.1.val-u)

private lemma small_sep {lo s N : ℕ} (c : Config lo s N) (u : Fin N)
    (hu : u ∈ smallSet c) (w : Fin N) (hw : w ∈ smallSet c) : u ≠ partner c w := by
  rcases c with ⟨T,z,h,A,B⟩
  have hBN := B.isLt
  cases z <;> simp [smallSet] at hu hw <;>
    simp only [partner] <;> rw [dif_pos (by omega)] <;> exact fun eq ↦ by
      have hh := congrArg Fin.val eq
      dsimp at hh
      omega

private lemma small_Q {lo s N : ℕ} (X : ℕ → SignRow) (c : Config lo s N) :
    ∑ u ∈ smallSet c, (coeff X c u)^2 ≤ (N : ℝ) := by
  simp only [coeff, coeffSq, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast (show (smallSet c).card ≤ N by simpa using Finset.card_le_univ (smallSet c))

private def extendSign {N : ℕ} (x : Fin N → ℝ) (hx : ∀ u, x u = 1 ∨ x u = -1) : SignRow :=
  ⟨fun n ↦ if hn : n < N then x ⟨n,hn⟩ else 1, fun n ↦ by dsimp; split_ifs with hn; exacts [hx _, Or.inl rfl]⟩

private def ones : SignRow := ⟨fun _ ↦ 1, fun _ ↦ Or.inl rfl⟩

private lemma fresh {lo s N : ℕ} (hN : 0 < N) (L : ℝ) (hL : 0 ≤ L)
    (choose : SignChooser (Fin N) (Config lo s N))
    (hcnt : 2 * ((2*(2*N+1)*(N+1)^2*2^(s-lo) : ℕ) : ℝ) *
      Real.exp (-L^2/(2*(N:ℝ))) < 1) (past : Fin s → SignRow) :
    ∃ row : SignRow, ∀ T ⊆ Finset.Ico lo s, ∀ h A B : ℕ, h ≤ 2*N → A ≤ N → B ≤ N →
      pairCorr (splice past row) (insert s T) h A B ≤ 2*L+1 := by
  classical
  let X := splice past ones
  obtain ⟨x,hx,hsmall⟩ := choose smallSet partner (coeff X) small_sep (small_Q X)
    (Nat.cast_pos.mpr hN) hL (by simpa only [cardConfig] using hcnt)
  let row := extendSign x hx
  let Y := splice past row
  refine ⟨row, fun T hT h A B hh hA hB ↦ ?_⟩
  let c (z : Bool) : Config lo s N := (⟨T, Finset.mem_powerset.mpr hT⟩, z, ⟨h,by omega⟩,
    ⟨A,by omega⟩, ⟨B,by omega⟩)
  let D : Finset (Fin N) := Finset.univ.filter (fun u ↦ (u:ℕ)<A ∧ (u:ℕ)≤h ∧ h-u<B)
  let term (u : ℕ) : ℝ := ∏ i ∈ insert s T, (Y i).1 u * (Y i).1 (h-u)
  have sumFin : pairCorr Y (insert s T) h A B = |∑ u ∈ D, term u| := by
    unfold pairCorr
    have hmap : D.map Fin.valEmbedding = (Finset.range A).filter (fun u ↦ u ≤ h ∧ h-u < B) := by
      ext t
      simp only [D, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
        Finset.mem_range]
      constructor
      · rintro ⟨u,hu,rfl⟩
        exact hu
      · rintro ⟨ht,hts⟩
        exact ⟨⟨t,by omega⟩,⟨ht,hts⟩,rfl⟩
    rw [← hmap, Finset.sum_map]
    rfl
  have side (z : Bool) : |∑ u ∈ smallSet (c z), term u| ≤ L := by
    convert! hsmall (c z) using 2
    apply Finset.sum_congr rfl
    intro u hu
    have hmem : (u:ℕ) < A ∧ (u:ℕ) ≤ h ∧ h-u < B ∧ (if z then (u:ℕ) < h-u else h-u < (u:ℕ)) :=
      (Finset.mem_filter.mp hu).2
    have hsn : s ∉ T := fun hsm ↦ (Nat.lt_irrefl s) (Finset.mem_Ico.mp (hT hsm)).2
    have hY (i : ℕ) (hi : i ∈ T) : Y i = X i := by
      simp [Y,X,splice,(Finset.mem_Ico.mp (hT hi)).2]
    have heq : ∏ i ∈ T, (Y i).1 u * (Y i).1 (h-u) =
        ∏ i ∈ T, (X i).1 u * (X i).1 (h-u) := Finset.prod_congr rfl (fun i hi ↦ by rw [hY i hi])
    simp only [term, Finset.prod_insert hsn, heq, coeff, c]
    have hYs : Y s = row := by simp [Y, splice]
    have hv : h - u < N := lt_of_lt_of_le hmem.2.2.1 hB
    simp [hYs, row, extendSign, partner, hv, mul_comm, mul_assoc, mul_left_comm]
  let diag : Finset (Fin N) := D.filter (fun u : Fin N ↦ (u:ℕ) = h-u)
  have hds : diag.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro u hu w hw
    apply Fin.ext
    simp [diag,D] at hu hw
    omega
  have hd : |∑ u ∈ diag, term u| ≤ 1 := by
    calc
      _ ≤ ∑ u ∈ diag, |term u| := Finset.abs_sum_le_sum_abs ..
      _ = diag.card := by
        have ha (u : ℕ) : |term u| = 1 := by
          have H := coeffSq Y (insert s T) u (h-u)
          change |∏ i ∈ insert s T, (Y i).1 u * (Y i).1 (h-u)| = 1
          rcases sq_eq_one_iff.mp H with h|h <;> simp [h]
        simp [ha]
      _ ≤ _ := by exact_mod_cast hds
  have hun : D = (smallSet (c true) ∪ smallSet (c false)) ∪ diag := by
    ext u
    simp [diag,D,c,smallSet]
    omega
  have hdis₁ : Disjoint (smallSet (c true)) (smallSet (c false)) := by
    rw [Finset.disjoint_left]
    intro u hu hv
    simp [smallSet,c] at hu hv
    omega
  have hdis₂ : Disjoint (smallSet (c true) ∪ smallSet (c false)) diag := by
    rw [Finset.disjoint_left]
    intro u hu hv
    simp [smallSet,c] at hu
    simp [diag,D] at hv
    omega
  change pairCorr Y _ _ _ _ ≤ _
  rw [sumFin, hun, Finset.sum_union hdis₂, Finset.sum_union hdis₁]
  exact (abs_add_le ..).trans <| by linarith [abs_add_le (∑ u ∈ smallSet (c true), term u) (∑ u ∈ smallSet (c false), term u), side true, side false, hd]

/-- The sign-array scheduler: `N m` is the geometric lookahead of the row born at `m`, whereas
`J s` bounds the label cutoffs actually requested at time `s`. The finite matching estimate is
used twice, once on each side of the reflection, and at most one diagonal term remains. -/
theorem exists_sign_window {lo N J : ℕ → ℕ} (hlo : Monotone lo) (hN : ∀ s, 0 < N s)
    (cover : ∀ s m, lo s ≤ m → m ≤ s → J s ≤ N m) {L : ℕ → ℝ} (hL : ∀ s, 0 ≤ L s)
    (monoL : Monotone L) (choose : ∀ s, SignChooser (Fin (N s)) (Config (lo s) s (N s)))
    (hcnt : ∀ s, 2 * ((2*(2*N s+1)*(N s+1)^2*2^(s-lo s) : ℕ) : ℝ) *
      Real.exp (-(L s)^2/(2*(N s:ℝ))) < 1) :
    ∃ X : ℕ → SignRow, ∀ s T, T.Nonempty → T ⊆ Finset.Icc (lo s) s →
      ∀ h A B : ℕ, h ≤ 2*J s → A ≤ J s → B ≤ J s → pairCorr X T h A B ≤ 2*L s+1 := by
  let ok (M : ℕ) (c : ℕ × ℕ × ℕ) := c.1 ≤ 2*M ∧ c.2.1 ≤ M ∧ c.2.2 ≤ M
  obtain ⟨X,hX⟩ := exists_rows_window hlo (bound := fun s ↦ 2*L s+1)
    (fun _ _ h ↦ by linarith [monoL h]) (fun m ↦ ok (N m)) (fun s ↦ ok (J s))
    (fun s m hl hr c hc ↦
      let hJ := cover s m hl hr
      show ok (N m) c from ⟨hc.1.trans (by omega), hc.2.1.trans hJ, hc.2.2.trans hJ⟩)
    (fun x T c ↦ pairCorr x T c.1 c.2.1 c.2.2) (fun _ _ T c ↦ pairCorr_congr T c.1 c.2.1 c.2.2)
    (by
      intro m past
      obtain ⟨r,hr⟩ := fresh (hN m) (L m) (hL m) (choose m) (hcnt m) past
      exact ⟨r, fun T hT c hc ↦ hr T hT c.1 c.2.1 c.2.2 hc.1 hc.2.1 hc.2.2⟩)
  exact ⟨X, fun s T hT hwin h A B hh hA hB ↦ hX s T hT hwin (h,A,B) ⟨hh,hA,hB⟩⟩

end Erdos66.Window
