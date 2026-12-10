import FormalConjecturesUtil

/-!
# A finite catalog for sampled grid words

`Enc N K H T` stores one of `T` tags and `K` pairs of numbers `< N` on each
of `H` axes. `gridWords decode` enumerates *all* outputs of a fixed decoder.
The word type need not be finite. In particular no table of true target labels
is an argument to the enumeration.

`encodeSamples` takes precisely the `K`-element sub-finsets supplied by
`Grid15.exists_grid_sample` (on `Fin r` axes), and labels **only on those
sub-finsets**. `decodeGrid` reads back their unordered graphs. The tag can
specify the arity, dyads, cofactor, cutoff, sign and candidate rank; `packTag`
packs a finite choice and a fixed number of bounded integer fields.

`eventually_card_gridWords_sqrt` and `eventually_card_gridWords_small` give
the two sample budgets. The sole asymptotic loss over the sample size in the
logarithm of the count is `log L`; `eventually_card_enc_le_exp` absorbs it
for every strict exponent gap. `eventually_card_gridWords_log` uses one
capacity for all `M` at `L = log X`; `eventually_exists_grid_catalog_log`
bundles this bound with coverage. These are enumeration bounds; the proof
of success of a particular score/rank is separate.
-/

namespace Grid15

open Finset Filter

/-- A rectangular descriptor. Invalid tags/grids may be decoded arbitrarily. -/
abbrev Enc (N K H T : ℕ) := Fin T × (Fin H → Fin K → Fin N × Fin N)

/-- Exact count, including when some dimension is zero. -/
theorem card_enc (N K H T : ℕ) :
    Fintype.card (Enc N K H T) = T * N ^ (2 * K * H) := by
  simp [Enc, ← pow_two, ← pow_mul]

noncomputable section

section Words
variable {N K H T : ℕ} {W : Type*} (decode : Enc N K H T → W)

/-- The catalog is an image, not a list selected using the successful words. -/
def gridWords : Finset W := open Classical in univ.image decode

@[simp] theorem mem_gridWords {w : W} : w ∈ gridWords decode ↔ ∃ e, decode e = w := by
  classical simp [gridWords]

@[simp] theorem decode_mem_gridWords (e : Enc N K H T) : decode e ∈ gridWords decode :=
  (mem_gridWords decode).mpr ⟨e, rfl⟩

theorem card_gridWords_le_card_enc : (gridWords decode).card ≤ Fintype.card (Enc N K H T) := by
  classical exact card_image_le.trans_eq card_univ

theorem card_gridWords_le : (gridWords decode).card ≤ T * N ^ (2 * K * H) :=
  (card_gridWords_le_card_enc decode).trans_eq (card_enc N K H T)

/-- A literal duplicate-free list for callers that want a list instead of a finset. -/
def gridWordList : List W := (gridWords decode).toList

@[simp] theorem mem_gridWordList {w : W} : w ∈ gridWordList decode ↔ ∃ e, decode e = w := by
  simp [gridWordList]

theorem nodup_gridWordList : (gridWordList decode).Nodup := Finset.nodup_toList _

theorem length_gridWordList_le : (gridWordList decode).length ≤ T * N ^ (2 * K * H) := by
  simpa [gridWordList] using card_gridWords_le decode

/-- Any correctness/score criterion can be applied *after* forming the catalog. -/
theorem exists_gridWord_iff (good : W → Prop) :
    (∃ w ∈ gridWords decode, good w) ↔ ∃ e, good (decode e) := by
  constructor
  · rintro ⟨w, hw, h⟩
    obtain ⟨e, rfl⟩ := (mem_gridWords decode).mp hw
    exact ⟨e, h⟩
  · rintro ⟨e, h⟩
    exact ⟨_, decode_mem_gridWords _ e, h⟩
end Words

/-- Index a finite choice and `D` bounded fields by a single tag; its inverse
is fixed once and for all (and does not depend on any data being scored). -/
def tagEquiv (A U D : ℕ) : (Fin A × (Fin D → Fin U)) ≃ Fin (A * U ^ D) :=
  Fintype.equivFinOfCardEq (by simp)

/-- Each numerical field may equal its upper bound `U` (e.g. `M^C`). -/
def packTag {A U D : ℕ} (kind : Fin A) (v : Fin D → ℕ) (hv : ∀ d, v d ≤ U) :
    Fin (A * (U + 1) ^ D) := tagEquiv A (U + 1) D (kind, fun d => ⟨v d, Nat.lt_succ_of_le (hv d)⟩)

@[simp] theorem unpack_packTag {A U D : ℕ} (kind : Fin A) (v : Fin D → ℕ) (hv : ∀ d, v d ≤ U) :
    (tagEquiv A (U + 1) D).symm (packTag kind v hv) =
      (kind, fun d => ⟨v d, Nat.lt_succ_of_le (hv d)⟩) := Equiv.symm_apply_apply _ _

/-- The raw graph of a labeling on a sampled axis, with no labels off `G`. -/
def sampleGraph (G : Finset ℕ) (label : G → ℕ) : Finset (ℕ × ℕ) :=
  G.attach.image fun p : G => ((p : ℕ), label p)

@[simp] theorem mem_sampleGraph {G : Finset ℕ} {label : G → ℕ} {p a : ℕ} :
    (p, a) ∈ sampleGraph G label ↔ ∃ h : p ∈ G, label ⟨p, h⟩ = a := by
  simp only [sampleGraph, mem_image, mem_attach, true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨q, rfl, rfl⟩
    exact ⟨q.2, rfl⟩
  · rintro ⟨h, rfl⟩
    exact ⟨⟨p, h⟩, rfl, rfl⟩

/-- A total lookup requiring no fallback table of labels: return `none` off
this row. On a malformed row with conflicting labels, take the least. -/
def lookupLabel (row : Finset (ℕ × ℕ)) (p : ℕ) : Option ℕ := open Classical in
  if h : ∃ a, (p, a) ∈ row then some (Nat.find h) else none

@[simp] theorem lookupLabel_sampleGraph (G : Finset ℕ) (label : G → ℕ) (p : ℕ) :
    lookupLabel (sampleGraph G label) p = if h : p ∈ G then some (label ⟨p, h⟩) else none := by
  classical
  by_cases hp : p ∈ G
  · have he : ∃ a, (p, a) ∈ sampleGraph G label := ⟨_, mem_sampleGraph.mpr ⟨hp, rfl⟩⟩
    rw [lookupLabel, dif_pos he, dif_pos hp]
    obtain ⟨_, ha⟩ := mem_sampleGraph.mp (Nat.find_spec he)
    exact congrArg some ha.symm
  · simp [lookupLabel, hp]

/-- Recover an axis as a set of (prime, residue) pairs, from the descriptor alone. -/
def readAxis {N K H T : ℕ} (e : Enc N K H T) (i : Fin H) : Finset (ℕ × ℕ) :=
  univ.image fun k => (((e.2 i k).1 : ℕ), ((e.2 i k).2 : ℕ))

section Samples
variable {M K H T r : ℕ}

private def sampleEntry (G : Finset ℕ) (hc : G.card = K) (label : G → ℕ)
    (hp : ∀ p : G, (p : ℕ) ≤ M) (ha : ∀ p, label p ≤ M) (k : Fin K) :
    Fin (M + 1) × Fin (M + 1) :=
  let p := (G.equivFinOfCardEq hc).symm k
  (⟨p, Nat.lt_succ_of_le (hp p)⟩, ⟨label p, Nat.lt_succ_of_le (ha p)⟩)

/-- Store the sampled pairs (in a fixed `Fin K` enumeration) and pad unused
axes with `(0,0)`. No disjointness assumption between axes is needed. -/
def encodeSamples (_hr : r ≤ H) (tag : Fin T) (G : Fin r → Finset ℕ) (hc : ∀ i, (G i).card = K)
    (label : ∀ i, G i → ℕ) (hp : ∀ i (p : G i), (p : ℕ) ≤ M) (ha : ∀ i p, label i p ≤ M) :
    Enc (M + 1) K H T :=
  (tag, fun i k => if h : i.val < r then
    let j : Fin r := ⟨i.val, h⟩
    sampleEntry (G j) (hc j) (label j) (hp j) (ha j) k
  else (0, 0))

variable (hr : r ≤ H) (tag : Fin T) (G : Fin r → Finset ℕ) (hc : ∀ i, (G i).card = K)
  (label : ∀ i, G i → ℕ) (hp : ∀ i (p : G i), (p : ℕ) ≤ M) (ha : ∀ i p, label i p ≤ M)

@[simp] theorem encodeSamples_tag : (encodeSamples hr tag G hc label hp ha).1 = tag := rfl

@[simp] theorem encodeSamples_padding (i : Fin H) (hi : r ≤ i.val) (k : Fin K) :
    (encodeSamples hr tag G hc label hp ha).2 i k = (0, 0) := by
  simp [encodeSamples, Nat.not_lt.mpr hi]

/-- The original labeled samples are recovered exactly, not just bounded in number. -/
@[simp] theorem readAxis_encodeSamples (i : Fin r) :
    readAxis (encodeSamples hr tag G hc label hp ha) (i.castLE hr) = sampleGraph (G i) (label i) := by
  ext x
  simp only [readAxis, sampleGraph, mem_image, mem_univ, true_and, mem_attach, encodeSamples,
    Fin.val_castLE, i.isLt, ↓reduceDIte, Fin.eta, sampleEntry]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨p, rfl⟩
    exact ⟨(G i).equivFinOfCardEq (hc i) p, by simp⟩
end Samples

section Decode
variable {N K H T M : ℕ} {W : Type*} (r : Fin T → ℕ) (hr : ∀ t, r t ≤ H)
  (word : (t : Fin T) → (Fin (r t) → Finset (ℕ × ℕ)) → W)

/-- Turn any tag-dependent word constructor on unordered row graphs into a
single decoder. `r` and `word` are fixed before any ground truth is supplied. -/
def decodeGrid (e : Enc N K H T) : W := word e.1 (fun i => readAxis e (i.castLE (hr e.1)))

variable (t : Fin T) (G : Fin (r t) → Finset ℕ) (hc : ∀ i, (G i).card = K)
  (label : ∀ i, G i → ℕ) (hp : ∀ i (p : G i), (p : ℕ) ≤ M) (ha : ∀ i p, label i p ≤ M)

@[simp] theorem decodeGrid_encodeSamples :
    decodeGrid r hr word (encodeSamples (hr t) t G hc label hp ha) =
      word t (fun i => sampleGraph (G i) (label i)) := by
  unfold decodeGrid
  congr 1
  funext i
  exact readAxis_encodeSamples _ _ _ _ _ _ _ i

include hc hp ha in
/-- Uniform coverage: the *same* catalog contains the word obtained from every
valid choice of tag, `K`-subsets and sampled labels. A target-label-dependent
proof of which choice succeeds does not change the catalog. -/
theorem sampleWord_mem_gridWords :
    word t (fun i => sampleGraph (G i) (label i)) ∈
      gridWords (decodeGrid (N := M + 1) (K := K) r hr word) := by
  rw [← decodeGrid_encodeSamples r hr word t G hc label hp ha]
  exact decode_mem_gridWords _ _
include hr in
/-- A bounded catalog can be fixed *before* quantifying over all tags,
sampled sets, and sampled labels. No injectivity of the word decoder is assumed. -/
theorem exists_grid_catalog (M K : ℕ) :
    ∃ catalog : Finset W, catalog.card ≤ T * (M + 1) ^ (2 * K * H) ∧
      ∀ t (G : Fin (r t) → Finset ℕ), (∀ i, (G i).card = K) → ∀ label : (∀ i, G i → ℕ),
        (∀ i (p : G i), (p : ℕ) ≤ M) → (∀ i p, label i p ≤ M) →
          word t (fun i => sampleGraph (G i) (label i)) ∈ catalog :=
  ⟨gridWords (decodeGrid (N := M + 1) (K := K) r hr word), card_gridWords_le _,
    fun t G hc label hp ha => sampleWord_mem_gridWords r hr word t G hc label hp ha⟩
end Decode

section Size

/-- Explicit exponential budget before absorbing the logarithm. -/
theorem card_enc_le_exp_of_bounds {N K H T : ℕ} {L u v : ℝ} (hL : 0 < L)
    (hN : (N : ℝ) ≤ L ^ u) (hT : (T : ℝ) ≤ L ^ v) :
    (Fintype.card (Enc N K H T) : ℝ) ≤ Real.exp ((v + 2 * K * H * u) * Real.log L) := by
  calc
    _ = (T : ℝ) * (N : ℝ) ^ (2 * K * H) := by simp only [card_enc, Nat.cast_mul, Nat.cast_pow]
    _ ≤ L ^ v * (L ^ u) ^ (2 * K * H) := by gcongr
    _ = _ := by
      rw [← Real.rpow_mul_natCast hL.le, ← Real.rpow_add hL, Real.rpow_def_of_pos hL]
      congr 1
      push_cast
      ring

/-- For fixed polynomial alphabet/tag budgets, *any* strict exponent gap
`s < t` absorbs the logarithmic cost per sample. The onset does not depend
on `N`, `K` or `T`. -/
theorem eventually_card_enc_le_exp (H : ℕ) {s t u v : ℝ}
    (hs : 0 ≤ s) (hst : s < t) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ∀ᶠ L : ℝ in atTop, ∀ N K T : ℕ, (N : ℝ) ≤ L ^ u → (T : ℝ) ≤ L ^ v → (K : ℝ) ≤ L ^ s →
      (Fintype.card (Enc N K H T) : ℝ) ≤ Real.exp (L ^ t) := by
  have hlog := ((isLittleO_log_rpow_atTop (sub_pos.mpr hst)).const_mul_left
    (v + 2 * H * u)).bound (c := 1) one_pos
  filter_upwards [eventually_ge_atTop (1 : ℝ), hlog] with L hL hb N K T hN hT hK
  have h0 : 0 < L := zero_lt_one.trans_le hL
  have hLs := Real.one_le_rpow hL hs
  have hsmall : (v + 2 * H * u) * Real.log L ≤ L ^ (t - s) :=
    (Real.le_norm_self _).trans (by
      simpa only [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg h0.le _)] using hb)
  have hcoeff : v + 2 * K * H * u ≤ (v + 2 * H * u) * L ^ s := by
    nlinarith only [mul_le_mul_of_nonneg_left hLs hv,
      mul_le_mul_of_nonneg_left hK (show 0 ≤ 2 * H * u by positivity)]
  refine (card_enc_le_exp_of_bounds h0 hN hT).trans (Real.exp_le_exp.mpr ?_)
  calc
    _ ≤ ((v + 2 * H * u) * L ^ s) * Real.log L :=
      mul_le_mul_of_nonneg_right hcoeff (Real.log_nonneg hL)
    _ = ((v + 2 * H * u) * Real.log L) * L ^ s := by ring
    _ ≤ L ^ (t - s) * L ^ s := mul_le_mul_of_nonneg_right hsmall (Real.rpow_nonneg h0.le s)
    _ = L ^ t := by rw [← Real.rpow_add h0, sub_add_cancel]

private theorem fields_base_le (M C : ℕ) : M ^ C + 1 ≤ (M + 2) ^ (C + 1) := by
  calc
    M ^ C + 1 ≤ (M + 2) ^ C + (M + 2) ^ C :=
      add_le_add (Nat.pow_le_pow_left (by omega) _) (Nat.one_le_pow _ _ (by omega))
    _ = (M + 2) ^ C * 2 := by omega
    _ ≤ (M + 2) ^ (C + 1) := by rw [pow_succ]; exact Nat.mul_le_mul_left _ (by omega)

/-- The grid parameters of §§4–5. There are `A` finite choices (e.g. shape
and sign) and `D` numerical metadata fields each `≤ M^C`. The bound is uniform
in all smaller tag ranges, lengths `M`, and sample sizes `K`. -/
theorem eventually_card_enc_grid (B : ℝ) (H A C D : ℕ) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    ∀ᶠ L : ℝ in atTop, ∀ M K T : ℕ, (M : ℝ) ≤ 2 * L ^ (1.1 * B) → T ≤ A * (M ^ C + 1) ^ D →
      (K : ℝ) ≤ L ^ s → (Fintype.card (Enc (M + 1) K H T) : ℝ) ≤ Real.exp (L ^ t) := by
  let b := max 0 (1.1 * B)
  let u := b + 1
  let d := (C + 1) * D
  let v := 1 + u * d
  have hb : 0 ≤ b := le_max_left _ _
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hv : 0 ≤ v := by dsimp [v]; positivity
  filter_upwards [eventually_ge_atTop (4 : ℝ), eventually_ge_atTop (A : ℝ),
    eventually_card_enc_le_exp H hs hst hu hv] with L h4 hA h M K T hM hT hK
  have h1 : 1 ≤ L := by linarith
  have h0 : 0 < L := by linarith
  have hbase : (M : ℝ) + 2 ≤ L ^ u := by
    rw [show u = b + 1 from rfl, Real.rpow_add h0, Real.rpow_one]
    have hm := Real.rpow_le_rpow_of_exponent_le h1 (show 1.1 * B ≤ b from le_max_right _ _)
    nlinarith only [hM, hm, Real.one_le_rpow h1 hb,
      mul_le_mul_of_nonneg_left h4 (Real.rpow_nonneg h0.le b)]
  apply h (M + 1) K T _ _ hK
  · push_cast; linarith only [hbase]
  · have ht : T ≤ A * (M + 2) ^ d := hT.trans (by
      rw [show d = (C + 1) * D from rfl, pow_mul]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (fields_base_le M C) D))
    calc
      (T : ℝ) ≤ (A : ℝ) * ((M : ℝ) + 2) ^ d := by exact_mod_cast ht
      _ ≤ L * (L ^ u) ^ d := by gcongr
      _ = L ^ v := by rw [show v = 1 + u * d from rfl, Real.rpow_add h0 1 (u * d),
        Real.rpow_one, Real.rpow_mul_natCast h0.le]

universe w

/-- Floor samples with a general exponent. Both the word type and decoder are
quantified *inside* the eventuality; neither affects the threshold. -/
theorem eventually_card_gridWords_floor (B : ℝ) (H A C D : ℕ) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    ∀ᶠ L : ℝ in atTop, ∀ M T : ℕ, (M : ℝ) ≤ 2 * L ^ (1.1 * B) → T ≤ A * (M ^ C + 1) ^ D →
      ∀ {W : Type w} (decode : Enc (M + 1) ⌊L ^ s⌋₊ H T → W),
        (↑(gridWords decode).card : ℝ) ≤ Real.exp (L ^ t) := by
  filter_upwards [eventually_ge_atTop (0 : ℝ), eventually_card_enc_grid B H A C D hs hst]
    with L h0 h M T hM hT W decode
  exact (Nat.cast_le.mpr (card_gridWords_le_card_enc decode)).trans
    (h M _ T hM hT (Nat.floor_le (Real.rpow_nonneg h0 s)))

/-- The `K = ⌊√L⌋`, `exp(L^0.6)` catalog. -/
theorem eventually_card_gridWords_sqrt (B : ℝ) (H A C D : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ M T : ℕ, (M : ℝ) ≤ 2 * L ^ (1.1 * B) → T ≤ A * (M ^ C + 1) ^ D →
      ∀ {W : Type w} (decode : Enc (M + 1) ⌊Real.sqrt L⌋₊ H T → W),
        (↑(gridWords decode).card : ℝ) ≤ Real.exp (L ^ (0.6 : ℝ)) := by
  filter_upwards [eventually_card_enc_grid B H A C D (s := 1 / 2) (t := 0.6)
    (by norm_num) (by norm_num)] with L h M T hM hT W decode
  exact (Nat.cast_le.mpr (card_gridWords_le_card_enc decode)).trans
    (h M _ T hM hT (by rw [← Real.sqrt_eq_rpow]; exact Nat.floor_le (Real.sqrt_nonneg L)))

/-- The smaller `K = ⌊L^0.005⌋`, `exp(L^0.01)` catalog. -/
theorem eventually_card_gridWords_small (B : ℝ) (H A C D : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ M T : ℕ, (M : ℝ) ≤ 2 * L ^ (1.1 * B) → T ≤ A * (M ^ C + 1) ^ D →
      ∀ {W : Type w} (decode : Enc (M + 1) ⌊L ^ (0.005 : ℝ)⌋₊ H T → W),
        (↑(gridWords decode).card : ℝ) ≤ Real.exp (L ^ (0.01 : ℝ)) :=
  eventually_card_gridWords_floor B H A C D (by norm_num) (by norm_num)

/-- One common catalog at `L = log X`: use the ambient capacity `M₀`, not a
union of label-dependent lists. Every actual `M ≤ 2 L^(1.1 B)` satisfies
`M ≤ M₀` by `Nat.le_floor`; with `C ≥ 1`, `M` and any smaller cutoff can
themselves be stored in the bounded tag fields. -/
theorem eventually_card_gridWords_log (B : ℝ) (H A C D : ℕ) :
    ∀ᶠ X : ℝ in atTop, let L := Real.log X; let M₀ := ⌊2 * L ^ (1.1 * B)⌋₊
      ∀ {W : Type w} (decode : Enc (M₀ + 1) ⌊Real.sqrt L⌋₊ H (A * (M₀ ^ C + 1) ^ D) → W),
        (↑(gridWords decode).card : ℝ) ≤ Real.exp (L ^ (0.6 : ℝ)) := by
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop (0 : ℝ)),
    Real.tendsto_log_atTop.eventually (eventually_card_gridWords_sqrt.{w} B H A C D)] with X h0 h
  dsimp only
  intro W decode
  exact h _ _ (Nat.floor_le (mul_nonneg zero_le_two (Real.rpow_nonneg h0 _))) le_rfl decode

/-- For each fixed tag/row decoder, one list works for every admissible length,
tag, grid and labeling of the sampled primes. In particular, the successful
tag and grid may be chosen *after* seeing true scores. No such scores, nor any
labels outside the sampled rows, are arguments to the word constructor. -/
theorem eventually_exists_grid_catalog_log (B : ℝ) (H A C D : ℕ) :
    ∀ᶠ X : ℝ in atTop, let L := Real.log X; let U := ⌊2 * L ^ (1.1 * B)⌋₊
      let T := A * (U ^ C + 1) ^ D
      ∀ {W : Type w} (r : Fin T → ℕ), (∀ t, r t ≤ H) →
        ∀ mk : (t : Fin T) → (Fin (r t) → Finset (ℕ × ℕ)) → W,
        ∃ cat : Finset W, (cat.card : ℝ) ≤ Real.exp (L ^ (0.6 : ℝ)) ∧
          ∀ (M : ℕ), (M : ℝ) ≤ 2 * L ^ (1.1 * B) → ∀ t (G : Fin (r t) → Finset ℕ),
            (∀ i, (G i).card = ⌊Real.sqrt L⌋₊) → ∀ a : (∀ i, G i → ℕ),
            (∀ i (p : G i), (p : ℕ) ≤ M) → (∀ i p, a i p ≤ M) →
            mk t (fun i => sampleGraph (G i) (a i)) ∈ cat := by
  filter_upwards [eventually_card_gridWords_log.{w} B H A C D] with X hx
  dsimp only
  intro W r hr mk
  let U := ⌊2 * (Real.log X) ^ (1.1 * B)⌋₊
  let dec := decodeGrid (N := U + 1) (K := ⌊Real.sqrt (Real.log X)⌋₊) r hr mk
  refine ⟨gridWords dec, hx dec, ?_⟩
  intro M hM t G hc a hp ha
  have hb : M ≤ U := Nat.le_floor hM
  exact sampleWord_mem_gridWords r hr mk t G hc a (fun i p => (hp i p).trans hb)
    (fun i p => (ha i p).trans hb)

end Size
end
end Grid15
