import Submission.TorusCellCatalog
import Submission.TorusScalarCatalog

/-!
# Through-cell catalogs for torus vector words

We transpose a finite product of coordinate word catalogs to put time first,
and zip tracks at matching times. All coordinates must pass through their
specified cells at the **same** anchor time. In the repeated-cell catalog the
rational approximants can be enumerated independently in each coordinate.
The catalogs need not enforce that all the tracks in a word have the same
realization; this only enlarges the finite covers.
-/

namespace Torus138

noncomputable section

section WordCats

variable {T I A B : Type*}

/-- Choose one time word per coordinate, then transpose to a vector time word. -/
def tensorWordCats [Fintype I] (c : I → Finset (T → A)) : Finset (T → I → A) := by
  classical
  exact (Fintype.piFinset c).map (Equiv.piComm (fun (_ : I) (_ : T) => A)).toEmbedding

theorem mem_tensorWordCats [Fintype I] {c : I → Finset (T → A)} {w : T → I → A}
    (hw : ∀ i, (fun t => w t i) ∈ c i) : w ∈ tensorWordCats c := by
  classical
  exact Finset.mem_map.mpr ⟨fun i t => w t i, Fintype.mem_piFinset.mpr hw, rfl⟩

theorem card_tensorWordCats [Fintype I] (c : I → Finset (T → A)) :
    (tensorWordCats c).card = ∏ i, (c i).card := by
  classical
  simp only [tensorWordCats, Finset.card_map, Fintype.card_piFinset]

theorem card_tensorWordCats_le [Fintype I] (c : I → Finset (T → A)) (n : ℕ)
    (hc : ∀ i, (c i).card ≤ n) : (tensorWordCats c).card ≤ n ^ Fintype.card I := by
  rw [card_tensorWordCats]
  exact Finset.prod_le_pow_card _ _ _ fun i _ => hc i

/-- Pair two independently selected words, keeping their common time index. -/
def zipWordCats (a : Finset (T → A)) (b : Finset (T → B)) : Finset (T → A × B) :=
  (a ×ˢ b).map (Equiv.arrowProdEquivProdArrow T (fun _ => A) (fun _ => B)).symm.toEmbedding

theorem mem_zipWordCats {a : Finset (T → A)} {b : Finset (T → B)}
    {x : T → A} {y : T → B} (hx : x ∈ a) (hy : y ∈ b) :
    (fun t => (x t, y t)) ∈ zipWordCats a b :=
  Finset.mem_map.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, rfl⟩

theorem card_zipWordCats (a : Finset (T → A)) (b : Finset (T → B)) :
    (zipWordCats a b).card = a.card * b.card := by
  simp only [zipWordCats, Finset.card_map, Finset.card_product]

end WordCats

variable {D : ℕ} {J L : Type*}

/-- Raw time word of vector-valued coarse cells. -/
def mword (k Q : ℕ) (u β : Fin D → ℝ) (t : Fin k) (i : Fin D) : ℤ :=
  cellWord1 k Q (u i) (β i) t

/-- Raw time word of vector-valued labels for the orbit multiplied by `q`. -/
def sword (k q : ℕ) (σ : ℝ → L) (u β : Fin D → ℝ) (t : Fin k) (i : Fin D) : L :=
  σ (Int.fract ((q : ℝ) * Int.fract (u i + (t.val : ℝ) * β i)))

/-- The slope certificate needed for the repeated-cell bound. -/
def CatalogSlope (k Q : ℕ) (β : Fin D → ℝ) : Prop :=
  ∃ h : ℕ, h < k ∧ ∃ znum : Fin D → ℤ, ∀ i,
    0 ≤ znum i ∧ znum i ≤ (h : ℤ) ∧ |(Q : ℝ) * (β i - (znum i : ℝ) / h)| ≤ 1

/-- One coordinate, allowing every pair of numerator and denominator up to `k`.
Including zero denominators is harmless and avoids any division side conditions. -/
private def repeatOne {k : ℕ} (Q : ℕ) (m : ℤ) (t₀ : Fin k) : Finset (Fin k → ℤ) := by
  classical
  exact (Finset.univ : Finset (Fin (k + 1) × Fin (k + 1))).biUnion fun p =>
    cellCatalog1 k Q m t₀ ((p.1.val : ℝ) / p.2.val)

private theorem mem_repeatOne {k Q : ℕ} {m n : ℤ} {t₀ : Fin k} {u β : ℝ} {h : ℕ}
    (hm : cellWord1 k Q u β t₀ = m) (hh : h < k) (hn₀ : 0 ≤ n) (hn : n ≤ (h : ℤ))
    (hβ : |(Q : ℝ) * (β - (n : ℝ) / h)| ≤ 1) : cellWord1 k Q u β ∈ repeatOne Q m t₀ := by
  classical
  let p : Fin (k + 1) × Fin (k + 1) := (⟨n.toNat, by omega⟩, ⟨h, by omega⟩)
  refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, mem_cellCatalog1 hm ?_⟩
  have hnR : (n.toNat : ℝ) = (n : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hn₀
  change |(Q : ℝ) * (β - (n.toNat : ℝ) / h)| ≤ 1
  rwa [hnR]

private theorem card_repeatOne {k : ℕ} (Q : ℕ) (m : ℤ) (t₀ : Fin k) :
    (repeatOne Q m t₀).card ≤ (k + 2) ^ 8 := by
  classical
  calc
    _ ≤ (Finset.univ : Finset (Fin (k + 1) × Fin (k + 1))).card * (k + 2) ^ 6 :=
      Finset.card_biUnion_le_card_mul _ _ _ fun p _ =>
        card_cellCatalog1 k Q m t₀ ((p.1.val : ℝ) / p.2.val)
    _ = ((k + 1) * (k + 1)) * (k + 2) ^ 6 := by simp
    _ ≤ ((k + 2) * (k + 2)) * (k + 2) ^ 6 := by gcongr <;> omega
    _ = _ := by ring

variable [Fintype J]

/-- Union over a shared anchor time, followed by an independent choice of label tracks. -/
private def throughCatalog {k : ℕ} (c : Fin k → Fin D → Finset (Fin k → ℤ))
    (z : J → ℝ) (σ : ℝ → L) : Finset (Fin k → (Fin D → ℤ) × (Fin D → L)) := by
  classical
  exact zipWordCats (Finset.univ.biUnion fun t₀ => tensorWordCats (c t₀))
    (tensorWordCats fun _ : Fin D => thresholdCatalog1 k z σ)

private theorem mem_throughCatalog {k Q : ℕ} {c : Fin k → Fin D → Finset (Fin k → ℤ)}
    {z : J → ℝ} {σ : ℝ → L} {u β : Fin D → ℝ} (hσ : ThresholdDetermines z σ) (q : ℕ)
    (hm : ∃ t₀, ∀ i, cellWord1 k Q (u i) (β i) ∈ c t₀ i) :
    (fun t => (mword k Q u β t, sword k q σ u β t)) ∈ throughCatalog c z σ := by
  classical
  apply mem_zipWordCats
  · obtain ⟨t₀, ht₀⟩ := hm
    exact Finset.mem_biUnion.mpr ⟨t₀, Finset.mem_univ _, mem_tensorWordCats ht₀⟩
  · exact mem_tensorWordCats fun i => mem_thresholdCatalog1_natScale hσ q (u i) (β i)

private theorem card_throughCatalog {k : ℕ} (c : Fin k → Fin D → Finset (Fin k → ℤ))
    {z : J → ℝ} {σ : ℝ → L} (hσ : ThresholdDetermines z σ) (n : ℕ)
    (hc : ∀ t₀ i, (c t₀ i).card ≤ n) : (throughCatalog c z σ).card ≤
      k * n ^ D * (k * Fintype.card J + 1) ^ (6 * D) := by
  classical
  rw [throughCatalog, card_zipWordCats]
  apply Nat.mul_le_mul
  · calc
      _ ≤ (Finset.univ : Finset (Fin k)).card * n ^ D :=
        Finset.card_biUnion_le_card_mul _ _ _ fun t₀ _ => by
          simpa only [Fintype.card_fin] using card_tensorWordCats_le (c t₀) n (hc t₀)
      _ = _ := by simp
  · simpa only [Fintype.card_fin, ← pow_mul] using
      card_tensorWordCats_le (fun _ : Fin D => thresholdCatalog1 k z σ)
        ((k * Fintype.card J + 1) ^ 6) (fun _ => card_thresholdCatalog1_le_poly k hσ)

/-- Catalog of cell/label words through `mstar` at some observed time. -/
def catAny (k Q : ℕ) (mstar : Fin D → ℤ) (z : J → ℝ) (σ : ℝ → L) :
    Finset (Fin k → (Fin D → ℤ) × (Fin D → L)) :=
  throughCatalog (fun t₀ i => cellCatalogAny1 k Q (mstar i) t₀) z σ

/-- All through-cell words are covered, without restrictions on intercept, slope, or scale. -/
theorem mem_catAny {k Q : ℕ} {mstar : Fin D → ℤ} {z : J → ℝ} {σ : ℝ → L}
    {u β : Fin D → ℝ} (hσ : ThresholdDetermines z σ) (q : ℕ)
    (hm : ∃ t, mword k Q u β t = mstar) :
    (fun t => (mword k Q u β t, sword k q σ u β t)) ∈ catAny k Q mstar z σ := by
  apply mem_throughCatalog hσ q
  obtain ⟨t₀, ht₀⟩ := hm
  exact ⟨t₀, fun i => mem_cellCatalogAny1 (congrFun ht₀ i)⟩

theorem card_catAny (k Q : ℕ) (mstar : Fin D → ℤ) {z : J → ℝ} {σ : ℝ → L}
    (hσ : ThresholdDetermines z σ) (hQ : 0 < Q) : (catAny k Q mstar z σ).card ≤
      k * (Q * (k + 2) ^ 6) ^ D * (k * Fintype.card J + 1) ^ (6 * D) :=
  card_throughCatalog _ hσ _ fun t₀ i => card_cellCatalogAny1_of_pos k Q (mstar i) t₀ hQ

/-- Catalog for a slope with a repeated-cell certificate. Each coordinate independently
chooses one of the small rational approximants; the anchor time is still shared. -/
def catRepeat (k Q : ℕ) (mstar : Fin D → ℤ) (z : J → ℝ) (σ : ℝ → L) :
    Finset (Fin k → (Fin D → ℤ) × (Fin D → L)) :=
  throughCatalog (fun t₀ i => repeatOne Q (mstar i) t₀) z σ

/-- A short-denominator certificate suffices; membership does not also require proving
that a repetition actually occurs. -/
theorem mem_catRepeat {k Q : ℕ} {mstar : Fin D → ℤ} {z : J → ℝ} {σ : ℝ → L}
    {u β : Fin D → ℝ} (hσ : ThresholdDetermines z σ) (q : ℕ)
    (hm : ∃ t, mword k Q u β t = mstar) (hnear : CatalogSlope k Q β) :
    (fun t => (mword k Q u β t, sword k q σ u β t)) ∈ catRepeat k Q mstar z σ := by
  apply mem_throughCatalog hσ q
  obtain ⟨h, hh, num, hn⟩ := hnear
  obtain ⟨t₀, ht₀⟩ := hm
  exact ⟨t₀, fun i => mem_repeatOne (congrFun ht₀ i) hh (hn i).1 (hn i).2.1 (hn i).2.2⟩

theorem card_catRepeat (k Q : ℕ) (mstar : Fin D → ℤ) {z : J → ℝ} {σ : ℝ → L}
    (hσ : ThresholdDetermines z σ) : (catRepeat k Q mstar z σ).card ≤
      k * (k + 2) ^ (8 * D) * (k * Fintype.card J + 1) ^ (6 * D) := by
  simpa only [catRepeat, ← pow_mul] using
    card_throughCatalog (fun t₀ i => repeatOne Q (mstar i) t₀) hσ ((k + 2) ^ 8)
      (fun t₀ i => card_repeatOne Q (mstar i) t₀)

/-- Attach an independently chosen bounded quadratic floor word to a repeated-cell word. -/
def catFlat (k Q G : ℕ) (mstar : Fin D → ℤ) (z : J → ℝ) (σ : ℝ → L) :
    Finset (Fin k → ((Fin D → ℤ) × (Fin D → L)) × ℤ) :=
  zipWordCats (catRepeat k Q mstar z σ) (quadraticCatalog k G)

theorem mem_catFlat {k Q G : ℕ} {mstar : Fin D → ℤ} {z : J → ℝ} {σ : ℝ → L}
    {u β : Fin D → ℝ} {v : Fin k → ℤ} (hσ : ThresholdDetermines z σ) (q : ℕ)
    (hm : ∃ t, mword k Q u β t = mstar) (hnear : CatalogSlope k Q β)
    (hv : v ∈ quadraticCatalog k G) :
    (fun t => ((mword k Q u β t, sword k q σ u β t), v t)) ∈ catFlat k Q G mstar z σ :=
  mem_zipWordCats (mem_catRepeat hσ q hm hnear) hv

/-- Direct coverage for a scaled quadratic representation of `v`, with no rewriting of
coefficients or of the joint word required at the call site. -/
theorem mem_catFlat_of_scaled {k Q G : ℕ} {mstar : Fin D → ℤ} {z : J → ℝ} {σ : ℝ → L}
    {u β : Fin D → ℝ} {v : Fin k → ℤ} {A B C e : ℝ} (hσ : ThresholdDetermines z σ) (q : ℕ)
    (hm : ∃ t, mword k Q u β t = mstar) (hnear : CatalogSlope k Q β)
    (hw : ∀ t, v t = ⌊(A + B * (t.val : ℝ) + C * (t.val : ℝ) ^ 2) / e⌋)
    (hb : ∀ t, 0 ≤ v t ∧ v t ≤ (G : ℤ)) :
    (fun t => ((mword k Q u β t, sword k q σ u β t), v t)) ∈ catFlat k Q G mstar z σ :=
  mem_catFlat hσ q hm hnear (mem_quadraticCatalog_of_scaled hw hb)

theorem card_catFlat (k Q G : ℕ) (mstar : Fin D → ℤ) {z : J → ℝ} {σ : ℝ → L}
    (hσ : ThresholdDetermines z σ) : (catFlat k Q G mstar z σ).card ≤
      k * (k + 2) ^ (8 * D) * (k * Fintype.card J + 1) ^ (6 * D) * (k * (G + 2) + 1) ^ 3 := by
  rw [catFlat, card_zipWordCats]
  exact Nat.mul_le_mul (card_catRepeat k Q mstar hσ) (card_quadraticCatalog k G)

end

end Torus138
