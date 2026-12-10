import Submission.VW.Interface

/-!
# Vandermonde tags for bounded charts

A chart is encoded as a base-`R` integer, cast to `ZMod p`. Its tag evaluates the
polynomial with coefficient vector `v` at that code. When `R^h ≤ p` the code is
injective on valid charts, so fewer than `h` charts can kill any nonzero `v`.
-/

namespace VW.Field

open Finset Polynomial

/-- Little-endian base-`R` encoding, defined on all labels. -/
def chartNat {h : ℕ} (R : ℕ) (γ : Vec h) : ℕ := ∑ i, γ i * R ^ i.val

/-- The evaluation point for the tag of `γ`. -/
def chartCode {h : ℕ} (p R : ℕ) (γ : Vec h) : ZMod p := (chartNat R γ : ZMod p)

private theorem chartNat_eq_fin {h R : ℕ} {γ : Vec h} (hγ : ∀ i, γ i < R) :
    chartNat R γ = (finFunctionFinEquiv (fun i ↦ (⟨γ i, hγ i⟩ : Fin R)) : ℕ) := by
  rw [finFunctionFinEquiv_apply]
  rfl

theorem chartNat_lt {h R : ℕ} {γ : Vec h} (hγ : ∀ i, γ i < R) : chartNat R γ < R ^ h := by
  rw [chartNat_eq_fin hγ]
  exact Fin.isLt _

/-- No collisions, even at the endpoint `R^h = p`. No assumption `1 < R` is needed. -/
theorem chartCode_injOn {p R h : ℕ} (hRp : R ^ h ≤ p) :
    Set.InjOn (chartCode p R) {γ : Vec h | ∀ i, γ i < R} := by
  intro γ hγ δ hδ heq
  have hγp := (chartNat_lt hγ).trans_le hRp
  have hδp := (chartNat_lt hδ).trans_le hRp
  have hc := congrArg ZMod.val heq
  change ((chartNat R γ : ZMod p)).val = ((chartNat R δ : ZMod p)).val at hc
  rw [ZMod.val_natCast_of_lt hγp, ZMod.val_natCast_of_lt hδp,
    chartNat_eq_fin hγ, chartNat_eq_fin hδ] at hc
  have hf := finFunctionFinEquiv.injective (Fin.ext hc)
  exact funext fun i ↦ congrArg Fin.val (congrFun hf i)

/-- The Vandermonde row at `chartCode p R γ`, bundled as a linear functional. -/
noncomputable def tag {h : ℕ} (p R : ℕ) (γ : Vec h) : (Fin h → ZMod p) →ₗ[ZMod p] ZMod p :=
  (leval (chartCode p R γ)).comp (ofFn h)

theorem tag_apply {h : ℕ} (p R : ℕ) (γ : Vec h) (v : Fin h → ZMod p) :
    tag p R γ v = ∑ i, v i * chartCode p R γ ^ i.val := by
  change (ofFn h v).eval (chartCode p R γ) = _
  rw [ofFn_eq_sum_monomial, eval_finsetSum]
  simp only [eval_monomial]

/-- Application form for an affine line in the coordinate space. -/
theorem tag_affine {h : ℕ} (p R : ℕ) (γ : Vec h) (c v : Fin h → ZMod p) (t : ZMod p) :
    tag p R γ (fun i ↦ c i + t * v i) = tag p R γ c + t * tag p R γ v := by
  change tag p R γ (c + t • v) = _
  rw [map_add, map_smul, smul_eq_mul]

/-- Count bad tags on the finite set of labels actually used, not on a multiset
of visits. Their distinct codes are roots of one nonzero polynomial of degree `< h`. -/
theorem card_bad_tags_lt {p R h : ℕ} [Fact p.Prime] (Γ : Finset (Vec h))
    (hΓ : ∀ γ ∈ Γ, ∀ i, γ i < R) (hRp : R ^ h ≤ p) (v : Fin h → ZMod p) (hv : v ≠ 0) :
    (Γ.filter fun γ ↦ tag p R γ v = 0).card < h := by
  let q := ofFn h v
  have hq : q ≠ 0 := (map_ne_zero_iff _ (injective_ofFn h)).mpr hv
  let B := Γ.filter fun γ ↦ tag p R γ v = 0
  have hmaps : Set.MapsTo (chartCode (h := h) p R) (B : Set (Vec h)) (q.roots.toFinset : Set (ZMod p)) := by
    intro γ hγ
    exact Multiset.mem_toFinset.mpr ((mem_roots hq).mpr (mem_filter.mp hγ).2)
  have hinj : Set.InjOn (chartCode p R) (B : Set (Vec h)) :=
    (chartCode_injOn hRp).mono fun γ hγ ↦ hΓ γ (mem_filter.mp hγ).1
  have hh : 1 ≤ h := Nat.one_le_iff_ne_zero.mpr (ne_zero_of_ofFn_ne_zero hq)
  calc
    B.card ≤ q.roots.toFinset.card := card_le_card_of_injOn _ hmaps hinj
    _ ≤ q.roots.card := Multiset.toFinset_card_le _
    _ ≤ q.natDegree := card_roots' q
    _ < h := ofFn_natDegree_lt hh v

theorem card_bad_tags {p R h : ℕ} [Fact p.Prime] (Γ : Finset (Vec h))
    (hΓ : ∀ γ ∈ Γ, ∀ i, γ i < R) (hRp : R ^ h ≤ p) (v : Fin h → ZMod p) (hv : v ≠ 0) :
    (Γ.filter fun γ ↦ tag p R γ v = 0).card ≤ h :=
  (card_bad_tags_lt Γ hΓ hRp v hv).le

/-- All labels with entries in `[0,R)`. -/
def validCharts (h R : ℕ) : Finset (Vec h) := Fintype.piFinset fun _ ↦ range R

@[simp] theorem mem_validCharts {h R : ℕ} {γ : Vec h} : γ ∈ validCharts h R ↔ ∀ i, γ i < R := by
  simp [validCharts, Fintype.mem_piFinset]

theorem card_bad_validCharts {p R h : ℕ} [Fact p.Prime] (hRp : R ^ h ≤ p)
    (v : Fin h → ZMod p) (hv : v ≠ 0) :
    ((validCharts h R).filter fun γ ↦ tag p R γ v = 0).card ≤ h :=
  card_bad_tags _ (fun _ hγ ↦ mem_validCharts.mp hγ) hRp v hv

theorem chart_entry_lt {h p M R n : ℕ} (hR : 0 < R) (i : Fin h) : chart h p M R n i < R := by
  let x := phase p M n (i.val + 1)
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  apply (Nat.floor_lt (mul_nonneg hR'.le (Int.fract_nonneg x))).mpr
  simpa using mul_lt_mul_of_pos_left (Int.fract_lt_one x) hR'

/-- In particular, filter the image of the project's actual `chart` on any
finite set of indices. Repeated occurrences of a chart are counted just once. -/
theorem card_bad_usedCharts {p R h : ℕ} [Fact p.Prime] (M : ℕ) (S : Finset ℕ) (hR : 0 < R)
    (hRp : R ^ h ≤ p) (v : Fin h → ZMod p) (hv : v ≠ 0) :
    ((S.image (chart h p M R)).filter fun γ ↦ tag p R γ v = 0).card ≤ h := by
  apply card_bad_tags _ _ hRp v hv
  intro γ hγ i
  obtain ⟨n, _, rfl⟩ := mem_image.mp hγ
  exact chart_entry_lt hR i

end VW.Field
