import FormalConjecturesUtil
import Submission.FiniteCertificate
/-!
# Finite existence of convex polygons

This independent module proves the finite-threshold (not sharp-bound) part of the
Erdős–Szekeres theorem. Its main result is
`Erdos107.exists_convex_ngon_threshold`, for every natural number `n`.

The proof has three ingredients:
* `Existence.finitehypergraphRamsey3`: finite two-colour Ramsey for triples, derived
  by induction from the proved off-diagonal graph Ramsey theorem.
* An arbitrary enumeration of the given points, with increasing triples coloured
  by the sign of `Certificate.realDet`. General position rules out zero determinants.
* `Existence.convexIndep_of_homogeneous_orientation`: for each vertex, the chord
  joining its two cyclic neighbours separates it from all other vertices. The
  corresponding closed affine halfspace contains the convex hull of the other
  vertices, but not the vertex itself.

The cases `n < 3` follow by taking subsets. No coordinate projection, conjectural
sharp bound, or numerical certificate is used. The certificate module is imported
only for its definition of the real determinant.
-/
open EuclideanGeometry
namespace Erdos107.Existence
open Certificate

/- Finite Ramsey for triples. -/

private def Ramsey3 (N s t : ℕ) : Prop :=
  ∀ {m : ℕ} (c : Finset (Fin m) → Bool) (V : Finset (Fin m)), N ≤ V.card →
    (∃ S ⊆ V, S.card = s ∧ ∀ e ⊆ S, e.card = 3 → c e = false) ∨
    (∃ S ⊆ V, S.card = t ∧ ∀ e ⊆ S, e.card = 3 → c e = true)

private lemma mono_insert3 {m : ℕ} {c : Finset (Fin m) → Bool} {b : Bool}
    {S : Finset (Fin m)} {v : Fin m}
    (hS : ∀ e ⊆ S, e.card = 3 → c e = b)
    (hv : ∀ e ⊆ S, e.card = 2 → c (insert v e) = b) :
    ∀ e ⊆ insert v S, e.card = 3 → c e = b := by
  intro e he hc
  by_cases hve : v ∈ e
  · have hsub : e.erase v ⊆ S := by
      intro x hx
      exact (Finset.mem_insert.mp (he (Finset.mem_of_mem_erase hx))).resolve_left
        (Finset.ne_of_mem_erase hx)
    have hcard : (e.erase v).card = 2 := by
      rw [Finset.card_erase_of_mem hve, hc]
    simpa [Finset.insert_erase hve] using hv (e.erase v) hsub hcard
  · apply hS e _ hc
    intro x hx
    exact (Finset.mem_insert.mp (he hx)).resolve_left (by rintro rfl; exact hve hx)

private theorem exists_ramsey3 : ∀ s t : ℕ, ∃ N, Ramsey3 N s t := by
  intro s
  induction s with
  | zero =>
    intro t
    refine ⟨0, ?_⟩
    intro m c V _
    left
    refine ⟨∅, Finset.empty_subset _, rfl, ?_⟩
    intro e he hc
    have := Finset.subset_empty.mp he
    simp_all
  | succ s ihs =>
    intro t
    induction t with
    | zero =>
      refine ⟨0, ?_⟩
      intro m c V _
      right
      refine ⟨∅, Finset.empty_subset _, rfl, ?_⟩
      intro e he hc
      have := Finset.subset_empty.mp he
      simp_all
    | succ t iht =>
      obtain ⟨A, hA⟩ := ihs (t + 1)
      obtain ⟨B, hB⟩ := iht
      refine ⟨(A + B).choose A + 1, ?_⟩
      intro m c V hV
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < V.card by omega)
      have hcard : (A + B).choose A ≤ (V.erase v).card := by
        rw [Finset.card_erase_of_mem hv]
        omega
      rcases Combinatorics.Diagonal.hasRamseyProperty_choose A B
          (fun e => c (insert v e)) (V.erase v) hcard with
        ⟨T, hT, hTc, hTm⟩ | ⟨T, hT, hTc, hTm⟩
      · rcases hA c T hTc.ge with ⟨S, hS, hSc, hSm⟩ | ⟨S, hS, hSc, hSm⟩
        · left
          have hvS : v ∉ S := fun h => Finset.notMem_erase v V (hT (hS h))
          refine ⟨insert v S, Finset.insert_subset hv (hS.trans (hT.trans
            (Finset.erase_subset _ _))), ?_, ?_⟩
          · rw [Finset.card_insert_of_notMem hvS, hSc]
          · exact mono_insert3 hSm (fun e he hc => hTm e (he.trans hS) hc)
        · exact Or.inr ⟨S, hS.trans (hT.trans (Finset.erase_subset _ _)), hSc, hSm⟩
      · rcases hB c T hTc.ge with ⟨S, hS, hSc, hSm⟩ | ⟨S, hS, hSc, hSm⟩
        · exact Or.inl ⟨S, hS.trans (hT.trans (Finset.erase_subset _ _)), hSc, hSm⟩
        · right
          have hvS : v ∉ S := fun h => Finset.notMem_erase v V (hT (hS h))
          refine ⟨insert v S, Finset.insert_subset hv (hS.trans (hT.trans
            (Finset.erase_subset _ _))), ?_, ?_⟩
          · rw [Finset.card_insert_of_notMem hvS, hSc]
          · exact mono_insert3 hSm (fun e he hc => hTm e (he.trans hS) hc)

/-- Finite Ramsey for two-colourings of triples. No estimate for the threshold is asserted. -/
theorem finitehypergraphRamsey3 (n : ℕ) : ∃ N : ℕ,
    ∀ c : Finset (Fin N) → Bool, ∃ S : Finset (Fin N), S.card = n ∧
      ∃ b : Bool, ∀ e ⊆ S, e.card = 3 → c e = b := by
  obtain ⟨N, hN⟩ := exists_ramsey3 n n
  refine ⟨N, fun c => ?_⟩
  rcases hN c Finset.univ (by simp) with ⟨S, _, hc, hm⟩ | ⟨S, _, hc, hm⟩
  · exact ⟨S, hc, false, hm⟩
  · exact ⟨S, hc, true, hm⟩

/- Geometric separation. -/

lemma realDet_cycle (a b c : ℝ²) : realDet a b c = realDet b c a := by
  unfold realDet
  ring

lemma realDet_swap (a b c : ℝ²) : realDet a c b = -realDet a b c := by
  unfold realDet
  ring

lemma realDet_combo (u v x y : ℝ²) {a b : ℝ} (h : a + b = 1) :
    realDet u v (a • x + b • y) = a * realDet u v x + b * realDet u v y := by
  have hb : b = 1 - a := by linarith
  rw [hb]
  simp only [realDet, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

lemma convex_det_halfspace (σ : ℝ) (u v : ℝ²) :
    Convex ℝ {x : ℝ² | 0 ≤ σ * realDet u v x} := by
  intro x hx y hy a b ha hb hab
  change 0 ≤ σ * realDet u v (a • x + b • y)
  rw [realDet_combo u v x y hab]
  calc
    0 ≤ a * (σ * realDet u v x) + b * (σ * realDet u v y) :=
      add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
    _ = σ * (a * realDet u v x + b * realDet u v y) := by ring

lemma collinear_of_realDet_eq_zero {a b c : ℝ²} (hab : a ≠ b)
    (h : realDet a b c = 0) : Collinear ℝ ({a, b, c} : Set ℝ²) := by
  have hv : b 0 - a 0 ≠ 0 ∨ b 1 - a 1 ≠ 0 := by
    by_contra h'
    push Not at h'
    apply hab
    apply PiLp.ext
    intro i
    fin_cases i <;> norm_num <;> rcases h' with ⟨h0, h1⟩ <;> linarith
  have hc : ∃ r : ℝ, c = r • (b - a) +ᵥ a := by
    rcases hv with hv | hv
    · refine ⟨(c 0 - a 0) / (b 0 - a 0), ?_⟩
      apply PiLp.ext
      intro i
      fin_cases i <;>
        norm_num [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      · field_simp [hv]
        ring
      · field_simp [hv]
        dsimp [realDet] at h
        nlinarith [h]
    · refine ⟨(c 1 - a 1) / (b 1 - a 1), ?_⟩
      apply PiLp.ext
      intro i
      fin_cases i <;>
        norm_num [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      · field_simp [hv]
        dsimp [realDet] at h
        nlinarith [h]
      · field_simp [hv]
        ring
  apply (collinear_iff_of_mem (by simp : a ∈ ({a, b, c} : Set ℝ²))).mpr
  refine ⟨b - a, ?_⟩
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp [vadd_eq_add]⟩
  · exact hc

/-- A chord separating each point from all the others proves convex independence. -/
lemma convexIndep_of_separating_chords {n : ℕ} (p : Fin n → ℝ²) (σ : ℝ)
    (h : ∀ i, ∃ u v : ℝ², σ * realDet u v (p i) < 0 ∧
      ∀ j, j ≠ i → 0 ≤ σ * realDet u v (p j)) : ConvexIndep (Set.range p) := by
  rintro x ⟨i, rfl⟩ hx
  obtain ⟨u, v, hi, hj⟩ := h i
  have hsub : Set.range p \ {p i} ⊆ {x : ℝ² | 0 ≤ σ * realDet u v x} := by
    rintro y ⟨⟨j, rfl⟩, hji⟩
    apply hj j
    rintro rfl
    exact hji rfl
  exact (not_le_of_gt hi) (convexHull_min hsub (convex_det_halfspace σ u v) hx)

/-- All increasing triples have one strict orientation, so the points are convex independent.
The chord joining the cyclic neighbours of a vertex separates it from the other points. -/
theorem convexIndep_of_homogeneous_orientation {n : ℕ} (hn : 3 ≤ n)
    (p : Fin n → ℝ²) (σ : ℝ)
    (h : ∀ i j k, i < j → j < k → 0 < σ * realDet (p i) (p j) (p k)) :
    ConvexIndep (Set.range p) := by
  apply convexIndep_of_separating_chords p σ
  intro i
  by_cases hi0 : i.val = 0
  · let a : Fin n := ⟨1, by omega⟩
    let b : Fin n := ⟨n - 1, by omega⟩
    have hia : i < a := by simp only [a, Fin.lt_def]; omega
    have hab : a < b := by simp only [a, b, Fin.lt_def]; omega
    refine ⟨p b, p a, ?_, ?_⟩
    · have hp := h i a b hia hab
      have he : σ * realDet (p b) (p a) (p i) =
          -(σ * realDet (p i) (p a) (p b)) := by unfold realDet; ring
      rw [he]
      linarith
    · intro j hji
      by_cases hja : j = a
      · subst j; simp [realDet, mul_comm]
      by_cases hjb : j = b
      · subst j; simp [realDet, mul_comm]
      have haj : a < j := by simp only [a, b, Fin.lt_def, Fin.ext_iff] at *; omega
      have hjb' : j < b := by simp only [a, b, Fin.lt_def, Fin.ext_iff] at *; omega
      have hp := (h a j b haj hjb').le
      convert hp using 1 <;> first | rfl | (unfold realDet; ring)
  by_cases hil : i.val = n - 1
  · let a : Fin n := ⟨0, by omega⟩
    let b : Fin n := ⟨n - 2, by omega⟩
    have hab : a < b := by simp only [a, b, Fin.lt_def]; omega
    have hbi : b < i := by simp only [b, Fin.lt_def]; omega
    refine ⟨p b, p a, ?_, ?_⟩
    · have hp := h a b i hab hbi
      have he : σ * realDet (p b) (p a) (p i) =
          -(σ * realDet (p a) (p b) (p i)) := by unfold realDet; ring
      rw [he]
      linarith
    · intro j hji
      by_cases hja : j = a
      · subst j; simp [realDet, mul_comm]
      by_cases hjb : j = b
      · subst j; simp [realDet, mul_comm]
      have haj : a < j := by simp only [a, b, Fin.lt_def, Fin.ext_iff] at *; omega
      have hjb' : j < b := by simp only [a, b, Fin.lt_def, Fin.ext_iff] at *; omega
      have hp := (h a j b haj hjb').le
      convert hp using 1 <;> first | rfl | (unfold realDet; ring)
  · let a : Fin n := ⟨i.val - 1, by omega⟩
    let b : Fin n := ⟨i.val + 1, by omega⟩
    have hai : a < i := by simp only [a, Fin.lt_def]; omega
    have hib : i < b := by simp only [b, Fin.lt_def]; omega
    refine ⟨p a, p b, ?_, ?_⟩
    · have hp := h a i b hai hib
      rw [realDet_swap, mul_neg]
      linarith
    · intro j hji
      by_cases hja : j = a
      · subst j; simp [realDet, mul_comm]
      by_cases hjb : j = b
      · subst j; simp [realDet, mul_comm]
      rcases lt_or_gt_of_ne hji with hj | hj
      · have hja' : j < a := by simp only [a, b, Fin.lt_def, Fin.ext_iff] at *; omega
        have hp := (h j a b hja' (hai.trans hib)).le
        convert hp using 1 <;> first | rfl | (unfold realDet; ring)
      · have hbj : b < j := by simp only [a, b, Fin.lt_def, Fin.ext_iff] at *; omega
        exact (h a b j (hai.trans hib) hbj).le

/- Orientation colouring and taking subsets. -/

/-- A triple is coloured by the determinant of its increasing enumeration. The existential
form avoids choosing an enumeration for sets of other cardinalities. -/
noncomputable def tripleColor {N : ℕ} (p : Fin N → ℝ²) (e : Finset (Fin N)) : Bool := by
  classical
  exact decide (∃ i ∈ e, ∃ j ∈ e, ∃ k ∈ e,
    i < j ∧ j < k ∧ 0 < realDet (p i) (p j) (p k))

lemma tripleColor_triple {N : ℕ} (p : Fin N → ℝ²) {i j k : Fin N}
    (hij : i < j) (hjk : j < k) :
    tripleColor p {i, j, k} = decide (0 < realDet (p i) (p j) (p k)) := by
  classical
  unfold tripleColor
  apply Bool.decide_congr
  constructor
  · rintro ⟨a, ha, b, hb, c, hc, hab, hbc, hd⟩
    have he : a = i ∧ b = j ∧ c = k := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc
      rcases ha with rfl | rfl | rfl <;>
        rcases hb with rfl | rfl | rfl <;>
        rcases hc with rfl | rfl | rfl <;> try omega
    rcases he with ⟨rfl, rfl, rfl⟩
    exact hd
  · intro hd
    exact ⟨i, by simp, j, by simp, k, by simp, hij, hjk, hd⟩

lemma hasConvexNGon_mono {m n : ℕ} {P : Set ℝ²} (hmn : m ≤ n)
    (h : HasConvexNGon n P) : HasConvexNGon m P := by
  classical
  obtain ⟨S, hSc, hSP, hconv⟩ := h
  obtain ⟨T, hTS, hTc⟩ := Finset.exists_subset_card_eq (hSc ▸ hmn)
  refine ⟨T, hTc, (Finset.coe_subset.mpr hTS).trans hSP, ?_⟩
  intro a ha hac
  apply hconv a (hTS ha)
  apply convexHull_mono _ hac
  intro x hx
  exact ⟨hTS hx.1, hx.2⟩

end Erdos107.Existence

namespace Erdos107
open Certificate Existence

/-- The finite-threshold part of the Erdős–Szekeres theorem for `n ≥ 3`.
This is an existence theorem only, not the conjectured sharp bound. -/
theorem exists_convex_ngon_threshold_ge_three (n : ℕ) (hn : 3 ≤ n) :
    ∃ N : ℕ, ∀ pts : Finset ℝ², pts.card = N →
      NonTrilinear (pts : Set ℝ²) → HasConvexNGon n (pts : Set ℝ²) := by
  classical
  obtain ⟨N, hN⟩ := finitehypergraphRamsey3 n
  refine ⟨N, ?_⟩
  intro pts hc hgp
  subst N
  let p : Fin pts.card → ℝ² := fun i => (pts.equivFin.symm i).val
  have hp : Function.Injective p := Subtype.val_injective.comp pts.equivFin.symm.injective
  have hp_mem : ∀ i, p i ∈ pts := fun i => (pts.equivFin.symm i).property
  obtain ⟨S, hS, b, hb⟩ := hN (tripleColor p)
  let f : Fin n ↪o Fin pts.card := S.orderEmbOfFin hS
  let q : Fin n → ℝ² := fun i => p (f i)
  have hq : Function.Injective q := hp.comp f.injective
  have hcol : ∀ i j k, i < j → j < k →
      decide (0 < realDet (q i) (q j) (q k)) = b := by
    intro i j k hij hjk
    have hij' := f.strictMono hij
    have hjk' := f.strictMono hjk
    change decide (0 < realDet (p (f i)) (p (f j)) (p (f k))) = b
    rw [← tripleColor_triple p hij' hjk']
    apply hb
    · simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨S.orderEmbOfFin_mem hS i, S.orderEmbOfFin_mem hS j,
        S.orderEmbOfFin_mem hS k⟩
    · simp [Finset.card_insert_of_notMem, hij'.ne, hjk'.ne, (hij'.trans hjk').ne]
  have hne : ∀ i j k, i < j → j < k → realDet (q i) (q j) (q k) ≠ 0 := by
    intro i j k hij hjk hz
    have hij' : q i ≠ q j := fun he => hij.ne (hq he)
    have hjk' : q j ≠ q k := fun he => hjk.ne (hq he)
    have hik' : q i ≠ q k := fun he => (hij.trans hjk).ne (hq he)
    exact hgp (hp_mem (f i)) (hp_mem (f j)) (hp_mem (f k)) hij' hjk' hik'
      (collinear_of_realDet_eq_zero hij' hz)
  have hhom : ∃ σ : ℝ, ∀ i j k, i < j → j < k →
      0 < σ * realDet (q i) (q j) (q k) := by
    cases b with
    | false =>
      refine ⟨-1, ?_⟩
      intro i j k hij hjk
      have hle : ¬0 < realDet (q i) (q j) (q k) :=
        of_decide_eq_false (hcol i j k hij hjk)
      have hzero := hne i j k hij hjk
      have hlt : realDet (q i) (q j) (q k) < 0 := lt_of_le_of_ne (le_of_not_gt hle) hzero
      linarith
    | true =>
      refine ⟨1, ?_⟩
      intro i j k hij hjk
      simpa using (of_decide_eq_true (hcol i j k hij hjk))
  obtain ⟨σ, hσ⟩ := hhom
  refine ⟨Finset.univ.image q, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hq]
    simp
  · intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact hp_mem (f i)
  · simpa only [Finset.coe_image, Finset.coe_univ, Set.image_univ] using
      convexIndep_of_homogeneous_orientation hn q σ hσ

/-- Every polygon size has some finite forcing threshold. The cases below three follow
by taking subsets of a convex-independent triple. No sharp numerical value is claimed. -/
theorem exists_convex_ngon_threshold (n : ℕ) :
    ∃ N : ℕ, ∀ pts : Finset ℝ², pts.card = N →
      NonTrilinear (pts : Set ℝ²) → HasConvexNGon n (pts : Set ℝ²) := by
  obtain ⟨N, hN⟩ := exists_convex_ngon_threshold_ge_three (max n 3) (le_max_right _ _)
  exact ⟨N, fun pts hc hgp => hasConvexNGon_mono (le_max_left _ _) (hN pts hc hgp)⟩

end Erdos107
