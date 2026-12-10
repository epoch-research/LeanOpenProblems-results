import Submission.FlagCapacity713
import Submission.Family713

/-! # Lower bound for each guarded singleton

The two coordinate ranges of the station graph agree, in order, with the label
ranges of `Fano713.J`. A capacity-fold blowup of a family extremizer therefore
avoids the guarded singleton and multiplies the number of edges by `cap k ^ 2`.
-/

noncomputable section
namespace FlagLower
open FlagGraph713 SimpleGraph Finset Filter Topology

/-- Identify the ordered point labels `A,B,C,D,X,Y,Z` with `0,…,6`, and the
line labels `AB,AC,AD,BC,BD,CD,XY,YZ` with `7,…,14`. -/
def jIso : FlagGraph713.J ≃g Fano713.J where
  toEquiv := finSumFinEquiv
  map_rel_iff' := by
    rintro (p|l) (q|m)
    · change Fano713.J.Adj (Fin.castAdd 8 p) (Fin.castAdd 8 q) ↔ False
      decide +revert
    · change Fano713.J.Adj (Fin.castAdd 8 p) (Fin.natAdd 7 m) ↔ side p m
      decide +revert
    · change Fano713.J.Adj (Fin.natAdd 7 l) (Fin.castAdd 8 q) ↔ side q l
      decide +revert
    · change Fano713.J.Adj (Fin.natAdd 7 l) (Fin.natAdd 7 m) ↔ False
      decide +revert

@[simp] theorem jIso_inl (p : Fin 7) : jIso (.inl p) = Fin.castAdd 8 p := rfl
@[simp] theorem jIso_inr (l : Fin 8) : jIso (.inr l) = Fin.natAdd 7 l := rfl

/-- The actual sum type of all point and line labels of the guarded graph. -/
abbrev Vertex (k : ℕ) := GP (CP k) (CL k) (pages k) ⊕ GLine (CL k) (pages k)

/-- Order of the single forbidden graph. -/
def q (k : ℕ) : ℕ := Fintype.card (Vertex k)

/-- The guarded singleton on `Fin` as in the Erdős problem. -/
def HFin (k : ℕ) : SimpleGraph (Fin (q k)) :=
  (H k).map (Fintype.equivFin (Vertex k)).toEmbedding

/-- Relabeling does not change copies or the number of edges. -/
def HIso (k : ℕ) : H k ≃g HFin k := Iso.map (Fintype.equivFin (Vertex k)) (H k)

theorem cap_pos (k : ℕ) : 0 < cap k := Fintype.card_pos_iff.mpr ⟨Sum.inl 0⟩

theorem HFin_isBipartite (k : ℕ) : (HFin k).IsBipartite := by
  apply (colorable_congr (HIso k)).mp
  refine ⟨Coloring.mk (Sum.elim (fun _ ↦ (0 : Fin 2)) (fun _ ↦ 1)) ?_⟩
  rintro (p|l) (q|m) e
  · exact False.elim e
  · exact (by decide : (0 : Fin 2) ≠ 1)
  · exact (by decide : (1 : Fin 2) ≠ 0)
  · exact False.elim e

open scoped Classical

/-- At the hinge tail, the two distinct hinge lines give two distinct edges. -/
theorem HFin_two_edges (k : ℕ) : 2 ≤ (HFin k).edgeFinset.card := by
  rw [← (HIso k).card_edgeFinset_eq]
  let p : Vertex k := .inl (.inl none)
  let line (i : Fin 2) : Vertex k := .inr (.inl (.inr (.inr i)))
  have mem (i : Fin 2) : s(p, line i) ∈ (H k).edgeFinset :=
    mem_edgeFinset.mpr (show (H k).Adj p (line i) from trivial)
  refine one_lt_card.mpr ⟨_, mem 0, _, mem 1, ?_⟩
  simp [line]

/-- A directed edge of the blowup is precisely a base dart and the two
independently chosen fiber coordinates of its endpoints. -/
def blowDartEquiv {V : Type*} (D : SimpleGraph V) (r : ℕ) :
    (blow D r).Dart ≃ (Fin r × Fin r) × D.Dart where
  toFun d := ((d.fst.2, d.snd.2), ⟨(d.fst.1, d.snd.1), d.adj⟩)
  invFun a := ⟨((a.2.fst, a.1.1), (a.2.snd, a.1.2)), a.2.adj⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem blow_edgeFinset_card {V : Type*} [Fintype V] (D : SimpleGraph V)
    [DecidableRel D.Adj] (r : ℕ) :
    (blow D r).edgeFinset.card = r ^ 2 * D.edgeFinset.card := by
  have h : 2 * (blow D r).edgeFinset.card = 2 * (r ^ 2 * D.edgeFinset.card) := by
    rw [← (blow D r).dart_card_eq_twice_card_edges, Fintype.card_congr (blowDartEquiv D r),
      Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, D.dart_card_eq_twice_card_edges]
    ring
  omega

/-- The pointwise transfer works for every base order, including zero. -/
theorem family_le_extremalNumber (k m : ℕ) : cap k ^ 2 * Family713.g m ≤
    extremalNumber (cap k * m) (HFin k) := by
  obtain ⟨D, h4, hJ, hcard⟩ := Family713.extrema m
  have hfree := (free_blow D h4 (hJ.congr_left jIso) k).congr_left (HIso k).symm
  have he := card_edgeFinset_le_extremalNumber hfree
  rwa [blow_edgeFinset_card, hcard, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    mul_comm m (cap k)] at he

/-- The normalized singleton extremal number at order `n`. -/
def norm (k n : ℕ) : ℝ := (extremalNumber n (HFin k) : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ)

/-- The coefficient gained by blowing up the base graph is exactly `√r`. -/
theorem family_norm_le (k m : ℕ) : Real.sqrt (cap k) * Family713.r m ≤ norm k (cap k * m) := by
  by_cases hm : m = 0
  · subst m; simp [Family713.r, norm, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]
  have hm' : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  have hr : (0 : ℝ) < cap k := by exact_mod_cast cap_pos k
  have h : (cap k : ℝ) ^ 2 * (Family713.g m : ℝ) ≤ (extremalNumber (cap k * m) (HFin k) : ℝ) := by
    exact_mod_cast family_le_extremalNumber k m
  have hs : Real.sqrt (cap k) * (cap k : ℝ) ^ (3 / 2 : ℝ) = (cap k : ℝ) ^ 2 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hr]; norm_num
  rw [norm, Family713.r, Nat.cast_mul, Real.mul_rpow hr.le hm'.le, le_div_iff₀ (by positivity)]
  calc
    _ = (Real.sqrt (cap k) * (cap k : ℝ) ^ (3 / 2 : ℝ)) * (Family713.g m : ℝ) := by
      field_simp [ne_of_gt (Real.rpow_pos_of_pos hm' (3 / 2 : ℝ))]
    _ ≤ _ := hs ▸ h

theorem tendsto_peak_orders (k : ℕ) : Tendsto (fun j ↦ cap k * Fano713.nVerts j) atTop atTop :=
  tendsto_atTop_mono (fun j ↦ Nat.le_mul_of_pos_left (Fano713.nVerts j) (cap_pos k)) Fano713.tendsto_nVerts

/-- A convergent pointwise lower bound on the peak subsequence. The singleton
extremal numbers need not themselves converge in this lower-bound theorem. -/
theorem peak_source_tendsto (k : ℕ) : Tendsto (fun j ↦ Real.sqrt (cap k) * Family713.r (Fano713.nVerts j))
    atTop (𝓝 (Real.sqrt (cap k) / 2)) := by
  simpa [div_eq_mul_inv] using Family713.good_peak.const_mul (Real.sqrt (cap k))

/-- Every sub-peak coefficient is eventually strictly exceeded, with no
boundedness assumption on the singleton extremal numbers. -/
theorem eventually_peak_lower (k : ℕ) {c : ℝ} (hc : c < Real.sqrt (cap k) / 2) :
    ∀ᶠ j in atTop, c < norm k (cap k * Fano713.nVerts j) :=
  ((peak_source_tendsto k).eventually_const_lt hc).mono fun j hj ↦ hj.trans_le (family_norm_le k (Fano713.nVerts j))

theorem peak_le_of_tendsto (k : ℕ) {c : ℝ}
    (hc : Tendsto (fun j ↦ norm k (cap k * Fano713.nVerts j)) atTop (𝓝 c)) :
    Real.sqrt (cap k) / 2 ≤ c :=
  le_of_tendsto_of_tendsto' (peak_source_tendsto k) hc (fun j ↦ family_norm_le k (Fano713.nVerts j))

/-- The literal real limsup form, when the sequence is bounded above. -/
theorem peak_le_real_limsup (k : ℕ)
    (hb : atTop.IsBoundedUnder (· ≤ ·) (fun j ↦ norm k (cap k * Fano713.nVerts j))) :
    Real.sqrt (cap k) / 2 ≤ limsup (fun j ↦ norm k (cap k * Fano713.nVerts j)) atTop := by
  apply le_limsup_of_le hb
  intro b hb'
  exact le_of_tendsto (peak_source_tendsto k) (hb'.mono fun j hj ↦ (family_norm_le k _).trans hj)

/-- In the extended reals no boundedness hypothesis is needed, even for the
liminf along the indicated subsequence. -/
theorem peak_le_liminf (k : ℕ) : ((Real.sqrt (cap k) / 2 : ℝ) : EReal) ≤
    liminf (fun j ↦ (norm k (cap k * Fano713.nVerts j) : EReal)) atTop := by
  have ht := EReal.tendsto_coe.mpr (peak_source_tendsto k)
  rw [← ht.liminf_eq]
  exact liminf_le_liminf (.of_forall fun j ↦ EReal.coe_le_coe_iff.mpr (family_norm_le k _))

theorem peak_le_limsup (k : ℕ) : ((Real.sqrt (cap k) / 2 : ℝ) : EReal) ≤
    limsup (fun j ↦ (norm k (cap k * Fano713.nVerts j) : EReal)) atTop :=
  (peak_le_liminf k).trans liminf_le_limsup

/-- Packaged witness for use without the gadget's vertex types or any
assumptions about an upper bound on the singleton extremal number. -/
theorem exists_forbidden (k : ℕ) : ∃ (q : ℕ) (G : SimpleGraph (Fin q)),
    G.IsBipartite ∧ 2 ≤ G.edgeFinset.card ∧
    (∀ m, cap k ^ 2 * Family713.g m ≤ extremalNumber (cap k * m) G) ∧
    ((Real.sqrt (cap k) / 2 : ℝ) : EReal) ≤ limsup (fun j ↦
      (((extremalNumber (cap k * Fano713.nVerts j) G : ℝ) /
        ((cap k * Fano713.nVerts j : ℕ) : ℝ) ^ (3 / 2 : ℝ) : ℝ) : EReal)) atTop :=
  ⟨q k, HFin k, HFin_isBipartite k, HFin_two_edges k, family_le_extremalNumber k, peak_le_limsup k⟩

end FlagLower
