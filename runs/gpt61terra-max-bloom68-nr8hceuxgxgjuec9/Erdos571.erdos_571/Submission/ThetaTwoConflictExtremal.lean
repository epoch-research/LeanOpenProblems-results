import Submission.ThetaTwoConflictUpper

/-!
# Fin-labelled and extremal-number forms of the robust theta bound

The extremal number below maximizes over both the host and its symmetric
locally bounded edge-conflict relation.  A proper edge coloring is included
as a special case; it is never assumed to have globally bounded classes.
-/

open Finset SimpleGraph Filter Asymptotics
open scoped Classical

namespace E571ThetaTwoConflict

open E571EdgeConflict

/-- A clean copy is invariant under the existing explicit relabelling of
theta to `Fin`. -/
theorem clean_thetaFin_iff {V : Type*} (G : SimpleGraph V)
    (R : Sym2 V → Sym2 V → Prop) (p : ℕ) :
    CleanCopy (E571ThetaFamily.thetaFin 2 (by decide) p) G R ↔
      CleanCopy (E571ThetaFamily.theta 2 (by decide) p) G R := by
  constructor
  · exact cleanCopy_of_copy (E571ThetaFamily.thetaFinIso 2 (by decide) p).toCopy
  · exact cleanCopy_of_copy (E571ThetaFamily.thetaFinIso 2 (by decide) p).symm.toCopy

/-- The same all-orders bound for the concrete finite-label theta graph. -/
theorem edges_le_rpow_fin {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (R : Sym2 V → Sym2 V → Prop)
    (p q : ℕ) (hp : 0 < p) (hsym : Std.Symm R) (hlocal : LocallyBounded G R q)
    (hfree : ¬ CleanCopy (E571ThetaFamily.thetaFin 2 (by decide) p) G R) :
    (G.edgeFinset.card : ℝ) ≤ (edgeConstant p q : ℝ) *
      (Fintype.card V : ℝ)^(1 + 1/(2 : ℝ)) := by
  apply edges_le_rpow G R p q hp hsym hlocal
  intro h
  exact hfree ((clean_thetaFin_iff G R p).mpr h)

/-- At local bound zero, every ordinary copy is automatically edge-clean.
This checks that the clean-copy interface has the intended zero-conflict
meaning. -/
theorem cleanCopy_of_locally_zero {U V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph U) (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : Sym2 V → Sym2 V → Prop) (hlocal : LocallyBounded G R 0)
    (hcopy : F.IsContained G) : CleanCopy F G R := by
  classical
  obtain ⟨f⟩ := hcopy
  refine ⟨f, ?_⟩
  intro a b c d hab hcd hne hR
  have he : s(f a, f b) ∈ G.edgeSet := (G.mem_edgeSet).mpr (f.toHom.map_adj hab)
  let S := (G.neighborFinset (f c)).filter fun x => R s(f a,f b) s(f c,x)
  have hzero : S.card = 0 := Nat.eq_zero_of_le_zero (hlocal _ he (f c))
  have hmem : f d ∈ S := Finset.mem_filter.mpr
    ⟨(G.mem_neighborFinset _ _).mpr (f.toHom.map_adj hcd), hR⟩
  rw [Finset.card_eq_zero.mp hzero] at hmem
  exact Finset.notMem_empty _ hmem

/-- Hosts for which some symmetric, locally `q`-bounded edge relation has
no clean copy of the actual `Fin`-labelled theta. -/
noncomputable def admissibleHosts (p q n : ℕ) : Finset (SimpleGraph (Fin n)) :=
  univ.filter fun G => ∃ R : Sym2 (Fin n) → Sym2 (Fin n) → Prop,
    Std.Symm R ∧ LocallyBounded G R q ∧
      ¬ CleanCopy (E571ThetaFamily.thetaFin 2 (by decide) p) G R

/-- Robust extremal number: the maximum host edge count, over all admissible
hosts and all admissible relations.  It is zero when there are no hosts. -/
noncomputable def robustExtremal (p q n : ℕ) : ℕ :=
  (admissibleHosts p q n).sup fun G => G.edgeFinset.card

/-- Every admissible graph is counted by the robust extremal number. -/
theorem card_edges_le_robustExtremal (p q n : ℕ) (G : SimpleGraph (Fin n))
    (R : Sym2 (Fin n) → Sym2 (Fin n) → Prop)
    (hsym : Std.Symm R) (hlocal : LocallyBounded G R q)
    (hfree : ¬ CleanCopy (E571ThetaFamily.thetaFin 2 (by decide) p) G R) :
    G.edgeFinset.card ≤ robustExtremal p q n := by
  change G.edgeFinset.card ≤ (admissibleHosts p q n).sup (fun H => H.edgeFinset.card)
  have hmem : G ∈ admissibleHosts p q n :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, R, hsym, hlocal, hfree⟩
  exact Finset.le_sup (f := fun H : SimpleGraph (Fin n) => H.edgeFinset.card) hmem

/-- Pointwise robust extremal-number bound, uniform over all admissible
physical edge relations on each host. -/
theorem robustExtremal_le_rpow (p q : ℕ) (hp : 0 < p) (n : ℕ) :
    (robustExtremal p q n : ℝ) ≤ (edgeConstant p q : ℝ) *
      (n : ℝ)^(1 + 1/(2 : ℝ)) := by
  classical
  by_cases h : (admissibleHosts p q n).Nonempty
  · obtain ⟨G, hG, hmax⟩ := Finset.exists_mem_eq_sup (admissibleHosts p q n) h
      (fun G => G.edgeFinset.card)
    have hprop := (Finset.mem_filter.mp hG).2
    obtain ⟨R, hsym, hlocal, hfree⟩ := hprop
    have hbound := edges_le_rpow_fin G R p q hp hsym hlocal hfree
    have heq : robustExtremal p q n = G.edgeFinset.card := hmax
    rw [heq]
    simpa only [Fintype.card_fin] using hbound
  · have hempty : admissibleHosts p q n = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    have hzero : robustExtremal p q n = 0 := by simp [robustExtremal, hempty]
    rw [hzero, Nat.cast_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- The requested asymptotic upper bound, now for an explicitly defined
maximum over locally bounded edge conflicts. -/
theorem robustExtremal_isBigO (p q : ℕ) (hp : 0 < p) :
    (fun n : ℕ => (robustExtremal p q n : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ)^(1 + 1/(2 : ℝ))) := by
  apply Asymptotics.IsBigO.of_bound (edgeConstant p q : ℝ)
  filter_upwards [] with n
  have h₁ : (0 : ℝ) ≤ (robustExtremal p q n : ℝ) := Nat.cast_nonneg _
  have h₂ : (0 : ℝ) ≤ (n : ℝ)^(1 + 1/(2 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  simpa only [Real.norm_eq_abs, abs_of_nonneg h₁, abs_of_nonneg h₂] using
    robustExtremal_le_rpow p q hp n

/-- The empty conflict relation shows that ordinary theta avoidance is a
special case of the robust extremal problem. -/
theorem ordinary_extremalNumber_le_robustExtremal (p q n : ℕ) :
    SimpleGraph.extremalNumber n (E571ThetaFamily.thetaFin 2 (by decide) p) ≤
      robustExtremal p q n := by
  classical
  have h := (SimpleGraph.extremalNumber_le_iff (V := Fin n)
    (E571ThetaFamily.thetaFin 2 (by decide) p) (robustExtremal p q n)).mpr (by
      intro G _ hfree
      let : DecidableRel G.Adj := fun _ _ => Classical.propDecidable _
      let R : Sym2 (Fin n) → Sym2 (Fin n) → Prop := fun _ _ => False
      have hsym : Std.Symm R := ⟨fun _ _ h => h.elim⟩
      have hlocal : LocallyBounded G R q := by
        intro e he v
        simp [R]
      have hcleanfree : ¬ CleanCopy (E571ThetaFamily.thetaFin 2 (by decide) p) G R := by
        rintro ⟨f, _⟩
        exact hfree ⟨f⟩
      convert! card_edges_le_robustExtremal p q n G R hsym hlocal hcleanfree)
  simpa only [Fintype.card_fin] using h

/-- At `q = 0` the robust extremal number is exactly the ordinary theta
extremal number, for every `p` and `n`. -/
theorem robustExtremal_zero_eq (p n : ℕ) :
    robustExtremal p 0 n =
      SimpleGraph.extremalNumber n (E571ThetaFamily.thetaFin 2 (by decide) p) := by
  classical
  apply Nat.le_antisymm _ (ordinary_extremalNumber_le_robustExtremal p 0 n)
  change (admissibleHosts p 0 n).sup (fun G => G.edgeFinset.card) ≤ _
  apply Finset.sup_le
  intro G hG
  obtain ⟨R, hsym, hlocal, hcleanfree⟩ := (Finset.mem_filter.mp hG).2
  have hfree : (E571ThetaFamily.thetaFin 2 (by decide) p).Free G := by
    intro hc
    exact hcleanfree (cleanCopy_of_locally_zero _ G R hlocal hc)
  have hbound := SimpleGraph.card_edgeFinset_le_extremalNumber hfree
  simpa only [Fintype.card_fin] using hbound

/-- For every `p ≥ 2`, the upper bound is sharp even for the robust
extremal number, because the empty conflict relation permits the classical
four-cycle lower bound. -/
theorem robustExtremal_isTheta (p q : ℕ) (hp : 2 ≤ p) :
    (fun n : ℕ => (robustExtremal p q n : ℝ)) =Θ[atTop]
      (fun n : ℕ => (n : ℝ)^(1 + 1/(2 : ℝ))) := by
  constructor
  · exact robustExtremal_isBigO p q (by omega)
  · have hmono :
        (fun n : ℕ => (SimpleGraph.extremalNumber n
          (E571ThetaFamily.thetaFin 2 (by decide) p) : ℝ)) =O[atTop]
        (fun n : ℕ => (robustExtremal p q n : ℝ)) := by
      apply Asymptotics.isBigO_of_le
      intro n
      have h : (SimpleGraph.extremalNumber n
          (E571ThetaFamily.thetaFin 2 (by decide) p) : ℝ) ≤
          (robustExtremal p q n : ℝ) := by
        exact_mod_cast ordinary_extremalNumber_le_robustExtremal p q n
      simpa [Real.norm_eq_abs] using h
    have hlow := E571ThetaFamily.theta_two_lower_all_p p hp
    norm_num at hlow ⊢
    exact hlow.trans hmono

/-- Properness is only a per-vertex restriction: edges at one vertex have
pairwise distinct colors, with no restriction on distant edges. -/
def ProperEdgeColoring {V C : Type*} (G : SimpleGraph V) (col : Sym2 V → C) : Prop :=
  ∀ v x y, G.Adj v x → G.Adj v y → x ≠ y → col s(v,x) ≠ col s(v,y)

/-- Equality of colors in a proper edge coloring is locally `1`-bounded,
regardless of the global sizes of its color classes. -/
theorem proper_coloring_locally_bounded {V C : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (col : Sym2 V → C)
    (hproper : ProperEdgeColoring G col) :
    LocallyBounded G (fun e f => col e = col f) 1 := by
  classical
  intro e _ v
  apply Finset.card_le_one.mpr
  intro x hx y hy
  have hx' := Finset.mem_filter.mp hx
  have hy' := Finset.mem_filter.mp hy
  by_contra hxy
  have hc : col s(v,x) = col s(v,y) := hx'.2.symm.trans hy'.2
  exact (hproper v x y ((G.mem_neighborFinset v x).mp hx'.1)
    ((G.mem_neighborFinset v y).mp hy'.1) hxy) hc

/-- In particular, every proper edge coloring with no rainbow `θ_{2,p}`
satisfies the explicit robust bound. -/
theorem proper_coloring_edges_le_rpow {V C : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (col : Sym2 V → C) (p : ℕ) (hp : 0 < p)
    (hproper : ProperEdgeColoring G col)
    (hfree : ¬ CleanCopy (E571ThetaFamily.theta 2 (by decide) p) G
      (fun e f => col e = col f)) :
    (G.edgeFinset.card : ℝ) ≤ (edgeConstant p 1 : ℝ) *
      (Fintype.card V : ℝ)^(1 + 1/(2 : ℝ)) := by
  apply edges_le_rpow G (fun e f => col e = col f) p 1 hp
  · exact ⟨fun _ _ h => h.symm⟩
  · exact proper_coloring_locally_bounded G col hproper
  · exact hfree

end E571ThetaTwoConflict
