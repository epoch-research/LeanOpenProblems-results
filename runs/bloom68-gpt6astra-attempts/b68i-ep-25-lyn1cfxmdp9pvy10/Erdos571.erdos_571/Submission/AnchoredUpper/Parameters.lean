import Submission.AnchoredScaffold
import Submission.GoodPaths

/-! # Recursive thresholds and uniform heavy-path scarcity -/

namespace Erdos571Proof
namespace AnchoredUpper

open SimpleGraph
open scoped BigOperators

/-- Successively choose integer thresholds. The predicate at length `l` only
uses the preceding threshold, so there is no circular choice. -/
theorem recursive_thresholds (P : ℕ → ℕ → ℕ → Prop)
    (hex : ∀ n F, 1 ≤ F → ∃ q, F ≤ q ∧ P (n + 2) F q) :
    ∃ f : ℕ → ℕ, f 1 = 1 ∧ Monotone f ∧
      ∀ l, 2 ≤ l → P l (f (l - 1)) (f l) := by
  classical
  let step (n : ℕ) (F : {a : ℕ // 1 ≤ a}) : {a : ℕ // 1 ≤ a} :=
    ⟨(hex n F.1 F.2).choose, F.2.trans (hex n F.1 F.2).choose_spec.1⟩
  let g : ℕ → {a : ℕ // 1 ≤ a} := fun n => Nat.rec ⟨1, le_rfl⟩ step n
  have hg (n : ℕ) : (g n).1 ≤ (g (n + 1)).1 ∧ P (n + 2) (g n).1 (g (n + 1)).1 :=
    (hex n (g n).1 (g n).2).choose_spec
  have hmono : Monotone (fun n => (g n).1) := monotone_nat_of_le_succ (fun n => (hg n).1)
  refine ⟨fun l => (g (l - 1)).1, rfl, fun a b hab => hmono (Nat.sub_le_sub_right hab 1), ?_⟩
  intro l hl
  simpa only [show l - 2 + 2 = l by omega, show l - 2 + 1 = l - 1 by omega,
    show l - 1 - 1 = l - 2 by omega] using (hg (l - 2)).2

universe u

/-- The scaffold constants are fixed before any good-path thresholds are chosen. -/
structure Scaffold (k l s t : ℕ) where
  W : ℕ
  M : ℕ
  R : ℕ
  tree : LevelledTree (Fin W) l
  force : ∀ {V : Type u} (G : SimpleGraph V),
    GoodPaths.TargetForcing G tree M R
      (AnchoredGraph.Q (completeBipartiteGraph (Fin s) (Fin t))
        (CompleteBipartiteGraph.bicoloring (Fin s) (Fin t)) k ⊑ G)

theorem scaffold_exists (k l s t : ℕ) (hl : 2 ≤ l) (hk : l ≤ k)
    (hs : 1 ≤ s) (ht : 1 ≤ t) : Nonempty (Scaffold.{u} k l s t) := by
  obtain ⟨W, M, R, T, _, _, _, _, h⟩ :=
    AnchoredScaffold.exists_scaffold.{u} k l s t hl hk hs ht
  refine ⟨⟨W, M, R, T, ?_⟩⟩
  intro V G v S hS hne e he hp ha hr
  exact h V G v S hS hne e he hp ha hr

/-- Choose all thresholds and a single degree cutoff for heavy-path scarcity.
This includes `k = 1`, when the quantified range of heavy lengths is empty. -/
theorem exists_scarcity_thresholds (k s t : ℕ) (hs : 1 ≤ s) (ht : 1 ≤ t)
    (K η : ℝ) (hK : 1 ≤ K) (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ (f : ℕ → ℕ) (δ₀ : ℕ), f 1 = 1 ∧ Monotone f ∧ 1 ≤ δ₀ ∧
      ∀ {V : Type u} [Fintype V] [Nonempty V] (G : SimpleGraph V)
        [DecidableRel G.Adj] (D δ : ℕ), δ₀ ≤ δ →
        (∀ v, δ ≤ G.degree v) → (∀ v, G.degree v ≤ D) →
        (D : ℝ) ≤ K * (δ : ℝ) →
        ¬ (AnchoredGraph.Q (completeBipartiteGraph (Fin s) (Fin t))
          (CompleteBipartiteGraph.bicoloring (Fin s) (Fin t)) k ⊑ G) →
        ∀ l, 2 ≤ l → l ≤ k →
          (Nat.card {p : Path G l // Heavy f p} : ℝ) <
            η * (Fintype.card V : ℝ) * (δ : ℝ) ^ l := by
  classical
  let I := {l : ℕ // l ∈ Finset.Icc 2 k}
  let : Fintype I := (Finset.Icc 2 k).fintypeCoeSort
  let S (l : I) : Scaffold.{u} k l.1 s t :=
    (scaffold_exists k l.1 s t (Finset.mem_Icc.mp l.2).1
      (Finset.mem_Icc.mp l.2).2 hs ht).some
  let tau (l F : ℕ) : ℝ := η / (2 * K ^ l * (F : ℝ))
  let P (l F q : ℕ) : Prop := ∀ hl : l ∈ Finset.Icc 2 k,
    let d := S ⟨l, hl⟩
    d.R * (l - 1) * F ^ 2 ≤ q ∧
      ((((d.M + 1) * (l + 1) + l * (d.W - 1) : ℕ) : ℝ) * K ^ l <
        (tau l F / 2) ^ d.M * (q : ℝ) * η / (2 * (F : ℝ)))
  have hex : ∀ n F, 1 ≤ F → ∃ q, F ≤ q ∧ P (n + 2) F q := by
    intro n F hF
    by_cases hl : n + 2 ∈ Finset.Icc 2 k
    · let d := S ⟨n + 2, hl⟩
      have hτ := (GoodPaths.standard_pruning_parameter η K (n + 2) F hη hη1 hK hF).1
      have hFp : (0 : ℝ) < F := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hF)
      let c : ℝ := (tau (n + 2) F / 2) ^ d.M * η / (2 * (F : ℝ))
      have hc : 0 < c := by dsimp [c]; positivity
      let A : ℝ := (((d.M + 1) * (n + 2 + 1) + (n + 2) * (d.W - 1) : ℕ) : ℝ) * K ^ (n + 2)
      obtain ⟨q, hq⟩ := exists_nat_gt (max (A / c) (max (F : ℝ)
        (d.R * (n + 2 - 1) * F ^ 2 : ℕ)))
      have hFq : F ≤ q := by exact_mod_cast (le_of_lt ((le_max_left _ _).trans_lt
        ((le_max_right _ _).trans_lt hq)))
      refine ⟨q, hFq, ?_⟩
      intro hl'
      refine ⟨?_, ?_⟩
      · exact_mod_cast (le_of_lt ((le_max_right _ _).trans_lt
          ((le_max_right _ _).trans_lt hq)))
      · have ha : A < (q : ℝ) * c := (div_lt_iff₀ hc).mp ((le_max_left _ _).trans_lt hq)
        change A < (tau (n + 2) F / 2) ^ d.M * (q : ℝ) * η / (2 * (F : ℝ))
        dsimp [c] at ha
        convert ha using 1; ring
    · exact ⟨F, le_rfl, fun h => (hl h).elim⟩
  obtain ⟨f, hf, hmono, hP⟩ := recursive_thresholds P hex
  let cutoff (l : I) : ℕ := ⌈2 * ((S l).M : ℝ) / tau l.1 (f (l.1 - 1))⌉₊
  let δ₀ := max 1 (Finset.univ.sup cutoff)
  refine ⟨f, δ₀, hf, hmono, le_max_left _ _, ?_⟩
  intro V instV instN G instG D δ hδ₀ hδ hD hreg hfree l hl hk
  let i : I := ⟨l, Finset.mem_Icc.mpr ⟨hl, hk⟩⟩
  let d := S i
  have hF : 1 ≤ f (l - 1) := by rw [← hf]; exact hmono (by omega)
  obtain ⟨hτ, hτ1, hprune⟩ := GoodPaths.standard_pruning_parameter η K l (f (l - 1)) hη hη1 hK hF
  have hcut : cutoff i ≤ δ := (Finset.le_sup (f := cutoff) (Finset.mem_univ i)).trans
    ((le_max_right _ _).trans hδ₀)
  have hsize : 2 * (d.M : ℝ) ≤ tau l (f (l - 1)) * (δ : ℝ) := by
    have hh : 2 * (d.M : ℝ) / tau l (f (l - 1)) ≤ (δ : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr hcut)
    exact (div_le_iff₀ hτ).mp hh |>.trans_eq (mul_comm _ _)
  obtain ⟨hthreshold, hamp⟩ := hP l hl i.2
  apply GoodPaths.heavy_scarcity_of_forcing d.tree hl f hf.ge
    (fun m hm hml => hmono (by change m < l at hml; omega)) d.M d.R D δ
    (by have : 1 ≤ δ := (le_max_left _ _).trans hδ₀; omega) hδ hD η K
    (tau l (f (l - 1))) hη hτ hτ1 hreg hsize hprune.le
  · simpa only [Fintype.card_fin] using hamp
  · exact hthreshold
  · exact d.force G
  · exact hfree

end AnchoredUpper
end Erdos571Proof
