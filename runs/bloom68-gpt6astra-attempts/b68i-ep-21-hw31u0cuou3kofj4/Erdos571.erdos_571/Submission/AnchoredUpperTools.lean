import Submission.ReservoirAll
import Submission.RootedGraph
import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Asymptotics.Defs

/-! Greedy path lower counts, finite vertex-role averaging, and uniform
clean-path mass for the final ordinary anchored upper bound. -/

open scoped BigOperators
open SimpleGraph Finset PathCounting PathCleaning

namespace AnchoredUpper

section Counting
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The elementary greedy lower count, with a fixed allowance for used vertices. -/
theorem card_paths_lower (d L : ℕ) (hdeg : ∀ v, d ≤ G.degree v) :
    ∀ s, s ≤ L → Fintype.card V * (d - L) ^ s ≤ (paths G s).card := by
  intro s
  induction s with
  | zero =>
    intro _
    simp only [pow_zero, mul_one]
    apply Finset.card_le_card_of_injOn (fun v : V => fun _ : Fin 1 => v)
    · intro v _
      apply (mem_paths G).mpr
      exact ⟨fun i => Fin.elim0 i, fun i j _ => Fin.ext (by omega)⟩
    · intro v _ w _ h
      exact congrFun h 0
  | succ s ih =>
    intro hs
    let S (p : Fin (s + 1) → V) := G.neighborFinset (p 0) \ vertices p
    have hS (p : Fin (s + 1) → V) : d - L ≤ (S p).card := by
      have hv : (vertices p).card ≤ s + 1 := by
        simpa [vertices] using Finset.card_image_le (s := (univ : Finset (Fin (s + 1)))) (f := p)
      have hcover : G.neighborFinset (p 0) ⊆ S p ∪ vertices p := by
        intro v hv; by_cases h : v ∈ vertices p <;> simp_all [S]
      have hb := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
      rw [G.card_neighborFinset_eq_degree] at hb
      have := hdeg (p 0)
      omega
    let f : (Σ p : paths G s, S p.val) → paths G (s + 1) := fun x =>
      ⟨Fin.cons x.2.val x.1.val, by
        have hp := (mem_paths G).mp x.1.property
        have hv := Finset.mem_sdiff.mp x.2.property
        apply (mem_paths G).mpr
        refine ⟨(isWalkTuple_cons G _ _).mpr ⟨(G.mem_neighborFinset _ _).mp hv.1 |>.symm, hp.1⟩, ?_⟩
        apply Fin.cons_injective_iff.mpr
        exact ⟨fun ⟨i, hi⟩ => hv.2 ((mem_vertices _ _).mpr ⟨i, hi⟩), hp.2⟩⟩
    have hf : Function.Injective f := by
      rintro ⟨p, v⟩ ⟨q, w⟩ h
      have hfun := congrArg Subtype.val h
      have hp : p = q := Subtype.ext (by
        funext i; exact congrFun hfun i.succ)
      subst q
      have hv : v = w := Subtype.ext (congrFun hfun 0)
      subst w
      rfl
    have hb := Fintype.card_le_of_injective f hf
    simp only [Fintype.card_sigma, Fintype.card_coe] at hb
    calc
      Fintype.card V * (d - L) ^ (s + 1) =
          (Fintype.card V * (d - L) ^ s) * (d - L) := by rw [pow_succ]; ring
      _ ≤ (paths G s).card * (d - L) := Nat.mul_le_mul_right _ (ih (by omega))
      _ = ∑ p : paths G s, (d - L) := by simp
      _ ≤ ∑ p : paths G s, (S p.val).card := Finset.sum_le_sum (fun p _ => hS p.val)
      _ ≤ (paths G (s + 1)).card := hb

/-- A convenient denominator-free version of the path lower count. -/
theorem many_paths (d L : ℕ) (hdeg : ∀ v, d ≤ G.degree v) (hd : 2 * L ≤ d) :
    Fintype.card V * d ^ L ≤ 2 ^ L * (paths G L).card := by
  have h : d ≤ 2 * (d - L) := by omega
  calc
    _ ≤ Fintype.card V * (2 * (d - L)) ^ L := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h L)
    _ = 2 ^ L * (Fintype.card V * (d - L) ^ L) := by rw [mul_pow]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (card_paths_lower G d L hdeg L le_rfl)

end Counting

/-- Finite role averaging. Each injective tuple respects a uniformly random
role assignment with probability `m⁻ᵐ`; the proof uses only a finite injection. -/
theorem exists_roles {V : Type*} [Fintype V] {m : ℕ} (hm : 0 < m)
    (P : Finset (Fin m → V)) (hP : ∀ p ∈ P, Function.Injective p) :
    ∃ c : V → Fin m, P.card ≤ m ^ m * (P.filter (fun p => ∀ i, c (p i) = i)).card := by
  classical
  letI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let good (c : V → Fin m) := P.filter (fun p => ∀ i, c (p i) = i)
  let paint (p : Fin m → V) (r : V → Fin m) (v : V) : Fin m :=
    if h : ∃ i, p i = v then h.choose else r v
  have paint_at (p : P) (r : V → Fin m) (i : Fin m) : paint p.val r (p.val i) = i := by
    dsimp [paint]
    split_ifs with h
    · exact hP p.val p.property h.choose_spec
    · exact (h ⟨i, rfl⟩).elim
  let f : P × (V → Fin m) → Σ c : V → Fin m, good c × (Fin m → Fin m) :=
    fun x => ⟨paint x.1.val x.2,
      ⟨⟨x.1.val, Finset.mem_filter.mpr ⟨x.1.property, paint_at x.1 x.2⟩⟩,
        fun i => x.2 (x.1.val i)⟩⟩
  have hf : Function.Injective f := by
    rintro ⟨p, r⟩ ⟨q, s⟩ h
    have hc := congrArg Sigma.fst h
    have hp : p = q := Subtype.ext (congrArg (fun x => x.2.1.val) h)
    subst q
    have hrs := congrArg (fun x => x.2.2) h
    have hr : r = s := by
      funext v
      by_cases hv : ∃ i, p.val i = v
      · obtain ⟨i, rfl⟩ := hv
        exact congrFun hrs i
      · have hh := congrFun hc v
        simpa [f, paint, hv] using hh
    subst s
    rfl
  obtain ⟨c, _, hc⟩ := Finset.exists_max_image univ (fun c : V → Fin m => (good c).card)
    (Finset.univ_nonempty)
  refine ⟨c, ?_⟩
  have hb := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_prod, Fintype.card_sigma, Fintype.card_coe,
    Fintype.card_fun, Fintype.card_fin] at hb
  have hh : P.card * m ^ Fintype.card V ≤
      (m ^ m * (good c).card) * m ^ Fintype.card V := by
    calc
      _ ≤ ∑ r : V → Fin m, (good r).card * m ^ m := hb
      _ ≤ ∑ r : V → Fin m, (good c).card * m ^ m :=
        Finset.sum_le_sum (fun r _ => Nat.mul_le_mul_right _ (hc r (mem_univ _)))
      _ = _ := by simp; ring
  exact Nat.le_of_mul_le_mul_right hh (pow_pos hm _)

section Cleaning
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

noncomputable def goodPaths (L : ℕ → ℕ) (r j : ℕ) : Finset (Fin (j + 1) → V) := by
  classical
  exact (paths G j).filter (CleanUpTo G L r)

@[simp] theorem mem_goodPaths (L : ℕ → ℕ) (r j : ℕ) (p : Fin (j + 1) → V) :
    p ∈ goodPaths G L r j ↔ IsSimplePath G p ∧ CleanUpTo G L r p := by
  classical simp [goodPaths, mem_paths]

theorem bad_mass_le (L : ℕ → ℕ) (r j K d : ℕ) (hrj : r ≤ j) (hK : 0 < K)
    (δ : ℝ) (hδ : 0 ≤ δ) (hdeg : ∀ v, G.degree v ≤ K * d)
    (htail : ∀ s ∈ Icc 2 r, (ampleCount G s (L s) : ℝ) ≤
      δ * (Fintype.card V : ℝ) * (d : ℝ) ^ s) :
    ((paths G j).card : ℝ) ≤ (goodPaths G L r j).card +
      δ * (j + 1 : ℕ) ^ 2 * (K : ℝ) ^ j * (Fintype.card V : ℝ) * (d : ℝ) ^ j := by
  classical
  let D := (Icc 2 r).biUnion (fun s => dirtyAtLength G j s (L s))
  have hsub : paths G j ⊆ goodPaths G L r j ∪ D := by
    intro p hp
    by_cases hc : CleanUpTo G L r p
    · exact mem_union_left _ (mem_filter.mpr ⟨hp, hc⟩)
    · apply mem_union_right
      simp only [CleanUpTo, not_forall] at hc
      obtain ⟨a, s, h, hc⟩ := hc
      push Not at hc
      obtain ⟨hs, hsr, hamp⟩ := hc
      refine mem_biUnion.mpr ⟨s, mem_Icc.mpr ⟨hs, hsr⟩, ?_⟩
      apply mem_biUnion.mpr
      refine ⟨⟨a, by omega⟩, mem_univ _, mem_filter.mpr ⟨hp, ?_⟩⟩
      apply (mem_amplePaths G).mpr
      exact ⟨segment_simple G ((mem_paths G).mp hp) a s h, by simpa [PathCleaning.segment] using hamp⟩
  have hnat : (paths G j).card ≤ (goodPaths G L r j).card +
      ∑ s ∈ Icc 2 r, (j + 1 - s) * (K * d) ^ (j - s) * ampleCount G s (L s) := by
    exact (card_le_card hsub).trans (card_union_le _ _ |>.trans
      (Nat.add_le_add_left (card_biUnion_le.trans
        (sum_le_sum (fun s _ => card_dirtyAtLength_le G (K*d) hdeg j s (L s)))) _))
  have heach (s : ℕ) (hs : s ∈ Icc 2 r) :
      ((j + 1 - s : ℕ) : ℝ) * ((K : ℝ) * d) ^ (j - s) * (ampleCount G s (L s) : ℝ) ≤
      δ * (j + 1 : ℕ) * (K : ℝ) ^ j * (Fintype.card V : ℝ) * (d : ℝ) ^ j := by
    have hsj : s ≤ j := (mem_Icc.mp hs).2.trans hrj
    have hcoeff : ((j + 1 - s : ℕ) : ℝ) * ((K : ℝ) * d) ^ (j - s) ≤
        (j + 1 : ℕ) * (K : ℝ) ^ j * (d : ℝ) ^ (j - s) := by
      rw [mul_pow, ← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul (by exact_mod_cast Nat.sub_le (j+1) s)
        (pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ K by omega)) (Nat.sub_le j s))
        (by positivity) (by positivity)
    have hdp : (d : ℝ) ^ (j - s) * (d : ℝ) ^ s = (d : ℝ) ^ j := by
      rw [← pow_add, Nat.sub_add_cancel hsj]
    calc
      _ ≤ ((j + 1 : ℕ) * (K : ℝ) ^ j * (d : ℝ) ^ (j - s)) *
          (δ * (Fintype.card V : ℝ) * (d : ℝ) ^ s) :=
        mul_le_mul hcoeff (htail s hs) (by positivity) (by positivity)
      _ = (δ * (j + 1 : ℕ) * (K : ℝ) ^ j * (Fintype.card V : ℝ)) *
          ((d : ℝ) ^ (j - s) * (d : ℝ) ^ s) := by ring
      _ = _ := by rw [hdp]
  have hcard : ((Icc 2 r).card : ℝ) ≤ (j + 1 : ℕ) := by
    exact_mod_cast (show (Icc 2 r).card ≤ j+1 by simp; omega)
  have hsum : (∑ s ∈ Icc 2 r, ((j + 1 - s : ℕ) : ℝ) * ((K : ℝ) * d) ^ (j-s) *
      (ampleCount G s (L s) : ℝ)) ≤
      δ * (j + 1 : ℕ) ^ 2 * (K : ℝ) ^ j * (Fintype.card V : ℝ) * (d : ℝ) ^ j := by
    calc
      _ ≤ ∑ s ∈ Icc 2 r, δ * (j + 1 : ℕ) * (K : ℝ) ^ j *
          (Fintype.card V : ℝ) * (d : ℝ) ^ j := sum_le_sum heach
      _ = ((Icc 2 r).card : ℝ) * (δ * (j + 1 : ℕ) * (K : ℝ) ^ j *
          (Fintype.card V : ℝ) * (d : ℝ) ^ j) := by simp
      _ ≤ (j + 1 : ℕ) * (δ * (j + 1 : ℕ) * (K : ℝ) ^ j *
          (Fintype.card V : ℝ) * (d : ℝ) ^ j) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = _ := by push_cast; ring
  have hn : ((paths G j).card : ℝ) ≤ (goodPaths G L r j).card +
      ∑ s ∈ Icc 2 r, ((j + 1 - s : ℕ) : ℝ) * ((K : ℝ) * d) ^ (j-s) *
        (ampleCount G s (L s) : ℝ) := by exact_mod_cast hnat
  linarith

end Cleaning

universe u
/-- All constants are chosen before the host and degree scale. This includes
`k=1`, when the cleaning requirements are empty. -/
theorem exists_many_clean {U W : Type*} [Fintype U] [Fintype W]
    (B : U → W → Prop) (k K : ℕ) (hK : 0 < K) :
    ∃ L : ℕ → ℕ, ∃ d₀ : ℕ, (∀ s, 2 ≤ L s) ∧
      ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (d : ℕ), d₀ ≤ d → (∀ v, d ≤ G.degree v) → (∀ v, G.degree v ≤ K*d) →
        (AnchoredGraph.Tk B k).Free G →
        Fintype.card V * d ^ (k+2) ≤ 2 ^ (k+3) * (goodPaths G L k (k+2)).card := by
  classical
  let q := Fintype.card U + Fintype.card W
  let f : U ↪ Fin q := (Fintype.equivFin U).toEmbedding.trans
    (Fin.castLEEmb (Nat.le_add_right _ _))
  let g : W ↪ Fin q := (Fintype.equivFin W).toEmbedding.trans
    (Fin.castLEEmb (Nat.le_add_left _ _))
  let δ : ℝ := 1 / (2 ^ (k+3) * (k+3 : ℕ)^2 * (K : ℝ)^(k+2))
  have hKr : 0 < (K : ℝ) := by exact_mod_cast hK
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have ht : ∀ s : ℕ, ∃ M D : ℕ, 2 ≤ M ∧
      (2 ≤ s → s ≤ k → Reservoir.PathTailEstimate.{u} k q K s M D δ) := by
    intro s
    by_cases hs : 2 ≤ s ∧ s ≤ k
    · obtain ⟨M,D,hM,ht⟩ := Reservoir.exists_path_tail.{u} k q K hK s hs.1 hs.2 δ hδ
      exact ⟨M,D,hM,fun _ _ => ht⟩
    · exact ⟨2,0,le_rfl,fun h1 h2 => (hs ⟨h1,h2⟩).elim⟩
  choose L D hL ht using ht
  refine ⟨L, max (2*(k+2)) ((range (k+1)).sup D), hL, ?_⟩
  intro V _ _ G _ d hd hlo hhi hfree
  have hd2 : 2*(k+2) ≤ d := (le_max_left _ _).trans hd
  have hall : (Fintype.card V : ℝ) * (d : ℝ)^(k+2) ≤
      2^(k+2) * ((paths G (k+2)).card : ℝ) := by
    exact_mod_cast many_paths G d (k+2) hlo hd2
  have hbad := bad_mass_le G L k (k+2) K d (by omega) hK δ hδ.le hhi (fun s hs => by
    have hs' := mem_Icc.mp hs
    apply ht s hs'.1 hs'.2 V G d
    · exact (Finset.le_sup (f := D) (mem_range.mpr (by omega))).trans ((le_max_right _ _).trans hd)
    · exact hhi
    · rintro ⟨c⟩; exact hfree ⟨c.comp (AnchoredGraph.toCompleteCopy B q k f g)⟩)
  have hδeq : δ * (k+2+1 : ℕ)^2 * (K : ℝ)^(k+2) = 1 / 2^(k+3) := by
    dsimp [δ]
    have h1 : ((k+3 : ℕ) : ℝ) ≠ 0 := by positivity
    have h2 : (K : ℝ)^(k+2) ≠ 0 := ne_of_gt (pow_pos hKr _)
    norm_num [Nat.add_assoc] at *
    field_simp
  rw [hδeq] at hbad
  have hpow : (2 : ℝ)^(k+3) = 2 * 2^(k+2) := by rw [show k+3=k+2+1 by omega, pow_succ]; ring
  have hp : 0 < (2 : ℝ)^(k+2) := by positivity
  have hprod := mul_le_mul_of_nonneg_left hbad (by positivity : 0 ≤ (2 : ℝ)^(k+3))
  have heq : (2 : ℝ)^(k+3) * (1 / 2^(k+3) * (Fintype.card V : ℝ) * (d : ℝ)^(k+2)) =
      (Fintype.card V : ℝ) * (d : ℝ)^(k+2) := by field_simp
  rw [mul_add, heq, hpow] at hprod
  have hres : (Fintype.card V : ℝ) * (d : ℝ)^(k+2) ≤
      2^(k+3) * ((goodPaths G L k (k+2)).card : ℝ) := by rw [hpow]; nlinarith
  exact_mod_cast hres

end AnchoredUpper
