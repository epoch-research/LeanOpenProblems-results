import Submission.Palette

/-! Transfer the fitted construction to the van der Waerden number in the specification. -/

namespace Erdos138Construction

open Nat Filter
open scoped BigOperators

private def guarantee (r k : ℕ) : Set ℕ :=
  { N | ∀ coloring : Finset.Icc 1 N → Fin r, ContainsMonoAPofLength coloring k }

private noncomputable abbrev threshold (r k : ℕ) : ℕ := sInf (guarantee r k)

/-- The exact-cardinality conjunct prevents zero-step APs of length at least two. -/
private theorem ap_diff_pos {s : Set ℕ} {a d k : ℕ}
    (hk : 1 < k) (h : s.IsAPOfLengthWith (k : ℕ∞) a d) : 0 < d := by
  by_contra! hd
  have hz : d = 0 := by omega
  have hsub : s ⊆ {a} := by
    rw [h.eq]
    rintro x ⟨n, _, rfl⟩
    simp [hz]
  have hle := Set.encard_le_encard hsub
  rw [← ENat.card_coe_set_eq, h.card, Set.encard_singleton] at hle
  exact (not_le_of_gt (by exact_mod_cast hk : (1 : ℕ∞) < (k : ℕ∞))) hle

/-- `ContainsMonoAPofLength` means exactly what the usual indexed definition says. -/
private theorem monoAP_iff_indexed {κ : Type} [Finite κ] {M : Set ℕ}
    (coloring : M → κ) (k : ℕ) :
    ContainsMonoAPofLength coloring k ↔
      ∃ (a d : ℕ), (1 < k → 0 < d) ∧
        ∃ (hm : ∀ i : Fin k, a + i.val * d ∈ M) (c : κ),
          ∀ i : Fin k, coloring ⟨a + i.val * d, hm i⟩ = c := by
  constructor
  · rintro ⟨c, ap, ⟨a, d, hap⟩, hc⟩
    have hl (i : Fin k) : a + i.val * d ∈ Subtype.val '' ap := by
      rw [hap.eq]
      exact ⟨i.val, ENat.natCast_lt_natCast.2 i.isLt, by simp⟩
    have hm (i : Fin k) : a + i.val * d ∈ M := by
      obtain ⟨m, _, he⟩ := hl i
      rw [← he]
      exact m.property
    refine ⟨a, d, (fun hk => ap_diff_pos hk hap), hm, c, ?_⟩
    intro i
    obtain ⟨m, hm', he⟩ := hl i
    have hEq : (⟨a + i.val * d, hm i⟩ : M) = m := Subtype.ext he.symm
    rw [hEq]
    exact hc m hm'
  · rintro ⟨a, d, hd, hm, c, hmono⟩
    let g : Fin k → M := fun i => ⟨a + i.val * d, hm i⟩
    let f : Fin k → ℕ := fun i => a + i.val * d
    have h_image : Subtype.val '' Set.range g = Set.range f := by
      ext x
      constructor
      · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
        exact ⟨i, rfl⟩
      · rintro ⟨i, rfl⟩
        exact ⟨g i, ⟨i, rfl⟩, rfl⟩
    refine ⟨c, Set.range g, ⟨a, d, ?_, ?_⟩, ?_⟩
    · have hinj : Function.Injective f := by
        intro i j h
        by_cases hk : 1 < k
        · exact Fin.ext (Nat.eq_of_mul_eq_mul_right (hd hk) (Nat.add_left_cancel h))
        · have hi := i.isLt
          have hj := j.isLt
          exact Fin.ext (by omega)
      rw [h_image, ← ENat.card_congr (Equiv.ofInjective f hinj), ENat.card_eq_coe_fintype_card,
        Fintype.card_fin]
    · rw [h_image]
      ext x
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨i.val, ENat.natCast_lt_natCast.2 i.isLt, by simp [f]⟩
      · rintro ⟨n, hn, rfl⟩
        exact ⟨⟨n, ENat.natCast_lt_natCast.1 hn⟩, by simp [f]⟩
    · rintro _ ⟨i, rfl⟩
      exact hmono i

/-- Apply the same Hales–Jewett sum construction as the library's infinite van der Waerden
    theorem, but sum in a single bounded interval uniformly for all colorings. -/
private theorem guarantee_nonempty (r k : ℕ) : (guarantee r k).Nonempty := by
  classical
  obtain ⟨ι, hfin, hι⟩ := Combinatorics.Line.exists_mono_in_high_dimension (Fin k) (Fin r)
  let _ : Fintype ι := hfin
  let N := 1 + Fintype.card ι * k
  refine ⟨N, ?_⟩
  intro C
  have f_le (v : ι → Fin k) : (∑ i, (v i).val) ≤ Fintype.card ι * k := by
    calc
      (∑ i : ι, (v i).val) ≤ ∑ _i : ι, k := Finset.sum_le_sum (fun i _ => (v i).isLt.le)
      _ = Fintype.card ι * k := by simp [Nat.mul_comm]
  let f (v : ι → Fin k) : Finset.Icc 1 N :=
    ⟨1 + ∑ i, (v i).val, Finset.mem_Icc.mpr ⟨by omega, Nat.add_le_add_left (f_le v) 1⟩⟩
  obtain ⟨l, c, hc⟩ := hι (C ∘ f)
  let V : Finset ι := Finset.univ.filter (fun i => l.idxFun i = none)
  have hd : 0 < V.card := by
    obtain ⟨i, hi⟩ := l.proper
    exact Finset.card_pos.mpr ⟨i, by simp [V, hi]⟩
  let b : ℕ := ∑ i ∈ Vᶜ, ((l.idxFun i).map Fin.val).getD 0
  have hsum (x : Fin k) : (∑ i : ι, (l x i).val) = x.val * V.card + b := by
    rw [← Finset.sum_add_sum_compl V]
    congr 1
    · calc
        (∑ i ∈ V, (l x i).val) = ∑ _i ∈ V, x.val := by
          apply Finset.sum_congr rfl
          intro i hi
          have hi' : l.idxFun i = none := (Finset.mem_filter.mp hi).2
          rw [l.apply_none x i hi']
        _ = x.val * V.card := by simp [Nat.mul_comm]
    · dsimp [b]
      apply Finset.sum_congr rfl
      intro i hi
      have hi' : l.idxFun i ≠ none := by simpa [V] using hi
      obtain ⟨y, hy⟩ := Option.ne_none_iff_exists.mp hi'
      simp [← hy]
  have hval (x : Fin k) : (f (l x)).val = (1 + b) + x.val * V.card := by
    change 1 + (∑ i : ι, (l x i).val) = (1 + b) + x.val * V.card
    rw [hsum]
    ac_rfl
  have hterm (x : Fin k) : (1 + b) + x.val * V.card ∈ Finset.Icc 1 N := by
    rw [← hval x]
    exact (f (l x)).property
  refine (monoAP_iff_indexed C k).mpr ⟨1 + b, V.card, fun _ => hd, hterm, c, ?_⟩
  intro x
  have hx : (⟨(1 + b) + x.val * V.card, hterm x⟩ : ↥(Finset.Icc 1 N)) = f (l x) :=
    Subtype.ext (hval x).symm
  rw [hx]
  exact hc x

/-- Restrict a coloring from a larger interval and carry the AP by the inclusion. -/
private theorem guarantee_mono {r k N N' : ℕ} (hNN' : N ≤ N')
    (hN : N ∈ guarantee r k) : N' ∈ guarantee r k := by
  intro C
  let incl (m : Finset.Icc 1 N) : Finset.Icc 1 N' :=
    ⟨m.val, Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp m.property).1, ((Finset.mem_Icc.mp m.property).2).trans hNN'⟩⟩
  obtain ⟨color, ap, hap, hmono⟩ := hN (C ∘ incl)
  refine ⟨color, incl '' ap, ?_, ?_⟩
  · rw [Set.image_image]
    exact hap
  · rintro _ ⟨i, hi, rfl⟩
    exact hmono i hi

/-- The infimum in the specification is exactly the conventional least threshold. -/
private theorem guarantee_iff_ge {r k N : ℕ} :
    N ∈ guarantee r k ↔ threshold r k ≤ N :=
  ⟨Nat.sInf_le, fun h => guarantee_mono h (Nat.sInf_mem (guarantee_nonempty r k))⟩

private theorem avoidance_iff_lt (N k : ℕ) :
    (∃ C : Finset.Icc 1 N → Fin 2, ¬ ContainsMonoAPofLength C k) ↔ N < threshold 2 k := by
  rw [← not_le, ← guarantee_iff_ge]
  exact not_forall.symm

private theorem root_gt_iff (B N k : ℕ) (hk : 0 < k) :
    (B : ℝ) < (N : ℝ) ^ (1 / (k : ℝ)) ↔ B ^ k < N := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hr : ((N : ℝ) ^ (1 / (k : ℝ))) ^ (k : ℝ) = (N : ℝ) := by
    rw [← Real.rpow_mul (Nat.cast_nonneg N), one_div_mul_cancel hk'.ne', Real.rpow_one]
  have h := Real.rpow_lt_rpow_iff (Nat.cast_nonneg B) (Real.rpow_nonneg (Nat.cast_nonneg N) (1 / (k : ℝ))) hk'
  rw [← h, hr, Real.rpow_natCast, ← Nat.cast_pow, Nat.cast_lt]

/-- Shift the natural word from zero-based to one-based coordinates. -/
private theorem avoids_spec {N k : ℕ} (hk : 2 ≤ k) {c : ℕ → Fin 2}
    (h : Avoids N k c) : N < threshold 2 k := by
  apply (avoidance_iff_lt N k).mp
  let C : Finset.Icc 1 N → Fin 2 := fun n => c (n.val - 1)
  refine ⟨C, ?_⟩
  intro hmono
  obtain ⟨a, d, hd, hm, b, hb⟩ := (monoAP_iff_indexed C k).mp hmono
  let t₀ : Fin k := ⟨0, by omega⟩
  let t₁ : Fin k := ⟨k - 1, by omega⟩
  have ha : 1 ≤ a := by simpa [t₀] using (Finset.mem_Icc.mp (hm t₀)).1
  have hlast : a + (k - 1) * d ≤ N := (Finset.mem_Icc.mp (hm t₁)).2
  have hshift (j : ℕ) : (a - 1) + j*d = (a + j*d) - 1 := by omega
  apply h (a-1) d ⟨hd (by omega), ?_⟩
  · exact ⟨b, fun t => by simpa only [hshift, C] using hb t⟩
  · rw [hshift]
    omega

/-- The stage parameters and the palette give divergence of the roots. -/
theorem root_limit :
    Tendsto (fun k : ℕ => ((sInf {N : ℕ |
      ∀ coloring : Finset.Icc 1 N → Fin 2, ContainsMonoAPofLength coloring k} : ℕ) : ℝ) ^
        (1 / (k : ℝ))) atTop atTop := by
  change Tendsto (fun k : ℕ => (threshold 2 k : ℝ) ^ (1 / (k : ℝ))) atTop atTop
  rw [Filter.tendsto_atTop_atTop]
  intro x
  obtain ⟨B, hB⟩ := exists_nat_ge x
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (eventual_avoidance B)
  refine ⟨max K 2, fun k hk => hB.trans ?_⟩
  have hk₂ : 2 ≤ k := (le_max_right K 2).trans hk
  obtain ⟨c, hc⟩ := hK k ((le_max_left K 2).trans hk)
  exact ((root_gt_iff B (threshold 2 k) k (by omega)).mpr (avoids_spec hk₂ hc)).le

end Erdos138Construction
