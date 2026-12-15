import Submission.Ultra

/-! # Dimension and fields of definition of ultrafilter limits of subspaces -/
noncomputable section
namespace Erdos1083
open Filter Module
variable {J I E : Type} [Fintype I]

/-- Put each chart vector in its pivot row, filling unused rows with zeros. -/
private def pivotRows (A : Plane I ℝ) : I → I → ℝ :=
  let q := Classical.choice (exists_chart A (Fintype.card_fin _))
  Function.extend q.piv q.vec 0

private lemma pivotRows_spec (A : Plane I ℝ) :
    ∃ r : Fin (Fintype.card I + 1), ∃ p : Fin r.val → I,
      (∃ q : Chart A (Fin r.val), q.piv = p ∧ q.vec = fun i => pivotRows A (p i)) ∧
      ∀ k ∉ Set.range p, pivotRows A k = 0 := by
  let q := Classical.choice (exists_chart A (Fintype.card_fin _))
  have inj : Function.Injective q.piv := by
    intro i k he
    by_contra h
    have hc := q.coeff i k
    rw [← he, q.coeff, if_pos rfl, if_neg h] at hc
    exact one_ne_zero hc
  have le : finrank ℝ A ≤ Fintype.card I := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective q.piv inj
  refine ⟨⟨_, Nat.lt_succ_of_le le⟩, q.piv, ⟨q, rfl, ?_⟩, ?_⟩
  · exact funext fun i => (inj.extend_apply q.vec 0 i).symm
  · exact fun k hk => Function.extend_apply' (f := q.piv) q.vec 0 k hk

open scoped Classical in
/-- The chart identities pass to the limit once the index type and pivots are fixed. -/
private def liftChart {T : Type} [Fintype T] (V : Ultrafilter J) (A : J → Plane I ℝ)
    (p : T → I) (v : J → T → I → ℝ)
    (h : ∀ᶠ j in (V : Filter J), ∃ q : Chart (A j) T, q.piv = p ∧ q.vec = v j) :
    Chart (ulPlane V A) T where
  piv := p
  vec i := vec V (fun j => v j i)
  coeff := by
    intro i k
    calc
      _ = realEmb V (if i = k then 1 else 0) := by
        apply (star_eq V (fun j => v j i (p k)) (fun _ => if i = k then 1 else 0)).mpr
        filter_upwards [h] with j hj
        obtain ⟨q, hp, hv⟩ := hj
        rw [← hp, ← hv, q.coeff]
      _ = _ := by split <;> rfl
  mem := by
    intro i
    apply (mem_ul ..).mpr
    filter_upwards [h] with j hj
    obtain ⟨q, -, hv⟩ := hj
    rw [← hv]
    exact q.mem i
  reconstruct := by
    rintro _ ⟨x, rfl, hx⟩
    refine (vec_sum V v (fun j i => x j (p i))).symm.trans ((vec_eq ..).mpr ?_)
    filter_upwards [h, hx] with j hj hxj
    obtain ⟨q, hp, hv⟩ := hj
    rw [← hp, ← hv]
    exact q.reconstruct _ hxj

private lemma ul_chart (V : Ultrafilter J) (A : J → Plane I ℝ) :
    ∃ r : ℕ, ∃ q : Chart (ulPlane V A) (Fin r),
      (∀ᶠ j in (V : Filter J), finrank ℝ (A j) = r) ∧
      (∀ i, vec V (fun j => pivotRows (A j) (q.piv i)) = q.vec i) ∧
      ∀ k ∉ Set.range q.piv, vec V (fun j => pivotRows (A j) k) = 0 := by
  obtain ⟨r, hr⟩ := ul_finite V (Eventually.of_forall fun j => pivotRows_spec (A j))
  obtain ⟨p, hp⟩ := ul_finite V hr
  let q := liftChart V A p (fun j i => pivotRows (A j) (p i)) (hp.mono fun _ hj => hj.1)
  refine ⟨r.val, q, ?_, fun _ => rfl, ?_⟩
  · filter_upwards [hp] with j hj
    obtain ⟨q', -, -⟩ := hj.1
    exact q'.dim.trans (Fintype.card_fin _)
  · intro k hk
    exact (vec_zero ..).mpr (hp.mono fun _ hj => hj.2 k hk)

lemma ul_dim (V : Ultrafilter J) (A : J → Plane I ℝ) (r : ℕ) :
    finrank (Star V) (ulPlane V A) = r ↔ ∀ᶠ j in (V : Filter J), finrank ℝ (A j) = r := by
  obtain ⟨s, q, hs, -⟩ := ul_chart V A
  rw [q.dim, Fintype.card_fin]
  refine ⟨fun h => hs.mono fun _ hj => hj.trans h, fun h => ?_⟩
  obtain ⟨j, hj, hj'⟩ := (hs.and h).exists
  exact hj.symm.trans hj'

lemma ul_base (V : Ultrafilter (ℕ × E)) (A : ℕ → Plane I ℝ) :
    DefOver (base V) (ulPlane V (fun j => A j.1)) := by
  obtain ⟨_, q, -, hq, -⟩ := ul_chart V (fun j => A j.1)
  apply q.def_iff.mpr
  intro i
  rw [← hq i]
  exact base_vec V (fun n => pivotRows (A n) (q.piv i))

/-- A finite tuple of coordinates coding a variable subspace. -/
lemma ul_code (I : Type) [Fintype I] :
    ∃ g : Plane I ℝ → I × I → ℝ, ∀ {E : Type} (V : Ultrafilter (ℕ × E))
      (α : E → Plane I ℝ) (G : Subfield (Star V)),
      DefOver G (ulPlane V (fun j => α j.2)) ↔ ∀ z ∈ lab V α (fun _ => g), z ∈ G := by
  refine ⟨fun A z => pivotRows A z.1 z.2, ?_⟩
  intro E V α G
  obtain ⟨_, q, -, hq, h0⟩ := ul_chart V (fun j => α j.2)
  rw [q.def_iff, lab]
  constructor
  · intro h z hz
    obtain ⟨⟨k, l⟩, rfl⟩ := (mem_vals _ _).mp hz
    change vec V (fun j => pivotRows (α j.2) k) l ∈ G
    by_cases hk : k ∈ Set.range q.piv
    · obtain ⟨i, rfl⟩ := hk
      rw [hq i]
      exact h i l
    · rw [h0 k hk]
      exact G.zero_mem
  · intro h i l
    rw [← hq i]
    exact h _ ((mem_vals _ _).mpr ⟨(q.piv i, l), rfl⟩)
end Erdos1083
