import Mathlib

/-! # Complementary binary collars at a three-arm unit-distance junction -/

open Set Function Filter Metric Topology
open scoped Topology

namespace HN.DenseC3
noncomputable section

/-- The positive sixty-degree rotation of the unit circle. -/
def rot : Circle := Circle.exp (Real.pi / 3)

lemma rot_primitive : IsPrimitiveRoot rot 6 := by
  apply IsPrimitiveRoot.of_map_of_injective (f := Circle.coeHom) _ Circle.coe_injective
  change IsPrimitiveRoot (Complex.exp ((Real.pi / 3 : ℝ) * Complex.I)) 6
  convert Complex.isPrimitiveRoot_exp 6 (by decide) using 2 <;> push_cast <;> ring

lemma rot_dist (u : Circle) : dist ((rot * u : Circle) : ℂ) (u : ℂ) = 1 := by
  have h : ‖(rot : ℂ) - 1‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm]
    simp only [rot, Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_three, Real.sin_pi_div_three]
    simp [Complex.normSq_apply]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  simp only [dist_eq_norm, Circle.coe_mul, ← sub_one_mul, norm_mul, Circle.norm_coe, h, mul_one]

/-- A nondegenerate continuum can lie on a unit circle of at most one center. -/
lemma exceptional_center_subsingleton (C : Set ℂ) (hc : IsPreconnected C) (hn : C.Nontrivial) :
    {y : ℂ | ∀ v ∈ C, dist v y = 1}.Subsingleton := by
  intro y hy z hz
  by_contra h
  have hinf := hc.infinite_of_nontrivial hn
  obtain ⟨p,hp,q,hq,hpq⟩ := hn
  apply hinf
  apply (Set.toFinite ({p,q} : Set ℂ)).subset
  intro s hs
  simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using
    EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two Complex.finrank_real_complex
      h hpq (hy _ hp) (hy _ hq) (hy _ hs) (hz _ hp) (hz _ hq) (hz _ hs)

lemma dense_compl_finset_circle (E : Finset Circle) : Dense ((E : Set Circle)ᶜ) := by
  classical
  induction E using Finset.induction_on with
  | empty => simp
  | @insert a E ha ih =>
    have d : Dense (({a} : Set Circle)ᶜ) := by
      apply dense_compl_singleton_iff_not_open.mpr
      intro ho
      have hu := (isClopen_iff.mp (show IsClopen ({a} : Set Circle) from ⟨isClosed_singleton, ho⟩))
      rcases hu with h | h
      · simpa using h
      · have : -a = a := Set.mem_singleton_iff.mp (show -a ∈ ({a} : Set Circle) by rw [h]; trivial)
        exact Circle.neg_ne_self _ this
    rw [Finset.coe_insert]
    rw [← Set.singleton_union, Set.compl_union, Set.inter_comm]
    exact
      ih.inter_of_isOpen_right d isOpen_compl_singleton

/-- If two open sets cover a dense set in a connected space, and both avoid their
rotates, some full rotation orbit lies outside the union. -/
theorem jump_orbit {X : Type*} [TopologicalSpace X] [ConnectedSpace X] (T : X ≃ₜ X)
    {A B : Set X} (hoA : IsOpen A) (hoB : IsOpen B) (D : Dense (A ∪ B))
    (hA : ∀ x ∈ A, T x ∉ A) (hB : ∀ x ∈ B, T x ∉ B) :
    ∃ x : X, ∀ n : ℕ, T^[n] x ∉ A ∪ B := by
  let D' := D.preimage T.isOpenMap
  have ab : Disjoint A B := by
    apply Set.disjoint_left.mpr
    intro x hxa hxb
    obtain ⟨y, hy, hty⟩ := D'.inter_open_nonempty _ (hoA.inter hoB) ⟨x, hxa,hxb⟩
    exact hty.elim (hA y hy.1) (hB y hy.2)
  have exch {a b : Set X} (ha : IsOpen a) (Dab : Dense (a ∪ b))
      (ha' : ∀ x ∈ a, T x ∉ a) : closure a ⊆ T ⁻¹' closure b := by
    rw [T.preimage_closure]
    let d := Dab.preimage T.isOpenMap
    have hs : a ⊆ closure (T ⁻¹' b) := by
      intro x hx
      apply closure_mono (s := (T ⁻¹' (a ∪ b)) ∩ a) _
        (ha.closure_inter ⟨d x, hx⟩)
      intro y hy
      exact hy.1.resolve_left (ha' y hy.2)
    exact closure_minimal hs isClosed_closure
  have eAB := exch hoA D hA
  have eBA := exch hoB (show Dense (B ∪ A) by rwa [Set.union_comm]) hB
  have both : A.Nonempty ∧ B.Nonempty := by
    by_contra! z
    have hab : (A ∪ B).Nonempty := D.nonempty
    rcases hab with ⟨x, hx | hx⟩
    · have hemp : B = ∅ := (z ⟨x,hx⟩)
      simpa [hemp] using eAB (subset_closure hx)
    · by_cases ha : A.Nonempty
      · simpa [z ha] using hx
      · have hemp := Set.not_nonempty_iff_eq_empty.mp ha
        simpa [hemp] using eBA (subset_closure hx)
  have hd : (Set.univ : Set X) ⊆ closure A ∪ closure B := by
    rw [← closure_union, D.closure_eq]
  obtain ⟨x, _, hxa, hxb⟩ := isPreconnected_closed_iff.mp (isPreconnected_univ (α := X))
    (closure A) (closure B) isClosed_closure isClosed_closure hd
    (by simpa using both.1.mono subset_closure) (by simpa using both.2.mono subset_closure)
  have hstay (n : ℕ) : T^[n] x ∈ closure A ∩ closure B := by
    induction n with
    | zero => exact ⟨hxa, hxb⟩
    | succ n ih => rw [Function.iterate_succ_apply']; exact ⟨eBA ih.2, eAB ih.1⟩
  refine ⟨x,fun n h => ?_⟩
  rcases h with h | h
  · exact disjoint_left.mp (ab.closure_right hoA) h (hstay n).2
  · exact disjoint_left.mp (ab.symm.closure_right hoB) h (hstay n).1

/-- There is no covering by two open antipassing angle sets outside fewer than
six exceptional angles. -/
theorem no_binary_with_small_gap (A B : Set Circle) (hoA : IsOpen A) (hoB : IsOpen B)
    (hA : ∀ u ∈ A, rot * u ∉ A) (hB : ∀ u ∈ B, rot * u ∉ B)
    (E : Finset Circle) (hs : (E : Set Circle)ᶜ ⊆ A ∪ B) (hE : E.card < 6) : False := by
  obtain ⟨x,hx⟩ := jump_orbit (Homeomorph.mulLeft rot) hoA hoB
    ((dense_compl_finset_circle E).mono hs) hA hB
  let v : Fin 6 → Circle := fun n => rot ^ (n : ℕ) * x
  have hv (k : Fin 6) : v k ∈ E := by
    by_contra ha
    have hy := hs (show v k ∈ ((E : Set Circle)ᶜ) from ha)
    apply hx (k : ℕ)
    change (rot * ·)^[(k : ℕ)] x ∈ A ∪ B
    simpa [v] using hy
  have hinj : Injective v := fun i j hij => Fin.ext (rot_primitive.pow_inj i.isLt j.isLt (mul_right_cancel hij))
  have hc := Finset.card_le_card_of_injOn v (s := Finset.univ) (t := E) (fun k _ => hv k) hinj.injOn
  simp at hc
  omega

end
end HN.DenseC3
