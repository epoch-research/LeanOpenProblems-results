import Submission.Extend

/-! A generic repeated wedge has dimension exactly four. -/
namespace EP713.Tower
open Finset Filter
open scoped Classical

private theorem triple_entries {V : Type} (a : Fin 3 → V) :
    pts a = {a 0,a 1,a 2} := by
  ext x
  simp only [mem_pts, mem_insert, mem_singleton, Fin.exists_fin_succ]
  simp [eq_comm]

variable (T : Tower)

theorem rank_repeated : ∃ a b x, Repeated T.graph a b x ∧ T.rank {a,b,x} = 4 := by
  let s (i : ℕ) : Finset (Fin 3 → T.Base i) :=
    (crowd (T.G i)).image fun z => ![z.1,z.2.1,z.2.2]
  have hs (i : ℕ) : (s i).card = (crowd (T.G i)).card := by
    apply card_image_of_injective
    intro x y h
    exact Prod.ext (congrFun h 0) (Prod.ext (congrFun h 1) (congrFun h 2))
  let B := {R : Test 3 // ∃ r, r < 4 ∧ T.sizeAtMost (fun i => T.eval i R) r}
  let avoid := fun b : B => fun i => T.eval i b.val
  have hl (S : Finset Unit) (a : ℝ) (ha : a < 4) : ∀ᶠ i in uf,
      ∃ U : Finset (Fin 3 → T.Base i), (T.q i : ℝ)^a ≤ U.card ∧ ∀ _ ∈ S, U ⊆ s i := by
    filter_upwards [(T.mass a ha).filter_mono Nat.hyperfilter_le_atTop] with i hi
    exact ⟨s i, hs i ▸ hi, fun _ _ => Subset.rfl⟩
  obtain ⟨u,hu,hv⟩ := T.generic 4 (fun _ : Unit => s) avoid (fun b => b.property) hl
  let a : Fin 3 → T.Point := fun j => T.lift fun i => u i j
  have heq : ∀ᶠ i in uf, T.tuple a i = u i := T.tuple_lift u
  have ht : 4 ≤ T.rank {a 0, a 1, a 2} := by
    rw [← triple_entries, T.rank_pts]
    by_contra! hn
    obtain ⟨r,hr,hr'⟩ := exists_between hn
    obtain ⟨R,hR,hr⟩ := T.bd_of_lt hr
    obtain ⟨i,h0,h1,h2⟩ := (heq.and ((hv ⟨R,r,hr',hr⟩).and hR)).exists
    rw [h0] at h2
    exact h1 h2
  have he : ∀ᶠ i in uf, Repeated (T.G i)
      (T.atSite (a 0) i) (T.atSite (a 1) i) (T.atSite (a 2) i) := by
    filter_upwards [hu (), heq] with i hi hi'
    rw [← hi'] at hi
    obtain ⟨z,hz,h⟩ := mem_image.mp hi
    rw [show T.atSite (a 0) i = z.1 from (congrFun h 0).symm,
        show T.atSite (a 1) i = z.2.1 from (congrFun h 1).symm,
        show T.atSite (a 2) i = z.2.2 from (congrFun h 2).symm]
    exact (mem_filter.mp hz).2
  have hne {x y : T.Point} (h : ∀ᶠ i in uf, T.atSite x i ≠ T.atSite y i) : x ≠ y :=
    fun h' => (h.and ((T.eq_iff _ _).mp h')).exists.elim fun _ h => h.1 h.2
  have he' : Repeated T.graph (a 0) (a 1) (a 2) := by
    refine ⟨hne (he.mono fun _ h => h.1), he.mono (fun _ h => h.2.1),
      he.mono (fun _ h => h.2.2.1), ?_⟩
    choose! z hz using show ∀ i, Repeated (T.G i) (T.atSite (a 0) i)
        (T.atSite (a 1) i) (T.atSite (a 2) i) → ∃ y, y ≠ T.atSite (a 2) i ∧
        (T.G i).Adj (T.atSite (a 0) i) y ∧ (T.G i).Adj (T.atSite (a 1) i) y from fun i h => h.2.2.2
    refine ⟨T.lift z, hne ?_, ?_, ?_⟩
    all_goals
      apply Eventually.mono (he.and (T.atSite_lift z))
      intro i hi
      rw [hi.2]
      exact (by first | exact (hz i hi.1).1 | exact (hz i hi.1).2.1 | exact (hz i hi.1).2.2)
  refine ⟨_,_,_,he', le_antisymm ?_ ht⟩
  have h := T.rank_dr (a 0) (show {a 2} ⊆ ({a 1, a 2} : Finset T.Point) from by simp)
  have h₀ := T.rank_inc he'.2.1.symm
  have h₁ := T.rank_inc he'.2.2.1.symm
  rw [pair_comm] at h₀ h₁
  linarith only [h,h₀,h₁,T.rank_vertex (a 2)]

end EP713.Tower
