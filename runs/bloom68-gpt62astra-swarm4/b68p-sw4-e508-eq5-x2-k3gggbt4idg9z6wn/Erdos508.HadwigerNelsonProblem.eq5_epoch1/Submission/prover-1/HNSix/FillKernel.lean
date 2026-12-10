import Submission.HNSix.FillDefs

/-! Coning criterion for F₂ cycles. We only need to cone the **support** of the
cycle, not the whole graph. Coning non-apex edges fixes their coefficients by
construction; Euler parity forces the remaining coefficients. -/
namespace HNSix.Degree.FillKernel
open scoped Classical

structure Cycle (P : H → H → Prop) where
  d : H → H → Bit
  sym : ∀ i j, d i j = d j i
  diag : ∀ i, d i i = 0
  row : ∀ i, ∑ j, d i j = 0
  edge : ∀ i j, d i j ≠ 0 → P i j

namespace Cycle

variable {P : H → H → Prop} (c : Cycle P)

noncomputable def supp : Finset H := Finset.univ.filter (fun i => ∃ j, c.d i j ≠ 0)

@[simp] theorem mem_supp {i : H} : i ∈ c.supp ↔ ∃ j, c.d i j ≠ 0 := by simp [supp]

theorem supp_sub {A : Finset H} (onA : ∀ i j, P i j → i ∈ A) : c.supp ⊆ A := by
  intro i hi
  obtain ⟨j,hj⟩ := (mem_supp _).mp hi
  exact onA i j (c.edge i j hj)

noncomputable def star (A : Finset H) (P : H → H → Prop) (a : H) :=
  A.filter (fun j => j = a ∨ P a j)

/-- Each supported vertex has at least two distinct neighbors. -/
theorem three_star {a : H} (ha : a ∈ c.supp) : 3 ≤ (star c.supp P a).card := by
  obtain ⟨i,hi⟩ := (mem_supp _).mp ha
  obtain ⟨j,hji,hj⟩ : ∃ j, j ≠ i ∧ c.d a j ≠ 0 := by
    by_contra! h
    exact hi <| (Finset.sum_eq_single (s := Finset.univ) (f := c.d a) i (fun j _ hji => h j hji) (by simp)).symm.trans (c.row a)
  have hia : i ≠ a := by rintro rfl; exact hi (c.diag _)
  have hja : j ≠ a := by rintro rfl; exact hj (c.diag _)
  have hm (k : H) (hk : c.d a k ≠ 0) : k ∈ star c.supp P a :=
    Finset.mem_filter.mpr ⟨(mem_supp _).mpr ⟨a, (c.sym k a).trans_ne hk⟩, Or.inr (c.edge a k hk)⟩
  have hsub : {a,i,j} ⊆ star c.supp P a := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨Finset.mem_filter.mpr ⟨ha,Or.inl rfl⟩, hm _ hi, hm _ hj⟩
  simpa [hia.symm,hja.symm,hji.symm] using Finset.card_le_card hsub

def Solved := ∃ C : Lens.Chain,
  (∀ t ∈ C, t.card = 3 ∧ ∀ i ∈ t, ∀ j ∈ t, i ≠ j → P i j) ∧
  ∀ i j, Lens.coeff C i j = c.d i j

private theorem coeff_row {C : Lens.Chain} (h : ∀ t ∈ C, t.card = 3) (i : H) :
    ∑ j, Lens.coeff C i j = 0 := by
  have he := Lens.even_oddGraph h i
  rw [← ZMod.natCast_eq_zero_iff_even, ← SimpleGraph.card_neighborFinset_eq_degree,
    SimpleGraph.neighborFinset_eq_filter, ← Finset.sum_boole] at he
  have bit : ∀ a : Bit, (if a = 1 then 1 else 0) = a := by decide
  change (∑ j, if Lens.coeff C i j = 1 then (1 : Bit) else 0) = 0 at he
  simpa only [bit] using he

private theorem coeff_symm (C : Lens.Chain) (i j : H) : Lens.coeff C i j = Lens.coeff C j i := by
  simp only [Lens.coeff]; congr 1; funext t; congr 1; apply propext; tauto

/-- Cone from any vertex adjacent to every *other* vertex of the odd support. -/
theorem cone (sym : ∀ {i j}, P i j → P j i) (a : H) (cover : ∀ i ∈ c.supp, i ≠ a → P a i) : c.Solved := by
  let C : Lens.Chain := Finset.univ.filter (fun t => ∃ i j : H,
    i ≠ a ∧ j ≠ a ∧ c.d i j ≠ 0 ∧ t = {a,i,j})
  have cmem {t : Finset H} : t ∈ C ↔ ∃ i j : H, i ≠ a ∧ j ≠ a ∧ c.d i j ≠ 0 ∧ t = {a,i,j} := by
    simp [C]
  have cardGood (t : Finset H) (ht : t ∈ C) : t.card = 3 ∧ ∀ i ∈ t, ∀ j ∈ t, i ≠ j → P i j := by
    obtain ⟨i,j,hi,hj,hij,rfl⟩ := cmem.mp ht
    have ne : i ≠ j := by rintro rfl; exact hij (c.diag i)
    have hai := cover i ((mem_supp _).mpr ⟨j,hij⟩) hi
    have haj := cover j ((mem_supp _).mpr ⟨i,(c.sym j i).trans_ne hij⟩) hj
    have hp := c.edge i j hij
    refine ⟨by simp [hi.symm,hj.symm,ne],?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro k (rfl|rfl|rfl) l (rfl|rfl|rfl) h <;> first | contradiction | assumption | exact sym (by assumption)
  have off (i j : H) (hi : i ≠ a) (hj : j ≠ a) : Lens.coeff C i j = c.d i j := by
    by_cases he : i = j
    · subst j; simp [Lens.coeff,c.diag]
    have single {t : Finset H} (ht : t ∈ C) (hi' : i ∈ t) (hj' : j ∈ t) :
        t = {a,i,j} ∧ c.d i j ≠ 0 := by
      obtain ⟨u,v,hu,hv,h,rfl⟩ := cmem.mp ht
      simp only [Finset.mem_insert, Finset.mem_singleton, hi,hj,false_or] at hi' hj'
      rcases hi' with rfl|rfl <;> rcases hj' with rfl|rfl <;> first | contradiction | exact ⟨rfl,h⟩ | exact ⟨by ext; simp; tauto,(c.sym i j).trans_ne h⟩
    rw [Lens.coeff, Finset.sum_boole]
    by_cases hz : c.d i j = 0
    · have emp : C.filter (fun t => i ≠ j ∧ i ∈ t ∧ j ∈ t) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro t ht; obtain ⟨hc,_,hit,hjt⟩ := Finset.mem_filter.mp ht
        exact (single hc hit hjt).2 hz
      simp [emp,hz]
    · have one : C.filter (fun t => i ≠ j ∧ i ∈ t ∧ j ∈ t) = {{a,i,j}} := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hc,_,hit,hjt⟩; exact (single hc hit hjt).1
        · rintro rfl; exact ⟨cmem.mpr ⟨i,j,hi,hj,hz,rfl⟩,he, by simp,by simp⟩
      have bit : ∀ x : Bit, x ≠ 0 → 1 = x := by decide
      rw [one, Finset.card_singleton, Nat.cast_one]
      exact bit (c.d i j) hz
  have col (i : H) (hi : i ≠ a) : Lens.coeff C i a = c.d i a := by
    have h : ∑ j, (Lens.coeff C i j - c.d i j) = 0 := by
      rw [Finset.sum_sub_distrib, coeff_row (fun t ht => (cardGood t ht).1), c.row, sub_self]
    rw [Finset.sum_eq_single (s := Finset.univ) a (fun j _ hj => sub_eq_zero.mpr (off _ _ hi hj)) (by simp)] at h
    exact sub_eq_zero.mp h
  refine ⟨C,cardGood,fun i j => ?_⟩
  by_cases hi : i = a <;> by_cases hj : j = a
  · subst i; subst j; simp [Lens.coeff,c.diag]
  · subst i; rw [coeff_symm, col _ hj, c.sym]
  · subst j; exact col i hi
  · exact off i j hi hj

/-- At most three supported vertices: a nonempty support is a triangle. -/
theorem small (sym : ∀ {i j}, P i j → P j i) (hs : c.supp.card ≤ 3) : c.Solved := by
  rcases c.supp.eq_empty_or_nonempty with he | ⟨a,ha⟩
  · exact c.cone sym 0 (by simp [he])
  have eq := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (hs.trans (c.three_star ha))
  apply c.cone sym a
  intro i hi hn
  exact ((Finset.mem_filter.mp (eq.symm ▸ hi)).2).resolve_left hn

end Cycle
end HNSix.Degree.FillKernel
