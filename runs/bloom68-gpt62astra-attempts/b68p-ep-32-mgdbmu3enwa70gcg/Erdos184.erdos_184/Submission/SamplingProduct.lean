import Submission.LocalDefs

/-!
# A finite product sampling lemma

Color the elements of a finite type independently and uniformly with `q` colors.
The density of a cylinder event is a power of the density of its allowed colors.
Two union bounds let us take the zero color class so that it hits every member
of one family of sets and contains no member of another.
-/

open Finset

namespace Weighted184.Sampling

private noncomputable def cylinder {E C : Type*} [Fintype E] [Fintype C]
    (s : Finset E) (t : Finset C) : Finset (E → C) := by
  classical
  exact Fintype.piFinset (fun e => if e ∈ s then t else univ)

private theorem mem_cylinder {E C : Type*} [Fintype E] [Fintype C]
    {s : Finset E} {t : Finset C} {c : E → C} :
    c ∈ cylinder s t ↔ ∀ e ∈ s, c e ∈ t := by
  classical
  rw [cylinder, Fintype.mem_piFinset]
  constructor
  · intro h e he
    simpa [he] using h e
  · intro h e
    by_cases he : e ∈ s <;> simp [he, h]

open Classical in
private theorem dens_cylinder {E C : Type*} [Fintype E] [Fintype C] [Nonempty C]
    (s : Finset E) (t : Finset C) : (cylinder s t).dens = t.dens ^ s.card := by
  classical
  have pi_dens (f : E → Finset C) : (Fintype.piFinset f).dens = ∏ e, (f e).dens := by
    simp [Finset.dens, Finset.prod_div_distrib]
  rw [cylinder, pi_dens]
  simp [apply_ite Finset.dens]

/-- Hit every `m`-set in `block`, without containing any `t`-set in `forbid`,
when the sum of the two finite union bounds is strictly less than one. -/
theorem exists_hit_avoid {E I J : Type*} [Fintype E] [Fintype I] [Fintype J]
    {q m t : ℕ} [NeZero q] (block : I → Finset E) (forbid : J → Finset E)
    (hb : ∀ i, (block i).card = m) (hf : ∀ j, (forbid j).card = t)
    (hp : (Fintype.card I : ℚ≥0) * (((q - 1 : ℕ) : ℚ≥0) / q) ^ m +
      (Fintype.card J : ℚ≥0) * (1 / (q : ℚ≥0)) ^ t < 1) :
    ∃ S : Finset E, (∀ i, ∃ e ∈ block i, e ∈ S) ∧ ∀ j, ¬ forbid j ⊆ S := by
  classical
  let nz := (univ : Finset (Fin q)).erase 0
  let z : Finset (Fin q) := {0}
  let M := univ.biUnion (fun i => cylinder (block i) nz)
  let F := univ.biUnion (fun j => cylinder (forbid j) z)
  have hM : M.dens ≤ (Fintype.card I : ℚ≥0) * (((q - 1 : ℕ) : ℚ≥0) / q) ^ m := by
    apply Finset.dens_biUnion_le.trans
    simp only [dens_cylinder, hb]
    simp [nz, Finset.dens, Finset.card_erase_of_mem]
  have hF : F.dens ≤ (Fintype.card J : ℚ≥0) * (1 / (q : ℚ≥0)) ^ t := by
    apply Finset.dens_biUnion_le.trans
    simp only [dens_cylinder, hf]
    simp [z, Finset.dens]
  have hlt := ((Finset.dens_union_le M F).trans (add_le_add hM hF)).trans_lt hp
  obtain ⟨c, hc⟩ : ∃ c : E → Fin q, c ∉ M ∪ F := by
    by_contra! h
    have he : M ∪ F = univ := Finset.eq_univ_of_forall h
    simp [he] at hlt
  refine ⟨univ.filter (fun e => c e = 0), ?_, ?_⟩
  · intro i
    by_contra! h
    apply hc (mem_union_left _ (mem_biUnion.mpr ⟨i, mem_univ _, mem_cylinder.mpr ?_⟩))
    intro e he
    simpa [nz] using h e he
  · intro j hj
    apply hc (mem_union_right _ (mem_biUnion.mpr ⟨j, mem_univ _, mem_cylinder.mpr ?_⟩))
    intro e he
    simpa [z] using hj he

end Weighted184.Sampling
