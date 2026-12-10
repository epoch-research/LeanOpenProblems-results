import FormalConjecturesUtil

/-! Cutting edge-permutation orbits at marked break positions into successor runs. -/
namespace Wheel184
open Equiv Equiv.Perm
universe u
variable {I : Type u} [Fintype I] [DecidableEq I]

/-- A cyclic break between `b` and `P b` indexes the run beginning with `P b`. -/
structure PermRuns (P : Perm I) (B : Finset I) where
  run : B → List I
  nonempty : ∀ b, run b ≠ []
  start_eq : ∀ b, (run b).head (nonempty b) = P b
  next : B ≃ B
  end_eq : ∀ b, (run b).getLast (nonempty b) = (next b : I)
  chain : ∀ b, (run b).IsChain (fun i j ↦ i ∉ B ∧ P i = j)
  nodup : ∀ b, (run b).Nodup
  covers : ∀ i, ∃! b, i ∈ run b

section
variable (P : Perm I) (B : Finset I) (hit : ∀ i, ∃ b ∈ B, P.SameCycle i b)
include hit

omit [DecidableEq I] in
private lemma pow_to_break (x : I) : ∃ k : ℕ, (P ^ k) x ∈ B := by
  obtain ⟨b, hb, h⟩ := hit x
  obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
  exact ⟨k, hk ▸ hb⟩

private noncomputable def arrival (x : I) : ℕ := Nat.find (pow_to_break P B hit x)

private lemma arrival_mem (x : I) : (P ^ arrival P B hit x) x ∈ B :=
  Nat.find_spec (pow_to_break P B hit x)

private lemma before_arrival (x : I) {k : ℕ} (hk : k < arrival P B hit x) : (P ^ k) x ∉ B :=
  Nat.find_min (pow_to_break P B hit x) hk

private noncomputable def path (b : B) : List I :=
  List.iterate P (P b) (arrival P B hit (P b) + 1)

private lemma path_len (b : B) : (path P B hit b).length = arrival P B hit (P b) + 1 :=
  List.length_iterate ..

private lemma path_nn (b : B) : path P B hit b ≠ [] := by
  intro h
  have hh := path_len P B hit b
  rw [h, List.length_nil] at hh
  omega

private lemma path_at (b : B) (i : ℕ) (hi : i < (path P B hit b).length) :
    (path P B hit b)[i] = (P ^ i) (P b) := by
  simp only [path, List.getElem_iterate, iterate_eq_pow]

private lemma path_start (b : B) : (path P B hit b).head (path_nn P B hit b) = P b := by
  rw [List.head_eq_getElem, path_at]
  rfl

private lemma path_end (b : B) :
    (path P B hit b).getLast (path_nn P B hit b) = (P ^ arrival P B hit (P b)) (P b) := by
  rw [List.getLast_eq_getElem, path_at, path_len]
  simp

private lemma path_chain (b : B) :
    (path P B hit b).IsChain (fun i j ↦ i ∉ B ∧ P i = j) := by
  apply List.isChain_iff_getElem.mpr
  intro i hi
  rw [path_len] at hi
  simp only [path_at, pow_succ', mul_apply]
  exact ⟨before_arrival P B hit _ (by omega), trivial⟩

private lemma path_mem {b : B} {x : I} :
    x ∈ path P B hit b ↔ ∃ i ≤ arrival P B hit (P b), x = (P ^ i) (P b) := by
  simp only [path, List.mem_iterate, iterate_eq_pow, Nat.lt_succ_iff]

private lemma index_le {b c : B} {i j : ℕ} (hi : i ≤ arrival P B hit (P b))
    (h : (P ^ i) (P b) = (P ^ j) (P c)) : i ≤ j := by
  by_contra! hj
  obtain ⟨k, hk⟩ : ∃ k, i = (j + 1) + k := ⟨i - (j + 1), by omega⟩
  have hk' : k < arrival P B hit (P b) := by omega
  rw [hk, pow_add, mul_apply, ← mul_apply (P ^ j) P, ← pow_succ P j] at h
  have h' := (P ^ (j+1)).injective h
  exact (before_arrival P B hit (P b) hk') (h' ▸ c.2)

private lemma path_unique {b c : B} {x : I} (hb : x ∈ path P B hit b) (hc : x ∈ path P B hit c) : b = c := by
  obtain ⟨i, hi, rfl⟩ := (path_mem P B hit).mp hb
  obtain ⟨j, hj, h⟩ := (path_mem P B hit).mp hc
  obtain rfl : i = j := le_antisymm (index_le P B hit hi h) (index_le P B hit hj h.symm)
  exact Subtype.ext (P.injective ((P ^ i).injective h))

private lemma path_nd (b : B) : (path P B hit b).Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro ⟨i, hi⟩ ⟨j, hj⟩ h
  change (path P B hit b)[i] = (path P B hit b)[j] at h
  rw [path_at, path_at] at h
  rw [path_len] at hi hj
  apply Fin.ext
  exact le_antisymm (index_le P B hit (by omega : i ≤ _) h) (index_le P B hit (by omega : j ≤ _) h.symm)

private lemma covered_succ {x : I} (hx : ∃ b, x ∈ path P B hit b) : ∃ b, P x ∈ path P B hit b := by
  by_cases hh : x ∈ B
  · exact ⟨⟨x, hh⟩, (path_mem P B hit).mpr ⟨0, by omega, rfl⟩⟩
  obtain ⟨b, hb⟩ := hx
  obtain ⟨i, hi, rfl⟩ := (path_mem P B hit).mp hb
  have hlt : i < arrival P B hit (P b) := lt_of_le_of_ne hi (fun he ↦ hh (he ▸ arrival_mem P B hit _))
  exact ⟨b, (path_mem P B hit).mpr ⟨i+1, by omega, by rw [pow_succ', mul_apply]⟩⟩

private lemma path_cover (x : I) : ∃ b, x ∈ path P B hit b := by
  obtain ⟨b, hb, h⟩ := hit x
  have hbx : P.SameCycle (P b) x := h.symm.apply_left
  obtain ⟨k, hk⟩ := hbx.exists_nat_pow_eq
  rw [← hk]
  clear hk
  induction k with
  | zero => exact ⟨⟨b, hb⟩, (path_mem P B hit).mpr ⟨0, by omega, rfl⟩⟩
  | succ k ih =>
    rw [pow_succ', mul_apply]
    exact covered_succ P B hit ih

/-- Every permutation circuit that hits a break decomposes into successor runs. -/
theorem nonempty_runs : Nonempty (PermRuns P B) := by
  let succBreak : B → B := fun b ↦ ⟨(P ^ arrival P B hit (P b)) (P b), arrival_mem P B hit _⟩
  have hs (b : B) : (succBreak b : I) ∈ path P B hit b :=
    (path_mem P B hit).mpr ⟨_, le_rfl, rfl⟩
  have hinj : Function.Injective succBreak := fun b c h ↦ path_unique P B hit (hs b) (h ▸ hs c)
  exact ⟨⟨path P B hit, path_nn P B hit, path_start P B hit,
    Equiv.ofBijective succBreak ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩, path_end P B hit,
    path_chain P B hit, path_nd P B hit, fun i ↦ by
      obtain ⟨b, hb⟩ := path_cover P B hit i
      exact ⟨b, hb, fun c hc ↦ path_unique P B hit hc hb⟩⟩⟩

end

omit [DecidableEq I] in
/-- Concatenating the runs in any enumeration of their start breaks lists each edge once. -/
lemma PermRuns.flatten_perm {P : Perm I} {B : Finset I} (R : PermRuns P B) :
    ((Finset.univ : Finset B).toList.flatMap R.run).Perm (Finset.univ : Finset I).toList := by
  have nd : ((Finset.univ : Finset B).toList.flatMap R.run).Nodup := by
    apply List.nodup_flatMap.mpr
    refine ⟨fun i _ ↦ R.nodup i, ?_⟩
    apply (Finset.nodup_toList Finset.univ).imp
    intro i j hij x hx hx'
    obtain ⟨b, _, hb⟩ := R.covers x
    exact hij ((hb i hx).trans (hb j hx').symm)
  apply (List.perm_ext_iff_of_nodup nd (Finset.nodup_toList _)).mpr
  intro x
  obtain ⟨b, hb, _⟩ := R.covers x
  simp [List.mem_flatMap, show ∃ i, x ∈ R.run i from ⟨b, hb⟩]

end Wheel184
