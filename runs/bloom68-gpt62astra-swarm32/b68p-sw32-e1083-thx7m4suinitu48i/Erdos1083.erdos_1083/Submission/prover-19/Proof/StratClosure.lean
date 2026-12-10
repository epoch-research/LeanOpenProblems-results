import FormalConjecturesUtil

/-! .                                                              

                                                                                    
                                                                                     
                                                                                       
                                                                                       
                                                                                              
-/

namespace Erdos1083.Strat
open Finset
open scoped Classical
noncomputable section

section Generator

variable {I R : Type*} [Fintype I]

/-- .                                                                                  -/
def gens (V : I → R → R) (H : Finset R) : ℕ → Finset R := by
  classical
  exact fun n => Nat.rec (motive := fun _ => Finset R) H
    (fun _ S => S ∪ univ.biUnion (fun i => S.image (V i))) n

@[simp] theorem gens_zero (V : I → R → R) (H : Finset R) : gens V H 0 = H := rfl

theorem gens_succ (V : I → R → R) (H : Finset R) (n : ℕ) :
    gens V H (n+1) = gens V H n ∪ (univ.biUnion (fun i => (gens V H n).image (V i))) := by
  classical
  rfl

theorem gens_mono (V : I → R → R) (H : Finset R) : Monotone (gens V H) := by
  classical
  apply monotone_nat_of_le_succ
  exact fun n => by rw [gens_succ]; exact Finset.subset_union_left

/-- .                                                                             
                                                                                     -/
theorem exists_failed_step {V : I → R → R} {H : Finset R} {good : R → Prop}
    (hH : ∀ q ∈ H, good q) {n : ℕ} (h : ¬∀ q ∈ gens V H n, good q) :
    ∃ q ∈ gens V H n, good q ∧ ∃ i, ¬good (V i q) := by
  classical
  induction n with
  | zero => exact (h hH).elim
  | succ n ih =>
    by_cases hn : ∀ q ∈ gens V H n, good q
    · obtain ⟨z,hz,hz'⟩ := not_forall.mp h |>.imp fun _ hh => Classical.not_imp.mp hh
      rw [gens_succ] at hz
      rcases Finset.mem_union.mp hz with hz | hz
      · exact (hz' (hn _ hz)).elim
      · obtain ⟨i, -, qi⟩ := Finset.mem_biUnion.mp hz
        obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp qi
        exact ⟨q,gens_mono V H (Nat.le_succ n) hq,hn _ hq,i,hz'⟩
    · obtain ⟨q,hq,hq',i,hi⟩ := ih hn
      exact ⟨q,gens_mono V H (Nat.le_succ n) hq,hq',i,hi⟩

variable [CommRing R] [IsNoetherianRing R]

/-- .                                                                                  
                                                                                       -/
theorem exists_closed_system (V : I → R → R) (H : Finset R) :
    ∃ n : ℕ, ∀ i (q : ↥(gens V H n)), ∃ a : ↥(gens V H n) → R,
      V i q = ∑ r, a r * r.1 := by
  classical
  let g : ℕ →o Submodule R R :=
    ⟨fun n => Submodule.span R (gens V H n : Set R),
     fun _ _ hij => Submodule.span_mono (gens_mono V H hij)⟩
  obtain ⟨n,hn⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance g
  use n
  intro i q
  have hgen : V i q.1 ∈ gens V H (n+1) := by
    rw [gens_succ]
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨i, mem_univ _, Finset.mem_image.mpr ⟨q.1,q.2,rfl⟩⟩)
  have hmem : V i q.1 ∈ g n := by
    rw [hn (n+1) (Nat.le_succ n)]
    exact Submodule.subset_span hgen
  obtain ⟨a,ha⟩ := Submodule.mem_span_finset'.mp hmem
  exact ⟨a,ha.symm⟩

/-- .                                                                                
                                                                           -/
structure Cert (V : I → R → R) (H : Finset R) where
  m : ℕ
  Z : Fin m → R
  A : I → Fin m → Fin m → R
  covers : ∀ h ∈ H, h ∈ Set.range Z
  closed : ∀ i j, V i (Z j) = ∑ l, A i j l * Z l
  locate : ∀ good : R → Prop, (∀ h ∈ H, good h) →
    (∀ j, good (Z j)) ∨ ∃ j i, good (Z j) ∧ ¬good (V i (Z j))

/-- .                                                                                -/
theorem cert_nonempty (V : I → R → R) (H : Finset R) : Nonempty (Cert V H) := by
  classical
  obtain ⟨n, hn⟩ := exists_closed_system V H
  let S := gens V H n
  choose a ha using hn
  let e := Fintype.equivFin ↥S
  let z (j : Fin (Fintype.card ↥S)) := (e.symm j : R)
  refine ⟨{ m := Fintype.card ↥S, Z := z, A := fun i j l => a i (e.symm j) (e.symm l),
            covers := ?_, closed := ?_, locate := ?_ }⟩
  · intro h hh
    have h' : h ∈ S := gens_mono V H (Nat.zero_le n) (by simpa using hh)
    exact ⟨e ⟨h,h'⟩, by simp [z]⟩
  · intro i j
    rw [ha i (e.symm j)]
    exact (e.symm.sum_comp (fun l => a i (e.symm j) l * l.1)).symm
  · intro good hh
    by_cases allgood : ∀ q ∈ S, good q
    · exact Or.inl fun j => allgood _ (e.symm j).property
    · obtain ⟨q,hq,hq',i,hi⟩ := exists_failed_step (V := V) (n := n) hh allgood
      exact Or.inr ⟨e ⟨q,hq⟩,i,by simpa [z] using hq',by simpa [z] using hi⟩

end Generator
end
end Erdos1083.Strat
