import Submission.Signals

/-! # Fresh routes from the active centres to one shared mark -/
namespace E571.KillPath
open Finset PathCap

variable {n ℓ t budget : ℕ} {H : Host n}

/-- One route per slice. Interiors miss the protected set *and* each other. -/
structure Routes (H : Host n) (ℓ : ℕ) (x : Fin t → Fin n) (z : Fin n) (X : Finset (Fin n)) where
  path : Fin t → Path H ℓ
  first : ∀ i, (path i).pt 0 = x i
  last : ∀ i, (path i).pt ℓ = z
  avoid : ∀ i u, 0 < u → u < ℓ → (path i).pt u ∉ X
  apart : ∀ i j, i ≠ j → ∀ u, 0 < u → u < ℓ → ∀ v, 0 < v → v < ℓ →
    (path i).pt u ≠ (path j).pt v

/-- Protecting the entire next path costs at most `ℓ+1` more labels.
`Ample` allows the start and the shared end in the protected set. -/
theorem fresh_routes (x : Fin t → Fin n) (z : Fin n) (amp : ∀ i, Ample H ℓ budget (x i) z)
    (X : Finset (Fin n)) (room : X.card + t*(ℓ+1) ≤ budget) : Nonempty (Routes H ℓ x z X) := by
  classical
  induction t generalizing X with
  | zero => exact ⟨⟨Fin.elim0,fun i => i.elim0,fun i => i.elim0,fun i => i.elim0,fun i => i.elim0⟩⟩
  | succ t ih =>
    obtain ⟨p,h₀,hℓ,hX⟩ := amp 0 X (by omega)
    let S := (range (ℓ+1)).image p.pt
    have memS (u : ℕ) (hu : u ≤ ℓ) : p.pt u ∈ S := mem_image_of_mem _ (mem_range.mpr (by omega))
    have hS : #S ≤ ℓ+1 := card_image_le.trans (card_range _).le
    have next : #(X ∪ S) + t*(ℓ+1) ≤ budget := by
      have := (card_union_le X S).trans (Nat.add_le_add_left hS _)
      rw [Nat.succ_mul] at room; omega
    obtain ⟨r⟩ := ih (fun i => x i.succ) (fun i => amp i.succ) (X ∪ S) next
    refine ⟨⟨Fin.cons p r.path,Fin.cases h₀ r.first,Fin.cases hℓ r.last,?_,?_⟩⟩
    · intro i; refine Fin.cases hX (fun j u h h' hx => r.avoid j u h h' (mem_union_left _ hx)) i
    · intro i; refine Fin.cases ?_ (fun i' => ?_) i <;> intro j <;> refine Fin.cases ?_ (fun j' => ?_) j
      · exact fun h => (h rfl).elim
      · intro _ u _ hu v hv hv' he; apply r.avoid j' v hv hv'
        exact mem_union_right _ (he ▸ memS u hu.le)
      · intro _ u hu hu' v _ hv he; apply r.avoid i' u hu hu'
        exact mem_union_right _ (he.symm ▸ memS v hv.le)
      · exact fun h => r.apart i' j' (fun e => h (congrArg Fin.succ e))

/-- Once the distinct starts are protected, the only permitted coincidence
between different slices is the common last position. -/
theorem Routes.collision {x : Fin t → Fin n} {z : Fin n} {X : Finset (Fin n)} (r : Routes H ℓ x z X)
    (inj : Function.Injective x) (used : ∀ i, x i ∈ X) {i j : Fin t} {u v : ℕ} (hu : u ≤ ℓ) (hv : v ≤ ℓ)
    (eqn : (r.path i).pt u = (r.path j).pt v) : u = v ∧ (i = j ∨ u = ℓ) := by
  by_cases h : i = j
  · subst j; exact ⟨(r.path i).pt_inj hu hv eqn,Or.inl rfl⟩
  have last_eq := (r.last i).trans (r.last j).symm
  by_cases hu' : u = ℓ
  · subst u; exact ⟨(r.path j).pt_inj le_rfl hv (last_eq.symm.trans eqn),Or.inr rfl⟩
  have hv' : v ≠ ℓ := fun he => hu' ((r.path i).pt_inj hu le_rfl (eqn.trans (he ▸ last_eq.symm)))
  by_cases h₀ : u = 0
  · subst u; rw [r.first] at eqn
    by_cases hv₀ : v = 0
    · subst v; exact (h (inj (eqn.trans (r.first j)))).elim
    · exact (r.avoid j v (by omega) (by omega) (eqn ▸ used i)).elim
  by_cases hv₀ : v = 0
  · subst v; rw [r.first] at eqn; exact (r.avoid i u (by omega) (by omega) (eqn.symm ▸ used j)).elim
  · exact (r.apart i j h u (by omega) (by omega) v (by omega) (by omega) eqn).elim

end E571.KillPath
