import Submission.GrowShape

/-! Identifying vertices of powered growth with vertices of the routed skeleton.
The petal index on each private chain is moved onto its old edge, while no
index is retained on hubs or old roots. -/

namespace E571.Rooted
open Growth

noncomputable def growRootEquiv (P : Rooted) (m : ℕ) : (P.grow m).R ≃ Bool ⊕ P.R where
  toFun
    | ⟨.inl b, _⟩ => .inl b
    | ⟨.inr (.inl v), h⟩ => .inr ⟨v, (P.mem_grow_roots m _).mp h⟩
    | ⟨.inr (.inr _), h⟩ => False.elim ((P.mem_grow_roots m _).mp h)
  invFun
    | .inl b => ⟨.inl b, (P.mem_grow_roots m _).mpr trivial⟩
    | .inr v => ⟨.inr (.inl v.val), (P.mem_grow_roots m _).mpr v.property⟩
  left_inv := by
    rintro ⟨b | v | z,h⟩
    · rfl
    · rfl
    · exact False.elim ((P.mem_grow_roots m _).mp h)
  right_inv := by rintro (b|v) <;> rfl

private def shuffle (P : Rooted) (m t : ℕ) :
    ((Bool ⊕ P.R) ⊕ Fin t × (P.U ⊕ P.E × Fin m)) ≃ SV (P.power t) m where
  toFun
    | .inl (.inl b) => .inl b
    | .inl (.inr r) => .inr (.inl (.inl r))
    | .inr (k,.inl u) => .inr (.inl (.inr (k,u)))
    | .inr (k,.inr (e,j)) => .inr (.inr ((k,e),j))
  invFun
    | .inl b => .inl (.inl b)
    | .inr (.inl (.inl r)) => .inl (.inr r)
    | .inr (.inl (.inr (k,u))) => .inr (k,.inl u)
    | .inr (.inr ((k,e),j)) => .inr (k,.inr (e,j))
  left_inv := by rintro ((b|r)|⟨k,u|⟨e,j⟩⟩) <;> rfl
  right_inv := by rintro (b|(r|⟨k,u⟩)|⟨⟨k,e⟩,j⟩) <;> rfl

/-- Canonical identification of hub, old vertex and chain-interior roles. -/
noncomputable def growPowerEquiv (P : Rooted) (m t : ℕ) :
    (P.grow m).PV t ≃ SV (P.power t) m :=
  ((P.growRootEquiv m).sumCongr ((Equiv.refl (Fin t)).prodCongr (P.growUnrootEquiv m))).trans
    (shuffle P m t)

/-- Put a whole old-template chain, with its ends, in the `k`th petal. -/
noncomputable def growLift (P : Rooted) (m : ℕ) {t : ℕ} (k : Fin t) :
    SV P.toShape m → SV (P.power t) m
  | .inl b => .inl b
  | .inr (.inl v) => .inr (.inl (P.place k v))
  | .inr (.inr (e,j)) => .inr (.inr ((k,e),j))

private theorem place_root (P : Rooted) {t : ℕ} (k : Fin t) {v : P.V} (h : v ∈ P.roots) :
    P.place k v = .inl ⟨v,h⟩ := by classical simp [place,h]

private theorem place_unroot (P : Rooted) {t : ℕ} (k : Fin t) {v : P.V} (h : v ∉ P.roots) :
    P.place k v = .inr (k,⟨v,h⟩) := by classical simp [place,h]

/-- Index movement commutes with placing a vertex in a petal. -/
@[simp] theorem growPowerEquiv_place (P : Rooted) (m : ℕ) {t : ℕ} (k : Fin t) (w : SV P.toShape m) :
    P.growPowerEquiv m t ((P.grow m).place k w) = P.growLift m k w := by
  rcases w with b | v | z
  · rw [place_root _ k ((P.mem_grow_roots m (.inl b)).mpr trivial)]; rfl
  · change P.growPowerEquiv m t ((P.grow m).place k (.inr (.inl v))) = .inr (.inl (P.place k v))
    by_cases h : v ∈ P.roots
    · rw [place_root _ k ((P.mem_grow_roots m (.inr (.inl v))).mpr h), place_root _ k h]; rfl
    · rw [place_unroot _ k (h ∘ (P.mem_grow_roots m (.inr (.inl v))).mp), place_unroot _ k h]; rfl
  · rw [place_unroot _ k ((P.mem_grow_roots m (.inr (.inr z))).mp)]; rfl

@[simp] theorem side_growLift (P : Rooted) (m : ℕ) {t : ℕ} (k : Fin t) (w : SV P.toShape m) :
    Growth.side (P.power t) m (P.growLift m k w) = Growth.side P.toShape m w := by
  rcases w with b | v | ⟨e,j⟩
  · rfl
  · change oldSide m (P.side (P.forget (P.place k v))) = oldSide m (P.side v)
    rw [forget_place]
  · rfl

/-- A lifted chain runs along precisely the edge indexed by `(k,e)` in the power. -/
@[simp] theorem growLift_at (P : Rooted) (m : ℕ) {t : ℕ} (k : Fin t) (e : P.E) (i : Fin (m+2)) :
    P.growLift m k (vertexAt e i) = vertexAt (H := P.power t) (k,e) i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · rw [Fin.succ_last, at_last]
      exact (at_last (H := P.power t) (m := m) (k,e)).symm
    · rw [at_inner]
      exact (at_inner (H := P.power t) (k,e) j).symm

/-- A shared root can be represented in any one of the petals of a positive power. -/
theorem exists_place_of_pos (P : Rooted) {t : ℕ} (ht : 0 < t) (v : P.PV t) :
    ∃ (k : Fin t) (w : P.V), P.place k w = v := by
  rcases v with ⟨x,h⟩ | ⟨k,x,h⟩
  · exact ⟨⟨0,ht⟩,x,place_root _ _ h⟩
  · exact ⟨k,x,place_unroot _ _ h⟩

end E571.Rooted
