import Submission.Upper.MarkDefs

/-! # The base slots of a join on a through-flower -/

namespace Erdos571.Hub.Mark
open Finset SimpleGraph Batch

variable {h k P t : ℕ} {a : Hubs h → ℕ} {hk : 2 ≤ k}
variable {M C : Finset (Hubs h)} {B : Interval h} {lab : Root a → Role a k}
variable {V : Type} {G : SimpleGraph V} {O : Finset (Interval.Row a k G)} {f : Interval.Row a k G}

/-- Although `Petals` does not assume containment of `C`, every outside hub
is frozen by the bin, hence cannot satisfy its all-private-roles-free clause. -/
theorem Petals.subset_inside (p : Petals B hk C O f P) : C ⊆ B.inside := by
  classical
  obtain ⟨S,hS,-,-,-,-,free⟩ := p
  intro i hi
  by_contra hout
  have cap : i < B.l ∨ B.r < i := by
    simpa only [Interval.mem_inside,not_and_or,not_le] using hout
  have frozen : hub (a:=a) (k:=k) i ∈ B.frozen hk := (B.mem_frozen hk).mpr (Or.inr cap)
  apply free (hub i) (Or.inl (mem_image_of_mem _ hi))
  exact fun g hg g' hg' ↦ B.pinned hk O (fun g ↦ ⇑g) _ frozen g (hS hg) g' (hS hg')

/-- Select distinct original rows. On their base slots the only allowed
cross-sheet collisions are at new anchors, with precisely the centre's names. -/
theorem Petals.base_rows (p : Petals B hk C O f P) (mv : Move M C B hk lab)
    (typed : TypedOn O (fun g ↦ ⇑g)) (ht : t ≤ P) :
    ∃ rows : Fin t ↪ Interval.Row a k G, (∀ j, rows j ∈ O) ∧
      (∀ j r, Anchor (M ∪ C) r → rows j (mv.coord r) = f (name mv.newLab r)) ∧
      ∀ z w x y, Base M C x → Base M C y → rows z (mv.coord x) = rows w (mv.coord y) →
        x = y ∧ (Anchor (M ∪ C) x ∨ z = w) := by
  classical
  have sub := p.subset_inside
  obtain ⟨S,hS,hf,hP,flower,pin,free⟩ := p
  obtain ⟨rows : Fin t ↪ Interval.Row a k G, hrs⟩ := Function.Embedding.exists_of_card_le_finset
    (α := Fin t) (s := S) (by simpa using ht.trans hP)
  have memR (j : Fin t) : rows j ∈ S := hrs ⟨j,rfl⟩
  have inO : S ⊆ O := by
    intro g hg
    have hb := hS hg
    simp only [binAt,mem_filter] at hb
    exact hb.1
  have ty : TypedOn S (fun g ↦ ⇑g) := fun _ hg _ hg' _ _ he ↦ typed (inO hg) (inO hg') he
  have hC : C.image hub ⊆ (B.shape (a:=a) hk).hubs := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    exact B.hub_mem_hubs.mpr (sub hi)
  refine ⟨rows,fun j ↦ inO (memR j),?_,?_⟩
  · intro j r hr
    have fixed : Pinned S (fun g ↦ ⇑g) (mv.coord r) := by
      rcases mv.freeze r hr with fr | ⟨i,hi,hn,eq⟩
      · exact fun g hg g' hg' ↦ B.pinned hk O (fun g ↦ ⇑g) _ fr g (hS hg) g' (hS hg')
      · rw [eq]; exact pin i hi hn
    rw [← mv.anchor r hr]
    exact fixed _ (memR j) _ hf
  · intro z w x y hx hy he
    obtain rfl : x = y := mv.inj hx hy (ty (memR z) (memR w) he)
    refine ⟨rfl,?_⟩
    rcases hx with ha | ⟨hp,ho⟩
    · exact Or.inl ha
    · have pr := mv.free x hp ho
      have inj := (pinned_or_injOn ty flower ((B.shape hk).private_role hC pr)).resolve_left (free _ pr)
      exact Or.inr (rows.injective (inj (memR z) (memR w) he))

end Erdos571.Hub.Mark
