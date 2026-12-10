import Submission.EarsFamily

/-! # Pair neighbors in separate rows with at most one unused edge per row

A row is a middle vertex and a finite set of its neighbors. Different rows
can have the same middle vertex, provided their edges are different. Orient
an ear from the even to the odd position in an arbitrary numbering of its row.
-/

open Finset SimpleGraph

noncomputable section
namespace EG184.Ears

variable {V B : Type*} {F : SimpleGraph V}

namespace Pairing

variable (s : Finset V)

/-- The `k`-th endpoint of pair `i` in the row `s`. -/
def port (i : Fin (s.card / 2)) (k : Fin 2) : ↥s :=
  s.equivFin.symm ⟨2 * i.val + k.val, by have := i.isLt; have := k.isLt; omega⟩

theorem port_inj {i j : Fin (s.card / 2)} {k l : Fin 2} (h : port s i k = port s j l) :
    i = j ∧ k = l := by
  have e := congrArg Fin.val (s.equivFin.symm.injective h)
  change 2 * i.val + k.val = 2 * j.val + l.val at e
  have := k.isLt; have := l.isLt
  exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩

/-- The possible unpaired last position. -/
def spare (s : Finset V) : Finset ↥s :=
  s.attach.filter fun x => 2 * (s.card / 2) ≤ (s.equivFin x).val

theorem spare_le_one : (spare s).card ≤ 1 := by
  refine card_le_one.mpr fun x hx z hz => s.equivFin.injective (Fin.ext ?_)
  have := (mem_filter.mp hx).2; have := (mem_filter.mp hz).2
  have := (s.equivFin x).isLt; have := (s.equivFin z).isLt; omega

theorem port_or_spare (x : ↥s) : (∃ i k, port s i k = x) ∨ x ∈ spare s := by
  let j := (s.equivFin x).val
  by_cases hj : j < 2 * (s.card / 2)
  · left
    refine ⟨⟨j / 2, by omega⟩, ⟨j % 2, by omega⟩, s.equivFin.injective ?_⟩
    simp only [port, Equiv.apply_symm_apply]
    apply Fin.ext
    change 2 * (j / 2) + j % 2 = j
    omega
  · exact Or.inr (mem_filter.mpr ⟨mem_attach .., Nat.le_of_not_gt hj⟩)

end Pairing

/-- A family of rows of incident edges, with no edge used by distinct rows. -/
structure Rows (F : SimpleGraph V) (B : Type*) where
  mid : B → V
  nbr : B → Finset V
  adj : ∀ b ⦃x⦄, x ∈ nbr b → F.Adj (mid b) x
  uniqueRow : ∀ {b c x z}, x ∈ nbr b → z ∈ nbr c → s(mid b, x) = s(mid c, z) → b = c

namespace Rows
variable (R : Rows F B)

abbrev Label := (b : B) × Fin ((R.nbr b).card / 2)

def tip (i : R.Label) (k : Fin 2) : V := Pairing.port (R.nbr i.1) i.2 k

theorem tip_mem (i : R.Label) (k : Fin 2) : R.tip i k ∈ R.nbr i.1 :=
  (Pairing.port (R.nbr i.1) i.2 k).property

theorem tips_ne (i : R.Label) : R.tip i 0 ≠ R.tip i 1 := by
  intro h
  have eq := (Pairing.port_inj _ (Subtype.ext h)).2
  exact (by decide : (0 : Fin 2) ≠ 1) eq

/-- A two-edge path from the first to the second endpoint via the specified middle. -/
def path (i : R.Label) : PathPiece F :=
  let h₀ := R.adj i.1 (R.tip_mem i 0)
  let h₁ := R.adj i.1 (R.tip_mem i 1)
  ⟨R.tip i 0, R.tip i 1, h₁.toWalk.cons h₀.symm,
    h₁.isPath_toWalk.cons (by simp [h₁.support_toWalk, h₀.ne.symm, R.tips_ne])⟩

@[simp] theorem length_path (i : R.Label) : (R.path i).walk.length = 2 := rfl

theorem support_path (i : R.Label) : (R.path i).walk.support =
    [(R.path i).src, R.mid i.1, (R.path i).dst] := rfl

theorem mem_path_edges {i : R.Label} {e : Sym2 V} :
    e ∈ (R.path i).edgeFinset ↔ ∃ k, e = s(R.mid i.1, R.tip i k) := by
  change e ∈ [s(R.tip i 0, R.mid i.1), s(R.mid i.1, R.tip i 1)] ↔ _
  rw [Sym2.eq_swap (a := R.tip i 0) (b := R.mid i.1)]
  simp [Fin.exists_fin_two]

theorem disjoint : Pairwise fun i j => Disjoint (R.path i).edgeFinset (R.path j).edgeFinset := by
  rintro ⟨b, i⟩ ⟨c, j⟩ hne
  refine disjoint_left.mpr fun {e} hi hj => ?_
  obtain ⟨k, rfl⟩ := R.mem_path_edges.mp hi
  obtain ⟨l, he⟩ := R.mem_path_edges.mp hj
  obtain rfl : b = c := R.uniqueRow (R.tip_mem _ _) (R.tip_mem _ _) he
  have h := (Pairing.port_inj _ (Subtype.ext (Sym2.congr_right.mp he))).1
  exact hne (congrArg (Sigma.mk b) h)

/-- All the resulting ears, ready for degree accounting and scheduling. -/
def family : Family F R.Label where
  piece := R.path
  nontriv := R.tips_ne
  short i := (R.length_path i).le
  disjoint := R.disjoint

open Classical in
/-- The possible singleton edge in this row. -/
def spare (b : B) : Finset (Sym2 V) :=
  (Pairing.spare (R.nbr b)).image fun x => s(R.mid b, x.val)

open Classical in
theorem spare_le_one (b : B) : (R.spare b).card ≤ 1 :=
  card_image_le.trans (Pairing.spare_le_one _)

theorem covered_or_spare (b : B) {x : V} (hx : x ∈ R.nbr b) :
    (∃ i : R.Label, s(R.mid b, x) ∈ (R.path i).edgeFinset) ∨ s(R.mid b, x) ∈ R.spare b := by
  classical
  rcases Pairing.port_or_spare _ ⟨x, hx⟩ with ⟨i, k, he⟩ | hs
  · exact Or.inl ⟨⟨b, i⟩, R.mem_path_edges.mpr ⟨k, congrArg (fun z : ↥(R.nbr b) =>
      s(R.mid b, z.val)) he.symm⟩⟩
  · exact Or.inr (mem_image.mpr ⟨⟨x, hx⟩, hs, rfl⟩)

open Classical in
def spares [Fintype B] : Finset (Sym2 V) := univ.biUnion R.spare

theorem spares_le [Fintype B] : R.spares.card ≤ Fintype.card B := by
  classical
  simpa [spares] using card_biUnion_le_card_mul univ R.spare 1 (fun b _ => R.spare_le_one b)

end Rows
end EG184.Ears
