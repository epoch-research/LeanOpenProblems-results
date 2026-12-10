import Submission.D713FrameDiagonal
import Submission.D713FrameTable

/-! Each clean quadrangle is recovered from its padded table and its ordered
intercalate (only two rows and the *first* column are recorded). -/

set_option autoImplicit true
set_option relaxedAutoImplicit true
namespace D713.Frame
open Finset SimpleGraph Function Latin
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {D : ℕ} (M : Lists G D)

abbrev Triple (D : ℕ) := Fin D × Fin D × Fin D

def recover (t : Base V D) (k : Triple D) : Quad V :=
  let r := M.get (axis M t 0) k.1; let u := M.get (axis M t 0) k.2.1
  let c := M.get (axis M t 1) k.2.2
  let a := J G r c; let f := J G u c
  ![a,J G r (J G (axis M t 2) f),f,J G u (J G (axis M t 2) a)]

private def pencil : Fin 6 → Fin 3 := ![0,0,1,1,2,2]

/-- Intercalate production, including exact reconstruction in the ordinary
vertex set, not just in the unfolded incidence graph. -/
theorem realize {q : Quad V} (C : Core G q) (sf : SquareFree G) (free : Split.Free G) :
    ∃ t k, k ∈ intercalates (table M t) ∧ recover M t k = q := by
  obtain ⟨b,hb⟩ := C.collinear sf free
  let t : Base V D := (b, fun z ↦ M.tag (hb z).symm)
  have ax (z) : axis M t z = C.x z := M.get_tag (hb z).symm
  have ns (j) : C.l j ≠ b := C.not_side sf (by decide : (0:Fin 3) ≠ 1) ⟨hb 0,hb 1⟩ j
  have away (i) : ¬G.Adj (q i) b := by
    obtain ⟨j,hj,hi⟩ := (show ∀ i, ∃ j, Wing 0 j ∧ EndPt j i by decide) i
    exact fun h ↦ ns j (sf (C.qx i 0).1 (C.arm hi) (C.meet hj) h (hb 0))
  have through (j) := C.meet ((show ∀ j, Wing (pencil j) j by decide) j)
  let tag (j : Fin 6) := M.tag (through j)
  have get (j) : M.get (C.x (pencil j)) (tag j) = C.l j := M.get_tag (through j)
  have distinct {j k} (hk : j ≠ k) (e : pencil j = pencil k) : tag j ≠ tag k := by
    intro h; apply C.inj.ne hk; rw [← get j,← get k,e,h]
  have cell {a j} (hi : EndPt j a) {z} (hz : pencil j = z) : Hit M t.1 (axis M t z) (tag j) (q a) := by
    rw [ax,← hz]; exact hit M (through j) (ns j) (C.arm hi)
  have entry (a r c s) (h : EndPt r a ∧ EndPt c a ∧ EndPt s a ∧ pencil r = 0 ∧ pencil c = 1 ∧ pencil s = 2) :
      table M t (tag r) (tag c) (tag s) := by
    refine ⟨fun i k e ↦ by_contra fun ne ↦ (C.xx ne).1 ((ax i).symm.trans (e.trans (ax k))),
      fun z ↦ by rw [ax]; exact hb z,q a,away a,?_⟩
    intro z; fin_cases z
    · exact cell h.1 h.2.2.2.1
    · exact cell h.2.1 h.2.2.2.2.1
    · exact cell h.2.2.1 h.2.2.2.2.2
  refine ⟨t,(tag 0,tag 1,tag 2),(mem_intercalates _ _).mpr ⟨tag 3,tag 4,tag 5,distinct (by decide) rfl,
    distinct (by decide) rfl,distinct (by decide) rfl,entry 0 0 2 4 (by decide),entry 3 1 3 4 (by decide),
    entry 1 0 3 5 (by decide),entry 2 1 2 5 (by decide)⟩,?_⟩
  have corner (j k i) (ne : j ≠ k) (h : EndPt j i ∧ EndPt k i) : J G (C.l j) (C.l k) = q i :=
    reconstruct sf (C.inj.ne ne) ⟨(C.arm h.1).symm,(C.arm h.2).symm⟩
  have symb (i j) (h : Wing 2 j ∧ EndPt j i) : J G (C.x 2) (q i) = C.l j :=
    reconstruct sf (C.qx i 2).1.symm ⟨C.meet h.1,C.arm h.2⟩
  dsimp only [recover]; simp only [ax,show M.get (C.x 0) (tag 0) = C.l 0 from get 0,
    show M.get (C.x 0) (tag 1) = C.l 1 from get 1, show M.get (C.x 1) (tag 2) = C.l 2 from get 2,
    corner 0 2 0 (by decide) (by decide),corner 1 2 2 (by decide) (by decide),symb 2 5 (by decide),symb 0 4 (by decide),
    corner 0 5 1 (by decide) (by decide),corner 1 4 3 (by decide) (by decide)]
  funext i; fin_cases i <;> rfl

/-- Finite averaging bound, with an absolute leading constant of one. -/
theorem frame_bound [Nonempty V] [Nonempty (Fin D)] (sf : SquareFree G) (free : Split.Free G) :
    ∃ t : Base V D, let n := Fintype.card V
      n^4 ≤ 24*((bad G).card*n^2 + n^2*D^3 + 3*(bad G).card*D^4) +
        n*D^3*(intercalates (table M t)).card := by
  let I := univ.sigma fun t ↦ intercalates (table M t)
  have cover : (univ : Finset (Quad V)) ⊆ junk M ∪ I.image (fun p ↦ recover M p.1 p.2) := by
    intro q _; by_cases h : q ∈ junk M
    · exact mem_union_left _ h
    · obtain ⟨t,k,hk,eq⟩ := realize M (core_exists M sf h).some sf free
      exact mem_union_right _ (mem_image.mpr ⟨⟨t,k⟩,mem_sigma.mpr ⟨mem_univ _,hk⟩,eq⟩)
  obtain ⟨t,_,ht⟩ := univ.exists_max_image (fun t ↦ (intercalates (table M t)).card) univ_nonempty
  have cap : I.card ≤ Fintype.card V * D^3 * (intercalates (table M t)).card := by
    calc _ = ∑ u, (intercalates (table M u)).card := card_sigma ..
         _ ≤ ∑ _u : Base V D, (intercalates (table M t)).card := sum_le_sum ht
         _ = _ := by simp [Base]
  refine ⟨t,?_⟩; dsimp only
  have h := (card_le_card cover).trans (card_union_le ..)
  simp only [card_univ,Fintype.card_fun,Fintype.card_fin] at h
  exact h.trans (Nat.add_le_add (junk_bound M _ rfl) (card_image_le.trans cap))

end
end D713.Frame
