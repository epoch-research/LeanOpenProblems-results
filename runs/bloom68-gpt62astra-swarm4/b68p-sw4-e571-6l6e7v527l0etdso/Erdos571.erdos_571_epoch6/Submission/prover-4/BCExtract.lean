import Submission.RootPower
import Submission.BCFunction

/-! # Extracting edges of a rooted power and coordinates of host vertices -/

namespace Erdos571.Lower

section RootedPower

variable {R U I J : Type*}

/-- The vertex embedding underlying `rootPowerSub`, independent of the base graph. -/
abbrev powRestrict (j : J ↪ I) : PowVert R U J ↪ PowVert R U I :=
  Function.Embedding.sumMap (.refl R) (.prodMap j (.refl U))

@[simp] theorem rootPowerSub_toEmbedding (H : SimpleGraph (R ⊕ U)) (j : J ↪ I) :
    (rootPowerSub H j).toEmbedding = powRestrict j := rfl

@[simp] theorem rootPowerSub_apply_inr (H : SimpleGraph (R ⊕ U)) (j : J ↪ I) (k : J) (u : U) :
    rootPowerSub H j (.inr (k, u)) = .inr (j k, u) := rfl

/-- A nonroot endpoint of a lifted edge determines its copy index, even if the
endpoints have been exchanged. -/
private theorem eq_index_of_edge_eq {H : SimpleGraph (R ⊕ U)}
    (hind : ∀ x y : R, ¬H.Adj (.inl x) (.inl y)) {i j : I} {x y : R ⊕ U}
    (h : H.Adj x y) (he : s(powIn i x, powIn i y) = s(powIn j x, powIn j y)) : i = j := by
  rcases Sym2.eq_iff.mp he with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
    cases x <;> cases y <;> simp_all [powIn]

/-- Enumerate one lift of each base edge in each copy. Independence of the roots
ensures that these lifts are distinct as unordered edges. -/
theorem exists_power_edges [Finite R] [Finite U] (H : SimpleGraph (R ⊕ U)) (p : ℕ)
    (hind : ∀ x y : R, ¬H.Adj (.inl x) (.inl y)) :
    ∃ l r : Fin (p * Nat.card H.edgeSet) → PowVert R U (Fin p),
      Function.Injective (fun e => s(l e, r e)) ∧ ∀ e, (rootPower H (Fin p)).Adj (l e) (r e) := by
  classical
  let := Fintype.ofFinite H.edgeSet
  let idx : Fin (p * Nat.card H.edgeSet) ≃ Fin p × H.edgeSet :=
    (Fintype.equivFinOfCardEq (by simp [Nat.card_eq_fintype_card])).symm
  let x (e : H.edgeSet) := e.1.out.1
  let y (e : H.edgeSet) := e.1.out.2
  have hxy (e : H.edgeSet) : s(x e, y e) = e.1 := e.1.out_eq
  have hadj (e : H.edgeSet) : H.Adj (x e) (y e) := H.mem_edgeSet.mp (hxy e ▸ e.2)
  refine ⟨fun n => powIn (idx n).1 (x (idx n).2), fun n => powIn (idx n).1 (y (idx n).2), ?_,
    fun n => (rootPower_adj_powIn ..).mpr (hadj (idx n).2)⟩
  intro a b he
  have hbase : (idx a).2 = (idx b).2 := by
    apply Subtype.ext
    simpa only [Sym2.map_mk, powFold_powIn, hxy] using congrArg (Sym2.map powFold) he
  apply idx.injective
  refine Prod.ext ?_ hbase
  dsimp only at he
  rw [← hbase] at he
  exact eq_index_of_edge_eq hind (hadj _) he

end RootedPower

section Coordinates

variable {A J L : Type*}

/-- Within a fixed side, the flattened coordinates determine a host vertex. -/
private theorem eq_of_side_flat_eq {v w : HostVert A J L} (hs : v.isLeft = w.isLeft)
    (h : flat v = flat w) : v = w := by
  cases v <;> cases w <;> cases hs
  · exact congrArg Sum.inl h
  · exact congrArg Sum.inr (Prod.ext (funext fun j => congrFun h (.inl j))
      (funext fun a => congrFun h (.inr a)))

/-- If an injective family exceeds the number of choices for a side and a tuple
of `D` possible values per coordinate, some coordinate takes more than `D` values.
Only the observed values have to be counted, so `L` itself need not be finite. -/
theorem exists_large_coord [Fintype A] [Fintype J] [DecidableEq L] {T D : ℕ}
    (hT : 2 * D ^ Fintype.card (VecIdx A J) < T) (f : Fin T → HostVert A J L)
    (hf : Function.Injective f) : ∃ k, D < (Finset.univ.image (fun i => flat (f i) k)).card := by
  classical
  by_contra! hD
  let S (k : VecIdx A J) := Finset.univ.image (fun i => flat (f i) k)
  let encode (i : Fin T) : Bool × ((k : VecIdx A J) → S k) :=
    ((f i).isLeft, fun k => ⟨flat (f i) k, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
  have hinj : Function.Injective encode := by
    intro i j h
    apply hf
    apply eq_of_side_flat_eq (congrArg Prod.fst h)
    exact funext fun k => congrArg Subtype.val (congrFun (congrArg Prod.snd h) k)
  have hcard : T ≤ 2 * ∏ k, (S k).card := by
    simpa only [Fintype.card_fin, Fintype.card_prod, Fintype.card_bool, Fintype.card_pi,
      Fintype.card_coe] using Fintype.card_le_of_injective encode hinj
  have hprod : (∏ k, (S k).card) ≤ D ^ Fintype.card (VecIdx A J) :=
    Finset.prod_le_pow_card _ _ D (fun k _ => hD k)
  exact hT.not_ge (hcard.trans (Nat.mul_le_mul_left 2 hprod))

end Coordinates

end Erdos571.Lower
