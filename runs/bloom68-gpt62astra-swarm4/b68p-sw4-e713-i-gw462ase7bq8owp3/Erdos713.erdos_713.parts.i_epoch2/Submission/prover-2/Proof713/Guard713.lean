import Submission.Proof713.Binary713

/-! Ordinary degree-two pins preserve injectivity of a small incidence template in blowups. -/
open SimpleGraph Fintype Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Erdos713.Binary

abbrev B := Fin 7 ⊕ Fin 8

def side : B → Bool | .inl _ => false | .inr _ => true
inductive GuardVertex (m s : ℕ)
| base : B → GuardVertex m s
| marker : Bool → Fin (m+1) → GuardVertex m s
| pin : B → Fin (m+1) → Fin s → GuardVertex m s
deriving DecidableEq, Fintype

open GuardVertex in
def guarded (m s : ℕ) : SimpleGraph (GuardVertex m s) where
  Adj
    | base x, base y => D.Adj x y
    | base x, pin z _ _ | pin z _ _, base x => x = z
    | marker c i, pin z j _ | pin z j _, marker c i => c = side z ∧ i = j
    | _, _ => False
  symm := ⟨by intro p q v; cases p <;> cases q <;> first | exact v | exact v.symm⟩
  loopless := ⟨by intro p v; cases p <;> first | exact v | exact D.irrefl v⟩

variable {F : Type*} [Field F]

/-- Two distinct affine points have at most one common graph neighbor. -/
theorem neighbor_unique {p q : F × F} (hpq : p ≠ q) {l l' : F × F} (h : (polarity F).Adj p l)
    (hh : (polarity F).Adj q l) (h' : (polarity F).Adj p l') (hh' : (polarity F).Adj q l') : l=l' := by
  obtain ⟨_,h⟩ := h; obtain ⟨_,hh⟩ := hh; obtain ⟨_,h'⟩ := h'; obtain ⟨_,hh'⟩ := hh'
  change p.2+l.2=p.1*l.1 at h; change q.2+l.2=q.1*l.1 at hh
  change p.2+l'.2=p.1*l'.1 at h'; change q.2+l'.2=q.1*l'.1 at hh'
  have hx : p.1 ≠ q.1 := by
    intro e; apply hpq; apply Prod.ext e; rw [e] at h; exact add_right_cancel (h.trans hh.symm)
  have hm : (p.1-q.1)*(l.1-l'.1)=0 := by linear_combination -h + hh + h' - hh'
  have hm' := sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr hx))
  rw [hm'] at h
  exact Prod.ext hm' (add_left_cancel (h.trans h'.symm))

/-- Blow up each vertex of the simple graph into `m` independent vertices. -/
def blow (F : Type*) [Field F] (m : ℕ) : SimpleGraph ((F × F) × Fin m) := (polarity F).comap Prod.fst

variable {m s : ℕ}

open GuardVertex in
private theorem base_sep (hcap : m < s+s) (e : (guarded m s).Copy (blow F m)) {x x' : B}
    (hne : x ≠ x') (he : side x = side x') : (e (base x)).1 ≠ (e (base x')).1 := by
  intro hcol
  obtain ⟨j,hmark⟩ : ∃ j : Fin (m+1), (e (marker (side x) j)).1 ≠ (e (base x)).1 := by
    by_contra! hall
    have inj : Function.Injective (fun j : Fin (m+1) => (e (marker (side x) j)).2) := by
      intro j k hh
      exact (GuardVertex.marker.inj (e.injective (Prod.ext ((hall j).trans (hall k).symm) hh))).2
    simpa using Fintype.card_le_of_injective _ inj
  let f : Fin s ⊕ Fin s → GuardVertex m s := Sum.elim (pin x j) (pin x' j)
  have finj : Function.Injective f := by
    rintro (a|a) (b|b) h <;> simp_all [f]
  have hx (i : Fin s ⊕ Fin s) : (polarity F).Adj (e (base x)).1 (e (f i)).1 := by
    cases i with
    | inl i => exact e.toHom.map_adj (show (guarded m s).Adj (base x) (pin x j i) from rfl)
    | inr i => rw [hcol]; exact e.toHom.map_adj (show (guarded m s).Adj (base x') (pin x' j i) from rfl)
  have hy (i : Fin s ⊕ Fin s) : (polarity F).Adj (e (marker (side x) j)).1 (e (f i)).1 := by
    cases i with
    | inl i => exact e.toHom.map_adj (show (guarded m s).Adj (marker (side x) j) (pin x j i) from ⟨rfl,rfl⟩)
    | inr i => exact e.toHom.map_adj (show (guarded m s).Adj (marker (side x) j) (pin x' j i) from ⟨he,rfl⟩)
  have hinj : Function.Injective (fun i : Fin s ⊕ Fin s => (e (f i)).2) := fun i k hik =>
    finj (e.injective (Prod.ext (neighbor_unique hmark.symm (hx i) (hy i) (hx k) (hy k)) hik))
  have hc := Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_sum, Fintype.card_fin] at hc; omega

open GuardVertex in
/-- Binary-plane blowups with `m` sheets exclude the guarded split-Fano graph. -/
theorem guarded_free [CharP F 2] (hcap : m < s+s) : (guarded m s).Free (blow F m) := by
  rintro ⟨e⟩
  let P (i : Fin 7) := (e (base (.inl i))).1
  let L (j : Fin 8) := (e (base (.inr j))).1
  have hP : Function.Injective P := by
    intro i j h; by_contra hn; exact base_sep hcap e (Sum.inl_injective.ne hn) rfl h
  have hL : Function.Injective L := by
    intro i j h; by_contra hn; exact base_sep hcap e (Sum.inr_injective.ne hn) rfl h
  apply no_realization P L hP hL
  intro i j h
  exact (e.toHom.map_adj (show (guarded m s).Adj (base (.inl i)) (base (.inr j)) from h)).2

noncomputable section
/-- In the full blowup, each neighbor of the base supplies all `m` of its sheets. -/
theorem blow_lower [Fintype F] (a : (F × F) × Fin m) :
    (Fintype.card F - 1)*m ≤ (blow F m).degree a := by
  classical
  let S := ((polarity F).neighborSet a.1) × Fin m
  let f (z : S) : (blow F m).neighborSet a := ⟨(z.1.val,z.2), z.1.prop⟩
  have hinj : Function.Injective f := fun u v h => Prod.ext
    (Subtype.ext (congrArg (fun x : (blow F m).neighborSet a => x.val.1) h))
    (congrArg (fun x : (blow F m).neighborSet a => x.val.2) h)
  have hc := Fintype.card_le_of_injective _ hinj
  dsimp [S] at hc
  rw [Fintype.card_prod, SimpleGraph.card_neighborSet_eq_degree, SimpleGraph.card_neighborSet_eq_degree,
      Fintype.card_fin] at hc
  exact (Nat.mul_le_mul_right m (degree_lower a.1)).trans hc

theorem guarded_lower (hcap : m < s+s) (k : ℕ) (hk : k ≠ 0) :
    let n := 2^(2*k)*m
    n*((2^k-1)*m) ≤ 2*extremalNumber n (guarded m s) := by
  classical
  let K := GaloisField 2 k
  let : Fintype K := Fintype.ofFinite K
  have hq : Fintype.card K = 2^k := by rw [←Nat.card_eq_fintype_card]; exact GaloisField.card _ _ hk
  have hn : Fintype.card ((K × K) × Fin m) = 2^(2*k)*m := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, hq, two_mul, pow_add]
  dsimp only; rw [←hn,←hq]
  apply le_trans _ (Nat.mul_le_mul_left 2 (card_edgeFinset_le_extremalNumber (guarded_free (F := K) hcap)))
  rw [←SimpleGraph.sum_degrees_eq_twice_card_edges]
  calc
    _ = ∑ _ : (K × K) × Fin m, (Fintype.card K-1)*m := by simp
    _ ≤ _ := Finset.sum_le_sum fun a _ => blow_lower a

end
end Erdos713.Binary
