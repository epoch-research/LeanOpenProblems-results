import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic

/-! Pairing consecutive positions in each of two row systems, simultaneously. -/

namespace Erdos184.Highmin.DP
open Finset Function

variable {E V : Type*}

/-- In two partitions of the same finite set into pairs, one can color the set with
both colors appearing in every pair. A pair is given by the first coordinate of `p s`. -/
private theorem color_pairs [Fintype E] (p : Bool → Equiv.Perm (E × Bool)) :
    ∃ c : E × Bool → Bool, ∀ s x y, (p s x).1 = (p s y).1 → c x = c y → x = y := by
  classical
  let a := p false
  let b := p true
  let q := a.symm.trans b
  let t (i : E) : Finset E := univ.image (fun j : Bool => (q (i, j)).1)
  obtain ⟨f, hfi, hf⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp (by
    intro U
    have h : (U ×ˢ (univ : Finset Bool)).card ≤ ((U.biUnion t) ×ˢ (univ : Finset Bool)).card :=
      card_le_card_of_injOn q (by
        intro x hx
        exact mem_product.mpr ⟨mem_biUnion.mpr ⟨x.1, (mem_product.mp hx).1,
          mem_image.mpr ⟨x.2, mem_univ _, rfl⟩⟩, mem_univ _⟩) q.injective.injOn
    simpa using h)
  have hf' (i : E) : ∃ j : Bool, (q (i, j)).1 = f i := by
    obtain ⟨j, _, hj⟩ := mem_image.mp (hf i)
    exact ⟨j, hj⟩
  choose j hj using hf'
  let pick (i : E) := a.symm (i, j i)
  have ha (i : E) : (a (pick i)).1 = i := by simp [pick]
  have hb (i : E) : (b (pick i)).1 = f i := hj i
  let M (z : E × Bool) := ∃ i, z = pick i
  have hM (s : Bool) (i : E) : ∃! z, (p s z).1 = i ∧ M z := by
    cases s with
    | false =>
      refine ⟨pick i, ⟨ha i, i, rfl⟩, ?_⟩
      rintro _ ⟨he, k, rfl⟩
      exact congrArg pick ((ha k).symm.trans he)
    | true =>
      obtain ⟨l, hl⟩ := Finite.surjective_of_injective hfi i
      refine ⟨pick l, ⟨(hb l).trans hl, l, rfl⟩, ?_⟩
      rintro _ ⟨he, k, rfl⟩
      exact congrArg pick (hfi ((hb k).symm.trans (he.trans hl.symm)))
  refine ⟨fun x => decide (M x), ?_⟩
  intro s x y hxy hc
  have hc' := decide_eq_decide.mp hc
  obtain ⟨z, ⟨hz, hMz⟩, hu⟩ := hM s (p s x).1
  by_cases hx : M x
  · exact (hu x ⟨rfl, hx⟩).trans (hu y ⟨hxy.symm, hc'.mp hx⟩).symm
  · have aux {w : E × Bool} (hw : ¬ M w) (he : (p s w).1 = (p s x).1) :
        (p s w).2 = !(p s z).2 := by
        apply Bool.eq_not_of_ne
        intro h
        exact hw (((p s).injective (Prod.ext (he.trans hz.symm) h)) ▸ hMz)
    exact (p s).injective (Prod.ext hxy ((aux hx rfl).trans (aux (hx ∘ hc'.mpr) hxy.symm).symm))

/-- The elements of `E` in a fixed row are indexed without gaps by natural numbers. -/
structure Layout (E V : Type*) where
  row : E → V
  idx : E → ℕ
  size : V → ℕ
  bound (e) : idx e < size (row e)
  uniq {e f} : row e = row f → idx e = idx f → e = f
  exists_at (v) (i : ℕ) : i < size v → ∃ e, row e = v ∧ idx e = i

namespace Layout
variable (L : Layout E V)

noncomputable def get (v : V) (i : Fin (L.size v)) : E := (L.exists_at v i i.isLt).choose

@[simp] theorem row_get (v) (i : Fin (L.size v)) : L.row (L.get v i) = v :=
  (L.exists_at v i i.isLt).choose_spec.1

@[simp] theorem idx_get (v) (i : Fin (L.size v)) : L.idx (L.get v i) = i :=
  (L.exists_at v i i.isLt).choose_spec.2

/-- Double each row (real copy followed by auxiliary copy), giving it even length. -/
private def pos (x : E × Bool) : ℕ :=
  L.idx x.1 + if x.2 then L.size (L.row x.1) else 0

private theorem half_lt (x : E × Bool) : L.pos x / 2 < L.size (L.row x.1) := by
  have h := L.bound x.1
  dsimp [pos]
  split <;> omega

private noncomputable def code (x : E × Bool) : E × Bool :=
  (L.get (L.row x.1) ⟨L.pos x / 2, L.half_lt x⟩, decide (L.pos x % 2 = 1))

private theorem code_inj : Injective L.code := by
  intro x y h
  have hr : L.row x.1 = L.row y.1 := by simpa [code] using congrArg (fun z => L.row z.1) h
  have hh : L.pos x / 2 = L.pos y / 2 := by simpa [code] using congrArg (fun z => L.idx z.1) h
  have hh' : (L.pos x % 2 = 1 ↔ L.pos y % 2 = 1) := decide_eq_decide.mp (congrArg Prod.snd h)
  have he : L.pos x = L.pos y := by omega
  have hx := L.bound x.1
  have hy := L.bound y.1
  rw [← hr] at hy
  obtain ⟨x, i⟩ := x
  obtain ⟨y, j⟩ := y
  dsimp only at hr hx hy ⊢
  dsimp [pos] at he
  rw [← hr] at he
  cases i <;> cases j <;> simp at he <;>
    first | exact Prod.ext (L.uniq hr (by omega)) rfl | omega

private noncomputable def pairing [Finite E] : Equiv.Perm (E × Bool) :=
  Equiv.ofBijective _ ⟨L.code_inj, Finite.surjective_of_injective L.code_inj⟩

def block (e : E) : ℕ := L.idx e / 2

end Layout

/-- For each original (undoubled) layout, row, block, and color together identify
at most one element. In particular every full block contains one of each color. -/
theorem color_layouts [Fintype E] (L : Bool → Layout E V) :
    ∃ c : E → Bool, ∀ s {e f}, (L s).row e = (L s).row f →
      (L s).block e = (L s).block f → c e = c f → e = f := by
  obtain ⟨c, hc⟩ := color_pairs (fun s => (L s).pairing)
  refine ⟨fun e => c (e, false), fun s e f hr hb h => ?_⟩
  apply congrArg Prod.fst (hc s (e, false) (f, false) ?_ h)
  change (L s).get _ _ = (L s).get _ _
  have hh : (L s).pos (e, false) / 2 = (L s).pos (f, false) / 2 := by
    simpa [Layout.pos, Layout.block] using hb
  exact (L s).uniq (by simpa using hr) (by simpa using hh)

end Erdos184.Highmin.DP
