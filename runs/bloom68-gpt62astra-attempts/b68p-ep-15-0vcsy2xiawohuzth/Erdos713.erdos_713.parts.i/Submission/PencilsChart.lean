import Submission.PencilsCore

/-! # The affine chart on three collinear directions

We discard entire multiple intersections, charging their *multiplicity*. This costs at
most twice their excess, and makes all three pair projections injective at once.
-/

namespace E713.Pencils
open Finset SimpleGraph Function
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]

abbrev N (G : SimpleGraph V) (a : V) : Finset V := G.neighborFinset a

def missing (G : SimpleGraph V) (a : V) := univ.filter fun x => cg G a x = 0

def multiple (G : SimpleGraph V) (r t : V) : Finset V :=
  if r ≠ t ∧ 1 < cg G r t then N G r ∩ N G t else ∅

def obstacles (G : SimpleGraph V) (i j : V) :=
  (N G i).biUnion fun r => (N G j).biUnion fun t => multiple G r t

def pairCost (G : SimpleGraph V) (i j : V) := ∑ r ∈ N G i, ∑ t ∈ N G j, (multiple G r t).card

lemma obstacles_le (G : SimpleGraph V) (i j : V) : (obstacles G i j).card ≤ pairCost G i j :=
  card_biUnion_le.trans (sum_le_sum fun _ _ => card_biUnion_le)

/-- A clean collinear triple suffices, with explicit losses per direction and pair.
The degree cap is also the order of the padded alphabets. -/
theorem table_of_directions (G : SimpleGraph V) (free : F.Free G) {M h : ℕ}
    (deg : ∀ x, (N G x).card ≤ M) (L : V) (d : Fin 3 ↪ V)
    (onL : ∀ k, G.Adj (d k) L) (join : ∀ k j, k ≠ j → cg G (d k) (d j) = 1)
    (hm : ∀ k, (missing G (d k)).card ≤ h)
    (h01 : pairCost G (d 0) (d 1) ≤ h) (h02 : pairCost G (d 0) (d 2) ≤ h)
    (h12 : pairCost G (d 1) (d 2) ≤ h) :
    ∃ T : Fin M → Fin M → Option (Fin M), Closed T ∧
      holes T + Fintype.card V ≤ M^2 + 4*M + 4 + 6*h := by
  classical
  let D := univ.image d
  let Y (k : Fin 3) := N G (d k) \ insert L D
  let B (k : Fin 3) := N G (d k) ∪ missing G (d k)
  let O (k j : Fin 3) := obstacles G (d k) (d j)
  let bad := (((((insert L D ∪ N G L) ∪ univ.biUnion B) ∪ O 0 1) ∪ O 0 2) ∪ O 1 2)
  let good := univ \ bad
  have count : bad.card ≤ 4*M + 4 + 6*h := by
    have cd : D.card ≤ 3 := by simpa [D] using (card_image_le (s := (univ : Finset (Fin 3))) (f := d))
    have cd' := card_insert_le L D
    have b (k) : (B k).card ≤ M+h := (card_union_le ..).trans (Nat.add_le_add (deg _) (hm _))
    have cb : (univ.biUnion B).card ≤ 3*(M+h) := card_biUnion_le.trans (by
      simpa using (sum_le_sum (s := univ) (fun k _ => b k)))
    have o1 := (obstacles_le G (d 0) (d 1)).trans h01
    have o2 := (obstacles_le G (d 0) (d 2)).trans h02
    have o3 := (obstacles_le G (d 1) (d 2)).trans h12
    dsimp only [bad]
    calc
      _ ≤ (((((insert L D).card + (N G L).card) + (univ.biUnion B).card) + (O 0 1).card) +
          (O 0 2).card) + (O 1 2).card := by repeat' first | exact le_rfl | refine (card_union_le _ _).trans ?_ | apply Nat.add_le_add
      _ ≤ _ := by dsimp only [O]; have := deg L; omega
  have outside (x : good) : x.val ∉ bad := (mem_sdiff.mp x.property).2
  have yn {k} (y : Y k) : G.Adj (d k) y.val := (G.mem_neighborFinset ..).mp (mem_sdiff.mp y.property).1
  have yL {k} (y : Y k) : y.val ≠ L := fun e => (mem_sdiff.mp y.property).2 (mem_insert.mpr (.inl e))
  have yd {k} (y : Y k) (j) : y.val ≠ d j := fun e => (mem_sdiff.mp y.property).2
    (mem_insert_of_mem (mem_image.mpr ⟨j, mem_univ _, e.symm⟩))
  have yy {k j} (u : Y k) (v : Y j) (hne : k ≠ j) : u.val ≠ v.val := by
    intro e
    have h := Finset.card_le_one.mp (le_of_eq (join k j hne) : (N G (d k) ∩ N G (d j)).card ≤ 1)
    apply yL u (h u.val (mem_inter.mpr ⟨(mem_sdiff.mp u.property).1, e ▸ (mem_sdiff.mp v.property).1⟩)
      L (mem_inter.mpr ⟨(G.mem_neighborFinset ..).2 (onL k), (G.mem_neighborFinset ..).2 (onL j)⟩))
  have xL (x : good) : x.val ≠ L := fun e => outside x (by simp [bad, e])
  have xd (x : good) (k) : x.val ≠ d k := fun e => outside x (by simp [bad, D, e])
  have xadj (x : good) : ¬G.Adj L x.val := fun h => outside x (by simp [bad, N, h])
  have xb (x : good) (k) : x.val ∉ B k := fun h => outside x (by
    have hu : x.val ∈ univ.biUnion B := mem_biUnion.mpr ⟨k, mem_univ _, h⟩
    simp [bad, hu])
  have xdir (x : good) (k) : ¬G.Adj (d k) x.val := fun h => xb x k (mem_union_left _ ((G.mem_neighborFinset ..).2 h))
  have xy (x : good) {k} (y : Y k) : x.val ≠ y.val := fun e => xdir x k (e ▸ yn y)
  have exists_coord (k) (x : good) : ∃ y : Y k, G.Adj x.val y.val := by
    have hn : cg G (d k) x.val ≠ 0 := fun e => xb x k (mem_union_right _ (by simp [missing, e]))
    obtain ⟨u,hu⟩ := card_pos.mp (Nat.pos_of_ne_zero hn : 0 < (N G (d k) ∩ N G x.val).card)
    obtain ⟨hu₁,hu₂⟩ := mem_inter.mp hu
    have hx := (G.mem_neighborFinset ..).mp hu₂
    refine ⟨⟨u, mem_sdiff.mpr ⟨hu₁, ?_⟩⟩, hx⟩
    rintro he
    rcases mem_insert.mp he with eu|hd
    · exact xadj x (eu ▸ hx.symm)
    · obtain ⟨j, _, ej⟩ := mem_image.mp hd
      exact xdir x j (ej ▸ hx.symm)
  choose f hf using exists_coord
  have proj {k j : Fin 3} (ne : k ≠ j) (out : ∀ x : good, x.val ∉ O k j) (x y : good)
      (ek : f k x = f k y) (ej : f j x = f j y) : x = y := by
    let r := (f k x).val
    let t := (f j x).val
    have rn : r ∈ N G (d k) := (mem_sdiff.mp (f k x).property).1
    have tn : t ∈ N G (d j) := (mem_sdiff.mp (f j x).property).1
    have hx : x.val ∈ N G r ∩ N G t := mem_inter.mpr ⟨(G.mem_neighborFinset ..).2 (hf k x).symm,
      (G.mem_neighborFinset ..).2 (hf j x).symm⟩
    have hy : y.val ∈ N G r ∩ N G t := mem_inter.mpr ⟨(G.mem_neighborFinset ..).2 (by simpa only [r, ek] using (hf k y).symm),
      (G.mem_neighborFinset ..).2 (by simpa only [t, ej] using (hf j y).symm)⟩
    apply Subtype.ext (Finset.card_le_one_iff.mp _ hx hy)
    by_contra! hgt
    have cond : r ≠ t ∧ 1 < cg G r t := ⟨yy (f k x) (f j x) ne, hgt⟩
    exact out x (mem_biUnion.mpr ⟨r, rn, mem_biUnion.mpr ⟨t, tn, by
      simpa only [multiple, if_pos cond] using hx⟩⟩)
  let lab : Label good (Y 0) (Y 1) (Y 2) → V
    | .dir k => d k | .pt x => x.val | .base => L
    | .row r => r.val | .col c => c.val | .symb s => s.val
  have linj : Injective lab := by
    intro a b h
    cases a with
    | dir u =>
      cases b with
      | dir v => exact congrArg _ (d.injective h)
      | pt v => exact False.elim (xd v u h.symm)
      | base => exact False.elim ((onL u).ne h)
      | row v => exact False.elim (yd v u h.symm)
      | col v => exact False.elim (yd v u h.symm)
      | symb v => exact False.elim (yd v u h.symm)
    | pt u =>
      cases b with
      | dir v => exact False.elim (xd u v h)
      | pt v => exact congrArg _ (Subtype.ext h)
      | base => exact False.elim (xL u h)
      | row v => exact False.elim (xy u v h)
      | col v => exact False.elim (xy u v h)
      | symb v => exact False.elim (xy u v h)
    | base =>
      cases b with
      | dir v => exact False.elim ((onL v).ne h.symm)
      | pt v => exact False.elim (xL v h.symm)
      | base => exact rfl
      | row v => exact False.elim (yL v h.symm)
      | col v => exact False.elim (yL v h.symm)
      | symb v => exact False.elim (yL v h.symm)
    | row u =>
      cases b with
      | dir v => exact False.elim (yd u v h)
      | pt v => exact False.elim (xy v u h.symm)
      | base => exact False.elim (yL u h)
      | row v => exact congrArg _ (Subtype.ext h)
      | col v => exact False.elim (yy u v (by decide) h)
      | symb v => exact False.elim (yy u v (by decide) h)
    | col u =>
      cases b with
      | dir v => exact False.elim (yd u v h)
      | pt v => exact False.elim (xy v u h.symm)
      | base => exact False.elim (yL u h)
      | row v => exact False.elim (yy u v (by decide) h)
      | col v => exact congrArg _ (Subtype.ext h)
      | symb v => exact False.elim (yy u v (by decide) h)
    | symb u =>
      cases b with
      | dir v => exact False.elim (yd u v h)
      | pt v => exact False.elim (xy v u h.symm)
      | base => exact False.elim (yL u h)
      | row v => exact False.elim (yy u v (by decide) h)
      | col v => exact False.elim (yy u v (by decide) h)
      | symb v => exact congrArg _ (Subtype.ext h)
  let P : Chart G good (Y 0) (Y 1) (Y 2) := {
    r := f 0, c := f 1, s := f 2
    rc := proj (by decide) (fun x h => outside x (by simp [bad, h]))
    rs := proj (by decide) (fun x h => outside x (by simp [bad, h]))
    cs := proj (by decide) (fun x h => outside x (by simp [bad, h]))
    label := ⟨lab, linj⟩
    flag := by
      intro a b h
      cases a <;> cases b <;> simp only [Flag] at h <;> first
        | contradiction | exact onL _ | subst_vars; exact yn _ | subst_vars; exact hf _ _ }
  have embed (k) : Nonempty (Y k ↪ Fin M) := Embedding.nonempty_of_card_le (by
    simpa only [Fintype.card_fin, Fintype.card_coe] using (card_le_card (sdiff_subset : Y k ⊆ _)).trans (deg (d k)))
  obtain ⟨T, latin, hT⟩ := table_of_chart P free (embed 0).some (embed 1).some (embed 2).some
  have hgood : good.card + bad.card = Fintype.card V := by
    simpa only [good, union_eq_left.mpr (subset_univ bad), card_univ] using card_sdiff_add_card univ bad
  rw [Fintype.card_coe] at hT
  exact ⟨T, latin, by omega⟩

end
end E713.Pencils
