import Submission.Research.AntiWitness
import Submission.Research.PartialLatin
import Submission.Research.Trim

/-!
# Counting violating rectangles across all charts

The four ordered corners of a violating rectangle determine even its chart.
In the absence of an anti-Fano witness, one of three constructions fails:
the join `BC`, its meet `z` with `AD`, or the join of `X` with `z`. In each
case we encode the corners by the missing pair and two points or four ports.
-/

open Function

namespace Erdos713.FanoChart

universe u v
variable {P : Type u} {L : Type v} {q : ℕ} {G : Geometry P L q}

/-- Pass from the comparisons of port labels to comparisons of the actual rays. -/
theorem Chart.antiRectangle_of_rectangle (C : Chart G) (r : PartialLatin.Rectangle C.lab) :
    C.AntiRectangle r.a r.b r.c r.d where
  row_ab := C.ray_eq_of_lab_eq r.row_ab
  row_cd := C.ray_eq_of_lab_eq r.row_cd
  col_ac := C.ray_eq_of_lab_eq r.col_ac
  col_bd := C.ray_eq_of_lab_eq r.col_bd
  sym_ad := C.ray_eq_of_lab_eq r.sym_ad
  sym_ne e := r.sym_ne (congrArg (G.pport (C.x 2)) (Subtype.ext e))

/-- Given the four corners, recover the five side/diagonal rays as joins, the
first two directions as meets, the horizon as their join, and finally the
third direction as the meet of the diagonal and the horizon. -/
theorem Chart.eq_of_rectangle_corners {C D : Chart G}
    (r : PartialLatin.Rectangle C.lab) (s : PartialLatin.Rectangle D.lab)
    (ha : r.a.val = s.a.val) (hb : r.b.val = s.b.val)
    (hc : r.c.val = s.c.val) (hd : r.d.val = s.d.val) : C = D := by
  have R := C.antiRectangle_of_rectangle r
  have S := D.antiRectangle_of_rectangle s
  have side {p t : C.Cell} {p' t' : D.Cell} {i : Fin 3}
      (hp : p.val = p'.val) (ht : t.val = t'.val) (hne : p ≠ t)
      (e : C.ray p i = C.ray t i) (e' : D.ray p' i = D.ray t' i) :
      C.ray p i = D.ray p' i :=
    G.join_unique (fun h ↦ hne (Subtype.ext h)) (C.on_ray p i) (e ▸ C.on_ray t i)
      (hp ▸ D.on_ray p' i) (ht ▸ e' ▸ D.on_ray t' i)
  have ab := side ha hb (fun e ↦ R.col_ne (congrArg (C.ray · 1) e)) R.row_ab S.row_ab
  have cd := side hc hd (fun e ↦ R.col_ne
    (R.col_ac.trans ((congrArg (C.ray · 1) e).trans R.col_bd.symm))) R.row_cd S.row_cd
  have ac := side ha hc (fun e ↦ R.row_ne (congrArg (C.ray · 0) e)) R.col_ac S.col_ac
  have bd := side hb hd (fun e ↦ R.row_ne
    (R.row_ab.trans ((congrArg (C.ray · 0) e).trans R.row_cd.symm))) R.col_bd S.col_bd
  have ad := side ha hd (fun e ↦ R.row_ne ((congrArg (C.ray · 0) e).trans R.row_cd.symm))
    R.sym_ad S.sym_ad
  have hx : C.x 0 = D.x 0 := D.eq_dir_of_on_rays s.a s.c 0 S.row_ne
    (ab ▸ C.dir_ray r.a 0) (cd ▸ C.dir_ray r.c 0)
  have hy : C.x 1 = D.x 1 := D.eq_dir_of_on_rays s.a s.b 1 S.col_ne
    (ac ▸ C.dir_ray r.a 1) (bd ▸ C.dir_ray r.b 1)
  have hh : C.h = D.h := D.eq_h_of_on_dirs (by decide : (0 : Fin 3) ≠ 1)
    (hx ▸ C.incident 0) (hy ▸ C.incident 1)
  have hw : C.x 2 = D.x 2 := D.eq_dir_of_on_ray_on_h s.a 2 (ad ▸ C.dir_ray r.a 2)
    (hh ▸ C.incident 2)
  have he : C.x = D.x := Embedding.ext fun i ↦ by fin_cases i <;> assumption
  cases C; cases D
  rw [Chart.mk.injEq]
  exact ⟨hh, he⟩

/-- Forgetting the chart and the validity proofs of a rectangle's corners
loses no information. No finiteness assumptions are needed. -/
theorem rectangle_corners_injective (G : Geometry P L q) :
    Injective (fun r : Σ C : Chart G, PartialLatin.Rectangle C.lab ↦
      (r.2.a.val, r.2.b.val, r.2.c.val, r.2.d.val)) := by
  rintro ⟨C, r⟩ ⟨D, s⟩ h
  obtain ⟨ha, hb, hc, hd⟩ :
      r.a.val = s.a.val ∧ r.b.val = s.b.val ∧ r.c.val = s.c.val ∧ r.d.val = s.d.val := by
    simpa only [Prod.mk.injEq] using h
  obtain rfl := Chart.eq_of_rectangle_corners r s ha hb hc hd
  have ers : r = s := by
    cases r; cases s
    rw [PartialLatin.Rectangle.mk.injEq]
    exact ⟨Subtype.ext ha, Subtype.ext hb, Subtype.ext hc, Subtype.ext hd⟩
  cases ers
  rfl

private theorem no_join_Xz {C : Chart G} {a b c d : C.Cell} (R : C.AntiRectangle a b c d)
    (hn : ¬ Nonempty (AntiWitness.Occurrence G.I)) {t : L} {z : P}
    (bt : G.I b.val t) (ct : G.I c.val t) (zt : G.I z t) (zAD : G.I z (C.ray a 2)) :
    ¬ ∃ u, G.I (C.x 0) u ∧ G.I z u :=
  fun ⟨_, Xu, zu⟩ ↦ hn ⟨C.antiWitness R bt ct zt zAD zu Xu⟩

/- Partial decoders avoid any nonemptiness assumptions, even on a single
pencil or on the set of points of a particular line. -/
private noncomputable def readPort {α : Type*} {s : α → Prop}
    (e : {x // s x} ↪ Fin q) (i : Fin q) : Option α :=
  (partialInv e i).map Subtype.val

private theorem readPort_number {α : Type*} {s : α → Prop}
    (e : {x // s x} ↪ Fin q) (x : {x // s x}) : readPort e (e x) = some x.val := by
  simp [readPort, partialInv_left e.injective]

private noncomputable def meet? (G : Geometry P L q) (l m : L) : Option P := by
  classical exact if h : ∃ p, G.I p l ∧ G.I p m then some h.choose else none

private theorem meet?_eq {l m : L} (hne : l ≠ m) {p : P} (hl : G.I p l) (hm : G.I p m) :
    meet? G l m = some p := by
  classical
  have hex : ∃ x, G.I x l ∧ G.I x m := ⟨p, hl, hm⟩
  rw [meet?, dif_pos hex]
  exact congrArg some (G.meet_unique hne hex.choose_spec.1 hex.choose_spec.2 hl hm)

private abbrev Four (α : Type*) := α × α × α × α

variable [Fintype P] [Fintype L]

/-- Missing `BC` and two other points; missing `AD ∩ BC` and four point ports;
or missing `Xz` and four line ports. -/
private abbrev Code (G : Geometry P L q) :=
  (↥(Trim.missingPairs G.I) × P × P) ⊕
  (↥(Trim.missingPairs (Trim.transpose G.I)) × Four (Fin q)) ⊕
  (↥(Trim.missingPairs G.I) × Four (Fin q))

private def four? {α : Type*} : Option α → Option α → Option α → Option α → Option (Four α)
  | some a, some b, some c, some d => some (a, b, c, d)
  | _, _, _, _ => none

private noncomputable def decode (G : Geometry P L q) : Code G → Option (Four P)
  | .inl (bc, a, d) => some (a, bc.val.1, bc.val.2, d)
  | .inr (.inl (ls, ia, ib, ic, id')) =>
    four? (readPort (G.lport ls.val.1) ia) (readPort (G.lport ls.val.2) ib)
      (readPort (G.lport ls.val.2) ic) (readPort (G.lport ls.val.1) id')
  | .inr (.inr (xz, iab, icd, iad, it)) =>
    (four? (readPort (G.pport xz.val.1) iab) (readPort (G.pport xz.val.1) icd)
      (readPort (G.pport xz.val.2) iad) (readPort (G.pport xz.val.2) it)).bind fun ⟨ab, cd, ad, t⟩ ↦
        four? (meet? G ab ad) (meet? G ab t) (meet? G cd t) (meet? G cd ad)

private theorem exists_code (C : Chart G) (r : PartialLatin.Rectangle C.lab)
    (hn : ¬ Nonempty (AntiWitness.Occurrence G.I)) :
    ∃ w : Code G, decode G w = some (r.a.val, r.b.val, r.c.val, r.d.val) := by
  classical
  by_cases hBC : ∃ t, G.I r.b.val t ∧ G.I r.c.val t
  case neg =>
    exact ⟨.inl (⟨(r.b.val, r.c.val), Trim.mem_missingPairs.mpr hBC⟩, r.a.val, r.d.val), rfl⟩
  obtain ⟨t, bt, ct⟩ := hBC
  have R := C.antiRectangle_of_rectangle r
  have dAD : G.I r.d.val (C.ray r.a 2) := R.sym_ad ▸ C.on_ray r.d 2
  by_cases hmeet : ∃ z, G.I z (C.ray r.a 2) ∧ G.I z t
  case neg =>
    have miss : (C.ray r.a 2, t) ∈ Trim.missingPairs (Trim.transpose G.I) :=
      Trim.mem_missingPairs.mpr hmeet
    refine ⟨.inr (.inl (⟨_, miss⟩, G.lport _ ⟨_, C.on_ray r.a 2⟩,
      G.lport t ⟨_, bt⟩, G.lport t ⟨_, ct⟩, G.lport _ ⟨_, dAD⟩)), ?_⟩
    simp [decode, four?, readPort_number]
  obtain ⟨z, zAD, zt⟩ := hmeet
  have miss : (C.x 0, z) ∈ Trim.missingPairs G.I :=
    Trim.mem_missingPairs.mpr (no_join_Xz R hn bt ct zt zAD)
  refine ⟨.inr (.inr (⟨_, miss⟩, G.pport _ ⟨_, C.dir_ray r.a 0⟩,
    G.pport _ ⟨_, C.dir_ray r.c 0⟩, G.pport z ⟨_, zAD⟩, G.pport z ⟨_, zt⟩)), ?_⟩
  -- Each row is distinct from BC (which does not contain X), and from AD
  -- (different directions at its corner on AD). Thus all four meets decode.
  have row_ne_t (p : C.Cell) : C.ray p 0 ≠ t :=
    fun h ↦ R.dir_not_on_BC bt ct 0 (h ▸ C.dir_ray p 0)
  have cd_ne_ad : C.ray r.c 0 ≠ C.ray r.a 2 := by
    rw [R.row_cd, R.sym_ad]
    exact (C.ray_inj r.d).ne (by decide)
  have bAB : G.I r.b.val (C.ray r.a 0) := R.row_ab ▸ C.on_ray r.b 0
  have dCD : G.I r.d.val (C.ray r.c 0) := R.row_cd ▸ C.on_ray r.d 0
  have ma := meet?_eq ((C.ray_inj r.a).ne (by decide : (0 : Fin 3) ≠ 2))
    (C.on_ray r.a 0) (C.on_ray r.a 2)
  have mb := meet?_eq (row_ne_t r.a) bAB bt
  have mc := meet?_eq (row_ne_t r.c) (C.on_ray r.c 0) ct
  have md := meet?_eq cd_ne_ad dCD dAD
  simp [decode, four?, readPort_number, ma, mb, mc, md]

/-- Count the three types of codes separately. Only the first uses two
unrestricted points; the other two each use four ports in `Fin q`. -/
theorem sum_card_rectangle_le_missingPairs (G : Geometry P L q) [Fintype (Chart G)]
    [∀ C : Chart G, Fintype C.Cell] (hn : ¬ Nonempty (AntiWitness.Occurrence G.I)) :
    (∑ C : Chart G, Fintype.card (PartialLatin.Rectangle C.lab)) ≤
      (Trim.missingPairs G.I).card * (Fintype.card P) ^ 2 +
      ((Trim.missingPairs (Trim.transpose G.I)).card + (Trim.missingPairs G.I).card) * q ^ 4 := by
  classical
  choose enc henc using fun r : Σ C : Chart G, PartialLatin.Rectangle C.lab ↦ exists_code r.1 r.2 hn
  have inj : Injective enc := by
    intro r s h
    apply rectangle_corners_injective G
    exact Option.some.inj ((henc r).symm.trans ((congrArg (decode G) h).trans (henc s)))
  calc
    _ = Fintype.card (Σ C : Chart G, PartialLatin.Rectangle C.lab) := Fintype.card_sigma.symm
    _ ≤ Fintype.card (Code G) := Fintype.card_le_of_injective enc inj
    _ = _ := by
      simp only [Code, Four, Fintype.card_sum, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
      ring

/-- Global count of ordered anti-Fano violating rectangles in the absence of
an anti-Fano occurrence. No cardinality assumption on the line set is needed. -/
theorem sum_card_rectangle_le (G : Geometry P L q) [Fintype (Chart G)]
    [∀ C : Chart G, Fintype C.Cell] {B : ℕ} (hP : Fintype.card P = q ^ 2)
    (hp : (Trim.missingPairs G.I).card ≤ B) (hl : (Trim.missingPairs (Trim.transpose G.I)).card ≤ B)
    (hn : ¬ Nonempty (AntiWitness.Occurrence G.I)) :
    (∑ C : Chart G, Fintype.card (PartialLatin.Rectangle C.lab)) ≤ 3 * B * q ^ 4 := by
  calc
    _ ≤ _ := sum_card_rectangle_le_missingPairs G hn
    _ ≤ B * (Fintype.card P) ^ 2 + (B + B) * q ^ 4 := Nat.add_le_add
      (Nat.mul_le_mul_right _ hp) (Nat.mul_le_mul_right _ (Nat.add_le_add hl hp))
    _ = _ := by rw [hP]; ring

end Erdos713.FanoChart
