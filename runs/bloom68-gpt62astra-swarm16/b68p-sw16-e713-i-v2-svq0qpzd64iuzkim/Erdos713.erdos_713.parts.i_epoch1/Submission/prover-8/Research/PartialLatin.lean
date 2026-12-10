import Submission.Research.FanoMetric

/-!
# Completing a partial Latin table

A valid cell has three labels: row (`0`), column (`1`), and symbol (`2`).
Any two labels determine the cell. `exists_completion` extends the rows and
columns independently to permutations and bounds both the disagreement between
the two extensions and the relative-row Hamming error.
-/

open Finset Function
open Erdos713.MetricRounding

namespace Erdos713.PartialLatin

variable {V : Type*} {q : ℕ} (f : V → Fin 3 → Fin q)

/-- Any pair of distinct fields determines the valid cell. -/
def PairInjective : Prop :=
  ∀ k l : Fin 3, k ≠ l → Injective (fun v : V ↦ (f v k, f v l))

/-- Both the row and the column permutation prescribe the given symbol. -/
structure Agrees (L : LatinRows (Fin q)) : Prop where
  row (v : V) : L.perm (f v 0) (f v 1) = f v 2
  col (v : V) : L.ev (f v 1) (f v 0) = f v 2

/-- An ordered rectangle of valid cells `a b / c d` with equal symbols on
`a,d` but unequal symbols on `b,c`. -/
structure Rectangle where
  a : V
  b : V
  c : V
  d : V
  row_ab : f a 0 = f b 0
  row_cd : f c 0 = f d 0
  col_ac : f a 1 = f c 1
  col_bd : f b 1 = f d 1
  sym_ad : f a 2 = f d 2
  sym_ne : f b 2 ≠ f c 2

noncomputable instance [Fintype V] : Fintype (Rectangle f) :=
  Fintype.ofInjective (fun r : Rectangle f ↦ (r.a, r.b, r.c, r.d)) <| by
    intro r r' h
    cases r; cases r'
    simpa only [Prod.mk.injEq, Rectangle.mk.injEq] using h

/-- The bad diagonal rules out a repeated row. -/
theorem Rectangle.row_ne (r : Rectangle f) (hf : PairInjective f) : f r.a 0 ≠ f r.c 0 := by
  intro h
  have hac := hf 0 1 (by decide) (Prod.ext h r.col_ac)
  have hbd := hf 0 1 (by decide) (Prod.ext (r.row_ab.symm.trans (h.trans r.row_cd)) r.col_bd)
  exact r.sym_ne (by simpa only [hbd, ← hac] using r.sym_ad.symm)

/-- The bad diagonal rules out a repeated column. -/
theorem Rectangle.col_ne (r : Rectangle f) (hf : PairInjective f) : f r.a 1 ≠ f r.b 1 := by
  intro h
  have hab := hf 0 1 (by decide) (Prod.ext r.row_ab h)
  have hcd := hf 0 1 (by decide) (Prod.ext r.row_cd (r.col_ac.symm.trans (h.trans r.col_bd)))
  exact r.sym_ne (by simpa only [← hab, hcd] using r.sym_ad)

private theorem extend_line [Finite V] (hf : PairInjective f) (k l : Fin 3)
    (hkl : k ≠ l) (hk₂ : k ≠ 2) (i : Fin q) :
    ∃ e : Equiv.Perm (Fin q), ∀ v : V, f v k = i → e (f v l) = f v 2 := by
  let S := {v : V // f v k = i}
  have inj (m : Fin 3) (hm : k ≠ m) : Injective (fun v : S ↦ f v.val m) := by
    intro u v huv
    exact Subtype.ext (hf k m hm (Prod.ext (u.property.trans v.property.symm) huv))
  obtain ⟨e, he⟩ := Equiv.Perm.exists_extending_pair _ _ (inj l hkl) (inj 2 hk₂)
  exact ⟨e, fun v hv ↦ he ⟨v, hv⟩⟩

/-- Extend the rows and columns separately; agreement is only required at valid cells. -/
theorem exists_agrees [Finite V] (hf : PairInjective f) :
    ∃ L : LatinRows (Fin q), Agrees f L := by
  choose p hp using extend_line f hf 0 1 (by decide) (by decide)
  choose e he using extend_line f hf 1 0 (by decide) (by decide)
  exact ⟨⟨p, e⟩, fun v ↦ hp _ v rfl, fun v ↦ he _ v rfl⟩

variable [Fintype V]

/-- Missing `(row, column)` positions, independent of how the permutations are chosen. -/
def holes : Finset (Fin q × Fin q) :=
  (univ.image fun v : V ↦ (f v 0, f v 1))ᶜ

theorem notMem_holes_iff {i x : Fin q} :
    (i, x) ∉ holes f ↔ ∃ v : V, f v 0 = i ∧ f v 1 = x := by
  simp [holes]

/-- The number of holes is exactly the number of cells missing from the square. -/
theorem card_holes (hf : PairInjective f) : (holes f).card = q ^ 2 - Fintype.card V := by
  rw [holes, card_compl, card_image_of_injective _ (hf 0 1 (by decide))]
  simp [pow_two]

/-- Disagreement of the two completions is supported on the holes. -/
theorem tableError_le_holes {L : LatinRows (Fin q)} (hL : Agrees f L) :
    tableError L ≤ (holes f).card := by
  let E := univ.filter fun p : Fin q × Fin q ↦ L.ev p.2 p.1 ≠ L.perm p.1 p.2
  have he : tableError L = E.card := by
    change (∑ x, ∑ i, if L.ev x i = L.perm i x then 0 else 1) = _
    rw [Finset.sum_comm]
    simp [E, card_filter, Fintype.sum_prod_type]
  rw [he]
  apply card_le_card
  rintro ⟨i, x⟩ hp
  by_contra hh
  obtain ⟨v, rfl, rfl⟩ := (notMem_holes_iff f).mp hh
  exact (mem_filter.mp hp).2 ((hL.col v).trans (hL.row v).symm)

/-- Sum of the unnormalized Hamming distances from the squared relative-row
permutations to the identity. -/
def relativeRowError (L : LatinRows (Fin q)) : ℕ :=
  ∑ i, ∑ j, (hammingModel (Fin q)).d ((L.perm i * (L.perm j)⁻¹) ^ 2) 1

private abbrev Triple (q : ℕ) := Fin q × Fin q × Fin q

private def failures (L : LatinRows (Fin q)) : Finset (Triple q) :=
  univ.filter fun ⟨i, j, s⟩ ↦ ((L.perm i * (L.perm j)⁻¹) ^ 2) s ≠ s

private theorem card_failures (L : LatinRows (Fin q)) :
    (failures L).card = relativeRowError L := by
  simp [failures, card_filter, Fintype.sum_prod_type, relativeRowError, hammingModel, hammingDist]
  rfl

/- A witness is either a corner tag, the other row, and a hole, or an entire
valid rectangle. We decode *onto* the failures, so no tie-breaking between
multiple missing corners is needed. -/
private abbrev Witness := (Fin 4 × Fin q × ↥(holes f)) ⊕ Rectangle f

private def fromHole (L : LatinRows (Fin q)) (tag : Fin 4) (other : Fin q)
    (p : Fin q × Fin q) : Triple q :=
  let fromX (i j x : Fin q) := (i, j, L.perm j x)
  let fromY (i j y : Fin q) := fromX i j ((L.perm i).symm (L.perm j y))
  match tag with
  | 0 => fromX p.1 other p.2  -- a = (i,x)
  | 1 => fromY p.1 other p.2  -- b = (i,y)
  | 2 => fromX other p.1 p.2  -- c = (j,x)
  | _ => fromY other p.1 p.2  -- d = (j,y)

private def decode (L : LatinRows (Fin q)) : Witness f → Triple q
  | .inl (tag, other, p) => fromHole L tag other p.val
  | .inr r => (f r.a 0, f r.c 0, f r.c 2)

private theorem covers_failures (L : LatinRows (Fin q))
    (hrow : ∀ v : V, L.perm (f v 0) (f v 1) = f v 2) :
    Set.SurjOn (decode f L) ↑(univ : Finset (Witness f)) ↑(failures L) := by
  rintro ⟨i, j, s⟩ h
  let x := (L.perm j).symm s
  let y := (L.perm j).symm (L.perm i x)
  have hbad : L.perm i y ≠ s := by
    have h' : ((L.perm i * (L.perm j)⁻¹) ^ 2) s ≠ s := (mem_filter.mp h).2
    simpa only [y, x, pow_two, Equiv.Perm.mul_apply, Equiv.Perm.coe_inv] using h'
  by_cases ha : (i, x) ∈ holes f
  · exact ⟨.inl (0, j, ⟨_, ha⟩), mem_univ _, by simp [decode, fromHole, x]⟩
  by_cases hb : (i, y) ∈ holes f
  · exact ⟨.inl (1, j, ⟨_, hb⟩), mem_univ _, by simp [decode, fromHole, y, x]⟩
  by_cases hc : (j, x) ∈ holes f
  · exact ⟨.inl (2, i, ⟨_, hc⟩), mem_univ _, by simp [decode, fromHole, x]⟩
  by_cases hd : (j, y) ∈ holes f
  · exact ⟨.inl (3, i, ⟨_, hd⟩), mem_univ _, by simp [decode, fromHole, y, x]⟩
  obtain ⟨a, ha₀, ha₁⟩ := (notMem_holes_iff f).mp ha
  obtain ⟨b, hb₀, hb₁⟩ := (notMem_holes_iff f).mp hb
  obtain ⟨c, hc₀, hc₁⟩ := (notMem_holes_iff f).mp hc
  obtain ⟨d, hd₀, hd₁⟩ := (notMem_holes_iff f).mp hd
  have symAt (v : V) {k z : Fin q} (hk : f v 0 = k) (hz : f v 1 = z) :
      f v 2 = L.perm k z := by rw [← hrow v, hk, hz]
  have sc : f c 2 = s := (symAt c hc₀ hc₁).trans ((L.perm j).apply_symm_apply s)
  have sd : f d 2 = L.perm i x := (symAt d hd₀ hd₁).trans ((L.perm j).apply_symm_apply _)
  let r : Rectangle f := {
    a, b, c, d
    row_ab := ha₀.trans hb₀.symm
    row_cd := hc₀.trans hd₀.symm
    col_ac := ha₁.trans hc₁.symm
    col_bd := hb₁.trans hd₁.symm
    sym_ad := (symAt a ha₀ ha₁).trans sd.symm
    sym_ne := by rw [symAt b hb₀ hb₁, sc]; exact hbad }
  exact ⟨.inr r, mem_univ _, Prod.ext ha₀ (Prod.ext hc₀ sc)⟩

/-- Each hole accounts for at most `q` triples at each of four corners. Every
remaining failure is witnessed by an ordered rectangle of valid cells. This
bound only uses agreement of the *row* extensions. -/
theorem relativeRowError_le {L : LatinRows (Fin q)}
    (hrow : ∀ v : V, L.perm (f v 0) (f v 1) = f v 2) :
    relativeRowError L ≤ 4 * q * (holes f).card + Fintype.card (Rectangle f) := by
  calc
    relativeRowError L = (failures L).card := (card_failures L).symm
    _ ≤ (univ : Finset (Witness f)).card := card_le_card_of_surjOn _ (covers_failures f L hrow)
    _ = _ := by simp [Witness, Nat.mul_assoc]

/-- The independent extensions agree on the valid cells, disagree with each
other on at most `q² - |V|` cells, and have total relative-row Hamming error at
most `4q (q² - |V|) + |Rectangle f|`. -/
theorem exists_completion (hf : PairInjective f) :
    ∃ L : LatinRows (Fin q), Agrees f L ∧ tableError L ≤ q ^ 2 - Fintype.card V ∧
      relativeRowError L ≤ 4 * q * (q ^ 2 - Fintype.card V) + Fintype.card (Rectangle f) := by
  obtain ⟨L, hL⟩ := exists_agrees f hf
  refine ⟨L, hL, ?_, ?_⟩
  · simpa only [card_holes f hf] using tableError_le_holes f hL
  · simpa only [card_holes f hf] using relativeRowError_le f (L := L) hL.row

end Erdos713.PartialLatin
