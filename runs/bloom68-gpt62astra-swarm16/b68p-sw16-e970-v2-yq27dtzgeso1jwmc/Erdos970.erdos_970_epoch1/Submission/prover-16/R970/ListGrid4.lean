import Submission.R970.RadialFreeze4

/-!
# Actual list coordinates of a full radial prime box

`D.encode x r` contains the short primes in `Fin s` order, **then** the row
prime. `IsListGrid.ofKey` identifies an existing producer's finite grid by its
membership theorem, not by assuming that its products are injective or that its
weights agree. `IsListGrid.equiv` and its inverse use these actual coordinates.
`IsListGrid.physicalMean_eq_sum_div` rewrites the true, unswitched physical
mean using a caller's bounded representatives and their local congruences.
-/

namespace Erdos970.RadialFreeze4.PrimeBox

open Finset Erdos970.DigitalCRT4
open scoped BigOperators

variable {s : ℕ} (D : PrimeBox (Fin s))

/-- The free word (no frozen prefix/suffix, no terminal prime). -/
def encode (x : D.Vertex) (r : D.R) : List ℕ := List.ofFn (fun i ↦ (x i).val) ++ [r.val]

@[simp] theorem length_encode (x : D.Vertex) (r : D.R) : (D.encode x r).length = s + 1 := by
  simp [encode]

@[simp] theorem getElem_encode_axis (x : D.Vertex) (r : D.R) (i : Fin s) :
    (D.encode x r)[i.val]'(by rw [length_encode]; omega) = (x i).val := by
  unfold encode
  rw [List.getElem_append_left (by simpa only [List.length_ofFn] using i.isLt), List.getElem_ofFn]

@[simp] theorem getElem_encode_row (x : D.Vertex) (r : D.R) :
    (D.encode x r)[s]'(by rw [length_encode]; omega) = r.val := by
  simp [encode, List.getElem_append_right]

@[simp] theorem prod_encode (x : D.Vertex) (r : D.R) : (D.encode x r).prod = D.radius x r := by
  simp [encode, List.prod_ofFn, radius_eq, mul_comm]

theorem mem_encode_iff {p : ℕ} (x : D.Vertex) (r : D.R) :
    p ∈ D.encode x r ↔ (∃ i, (x i).val = p) ∨ p = r.val := by
  simp [encode]

/-- The intrinsic, positional membership test; there is no ordering convention
on the *values* of the short primes beyond the order of the given axes. -/
structure Fits (g : List ℕ) : Prop where
  length_eq : g.length = s + 1
  axis_mem : ∀ i : Fin s, g[i.val]'(by rw [length_eq]; omega) ∈ D.S i
  row_mem : g[s]'(by rw [length_eq]; omega) ∈ D.R

theorem fits_encode (x : D.Vertex) (r : D.R) : D.Fits (D.encode x r) where
  length_eq := D.length_encode x r
  axis_mem i := by rw [getElem_encode_axis]; exact (x i).property
  row_mem := by rw [getElem_encode_row]; exact r.property

variable {D} {g : List ℕ}

/-- Literal short coordinates of a word in the box. -/
def Fits.vertex (h : D.Fits g) : D.Vertex := fun i ↦ ⟨_, h.axis_mem i⟩

/-- The last entry of the same word, not a newly chosen prime from the row cell. -/
def Fits.row (h : D.Fits g) : ↥D.R := ⟨_, h.row_mem⟩

theorem Fits.encode_vertex_row (h : D.Fits g) : D.encode h.vertex h.row = g := by
  apply List.ext_getElem
  · rw [length_encode, h.length_eq]
  · intro j _ hj
    by_cases ha : j < s
    · exact D.getElem_encode_axis _ _ ⟨j, ha⟩
    · have : j = s := by have := h.length_eq; omega
      subst j
      exact D.getElem_encode_row _ _

variable (D)

/-- The canonical finite set, if a caller does not already have its own `G`. -/
def listGrid : Finset (List ℕ) :=
  univ.image (fun y : D.Vertex × ↥D.R ↦ D.encode y.1 y.2)

theorem mem_listGrid_iff (g : List ℕ) : g ∈ D.listGrid ↔ D.Fits g := by
  constructor
  · intro hg
    obtain ⟨⟨x, r⟩, _, rfl⟩ := mem_image.mp hg
    exact D.fits_encode x r
  · intro h
    exact mem_image.mpr ⟨(h.vertex, h.row), mem_univ _, h.encode_vertex_row⟩

/-- Characterization of an *existing* finite set of free words. -/
structure IsListGrid (G : Finset (List ℕ)) : Prop where
  mem_iff : ∀ g, g ∈ G ↔ D.Fits g

theorem isListGrid_listGrid : D.IsListGrid D.listGrid := ⟨D.mem_listGrid_iff⟩

namespace IsListGrid

variable {D} {G : Finset (List ℕ)} (h : D.IsListGrid G)

include h

theorem eq_listGrid : G = D.listGrid := Finset.ext fun g ↦ (h.mem_iff g).trans (D.mem_listGrid_iff g).symm

theorem encode_mem (x : D.Vertex) (r : D.R) : D.encode x r ∈ G := (h.mem_iff _).mpr (D.fits_encode x r)

/-- The forward map is the ordered prime word; the inverse reads its entries.
In particular this works even for no short axes (`s = 0`). -/
def equiv : (D.Vertex × ↥D.R) ≃ ↥G where
  toFun y := ⟨D.encode y.1 y.2, h.encode_mem y.1 y.2⟩
  invFun g := let hg := (h.mem_iff _).mp g.property; (hg.vertex, hg.row)
  left_inv y := Prod.ext (funext fun i ↦ Subtype.ext (D.getElem_encode_axis y.1 y.2 i))
    (Subtype.ext (D.getElem_encode_row y.1 y.2))
  right_inv g := Subtype.ext (((h.mem_iff _).mp g.property).encode_vertex_row)

@[simp] theorem equiv_apply_val (y : D.Vertex × ↥D.R) : (h.equiv y).val = D.encode y.1 y.2 := rfl

@[simp] theorem equiv_symm_axis (g : ↥G) (i : Fin s) :
    ((h.equiv.symm g).1 i).val = g.val[i.val]'(by rw [((h.mem_iff _).mp g.property).length_eq]; omega) := rfl

@[simp] theorem equiv_symm_row (g : ↥G) :
    (h.equiv.symm g).2.val = g.val[s]'(by rw [((h.mem_iff _).mp g.property).length_eq]; omega) := rfl

@[simp] theorem radius_symm (g : ↥G) : D.radius (h.equiv.symm g).1 (h.equiv.symm g).2 = g.val.prod := by
  rw [← prod_encode]
  exact congrArg List.prod (congrArg Subtype.val (h.equiv.apply_symm_apply g))

/-- Convert, e.g., a producer's coprimality certificate on list products to
the radius hypothesis of `D.physicalMean`. -/
theorem forall_radius_iff (Q : ℕ → Prop) : (∀ x r, Q (D.radius x r)) ↔ ∀ g ∈ G, Q g.prod := by
  constructor
  · intro hall g hg
    simpa only [h.radius_symm] using hall (h.equiv.symm ⟨g, hg⟩).1 (h.equiv.symm ⟨g, hg⟩).2
  · intro hall x r
    simpa only [prod_encode] using hall _ (h.encode_mem x r)

theorem prod_pos {g : List ℕ} (hg : g ∈ G) : 0 < g.prod :=
  (h.forall_radius_iff (0 < ·)).mp D.radius_pos g hg

theorem card_eq : G.card = (∏ i, (D.S i).card) * D.R.card := by
  simpa only [Fintype.card_prod, Vertex, Fintype.card_pi, Fintype.card_coe] using
    (Fintype.card_congr h.equiv).symm

theorem nonempty : G.Nonempty := by
  classical
  let x : D.Vertex := fun i ↦ (D.axis_ne i).to_subtype.some
  let r : D.R := D.row_ne.to_subtype.some
  exact ⟨D.encode x r, h.encode_mem x r⟩

/-! ### Transport of finite sums and uniform means -/

theorem sum_equiv {A : Type*} [AddCommMonoid A] (f : ↥G → A) :
    (∑ x : D.Vertex, ∑ r : D.R, f (h.equiv (x, r))) = ∑ g : ↥G, f g := by
  rw [← Fintype.sum_prod_type']
  exact h.equiv.sum_comp f

theorem sum_encode {A : Type*} [AddCommMonoid A] (f : List ℕ → A) :
    (∑ x : D.Vertex, ∑ r : D.R, f (D.encode x r)) = ∑ g ∈ G, f g :=
  (h.sum_equiv (fun g ↦ f g.val)).trans (sum_coe_sort G f)

theorem expect_equiv {A : Type*} [AddCommMonoid A] [Module ℚ≥0 A] (f : ↥G → A) :
    (𝔼 x : D.Vertex, 𝔼 r : D.R, f (h.equiv (x, r))) = 𝔼 g : ↥G, f g := by
  rw [← expect_product', univ_product_univ]
  exact Fintype.expect_equiv h.equiv _ f (fun _ ↦ rfl)

theorem expect_encode {A : Type*} [AddCommMonoid A] [Module ℚ≥0 A] (f : List ℕ → A) :
    (𝔼 x : D.Vertex, 𝔼 r : D.R, f (D.encode x r)) = 𝔼 g ∈ G, f g := by
  refine (h.expect_equiv (fun g ↦ f g.val)).trans ?_
  simp only [expect, card_univ, Fintype.card_coe, sum_coe_sort]

/-- Subtype version for observables that use the proof that the word is in `G`. -/
theorem expect_equiv_eq_sum_div {K : Type*} [Semifield K] [CharZero K] (f : ↥G → K) :
    (𝔼 x : D.Vertex, 𝔼 r : D.R, f (h.equiv (x, r))) = (∑ g : ↥G, f g) / G.card := by
  rw [h.expect_equiv, Fintype.expect_eq_sum_div_card, Fintype.card_coe]

/-- Ordinary division in the target field, in particular `ℂ` or `ℝ`. -/
theorem expect_encode_eq_sum_div {K : Type*} [Semifield K] [CharZero K] (f : List ℕ → K) :
    (𝔼 x : D.Vertex, 𝔼 r : D.R, f (D.encode x r)) = (∑ g ∈ G, f g) / G.card :=
  (h.expect_encode f).trans (expect_eq_sum_div_card G f)

omit h

/-! ### The literal key-word membership theorem used by list-grid producers -/

/-- No surjectivity/injectivity hypothesis on `key`, no sortedness hypothesis
on `cells`: just the producer's membership theorem and its prime cells. -/
theorem ofKey (cells : List ℕ) (len : cells.length = s + 1) (key : ℕ → ℕ)
    (grid : ∀ g, g ∈ G ↔ (∀ p ∈ g, Nat.Prime p) ∧ g.map key = cells)
    (axis : ∀ (i : Fin s) (p : ℕ), p ∈ D.S i ↔
      Nat.Prime p ∧ key p = cells[i.val]'(by rw [len]; omega))
    (row : ∀ p, p ∈ D.R ↔ Nat.Prime p ∧ key p = cells[s]'(by rw [len]; omega)) : D.IsListGrid G := by
  refine ⟨fun g ↦ (grid g).trans ?_⟩
  constructor
  · rintro ⟨prime, keys⟩
    have hl : g.length = s + 1 := by simp only [← len, ← keys, List.length_map]
    have atKey (j : ℕ) (hj : j < g.length) : key g[j] = cells[j]'(by omega) := by
      calc key g[j] = (g.map key)[j]'(by simpa only [List.length_map] using hj) := (List.getElem_map ..).symm
           _ = _ := List.getElem_of_eq keys _
    exact ⟨hl, fun i ↦ (axis i _).mpr ⟨prime _ (List.getElem_mem ..), atKey i _⟩,
      (row _).mpr ⟨prime _ (List.getElem_mem ..), atKey s _⟩⟩
  · intro hf
    have hl := hf.length_eq
    have entry (j : ℕ) (hj : j < g.length) :
        (g[j]).Prime ∧ key g[j] = cells[j]'(by omega) := by
      by_cases ha : j < s
      · exact (axis ⟨j, ha⟩ _).mp (hf.axis_mem ⟨j, ha⟩)
      · have : j = s := by omega
        subst j
        exact (row _).mp hf.row_mem
    refine ⟨?_, List.ext_getElem (by simp only [List.length_map, hl, len]) ?_⟩
    · intro p hp
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
      exact (entry j hj).1
    · intro j hj _
      rw [List.getElem_map]
      exact (entry j (by simpa using hj)).2

/-- Convenience adapter when the cells are given by one lane-valued function. -/
theorem ofLanes (cells : List ℕ) (len : cells.length = s + 1) (key : ℕ → ℕ) (lane : ℕ → Finset ℕ)
    (grid : ∀ g, g ∈ G ↔ (∀ p ∈ g, Nat.Prime p) ∧ g.map key = cells)
    (mem_lane : ∀ c p, p ∈ lane c ↔ Nat.Prime p ∧ key p = c)
    (axis : ∀ i : Fin s, D.S i = lane (cells[i.val]'(by rw [len]; omega)))
    (row : D.R = lane (cells[s]'(by rw [len]; omega))) : D.IsListGrid G :=
  ofKey cells len key grid (fun i p ↦ (axis i) ▸ mem_lane _ p) (fun p ↦ row ▸ mem_lane _ p)

end IsListGrid

/-! ### The bounded physical class on the genuine composite modulus -/

variable {v P : ℕ} (hvP : v.Coprime P) (cop : ∀ x r, (v * P).Coprime (D.radius x r))
variable (rv : ZMod v) (label : (q : ℕ) → ZMod q)

/-- The unswitched `.val` used in `D.physicalMean`, at modulus `v * P * radius`. -/
noncomputable abbrev trueval (x : D.Vertex) (r : D.R) : ℕ :=
  ((D.axes x).physicalResidue (D.rowCoprime x r) hvP (cop x r) rv (label P)
    (fun i ↦ label (x i).val) (label r.val)).val

/-- Unswitched projections plus the bound imply equality as natural numbers,
not merely equality of characters or congruence modulo the conductor. -/
theorem trueval_eq_of_match (x : D.Vertex) (r : D.R) {n : ℕ} (lt : n < v * P * D.radius x r)
    (atV : (n : ZMod v) = rv) (atP : (n : ZMod P) = label P)
    (atR : (n : ZMod r.val) = label r.val) (atS : ∀ i, (n : ZMod (x i).val) = label (x i).val) :
    D.trueval hvP cop rv label x r = n := by
  have he := ((D.axes x).natCast_eq_physicalResidue_iff (D.rowCoprime x r) hvP (cop x r)
    rv (label P) (fun i ↦ label (x i).val) (label r.val) n).mpr ⟨⟨atV, atP⟩, atR, fun i _ ↦ atS i⟩
  exact (congrArg ZMod.val he).symm.trans (ZMod.val_natCast_of_lt lt)

/-- One projection for each entry of the *actual word* supplies both the row
projection and all short projections. -/
theorem trueval_eq_of_list_match (x : D.Vertex) (r : D.R) {n : ℕ}
    (lt : n < v * P * (D.encode x r).prod) (atV : (n : ZMod v) = rv) (atP : (n : ZMod P) = label P)
    (atWord : ∀ q ∈ D.encode x r, (n : ZMod q) = label q) : D.trueval hvP cop rv label x r = n :=
  D.trueval_eq_of_match hvP cop rv label x r (by simpa only [prod_encode] using lt) atV atP
    (atWord _ ((D.mem_encode_iff x r).mpr (Or.inr rfl)))
    (fun i ↦ atWord _ ((D.mem_encode_iff x r).mpr (Or.inl ⟨i, rfl⟩)))

include hvP cop in
/-- In the caller's old representative the prefix digit is *exactly*
`(switchDigit v rv.val (label P)).val`; the upper digit is taken at its own
modulus, from the twice-switched data on the same row and axes. -/
theorem eq_mixed_of_list_match [NeZero v] [NeZero P] (x : D.Vertex) (r : D.R) {n : ℕ}
    (lt : n < v * P * (D.encode x r).prod) (atV : (n : ZMod v) = rv) (atP : (n : ZMod P) = label P)
    (atWord : ∀ q ∈ D.encode x r, (n : ZMod q) = label q) :
    n = rv.val + v * (switchDigit v rv.val (label P)).val + v * P * (D.trueTrial (P := P) rv label x r).val :=
  (D.trueval_eq_of_list_match hvP cop rv label x r lt atV atP atWord).symm.trans
    (D.physical_val_eq_mixed hvP cop rv label x r)

namespace IsListGrid

variable {D} {G : Finset (List ℕ)} (h : D.IsListGrid G)
include h

/-- Dependent version: the existing physical representative need only be
specified on the finite grid. Both the numerator *and* denominator are evaluated
at the very same list. `k` is a signed frequency; `b` is any real endpoint. -/
theorem physicalMean_eq_subtype_sum_div (n : ↥G → ℕ) (lt : ∀ g, n g < v * P * g.val.prod)
    (atV : ∀ g, (n g : ZMod v) = rv) (atP : ∀ g, (n g : ZMod P) = label P)
    (atWord : ∀ g, ∀ q ∈ g.val, (n g : ZMod q) = label q) (k : ℤ) (b : ℝ) :
    D.physicalMean hvP cop rv label k b =
      (∑ g : ↥G, phase ((k : ℝ) * ((n g : ℝ) - b) / (v * P * g.val.prod : ℕ))) / G.card := by
  let F (g : ↥G) := phase ((k : ℝ) * ((n g : ℝ) - b) / (v * P * g.val.prod : ℕ))
  refine Eq.trans ?_ (h.expect_equiv_eq_sum_div F)
  unfold physicalMean
  refine expect_congr rfl (fun x _ ↦ expect_congr rfl (fun r _ ↦ ?_))
  let g := h.equiv (x, r)
  have he := D.trueval_eq_of_list_match hvP cop rv label x r (lt g) (atV g) (atP g) (atWord g)
  change phase ((k : ℝ) * ((D.trueval hvP cop rv label x r : ℝ) - b) / (v * P * D.radius x r : ℕ)) =
    phase ((k : ℝ) * ((n g : ℝ) - b) / (v * P * (D.encode x r).prod : ℕ))
  rw [he, prod_encode]

/-- Finset form for a producer's existing bounded representatives, known only
by their physical projections. No `n`-data off `G` are tested. -/
theorem physicalMean_eq_sum_div (n : List ℕ → ℕ) (lt : ∀ g ∈ G, n g < v * P * g.prod)
    (atV : ∀ g ∈ G, (n g : ZMod v) = rv) (atP : ∀ g ∈ G, (n g : ZMod P) = label P)
    (atWord : ∀ g ∈ G, ∀ q ∈ g, (n g : ZMod q) = label q) (k : ℤ) (b : ℝ) :
    D.physicalMean hvP cop rv label k b =
      (∑ g ∈ G, phase ((k : ℝ) * ((n g : ℝ) - b) / (v * P * g.prod : ℕ))) / G.card := by
  exact (h.physicalMean_eq_subtype_sum_div hvP cop rv label (fun g ↦ n g.val)
    (fun g ↦ lt _ g.property) (fun g ↦ atV _ g.property) (fun g ↦ atP _ g.property)
    (fun g ↦ atWord _ g.property) k b).trans (congrArg (· / (G.card : ℂ))
      (sum_coe_sort G (fun g ↦ phase ((k : ℝ) * ((n g : ℝ) - b) / (v * P * g.prod : ℕ)))))

/-- `Nat.ModEq` spelling for natural residue words. Their labels need not be
bounded; only the *full* representative `n g` has a boundedness hypothesis. -/
theorem physicalMean_eq_sum_div_modEq (aV : ℕ) (a : ℕ → ℕ) (n : List ℕ → ℕ)
    (lt : ∀ g ∈ G, n g < v * P * g.prod) (atV : ∀ g ∈ G, n g ≡ aV [MOD v])
    (atP : ∀ g ∈ G, n g ≡ a P [MOD P]) (atWord : ∀ g ∈ G, ∀ q ∈ g, n g ≡ a q [MOD q])
    (k : ℤ) (b : ℝ) : D.physicalMean hvP cop (aV : ZMod v) (fun q ↦ (a q : ZMod q)) k b =
      (∑ g ∈ G, phase ((k : ℝ) * ((n g : ℝ) - b) / (v * P * g.prod : ℕ))) / G.card :=
  h.physicalMean_eq_sum_div hvP cop _ _ n lt
    (fun g hg ↦ (ZMod.natCast_eq_natCast_iff ..).mpr (atV g hg))
    (fun g hg ↦ (ZMod.natCast_eq_natCast_iff ..).mpr (atP g hg))
    (fun g hg q hq ↦ (ZMod.natCast_eq_natCast_iff ..).mpr (atWord g hg q hq)) k b

/-- If an existing CRT family is residue-valued, its `.val` at the *full*
conductor has the required bound automatically. Consistency is only tested at
`v`, `P` and the primes of the current list, not at all natural moduli. -/
theorem physicalMean_eq_sum_div_residue [NeZero v] [NeZero P] (a : (d : ℕ) → ZMod d)
    (proj : ∀ g ∈ G, ∀ q, q = v ∨ q = P ∨ q ∈ g → ((a (v * P * g.prod)).val : ZMod q) = a q)
    (k : ℤ) (b : ℝ) : D.physicalMean hvP cop (a v) a k b =
      (∑ g ∈ G, phase ((k : ℝ) * (((a (v * P * g.prod)).val : ℝ) - b) / (v * P * g.prod : ℕ))) / G.card := by
  refine h.physicalMean_eq_sum_div hvP cop _ _ _ ?_ (fun g hg ↦ proj g hg _ (Or.inl rfl))
    (fun g hg ↦ proj g hg _ (Or.inr (Or.inl rfl))) (fun g hg q hq ↦ proj g hg q (Or.inr (Or.inr hq))) k b
  intro g hg
  let : NeZero (v * P * g.prod) := ⟨Nat.ne_of_gt (Nat.mul_pos (Nat.pos_of_neZero _) (h.prod_pos hg))⟩
  exact ZMod.val_lt _

end IsListGrid
end Erdos970.RadialFreeze4.PrimeBox
