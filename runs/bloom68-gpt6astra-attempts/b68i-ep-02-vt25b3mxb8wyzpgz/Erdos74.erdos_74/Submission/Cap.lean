import FormalConjecturesUtil

/-!
# Height caps for the Erdős 74 reduction

The cap graph, its three-color extension, and corrected-height identities are
adapted from the separately checked `CriticalGluingAudit.lean`. The arithmetic
and coloring extension lemmas below do not depend on the finite-profile API.
-/

namespace E74

open SimpleGraph

universe u
variable {V : Type u}

/-- The induced core with a new apex adjacent to the selected boundary. -/
def cap (G : SimpleGraph V) (C B : Set V) : SimpleGraph (Option C) where
  Adj x y := match x, y with
    | some u, some v => G.Adj u.val v.val
    | none, some v => v.val ∈ B
    | some u, none => u.val ∈ B
    | none, none => False
  symm := ⟨by
    intro x y h
    cases x <;> cases y
    all_goals first | exact h | exact G.adj_symm h⟩
  loopless := ⟨by
    intro x
    cases x with
    | none => exact not_false
    | some x => exact G.irrefl⟩

/-- Any cap 3-coloring can be normalized so that its apex has color 2. -/
lemma normalize_apex (G : SimpleGraph V) (C B : Set V)
    (hc : (cap G C B).Colorable 3) :
    ∃ ψ : (cap G C B).Coloring (Fin 3), ψ none = 2 := by
  classical
  obtain ⟨φ⟩ := hc
  let e : Equiv.Perm (Fin 3) := Equiv.swap (φ none) 2
  let ψ : (cap G C B).Coloring (Fin 3) :=
    Coloring.mk (fun v => e (φ v)) (fun hvw h => φ.valid hvw (e.injective h))
  exact ⟨ψ, Equiv.swap_apply_left _ _⟩

/-- A single independent separator suffices: no orientation/flip matching of
binary colorings, and no correlation between boundary components, is needed. -/
theorem colorable_of_cap
    (G : SimpleGraph V) (C B S : Set V) (b : V → Fin 2)
    (hind : ∀ ⦃u v : V⦄, u ∈ S → v ∈ S → ¬ G.Adj u v)
    (hcross : ∀ ⦃u v : V⦄, G.Adj u v → u ∈ C → v ∉ C → u ∈ B ∧ v ∈ S)
    (hbin : ∀ ⦃u v : V⦄, G.Adj u v → u ∉ C → v ∉ C → b u ≠ b v)
    (hc : (cap G C B).Colorable 3) : G.Colorable 3 := by
  classical
  obtain ⟨ψ, hψ⟩ := normalize_apex G C B hc
  let embed : Fin 2 → Fin 3 := fun x => ⟨x.val, by omega⟩
  have hembed : Function.Injective embed := by
    intro x y h
    apply Fin.ext
    exact congrArg (fun z : Fin 3 => z.val) h
  have hne2 (x : Fin 2) : embed x ≠ 2 := by
    intro h
    have := congrArg Fin.val h
    have := x.isLt
    dsimp [embed] at *
    omega
  let c : V → Fin 3 := fun v =>
    if h : v ∈ C then ψ (some ⟨v, h⟩) else if v ∈ S then 2 else embed (b v)
  refine ⟨Coloring.mk c ?_⟩
  intro u v huv
  by_cases hu : u ∈ C
  · by_cases hv : v ∈ C
    · simpa [c, hu, hv] using
        (ψ.valid (show (cap G C B).Adj (some ⟨u, hu⟩) (some ⟨v, hv⟩) from huv))
    · obtain ⟨huB, hvS⟩ := hcross huv hu hv
      have hne := ψ.valid
        (show (cap G C B).Adj (some ⟨u, hu⟩) none from huB)
      simpa [c, hu, hv, hvS, hψ] using hne
  · by_cases hv : v ∈ C
    · obtain ⟨hvB, huS⟩ := hcross (G.adj_symm huv) hv hu
      have hne := ψ.valid
        (show (cap G C B).Adj none (some ⟨v, hv⟩) from hvB)
      simpa [c, hu, hv, huS, hψ] using hne
    · by_cases huS : u ∈ S
      · by_cases hvS : v ∈ S
        · exact False.elim (hind huS hvS huv)
        · simpa [c, hu, hv, huS, hvS] using (hne2 (b v)).symm
      · by_cases hvS : v ∈ S
        · simpa [c, hu, hv, huS, hvS] using hne2 (b u)
        · simpa [c, hu, hv, huS, hvS] using hembed.ne (hbin huv hu hv)

/-- The specialization used by the corrected-height cap construction. -/
theorem height_cap_noncolorable
    (G : SimpleGraph V) (h : V → ℕ) (a : ℕ) (b : V → Fin 2)
    (hclean : ∀ ⦃u v : V⦄, G.Adj u v → h u ≤ a + 1 → a ≤ h v →
      h u + 1 = h v ∨ h v + 1 = h u)
    (hbin : ∀ ⦃u v : V⦄, G.Adj u v → a < h u → a < h v → b u ≠ b v)
    (hG : ¬ G.Colorable 3) :
    ¬ (cap G {v | h v ≤ a} {v | h v = a}).Colorable 3 := by
  intro hc
  apply hG
  apply colorable_of_cap G {v | h v ≤ a} {v | h v = a} {v | h v = a + 1} b
  · intro u v hu hv huv
    simp only [Set.mem_ofPred_eq] at hu hv
    have := hclean huv (by omega) (by omega)
    omega
  · intro u v huv hu hv
    simp only [Set.mem_ofPred_eq] at hu hv ⊢
    have := hclean huv (by omega) (by omega)
    omega
  · intro u v huv hu hv
    exact hbin huv (by simpa using hu) (by simpa using hv)
  · exact hc

/-- Correct distance upward by at most one to achieve the requested bit. -/
def correctedHeight (d : ℕ) (bit : Fin 2) : ℕ :=
  if d % 2 = bit.val then d else d + 1

lemma correctedHeight_spec (d : ℕ) (bit : Fin 2) :
    d ≤ correctedHeight d bit ∧ correctedHeight d bit ≤ d + 1 ∧
      correctedHeight d bit % 2 = bit.val := by
  have := bit.isLt
  unfold correctedHeight
  split_ifs <;> omega

lemma good_edge_height_difference (d e : ℕ) (b c : Fin 2)
    (hde : d ≤ e + 1) (hed : e ≤ d + 1) (hbc : b ≠ c) :
    correctedHeight d b + 1 = correctedHeight e c ∨
      correctedHeight e c + 1 = correctedHeight d b := by
  have hb := correctedHeight_spec d b
  have hc := correctedHeight_spec e c
  have hn : b.val ≠ c.val := fun h => hbc (Fin.ext h)
  have := b.isLt
  have := c.isLt
  omega

lemma bad_edge_height_difference (d e : ℕ) (b c : Fin 2)
    (hde : d ≤ e + 1) (hed : e ≤ d + 1) (hbc : b = c) :
    correctedHeight d b = correctedHeight e c ∨
      correctedHeight d b + 2 = correctedHeight e c ∨
      correctedHeight e c + 2 = correctedHeight d b := by
  have hb := correctedHeight_spec d b
  have hc := correctedHeight_spec e c
  subst c
  omega

/-- Corrected heights of adjacent distance levels differ by at most two,
including edges whose two bits agree. -/
lemma correctedHeight_difference_le_two (d e : ℕ) (b c : Fin 2)
    (hde : d ≤ e + 1) (hed : e ≤ d + 1) :
    correctedHeight d b ≤ correctedHeight e c + 2 ∧
      correctedHeight e c ≤ correctedHeight d b + 2 := by
  have hb := correctedHeight_spec d b
  have hc := correctedHeight_spec e c
  omega

@[simp] lemma cap_adj_some_some (G : SimpleGraph V) (C B : Set V) (u v : C) :
    (cap G C B).Adj (some u) (some v) ↔ G.Adj u.val v.val := Iff.rfl

@[simp] lemma cap_adj_none_some (G : SimpleGraph V) (C B : Set V) (v : C) :
    (cap G C B).Adj none (some v) ↔ v.val ∈ B := Iff.rfl

@[simp] lemma cap_adj_some_none (G : SimpleGraph V) (C B : Set V) (v : C) :
    (cap G C B).Adj (some v) none ↔ v.val ∈ B := Iff.rfl

/-- A clean band with both margins. Integer division assigns each forbidden
height to exactly one of the `2*s+1` spaced candidates. In fact this also works
for `N = 0`. -/
theorem exists_safe_band (s N : ℕ) (T : Finset ℕ) (hT : T.card ≤ 2 * s) :
    ∃ a : ℕ, N + 10 ≤ a ∧ a + N + 10 ≤ (2 * s + 1) * (2 * N + 21) ∧
      ∀ h ∈ T, a + N + 10 < h ∨ h + N + 10 < a := by
  classical
  have hcard : (T.image (fun h => h / (2 * N + 21))).card <
      (Finset.range (2 * s + 1)).card := by
    rw [Finset.card_range]
    exact lt_of_le_of_lt Finset.card_image_le (by omega)
  obtain ⟨j, hj, hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  have hjle : j + 1 ≤ 2 * s + 1 := by simpa using hj
  refine ⟨N + 10 + j * (2 * N + 21), by omega, ?_, ?_⟩
  · have hmul := Nat.mul_le_mul_right (2 * N + 21) hjle
    simp only [Nat.add_mul, Nat.one_mul] at hmul ⊢
    omega
  · intro h hh
    have hq : h / (2 * N + 21) ≠ j := by
      intro hq
      exact hnot (Finset.mem_image.mpr ⟨h, hh, hq⟩)
    by_contra hn
    push Not at hn
    apply hq
    apply Nat.div_eq_of_lt_le
    · omega
    · rw [Nat.add_mul, Nat.one_mul]
      omega

/-- Fewer than `N` vertices cannot occupy all `N` layers immediately below `a`. -/
theorem exists_missing_height (h : V → ℕ) (T : Finset V) (a N : ℕ)
    (hNa : N ≤ a) (hT : T.card < N) :
    ∃ l : ℕ, a - N ≤ l ∧ l < a ∧ ∀ v ∈ T, h v ≠ l := by
  classical
  have hcard : (T.image h).card < (Finset.Ico (a - N) a).card := by
    rw [Nat.card_Ico]
    have hi := Finset.card_image_le (s := T) (f := h)
    omega
  obtain ⟨l, hl, hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  refine ⟨l, (Finset.mem_Ico.mp hl).1, (Finset.mem_Ico.mp hl).2, ?_⟩
  intro v hv heq
  exact hnot (Finset.mem_image.mpr ⟨v, hv, heq⟩)

/-- If a cap subset of size at most `N` contains the apex, its old vertices
miss a height in the `N` layers immediately below the boundary. -/
theorem exists_missing_cap_height (h : V → ℕ) (a N : ℕ)
    (S : Finset (Option {v : V | h v ≤ a})) (hNa : N ≤ a)
    (hS : S.card ≤ N) (hz : none ∈ S) :
    ∃ l : ℕ, a - N ≤ l ∧ l < a ∧
      ∀ v : {v : V | h v ≤ a}, some v ∈ S → h v.val ≠ l := by
  classical
  have hcard : S.eraseNone.card < N := by
    rw [Finset.card_eraseNone_eq_card_erase]
    exact (Finset.card_erase_lt_of_mem hz).trans_le hS
  obtain ⟨l, hlo, hhi, hl⟩ := exists_missing_height
    (fun v : {v : V | h v ≤ a} => h v.val) S.eraseNone a N hNa hcard
  exact ⟨l, hlo, hhi, fun v hv => hl v (Finset.mem_eraseNone.mpr hv)⟩

/-- Glue an arbitrary lower cut to the clean upper-band cut. The apex receives
the opposite of the common boundary bit. -/
def capBinaryCut (h : V → ℕ) (a l : ℕ) (b c : V → Fin 2) (bit : Fin 2) :
    Option {v : V | h v ≤ a} → Fin 2
  | none => bit + 1
  | some v => if h v.val < l then c v.val else b v.val

/-- All monochromatic edges of the glued cap cut come from monochromatic
edges of the old lower cut. This pointwise version is independent of any
edge-bipartization invariant, and also applies after deleting lower edges. -/
theorem capBinaryCut_bad_edge (G : SimpleGraph V) (h : V → ℕ) (a l : ℕ)
    (b c : V → Fin 2) (bit : Fin 2) (S : Set (Option {v : V | h v ≤ a}))
    (hla : l < a)
    (hmiss : ∀ v : {v : V | h v ≤ a}, some v ∈ S → h v.val ≠ l)
    (hstep : ∀ ⦃u v : V⦄, G.Adj u v → h u ≤ a → h v ≤ a → l < h v →
      h u + 1 = h v ∨ h v + 1 = h u)
    (hbin : ∀ ⦃u v : V⦄, G.Adj u v → h u ≤ a → h v ≤ a →
      l < h u → l < h v → b u ≠ b v)
    (hboundary : ∀ v : V, h v = a → b v = bit)
    {x y : Option {v : V | h v ≤ a}}
    (hx : x ∈ S) (hy : y ∈ S)
    (hxy : (cap G {v | h v ≤ a} {v | h v = a}).Adj x y)
    (hc : capBinaryCut h a l b c bit x = capBinaryCut h a l b c bit y) :
    ∃ u v : {v : V | h v ≤ a}, x = some u ∧ y = some v ∧
      h u.val < l ∧ h v.val < l ∧ c u.val = c v.val := by
  have hflip : bit + 1 ≠ bit := by fin_cases bit <;> decide
  cases x with
  | none =>
    cases y with
    | none => exact False.elim hxy
    | some v =>
      have hv : h v.val = a := hxy
      have hvlo : ¬ h v.val < l := by omega
      exact False.elim (hflip (by simpa only [capBinaryCut, if_neg hvlo, hboundary _ hv] using hc))
  | some u =>
    cases y with
    | none =>
      have hu : h u.val = a := hxy
      have hulo : ¬ h u.val < l := by omega
      exact False.elim (hflip (by simpa [capBinaryCut, hulo, hboundary _ hu] using hc.symm))
    | some v =>
      have huv : G.Adj u.val v.val := hxy
      have humiss := hmiss u hx
      have hvmiss := hmiss v hy
      by_cases hu : h u.val < l
      · by_cases hv : h v.val < l
        · exact ⟨u, v, rfl, rfl, hu, hv, by simpa [capBinaryCut, hu, hv] using hc⟩
        · have := hstep huv u.property v.property (by omega)
          omega
      · by_cases hv : h v.val < l
        · have := hstep (G.adj_symm huv) v.property u.property (by omega)
          omega
        · exact False.elim (hbin huv u.property v.property (by omega) (by omega)
            (by simpa [capBinaryCut, hu, hv] using hc))

/-- A proper lower cut extends to a binary coloring of the selected cap
vertices across an absent height. -/
theorem height_cap_binary_extension (G : SimpleGraph V) (h : V → ℕ) (a l : ℕ)
    (b c : V → Fin 2) (bit : Fin 2) (S : Set (Option {v : V | h v ≤ a}))
    (hla : l < a)
    (hmiss : ∀ v : {v : V | h v ≤ a}, some v ∈ S → h v.val ≠ l)
    (hstep : ∀ ⦃u v : V⦄, G.Adj u v → h u ≤ a → h v ≤ a → l < h v →
      h u + 1 = h v ∨ h v + 1 = h u)
    (hbin : ∀ ⦃u v : V⦄, G.Adj u v → h u ≤ a → h v ≤ a →
      l < h u → l < h v → b u ≠ b v)
    (hboundary : ∀ v : V, h v = a → b v = bit)
    (hlower : ∀ u v : {v : V | h v ≤ a}, some u ∈ S → some v ∈ S →
      h u.val < l → h v.val < l → G.Adj u.val v.val → c u.val ≠ c v.val) :
    ((cap G {v | h v ≤ a} {v | h v = a}).induce S).Colorable 2 := by
  refine ⟨Coloring.mk (fun x => capBinaryCut h a l b c bit x.val) ?_⟩
  intro x y hxy hc
  obtain ⟨u, v, hu, hv, hul, hvl, hcuv⟩ := capBinaryCut_bad_edge
    G h a l b c bit S hla hmiss hstep hbin hboundary x.property y.property hxy hc
  have huS : some u ∈ S := hu ▸ x.property
  have hvS : some v ∈ S := hv ▸ y.property
  have huv : G.Adj u.val v.val := by
    change (cap G {v | h v ≤ a} {v | h v = a}).Adj x.val y.val at hxy
    simpa only [hu, hv, cap_adj_some_some] using hxy
  exact hlower u v huS hvS hul hvl huv hcuv

/-- On every cap subset of size at most `N`, an arbitrary old cut can be
modified without creating any new monochromatic edge. The clean-band
hypothesis only concerns edges having an endpoint in `[a-N,a]`.

This is the cut-level small-subset bipartization comparison: it does not
assume a definition of the bipartization number or require `V` to be finite. -/
theorem exists_cap_small_cut (G : SimpleGraph V) (h : V → ℕ) (a N : ℕ)
    (b c : V → Fin 2) (bit : Fin 2)
    (S : Finset (Option {v : V | h v ≤ a})) (hNa : N ≤ a) (hS : S.card ≤ N)
    (hclean : ∀ ⦃u v : V⦄, G.Adj u v → h u ≤ a → h v ≤ a → a - N ≤ h v →
      (h u + 1 = h v ∨ h v + 1 = h u) ∧ b u ≠ b v)
    (hboundary : ∀ v : V, h v = a → b v = bit) :
    ∃ d : Option {v : V | h v ≤ a} → Fin 2,
      ∀ ⦃x y⦄, x ∈ S → y ∈ S →
        (cap G {v | h v ≤ a} {v | h v = a}).Adj x y → d x = d y →
        ∃ u v : {v : V | h v ≤ a}, x = some u ∧ y = some v ∧ c u.val = c v.val := by
  classical
  by_cases hz : none ∈ S
  · obtain ⟨l, hlo, hla, hmiss⟩ := exists_missing_cap_height h a N S hNa hS hz
    refine ⟨capBinaryCut h a l b c bit, ?_⟩
    intro x y hx hy hxy hc
    obtain ⟨u, v, hu, hv, _, _, hcuv⟩ := capBinaryCut_bad_edge
      G h a l b c bit S hla hmiss
      (fun {_ _} huv hu hv hlv => (hclean huv hu hv (by omega)).1)
      (fun {_ _} huv hu hv _ hlv => (hclean huv hu hv (by omega)).2)
      hboundary hx hy hxy hc
    exact ⟨u, v, hu, hv, hcuv⟩
  · refine ⟨fun x => x.elim 0 (fun v => c v.val), ?_⟩
    intro x y hx hy _ hc
    cases x with
    | none => exact False.elim (hz hx)
    | some u =>
      cases y with
      | none => exact False.elim (hz hy)
      | some v => exact ⟨u, v, rfl, rfl, hc⟩

/-- Corrected parity makes the height-`a` boundary bit constant. -/
lemma correctedHeight_boundary_bit (d : V → ℕ) (b : V → Fin 2) (a : ℕ)
    {v : V} (hv : correctedHeight (d v) (b v) = a) : (b v).val = a % 2 := by
  have hh := (correctedHeight_spec (d v) (b v)).2.2
  omega

end E74
