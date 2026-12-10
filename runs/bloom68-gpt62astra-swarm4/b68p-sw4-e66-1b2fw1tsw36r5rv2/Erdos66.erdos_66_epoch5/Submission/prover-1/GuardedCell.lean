import Submission.GuardedCellCount

/-! A finite description and decoder for the complete multiset-valued local table.
Only the two target repeats are stored at repeat-dependent cost. For each admissible
label/carry choice and each of the two possible root slots, we store presence, the
two colors, and the two carries out of the field digits. -/
noncomputable section
namespace Erdos66.GuardedCell
open Finset
variable {p K R L EB : ℕ} {ED : ℝ} [Fact p.Prime]

abbrev Entry (L : ℕ) := (Fin L × Fin L) × (Bit × Bit)
abbrev Bank (L : ℕ) := Bit × Bit → Option (Entry L)

/-- Two slots at each middle carry. `none` means there is no such individual root. -/
def Query.bank (Q : Query p K R) (S : RawMask.Seed p K L EB ED) : Bank L := fun u =>
  if u.2.val < (Q.roots S u.1).card then
    some ((S.col Q.i (Q.x₁ S u), S.col Q.j (Q.x₂ S u)), Q.k S u, Q.l S u)
  else none

/-- Reconstruct admissibility using no field element and no uncompressed target halves. -/
def accepts (hx : Fin R) (B : Bank L) (w : Ticket R) : Prop :=
  ∃ z, B w.1 = some z ∧ bump hx w.2.1 z.2.1 = w.1.1

def drawing (hx hy : Fin R) (B : Bank L) (w : Ticket R) : ℕ × ℕ × ℕ :=
  match B w.1 with
  | none => (0,0,0)
  | some ((α,β),kx,ky) =>
    (keyCode w.2.1 w.2.2 α, keyCode (mate hx w.2.1 kx) (mate hy w.2.2 ky) β,
      (bump hy w.2.2 ky).val)

/-- Loop over both first-endpoint repeats and the individual slots, recording *all*
observations with their original multiplicities and outgoing carries. -/
def render (hx hy : Fin R) (B : Bank L) : Multiset (ℕ × ℕ × ℕ) := by
  classical exact (univ.filter (accepts hx B)).val.map (drawing hx hy B)

lemma Query.accepts_bank (Q : Query p K R) (S : RawMask.Seed p K L EB ED) (w : Ticket R) :
    accepts Q.T.hx (Q.bank S) w ↔ Q.valid S w := by
  unfold accepts Query.bank Query.valid
  split <;> simp_all

variable (F : Family) (lo hi stage : ℕ → ℕ)

/-- Exact factorization of a physical row through the bounded root records. -/
theorem row_eq_render (f i j : ℕ) (T : Dig (F.p f) (F.R f)) (c : Bit) :
    let Q : Query _ _ _ := ⟨tag F f i,tag F f j,T,c⟩
    (layout F lo hi stage).row f i j T.pack c = render T.hx T.hy (Q.bank (F.seed f)) := by
  classical
  intro Q
  let A := layout F lo hi stage
  let S := F.seed f
  have pool : (univ.filter (accepts T.hx (Q.bank S))) = Q.tickets S := by
    ext w; simp [Q.accepts_bank S, Q]
  rw [Geom.Layout.row, fiber_eq, image_val_of_injOn (Q.values_inj S (F.hR f)),
    Multiset.map_map, render, pool]
  refine Multiset.map_congr rfl ?_
  intro w hw
  have hv := (Q.mem_tickets S).mp hw
  have ht := (Q.link S w hv).total
  have ho : ((Q.a S w).pack+(Q.b S w).pack+Q.c.val)/(F.p f * F.R f)^2 = (Q.out S w).val := by
    rw [ht]; exact join_div Q.T.pack_lt _
  change (digitCode S Q.i (unpack _ _ _ (Q.a S w).pack),
    digitCode S Q.j (unpack _ _ _ (Q.b S w).pack), _) = drawing T.hx T.hy (Q.bank S) w
  simp only [unpack_pack, drawing, Query.bank, if_pos hv.1]
  exact Prod.ext rfl (Prod.ext rfl ho)

/-- The indices are: first label, binary tag entry, physical entry, mid carry, root slot. -/
abbrev Signature (K L R : ℕ) :=
  (Fin R × Fin R) × ((Fin K × Bit × Bit × Bit × Bit) → Option (Entry L))

def signature (S : RawMask.Seed p K L EB ED) (h : Fin K) (T : Dig p R) : Signature K L R :=
  ((T.hx,T.hy), fun u => (Query.mk u.1 (mate h u.1 u.2.1) T u.2.2.1).bank S u.2.2.2)

/-- A deterministic choice between the possible binary tag entries. For a fixed entry
and first label there is only one complementary label. -/
def entryBit {A : Geom.Layout} {f h i j : ℕ} (ok : A.Compatible f h i j) : Bit :=
  ⟨ok.2.2.choose, by have := ok.2.2.choose_spec.1; omega⟩

lemma compatible_mate {f h i j : ℕ} (ok : (layout F lo hi stage).Compatible f h i j) :
    mate (tag F f h) (tag F f i) (entryBit ok) = tag F f j := by
  let e := entryBit ok
  have he : (i+j+e.val) % F.K f = h := ok.2.2.choose_spec.2
  have hh : h < F.K f := he ▸ Nat.mod_lt _ (F.hK f)
  let hl := bitQuot (n := F.K f) ok.1 ok.2.1 e
  apply Eq.symm
  apply (mate_unique (q := hl) ?_).1
  change i % F.K f + j % F.K f + e.val = h % F.K f + F.K f*((i+j+e.val)/F.K f)
  rw [Nat.mod_eq_of_lt (show i < F.K f from ok.1), Nat.mod_eq_of_lt (show j < F.K f from ok.2.1), Nat.mod_eq_of_lt hh, ←he]
  exact (Nat.mod_add_div _ _).symm

open Classical in
/-- Decoder at a fixed tag target. Irrelevant label pairs/entries produce the same
empty row as in `Geom.Layout.tab`. -/
def readTable (f h : ℕ) (s : Signature (F.K f) (F.L f) (F.R f)) :
    ℕ → ℕ → ℕ → Multiset (ℕ × ℕ × ℕ) := fun i j c =>
  if ok : (layout F lo hi stage).Compatible f h i j ∧ c ≤ 1 then
    render s.1.1 s.1.2 (fun u => s.2 (tag F f i,entryBit ok.1,(⟨c,by omega⟩ : Bit),u))
  else 0

/-- The table is recovered exactly from one finite signature. -/
theorem tab_eq_readTable (f h : ℕ) (T : Dig (F.p f) (F.R f)) :
    (layout F lo hi stage).tab f h T.pack =
    readTable F lo hi stage f h (signature (F.seed f) (tag F f h) T) := by
  classical
  funext i j c
  by_cases ok : (layout F lo hi stage).Compatible f h i j ∧ c ≤ 1
  · simp only [Geom.Layout.tab, readTable, if_pos ok, dif_pos ok]
    let b : Bit := ⟨c,by omega⟩
    change (layout F lo hi stage).row f i j T.pack b.val = _
    rw [row_eq_render]
    simp only [signature, compatible_mate F lo hi stage ok.1]
    rfl
  · simp only [Geom.Layout.tab, readTable, if_neg ok, dif_neg ok]

lemma signature_card (K L R : ℕ) : Fintype.card (Signature K L R) = R^2*(4*L^2+1)^(16*K) := by
  simp only [Signature,Entry,Fintype.card_prod,Fintype.card_fin,Fintype.card_fun,Fintype.card_option]
  ring_nf

open Classical in
/-- Sharp count from the finite alphabet; neither power of `R` depends on `K`. -/
theorem tab_image_card_le_exact (f h : ℕ) :
    let A := layout F lo hi stage
    ((range (A.M f)).image (A.tab f h)).card ≤ (F.R f)^2*(4*(F.L f)^2+1)^(16*F.K f) := by
  intro A
  have sub : (range (A.M f)).image (A.tab f h) ⊆ univ.image (readTable F lo hi stage f h) := by
    intro r hr
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hr
    let T := unpack (F.p f) (F.R f) (F.hR f) t
    have he : T.pack=t := pack_unpack _ (mem_range.mp ht)
    exact mem_image.mpr ⟨_, mem_univ _, he ▸ (tab_eq_readTable F lo hi stage f h T).symm⟩
  exact (card_le_card sub).trans (card_image_le.trans_eq (card_univ.trans (signature_card _ _ _)))

open Classical in
/-- Even if `tab` is viewed as a function on *all* naturals: out-of-range targets
are represented by an all-absent-slot signature, at no extra alphabet cost. -/
theorem tab_range_subset (f h : ℕ) : Set.range ((layout F lo hi stage).tab f h) ⊆
    Set.range (readTable F lo hi stage f h) := by
  rintro _ ⟨t,rfl⟩
  let A := layout F lo hi stage
  by_cases ht : t < A.M f
  · let T := unpack (F.p f) (F.R f) (F.hR f) t
    have he : T.pack=t := pack_unpack _ ht
    exact ⟨_, he ▸ (tab_eq_readTable F lo hi stage f h T).symm⟩
  · let z : Fin (F.R f) := ⟨0,F.hR f⟩
    refine ⟨((z,z), fun _ => none), ?_⟩
    funext i j c
    have hempty : A.fiber f i j t c = ∅ := fiber_empty_of_ge (le_of_not_gt ht)
    change _ = (layout F lo hi stage).tab f h t i j c
    dsimp only [A] at hempty
    by_cases ok : (layout F lo hi stage).Compatible f h i j ∧ c ≤ 1
    · simp only [readTable,Geom.Layout.tab,if_pos ok,dif_pos ok,Geom.Layout.row,hempty]
      simp [render, accepts]
    · simp only [readTable,Geom.Layout.tab,if_neg ok,dif_neg ok]

/-- Finite range on arbitrary natural targets, with the same bound as on actual digits. -/
theorem tab_range_card_le (f h : ℕ) :
    let T := Set.range ((layout F lo hi stage).tab f h)
    T.Finite ∧ T.ncard ≤ (F.R f)^2*(4*(F.L f)^2+1)^(16*F.K f) := by
  classical
  intro T
  have hs := tab_range_subset F lo hi stage f h
  have hfin := Set.finite_range (readTable F lo hi stage f h)
  refine ⟨hfin.subset hs, (Set.ncard_le_ncard hs hfin).trans ?_⟩
  rw [←Set.image_univ]
  exact (Set.ncard_image_le (f := readTable F lo hi stage f h) Set.finite_univ).trans_eq ((Set.ncard_univ _).trans (Nat.card_eq_fintype_card.trans (signature_card _ _ _)))

open Classical in
/-- Uniform palette-entropy bound, exponential only in `K log (L+1)`. -/
theorem tab_image_card_le (f h : ℕ) :
    let A := layout F lo hi stage
    ((range (A.M f)).image (A.tab f h)).card ≤ (F.R f)^2*(2*(F.L f+1))^(32*F.K f) := by
  intro A
  apply (tab_image_card_le_exact F lo hi stage f h).trans
  apply Nat.mul_le_mul_left
  calc
    _ ≤ ((2*(F.L f+1))^2)^(16*F.K f) := Nat.pow_le_pow_left (by ring_nf; omega) _
    _ = _ := by rw [←pow_mul]; congr 1; ring

end Erdos66.GuardedCell
