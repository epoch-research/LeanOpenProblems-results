import Submission.StreamCore
import Submission.WindowCounts

/-! # Selector-level deterministic enumeration for the global mixed-radix stream -/

namespace Erdos66.Stream

open Finset

theorem place_dvd {B : ℕ → ℕ} {j k : ℕ} (h : j ≤ k) : place B j ∣ place B k :=
  ⟨∏ i ∈ Ico j k, B i, (Finset.prod_range_mul_prod_Ico B h).symm⟩

theorem atDigit_from_low (B : ℕ → ℕ) {j k : ℕ} (h : j < k) (a : ℕ) :
    atDigit B (a % place B k) j = atDigit B a j := by
  have hdiv : place B j * B j ∣ place B k := by
    have h' := place_dvd (B := B) (show j+1 ≤ k by omega)
    simpa only [place, Finset.prod_range_succ] using h'
  simp only [atDigit, ← Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ hdiv]

theorem atDigit_from_high (B : ℕ → ℕ) {j k : ℕ} (h : k ≤ j) (a : ℕ) :
    (a / place B k / (place B j / place B k)) % B j = atDigit B a j := by
  simp only [atDigit, Nat.div_div_eq_div_mul, Nat.mul_div_cancel' (place_dvd h)]

/-- The local assumptions used only for upper counting (not for mean asymptotics). -/
structure CountsHyp (C : Configuration) (G : ℕ → ℕ) : Prop where
  base_pos : ∀ i, 0 < C.B i
  mask_bounded : ∀ i x, x ∈ C.S i → x < C.B i
  overhead_pos : ∀ i, 0 < G i
  size_bound : ∀ i, (C.S i).card ^ 2 ≤ (G i)^2 * C.B i
  pair_bound : ∀ i t, (((C.S i ×ˢ C.S i).filter fun z =>
    (z.1 + z.2) % C.B i = t % C.B i).card) ≤ G i

variable {C : Configuration} {G : ℕ → ℕ}

def CountsHyp.block (P : CountsHyp C G) (i : ℕ) : WindowCounts.Block :=
  ⟨C.B i, P.base_pos i, C.S i, P.mask_bounded i, G i,
   P.overhead_pos i, P.size_bound i, P.pair_bound i⟩

/-- Reconstruct the digits in the exact part of a key. The value assigned *in*
`[lo,hi)` is irrelevant. -/
def Configuration.rawDigit (C : Configuration) (s : Key) (j : ℕ) : ℕ :=
  if j < C.lo s.stage then atDigit C.B s.low j else
    (s.high / (place C.B j / place C.B (C.hi s.stage))) % C.B j

theorem Configuration.rawDigit_key {a i j : ℕ}
    (h : j < C.lo i ∨ C.hi i ≤ j) : C.rawDigit (C.key i a) j = atDigit C.B a j := by
  by_cases hj : j < C.lo i
  · simpa only [Configuration.rawDigit, Configuration.key, hj, if_true] using atDigit_from_low C.B hj a
  · have hj' : C.hi i ≤ j := h.resolve_left hj
    simpa only [Configuration.rawDigit, Configuration.key, hj, if_false] using atDigit_from_high C.B hj' a

theorem CountsHyp.supports_none (P : CountsHyp C G) {i a : ℕ} (ha : C.accept i a) (j : ℕ) :
    WindowCounts.Supports P.block (C.lo i) (C.hi i) none a j := by
  unfold WindowCounts.Supports WindowCounts.mode
  split_ifs with h
  · exact ha.2 j (Finset.mem_Ico.mpr h)
  · exact Finset.mem_range.mpr (Nat.mod_lt _ (P.base_pos j))

theorem CountsHyp.supports_key (P : CountsHyp C G) {i a : ℕ} (ha : C.accept i a)
    {s : Key} (hs : C.key i a = s) (j : ℕ) :
    WindowCounts.Supports P.block (C.lo i) (C.hi i) (some (C.rawDigit s)) a j := by
  unfold WindowCounts.Supports WindowCounts.mode
  split_ifs with h
  · exact ha.2 j (Finset.mem_Ico.mpr h)
  · apply Finset.mem_singleton.mpr
    change atDigit C.B a j = (C.rawDigit s j) % C.B j
    rw [← hs, Configuration.rawDigit_key (by omega), atDigit, Nat.mod_mod]

/-- Product of overhead factors above the old raw prefix and below the upper shell cut. -/
def weightLoss (G : ℕ → ℕ) (l k : ℕ) := ∏ j ∈ Ico l k, G j

/-- Ordered representations in the fiber above zero, one or two fixed selector keys. -/
noncomputable def Configuration.fiber (C : Configuration) (i j n : ℕ) (s t : Option Key) :
    Finset (ℕ × ℕ) := by
  classical exact (C.rawPairs i j n).filter fun z =>
    (∀ v ∈ s, C.key i z.1 = v) ∧ (∀ w ∈ t, C.key j z.2 = w)

theorem Configuration.mem_fiber {i j n : ℕ} {v w : Option Key} {z : ℕ × ℕ} :
    z ∈ C.fiber i j n v w ↔
      z ∈ C.rawPairs i j n ∧ (∀ s ∈ v, C.key i z.1 = s) ∧ (∀ t ∈ w, C.key j z.2 = t) := by
  classical simp only [Configuration.fiber, Finset.mem_filter]

/-- Finite-shell upper mean input for distant pairs. -/
theorem CountsHyp.far_raw_sq (P : CountsHyp C G) {i j : ℕ} (n : ℕ)
    (hlo : C.lo i ≤ C.lo j) (hu : C.hi i ≤ i+1) (hfar : i+1 ≤ C.hi j) :
    (C.rawPairs i j n).card ^ 2 ≤ (weightLoss G (C.lo i) (i+1)) ^ 2 *
      (place C.B (C.lo i) * (place C.B (i+1) / place C.B (C.hi i))) * place C.B (C.lo j) := by
  apply WindowCounts.far_card_sq P.block hlo hu hfar
  intro z hz
  obtain ⟨ht, ha, hb⟩ := C.mem_rawPairs.mp hz
  exact ⟨ht, (Finset.mem_Ico.mp ha.1).2, fun m _ => ⟨P.supports_none ha m,P.supports_none hb m⟩⟩

theorem CountsHyp.left_fiber_sq (P : CountsHyp C G) {i j : ℕ} (n : ℕ) (s : Key)
    (hlo : C.lo i ≤ C.lo j) (hu : C.hi i ≤ C.hi j) :
    (C.fiber i j n (some s) none).card ^ 2 ≤ (weightLoss G (C.lo i) (i+1)) ^ 2 *
      place C.B (C.lo j) := by
  apply WindowCounts.left_key_card_sq P.block (C.rawDigit s) hlo hu
  intro z hz
  obtain ⟨h, hL, _⟩ := C.mem_fiber.mp hz
  obtain ⟨ht, ha, hb⟩ := C.mem_rawPairs.mp h
  exact ⟨ht, (Finset.mem_Ico.mp ha.1).2, fun m _ =>
    ⟨P.supports_key ha (hL s rfl) m,P.supports_none hb m⟩⟩

theorem CountsHyp.right_fiber_sq (P : CountsHyp C G) {i j : ℕ} (n : ℕ) (s : Key)
    (hlo : C.lo i ≤ C.lo j) (hu : C.hi i ≤ i+1) :
    (C.fiber i j n none (some s)).card ^ 2 ≤ (weightLoss G (C.lo i) (i+1)) ^ 2 *
      (place C.B (i+1) / place C.B (C.hi i)) := by
  apply WindowCounts.right_key_card_sq P.block (C.rawDigit s) hlo hu
  intro z hz
  obtain ⟨h, _, hR⟩ := C.mem_fiber.mp hz
  obtain ⟨ht, ha, hb⟩ := C.mem_rawPairs.mp h
  exact ⟨ht, (Finset.mem_Ico.mp ha.1).2, fun m _ =>
    ⟨P.supports_none ha m, P.supports_key hb (hR s rfl) m⟩⟩

theorem CountsHyp.right_fiber_le_one (P : CountsHyp C G) {i j : ℕ} (n : ℕ) (s : Key)
    (hsmall : i+1 ≤ C.lo j) :
    (C.fiber i j n none (some s)).card ≤ 1 := by
  apply WindowCounts.right_key_card_le_one P.block (C.rawDigit s) hsmall
  intro z hz
  obtain ⟨h, _, hR⟩ := C.mem_fiber.mp hz
  obtain ⟨ht, ha, hb⟩ := C.mem_rawPairs.mp h
  exact ⟨ht, (Finset.mem_Ico.mp ha.1).2, fun m _ =>
    ⟨P.supports_none ha m, P.supports_key hb (hR s rfl) m⟩⟩

theorem CountsHyp.weight_le (P : CountsHyp C G) {i j : ℕ} (n : ℕ) (s t : Key)
    (hlo : C.lo i ≤ C.lo j) :
    (C.fiber i j n (some s) (some t)).card ≤ weightLoss G (C.lo i) (i+1) := by
  apply WindowCounts.both_keys_card P.block (C.rawDigit s) (C.rawDigit t) hlo
  intro z hz
  obtain ⟨h, hL, hR⟩ := C.mem_fiber.mp hz
  obtain ⟨ht, ha, hb⟩ := C.mem_rawPairs.mp h
  exact ⟨ht, (Finset.mem_Ico.mp ha.1).2, fun m _ =>
    ⟨P.supports_key ha (hL s rfl) m, P.supports_key hb (hR t rfl) m⟩⟩


/-- Simple edges incident at a left key have no greater cardinality than the
representation fiber at that key. -/
theorem Configuration.left_edge_card_le {i j n : ℕ} (s : Key) :
    ((C.edges i j n).filter (fun e => e.1 = s)).card ≤ (C.fiber i j n (some s) none).card := by
  classical
  rw [Configuration.edges, Finset.filter_image]
  apply Finset.card_image_le.trans
  apply Finset.card_le_card
  intro z hz
  obtain ⟨hz, he⟩ := Finset.mem_filter.mp hz
  exact C.mem_fiber.mpr ⟨hz, fun w hw => by exact he.trans (Option.some.inj hw), by simp⟩

theorem Configuration.right_edge_card_le {i j n : ℕ} (s : Key) :
    ((C.edges i j n).filter (fun e => e.2 = s)).card ≤ (C.fiber i j n none (some s)).card := by
  classical
  rw [Configuration.edges, Finset.filter_image]
  apply Finset.card_image_le.trans
  apply Finset.card_le_card
  intro z hz
  obtain ⟨hz, he⟩ := Finset.mem_filter.mp hz
  exact C.mem_fiber.mpr ⟨hz, by simp, fun w hw => by exact he.trans (Option.some.inj hw)⟩

theorem place_mono {B : ℕ → ℕ} (hb : ∀ j, 0 < B j) : Monotone (place B) := by
  intro i j hij
  exact Finset.prod_le_prod_of_subset_of_one_le' (Finset.range_mono hij) (fun _ _ _ => hb _)

theorem Configuration.cell_eq_of_mem {i j x : ℕ} (hb : ∀ j, 0 < C.B j)
    (h : x ∈ C.cell i) (h' : x ∈ C.cell j) : i = j := by
  obtain ⟨hi,hi'⟩ := Finset.mem_Ico.mp h
  obtain ⟨hj,hj'⟩ := Finset.mem_Ico.mp h'
  rcases lt_trichotomy i j with hlt|he|hgt
  · exact False.elim ((place_mono hb hlt).not_gt (lt_of_le_of_lt hj hi'))
  · exact he
  · exact False.elim ((place_mono hb hgt).not_gt (lt_of_le_of_lt hi hj'))

/-- Ordered arithmetic weight of a key pair, for the sum `n`. -/
noncomputable def Configuration.weight (C : Configuration) (n : ℕ) (e : Key × Key) : ℕ :=
  (C.fiber e.1.stage e.2.stage n (some e.1) (some e.2)).card

/-- The actual integer representation count is exactly the selected *ordered* key-pair weight. -/
theorem Configuration.sumRep_toSet (hb : ∀ j, 0 < C.B j) (W : Finset Key) (n : ℕ) :
    AdditiveCombinatorics.sumRep (C.toSet W) n = ∑ e ∈ W ×ˢ W, C.weight n e := by
  classical
  let F := fun e : Key × Key => C.fiber e.1.stage e.2.stage n (some e.1) (some e.2)
  have HF (e : Key × Key) (z : ℕ × ℕ) : z ∈ F e ↔
      z.1 + z.2 = n ∧ C.accept e.1.stage z.1 ∧ C.accept e.2.stage z.2 ∧
      C.key e.1.stage z.1 = e.1 ∧ C.key e.2.stage z.2 = e.2 := by
    dsimp only [F]; simp [C.mem_fiber, C.mem_rawPairs, and_assoc]
  have hd : ((↑(W ×ˢ W : Finset (Key × Key))) : Set (Key × Key)).PairwiseDisjoint F := by
    intro e _ f _ hne
    apply Finset.disjoint_left.mpr
    intro z he hf
    obtain ⟨_,el,er,hl,hr⟩ := (HF _ _).mp he
    obtain ⟨_,fl,fr,hl',hr'⟩ := (HF _ _).mp hf
    have hL := C.cell_eq_of_mem hb el.1 fl.1
    have hR := C.cell_eq_of_mem hb er.1 fr.1
    rw [hL] at hl; rw [hR] at hr
    exact hne (Prod.ext (hl.symm.trans hl') (hr.symm.trans hr'))
  rw [AdditiveCombinatorics.sumRep_def]
  change _ = ∑ e ∈ W ×ˢ W, (F e).card
  rw [← Finset.card_biUnion hd]
  congr 1
  ext z
  simp only [Finset.mem_filter, Finset.mem_biUnion]
  constructor
  · rintro ⟨hn, ⟨i,hi,hki⟩, ⟨j,hj,hkj⟩⟩
    refine ⟨(C.key i z.1, C.key j z.2), Finset.mem_product.mpr ⟨hki,hkj⟩, (HF _ _).mpr ?_⟩
    exact ⟨by simpa using hn, hi, hj, rfl, rfl⟩
  · rintro ⟨e,he, hmem⟩
    obtain ⟨hn,h1,h2,hk1,hk2⟩ := (HF _ _).mp hmem
    obtain ⟨hm1,hm2⟩ := Finset.mem_product.mp he
    exact ⟨by simpa using hn, ⟨_,h1,hk1 ▸ hm1⟩, ⟨_,h2,hk2 ▸ hm2⟩⟩

end Erdos66.Stream
