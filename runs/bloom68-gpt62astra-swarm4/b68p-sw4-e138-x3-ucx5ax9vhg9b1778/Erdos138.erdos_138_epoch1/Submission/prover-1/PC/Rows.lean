import Submission.PC.Interface
import Submission.PC.Core

/-!
# Deterministic counting on private-curvature rows

Sites are counted with their multiplicities. Ranks are *within one label* in increasing
order; neighboring ranks need not be consecutive sites of the original word.
-/

namespace PC
open Finset

variable {k K : ℕ} {H : Type*} [DecidableEq H]

/-- All visits to labels whose private modulus divides the curvature. -/
def badSites (w : Fin k → H) (q : H → ℕ) (M : ℕ) : Finset (Fin k) :=
  univ.filter fun j => q (w j) ∣ M

/-- All visits to the remaining labels. -/
def goodSites (w : Fin k → H) (q : H → ℕ) (M : ℕ) : Finset (Fin k) :=
  univ.filter fun j => ¬ q (w j) ∣ M

def shortSites (w : Fin k → H) (q : H → ℕ) (M L : ℕ) : Finset (Fin k) :=
  (goodSites w q M).filter fun j => (idxs w (w j)).card < L

def longSites (w : Fin k → H) (q : H → ℕ) (M L : ℕ) : Finset (Fin k) :=
  (goodSites w q M).filter fun j => L ≤ (idxs w (w j)).card

omit [DecidableEq H] in
@[simp] theorem mem_badSites {w : Fin k → H} {q : H → ℕ} {M : ℕ} {j : Fin k} :
    j ∈ badSites w q M ↔ q (w j) ∣ M := by simp [badSites]

omit [DecidableEq H] in
@[simp] theorem mem_goodSites {w : Fin k → H} {q : H → ℕ} {M : ℕ} {j : Fin k} :
    j ∈ goodSites w q M ↔ ¬ q (w j) ∣ M := by simp [goodSites]

@[simp] theorem mem_shortSites {w : Fin k → H} {q : H → ℕ} {M L : ℕ} {j : Fin k} :
    j ∈ shortSites w q M L ↔ ¬ q (w j) ∣ M ∧ (idxs w (w j)).card < L := by simp [shortSites]

@[simp] theorem mem_longSites {w : Fin k → H} {q : H → ℕ} {M L : ℕ} {j : Fin k} :
    j ∈ longSites w q M L ↔ ¬ q (w j) ∣ M ∧ L ≤ (idxs w (w j)).card := by simp [longSites]

/-- The size of one event under a possibly repeated query map. -/
def multiplicity {α β : Type*} [DecidableEq β] (T : Finset α) (f : α → β) (b : β) : ℕ :=
  (T.filter fun j => f j = b).card

/-- Count all the hits of a collection of events by summing over its fibers. -/
theorem sum_multiplicity {α β : Type*} [DecidableEq β] (T : Finset α) (f : α → β)
    (events : Finset β) :
    ∑ b ∈ events, multiplicity T f b = (T.filter fun j => f j ∈ events).card :=
  sum_card_fiberwise_eq_card_filter T events f

/-- A uniform fiber bound on a set applies to any subset of its sites. -/
theorem multiplicity_mono {α β : Type*} [DecidableEq β] {S T : Finset α} (h : S ⊆ T)
    (f : α → β) (b : β) : multiplicity S f b ≤ multiplicity T f b :=
  card_le_card (filter_subset_filter _ h)

/-- A collection of events can account for at most its size times the fiber bound. -/
theorem card_filter_mem_le_of_multiplicity {α β : Type*} [DecidableEq β] (T : Finset α)
    (f : α → β) (events : Finset β) (d : ℕ) (hd : ∀ b ∈ events, multiplicity T f b ≤ d) :
    (T.filter fun j => f j ∈ events).card ≤ events.card * d := calc
  _ = ∑ b ∈ events, multiplicity T f b := (sum_multiplicity ..).symm
  _ ≤ ∑ _b ∈ events, d := sum_le_sum hd
  _ = _ := by simp

/-- In particular there are enough distinct addresses among *any* chosen sites. -/
theorem card_le_image_card_mul_of_multiplicity {α β : Type*} [DecidableEq β] (T : Finset α)
    (f : α → β) (d : ℕ) (hd : ∀ b, multiplicity T f b ≤ d) : T.card ≤ (T.image f).card * d := by
  calc T.card = ∑ b ∈ T.image f, multiplicity T f b := card_eq_sum_card_image f T
       _ ≤ ∑ _b ∈ T.image f, d := sum_le_sum fun b _ => hd b
       _ = _ := by simp

/-- Reindex a filtered fiber by its increasing enumeration (the map underlying `orderIsoOfFin`). -/
theorem card_filter_orderEmb {α : Type*} [LinearOrder α] (S : Finset α) (P : α → Prop)
    [DecidablePred P] : (S.filter P).card =
    (univ.filter fun i : Fin S.card => P (S.orderEmbOfFin rfl i)).card := by
  calc _ = ((univ.map (S.orderEmbOfFin rfl).toEmbedding).filter P).card :=
             congrArg (fun A : Finset α => (A.filter P).card) (S.map_orderEmbOfFin_univ rfl).symm
       _ = _ := by rw [filter_map, card_map]; rfl

/-- Two roots suffice even when the parameter is given by an injective list in the domain. -/
theorem quad_fin_card {F : Type*} [CommRing F] [IsDomain F] [DecidableEq F] {n : ℕ}
    (x : Fin n → F) (hx : Function.Injective x) (a b c y : F) (ha : a ≠ 0) :
    (univ.filter fun i : Fin n => a * x i ^ 2 + b * x i + c = y).card ≤ 2 := by
  let e : Fin n ↪ F := ⟨x, hx⟩
  have h := PrivateCurvature138.quad_card (univ.map e) a b c y ha
  simpa only [filter_map, card_map, Function.comp_apply, e, Function.Embedding.coeFn_mk] using h

/-- The map from bounded occurrence ranks to residues is injective up to the modulus. -/
theorem row_zmod_rank_injective {n p : ℕ} (hn : n ≤ p) :
    Function.Injective (fun i : Fin n => (i.val : ZMod p)) := by
  intro i j h
  have h' := congrArg ZMod.val h
  exact Fin.ext (by simpa only [ZMod.val_natCast_of_lt (i.isLt.trans_le hn),
    ZMod.val_natCast_of_lt (j.isLt.trans_le hn)] using h')

/-- Local multiplicity of a nonconstant-curvature trace, also useful for a single table test. -/
theorem quad_zmod_fin_card {p n : ℕ} (hp : p.Prime) (hn : n ≤ p) (a b c y : ZMod p)
    (ha : a ≠ 0) :
    (univ.filter fun i : Fin n => a * (i.val : ZMod p)^2 + b*i.val + c = y).card ≤ 2 := by
  let _ : Fact p.Prime := ⟨hp⟩
  exact quad_fin_card _ (row_zmod_rank_injective hn) a b c y ha

/-- The row identity also holds after reduction in the residue ring; `p` need not be prime here. -/
theorem IsRow.zmod_coeffs {w : Fin k → H} {v : Fin k → Fin (K+1)} {M : ℕ}
    (row : IsRow w v M) (h : H) (p : ℕ) :
    ∃ b c : ZMod p, ∀ i : Fin (idxs w h).card,
      ((v ((idxs w h).orderEmbOfFin rfl i)).val : ZMod p) =
        (M : ZMod p) * (i.val : ZMod p)^2 + b*i.val + c := by
  obtain ⟨b,c,he⟩ := row h
  refine ⟨b,c,fun i => ?_⟩
  have hz := congrArg (Int.cast : ℤ → ZMod p) (he i)
  push_cast at hz
  exact hz

/-- Exact-reading multiplicity at a fixed label, before or after selecting arbitrary sites. -/
theorem row_exact_card_le_two {w : Fin k → H} {v : Fin k → Fin (K+1)} {M : ℕ}
    (row : IsRow w v M) (hM : 0 < M) (h : H) (y : Fin (K+1)) :
    ((idxs w h).filter (fun j => v j = y)).card ≤ 2 := by
  obtain ⟨b,c,he⟩ := row h
  rw [card_filter_orderEmb]
  calc _ ≤ (univ.filter fun i : Fin (idxs w h).card =>
              (M : ℤ) * (i.val : ℤ)^2 + b*i.val + c = (y.val : ℤ)).card := by
             apply card_le_card
             intro i hi
             exact mem_filter.mpr ⟨mem_univ _, (he i).symm.trans
               (congrArg (fun z : Fin (K+1) => (z.val : ℤ)) (mem_filter.mp hi).2)⟩
       _ ≤ 2 := quad_fin_card (fun i => (i.val : ℤ))
                  (fun _ _ heq => Fin.ext (Int.ofNat_inj.mp heq)) _ _ _ _ (by exact_mod_cast hM.ne')

/-- Integer-pair address multiplicity on *any* subset of sites. -/
theorem row_exact_fiber_le_two {w : Fin k → H} {v : Fin k → Fin (K+1)} {M : ℕ}
    (row : IsRow w v M) (hM : 0 < M) (T : Finset (Fin k)) (a : H × Fin (K+1)) :
    (T.filter fun j => (w j, v j) = a).card ≤ 2 := by
  apply le_trans (card_le_card ?_) (row_exact_card_le_two row hM a.1 a.2)
  intro j hj
  have he := (mem_filter.mp hj).2
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, congrArg Prod.fst he⟩, congrArg Prod.snd he⟩

/-- Modular multiplicity at a fixed good label. No multiplicity assertion at a bad prime. -/
theorem row_mod_card_le_two {w : Fin k → H} {v : Fin k → Fin (K+1)} {M : ℕ}
    (row : IsRow w v M) (h : H) {p : ℕ} (hp : p.Prime) (hk : k ≤ p) (hgood : ¬ p ∣ M)
    (y : ℕ) : ((idxs w h).filter (fun j => (v j).val % p = y)).card ≤ 2 := by
  obtain ⟨b,c,he⟩ := row.zmod_coeffs h p
  have hlen : (idxs w h).card ≤ k := (card_le_univ _).trans_eq (Fintype.card_fin k)
  rw [card_filter_orderEmb]
  calc _ ≤ (univ.filter fun i : Fin (idxs w h).card =>
             (M : ZMod p) * (i.val : ZMod p)^2 + b*i.val + c = (y : ZMod p)).card := by
             apply card_le_card
             intro i hi
             apply mem_filter.mpr ⟨mem_univ _, ?_⟩
             rw [← he]
             have hh := congrArg (Nat.cast : ℕ → ZMod p) (mem_filter.mp hi).2
             simpa only [ZMod.natCast_mod] using hh
       _ ≤ 2 := quad_zmod_fin_card hp (hlen.trans hk) _ _ _ _
                  (fun hz => hgood ((ZMod.natCast_eq_zero_iff _ _).mp hz))

/-- On a chosen subset of the good sites, each `(label, natural residue)` occurs at most twice. -/
theorem row_mod_fiber_le_two {w : Fin k → H} {v : Fin k → Fin (K+1)} {M : ℕ}
    (row : IsRow w v M) (q : H → ℕ) (hp : ∀ h, (q h).Prime) (hk : ∀ h, k < q h)
    (T : Finset (Fin k)) (hT : T ⊆ goodSites w q M) (a : H × ℕ) :
    (T.filter fun j => (w j, (v j).val % q (w j)) = a).card ≤ 2 := by
  by_cases hg : q a.1 ∣ M
  · have hempty : (T.filter fun j => (w j, (v j).val % q (w j)) = a) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro j hj
      obtain ⟨hj,he⟩ := mem_filter.mp hj
      have hlabel : w j = a.1 := congrArg Prod.fst he
      exact (mem_goodSites.mp (hT hj)) (hlabel ▸ hg)
    simp [hempty]
  · apply le_trans (card_le_card ?_) (row_mod_card_le_two row a.1 (hp _) (hk _).le hg a.2)
    intro j hj
    have he := (mem_filter.mp hj).2
    have hlabel : w j = a.1 := congrArg Prod.fst he
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hlabel⟩, hlabel ▸ congrArg Prod.snd he⟩

/-! ## Disjoint blocks of consecutive occurrence ranks -/

/-- Block number and offset embed into the first `(n/L)*L` occurrence ranks.
Injectivity (including across blocks) is part of the definition. -/
def blockRank (n L : ℕ) : Fin (n / L) × Fin L ↪ Fin n :=
  finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb (Nat.div_mul_le_self n L))

@[simp] theorem blockRank_val (n L : ℕ) (b : Fin (n/L)) (r : Fin L) :
    (blockRank n L (b, r)).val = r.val + L * b.val := rfl

/-- Summing the hits on disjoint full blocks gives a lower bound on the hits in the run. -/
theorem hits_of_full_blocks {n L s : ℕ} (P : Fin n → Prop) [DecidablePred P]
    (blocks : ∀ b : Fin (n/L), s ≤ (univ.filter fun r : Fin L => P (blockRank n L (b,r))).card) :
    (n/L)*s ≤ (univ.filter P).card := calc
  _ = ∑ _b : Fin (n/L), s := by simp
  _ ≤ ∑ b : Fin (n/L), (univ.filter fun r : Fin L => P (blockRank n L (b,r))).card :=
    sum_le_sum fun b _ => blocks b
  _ = (univ.filter fun z : Fin (n/L) × Fin L => P (blockRank n L z)).card := by
    simp only [card_filter, Fintype.sum_prod_type]
  _ ≤ _ := card_le_card_of_injOn (blockRank n L)
    (fun _ hz => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz).2⟩) (blockRank n L).injective.injOn

/-- Full blocks in a long run cover at least half its ranks (no rounding hypothesis). -/
theorem long_run_covered {n L : ℕ} (hL : 0 < L) (hn : L ≤ n) : n ≤ 2 * L * (n/L) := by
  have hd : 1 ≤ n / L := Nat.div_pos hn hL
  have hcover : L ≤ L * (n/L) := by simpa only [mul_one] using Nat.mul_le_mul_left L hd
  calc n = L*(n/L) + n%L := (Nat.div_add_mod n L).symm
       _ ≤ L*(n/L) + L*(n/L) := Nat.add_le_add_left ((Nat.mod_lt n hL).le.trans hcover) _
       _ = _ := by ring

theorem hits_of_long_blocks {n L s : ℕ} (hL : 0 < L) (hn : L ≤ n)
    (P : Fin n → Prop) [DecidablePred P]
    (blocks : ∀ b : Fin (n/L), s ≤ (univ.filter fun r : Fin L => P (blockRank n L (b,r))).card) :
    n*s ≤ 2*L*(univ.filter P).card := calc
  _ ≤ 2*L*(n/L)*s := Nat.mul_le_mul_right _ (long_run_covered hL hn)
  _ = 2*L*((n/L)*s) := Nat.mul_assoc ..
  _ ≤ _ := Nat.mul_le_mul_left _ (hits_of_full_blocks P blocks)

/-- The one-table event: every length-`L` quadratic trace of nonzero curvature
visits each shade at least `s` times. Positions (not distinct addresses) are counted. -/
def LocalRich (p L s : ℕ) (V : ZMod p → Bool) : Prop :=
  ∀ a b c : ZMod p, a ≠ 0 → ∀ shade : Bool,
    s ≤ (univ.filter fun r : Fin L => V (a*(r.val : ZMod p)^2 + b*r.val + c) = shade).card

/-- Translate the quadratic separately at the start of each block. The fixed XOR
at this label merely changes the tested shade. -/
theorem LocalRich.quad_hits {p n L s : ℕ} {V : ZMod p → Bool} (rich : LocalRich p L s V)
    (hL : 0 < L) (hn : L ≤ n) (f : Fin n → ZMod p) (a b c : ZMod p) (ha : a ≠ 0)
    (hf : ∀ i, f i = a*(i.val : ZMod p)^2 + b*i.val + c) (u shade : Bool) :
    n*s ≤ 2*L*(univ.filter fun i => (u ^^ V (f i)) = shade).card := by
  apply hits_of_long_blocks hL hn
  intro t
  let d : ZMod p := ((L*t.val : ℕ) : ZMod p)
  have shifted (r : Fin L) : f (blockRank n L (t,r)) =
      a*(r.val : ZMod p)^2 + (2*a*d+b)*r.val + (a*d^2+b*d+c) := by
    rw [hf, blockRank_val, Nat.cast_add]
    dsimp only [d]
    ring
  apply (rich a (2*a*d+b) (a*d^2+b*d+c) ha (u ^^ shade)).trans (card_le_card ?_)
  intro r hr
  apply mem_filter.mpr ⟨mem_univ _, ?_⟩
  rw [shifted, (mem_filter.mp hr).2, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]

/-- The site's pre-repair bit, for a local table indexed directly by the private residue ring. -/
def uvBit (q : H → ℕ) (U : H → Bool) (V : ∀ h, ZMod (q h) → Bool) (h : H) (x : ℕ) : Bool :=
  U h ^^ V h (x : ZMod (q h))

/-- Two-shade packing estimate at one long good label of an actual row. -/
theorem row_long_label_hits {w : Fin k → H} {v : Fin k → Fin (K+1)} {M L s : ℕ}
    (row : IsRow w v M) (q : H → ℕ) (hL : 0 < L) (U : H → Bool) (V : ∀ h, ZMod (q h) → Bool)
    (h : H) (rich : LocalRich (q h) L s (V h)) (hg : ¬ q h ∣ M) (hn : L ≤ (idxs w h).card)
    (shade : Bool) : (idxs w h).card * s ≤
    2*L*((idxs w h).filter fun j => uvBit q U V (w j) (v j).val = shade).card := by
  have e : (idxs w h).filter (fun j => uvBit q U V (w j) (v j).val = shade) =
           (idxs w h).filter (fun j => uvBit q U V h (v j).val = shade) := by
    apply filter_congr
    intro j hj
    rw [show w j = h from (mem_filter.mp hj).2]
  rw [e, card_filter_orderEmb]
  obtain ⟨b,c,he⟩ := row.zmod_coeffs h (q h)
  exact rich.quad_hits hL hn _ M b c (fun hz => hg ((ZMod.natCast_eq_zero_iff _ _).mp hz))
    he (U h) shade

/-- A label touched by `longSites` contributes *all* its occurrences to that set. -/
theorem longSites_fiber {w : Fin k → H} {q : H → ℕ} {M L : ℕ} {h : H}
    (ht : h ∈ (longSites w q M L).image w) :
    (longSites w q M L).filter (fun j => w j = h) = idxs w h ∧ ¬ q h ∣ M ∧ L ≤ (idxs w h).card := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
  obtain ⟨hg,hn⟩ := mem_longSites.mp hj
  refine ⟨?_, hg, hn⟩
  ext i
  constructor
  · intro hi
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩
  · intro hi
    have hiw : w i = w j := (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨mem_longSites.mpr (hiw ▸ And.intro hg hn), hiw⟩

/-- Aggregate a per-label lower bound without assuming a finite ambient type of labels. -/
theorem aggregate_fiber_hits {α β : Type*} [DecidableEq β] (T : Finset α) (w : α → β)
    (P : α → Prop) [DecidablePred P] (s C : ℕ)
    (hf : ∀ b ∈ T.image w, (T.filter fun j => w j = b).card * s ≤
      C * ((T.filter fun j => w j = b).filter P).card) : T.card*s ≤ C*(T.filter P).card := by
  have maps : ((T.filter P) : Set α).MapsTo w (T.image w) :=
    fun j hj => mem_image_of_mem w (mem_filter.mp hj).1
  rw [card_eq_sum_card_image w T, card_eq_sum_card_fiberwise maps, sum_mul, mul_sum]
  apply sum_le_sum
  intro b hb
  rw [filter_comm P (fun j => w j = b)]
  exact hf b hb

/-- Both shades on the entire long-good part, *after any* fixed per-label XOR.
This is the division-free estimate `#hits ≥ #long * s / (2*L)`; there is no
truncation from using natural-number division in its conclusion. Only long good
labels need the local-table condition. -/
theorem longSites_xor_hits {w : Fin k → H} {v : Fin k → Fin (K+1)} {M L s : ℕ}
    (row : IsRow w v M) (q : H → ℕ) (hL : 0 < L) (U : H → Bool) (V : ∀ h, ZMod (q h) → Bool)
    (rich : ∀ h ∈ (longSites w q M L).image w, LocalRich (q h) L s (V h)) (shade : Bool) :
    (longSites w q M L).card * s ≤
      2*L*((longSites w q M L).filter fun j => uvBit q U V (w j) (v j).val = shade).card := by
  apply aggregate_fiber_hits _ w
  intro h ht
  obtain ⟨he,hg,hn⟩ := longSites_fiber ht
  rw [he]
  exact row_long_label_hits row q hL U V h (rich h ht) hg hn shade

/-- Real-valued thresholds incur no rounding loss: an integral count at least `s`
is at least `⌈s⌉₊`. This form can be used directly with a fractional local richness. -/
theorem longSites_xor_hits_real {w : Fin k → H} {v : Fin k → Fin (K+1)} {M L : ℕ} {s : ℝ}
    (row : IsRow w v M) (q : H → ℕ) (hL : 0 < L) (U : H → Bool) (V : ∀ h, ZMod (q h) → Bool)
    (rich : ∀ h ∈ (longSites w q M L).image w, ∀ a b c : ZMod (q h), a ≠ 0 → ∀ shade : Bool,
      s ≤ ((univ.filter fun r : Fin L => V h (a*(r.val : ZMod (q h))^2 + b*r.val+c) = shade).card : ℝ))
    (shade : Bool) : ((longSites w q M L).card : ℝ) * s / (2 * L) ≤
      (((longSites w q M L).filter fun j => uvBit q U V (w j) (v j).val = shade).card : ℝ) := by
  have hr : ∀ h ∈ (longSites w q M L).image w, LocalRich (q h) L ⌈s⌉₊ (V h) :=
    fun h hh a b c ha sh => Nat.ceil_le.mpr (rich h hh a b c ha sh)
  have hh := longSites_xor_hits row q hL U V hr shade
  apply (div_le_iff₀ (by positivity)).mpr
  rw [mul_comm _ (2 * (L : ℝ))]
  apply (mul_le_mul_of_nonneg_left (Nat.le_ceil s) (by positivity)).trans
  exact_mod_cast hh

/-! ## Partition and weighted counts for the other deterministic sampler interfaces -/

/-- The three category sizes sum to the original length, including empty categories. -/
theorem card_bad_short_long (w : Fin k → H) (q : H → ℕ) (M L : ℕ) :
    (badSites w q M).card + (shortSites w q M L).card + (longSites w q M L).card = k := by
  have hi : (shortSites w q M L).card + (longSites w q M L).card = (goodSites w q M).card := by
    simpa only [shortSites, longSites, not_lt] using
      (card_filter_add_card_filter_not (s := goodSites w q M) fun j => (idxs w (w j)).card < L)
  rw [Nat.add_assoc, hi]
  simpa only [badSites, goodSites, card_univ, Fintype.card_fin] using
    (card_filter_add_card_filter_not (s := univ) fun j => q (w j) ∣ M)

theorem large_site_category (w : Fin k → H) (q : H → ℕ) (M L : ℕ) :
    k ≤ 3*(badSites w q M).card ∨ k ≤ 3*(shortSites w q M L).card ∨ k ≤ 3*(longSites w q M L).card := by
  have hc := card_bad_short_long w q M L
  omega

theorem short_union_long (w : Fin k → H) (q : H → ℕ) (M L : ℕ) :
    shortSites w q M L ∪ longSites w q M L = goodSites w q M := by
  simpa only [shortSites, longSites, not_lt] using
    (filter_union_filter_not_eq (fun j => (idxs w (w j)).card < L) (goodSites w q M))

theorem disjoint_short_long (w : Fin k → H) (q : H → ℕ) (M L : ℕ) :
    Disjoint (shortSites w q M L) (longSites w q M L) := by
  simpa only [shortSites, longSites, not_lt] using disjoint_filter_filter_not
    (goodSites w q M) (goodSites w q M) (fun j => (idxs w (w j)).card < L)

omit [DecidableEq H] in
theorem disjoint_bad_good (w : Fin k → H) (q : H → ℕ) (M : ℕ) :
    Disjoint (badSites w q M) (goodSites w q M) :=
  disjoint_filter_filter_not univ univ _

/-- Over a finite label space the weights sum to the number of sites, including zero weights. -/
theorem sum_multiplicity_univ {α β : Type*} [Fintype β] [DecidableEq β] (T : Finset α)
    (f : α → β) : ∑ b, multiplicity T f b = T.card := by
  simpa only [mem_univ, filter_true_of_mem (fun _ _ => trivial)] using sum_multiplicity T f univ

theorem sum_multiplicity_ite {α β : Type*} [Fintype β] [DecidableEq β] (T : Finset α)
    (f : α → β) (P : β → Prop) [DecidablePred P] :
    (∑ b, if P b then multiplicity T f b else 0) = (T.filter fun j => P (f j)).card := by
  simpa only [sum_filter, mem_filter, mem_univ, true_and] using sum_multiplicity T f (univ.filter P)

theorem shortSites_label_weight_lt {w : Fin k → H} {q : H → ℕ} {M L : ℕ} (hL : 0 < L) (h : H) :
    multiplicity (shortSites w q M L) w h < L := by
  by_cases hn : (idxs w h).card < L
  · exact (multiplicity_mono (subset_univ _) w h).trans_lt hn
  · have he : (shortSites w q M L).filter (fun j => w j = h) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro j hj he
      exact hn (he ▸ (mem_shortSites.mp hj).2)
    simpa only [multiplicity, he, card_empty] using hL

/-- The short-good one-bit weights have squared sum at most `L` times their total mass. -/
theorem shortSites_sum_sq [Fintype H] (w : Fin k → H) (q : H → ℕ) (M L : ℕ) (hL : 0 < L) :
    (∑ h, (multiplicity (shortSites w q M L) w h)^2) ≤ L*(shortSites w q M L).card := calc
  _ ≤ ∑ h, L*multiplicity (shortSites w q M L) w h := sum_le_sum fun h _ => by
    rw [pow_two]; exact Nat.mul_le_mul_right _ (shortSites_label_weight_lt hL h).le
  _ = _ := by rw [← mul_sum, sum_multiplicity_univ]

/-- For the dependent table address, equality implies equality of the natural residue address. -/
theorem row_mod_sigma_fiber_le_two {w : Fin k → H} {v : Fin k → Fin (K+1)} {M : ℕ}
    (row : IsRow w v M) (q : H → ℕ) (hp : ∀ h, (q h).Prime) (hk : ∀ h, k < q h)
    (T : Finset (Fin k)) (hT : T ⊆ goodSites w q M) (a : Σ h, ZMod (q h)) :
    (T.filter fun j => (⟨w j, (v j).val⟩ : Σ h, ZMod (q h)) = a).card ≤ 2 := by
  apply le_trans (card_le_card ?_) (row_mod_fiber_le_two row q hp hk T hT (a.1, a.2.val))
  intro j hj
  obtain ⟨hj,he⟩ := mem_filter.mp hj
  apply mem_filter.mpr ⟨hj, ?_⟩
  simpa only [ZMod.val_natCast] using congrArg (fun z : Σ h, ZMod (q h) => (z.1, z.2.val)) he

/-- Choose one representative of every actual address in `T`, retaining at least `#T/d`
sites (stated without division). There is no need to choose representatives outside `T`. -/
theorem exists_representatives_of_multiplicity {α β : Type*} [DecidableEq β] (T : Finset α)
    (f : α → β) (d : ℕ) (hd : ∀ b, multiplicity T f b ≤ d) :
    ∃ S ⊆ T, Set.InjOn f (S : Set α) ∧ S.image f = T.image f ∧ T.card ≤ S.card*d := by
  obtain ⟨S,hST,hinj,him⟩ := exists_subset_injOn_image_eq_of_surjOn (T : Set α) (T.image f)
    (by simpa only [coe_image] using Set.surjOn_image f (T : Set α))
  exact ⟨S,hST,hinj,him, (card_le_image_card_mul_of_multiplicity T f d hd).trans_eq
    (by rw [← him, card_image_of_injOn hinj])⟩

/-- An arbitrary flip mask loses at most its number of marked sites in either shade. -/
theorem shade_hits_le_xor_hits_add_ones {α : Type*} (T : Finset α) (base flip : α → Bool)
    (shade : Bool) : (T.filter fun j => base j = shade).card ≤
    (T.filter fun j => (base j ^^ flip j) = shade).card + (T.filter fun j => flip j = true).card := by
  classical
  apply le_trans (card_le_card ?_) (card_union_le _ _)
  intro j hj
  obtain ⟨hj,he⟩ := mem_filter.mp hj
  cases hf : flip j with
  | false => exact mem_union_left _ (mem_filter.mpr ⟨hj, by simpa only [hf, Bool.xor_false] using he⟩)
  | true => exact mem_union_right _ (mem_filter.mpr ⟨hj, hf⟩)

end PC
