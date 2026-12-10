import Submission.Targets
import Submission.FansBalance

/-!
# Reserving exclusive short fans (§3)

First use `exists_balanced_fans` **once**, on the original edge set. Then apply
`Fans.reserve` (or `Fans.reserve_tier` at the scales of §3) separately on each band.
Every resulting list is a sublist of the *same* exclusive assignment.

The common-target estimate is deterministic. Split each row into `f` disjoint blocks.
Pay `k = t*f` units per chosen head and one unit per block still missed. At a minimum
of this cost, no head hits more than `k` missed blocks. Counting their incidences
bounds the number of repairs, without any bound on the total order of the graph.
-/

namespace EG
open Finset

variable {V : Type*} [DecidableEq V]

/-- A set-cover estimate for *indexed* blocks (different blocks may coincide). -/
private theorem cover_blocks {I : Type*} [Fintype I] (S : Finset V) (B : I → Finset V)
    {w t f : ℕ} (ht : 0 < t) (hf : 0 < f) (hnum : Fintype.card I ≤ w*f)
    (hB : ∀ i, B i ⊆ S ∧ t*(t*f) ≤ (B i).card) :
    ∃ H ⊆ S, H.card * t ≤ w + S.card ∧ ∀ i, ∃ x ∈ B i, x ∈ H := by
  classical
  let k := t*f
  have hk : 0 < k := Nat.mul_pos ht hf
  let miss := fun (H : Finset V) => univ.filter (fun i => Disjoint (B i) H)
  let cost := fun (H : Finset V) => H.card*k + (miss H).card
  have hempty : (∅ : Finset V) ∈ S.powerset := mem_powerset.mpr (empty_subset _)
  obtain ⟨H, hHS, hmin⟩ := S.powerset.exists_min_image cost ⟨∅, hempty⟩
  have hHS' := mem_powerset.mp hHS
  have hcost : H.card*k + (miss H).card ≤ Fintype.card I := by
    simpa [cost, miss] using hmin ∅ hempty
  have hH : H.card*t ≤ w := by
    apply Nat.le_of_mul_le_mul_right _ hf
    rw [Nat.mul_assoc]
    exact (Nat.le_add_right _ _).trans (hcost.trans hnum)
  -- Inserting x would save one unit on each of these blocks and cost at most k.
  have gain (x : V) (hx : x ∈ S) : ((miss H).filter (fun i => x ∈ B i)).card ≤ k := by
    have he : miss (insert x H) = (miss H).filter (fun i => x ∉ B i) := by
      ext i; simp [miss, and_comm]
    have hopt := hmin (insert x H) (mem_powerset.mpr (insert_subset hx hHS'))
    change H.card*k + (miss H).card ≤ (insert x H).card*k + (miss (insert x H)).card at hopt
    rw [he] at hopt
    have hinc := Nat.mul_le_mul_right k (card_insert_le x H)
    rw [Nat.add_mul, Nat.one_mul] at hinc
    have hsplit := (miss H).card_filter_add_card_filter_not (fun i => x ∈ B i)
    omega
  have hmiss : (miss H).card * t ≤ S.card := by
    apply Nat.le_of_mul_le_mul_right _ hk
    rw [Nat.mul_assoc]
    apply card_mul_le_card_mul (fun i x => x ∈ B i)
    · intro i _
      apply (hB i).2.trans (card_le_card ?_)
      exact fun x hx => mem_filter.mpr ⟨(hB i).1 hx, hx⟩
    · exact gain
  choose rep hrep using fun i => card_pos.mp ((Nat.mul_pos ht hk).trans_le (hB i).2)
  let R := (miss H).image rep
  have hRS : R ⊆ S := image_subset_iff.mpr fun i _ => (hB i).1 (hrep i)
  have hcR : R.card ≤ (miss H).card := card_image_le
  refine ⟨H ∪ R, union_subset hHS' hRS, ?_, ?_⟩
  · calc
      _ ≤ (H.card + (miss H).card)*t := Nat.mul_le_mul_right _
        ((card_union_le ..).trans (Nat.add_le_add_left hcR _))
      _ ≤ _ := by rw [Nat.add_mul]; exact Nat.add_le_add hH hmiss
  · intro i
    by_cases h : Disjoint (B i) H
    · exact ⟨rep i, hrep i, mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, h⟩))⟩
    · obtain ⟨x, hx, hxH⟩ := Finset.not_disjoint_iff.mp h
      exact ⟨x, hx, mem_union_left _ hxH⟩

/-- Common multi-hit target on a specified ground set. The sufficient candidate count
is `(t*f)^2`, which is at most `t^4` for `f ≤ t`. No disjointness between rows is needed. -/
theorem exists_common_fan_target_on {R : Type*} (W : Finset R) (S : Finset V)
    (A : R → Finset V) {t f : ℕ} (ht : 0 < t) (hsub : ∀ v ∈ W, A v ⊆ S)
    (hsize : ∀ v ∈ W, (t*f)^2 ≤ (A v).card) :
    ∃ H ⊆ S, H.card * t ≤ W.card + S.card ∧ ∀ v ∈ W, f ≤ (A v ∩ H).card := by
  classical
  rcases Nat.eq_zero_or_pos f with rfl | hf
  · exact ⟨∅, empty_subset _, by simp, by simp⟩
  let len := t*(t*f)
  -- Distinct block numbers in a row get disjoint sets of heads.
  have room (v : ↥W) : Nonempty ((Fin f × Fin len) ↪ ↥(A v)) := by
    apply Function.Embedding.nonempty_iff_card_le.mpr
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
    exact (show f*len = (t*f)^2 by dsimp [len]; ring) ▸ hsize v v.property
  let emb := fun v => (room v).some
  let head := fun (v : ↥W) (p : Fin f × Fin len) => (emb v p : V)
  have hinj (v : ↥W) : Function.Injective (head v) := Subtype.val_injective.comp (emb v).injective
  let B := fun (p : ↥W × Fin f) => univ.image (fun j : Fin len => head p.1 (p.2, j))
  have hB (p : ↥W × Fin f) : B p ⊆ S ∧ len ≤ (B p).card := by
    refine ⟨image_subset_iff.mpr (fun j _ => hsub p.1 p.1.property (emb p.1 (p.2,j)).property), ?_⟩
    have inj : Function.Injective (fun j : Fin len => head p.1 (p.2, j)) :=
      fun _ _ h => congrArg Prod.snd (hinj _ h)
    simp [B, card_image_of_injective _ inj]
  obtain ⟨H, hHS, hc, hit⟩ := cover_blocks S B ht hf (w := W.card) (by simp) hB
  have hit' (p : ↥W × Fin f) : ∃ j : Fin len, head p.1 (p.2, j) ∈ H := by
    obtain ⟨x, hx, hxH⟩ := hit p
    obtain ⟨j, _, rfl⟩ := mem_image.mp hx
    exact ⟨j, hxH⟩
  choose slot hslot using hit'
  refine ⟨H, hHS, hc, ?_⟩
  intro v hv
  let w : ↥W := ⟨v,hv⟩
  calc
    f = (univ : Finset (Fin f)).card := by simp
    _ ≤ (A v ∩ H).card := by
      apply card_le_card_of_injOn (fun i => head w (i, slot (w,i)))
      · exact fun i _ => mem_inter.mpr ⟨(emb w _).property, hslot (w,i)⟩
      · exact fun _ _ _ _ h => congrArg Prod.fst (hinj _ h)

/-- A reservation in one band, made from a fixed global assignment `A`. Keeping the
exact union of the heads means an empty band has an empty target. -/
structure FanReservation (E : Ed V) (A : V → Finset V) (W H : Finset V)
    (B : V → Finset V) (f : ℕ) : Prop where
  fans : Fans E B
  sub : ∀ v, B v ⊆ A v ∩ H
  card : ∀ v ∈ W, (B v).card = f
  off : ∀ v ∉ W, B v = ∅
  heads : H = W.biUnion B

/-- Extract lists of exactly the required size and throw away unneeded targets. -/
theorem Fans.trim_to_target {E : Ed V} {A : V → Finset V} (hA : Fans E A)
    {W K : Finset V} {f : ℕ} (hhit : ∀ v ∈ W, f ≤ (A v ∩ K).card) :
    ∃ H ⊆ K, ∃ B, FanReservation E A W H B f := by
  classical
  choose g hsub hc using fun v : ↥W => exists_subset_card_eq (hhit v v.property)
  let B := fun v => if hv : v ∈ W then g ⟨v,hv⟩ else ∅
  have sub (v : V) : B v ⊆ A v ∩ K := by
    by_cases hv : v ∈ W
    · simpa only [B, dif_pos hv] using hsub ⟨v,hv⟩
    · simp [B,hv]
  have off (v : V) (hv : v ∉ W) : B v = ∅ := dif_neg hv
  refine ⟨W.biUnion B, biUnion_subset_iff_forall_subset.mpr (fun v _ => (sub v).trans inter_subset_right), B,
    hA.mono (fun v => (sub v).trans inter_subset_left), ?_, ?_, off, rfl⟩
  · intro v
    by_cases hv : v ∈ W
    · exact subset_inter ((sub v).trans inter_subset_left) (subset_biUnion_of_mem _ hv)
    · simp [off v hv]
  · intro v hv
    simpa only [B, dif_pos hv] using hc ⟨v,hv⟩

/-- Relative reservation; the bound uses the candidate ground set `S`, not the number
of vertices of the type. In particular `W` need not be disjoint from `S`. -/
theorem Fans.reserve_on {E : Ed V} {A : V → Finset V} (hA : Fans E A)
    (W S : Finset V) {t f : ℕ} (ht : 0 < t) (hsub : ∀ v ∈ W, A v ⊆ S)
    (hsize : ∀ v ∈ W, (t*f)^2 ≤ (A v).card) :
    ∃ H ⊆ S, H.card * t ≤ W.card + S.card ∧ ∃ B, FanReservation E A W H B f := by
  obtain ⟨K, hKS, hK, hit⟩ := exists_common_fan_target_on W S A ht hsub hsize
  obtain ⟨H, hHK, B, hB⟩ := hA.trim_to_target hit
  exact ⟨H, hHK.trans hKS, (Nat.mul_le_mul_right _ (card_le_card hHK)).trans hK, B, hB⟩

variable [Fintype V]

/-- The quartic candidate-count version, with an absolute factor 2 and no lower
cutoff on `t` or on the number of rows. -/
theorem exists_small_fan_target (W : Finset V) (A : V → Finset V) {t f : ℕ} (hf : f ≤ t)
    (hsize : ∀ v ∈ W, t^4 ≤ (A v).card) :
    ∃ H : Finset V, H.card * t ≤ 2 * Fintype.card V ∧ ∀ v ∈ W, f ≤ (A v ∩ H).card := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · exact ⟨∅, by simp, fun v _ => by simpa using hf⟩
  have hs (v : V) (hv : v ∈ W) : (t*f)^2 ≤ (A v).card := calc
    _ ≤ (t*t)^2 := Nat.pow_le_pow_left (Nat.mul_le_mul_left t hf) _
    _ = t^4 := by ring
    _ ≤ _ := hsize v hv
  obtain ⟨H, _, hc, hit⟩ := exists_common_fan_target_on W univ A ht (fun _ _ => subset_univ _) hs
  exact ⟨H, hc.trans (by rw [card_univ, two_mul]; exact Nat.add_le_add_right W.card_le_univ _), hit⟩

/-- Reserve exactly `f` exclusive edges at each tail of `W` from `t^4` outgoing
choices. Calls on different bands can all use the very same `A`. -/
theorem Fans.reserve {E : Ed V} {A : V → Finset V} (hA : Fans E A) (W : Finset V)
    {t f : ℕ} (hf : f ≤ t) (hsize : ∀ v ∈ W, t^4 ≤ (A v).card) :
    ∃ H B, H.card * t ≤ 2 * Fintype.card V ∧ FanReservation E A W H B f := by
  obtain ⟨K, hK, hit⟩ := exists_small_fan_target W A hf hsize
  obtain ⟨H, hHK, B, hB⟩ := hA.trim_to_target hit
  exact ⟨H, B, (Nat.mul_le_mul_right _ (card_le_card hHK)).trans hK, hB⟩

/-- The parameters in §3: write `x = y^32`. Degrees at least `x` give `8*y`
spokes with target size times `y^8` (the fourth root of `x`) at most `2*n`.
Only the original degrees, not degrees in a progressively thinned graph, are used. -/
theorem Fans.reserve_tier {E : Ed V} {A : V → Finset V} (hA : Fans E A) (W : Finset V)
    {y : ℕ} (hy : 2 ≤ y) (hd : ∀ v ∈ W, y^32 ≤ (nbr E v).card)
    (hbal : ∀ v ∈ W, (nbr E v).card / 2 ≤ (A v).card) :
    ∃ H B, H.card * y^8 ≤ 2 * Fintype.card V ∧ FanReservation E A W H B (8*y) := by
  have hcoeff : 128 ≤ y^14 := (by decide : 128 ≤ (2:ℕ)^14).trans (Nat.pow_le_pow_left hy _)
  have hs (v : V) (hv : v ∈ W) : (y^8 * (8*y))^2 ≤ (A v).card := by
    apply le_trans _ (hbal v hv)
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    calc
      _ = y^18 * 128 := by ring
      _ ≤ y^18 * y^14 := Nat.mul_le_mul_left _ hcoeff
      _ = y^32 := by ring
      _ ≤ _ := hd v hv
  obtain ⟨H, _, hc, B, hB⟩ := hA.reserve_on W univ (pow_pos (by omega : 0 < y) 8)
    (fun _ _ => subset_univ _) hs
  exact ⟨H, B, hc.trans (by rw [card_univ, two_mul]; exact Nat.add_le_add_right W.card_le_univ _), hB⟩

/-- Simultaneous §3 reservations. The bands are disjoint, but the target sets need
not be, and targets may themselves be tails. The conclusion has one global `Fans`
certificate; low vertices have empty lists. No finiteness assumption on the *index*
type is needed. -/
theorem exists_tier_fans {ι : Type*} (E : Ed V) (hs : Simple E) (W : ι → Finset V) (y : ι → ℕ)
    (hW : Pairwise fun i j => Disjoint (W i) (W j)) (hy : ∀ i, 2 ≤ y i)
    (hd : ∀ i v, v ∈ W i → (y i)^32 ≤ (nbr E v).card) :
    ∃ (H : ι → Finset V) (B : V → Finset V), Fans E B ∧
      (∀ v, (∀ i, v ∉ W i) → B v = ∅) ∧
      ∀ i, (H i).card * (y i)^8 ≤ 2 * Fintype.card V ∧ H i = (W i).biUnion B ∧
        ∀ v ∈ W i, B v ⊆ H i ∧ (B v).card = 8*y i := by
  classical
  obtain ⟨A, hA, _, hbal⟩ := exists_balanced_fans E hs
  choose H g hc hg using fun i => hA.reserve_tier (W i) (hy i) (hd i) (fun v _ => (hbal v).ge)
  let B := fun v => if h : ∃ i, v ∈ W i then g h.choose v else ∅
  have agree (i : ι) (v : V) (hv : v ∈ W i) : B v = g i v := by
    have h : ∃ j, v ∈ W j := ⟨i, hv⟩
    have he : h.choose = i := by
      by_contra hne
      exact disjoint_left.mp (hW hne) h.choose_spec hv
    simp only [B, dif_pos h, he]
  have off (v : V) (hv : ∀ i, v ∉ W i) : B v = ∅ :=
    dif_neg (fun ⟨i,hi⟩ => hv i hi)
  have sub (v : V) : B v ⊆ A v := by
    by_cases h : ∃ i, v ∈ W i
    · obtain ⟨i, hi⟩ := h
      rw [agree i v hi]; exact ((hg i).sub v).trans inter_subset_left
    · rw [off v (fun i hi => h ⟨i,hi⟩)]; exact empty_subset _
  refine ⟨H, B, hA.mono sub, off, fun i => ⟨hc i, ?_, ?_⟩⟩
  · exact (hg i).heads.trans (biUnion_congr rfl (fun v hv => (agree i v hv).symm))
  · intro v hv
    rw [agree i v hv]
    exact ⟨((hg i).sub v).trans inter_subset_right, (hg i).card v hv⟩

end EG
