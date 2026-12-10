import FormalConjecturesUtil

/-! # Fixed guard fibers in a cyclic physical digit

The low-to-high radices are `p,s,p,s`.  We subtract the two guard offsets
in `ZMod Q`; the sum of the remaining two words has *no carry* in radix `r`
and no wrap at `Q = r²`.  Consequently a cyclic digit row with both guard
pairs fixed embeds into **one** plane-sum fiber, not a union over carries.
-/

namespace Erdos66.PhysFixed

open Finset

def r (p s : ℕ) : ℕ := p * s

def Q (p s : ℕ) : ℕ := (r p s)^2

def xy (p s a : ℕ) : ZMod p × ZMod p := (a, (a / r p s : ℕ))

def guard (p s a : ℕ) : ℕ × ℕ := (a / p % s, a / (r p s * p) % s)

/-- The same payload in the coordinate convention of `Roll.Tile.payload`. -/
def payload (p s : ℕ) (hp : 0 < p) (a : ℕ) : Fin p × Fin p :=
  (⟨a % p, Nat.mod_lt _ hp⟩, ⟨a / r p s % p, Nat.mod_lt _ hp⟩)

def offset (p s : ℕ) (g : ℕ × ℕ) : ℕ := p*g.1 + r p s*p*g.2

theorem r_pos {p s : ℕ} (hp : 0 < p) (hs : 2 ≤ s) : 0 < r p s :=
  Nat.mul_pos hp (by omega)

theorem Q_pos {p s : ℕ} (hp : 0 < p) (hs : 2 ≤ s) : 0 < Q p s :=
  pow_pos (r_pos hp hs) _

private theorem decode {p s a : ℕ} (hp : 0 < p) (hs : 2 ≤ s) (ha : a < Q p s) :
    a % p + r p s * (a / r p s % p) + offset p s (guard p s a) = a := by
  have hg : a / (r p s * p) < s :=
    (Nat.div_lt_iff_lt_mul (Nat.mul_pos (r_pos hp hs) hp)).mpr
      (by simpa only [Q, r, pow_two, Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm] using ha)
  have h₁ : (a/p)%s + s*(a/r p s) = a/p := by
    simpa only [r, Nat.div_div_eq_div_mul] using Nat.mod_add_div (a/p) s
  have h₂ : (a/r p s)%p + p*(a/(r p s*p)) = a/r p s := by
    simpa only [Nat.div_div_eq_div_mul] using Nat.mod_add_div (a/r p s) p
  calc
    _ = a%p + p*((a/p)%s + s*((a/r p s)%p + p*(a/(r p s*p)))) := by
      simp only [offset, guard, Nat.mod_eq_of_lt hg]; unfold r; ring
    _ = a := by rw [h₂, h₁, Nat.mod_add_div]

/-- Reading both coordinates and both guards recovers the original digit. -/
theorem reconstruct {p s a : ℕ} (hp : 0 < p) (hs : 2 ≤ s) (ha : a < Q p s) :
    (xy p s a).1.val + r p s * (xy p s a).2.val + offset p s (guard p s a) = a := by
  simpa only [xy, ZMod.val_natCast] using decode hp hs ha

theorem eq_of_xy_guard_eq {p s a b : ℕ} (hp : 0 < p) (hs : 2 ≤ s)
    (ha : a < Q p s) (hb : b < Q p s) (hxy : xy p s a = xy p s b)
    (hg : guard p s a = guard p s b) : a = b := by
  simpa only [hxy, hg, reconstruct hp hs hb] using (reconstruct hp hs ha).symm

/-- Representative of the unique complementary residue (works for signed targets
by taking their integer cast as `n`). -/
def partner (q : ℕ) (n : ZMod q) (a : ℕ) : ℕ := (n - (a : ZMod q)).val

theorem partner_lt {q : ℕ} (hq : 0 < q) (n : ZMod q) (a : ℕ) : partner q n a < q := by
  let : NeZero q := ⟨hq.ne'⟩
  exact ZMod.val_lt _

theorem add_partner {q : ℕ} (hq : 0 < q) (n : ZMod q) (a : ℕ) :
    ((a + partner q n a : ℕ) : ZMod q) = n := by
  let : NeZero q := ⟨hq.ne'⟩
  rw [Nat.cast_add, partner, ZMod.natCast_zmod_val]; abel

theorem eq_partner_of_add {q a b : ℕ} {n : ZMod q} (hb : b < q)
    (h : ((a + b : ℕ) : ZMod q) = n) : b = partner q n a := by
  rw [← h, Nat.cast_add, partner, add_sub_cancel_left, ZMod.val_natCast_of_lt hb]

/-- Exact conversion to the signed remainder convention in local digit-row APIs. -/
theorem partner_intCast {q : ℕ} (hq : 0 < q) (n : ℤ) (a : ℕ) :
    partner q (n : ZMod q) a = ((n-a) % (q : ℤ)).toNat := by
  let : NeZero q := ⟨hq.ne'⟩
  simpa only [partner, Int.cast_sub, Int.cast_natCast, Int.toNat_natCast] using
    congrArg Int.toNat (ZMod.val_intCast (n := q) (n - (a : ℤ)))

/-- Subtract both guard offsets from the physical cyclic target, then read the
plane coordinates.  This is defined even if there are no pairs at the target. -/
def residual (p s : ℕ) (n : ZMod (Q p s)) (g h : ℕ × ℕ) : ℕ :=
  partner (Q p s) n (offset p s g + offset p s h)

private theorem two_lows_lt {p s : ℕ} (hp : 0 < p) (hs : 2 ≤ s) (a b : ℕ) :
    a % p + b % p < r p s := by
  have := Nat.mod_lt a hp
  have := Nat.mod_lt b hp
  have h := Nat.mul_le_mul_left p hs
  dsimp [r]; omega

/-- Even the *ordinary integer* sums of each of the two payload coordinates
fit in radix `r`.  Their mixed-radix value is the residual modulo `Q`. -/
theorem residual_eq {p s a b : ℕ} (hp : 0 < p) (hs : 2 ≤ s)
    (ha : a < Q p s) (hb : b < Q p s) {n : ZMod (Q p s)}
    (hab : ((a+b : ℕ) : ZMod (Q p s)) = n) :
    residual p s n (guard p s a) (guard p s b) =
      (a%p+b%p) + r p s*((a/r p s)%p + (b/r p s)%p) := by
  let X := a%p+b%p
  let Y := (a/r p s)%p + (b/r p s)%p
  let G := offset p s (guard p s a) + offset p s (guard p s b)
  have hx : X < r p s := two_lows_lt hp hs _ _
  have hy : Y < r p s := two_lows_lt hp hs _ _
  have ht := Nat.mul_le_mul_left (r p s) (Nat.succ_le_of_lt hy)
  rw [Nat.mul_succ] at ht
  have hq : X + r p s * Y < Q p s := by unfold Q; rw [pow_two]; omega
  have he : G + (X + r p s*Y) = a+b := calc
    _ = (a%p + r p s*((a/r p s)%p) + offset p s (guard p s a)) +
        (b%p + r p s*((b/r p s)%p) + offset p s (guard p s b)) := by dsimp [G,X,Y]; ring
    _ = _ := by rw [decode hp hs ha, decode hp hs hb]
  exact (eq_partner_of_add hq (by rw [he]; exact hab)).symm

/-- There is just one plane target for given `n` and the two guard pairs. -/
theorem xy_add_eq {p s a b : ℕ} (hp : 0 < p) (hs : 2 ≤ s)
    (ha : a < Q p s) (hb : b < Q p s) {n : ZMod (Q p s)}
    (hab : ((a+b : ℕ) : ZMod (Q p s)) = n) :
    xy p s a + xy p s b = xy p s (residual p s n (guard p s a) (guard p s b)) := by
  rw [residual_eq hp hs ha hb hab]
  apply Prod.ext
  · simp [xy, r, ZMod.natCast_mod]
  · simp [xy, Nat.add_mul_div_left _ _ (r_pos hp hs),
      Nat.div_eq_of_lt (two_lows_lt hp hs a b), ZMod.natCast_mod]

/-- `Nat.ModEq` interface, without choosing a target representative. -/
theorem xy_add_eq_of_modEq {p s a b c d : ℕ} (hp : 0 < p) (hs : 2 ≤ s)
    (ha : a < Q p s) (hb : b < Q p s) (hc : c < Q p s) (hd : d < Q p s)
    (h₁ : guard p s a = guard p s c) (h₂ : guard p s b = guard p s d)
    (h : a+b ≡ c+d [MOD Q p s]) : xy p s a + xy p s b = xy p s c + xy p s d := by
  rw [xy_add_eq hp hs ha hb ((ZMod.natCast_eq_natCast_iff ..).mpr h),
    h₁, h₂, ← xy_add_eq hp hs hc hd rfl]

/-- Componentwise plane pair count, with exactly the `Tile.pairs` convention. -/
def pairs {F : Type*} [Sub F] [DecidableEq F] (A B : Finset F) (z : F) : ℕ :=
  (A.filter fun x => z - x ∈ B).card

noncomputable section

open scoped Classical in
/-- A cyclic row counts ordered pairs by their first digit; the second digit
is uniquely `partner q n a`.  The predicate can impose arbitrary extra cuts. -/
def cyclicRow (q : ℕ) (n : ZMod q) (P : ℕ → ℕ → Prop) : Finset ℕ :=
  (range q).filter (fun a => P a (partner q n a))

@[simp] theorem mem_cyclicRow {q a : ℕ} {n : ZMod q} {P : ℕ → ℕ → Prop} :
    a ∈ cyclicRow q n P ↔ a < q ∧ P a (partner q n a) := by simp [cyclicRow]

open scoped Classical in
theorem cyclicRow_intCast {q : ℕ} (hq : 0 < q) (z : ℤ) (P : ℕ → ℕ → Prop) :
    cyclicRow q (z : ZMod q) P = (range q).filter (fun a => P a (((z-a) % (q : ℤ)).toNat)) := by
  ext a; simp [partner_intCast hq]

/-- Swapping the two roles preserves the count, even for asymmetric relations. -/
theorem cyclicRow_swap {q : ℕ} (hq : 0 < q) (n : ZMod q) (P : ℕ → ℕ → Prop) :
    (cyclicRow q n P).card = (cyclicRow q n (fun a b => P b a)).card := by
  have inv {a : ℕ} (ha : a < q) : partner q n (partner q n a) = a :=
    (eq_partner_of_add ha (by rw [add_comm]; exact add_partner hq n a)).symm
  apply card_bij (fun a _ => partner q n a)
  · intro a ha
    obtain ⟨hlt, h⟩ := mem_cyclicRow.mp ha
    exact mem_cyclicRow.mpr ⟨partner_lt hq n a, by simpa only [inv hlt] using h⟩
  · intro a ha b hb h
    simpa only [inv (mem_cyclicRow.mp ha).1, inv (mem_cyclicRow.mp hb).1]
      using congrArg (partner q n) h
  · intro b hb
    obtain ⟨hlt,h⟩ := mem_cyclicRow.mp hb
    refine ⟨partner q n b, mem_cyclicRow.mpr ⟨partner_lt hq n b, ?_⟩, inv hlt⟩
    simpa only [inv hlt] using h

/-- Adapter for pair-based tables, including those with both carries specified.
A subset of admissible pairs needs no separate multiplicity estimate. -/
theorem card_pairs_le_cyclicRow {q : ℕ} {n : ZMod q} {P : ℕ → ℕ → Prop}
    (T : Finset (Fin q × Fin q))
    (hT : ∀ ab ∈ T, (((ab.1.val + ab.2.val : ℕ) : ZMod q) = n) ∧ P ab.1 ab.2) :
    T.card ≤ (cyclicRow q n P).card := by
  apply card_le_card_of_injOn (fun ab => ab.1.val)
  · intro ab hab
    obtain ⟨he,hd⟩ := hT ab hab
    exact mem_cyclicRow.mpr ⟨ab.1.isLt, (eq_partner_of_add ab.2.isLt he) ▸ hd⟩
  · intro ab hab cd hcd h
    have h' := eq_partner_of_add ab.2.isLt (hT ab hab).1
    have h'' := eq_partner_of_add cd.2.isLt (hT cd hcd).1
    exact Prod.ext (Fin.ext h) (Fin.ext (h'.trans ((congrArg (partner q n) h).trans h''.symm)))

/-- The row restricted to the two guard pairs `u,v`. -/
def fixedRow (p s : ℕ) (n : ZMod (Q p s)) (u v : ℕ × ℕ) (D : ℕ → ℕ → Prop) : Finset ℕ :=
  cyclicRow (Q p s) n fun a b => guard p s a = u ∧ guard p s b = v ∧ D a b

open scoped Classical in
/-- Row of an arbitrary joint relation on the plane, with no rectangle assumption. -/
def planeFiber {F : Type*} [Sub F] [Fintype F] (E : F → F → Prop) (z : F) : Finset F :=
  univ.filter fun x => E x (z-x)

private theorem planeFiber_sets {F : Type*} [Sub F] [Fintype F] [DecidableEq F]
    (A B : Finset F) (z : F) :
    (planeFiber (fun a b => a ∈ A ∧ b ∈ B) z).card = pairs A B z := by
  unfold pairs; congr 1; ext; simp [planeFiber]

/-- Sharp fiber comparison: the physical row injects into a *specific* joint
plane row. No worst-case-over-target bound or division by a guard count here. -/
theorem fixed_xy_le_plane {p s : ℕ} [NeZero p] (hs : 2 ≤ s) (n : ZMod (Q p s))
    (u v : ℕ × ℕ) (E : (ZMod p × ZMod p) → (ZMod p × ZMod p) → Prop) :
    (fixedRow p s n u v (fun a b => E (xy p s a) (xy p s b))).card ≤
      (planeFiber E (xy p s (residual p s n u v))).card := by
  classical
  have hp := NeZero.pos p
  apply card_le_card_of_injOn (xy p s)
  · intro a ha
    obtain ⟨hlt,h₁,h₂,hE⟩ := mem_cyclicRow.mp ha
    have h := xy_add_eq hp hs hlt (partner_lt (Q_pos hp hs) n a) (add_partner (Q_pos hp hs) n a)
    rw [h₁,h₂] at h
    have h' := eq_sub_of_add_eq' h
    exact mem_filter.mpr ⟨mem_univ _, h' ▸ hE⟩
  · intro a ha b hb hab
    obtain ⟨ha',hg,-⟩ := mem_cyclicRow.mp ha
    obtain ⟨hb',hg',-⟩ := mem_cyclicRow.mp hb
    exact eq_of_xy_guard_eq hp hs ha' hb' hab (hg.trans hg'.symm)

/-- A single bound on the plane rows suffices for *all* cyclic targets and
fixed guard settings, also for non-rectangular joint relations. -/
theorem fixed_xy_le {p s M : ℕ} [NeZero p] (hs : 2 ≤ s)
    (E : (ZMod p × ZMod p) → (ZMod p × ZMod p) → Prop) (h : ∀ z, (planeFiber E z).card ≤ M)
    (n : ZMod (Q p s)) (u v : ℕ × ℕ) :
    (fixedRow p s n u v (fun a b => E (xy p s a) (xy p s b))).card ≤ M :=
  (fixed_xy_le_plane hs n u v E).trans (h _)

/-- Version whose `payload` is definitionally the payload in master TileData. -/
theorem fixed_payload_le_plane {p s : ℕ} (hp : 0 < p) (hs : 2 ≤ s) (n : ZMod (Q p s))
    (u v : ℕ × ℕ) (E : (Fin p × Fin p) → (Fin p × Fin p) → Prop) :
    (fixedRow p s n u v (fun a b => E (payload p s hp a) (payload p s hp b))).card ≤
      (planeFiber E (payload p s hp (residual p s n u v))).card := by
  cases p with
  | zero => omega
  | succ p => exact fixed_xy_le_plane hs n u v E

/-- Plane caps for affine complements in arbitrary raw/refined subsets specialize
without loss to the fixed-guard cyclic digit row, uniformly in its target. -/
theorem fixed_sets_le {p s M : ℕ} (hp : 0 < p) (hs : 2 ≤ s) (n : ZMod (Q p s))
    (u v : ℕ × ℕ) (A B : Finset (Fin p × Fin p)) (h : ∀ z, pairs A B z ≤ M) :
    (fixedRow p s n u v (fun a b => payload p s hp a ∈ A ∧ payload p s hp b ∈ B)).card ≤ M := by
  refine (fixed_payload_le_plane hp hs n u v (fun a b => a ∈ A ∧ b ∈ B)).trans ?_
  rw [planeFiber_sets]; exact h _

/-- The same set-cap transfer with `ZMod` plane sets. -/
theorem fixed_zmod_sets_le {p s M : ℕ} (hp : 0 < p) (hs : 2 ≤ s) (n : ZMod (Q p s))
    (u v : ℕ × ℕ) (A B : Finset (ZMod p × ZMod p)) (h : ∀ z, pairs A B z ≤ M) :
    (fixedRow p s n u v (fun a b => xy p s a ∈ A ∧ xy p s b ∈ B)).card ≤ M := by
  let : NeZero p := ⟨hp.ne'⟩
  refine (fixed_xy_le_plane hs n u v (fun a b => a ∈ A ∧ b ∈ B)).trans ?_
  rw [planeFiber_sets]; exact h _

/-- Fixed/fixed comparison in the other direction, with the *relation* flipped
as well as the two guard settings. -/
theorem fixedRow_swap {p s : ℕ} (hp : 0 < p) (hs : 2 ≤ s) (n : ZMod (Q p s))
    (u v : ℕ × ℕ) (D : ℕ → ℕ → Prop) :
    (fixedRow p s n u v D).card = (fixedRow p s n v u (fun a b => D b a)).card := by
  calc
    _ = (cyclicRow (Q p s) n fun a b => guard p s b = u ∧ guard p s a = v ∧ D b a).card :=
      cyclicRow_swap (Q_pos hp hs) n _
    _ = _ := by congr 1; ext; simp [fixedRow, and_left_comm]

/-- Summing over the second guard pair costs only `s²`. Each individual
fiber can be bounded separately, with no relation assumed between fibers. -/
theorem fixed_vs_full_le {p s B : ℕ} (hs : 2 ≤ s) (n : ZMod (Q p s)) (u : ℕ × ℕ)
    (D : ℕ → ℕ → Prop)
    (h : ∀ v ∈ range s ×ˢ range s, (fixedRow p s n u v D).card ≤ B) :
    (cyclicRow (Q p s) n fun a b => guard p s a = u ∧ D a b).card ≤ s^2*B := by
  let f (a : ℕ) := guard p s (partner (Q p s) n a)
  have hf (a : ℕ) : f a ∈ range s ×ˢ range s := by
    exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by omega)),
      mem_range.mpr (Nat.mod_lt _ (by omega))⟩
  calc
    _ ≤ B*(range s ×ˢ range s).card := by
      apply card_le_mul_card_image_of_maps_to (f := f) (fun a _ => hf a) B
      intro v hv
      apply le_trans (card_le_card ?_) (h v hv)
      intro a ha
      obtain ⟨ha', he⟩ := mem_filter.mp ha
      obtain ⟨hlt,h₁,hD⟩ := mem_cyclicRow.mp ha'
      exact mem_cyclicRow.mpr ⟨hlt,h₁,he,hD⟩
    _ = _ := by simp [pow_two, mul_comm]

/-- The same summation with the fixed guard on the right. -/
theorem full_vs_fixed_le {p s B : ℕ} (hp : 0 < p) (hs : 2 ≤ s) (n : ZMod (Q p s))
    (v : ℕ × ℕ) (D : ℕ → ℕ → Prop)
    (h : ∀ u ∈ range s ×ˢ range s, (fixedRow p s n u v D).card ≤ B) :
    (cyclicRow (Q p s) n fun a b => guard p s b = v ∧ D a b).card ≤ s^2*B := by
  rw [cyclicRow_swap (Q_pos hp hs)]
  apply fixed_vs_full_le hs n v (fun a b => D b a)
  intro u hu; rw [← fixedRow_swap hp hs n u v D]; exact h u hu

/-- Sum independent upper bounds for the raw components of a full side. Only
coverage is needed: the sets needn't be disjoint, and the bounds can vary. -/
theorem pairs_le_sum_of_cover {F ι : Type*} [Sub F] [DecidableEq F]
    (A B : Finset F) (I : Finset ι) (R : ι → Finset F) (cap : ι → ℕ)
    (cover : ∀ b ∈ B, ∃ i ∈ I, b ∈ R i) (z : F)
    (h : ∀ i ∈ I, pairs A (R i) z ≤ cap i) : pairs A B z ≤ ∑ i ∈ I, cap i := by
  calc
    _ ≤ (I.biUnion fun i => A.filter fun a => z-a ∈ R i).card := by
      apply card_le_card; intro a ha
      obtain ⟨ha,hb⟩ := mem_filter.mp ha
      obtain ⟨i,hi,hr⟩ := cover _ hb
      exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨ha,hr⟩⟩
    _ ≤ _ := card_biUnion_le
    _ ≤ _ := sum_le_sum h

/-- A fixed physical guard pair on the left, and all guards and an entire
union of raw supports on the right. The bound is `s²` times the *sum of the
per-raw-pair plane caps*, not a sum over refined tags. -/
theorem far_fixed_full {p s : ℕ} {ι : Type*} (hp : 0 < p) (hs : 2 ≤ s)
    (n : ZMod (Q p s)) (u : ℕ × ℕ) (A B : Finset (Fin p × Fin p))
    (I : Finset ι) (R : ι → Finset (Fin p × Fin p)) (cap : ι → ℕ)
    (cover : ∀ b ∈ B, ∃ i ∈ I, b ∈ R i) (h : ∀ i ∈ I, ∀ z, pairs A (R i) z ≤ cap i) :
    (cyclicRow (Q p s) n fun a b => guard p s a = u ∧
      payload p s hp a ∈ A ∧ payload p s hp b ∈ B).card ≤ s^2*(∑ i ∈ I, cap i) :=
  fixed_vs_full_le hs n u _ fun v _ => fixed_sets_le hp hs n u v A B
    fun z => pairs_le_sum_of_cover A B I R cap cover z fun i hi => h i hi z

/-- Generic version of `Tile.wholeTag` (first the refined tag, then X and Y guard).
This definition deliberately unfolds to the formula used by the rolling chart. -/
def wholeLabel (p s : ℕ) (hp : 0 < p) (tag : Fin p × Fin p → Option ℕ) (d : ℕ) : Option ℕ :=
  (tag (payload p s hp d)).map (fun l => (l*s + (guard p s d).1)*s + (guard p s d).2)

private theorem peel {s v : ℕ} (hv : v < s) (l : ℕ) :
    (l*s+v)/s = l ∧ (l*s+v)%s = v := by
  rw [add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hv, zero_add,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv]; exact ⟨rfl,rfl⟩

/-- No choice of payload tag or guards remains after fixing a whole label. -/
theorem of_wholeLabel_eq {p s d L : ℕ} (hp : 0 < p) (hs : 2 ≤ s)
    {tag : Fin p × Fin p → Option ℕ} (hd : wholeLabel p s hp tag d = some L) :
    tag (payload p s hp d) = some (L/s/s) ∧ guard p s d = (L/s%s,L%s) := by
  obtain ⟨l,htag,rfl⟩ := Option.map_eq_some_iff.mp hd
  have hx : (guard p s d).1 < s := Nat.mod_lt _ (by omega)
  have hy : (guard p s d).2 < s := Nat.mod_lt _ (by omega)
  rw [(peel hy _).1,(peel hx _).1,(peel hx _).2,(peel hy _).2]
  exact ⟨htag,rfl⟩

/-- Any containing plane classes can be used: e.g. raw shadows for the cap 2,
refined supports for cap 1, the empty class for cap 0. -/
theorem wholeLabel_le_sets {p s M : ℕ} (hp : 0 < p) (hs : 2 ≤ s) (n : ZMod (Q p s))
    (tag : Fin p × Fin p → Option ℕ) (L R : ℕ) (A B : Finset (Fin p × Fin p))
    (hA : ∀ x, tag x = some (L/s/s) → x ∈ A) (hB : ∀ x, tag x = some (R/s/s) → x ∈ B)
    (h : ∀ z, pairs A B z ≤ M) :
    (cyclicRow (Q p s) n fun a b => wholeLabel p s hp tag a = some L ∧
      wholeLabel p s hp tag b = some R).card ≤ M := by
  apply le_trans (card_le_card ?_) (fixed_sets_le hp hs n (L/s%s,L%s) (R/s%s,R%s) A B h)
  intro a ha
  obtain ⟨hlt,hl,hr⟩ := mem_cyclicRow.mp ha
  obtain ⟨ht,hg⟩ := of_wholeLabel_eq hp hs hl
  obtain ⟨ht',hg'⟩ := of_wholeLabel_eq hp hs hr
  exact mem_cyclicRow.mpr ⟨hlt,hg,hg',hA _ ht,hB _ ht'⟩

/-- Uniform 0/1/2 cap with the precise encoding of master TileData: empty
refined classes cost zero, distinct underlying raws cost at most one, and
all remaining pairs cost at most two. Incoming carry merely shifts `n`. -/
theorem wholeLabel_caps {p s : ℕ} (hp : 0 < p) (hs : 2 ≤ s) (n : ZMod (Q p s))
    (tag : Fin p × Fin p → Option ℕ) (raw : ℕ → ℕ) (refineSet rawSet : ℕ → Finset (Fin p × Fin p))
    (href : ∀ x l, tag x = some l → x ∈ refineSet l)
    (hraw : ∀ x l, tag x = some l → x ∈ rawSet (raw l))
    (rawRoots : ∀ z i j, pairs (rawSet i) (rawSet j) z ≤ 2)
    (lightRoots : ∀ z i j, raw i ≠ raw j → pairs (refineSet i) (refineSet j) z ≤ 1) (L R : ℕ) :
    (cyclicRow (Q p s) n fun a b => wholeLabel p s hp tag a = some L ∧
      wholeLabel p s hp tag b = some R).card ≤
      if refineSet (L/s/s) = ∅ ∨ refineSet (R/s/s) = ∅ then 0
      else if raw (L/s/s) ≠ raw (R/s/s) then 1 else 2 := by
  split_ifs with he hl
  · apply wholeLabel_le_sets hp hs n tag L R _ _ (fun x => href x _) (fun x => href x _)
    intro z; rcases he with he | he <;> simp [pairs,he]
  · exact wholeLabel_le_sets hp hs n tag L R _ _ (fun x => href x _) (fun x => href x _)
      fun z => lightRoots z _ _ hl
  · exact wholeLabel_le_sets hp hs n tag L R _ _ (fun x => hraw x _) (fun x => hraw x _)
      fun z => rawRoots z _ _

/-- Direct 2/1 bound with an arbitrary *integer* target, in the form used
for `HeavyKeys.LocalCaps`. In particular it covers negative carry shifts. -/
theorem wholeLabel_int_caps {p s : ℕ} (hp : 0 < p) (hs : 2 ≤ s) (z : ℤ)
    (tag : Fin p × Fin p → Option ℕ) (raw : ℕ → ℕ) (refineSet rawSet : ℕ → Finset (Fin p × Fin p))
    (href : ∀ x l, tag x = some l → x ∈ refineSet l)
    (hraw : ∀ x l, tag x = some l → x ∈ rawSet (raw l))
    (rawRoots : ∀ n i j, pairs (rawSet i) (rawSet j) n ≤ 2)
    (lightRoots : ∀ n i j, raw i ≠ raw j → pairs (refineSet i) (refineSet j) n ≤ 1) (L R : ℕ) :
    ((range (Q p s)).filter fun a => wholeLabel p s hp tag a = some L ∧
      wholeLabel p s hp tag (((z-a) % (Q p s : ℤ)).toNat) = some R).card ≤
      if raw (L/s/s) = raw (R/s/s) then 2 else 1 := by
  have h := wholeLabel_caps hp hs (z : ZMod (Q p s)) tag raw refineSet rawSet
    href hraw rawRoots lightRoots L R
  rw [cyclicRow_intCast (Q_pos hp hs)] at h
  refine le_trans (card_le_card ?_) (h.trans ?_)
  · intro a ha; simpa only [mem_filter] using ha
  · by_cases he : refineSet (L/s/s) = ∅ ∨ refineSet (R/s/s) = ∅
    · simp only [if_pos he, Nat.zero_le]
    · rw [if_neg he]
      by_cases hl : raw (L/s/s) = raw (R/s/s) <;> simp [hl]

/-- Both directions of the far fixed-label versus full-support bound. There
is no factor for the number of refined labels: only the `K` raws are summed. -/
theorem far_wholeLabel_caps {p s K : ℕ} (hp : 0 < p) (hs : 2 ≤ s) (n : ZMod (Q p s))
    (tag : Fin p × Fin p → Option ℕ) (raw : ℕ → ℕ) (rawSet : ℕ → Finset (Fin p × Fin p))
    (hraw : ∀ x l, tag x = some l → x ∈ rawSet (raw l))
    (hK : ∀ x l, tag x = some l → raw l < K)
    (rawRoots : ∀ z i j, pairs (rawSet i) (rawSet j) z ≤ 2) (L : ℕ) :
    (cyclicRow (Q p s) n fun a b => wholeLabel p s hp tag a = some L ∧
      (wholeLabel p s hp tag b).isSome).card ≤ s^2*(2*K) ∧
    (cyclicRow (Q p s) n fun a b => (wholeLabel p s hp tag a).isSome ∧
      wholeLabel p s hp tag b = some L).card ≤ s^2*(2*K) := by
  let B := univ.filter fun x => (tag x).isSome
  have cover : ∀ b ∈ B, ∃ i ∈ range K, b ∈ rawSet i := by
    intro b hb
    obtain ⟨l,hl⟩ := Option.isSome_iff_exists.mp (mem_filter.mp hb).2
    exact ⟨_, mem_range.mpr (hK _ _ hl), hraw _ _ hl⟩
  have leftCap : (cyclicRow (Q p s) n fun a b => wholeLabel p s hp tag a = some L ∧
      (wholeLabel p s hp tag b).isSome).card ≤ s^2*(2*K) := by
    have h := far_fixed_full hp hs n (L/s%s,L%s) (rawSet (raw (L/s/s))) B
      (range K) rawSet (fun _ => 2) cover (fun i _ z => rawRoots z _ i)
    simp only [sum_const, card_range, smul_eq_mul, Nat.mul_comm K 2] at h
    apply le_trans (card_le_card ?_) h
    intro a ha
    obtain ⟨hlt,hL,hS⟩ := mem_cyclicRow.mp ha
    obtain ⟨ht,hg⟩ := of_wholeLabel_eq hp hs hL
    exact mem_cyclicRow.mpr ⟨hlt,hg,hraw _ _ ht,mem_filter.mpr
      ⟨mem_univ _,by simpa only [wholeLabel,Option.isSome_map] using hS⟩⟩
  refine ⟨leftCap,?_⟩
  rw [cyclicRow_swap (Q_pos hp hs)]
  simpa only [and_comm] using leftCap

end
end Erdos66.PhysFixed
