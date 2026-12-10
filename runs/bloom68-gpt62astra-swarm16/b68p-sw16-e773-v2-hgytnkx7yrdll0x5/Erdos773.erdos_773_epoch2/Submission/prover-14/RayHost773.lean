import Submission.RadixSlope773

/-! # Finite hosts for vertical returns and affine tubes

Lags are exact integers. The phase group is an arbitrary additive abelian group
in the counting arguments. `j • Y` denotes the `j`-fold sumset, not the image
of the dilation map. -/

namespace Erdos773.RayHost

open Finset
open scoped Pointwise

section Fibers
variable {G : Type*}

/-- Occupied integer lags. -/
def lags (Y : Finset (ℤ × G)) : Finset ℤ := Y.image Prod.fst

@[simp] theorem mem_lags {Y : Finset (ℤ × G)} {h : ℤ} :
    h ∈ lags Y ↔ ∃ z, (h,z) ∈ Y := by
  constructor
  · rintro hh
    obtain ⟨⟨x,y⟩,hx,rfl⟩ := mem_image.mp hh
    exact ⟨y,hx⟩
  · rintro ⟨y,hy⟩; exact mem_image_of_mem Prod.fst hy

variable [DecidableEq G]

/-- Phase values at a specified integer lag. -/
def vertFiber (Y : Finset (ℤ × G)) (h : ℤ) : Finset G :=
  (Y.filter (·.1 = h)).image Prod.snd

@[simp] theorem mem_vertFiber {Y : Finset (ℤ × G)} {h : ℤ} {z : G} :
    z ∈ vertFiber Y h ↔ (h,z) ∈ Y := by
  constructor
  · intro hz
    obtain ⟨⟨x,y⟩,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨hxy,rfl⟩ := mem_filter.mp hx
    exact hxy
  · intro hz; exact mem_image.mpr ⟨(h,z),mem_filter.mpr ⟨hz,rfl⟩,rfl⟩

theorem card_vertFiber (Y : Finset (ℤ × G)) (h : ℤ) :
    (vertFiber Y h).card = (Y.filter (·.1 = h)).card := by
  apply card_image_iff.mpr
  rintro ⟨x,u⟩ hu ⟨y,v⟩ hv huv
  exact Prod.ext ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm) huv

theorem card_le_mul_lags {Y : Finset (ℤ × G)} {L : ℕ}
    (hF : ∀ h, (vertFiber Y h).card ≤ L) : Y.card ≤ L * (lags Y).card :=
  Y.card_le_mul_card_image L fun h _ => (card_vertFiber Y h).symm.le.trans (hF h)

end Fibers

section Host
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- The balanced iterated sum-difference host. -/
def W (Y : Finset (ℤ × G)) (j : ℕ) : Finset (ℤ × G) := j • Y - j • Y

@[simp] theorem W_one (Y : Finset (ℤ × G)) : W Y 1 = Y - Y := by simp [W]

/-- Plünnecke--Ruzsa in a natural-number form convenient for cardinalities. -/
theorem card_sumdiff_le {A : Finset G} {K : ℕ} (hA : A.Nonempty)
    (hd : (A + A).card ≤ K * A.card) (j k : ℕ) :
    (j • A - k • A).card ≤ K^(j+k) * A.card := by
  have ha : (0:ℚ≥0) < A.card := by exact_mod_cast hA.card_pos
  have hd' : ((A+A).card:ℚ≥0) / A.card ≤ K :=
    (div_le_iff₀ ha).2 (by exact_mod_cast hd)
  exact_mod_cast (pluennecke_ruzsa_inequality_nsmul_sub_nsmul_add hA A j k).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hd' _) (by positivity))

theorem add_sumdiff (Y : Finset G) (j k : ℕ) :
    Y + (j • Y - k • Y) = (j+1) • Y - k • Y := by
  rw [sub_eq_add_neg, sub_eq_add_neg, succ_nsmul, add_comm (j • Y) Y, add_assoc]

/-- Translating a single fiber by one representative over every occupied lag
of `Y` is injective. -/
theorem lags_mul_vertFiber_le (Y B : Finset (ℤ × G)) (h : ℤ) :
    (lags Y).card * (vertFiber B h).card ≤ (Y + B).card := by
  classical
  choose! f hf using fun (u : ℤ) (hu : u ∈ lags Y) => mem_lags.mp hu
  rw [← card_product]
  apply card_le_card_of_injOn (fun p : ℤ × G => (p.1+h, f p.1+p.2))
  · rintro ⟨u,z⟩ hp
    obtain ⟨hu,hz⟩ := mem_product.mp hp
    exact add_mem_add (hf u hu) (mem_vertFiber.mp hz)
  · rintro ⟨u,z⟩ _ ⟨v,t⟩ _ he
    have huv : u+h = v+h := congrArg Prod.fst he
    obtain rfl := add_right_cancel huv
    exact Prod.ext rfl (add_left_cancel (show f u + z = f u + t from congrArg Prod.snd he))

/-- Bounded fibers at *every* lag, without any assumption that `0 ∈ Y`.
`K` is the doubling constant and `L` the maximum original fiber size. -/
theorem card_vertFiber_sumdiff_le {Y : Finset (ℤ × G)} {K L : ℕ}
    (hY : Y.Nonempty) (hd : (Y + Y).card ≤ K * Y.card)
    (hF : ∀ x, (vertFiber Y x).card ≤ L) (j k : ℕ) (h : ℤ) :
    (vertFiber (j • Y - k • Y) h).card ≤ K^(j+k+1) * L := by
  have hpos : 0 < (lags Y).card := (hY.image Prod.fst).card_pos
  apply Nat.le_of_mul_le_mul_left _ hpos
  calc
    _ ≤ (Y + (j • Y - k • Y)).card := lags_mul_vertFiber_le ..
    _ ≤ K^(j+k+1) * Y.card := by
      rw [add_sumdiff,show j+k+1 = j+1+k by omega]; exact card_sumdiff_le hY hd _ _
    _ ≤ K^(j+k+1) * (L * (lags Y).card) := Nat.mul_le_mul_left _ (card_le_mul_lags hF)
    _ = _ := by ring

/-- The §2 bound for a balanced host: `K^(2*j+2)` possible phases at each lag. -/
theorem card_vertFiber_W_le {Y : Finset (ℤ × G)} {K : ℕ}
    (hY : Y.Nonempty) (hd : (Y + Y).card ≤ K * Y.card)
    (hF : ∀ x, (vertFiber Y x).card ≤ K) (j : ℕ) (h : ℤ) :
    (vertFiber (W Y j) h).card ≤ K^(2*j+2) := by
  rw [W, show 2*j+2 = (j+j+1)+1 by omega, pow_succ]
  exact card_vertFiber_sumdiff_le hY hd hF j j h

end Host

/-- A finite pigeonhole bound without division or floors. -/
theorem exists_popular_fiber {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : Finset β) (f : α → β) (ht : t.Nonempty)
    (hf : Set.MapsTo f s t) :
    ∃ b ∈ t, s.card ≤ t.card * (s.filter (fun a => f a = b)).card := by
  obtain ⟨b,hb,hmax⟩ := t.exists_max_image (fun b => (s.filter (fun a => f a = b)).card) ht
  refine ⟨b,hb,?_⟩
  calc
    _ = _ := card_eq_sum_card_fiberwise hf
    _ ≤ ∑ _i ∈ t, (s.filter (fun a => f a = b)).card := sum_le_sum hmax
    _ = _ := by simp

section Windows
variable {G : Type*} [AddCommGroup G]

/-- Distinct lags with a point in the affine window of slope `v`, intercept `b`
and transverse error set `E`. For circle phases `h • v` is an integer multiple
on the circle. Exact lines correspond to `E = {0}`. -/
noncomputable def windowLags (Y : Finset (ℤ × G)) (v b : G) (E : Set G) : Finset ℤ := by
  classical exact lags (Y.filter (fun p => p.2 - (p.1 • v + b) ∈ E))

@[simp] theorem mem_windowLags {Y : Finset (ℤ × G)} {v b : G} {E : Set G} {h : ℤ} :
    h ∈ windowLags Y v b E ↔ ∃ z, (h,z) ∈ Y ∧ z - (h • v + b) ∈ E := by
  classical simp [windowLags]

variable [DecidableEq G]

/-- A popular sum `y + (h,t h)` with *one* representative per input lag produces
a translated, reflected window of **distinct** lags in `Y`. For symmetric `E`
(e.g. a norm ball) there is no enlargement of the window at all. -/
theorem transfer_window {Y B : Finset (ℤ × G)} (hY : Y.Nonempty) (hB : B.Nonempty)
    (v b : G) (E : Set G) : ∃ b' : G,
    (windowLags B v b E).card * Y.card ≤ (Y + B).card * (windowLags Y v b' (-E)).card := by
  classical
  let A := windowLags B v b E
  choose! t ht hE using fun h (hh : h ∈ A) => mem_windowLags.mp hh
  let f (p : ℤ × (ℤ × G)) : ℤ × G := p.2 + (p.1,t p.1)
  have hmaps : Set.MapsTo f (A ×ˢ Y : Finset _) (Y+B : Finset _) := by
    intro p hp
    exact add_mem_add (mem_product.mp hp).2 (ht _ (mem_product.mp hp).1)
  obtain ⟨z,_,hpop⟩ := exists_popular_fiber _ _ f (hY.add hB) hmaps
  let b' := z.2 - z.1 • v - b
  refine ⟨b',?_⟩
  rw [card_product] at hpop
  apply hpop.trans (Nat.mul_le_mul_left _ ?_)
  apply card_le_card_of_injOn (fun p : ℤ × (ℤ × G) => p.2.1)
  · rintro ⟨h,x,u⟩ hp
    obtain ⟨hp,heq⟩ := mem_filter.mp hp
    obtain ⟨ha,hy⟩ := mem_product.mp hp
    have hx : x+h = z.1 := congrArg Prod.fst heq
    have hu : u+t h = z.2 := congrArg Prod.snd heq
    apply mem_windowLags.mpr
    refine ⟨u,hy,Set.mem_neg.mpr ?_⟩
    convert hE h ha using 1
    dsimp [b']; rw [← hx, ← hu, add_zsmul]; abel
  · rintro ⟨h,x,u⟩ hp ⟨k,y,v'⟩ hq hxy
    change x=y at hxy; subst y
    have he := (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
    have hhk : x+h = x+k := congrArg Prod.fst he
    obtain rfl := add_left_cancel hhk
    have huv : u+t h = v'+t h := congrArg Prod.snd he
    simp [add_right_cancel huv]

/-- Transfer from an arbitrary `jY−kY` in a small-doubling host. The loss is
`K^(j+k+1)`, with no fiber-size factor. -/
theorem transfer_window_sumdiff {Y : Finset (ℤ × G)} {K : ℕ}
    (hY : Y.Nonempty) (hd : (Y+Y).card ≤ K*Y.card) (j k : ℕ) (v b : G) (E : Set G) :
    ∃ b' : G, (windowLags (j • Y - k • Y) v b E).card ≤
      K^(j+k+1) * (windowLags Y v b' (-E)).card := by
  obtain ⟨b',hh⟩ := transfer_window hY (hY.nsmul.sub hY.nsmul) (B := j • Y - k • Y) v b E
  rw [add_sumdiff] at hh
  refine ⟨b',Nat.le_of_mul_le_mul_right ?_ hY.card_pos⟩
  calc
    _ ≤ _ := hh
    _ ≤ (K^(j+1+k)*Y.card) * _ := Nat.mul_le_mul_right _ (card_sumdiff_le hY hd (j+1) k)
    _ = _ := by rw [show j+1+k=j+k+1 by omega]; ring

end Windows

section Tubes
variable {G : Type*} [SeminormedAddCommGroup G]

/-- Distinct lags in a closed affine frequency tube. -/
noncomputable def tubeLags (Y : Finset (ℤ × G)) (v b : G) (w : ℝ) : Finset ℤ :=
  windowLags Y v b {z | ‖z‖ ≤ w}

@[simp] theorem mem_tubeLags {Y : Finset (ℤ × G)} {v b : G} {w : ℝ} {h : ℤ} :
    h ∈ tubeLags Y v b w ↔ ∃ z, (h,z) ∈ Y ∧ ‖z - (h • v + b)‖ ≤ w := mem_windowLags

/-- A tube in `W Y j` transfers to a parallel tube in `Y` at the very same
radius, including radius zero, counting distinct lags on both sides. -/
theorem transfer_tube_W [DecidableEq G] {Y : Finset (ℤ × G)} {K : ℕ}
    (hY : Y.Nonempty) (hd : (Y+Y).card ≤ K*Y.card) (j : ℕ) (v b : G) (w : ℝ) :
    ∃ b' : G, (tubeLags (W Y j) v b w).card ≤ K^(2*j+1) * (tubeLags Y v b' w).card := by
  have hs : -{z : G | ‖z‖ ≤ w} = {z : G | ‖z‖ ≤ w} := by ext; simp
  simpa only [tubeLags, W, hs, two_mul] using
    transfer_window_sumdiff hY hd j j v b {z : G | ‖z‖ ≤ w}

end Tubes

section Witnesses
variable {G ι : Type*} [AddCommGroup G] [DecidableEq G]

@[simp] theorem W_zero (Y : Finset (ℤ × G)) : W Y 0 = 0 := by simp [W]

@[simp] theorem neg_W (Y : Finset (ℤ × G)) (j : ℕ) : -(W Y j) = W Y j := by
  simp [W]

theorem W_add (Y : Finset (ℤ × G)) (j k : ℕ) : W Y (j+k) = W Y j + W Y k := by
  simp only [W, add_nsmul, sub_eq_add_neg, neg_add_rev]; ac_rfl

theorem nsmul_W (Y : Finset (ℤ × G)) (n j : ℕ) : n • W Y j = W Y (n*j) := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, ih, Nat.succ_mul, W_add]

@[simp] theorem W_W (Y : Finset (ℤ × G)) (j n : ℕ) : W (W Y j) n = W Y (2*j*n) := by
  change n • W Y j - n • W Y j = _
  rw [nsmul_W, sub_eq_add_neg, neg_W, ← W_add, show n*j+n*j = 2*j*n by ring]

/-- The sum of `s.card` actual points lies in the `s.card`-fold sumset. -/
theorem sum_mem_card_nsmul {A : Finset G} (s : Finset ι) (p : ι → G) (hp : ∀ i ∈ s, p i ∈ A) :
    ∑ i ∈ s, p i ∈ s.card • A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi, card_insert_of_notMem hi, succ_nsmul, add_comm (s.card • A) A]
    exact add_mem_add (hp i (mem_insert_self ..)) (ih fun i' hi' => hp i' (mem_insert_of_mem hi'))

/-- Equal horizontal sums force the signed phase sum into the actual vertical
fiber. In particular four plus and four minus points at the corners of a cube
give an element of `(4Y − 4Y)₀` for **any** `Y`, even without zero in `Y`. -/
theorem sum_pairSub_mem_vertFiber {Y : Finset (ℤ × G)} (s : Finset ι) (p q : ι → ℤ × G)
    (hp : ∀ i ∈ s, p i ∈ Y) (hq : ∀ i ∈ s, q i ∈ Y) {h : ℤ}
    (hh : ∑ i ∈ s, ((p i).1 - (q i).1) = h) :
    (∑ i ∈ s, ((p i).2 - (q i).2)) ∈ vertFiber (W Y s.card) h := by
  have he : (∑ i ∈ s, p i) - (∑ i ∈ s, q i) = (h, ∑ i ∈ s, ((p i).2 - (q i).2)) := by
    apply Prod.ext
    · simpa only [Prod.fst_sub, Prod.fst_sum, ← sum_sub_distrib] using hh
    · simp only [Prod.snd_sub, Prod.snd_sum, sum_sub_distrib]
  exact mem_vertFiber.mpr (he ▸ sub_mem_sub (sum_mem_card_nsmul s p hp) (sum_mem_card_nsmul s q hq))

/-- Version for pairs of points of `W Y j`. No approximation in the horizontal
coordinate, and no assumption that the points (or the indices) represent
distinct generators. -/
theorem sum_pairSub_W_mem_vertFiber {Y : Finset (ℤ × G)} {j : ℕ} (s : Finset ι) (p q : ι → ℤ × G)
    (hp : ∀ i ∈ s, p i ∈ W Y j) (hq : ∀ i ∈ s, q i ∈ W Y j) {h : ℤ}
    (hh : ∑ i ∈ s, ((p i).1 - (q i).1) = h) :
    (∑ i ∈ s, ((p i).2 - (q i).2)) ∈ vertFiber (W Y (2*j*s.card)) h := by
  simpa only [W_W] using sum_pairSub_mem_vertFiber s p q hp hq hh

end Witnesses

section NormedReturns
variable {G : Type*} [SeminormedAddCommGroup G] [DecidableEq G]

/-- A simultaneous return for `r i - s i = t*c i` maps the phase relation,
after multiplication by `t`, within `2*n*w` of a **fixed small fiber**, not
of a list depending on the return time. -/
theorem return_near_vertical {Y : Finset (ℤ × G)} {j n : ℕ} {a c : Fin n → ℤ}
    {R : Fin n → Finset ℤ} {θ : Fin n → G} {w : ℝ} {t : ℤ}
    (hrel : ∑ i, c i * a i = 0)
    (hhit : ∀ i r, r ∈ R i → ∃ z, (r*a i,z) ∈ W Y j ∧ ‖z - r • θ i‖ ≤ w)
    (hret : ∀ i, ∃ r ∈ R i, ∃ s ∈ R i, r-s=t*c i) :
    ∃ z ∈ vertFiber (W Y (2*j*n)) 0, ‖t • (∑ i, c i • θ i) - z‖ ≤ 2*n*w := by
  classical
  choose r hr s hs hrs using hret
  choose u hu heu using fun i => hhit i _ (hr i)
  choose v hv hev using fun i => hhit i _ (hs i)
  have hhor : ∑ i, (r i*a i - s i*a i) = 0 := calc
    _ = ∑ i, t*(c i*a i) := sum_congr rfl fun i _ => by rw [← sub_mul,hrs,mul_assoc]
    _ = 0 := by rw [← mul_sum,hrel,mul_zero]
  refine ⟨∑ i, (u i-v i), ?_, ?_⟩
  · simpa only [card_univ, Fintype.card_fin] using sum_pairSub_W_mem_vertFiber univ
      (fun i => (r i*a i,u i)) (fun i => (s i*a i,v i)) (fun i _ => hu i) (fun i _ => hv i) hhor
  · have he : t • (∑ i, c i • θ i) - (∑ i, (u i-v i)) =
        ∑ i, ((r i • θ i - u i) - (s i • θ i - v i)) := by
      rw [smul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by rw [← mul_smul, ← hrs, sub_smul]; abel
    rw [he]
    calc
      _ ≤ ∑ _i : Fin n, (w+w) := norm_sum_le_of_le _ fun i _ =>
        norm_sub_le_of_le (by rw [norm_sub_rev]; exact heu i) (by rw [norm_sub_rev]; exact hev i)
      _ = _ := by simp [nsmul_eq_mul]; ring

end NormedReturns

section Circle
open RadixSlope773

/-- A canonical real lift of each vertical phase. -/
noncomputable def phaseLift (z : UnitAddCircle) : ℝ := (AddCircle.equivIco (1:ℝ) 0 z).val

@[simp] theorem coe_phaseLift (z : UnitAddCircle) : (phaseLift z : UnitAddCircle) = z :=
  AddCircle.coe_equivIco

/-- The real-lift `Near` and the unit-circle metric impose exactly the same error. -/
theorem near_iff_norm_coe (x e : ℝ) : Near x e ↔ ‖(x : UnitAddCircle)‖ ≤ e := by
  rw [UnitAddCircle.norm_eq]
  exact ⟨fun ⟨k,hk⟩ => (round_le x k).trans hk, fun h => ⟨round x,h⟩⟩

theorem coe_int_mul (h : ℤ) (x : ℝ) : (((h:ℝ)*x : ℝ) : UnitAddCircle) = h • (x : UnitAddCircle) := by
  rw [← zsmul_eq_mul, AddCircle.coe_zsmul]

theorem coe_finset_sum {ι : Type*} (s : Finset ι) (x : ι → ℝ) :
    ((∑ i ∈ s, x i : ℝ) : UnitAddCircle) = ∑ i ∈ s, (x i : UnitAddCircle) :=
  map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1:ℝ))) x s

/-- Fixed real representatives of the vertical fiber. -/
noncomputable def liftFiber (B : Finset (ℤ × UnitAddCircle)) (h : ℤ) : Finset ℝ := by
  classical exact (vertFiber B h).image phaseLift

theorem card_liftFiber (B : Finset (ℤ × UnitAddCircle)) (h : ℤ) :
    (liftFiber B h).card = (vertFiber B h).card := by
  classical
  exact card_image_iff.mpr (Function.LeftInverse.injective (g := ((↑) : ℝ → UnitAddCircle))
    coe_phaseLift).injOn

/-- Adapter to the `Near` API of `Submission.RadixSlope773`: membership in the
*same* fixed finite list `liftFiber (W Y (2*j*n)) 0` for all simultaneous
returns. The original base phases and ray approximations may be arbitrary real
lifts, not necessarily grid points. -/
theorem return_near_liftFiber {Y : Finset (ℤ × UnitAddCircle)} {j n : ℕ} {a c : Fin n → ℤ}
    {R : Fin n → Finset ℤ} {θ : Fin n → ℝ} {w : ℝ} {t : ℤ}
    (hrel : ∑ i, c i * a i = 0)
    (hhit : ∀ i r, r ∈ R i → ∃ y : ℝ, (r*a i,(y : UnitAddCircle)) ∈ W Y j ∧ Near (y - r*θ i) w)
    (hret : ∀ i, ∃ r ∈ R i, ∃ s ∈ R i, r-s=t*c i) :
    ∃ z ∈ liftFiber (W Y (2*j*n)) 0, Near (t*(∑ i, (c i:ℝ)*θ i) - z) (2*n*w) := by
  classical
  have hh (i) (r) (hr : r ∈ R i) : ∃ z, (r*a i,z) ∈ W Y j ∧ ‖z - r • (θ i : UnitAddCircle)‖ ≤ w := by
    obtain ⟨y,hy,he⟩ := hhit i r hr
    exact ⟨y,hy,by simpa only [AddCircle.coe_sub, coe_int_mul] using (near_iff_norm_coe _ _).mp he⟩
  obtain ⟨z,hz,he⟩ := return_near_vertical hrel hh hret
  refine ⟨phaseLift z, mem_image_of_mem _ hz,(near_iff_norm_coe _ _).mpr ?_⟩
  simpa only [AddCircle.coe_sub, coe_phaseLift, coe_int_mul, coe_finset_sum] using! he

end Circle

end Erdos773.RayHost

namespace Erdos773.RayHost

open Finset
open scoped Pointwise

section PhaseImages
variable {G H : Type*} [AddCommGroup G] [AddCommGroup H] [DecidableEq H]

/-- Change only the vertical phase by a homomorphism; in particular take
`φ = q • AddMonoidHom.id G` for vertical dilation by an integer. -/
def phaseImage (φ : G →+ H) (Y : Finset (ℤ × G)) : Finset (ℤ × H) :=
  Y.image ((AddMonoidHom.id ℤ).prodMap φ)

@[simp] theorem mem_phaseImage {φ : G →+ H} {Y : Finset (ℤ × G)} {h : ℤ} {z : H} :
    (h,z) ∈ phaseImage φ Y ↔ ∃ y, (h,y) ∈ Y ∧ φ y = z := by
  constructor
  · intro hz; obtain ⟨⟨a,y⟩,hy,he⟩ := mem_image.mp hz
    change (a,φ y) = (h,z) at he; cases he; exact ⟨y,hy,rfl⟩
  · rintro ⟨y,hy,rfl⟩; exact mem_image_of_mem _ hy

@[simp] theorem lags_phaseImage (φ : G →+ H) (Y : Finset (ℤ × G)) :
    lags (phaseImage φ Y) = lags Y := by ext; simp

variable [DecidableEq G]

@[simp] theorem vertFiber_phaseImage (φ : G →+ H) (Y : Finset (ℤ × G)) (h : ℤ) :
    vertFiber (phaseImage φ Y) h = (vertFiber Y h).image φ := by ext; simp

@[simp] theorem phaseImage_add (φ : G →+ H) (Y Z : Finset (ℤ × G)) :
    phaseImage φ (Y+Z) = phaseImage φ Y + phaseImage φ Z := image_add _

@[simp] theorem phaseImage_W (φ : G →+ H) (Y : Finset (ℤ × G)) (j : ℕ) :
    phaseImage φ (W Y j) = W (phaseImage φ Y) j := by
  simp only [W, phaseImage, sub_eq_add_neg, image_add, image_neg, image_nsmul]

/-- No injectivity of the vertical map is needed. Doubling costs at most a
factor equal to the maximum original fiber size (so `K²` when `L = K`). -/
theorem doubling_phaseImage (φ : G →+ H) {Y : Finset (ℤ × G)} {K L : ℕ}
    (hd : (Y+Y).card ≤ K*Y.card) (hF : ∀ x, (vertFiber Y x).card ≤ L) :
    (phaseImage φ Y + phaseImage φ Y).card ≤ K*L*(phaseImage φ Y).card := by
  rw [← phaseImage_add]
  have hl : (lags Y).card ≤ (phaseImage φ Y).card := by rw [← lags_phaseImage φ Y]; exact card_image_le
  calc
    _ ≤ (Y+Y).card := card_image_le
    _ ≤ _ := hd
    _ ≤ K*(L*(lags Y).card) := Nat.mul_le_mul_left _ (card_le_mul_lags hF)
    _ ≤ _ := by rw [← mul_assoc]; exact Nat.mul_le_mul_left _ hl

end PhaseImages

section Joint
variable {G H : Type*} [DecidableEq G] [DecidableEq H]

/-- All actual triples at a common lag in the two hosts. No mixed-doubling
assumption on the hosts. -/
def jointSupport (B : Finset (ℤ × G)) (C : Finset (ℤ × H)) : Finset (ℤ × (G × H)) :=
  (lags B).biUnion (fun h => {h} ×ˢ (vertFiber B h ×ˢ vertFiber C h))

@[simp] theorem mem_jointSupport {B : Finset (ℤ × G)} {C : Finset (ℤ × H)} {h : ℤ} {u : G} {v : H} :
    (h,u,v) ∈ jointSupport B C ↔ (h,u) ∈ B ∧ (h,v) ∈ C := by
  simp only [jointSupport, mem_biUnion, mem_product, mem_singleton, mem_vertFiber]
  constructor
  · rintro ⟨_,_,rfl,hs⟩; exact hs
  · intro hs; exact ⟨h,mem_lags.mpr ⟨u,hs.1⟩,rfl,hs⟩

@[simp] theorem vertFiber_jointSupport (B : Finset (ℤ × G)) (C : Finset (ℤ × H)) (h : ℤ) :
    vertFiber (jointSupport B C) h = vertFiber B h ×ˢ vertFiber C h := by ext ⟨u,v⟩; simp

/-- Count triples, not just lags, in the ambient joint support. -/
theorem card_jointSupport_le {B : Finset (ℤ × G)} {C : Finset (ℤ × H)} {L M : ℕ}
    (hb : ∀ h, (vertFiber B h).card ≤ L) (hc : ∀ h, (vertFiber C h).card ≤ M) :
    (jointSupport B C).card ≤ (lags B).card * (L*M) := by
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _h ∈ lags B, L*M := sum_le_sum fun h _ => by simpa using Nat.mul_le_mul (hb h) (hc h)
    _ = _ := by simp

end Joint

section LagBox
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Original horizontal radius propagates linearly under sumsets. -/
theorem abs_lag_nsmul_le {Y : Finset (ℤ × G)} {D : ℕ}
    (hB : ∀ p ∈ Y, |p.1| ≤ D) (j : ℕ) {p : ℤ × G} (hp : p ∈ j • Y) : |p.1| ≤ (j:ℤ)*D := by
  induction j generalizing p with
  | zero => simp [show p = 0 by simpa using hp]
  | succ j ih =>
    rw [succ_nsmul] at hp
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_add.mp hp
    calc |(u+v).1| ≤ |u.1| + |v.1| := abs_add_le ..
         _ ≤ (j:ℤ)*D + D := add_le_add (ih hu) (hB v hv)
         _ = _ := by push_cast; ring

theorem lags_W_subset_Icc {Y : Finset (ℤ × G)} {D : ℕ}
    (hB : ∀ p ∈ Y, |p.1| ≤ D) (j : ℕ) : lags (W Y j) ⊆ Icc (-(2*j*D:ℤ)) (2*j*D) := by
  intro h hh
  obtain ⟨z,hz⟩ := mem_lags.mp hh
  obtain ⟨u,hu,v,hv,he⟩ := mem_sub.mp hz
  have hh' : u.1-v.1=h := congrArg Prod.fst he
  apply mem_Icc.mpr; apply abs_le.mp
  rw [← hh']
  calc |u.1-v.1| ≤ |u.1| + |v.1| := abs_sub ..
       _ ≤ (j:ℤ)*D+j*D := add_le_add (abs_lag_nsmul_le hB j hu) (abs_lag_nsmul_le hB j hv)
       _ = _ := by ring

/-- §8's ambient support estimate with explicit constants. For `j = 1` and
common `K`, at most `(4*D+1)*K^8` joint triples. Only one of the lag-box
bounds is needed; `K` and `L` need not agree. -/
theorem card_jointSupport_W_le {H : Type*} [AddCommGroup H] [DecidableEq H]
    {Y : Finset (ℤ × G)} {Z : Finset (ℤ × H)} {K L D : ℕ}
    (hY : Y.Nonempty) (hZ : Z.Nonempty)
    (hdd : (Y+Y).card ≤ K*Y.card) (hde : (Z+Z).card ≤ L*Z.card)
    (hf : ∀ h, (vertFiber Y h).card ≤ K) (hg : ∀ h, (vertFiber Z h).card ≤ L)
    (hbox : ∀ p ∈ Y, |p.1| ≤ D) (j k : ℕ) :
    (jointSupport (W Y j) (W Z k)).card ≤ (4*j*D+1)*(K^(2*j+2)*L^(2*k+2)) := by
  apply (card_jointSupport_le (card_vertFiber_W_le hY hdd hf j) (card_vertFiber_W_le hZ hde hg k)).trans
  apply Nat.mul_le_mul_right
  apply (card_le_card (lags_W_subset_Icc hbox j)).trans_eq
  rw [Int.card_Icc,show (2*(j:ℤ)*D+1 - -(2*j*D)) = ((4*j*D+1:ℕ):ℤ) by push_cast; ring]
  exact Int.toNat_natCast _

end LagBox

end Erdos773.RayHost

namespace Erdos773.RayHost

open Finset RadixSlope773
open scoped Pointwise

/-- A finite cover has a member capturing at least the average number of points. -/
theorem card_le_popular_cover {α β : Type*} [DecidableEq α]
    (A : Finset α) (I : Finset β) (C : β → Finset α) (hI : I.Nonempty)
    (hc : ∀ x ∈ A, ∃ i ∈ I, x ∈ C i) : ∃ i ∈ I, A.card ≤ I.card * (C i).card := by
  obtain ⟨i,hi,hmax⟩ := I.exists_max_image (fun j => (C j).card) hI
  refine ⟨i,hi,?_⟩
  calc
    _ ≤ (I.biUnion C).card := card_le_card fun x hx => mem_biUnion.mpr (hc x hx)
    _ ≤ ∑ j ∈ I, (C j).card := card_biUnion_le
    _ ≤ ∑ _j ∈ I, (C i).card := sum_le_sum hmax
    _ = _ := by simp

/-- Use real lifts at the boundary with ordinary real-frequency estimates. -/
theorem mem_tubeLags_iff_near {Y : Finset (ℤ × UnitAddCircle)} {v b w : ℝ} {h : ℤ} :
    h ∈ tubeLags Y (v:UnitAddCircle) (b:UnitAddCircle) w ↔
      ∃ y : ℝ, (h,(y:UnitAddCircle)) ∈ Y ∧ Near (y - (h*v+b)) w := by
  rw [mem_tubeLags]
  constructor
  · rintro ⟨z,hz,he⟩
    refine ⟨phaseLift z,by simpa only [coe_phaseLift] using hz,(near_iff_norm_coe _ _).mpr ?_⟩
    simpa only [AddCircle.coe_sub, coe_phaseLift, AddCircle.coe_add, coe_int_mul] using! he
  · rintro ⟨y,hy,he⟩
    exact ⟨y,hy,by simpa only [AddCircle.coe_sub, AddCircle.coe_add, coe_int_mul] using
      (near_iff_norm_coe _ _).mp he⟩

/-- Divide a mod-one inequality by `q`; there are only `q`, not arbitrarily
many, intercept branches, even for negative integers in the definition of Near. -/
theorem near_div_branch {q : ℕ} (hq : 0 < q) {x e : ℝ} (hh : Near (q*x) e) :
    ∃ i ∈ range q, Near (x - (i:ℝ)/q) (e/q) := by
  obtain ⟨k,hk⟩ := hh
  have hqi : (0:ℤ) < q := by exact_mod_cast hq
  have hqr : (0:ℝ) < q := by exact_mod_cast hq
  let i := (k % q).toNat
  have hnon := Int.emod_nonneg k hqi.ne'
  have hi : (i:ℤ) = k % q := Int.toNat_of_nonneg hnon
  have hk' : (i:ℤ)+(k/q)*(q:ℤ) = k := by rw [hi, Int.emod_add_ediv_mul]
  have hk'' : (i:ℝ) + ((k/q:ℤ):ℝ)*q = (k:ℝ) := by exact_mod_cast hk'
  refine ⟨i,mem_range.mpr ((Int.toNat_lt hnon).2 (Int.emod_lt_of_pos _ hqi)), k/q,
    (le_div_iff₀ hqr).mpr ?_⟩
  calc
    |x-(i:ℝ)/q-((k/q:ℤ):ℝ)| * q = |(x-(i:ℝ)/q-((k/q:ℤ):ℝ))*q| := by rw [abs_mul, abs_of_pos hqr]
    _ = |q*x-(k:ℝ)| := by congr 1; rw [sub_mul,sub_mul, div_mul_cancel₀ _ hqr.ne']; linarith
    _ ≤ _ := hk

/-- Freeze an intercept branch on a set of **distinct lags** of a vertically
multiplied packet. Witnesses in the conclusion belong to the original `B`. -/
theorem packet_branch {B : Finset (ℤ × UnitAddCircle)} {A : Finset ℤ}
    {q : ℕ} (hq : 0 < q) {v b w : ℝ}
    (hits : ∀ h ∈ A, ∃ y : ℝ, (h,(y:UnitAddCircle)) ∈ B ∧ Near (q*y - (h*v+b)) w) :
    ∃ i ∈ range q, A.card ≤ q * (tubeLags B ((v/q:ℝ):UnitAddCircle)
      (((b+i)/q:ℝ):UnitAddCircle) (w/q)).card := by
  let C (i : ℕ) := tubeLags B ((v/q:ℝ):UnitAddCircle) (((b+i)/q:ℝ):UnitAddCircle) (w/q)
  have hq' : (q:ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hC (h) (hh : h ∈ A) : ∃ i ∈ range q, h ∈ C i := by
    obtain ⟨y,hy,he⟩ := hits h hh
    have he' : Near (q*(y-(h*(v/q)+b/q))) w := by convert he using 1; field_simp
    obtain ⟨i,hi,hh'⟩ := near_div_branch hq he'
    refine ⟨i,hi,mem_tubeLags_iff_near.mpr ⟨y,hy,?_⟩⟩
    convert hh' using 1; ring
  simpa only [card_range, C] using card_le_popular_cover A (range q) C
    ⟨0,mem_range.mpr hq⟩ hC

/-- Full branch extraction and transfer from `W_j` at the sharper radius `w/q`.
The slope is the prescribed `v/q`; only the intercept changes. -/
theorem packet_transfer_W {Y : Finset (ℤ × UnitAddCircle)} {A : Finset ℤ} {K q j : ℕ}
    (hY : Y.Nonempty) (hd : (Y+Y).card ≤ K*Y.card) (hq : 0 < q) {v b w : ℝ}
    (hits : ∀ h ∈ A, ∃ y : ℝ, (h,(y:UnitAddCircle)) ∈ W Y j ∧ Near (q*y - (h*v+b)) w) :
    ∃ b' : ℝ, A.card ≤ (q*K^(2*j+1)) *
      (tubeLags Y ((v/q:ℝ):UnitAddCircle) (b':UnitAddCircle) (w/q)).card := by
  obtain ⟨i,_,hh⟩ := packet_branch hq hits
  obtain ⟨b',hb'⟩ := transfer_tube_W hY hd j ((v/q:ℝ):UnitAddCircle) (((b+i)/q:ℝ):UnitAddCircle) (w/q)
  refine ⟨phaseLift b',?_⟩
  rw [coe_phaseLift, mul_assoc]
  exact hh.trans (Nat.mul_le_mul_left _ hb')

/-- Subdivide a width-`w` tube to any positive radius `δ` with `w ≤ M*δ`.
No lower bound on `w`, nor any unwrapping assumption on the affine frequency. -/
theorem thin_tube (B : Finset (ℤ × UnitAddCircle)) (v b : ℝ) {w δ : ℝ} (M : ℕ)
    (hδ : 0 < δ) (hw : w ≤ M*δ) : ∃ b' : ℝ,
    (tubeLags B (v:UnitAddCircle) (b:UnitAddCircle) w).card ≤ (2*M+1) *
      (tubeLags B (v:UnitAddCircle) (b':UnitAddCircle) δ).card := by
  let I := Icc (-(M:ℤ)) (M:ℤ)
  let C (i : ℤ) := tubeLags B (v:UnitAddCircle) ((b+i*δ:ℝ):UnitAddCircle) δ
  have hI : I.Nonempty := ⟨0,mem_Icc.mpr ⟨by omega, by positivity⟩⟩
  have hsize : I.card = 2*M+1 := by
    dsimp [I]; rw [Int.card_Icc, show (M:ℤ)+1-(-(M:ℤ)) = ((2*M+1:ℕ):ℤ) by push_cast; ring]
    exact Int.toNat_natCast _
  have cover (h) (hh : h ∈ tubeLags B (v:UnitAddCircle) (b:UnitAddCircle) w) :
      ∃ i ∈ I, h ∈ C i := by
    obtain ⟨y,hy,k,hk⟩ := mem_tubeLags_iff_near.mp hh
    let x : ℝ := (y - (h*v+b) - k)/δ
    have hx : |x| ≤ (M:ℝ) := by
      dsimp [x]; rw [abs_div, abs_of_pos hδ, div_le_iff₀ hδ]; exact hk.trans hw
    have hi : ⌊x⌋ ∈ I := mem_Icc.mpr ⟨Int.le_floor.mpr (by simpa using (abs_le.mp hx).1),
      by simpa using Int.floor_mono (abs_le.mp hx).2⟩
    have he : |x-(⌊x⌋:ℝ)| ≤ 1 := by
      rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le x))]; linarith [Int.lt_floor_add_one x]
    refine ⟨⌊x⌋,hi,mem_tubeLags_iff_near.mpr ⟨y,hy,k,?_⟩⟩
    calc
      |y - (h*v+(b+⌊x⌋*δ)) - k| = |(x-(⌊x⌋:ℝ))*δ| := by
        congr 1; rw [sub_mul,show x*δ = y-(h*v+b)-k from div_mul_cancel₀ _ hδ.ne']; ring
      _ ≤ 1 * δ := by rw [abs_mul,abs_of_pos hδ]; gcongr
      _ = δ := one_mul _
  obtain ⟨i,_,hh⟩ := card_le_popular_cover _ I C hI cover
  exact ⟨b+i*δ, hsize ▸ hh⟩

end Erdos773.RayHost

namespace Erdos773.RayHost

open Finset
open scoped Pointwise

/-- A form of the §2 bound covering also the empty host (including `j=k=0`). -/
theorem card_vertFiber_sumdiff_le_pow {G : Type*} [AddCommGroup G] [DecidableEq G]
    {Y : Finset (ℤ × G)} {K : ℕ} (hK : 0 < K) (hd : (Y+Y).card ≤ K*Y.card)
    (hF : ∀ x, (vertFiber Y x).card ≤ K) (j k : ℕ) (h : ℤ) :
    (vertFiber (j • Y - k • Y) h).card ≤ K^(j+k+2) := by
  rcases Y.eq_empty_or_nonempty with rfl | hY
  · apply (card_vertFiber _ h).le.trans (card_filter_le _ _ |>.trans ?_)
    cases j <;> cases k <;> simp [succ_nsmul]
    exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero 2 hK.ne')
  · rw [show j+k+2=(j+k+1)+1 by omega, pow_succ]
    exact card_vertFiber_sumdiff_le hY hd hF j k h

/-- All eight (not necessarily different) vertices of a forward integer cube. -/
def cubeCorners (n u v w : ℕ) : Finset ℕ :=
  {n,n+u,n+v,n+w,n+u+v,n+u+w,n+v+w,n+u+v+w}

/-- Same conjunction as `CubeSelect.mem_cubeBases`; no dependency on that module. -/
theorem cubeCorners_subset_iff {n u v w : ℕ} {S : Finset ℕ} :
    cubeCorners n u v w ⊆ S ↔ n∈S ∧ n+u∈S ∧ n+v∈S ∧ n+w∈S ∧
      n+u+v∈S ∧ n+u+w∈S ∧ n+v+w∈S ∧ n+u+v+w∈S := by simp [cubeCorners, insert_subset_iff]

/-- Alternating sum with positive sign at the triple-shift vertex. -/
def thirdDiff {G : Type*} [AddCommGroup G] (f : ℕ → G) (n u v w : ℕ) : G :=
  (f (n+u+v+w) + f (n+u) + f (n+v) + f (n+w)) -
    (f (n+u+v) + f (n+u+w) + f (n+v+w) + f n)

theorem thirdDiff_quadratic (b c d : ℤ) (n u v w : ℕ) :
    thirdDiff (fun m => b*(m:ℤ)^2 + c*m + d) n u v w = 0 := by
  simp only [thirdDiff, Nat.cast_add]; ring

/-- §8 cube certificate: if `C` has zero third difference on this cube, the
third difference of the normalized phase `L • y_i - C_i • A - E` is in **the
image** of `(4Y - 4Y)₀` by `L • ·` (not the `L`-fold sumset). E.g. one can
take `C_i = s+i²`. No inverse for `L` and no distinct-corner hypothesis. -/
theorem thirdDiff_mem_scaled_vertFiber {G : Type*} [AddCommGroup G] [DecidableEq G]
    {Y : Finset (ℤ × G)} {C : ℕ → ℤ} {y : ℕ → G} {a : ℤ} {n u v w : ℕ}
    (hdeg : thirdDiff C n u v w = 0)
    (hpts : ∀ i ∈ cubeCorners n u v w, (C i*a,y i) ∈ Y) (L : ℤ) (A E : G) :
    thirdDiff (fun i => L • y i - C i • A - E) n u v w ∈
      (vertFiber (W Y 4) 0).image (fun z => L • z) := by
  classical
  have hnorm : thirdDiff (fun i => L • y i - C i • A - E) n u v w =
      L • thirdDiff y n u v w - thirdDiff C n u v w • A := by
    simp only [thirdDiff,zsmul_sub,zsmul_add,sub_smul,add_smul]; abel
  rw [hnorm,hdeg,zero_smul,sub_zero]
  apply mem_image_of_mem
  let p : Fin 4 → ℕ := ![n+u+v+w,n+u,n+v,n+w]
  let q : Fin 4 → ℕ := ![n+u+v,n+u+w,n+v+w,n]
  have hp (i : Fin 4) : (C (p i)*a,y (p i)) ∈ Y := by
    apply hpts; fin_cases i <;> simp [p,cubeCorners]
  have hq (i : Fin 4) : (C (q i)*a,y (q i)) ∈ Y := by
    apply hpts; fin_cases i <;> simp [q,cubeCorners]
  have hsum : ∑ i, (C (p i)*a-C (q i)*a) = 0 := calc
    _ = thirdDiff C n u v w * a := by simp [Fin.sum_univ_succ,p,q,thirdDiff]; ring
    _ = 0 := by rw [hdeg,zero_mul]
  have hy : thirdDiff y n u v w = ∑ i, (y (p i) - y (q i)) := by
    simp [Fin.sum_univ_succ,p,q,thirdDiff]; abel
  rw [hy]
  simpa only [card_univ,Fintype.card_fin] using sum_pairSub_mem_vertFiber univ
    (fun i => (C (p i)*a,y (p i))) (fun i => (C (q i)*a,y (q i)))
    (fun i _ => hp i) (fun i _ => hq i) hsum

end Erdos773.RayHost
