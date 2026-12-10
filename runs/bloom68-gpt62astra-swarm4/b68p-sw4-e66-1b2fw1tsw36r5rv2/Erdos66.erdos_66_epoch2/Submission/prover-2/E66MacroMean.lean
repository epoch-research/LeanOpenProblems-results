import Submission.E66ChartSmooth
import Submission.E66CarryProduct

/-!
# Directed coarse-macro mean, before multiplying by independent shift densities

The count is of original **first sites**, in two full blocks of the larger period.
The two deterministic masks are evaluated at their own tags. No probability,
periodicity of a table, or positivity of a clipped count is assumed here.
-/
noncomputable section
namespace E66MacroMean
open Finset E66Layout E66CarryProduct E66ChartSmooth
open scoped Classical

def coarse (L R : Layout) : Layout := if L.period ≤ R.period then R else L
@[simp] theorem period_coarse (L R : Layout) : (coarse L R).period = max L.period R.period := by
  unfold coarse; split_ifs with h <;> simp [max_def,h]
theorem regular_coarse {L R : Layout} (h : L.Regular) (h' : R.Regular) : (coarse L R).Regular := by
  unfold coarse; split_ifs <;> assumption

/-- `left,right` select the unshifted constraints among `C.links`. A link in
neither set has two free source digits. `flip` means the source uses the wider tag. -/
structure Frame (C : Layout) where
  N : Native
  left : Finset Link
  right : Finset Link
  denL : Link → ℕ → ℕ
  denR : Link → ℕ → ℕ
  low : C.slots
  start_zero : low.val.start = 0
  m : ℕ
  M : ℕ
  mpos : 0 < m
  Mpos : 0 < M
  nested : m ∣ M
  aligned : M ∣ N.guard low.val.bits
  lowRadix : M ∣ low.val.radix
  flip : Bool

namespace Frame
variable {C : Layout} (F : Frame C)
abbrev S (C : Layout) := ↥C.slots
abbrev E (C : Layout) := ↥C.links
abbrev Carr (C : Layout) (κ : ℕ) := Chain C.slots (2*C.half) κ
abbrev Bits (C : Layout) := S C → Bool
abbrev Z (C : Layout) := S C → ℕ × ℕ

def xs (e : E C) : S C := ⟨e.val.xs, mem_union_left _ (mem_image_of_mem _ e.property)⟩
def ys (e : E C) : S C := ⟨e.val.ys, mem_union_right _ (mem_image_of_mem _ e.property)⟩

abbrev modL := if F.flip then F.M else F.m
abbrev modR := if F.flip then F.m else F.M
abbrev p (s : S C) := F.N.prime s.val.bits
abbrev h (s : S C) := F.N.guard s.val.bits
abbrev pe (e : E C) := F.N.prime e.val.bits
abbrev Vec := (s : S C) → Fin (F.p s)
abbrev XY (e : E C) := Fin (F.pe e) × Fin (F.pe e)

/-- Exact natural congruences, i.e., the zero-offset site curves. -/
def test (e : E C) (i j x y x' y' : ℕ) : Prop :=
  (e.val ∈ F.left → F.denL e.val i * y ≡ x^2 [MOD F.pe e]) ∧
  (e.val ∈ F.right → F.denR e.val j * y' ≡ x'^2 [MOD F.pe e])

def physical (a b : ℕ) : Prop := ∀ e : E C,
  F.test e (a % F.modL) (b % F.modR) (F.N.dat e.val.xs a) (F.N.dat e.val.ys a)
    (F.N.dat e.val.xs b) (F.N.dat e.val.ys b)

def raw (n I J : ℕ) := ((macroSources C.period n I J).filter fun a => F.physical a (n-a)).card

def observed (z : Z C) : Prop := ∀ e : E C,
  F.test e ((z F.low).1 % F.modL) ((z F.low).2 % F.modR)
    (E66Slot.data (F.h (xs e)) (F.pe e) (z (xs e)).1) (E66Slot.data (F.h (ys e)) (F.pe e) (z (ys e)).1)
    (E66Slot.data (F.h (xs e)) (F.pe e) (z (xs e)).2) (E66Slot.data (F.h (ys e)) (F.pe e) (z (ys e)).2)

theorem observed_readings (a b : ℕ) : F.observed (readings C.slots (a,b)) ↔ F.physical a b := by
  have lo (a d : ℕ) (hd : d ∣ F.low.val.radix) : F.low.val.value a % d = a % d := by
    rw [Slot.value,F.start_zero,pow_zero,Nat.div_one,Nat.mod_mod_of_dvd _ hd]
  have hL : F.modL ∣ F.low.val.radix := by cases hf : F.flip <;> simp [modL,hf,F.lowRadix,F.nested.trans F.lowRadix]
  have hR : F.modR ∣ F.low.val.radix := by cases hf : F.flip <;> simp [modR,hf,F.lowRadix,F.nested.trans F.lowRadix]
  simp only [observed,readings,lo a _ hL,lo b _ hR]; rfl

variable {κ : ℕ}
def allPairs (D : ℕ) (c : Carr C κ) : Finset (Z C) := Fintype.piFinset (localPairs D c)

/-- Expand the original count using the two physical digits as joint observations. -/
theorem raw_eq_outer (hC : C.Regular) {n I J D : ℕ} (hD : D < C.period)
    (hn : n = D + C.period*(I+J+κ)) : F.raw n I J =
      ∑ c : Carr C κ, ((allPairs D c).filter F.observed).card := by
  classical
  have h0 := layout_macro_sum_filter_labels hC hD hn (fun (_ : S C) (v : ℕ × ℕ) => v)
    F.observed (fun _ _ => (1:ℕ))
  simp only [prod_const_one, sum_const, nsmul_eq_mul, mul_one, Nat.cast_id, observed_readings] at h0
  rw [raw,h0]
  apply sum_congr rfl; intro c _
  have hm : menus (localPairs D c) (fun _ v => v) = allPairs D c := by simp [menus,allPairs]
  rw [hm]; apply Eq.trans _ (card_eq_sum_ones _).symm
  apply sum_congr rfl; intro z hz
  have hz' := Fintype.mem_piFinset.mp (mem_filter.mp hz).1
  apply prod_eq_one; intro s _
  simp [filter_eq', hz' s]

def upper (D : ℕ) (c : Carr C κ) (s : S C) := s.val.value D + s.val.radix*(c.val (stopAt _ s)).val
def cin (c : Carr C κ) (s : S C) := (c.val (startAt _ s)).val
def Valid (D : ℕ) (c : Carr C κ) := ∀ s, cin c s ≤ upper D c s
def total (D : ℕ) (c : Carr C κ) (s : S C) := upper D c s - cin c s

theorem local_valid {D : ℕ} {c : Carr C κ} (hc : Valid D c) (s : S C) :
    localPairs D c s = E66Slot.pairs s.val.radix (total D c s) := by
  have hs := hc s
  unfold cin upper at hs
  unfold localPairs; rw [E66Slot.carryPairs_eq, if_pos hs]; rfl

theorem empty_invalid {D : ℕ} {c : Carr C κ} (hc : ¬Valid D c) : allPairs D c = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr; intro z hz; apply hc; intro s
  have hu := (mem_localPairs.mp (Fintype.mem_piFinset.mp hz s)).2.2
  unfold cin upper; omega

abbrev rows (T : S C → ℕ) (b : Bits C) (s : S C) := Row.ofNative F.N s.val (T s) (b s)
def small (T : S C → ℕ) (k : Fin F.M) := E66Slot.reflectDigit F.m (T F.low) k.val
def tagL (T : S C → ℕ) (k : Fin F.M) := if F.flip then k.val else F.small T k
def tagR (T : S C → ℕ) (k : Fin F.M) := if F.flip then F.small T k else k.val

def tags (T : S C → ℕ) (b : Bits C) (k : Fin F.M) : Tags (F.rows T b F.low) :=
  ⟨F.m,F.M,F.small T k,k.val,F.nested,F.aligned,E66Slot.reflectDigit_lt F.mpos ..,k.isLt,
    E66Slot.reflectDigit_add F.mpos ..⟩

def gates (T : S C → ℕ) (b : Bits C) (k : Fin F.M) := lowGates (F.rows T b) F.low (F.tags T b k) F.flip

def other (T : S C → ℕ) (b : Bits C) (s : S C) (x : Fin (F.p s)) : ℕ :=
  E66Slot.digitTarget (F.h s) (F.p s) (T s) (b s) x.val

/-- Actual native source fiber in two digits for one link, after forcing the partner. -/
def fiber (T : S C → ℕ) (b : Bits C) (k : Fin F.M) (e : E C) : Finset (F.XY e) :=
  univ.filter fun v => F.test e (F.tagL T k) (F.tagR T k) v.1.val v.2.val
    (F.other T b (xs e) v.1) (F.other T b (ys e) v.2)

def splitDigits (x : F.Vec) (e : E C) : F.XY e := (x (xs e), x (ys e))
def kernel (T : S C → ℕ) (b : Bits C) (k : Fin F.M) : Finset F.Vec :=
  univ.filter fun x => ∀ e, F.splitDigits x e ∈ F.fiber T b k e

theorem prod_slots {R : Type*} [CommMonoid R] (hC : C.Regular) (g : Slot → R) :
    (∏ s : S C, g s.val) = ∏ e : E C, g e.val.xs * g e.val.ys := by
  simp only [prod_mul_distrib,prod_coe_sort]
  rw [Layout.slots, prod_union hC.disjoint_slots]
  rw [Layout.xslots, Layout.yslots, prod_image hC.xmono, prod_image hC.ymono]
  rw [prod_coe_sort C.links (fun e => g e.xs), prod_coe_sort C.links (fun e => g e.ys)]

theorem split_bijective (hC : C.Regular) : Function.Bijective F.splitDigits := by
  apply (Fintype.bijective_iff_injective_and_card _).2
  constructor
  · intro x y he; funext s
    obtain ⟨s,hs⟩ := s
    rcases mem_union.mp hs with hx|hy
    · obtain ⟨e,he',rfl⟩ := mem_image.mp hx
      exact congrArg Prod.fst (congrFun he ⟨e,he'⟩)
    · obtain ⟨e,he',rfl⟩ := mem_image.mp hy
      exact congrArg Prod.snd (congrFun he ⟨e,he'⟩)
  · simp only [Vec,XY,Fintype.card_pi,Fintype.card_prod,Fintype.card_fin]
    exact prod_slots hC (fun s => F.N.prime s.bits)

def fiberProduct (T : S C → ℕ) (b : Bits C) (k : Fin F.M) := ∏ e : E C, (F.fiber T b k e).card

theorem card_kernel (hC : C.Regular) (T : S C → ℕ) (b : Bits C) (k : Fin F.M) :
    (F.kernel T b k).card = F.fiberProduct T b k := by
  classical
  let f := Equiv.ofBijective F.splitDigits (F.split_bijective hC)
  have h : (F.kernel T b k).map f.toEmbedding = Fintype.piFinset (F.fiber T b k) := by
    ext y; obtain ⟨x,rfl⟩ := f.surjective y
    simp [kernel,Fintype.mem_piFinset,f]
  rw [← card_map (f := f.toEmbedding),h,Fintype.card_piFinset]; rfl

def borrowOf (T : S C → ℕ) (z : Z C) (s : S C) := decide (T s % F.h s < E66Slot.pad (F.h s) (z s).1)
def wide (v w : ℕ) : Fin F.M := ⟨(if F.flip then v else w) % F.M, Nat.mod_lt _ F.Mpos⟩
def index (T : S C → ℕ) (z : Z C) := (F.borrowOf T z, F.wide (z F.low).1 (z F.low).2)
def read (z : Z C) : F.Vec := fun s => ⟨E66Slot.data (F.h s) (F.p s) (z s).1, Nat.mod_lt _ (F.N.isPrime _).pos⟩

private theorem reflected {v w T k : ℕ} (hs : v+w=T) (hk : w % F.M=k) :
    v % F.m = E66Slot.reflectDigit F.m T k := by
  apply (E66Slot.mod_eq_reflectDigit_iff F.mpos).2
  rw [←hs,←hk]; exact ((Nat.mod_modEq w F.M).of_dvd F.nested).add_left v

theorem tag_values {T : S C → ℕ} {v w : ℕ} {k : Fin F.M} (hs : v+w=T F.low) (hk : F.wide v w=k) :
    v % F.modL = F.tagL T k ∧ w % F.modR = F.tagR T k := by
  have he := congrArg Fin.val hk
  cases hf : F.flip <;> simp only [wide,hf,Bool.false_eq_true,if_false,if_true] at he
  · simpa [modL,modR,tagL,tagR,small,hf] using And.intro (F.reflected hs he) he
  · simpa [modL,modR,tagL,tagR,small,hf] using And.intro he (F.reflected ((Nat.add_comm _ _).trans hs) he)

private theorem pad_bit (T : S C → ℕ) (z : Z C) (s : S C) (b : Bits C) :
    E66Slot.pad (F.h s) (z s).1 ∈ (F.rows T b s).pads ↔ F.borrowOf T z s = b s := by
  change _ ∈ E66Slot.pads (F.h s) (T s) (b s) ↔ _
  have hu : E66Slot.pad (F.h s) (z s).1 < F.h s := Nat.mod_lt _ (F.N.guard_pos _)
  rw [E66Slot.mem_pads (F.N.guard_pos _), and_iff_right hu]
  cases hb : b s <;> by_cases he : T s % F.h s < E66Slot.pad (F.h s) (z s).1 <;>
    simp [E66Slot.borrow,borrowOf,he]

private theorem low_gate {T : S C → ℕ} (b : Bits C) (k : Fin F.M) (v w : ℕ) (hs : v+w=T F.low) :
    E66Slot.pad (F.h F.low) v ∈ (F.gates T b k F.low).U ↔
      E66Slot.pad (F.h F.low) v ∈ (F.rows T b F.low).pads ∧ F.wide v w=k := by
  unfold gates lowGates; rw [Function.update_self]
  change _ ∈ (F.tags T b k).restrict F.flip _ ↔ _
  erw [(F.tags T b k).pair_iff F.flip _ hs]
  apply and_congr_right; intro _
  constructor
  · intro h; apply Fin.ext
    cases hf : F.flip <;> simp [hf,wide,tags] at h ⊢
    · exact h.2
    · exact h.1
  · intro h; have ht := F.tag_values hs h
    cases hf : F.flip <;> simpa [hf,tags,modL,modR,tagL,tagR] using ht

private def chartPairs (T : S C → ℕ) (b : Bits C) (k : Fin F.M) : Finset (Z C) :=
  Fintype.piFinset fun s => menu (F.rows T b s) (F.gates T b k s).U

private theorem mem_chart {D : ℕ} {c : Carr C κ} (hc : Valid D c) (b : Bits C) (k : Fin F.M) (z : Z C) :
    z ∈ F.chartPairs (total D c) b k ↔ z ∈ allPairs D c ∧ F.index (total D c) z = (b,k) := by
  let T := total D c
  have hp (s : S C) : localPairs D c s = E66Slot.pairs (F.rows T b s).W (F.rows T b s).T := local_valid hc s
  have hi (s : S C) (hs : s ≠ F.low) : (F.gates T b k s).U = (F.rows T b s).pads := by
    unfold gates lowGates; rw [Function.update_of_ne hs]; rfl
  change z ∈ F.chartPairs T b k ↔ z ∈ allPairs D c ∧ F.index T z = (b,k)
  simp only [chartPairs,allPairs,Fintype.mem_piFinset,menu,mem_filter,forall_and, hp]
  apply and_congr_right; intro h
  have hl := F.low_gate (T := T) b k _ _ (E66Slot.mem_pairs.mp (h F.low)).2.2
  simp only [index,Prod.mk.injEq,funext_iff]
  constructor
  · intro g; have h0 := hl.mp (g F.low)
    refine ⟨fun s => (F.pad_bit T z s b).mp ?_,h0.2⟩
    by_cases hs : s=F.low
    · subst s; exact h0.1
    · have hgs := g s; rw [hi s hs] at hgs; exact hgs
  · rintro ⟨hg,hk⟩ s
    have hh := (F.pad_bit T z s b).mpr (hg s)
    by_cases hs : s=F.low
    · subst s; exact hl.mpr ⟨hh,hk⟩
    · rwa [hi s hs]

/-- On the actual menu, the partner data are forced by the physical borrow.
This identifies the mask, not merely its cardinality. -/
private theorem read_mem_kernel {D : ℕ} {c : Carr C κ} (hc : Valid D c) (b : Bits C) (k : Fin F.M)
    {z : Z C} (hz : z ∈ F.chartPairs (total D c) b k) :
    F.read z ∈ F.kernel (total D c) b k ↔ F.observed z := by
  let T := total D c
  have hm := (F.mem_chart hc b k z).mp hz
  have hl := Fintype.mem_piFinset.mp hm.1 F.low
  rw [local_valid hc F.low] at hl
  have hk : F.wide (z F.low).1 (z F.low).2 = k := congrArg Prod.snd hm.2
  have ht := F.tag_values (E66Slot.mem_pairs.mp hl).2.2 hk
  have partner (s : S C) : E66Slot.data (F.h s) (F.p s) (z s).2 = F.other T b s (F.read z s) :=
    read_partner (F.gates T b k s).subset_pads (Fintype.mem_piFinset.mp hz s)
  change F.read z ∈ F.kernel T b k ↔ _
  simp only [kernel,mem_filter,mem_univ,true_and,fiber,splitDigits,observed,ht.1,ht.2]
  simp only [← partner]; rfl

def mass (T : S C → ℕ) (b : Bits C) (k : Fin F.M) :=
  admitted (F.rows T b) (fun s => (F.gates T b k s).U) (F.kernel T b k)

theorem partition_outer {D : ℕ} {c : Carr C κ} (hc : Valid D c) :
    ((allPairs D c).filter F.observed).card = ∑ b : Bits C, ∑ k : Fin F.M, F.mass (total D c) b k := by
  classical
  let T := total D c
  have he := card_eq_sum_card_fiberwise (s := (allPairs D c).filter F.observed) (t := univ)
    (f := F.index T) (fun _ _ => mem_univ _)
  rw [he,Fintype.sum_prod_type]
  apply sum_congr rfl; intro b _; apply sum_congr rfl; intro k _
  unfold mass
  erw [admitted_eq_card (F.rows T b) _ (fun s => (F.gates T b k s).subset_pads)]
  apply congrArg card; ext z
  change _ ↔ z ∈ (F.chartPairs T b k).filter (fun z => F.read z ∈ F.kernel T b k)
  simp only [mem_filter]
  constructor
  · rintro ⟨⟨hz,hp⟩,hi⟩
    have hm := (F.mem_chart hc b k z).mpr ⟨hz,hi⟩
    exact ⟨hm,(F.read_mem_kernel hc b k hm).mpr hp⟩
  · rintro ⟨hm,hp⟩; have he' := (F.mem_chart hc b k z).mp hm
    exact ⟨⟨he'.1,(F.read_mem_kernel hc b k hm).mp hp⟩,he'.2⟩

theorem raw_eq_charts (hC : C.Regular) {n I J D : ℕ} (hD : D < C.period)
    (hn : n = D + C.period*(I+J+κ)) : F.raw n I J =
      ∑ c : Carr C κ with Valid D c, ∑ b : Bits C, ∑ k : Fin F.M, F.mass (total D c) b k := by
  rw [F.raw_eq_outer hC hD hn,sum_filter]; apply sum_congr rfl; intro c _
  by_cases hc : Valid D c
  · rw [if_pos hc]; exact F.partition_outer hc
  · simp [hc,empty_invalid hc]

/-- The exact *ordinary* slope sums, simultaneously on all doubly tested links.
One-sided and absent equations need no slope-sum coordinate. -/
def slopeSums (T : S C → ℕ) (k : Fin F.M) (e : E C) : ℕ :=
  if e.val ∈ F.left ∧ e.val ∈ F.right then F.denL e.val (F.tagL T k) + F.denR e.val (F.tagR T k) else 0

def cells (T : S C → ℕ) := univ.image (F.slopeSums T)
def cell (T : S C → ℕ) (u : E C → ℕ) := univ.filter fun k => F.slopeSums T k = u

theorem sum_cells {R : Type*} [AddCommMonoid R] (T : S C → ℕ) (g : Fin F.M → R) :
    ∑ u ∈ F.cells T, ∑ k ∈ F.cell T u, g k = ∑ k, g k :=
  sum_fiberwise_of_maps_to (fun _ hk => mem_image_of_mem _ hk) g

theorem raw_eq_cells (hC : C.Regular) {n I J D : ℕ} (hD : D < C.period)
    (hn : n = D + C.period*(I+J+κ)) : F.raw n I J =
      ∑ c : Carr C κ with Valid D c, ∑ b : Bits C, ∑ u ∈ F.cells (total D c),
        ∑ k ∈ F.cell (total D c) u, F.mass (total D c) b k := by
  simp only [sum_cells, F.raw_eq_charts hC hD hn]

/-- Nominal source-fiber cardinal: `1,p,p,p²` for both, left, right, neither. -/
def free (e : E C) : ℝ := (if e.val ∈ F.left then 1 else (F.pe e : ℝ)) *
    (if e.val ∈ F.right then 1 else (F.pe e : ℝ))
def base : ℝ := ∏ e : E C, F.free e
def ambient : ℝ := ∏ s : S C, (F.p s : ℝ)
def density : ℝ := F.base / F.ambient

theorem ambient_pos : 0 < F.ambient := prod_pos fun s _ => Nat.cast_pos.mpr (F.N.isPrime s.val.bits).pos

theorem base_nonneg : 0 ≤ F.base := by
  apply prod_nonneg; intro e _; unfold free; split_ifs <;> positivity

theorem density_product (hC : C.Regular) : F.density = ∏ e : E C,
    (if e.val ∈ F.left then (F.pe e : ℝ)⁻¹ else 1) * (if e.val ∈ F.right then (F.pe e : ℝ)⁻¹ else 1) := by
  have hA := prod_slots hC (fun s => (F.N.prime s.bits : ℝ))
  change F.ambient = ∏ e : E C, (F.pe e : ℝ) * F.pe e at hA
  rw [density,base,hA,← prod_div_distrib]; apply prod_congr rfl; intro e _
  have hne : (F.pe e : ℝ) ≠ 0 := (Nat.cast_pos.mpr (F.N.isPrime _).pos).ne'
  unfold free; split_ifs <;> field_simp

/-- Only native arithmetic is external: for each exact-slope cell take the discrepancy
of the **sum** over its labels, then sum absolute discrepancies. The error unit is
`M * ∏ F_e`, not a relative error on each short cell or on a clipped interval. -/
def CellBound (T : S C → ℕ) (b : Bits C) (δ : ℝ) : Prop :=
  ∑ u ∈ F.cells T, |∑ k ∈ F.cell T u, ((F.fiberProduct T b k : ℝ) - F.base)| ≤ δ * F.M * F.base

theorem free_pos (e : E C) : 0 < F.free e := by
  have hp : 0 < (F.pe e : ℝ) := Nat.cast_pos.mpr (F.N.isPrime _).pos
  unfold free; split_ifs <;> positivity

def relative (T : S C → ℕ) (b : Bits C) (k : Fin F.M) : ℝ :=
  ∏ e : E C, (F.fiber T b k e).card / F.free e

/-- A usable per-cell input in relative units. An additive discrepancy budget
on short or empty cells is enough; no division by `#cell` is involved. -/
theorem cellBound_of_relative {T : S C → ℕ} {b : Bits C} {δ : ℝ} (err : (E C → ℕ) → ℝ)
    (he : ∀ u ∈ F.cells T, |∑ k ∈ F.cell T u, (F.relative T b k-1)| ≤ err u)
    (hs : ∑ u ∈ F.cells T, err u ≤ δ * F.M) : F.CellBound T b δ := by
  have hB : 0 < F.base := prod_pos fun e _ => F.free_pos e
  have hrel (k : Fin F.M) : (F.fiberProduct T b k : ℝ) - F.base = (F.relative T b k-1) * F.base := by
    rw [relative,prod_div_distrib]; change _ = ((∏ e, ((F.fiber T b k e).card : ℝ))/F.base - 1)*F.base
    rw [fiberProduct,Nat.cast_prod,sub_mul,div_mul_cancel₀ _ hB.ne', one_mul]
  unfold CellBound
  simp_rw [hrel,←sum_mul,abs_mul,abs_of_pos hB]
  rw [←sum_mul]; exact mul_le_mul_of_nonneg_right ((sum_le_sum he).trans hs) hB.le

theorem fiber_sum_bound {T : S C → ℕ} {b : Bits C} {δ : ℝ} (hd : F.CellBound T b δ) :
    |(∑ k : Fin F.M, (F.fiberProduct T b k : ℝ)) - F.M * F.base| ≤ δ * F.M * F.base := by
  have he := F.sum_cells T (fun k => (F.fiberProduct T b k : ℝ) - F.base)
  rw [sum_sub_distrib] at he
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at he
  rw [←he]; exact (abs_sum_le_sum_abs ..).trans hd

def chartMain (T : S C → ℕ) (b : Bits C) := main (F.rows T b) (fun s => (F.rows T b s).pads.card)
def smoothRate (H : ℝ) := ((∑ s : S C, ((F.h s * F.p s : ℕ) : ℝ) / s.val.radix) + (F.M : ℝ)/F.h F.low) *
  (1+1/H)^C.slots.card
def Widths (H : ℝ) : Prop := ∀ s : S C, H * ((F.h s * F.p s : ℕ) : ℝ) ≤ s.val.radix

theorem main_nonneg (T : S C → ℕ) (b : Bits C) : 0 ≤ F.chartMain T b := by
  unfold chartMain main Row.avg; positivity

theorem rate_nonneg {H : ℝ} (hH : 0 < H) : 0 ≤ F.smoothRate H := by unfold smoothRate; positivity

private theorem scale_le (hC : C.Regular) (T : S C → ℕ) (b : Bits C) :
    lowScale (F.rows T b) F.low F.M ≤ ((C.period : ℝ) / F.ambient) / F.M := by
  have hp : (∏ s : S C, ((F.rows T b s).W : ℝ) / (F.rows T b s).p) = C.period / F.ambient := by
    rw [prod_div_distrib]; congr 1; exact_mod_cast prod_radices hC.slots_tiling
  rw [lowScale,hp]; apply mul_le_of_le_one_right (div_nonneg (div_nonneg (Nat.cast_nonneg _) F.ambient_pos.le) (Nat.cast_nonneg _))
  apply prod_le_one (fun _ _ => by positivity); intro s _
  apply (div_le_one (Nat.cast_pos.mpr (F.rows T b s).hpos)).2
  have hp' := E66Slot.nu_partition (F.N.guard_pos s.val.bits) (T := T s)
  change (↑((E66Slot.pads _ _ _).card) : ℝ) ≤ F.h s
  rw [E66Slot.card_pads]; apply Nat.cast_le.mpr
  change E66Slot.nu (F.h s) (T s) (b s) ≤ F.h s
  change E66Slot.nu (F.h s) (T s) false + E66Slot.nu (F.h s) (T s) true = F.h s at hp'
  cases b s <;> omega

/-- Full smoothing error per label from `admitted_lowTag` applied to our actual
cartesian native kernel. In particular **zero** length and zero tagged gates are legal. -/
theorem tag_estimate (hC : C.Regular) (T : S C → ℕ) (b : Bits C) (k : Fin F.M) {H : ℝ}
    (hH : 0 < H) (hw : F.Widths H) :
    |(F.mass T b k : ℝ) - F.fiberProduct T b k * (F.chartMain T b / F.M)| ≤
      F.fiberProduct T b k * (F.smoothRate H * (((C.period : ℝ) / F.ambient) / F.M)) := by
  have he := admitted_lowTag F.low (F.tags T b k) F.flip (F.kernel T b k) hH hw
  change |(F.mass T b k : ℝ) - (F.kernel T b k).card * (F.chartMain T b/F.M)| ≤
    (F.kernel T b k).card * ((_ + _) * (1+1/H)^Fintype.card (S C) * lowScale (F.rows T b) F.low F.M) at he
  rw [F.card_kernel hC, Fintype.card_coe] at he
  exact he.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (F.scale_le hC T b) (F.rate_nonneg hH)) (Nat.cast_nonneg _))

private theorem abs_sum_sub {ι : Type*} (A : Finset ι) (f g u : ι → ℝ) (h : ∀ i ∈ A, |f i-g i| ≤ u i) :
    |(∑ i ∈ A, f i) - ∑ i ∈ A, g i| ≤ ∑ i ∈ A, u i := by
  rw [← sum_sub_distrib]; exact (abs_sum_le_sum_abs ..).trans (sum_le_sum h)

/-- Error paid per carry/borrow chart; the native sum upper bound already
controls the positive smoothing charge (no individual root maximum is needed). -/
def smoothCharge (δ H : ℝ) := (1+δ) * F.smoothRate H * ((C.period : ℝ)*F.density)

theorem chart_estimate (hC : C.Regular) (T : S C → ℕ) (b : Bits C) {δ H : ℝ}
    (hd : F.CellBound T b δ) (hH : 0 < H) (hw : F.Widths H) :
    |(∑ k : Fin F.M, (F.mass T b k : ℝ)) - F.base * F.chartMain T b| ≤
      F.smoothCharge δ H + δ * (F.base * F.chartMain T b) := by
  let g (k : Fin F.M) : ℝ := F.fiberProduct T b k
  let m := F.chartMain T b
  let s := F.smoothRate H * (((C.period : ℝ)/F.ambient)/F.M)
  have hs : 0 ≤ s := mul_nonneg (F.rate_nonneg hH) (div_nonneg (div_nonneg (Nat.cast_nonneg _) F.ambient_pos.le) (Nat.cast_nonneg _))
  have hm : 0 ≤ m := F.main_nonneg T b
  have hM : (F.M : ℝ) ≠ 0 := (Nat.cast_pos.mpr F.Mpos).ne'
  have hsum : |(∑ k, g k) - F.M * F.base| ≤ δ * F.M * F.base := F.fiber_sum_bound hd
  have hup : (∑ k, g k) ≤ (1+δ)*F.M*F.base := by linarith only [(abs_le.mp hsum).2]
  have hr := abs_sum_sub univ (fun k => (F.mass T b k : ℝ)) (fun k => g k * (m/F.M))
    (fun k => g k * s) (fun k _ => F.tag_estimate hC T b k hH hw)
  rw [←sum_mul, ←sum_mul] at hr
  have h1 := hr.trans (mul_le_mul_of_nonneg_right hup hs)
  have h2 := mul_le_mul_of_nonneg_right hsum (div_nonneg hm (Nat.cast_nonneg F.M))
  have hscale : |(∑ k, g k)*(m/F.M) - F.base * m| ≤ δ*(F.base*m) := by
    calc
      _ = |((∑ k,g k) - F.M*F.base) * (m/F.M)| := by congr 1; field_simp
      _ = |(∑ k,g k) - F.M*F.base| * (m/F.M) := by rw [abs_mul,abs_of_nonneg (div_nonneg hm (Nat.cast_nonneg F.M))]
      _ ≤ _ := h2
      _ = _ := by field_simp
  have endpt : (1+δ)*F.M*F.base*s = F.smoothCharge δ H := by
    dsimp [s,smoothCharge,density]; field_simp
  rw [endpt] at h1
  exact (abs_sub_le _ ((∑ k,g k)*(m/F.M)) _).trans (add_le_add h1 hscale)

/-- All inner borrow masses add back to the literal product of clipped slot lengths
in units of the native digit space. There is no normalization by a clipped length. -/
theorem sum_chartMain (T : S C → ℕ) :
    ∑ b : Bits C, F.chartMain T b = (∏ s : S C, ((E66Slot.sources s.val.radix (T s)).card : ℝ)) / F.ambient := by
  let v (s : S C) : ℝ := (E66Slot.sources s.val.radix (T s)).card
  let g (s : S C) (d : Bool) := (E66Slot.nu (F.h s) (T s) d : ℝ) * (v s / ((F.h s : ℝ)*F.p s))
  calc
    _ = ∑ b : Bits C, ∏ s, g s (b s) := by
      simp only [chartMain, main, rows, Row.ofNative, Row.pads, E66Slot.card_pads, Row.avg, Row.V, Row.q, Nat.cast_mul, g, v, p, h]
    _ = ∏ s, ∑ d, g s d := (Fintype.prod_sum g).symm
    _ = ∏ s : S C, v s / F.p s := by
      apply prod_congr rfl; intro s _
      have hp : (E66Slot.nu (F.h s) (T s) true : ℝ) + E66Slot.nu (F.h s) (T s) false = F.h s := by
        rw [add_comm]; exact_mod_cast E66Slot.nu_partition (F.N.guard_pos _)
      have hh : (F.h s : ℝ) ≠ 0 := (Nat.cast_pos.mpr (F.N.guard_pos _)).ne'
      rw [Fintype.sum_bool]; dsimp only [g]; rw [←add_mul,hp]; field_simp
    _ = _ := prod_div_distrib ..

private theorem sum_valid_prod (hC : C.Regular) {D : ℕ} (hD : D < C.period) :
    ∑ c : Carr C κ with Valid D c, ∏ s : S C, (localPairs D c s).card = V C.period D κ := by
  have he : (∑ c : Carr C κ, ∏ s : S C, (localPairs D c s).card) = V C.period D κ :=
    sum_prod_card hC.slots_tiling hD κ
  rw [←he,sum_filter]; apply sum_congr rfl; intro c _
  by_cases hc : Valid D c
  · simp [hc]
  · rw [if_neg hc,←Fintype.card_piFinset]; exact (congrArg card (empty_invalid hc)).symm

theorem sum_nominal (hC : C.Regular) {D : ℕ} (hD : D < C.period) :
    ∑ c : Carr C κ with Valid D c, ∑ b : Bits C, F.base * F.chartMain (total D c) b =
      (V C.period D κ : ℝ) * F.density := by
  calc
    _ = ∑ c : Carr C κ with Valid D c, (↑(∏ s : S C, (localPairs D c s).card) : ℝ) * F.density := by
      apply sum_congr rfl; intro c hc
      rw [←mul_sum,F.sum_chartMain,Nat.cast_prod,density]
      simp only [local_valid (mem_filter.mp hc).2, E66Slot.card_pairs]; ring
    _ = _ := by rw [←sum_mul,←Nat.cast_sum,sum_valid_prod hC hD]

def nCharts (C : Layout) (κ D : ℕ) := (univ.filter (Valid (C := C) (κ := κ) D)).card * 2^C.slots.card

/-- Finite count-to-nominal inequality on one ordinary macro pose. It retains
`δ V ρ` for the label-average error, even at an empty top-carry pose. -/
theorem raw_estimate (hC : C.Regular) {n I J D : ℕ} (hD : D < C.period)
    (hn : n = D + C.period*(I+J+κ)) {δ H : ℝ} (hH : 0 < H) (hw : F.Widths H)
    (hd : ∀ c : Carr C κ, Valid D c → ∀ b : Bits C, F.CellBound (total D c) b δ) :
    |(F.raw n I J : ℝ) - V C.period D κ * F.density| ≤
      nCharts C κ D * F.smoothCharge δ H + δ * (V C.period D κ * F.density) := by
  let A := univ.filter (Valid (C := C) (κ := κ) D)
  let f (c : Carr C κ) (b : Bits C) := ∑ k : Fin F.M, (F.mass (total D c) b k : ℝ)
  let m (c : Carr C κ) (b : Bits C) := F.base * F.chartMain (total D c) b
  have hbits : Fintype.card (Bits C) = 2^C.slots.card := by simp [Bits,S]
  have hf : (F.raw n I J : ℝ) = ∑ c ∈ A, ∑ b, f c b := by
    rw [F.raw_eq_charts hC hD hn]; simp only [Nat.cast_sum]; rfl
  have hm : (∑ c ∈ A, ∑ b, m c b) = V C.period D κ * F.density := F.sum_nominal hC hD
  have hc (c) (hc : c ∈ A) : |(∑ b, f c b) - ∑ b, m c b| ≤
      (2:ℝ)^C.slots.card * F.smoothCharge δ H + δ * ∑ b, m c b := by
    have he := abs_sum_sub univ (f c) (m c) (fun b => F.smoothCharge δ H + δ * m c b)
      (fun b _ => F.chart_estimate hC _ b (hd c (mem_filter.mp hc).2 b) hH hw)
    simpa only [sum_add_distrib,sum_const,card_univ,hbits,nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,←mul_sum] using he
  have he := abs_sum_sub A _ _ _ hc
  simp only [sum_add_distrib, sum_const,nsmul_eq_mul,←mul_sum,←hf,hm] at he
  simpa only [nCharts,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_assoc,A] using he

/-- A dimension-only upper bound; no charge per possible *value* of a slot,
per macro index, or per number of slope-sum cells. -/
theorem nCharts_le : ∀ D, nCharts C κ D ≤ 2^(2*C.slots.card+2) * 2^C.slots.card := by
  intro D; apply Nat.mul_le_mul_right
  have h1 := card_le_card (filter_subset (Valid (C := C) (κ := κ) D) univ)
  rw [card_univ] at h1
  have h2 := Fintype.card_subtype_le (fun c : Boundary C.slots (2*C.half) → Fin 2 =>
    c (bottom _ _) = 0 ∧ (c (top _ _)).val=κ)
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] at h2
  refine (h1.trans h2).trans (Nat.pow_le_pow_right (by decide) ?_)
  unfold boundaries
  have hu := card_union_le (C.slots.image Slot.start) (C.slots.image Slot.stop)
  have h₁ := card_image_le (s := C.slots) (f := Slot.start)
  have h₂ := card_image_le (s := C.slots) (f := Slot.stop)
  have h₃ := card_insert_le (2*C.half) (C.slots.image Slot.start ∪ C.slots.image Slot.stop)
  have h₄ := card_insert_le 0 (insert (2*C.half) (C.slots.image Slot.start ∪ C.slots.image Slot.stop))
  omega

def budget (δ H : ℝ) := δ + (2:ℝ)^(2*C.slots.card+2) * 2^C.slots.card * (1+δ) * F.smoothRate H

/-- `η P* ∏ densities` on the full period scale, **not** `η V ∏ densities`.
`C` may in particular be `coarse old new`. The two top carries may be summed
using `E66CarryProduct.V_add`. -/
theorem macroMean (hC : C.Regular) {n I J D : ℕ} (hD : D < C.period)
    (hn : n = D + C.period*(I+J+κ)) {δ H η : ℝ} (hδ : 0 ≤ δ) (hH : 0 < H) (hw : F.Widths H)
    (hd : ∀ c : Carr C κ, Valid D c → ∀ b : Bits C, F.CellBound (total D c) b δ)
    (hη : F.budget δ H ≤ η) :
    |(F.raw n I J : ℝ) - V C.period D κ * F.density| ≤ η * C.period * F.density := by
  have hρ := div_nonneg F.base_nonneg F.ambient_pos.le
  change 0 ≤ F.density at hρ
  have hV : (V C.period D κ : ℝ) ≤ C.period := by
    exact_mod_cast (show V C.period D κ ≤ C.period by simp only [V,E66Slot.card_sources]; omega)
  have hc : (nCharts C κ D : ℝ) ≤ (2:ℝ)^(2*C.slots.card+2) * 2^C.slots.card := by exact_mod_cast nCharts_le D
  have hcharge : 0 ≤ F.smoothCharge δ H := by unfold smoothCharge; positivity [F.rate_nonneg hH]
  apply (F.raw_estimate hC hD hn hH hw hd).trans
  calc
    _ ≤ ((2:ℝ)^(2*C.slots.card+2) * 2^C.slots.card) * F.smoothCharge δ H + δ * (C.period * F.density) := by
      exact add_le_add (mul_le_mul_of_nonneg_right hc hcharge)
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hV hρ) hδ)
    _ = F.budget δ H * C.period * F.density := by unfold smoothCharge budget; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hη (Nat.cast_nonneg _)) hρ

/-- Price the independent, already-integrated constraints by a nonnegative
constant on this directed case. Only the deterministic masks enter the chart count. -/
theorem macroMean_scaled (hC : C.Regular) {n I J D : ℕ} (hD : D < C.period)
    (hn : n = D + C.period*(I+J+κ)) {δ H η : ℝ} (hδ : 0 ≤ δ) (hH : 0 < H) (hw : F.Widths H)
    (hd : ∀ c : Carr C κ, Valid D c → ∀ b : Bits C, F.CellBound (total D c) b δ)
    (hη : F.budget δ H ≤ η) {w : ℝ} (hw₀ : 0 ≤ w) :
    |F.raw n I J*w - V C.period D κ*(F.density*w)| ≤ η*C.period*(F.density*w) := by
  rw [←mul_assoc,←sub_mul,abs_mul,abs_of_nonneg hw₀,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (F.macroMean hC hD hn hδ hH hw hd hη) hw₀

/-- Reunite both top-carry poses for the concrete reflected period used in a
window integral. `n ≥ Q` ensures that ordinary subtraction never saturates. -/
theorem period_estimate (hC : C.Regular) {n : ℕ} (hn : C.period ≤ n) {δ H η : ℝ}
    (hδ : 0 ≤ δ) (hH : 0 < H) (hw : F.Widths H)
    (hd : ∀ κ ≤ 1, ∀ c : Carr C κ, Valid (n%C.period) c → ∀ b : Bits C, F.CellBound (total (n%C.period) c) b δ)
    (hη : F.budget δ H ≤ η) :
    |(∑ a ∈ range C.period, if F.physical a (n-a) then (1:ℝ) else 0) - C.period * F.density| ≤
      2*η * C.period * F.density := by
  let Q := C.period
  let D := n%Q
  let j := n/Q
  have hD : D < Q := Nat.mod_lt _ C.period_pos
  have hj : 1 ≤ j := (Nat.le_div_iff_mul_le C.period_pos).mpr (by simpa using hn)
  have hn0 : n = D + Q*(0+j+0) := by simpa [D,j] using (Nat.mod_add_div n Q).symm
  have hn1 : n = D + Q*(0+(j-1)+1) := by rwa [show 0+(j-1)+1=0+j+0 by omega]
  have he0 := F.macroMean hC hD hn0 hδ hH hw (hd 0 (by decide)) hη
  have he1 := F.macroMean hC hD hn1 hδ hH hw (hd 1 le_rfl) hη
  let f (a : ℕ) : ℝ := if F.physical a (n-a) then 1 else 0
  have hr (j' : ℕ) : (F.raw n 0 j' : ℝ) = ∑ a ∈ macroSources Q n 0 j', f a := (sum_boole ..).symm
  have hsplit : (F.raw n 0 j : ℝ) + F.raw n 0 (j-1) = ∑ a ∈ range Q, f a := by
    have H : n = D + Q*j := by simpa using hn0
    have H' : Q*(j-1)+Q = Q*j := by rw [←Nat.mul_succ, show (j-1).succ = j by omega]
    have h0 : macroSources Q n 0 j = (range Q).filter (· ≤ D) := by
      ext a; simp only [mem_sourcesIn,macroBlock,mem_Ico,mem_filter,mem_range,Nat.mul_zero,Nat.mul_succ]; omega
    have h1 : macroSources Q n 0 (j-1) = (range Q).filter (fun a => ¬ a ≤ D) := by
      ext a; simp only [mem_sourcesIn,macroBlock,mem_Ico,mem_filter,mem_range,Nat.mul_zero,Nat.mul_succ]; omega
    rw [hr,hr,h0,h1]; exact sum_filter_add_sum_filter_not ..
  have hnV : (V Q D 0 : ℝ) + V Q D 1 = Q := by exact_mod_cast V_add Q hD
  have he := (abs_add_le ((F.raw n 0 j : ℝ) - V Q D 0 * F.density) ((F.raw n 0 (j-1) : ℝ) - V Q D 1 * F.density)).trans (add_le_add he0 he1)
  change |(∑ a ∈ range Q, f a) - Q*F.density| ≤ 2*η*Q*F.density
  rw [←hsplit,← hnV,add_mul]
  rw [add_sub_add_comm]; rw [hnV]; linarith only [he]

end Frame

namespace Sites
variable (P : SitePlan) (l r : ℕ)
abbrev grid := coarse (P.layout l) (P.layout r)
abbrev inactive (t : ℕ) := (P.layout t).links \ P.active t

/-- The only geometric alignment data in the actual-site specialization. -/
structure Alignment where
  low : (grid P l r).slots
  low_start : low.val.start = 0
  nested : min (P.tagMod l) (P.tagMod r) ∣ max (P.tagMod l) (P.tagMod r)
  small_pos : 0 < min (P.tagMod l) (P.tagMod r)
  guard : max (P.tagMod l) (P.tagMod r) ∣ P.guard low.val.bits
  radix : max (P.tagMod l) (P.tagMod r) ∣ low.val.radix

variable {P l r} (G : Alignment P l r)
def frame : Frame (grid P l r) where
  N := P.toNative
  left := inactive P l
  right := inactive P r
  denL := P.denom
  denR := P.denom
  low := G.low
  start_zero := G.low_start
  m := min (P.tagMod l) (P.tagMod r)
  M := max (P.tagMod l) (P.tagMod r)
  mpos := G.small_pos
  Mpos := G.small_pos.trans_le (min_le_max ..)
  nested := G.nested
  aligned := G.guard
  lowRadix := G.radix
  flip := decide (P.tagMod r ≤ P.tagMod l)

theorem frame_tags : (frame G).modL = P.tagMod l ∧ (frame G).modR = P.tagMod r := by
  by_cases hh : P.tagMod r ≤ P.tagMod l
  · simp [Frame.modL,Frame.modR,frame,hh]
  · simp [Frame.modL,Frame.modR,frame,hh,min_eq_left (le_of_not_ge hh),max_eq_right (le_of_not_ge hh)]

variable (P) in
def Pass (t a : ℕ) := ∀ e ∈ inactive P t,
  P.denom e (P.tag t a) * P.dat e.ys a ≡ (P.dat e.xs a)^2 [MOD P.prime e.bits]

theorem pass_iff_curves (τ : Shift) (t a : ℕ) : Pass P t a ↔ ∀ e ∈ inactive P t,
    P.curve τ t (P.idx t a) (P.tag t a) e (P.dat e.xs a) (P.dat e.ys a) := by
  unfold Pass; apply forall_congr'; intro e; apply forall_congr'; intro he
  simp [SitePlan.curve,SitePlan.offset,(mem_sdiff.mp he).2]

/-- Explicit structural requirement on the remaining deterministic links. In
particular it holds if every non-common link on either side was integrated out. -/
def Covers (P : SitePlan) (l r : ℕ) := inactive P l ⊆ (grid P l r).links ∧ inactive P r ⊆ (grid P l r).links

theorem physical_iff (hc : Covers P l r) (a b : ℕ) :
    (frame G).physical a b ↔ Pass P l a ∧ Pass P r b := by
  unfold Frame.physical Frame.test; rw [(frame_tags G).1,(frame_tags G).2]
  constructor
  · intro h; exact ⟨fun e he => (h ⟨e,hc.1 he⟩).1 he, fun e he => (h ⟨e,hc.2 he⟩).2 he⟩
  · rintro ⟨h,h'⟩ e; exact ⟨h e.val,h' e.val⟩

variable (P) in
def normFactor (t : ℕ) : ℝ := ∏ e ∈ inactive P t, (P.prime e.bits : ℝ)
variable (P) in
def normalized (t a : ℕ) : ℝ := (if Pass P t a then 1 else 0) * normFactor P t

theorem density_eq (hC : (grid P l r).Regular) (hc : Covers P l r) :
    (frame G).density = (normFactor P l * normFactor P r)⁻¹ := by
  rw [(frame G).density_product hC,prod_mul_distrib]
  let C := grid P l r
  have he (t : ℕ) (ht : inactive P t ⊆ C.links) :
      (∏ e : C.links, if e.val ∈ inactive P t then (P.prime e.val.bits : ℝ)⁻¹ else 1) = (normFactor P t)⁻¹ := by
    rw [prod_coe_sort C.links (fun e => if e ∈ inactive P t then (P.prime e.bits : ℝ)⁻¹ else 1),
      prod_ite_mem, inter_eq_right.mpr ht,prod_inv_distrib]; rfl
  exact (congrArg₂ (·*·) (he l hc.1) (he r hc.2)).trans (mul_inv ..).symm

/-- Direct finite input for the reflected-mask window lemma: both masks on original
sites, in a full period of the larger grid. No assumptions on raw/chart acceptance. -/
theorem range_normalized (hc : Covers P l r) (hl : (P.layout l).Regular) (hr : (P.layout r).Regular)
    {n : ℕ} (hn : max (P.layout l).period (P.layout r).period ≤ n) {δ H η : ℝ}
    (hδ : 0 ≤ δ) (hH : 0 < H) (hw : (frame G).Widths H)
    (hd : ∀ κ ≤ 1, ∀ c : Frame.Carr (grid P l r) κ, Frame.Valid (n%(grid P l r).period) c →
      ∀ b, (frame G).CellBound (Frame.total (n%(grid P l r).period) c) b δ)
    (hη : (frame G).budget δ H ≤ η) :
    let Q := max (P.layout l).period (P.layout r).period
    |(∑ a ∈ range Q, normalized P l a * normalized P r (n-a)) - Q| ≤ 2*η*Q := by
  let C := grid P l r
  have hn' : C.period ≤ n := by simpa [C,grid] using hn
  have hC := regular_coarse hl hr
  have he := (frame G).period_estimate hC hn' hδ hH hw hd hη
  let p := normFactor P l * normFactor P r
  have hp₀ (t) : 0 < normFactor P t := prod_pos fun e _ => Nat.cast_pos.mpr (P.isPrime e.bits).pos
  have hp : 0 < p := mul_pos (hp₀ _) (hp₀ _)
  have hρ : (frame G).density * p = 1 := by rw [density_eq G hC hc]; exact inv_mul_cancel₀ hp.ne'
  have hmask (a) : (if (frame G).physical a (n-a) then (1:ℝ) else 0)*p = normalized P l a * normalized P r (n-a) := by
    rw [physical_iff G hc]; by_cases h : Pass P l a <;> by_cases h' : Pass P r (n-a) <;> simp [h,h',normalized,p]
  have h := mul_le_mul_of_nonneg_right he hp.le
  rw [←abs_of_pos hp,←abs_mul,sub_mul,sum_mul,←abs_of_pos hp] at h
  simp_rw [abs_of_pos hp,hmask] at h
  rw [mul_assoc _ _ p,hρ,mul_one,mul_assoc _ _ p,hρ,mul_one] at h
  simpa only [grid,period_coarse] using h

end Sites
end E66MacroMean
