import Submission.Proof.FollowLocalTable

/-! # Physical data, the two hub nominations, and their actual scalar models -/
namespace Audit104.FollowForce
open Audit104.Height Audit104.PoleLayer Audit104.FollowLocal Finset
open scoped Classical
noncomputable section
variable {k F I E : Type*} [Field k] [Field F] [Algebra k F]

/-- A slotted pair-linear table on an ambient list of `pool.card` physical pins. -/
structure Frame (I E F : Type*) [Field F] where
  T : Table I E
  pool : Finset I
  pin : I → Point F
  site : E → Point F
  within : T.pins ⊆ pool
  sep : Separated pool pin
  bars : Bars T pin site

inductive Hub | first | second deriving DecidableEq

namespace Frame
variable (D : Frame I E F)

def n := D.pool.card

theorem p_in (e : E) : D.T.p e ∈ D.pool := D.within (mem_union_left _ (D.T.p_mem e))
theorem q_in (e : E) : D.T.q e ∈ D.pool := D.within (mem_union_right _ (D.T.q_end e))
theorem r_in (e : E) : D.T.r e ∈ D.pool := D.within (mem_union_right _ (D.T.r_end e))

/-- Exchange the first two roles, not the physical pins/sites. -/
def exchange : Frame I E F where
  T := {
    hubs := D.T.lefts, lefts := D.T.hubs, rights := D.T.rights
    hl := D.T.hl.symm, hr := D.T.lr, lr := D.T.hr
    p := D.T.q, q := D.T.p, r := D.T.r
    p_mem := D.T.q_mem, q_mem := D.T.p_mem, r_mem := D.T.r_mem
    pq_inj := fun _ _ h ↦ D.T.pq_inj (congrArg Prod.swap h)
    pr_inj := D.T.qr_inj, qr_inj := D.T.pr_inj }
  pool := D.pool
  pin := D.pin
  site := D.site
  within := by simpa [Table.pins, Table.ends, union_left_comm] using D.within
  sep := D.sep
  bars := ⟨D.bars.left,D.bars.hub,D.bars.right⟩

def nominate : Hub → Frame I E F | .first => D | .second => D.exchange

theorem nominate_pool (r : Hub) : (D.nominate r).pool = D.pool := by cases r <;> rfl

theorem inChart (a : Axis) : Bars D.T (a.chart ∘ D.pin) (a.chart ∘ D.site) :=
  ⟨fun e ↦ a.bar (D.bars.hub e),fun e ↦ a.bar (D.bars.left e),fun e ↦ a.bar (D.bars.right e)⟩

theorem sepEnds (a : Axis) : Set.InjOn (fun i ↦ (a.chart (D.pin i)).y) ↑D.T.ends := by
  intro i hi j hj he
  exact D.sep a.flip (D.within (mem_union_right _ hi)) (D.within (mem_union_right _ hj)) (by simpa using he)

/-- One *global* orientation; both cleanliness tests use the same real
fraction of the native hub depth, rounded down. No different copy of a place. -/
def model (V : Finset (Place k F)) (β : ℝ) (a : Axis) : Model D.T V (Set F) :=
  followModel D.T V (a.chart ∘ D.pin) (a.chart ∘ D.site)
    (fun v e ↦ tolerance v.1 β (D.pin (D.T.p e))) (D.inChart a) (D.sepEnds a)

/-- One may price at a smaller tolerance than the requested final `β`.
The half-depth cut remains strict for the *larger* floor as well. -/
theorem model_follow_mono (V : Finset (Place k F)) (a : Axis) {η β : ℝ} (h : η ≤ β)
    (hβ : 0 ≤ β) (hh : β < 1/2) (e : E) : (D.model V η a).follow e ⊆ (D.model V β a).follow e := by
  intro v hv
  obtain ⟨ha,ht,cq,cr,hf⟩ := (mem_filter.mp hv).2
  let p := D.pin (D.T.p e)
  let d := depth v.1 p
  have hd : v.1.pole (a.chart p).x = d :=
    (max_eq_left ha).symm.trans (depth_chart v.1 a p)
  have hd₀ : 0 < d := by rw [← hd]; exact Nat.zero_lt_of_lt ht
  have htol : tolerance v.1 η p ≤ tolerance v.1 β p := Nat.floor_mono <|
    mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)
  have lift {q : Point F} (hc : Clean v.1 (tolerance v.1 η p) (a.chart p) q) :
      Clean v.1 (tolerance v.1 β p) (a.chart p) q :=
    ⟨hc.quietX.trans htol, hc.quietY.trans htol, hc.opposite.trans (Int.ofNat_le.mpr htol)⟩
  refine mem_filter.mpr ⟨mem_univ _,ha,?_,lift cq,lift cr,hf⟩
  change 2*tolerance v.1 β p < v.1.pole (a.chart p).x
  rw [hd]; exact small_floor hd₀ hβ hh

theorem model_bill_mono [Fintype E] (V : Finset (Place k F)) (a : Axis) {η β : ℝ}
    (h : η ≤ β) (hβ : 0 ≤ β) (hh : β < 1/2) : (D.model V η a).bill ≤ (D.model V β a).bill :=
  sum_le_sum fun e _ ↦ sum_le_sum_of_subset (f := fun v : V ↦ v.1.pole (a.chart (D.pin (D.T.p e))).x)
    (D.model_follow_mono V a h hβ hh e)

/-- Finite support sufficient for *all* prices, turns and their rectangles.
It need not contain all projective contacts. -/
def Supports (V : Finset (Place k F)) : Prop := ∀ v ∉ V, ∀ i ∈ D.pool, depth v (D.pin i) = 0

/-- A bound on each coordinate of every physical pin; not a site-height bound. -/
def Caps (k : Type*) [Field k] [Algebra k F] (H : ℝ) : Prop :=
  ∀ i ∈ D.pool, ∀ a : Axis, (height k (a.chart (D.pin i)).x : ℝ) ≤ H

theorem weight_le {H : ℝ} (h : D.Caps k H) : (weight k D.pool D.pin : ℝ) ≤ 2*H*D.n := by
  unfold weight; push_cast
  calc
    _ ≤ ∑ _i ∈ D.pool, (H+H) := sum_le_sum fun i hi ↦ add_le_add (h i hi .direct) (h i hi .other)
    _ = _ := by simp [n]; ring

theorem nominate_caps (r : Hub) {H : ℝ} (h : D.Caps k H) : (D.nominate r).Caps k H := by cases r <;> exact h

section Curve
variable (k) [IsAlgClosed k] [CharZero k] [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F] [FunctionField k F]

def places : Finset (Place k F) := D.pool.biUnion fun i ↦
  (finite_pole k (D.pin i).x).toFinset ∪ (finite_pole k (D.pin i).y).toFinset

theorem supports_places : D.Supports (D.places k) := by
  intro v hv i hi
  have h u (hu : u ∈ (finite_pole k (D.pin i).x).toFinset ∪ (finite_pole k (D.pin i).y).toFinset) :
      u ∈ D.places k := mem_biUnion.mpr ⟨i,hi,hu⟩
  have hx : v.pole (D.pin i).x = 0 := by
    by_contra hn; exact hv (h v (mem_union_left _ ((finite_pole k _).mem_toFinset.mpr hn)))
  have hy : v.pole (D.pin i).y = 0 := by
    by_contra hn; exact hv (h v (mem_union_right _ ((finite_pole k _).mem_toFinset.mpr hn)))
  simp [depth,hx,hy]

theorem model_caps (V : Finset (Place k F)) (β : ℝ) (a : Axis) {H : ℝ} (hc : D.Caps k H) :
    (D.model V β a).HeightCaps H :=
  followModel_caps _ _ _ _ _ _ _ (fun i hi ↦ hc i (D.within (mem_union_left _ hi)) a)
    fun i hi ↦ by simpa using hc i (D.within (mem_union_right _ hi)) a.flip

end Curve

/-- The envelope explicitly gives a sufficient *per-place* native depth
threshold for usability, using `envelope = n² R`. Below it the binary estimate
uses the mixed count, not an additive error per place. -/
theorem active_above {v : Place k F} {i : I} {A : ℕ} {β : ℝ} (hA : 0 < A)
    (hAn : A ≤ D.n) (hβ : 0 < β)
    (hd : (envelope v D.pool D.pin : ℝ) / (β * (A : ℝ)^2) < depth v (D.pin i)) :
    Active v D.pool D.pin A β i := by
  have hp : 0 < β*(A : ℝ)^2 := by positivity
  have hpos : 0 < depth v (D.pin i) := by exact_mod_cast (lt_of_le_of_lt (by positivity) hd : (0 : ℝ) < _)
  by_contra hu
  have he := unusable_envelope v D.pool D.pin D.sep hAn hpos hu
  have he' : (A : ℝ)^2 * ((⌊β*(depth v (D.pin i) : ℝ)⌋₊ : ℝ)+1) ≤ envelope v D.pool D.pin := by exact_mod_cast he
  have hf := Nat.lt_floor_add_one (β*(depth v (D.pin i) : ℝ))
  have hg := (div_lt_iff₀ hp).mp hd
  nlinarith only [he',hg,mul_le_mul_of_nonneg_left hf.le (sq_nonneg (A : ℝ))]

end Frame
end
end Audit104.FollowForce
