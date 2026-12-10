import Submission.E66PhysicalLocal

/-! Actual chart of two ordinary summands. We harmlessly overcount the two carry bits
per slot (equal at shared boundaries). All records are *read* from the summands. -/
noncomputable section
namespace E66PhysicalGraph
open E66Layout E66CarryProduct

/-- Incoming/outgoing outer carries, native pad borrow, native digit wrap, left wrapper. -/
abbrev Pose (P : SitePlan) (w : ℕ) := Fin 2 × Fin 2 × Fin 2 × Fin 2 × Wrapper P w

def pose (P : SitePlan) (s : Slot) (a b : ℕ) : Pose P s.bits :=
  (trueBit a b s.start, trueBit a b s.stop,
   ⟨E66Slot.borrow (P.guard s.bits) (s.value a + s.value b) (P.pad s a), by
     unfold E66Slot.borrow; split <;> decide⟩,
   ⟨(P.dat s a + P.dat s b) / P.prime s.bits, by
     have hp := (P.isPrime s.bits).pos
     apply (Nat.div_lt_iff_lt_mul hp).2
     have ha : P.dat s a < P.prime s.bits := Nat.mod_lt _ hp
     have hb : P.dat s b < P.prime s.bits := Nat.mod_lt _ hp
     omega⟩, wrapper P (read s a))

def total {P : SitePlan} (s : Slot) (n : ℕ) (z : Pose P s.bits) :=
  E66Slot.slotTotal s.radix (s.value n) z.2.1.val z.1.val

def target (P : SitePlan) (s : Slot) (n : ℕ) (z : Pose P s.bits) : FieldAt P s.bits :=
  ((total s n z / P.guard s.bits : ℕ) : FieldAt P s.bits) - (z.2.2.1.val : FieldAt P s.bits)

theorem pose_total (P : SitePlan) (s : Slot) {a b n : ℕ} (hs : a+b=n) :
    s.value a + s.value b = total s n (pose P s a b) := by
  subst n
  have bal (j : ℕ) : E66CarryProduct.Balanced a b (a+b) j (trueBit a b j).val := by
    rw [E66CarryProduct.Balanced, trueBit, Nat.add_mod a b, Nat.mod_add_div]
  have he := (balance_step s (bal s.start)).mp (bal s.stop)
  change _ = s.value (a+b) + s.radix * (trueBit a b s.stop).val - (trueBit a b s.start).val
  omega

theorem pose_digits (P : SitePlan) (s : Slot) {a b n : ℕ} (hs : a+b=n) :
    digit P (read s a) + digit P (read s b) = target P s n (pose P s a b) := by
  have h := E66Slot.quotient_balance (P.guard_pos s.bits) (rfl : s.value a + s.value b = _)
  apply eq_sub_of_add_eq
  rw [← pose_total P s hs]
  -- Work in the common prime field; the native wrap is a multiple of the characteristic.
  simp only [digit, read, E66Slot.data, ZMod.natCast_mod]
  simpa only [pose, Native.pad, Nat.cast_add] using congrArg (fun k : ℕ => (k : FieldAt P s.bits)) h

/-- The native wrap is a single *true* bit: undoing reduction gives this exact natural sum. -/
theorem pose_wrap (P : SitePlan) (s : Slot) {a b n : ℕ} (hs : a+b=n) :
    P.dat s a + P.dat s b = (target P s n (pose P s a b)).val +
      P.prime s.bits * (pose P s a b).2.2.2.1.val := by
  rw [← pose_digits P s hs]
  have h (k : ℕ) : (digit P (read s k)).val = P.dat s k :=
    ZMod.val_natCast_of_lt (Nat.mod_lt _ (P.isPrime s.bits).pos)
  rw [ZMod.val_add, h, h]
  exact (Nat.mod_add_div ..).symm

/-- The high quotient of the sum differs from the sum of high quotients by the true bit. -/
theorem div_sum (a b j : ℕ) : (a+b) / 2^j = a/2^j + b/2^j + (trueBit a b j).val := by
  have hp : 0 < (2:ℕ)^j := by positivity
  by_cases h : 2^j ≤ a % 2^j + b % 2^j
  · rw [Nat.add_div_eq_of_le_mod_add_mod h hp]
    have h1 : 1 ≤ (trueBit a b j).val := (Nat.le_div_iff_mul_le hp).2 (by simpa using h)
    have h2 := (trueBit a b j).isLt
    omega
  · rw [Nat.add_div_eq_of_add_mod_lt (Nat.lt_of_not_le h)]
    simp [trueBit, Nat.div_eq_of_lt (Nat.lt_of_not_le h)]

theorem read_eq_of_above {j a b : ℕ} (s : Slot) (hs : j ≤ s.start) (hq : a/2^j = b/2^j) :
    read s a = read s b := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hs
  apply Fin.ext
  change a / 2^s.start % _ = b / 2^s.start % _
  rw [hk, pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hq]

/-- Arbitrary fixed left and right eras, macro indices and tags, with a set of old physical
tests removed. `N` reference slots suffice when `2*old.half ≤ N*w`. -/
structure Comparison where
  P : SitePlan
  old : Row
  new : Row
  n : ℕ
  w : ℕ
  N : ℕ
  del : Finset Link

namespace Comparison
variable (G : Comparison)
abbrev V := Fin G.N
abbrev K := FieldAt G.P G.w
abbrev slot (j : G.V) : Slot := ⟨j.val * G.w,G.w⟩
abbrev edge (j k : G.V) : Link := ⟨j.val*G.w,k.val*G.w,G.w⟩
def top := 2*(G.P.layout G.old.t).half
def kept := (G.P.layout G.old.t).links \ G.del
def right := (G.P.layout G.new.t).links

structure Pass (a : ℕ) : Prop where
  le : a ≤ G.n
  oldAddr : G.old.atAddr G.P a
  newAddr : G.new.atAddr G.P (G.n-a)
  oldPass : G.old.tests G.P G.kept a
  newPass : G.P.allowedAt G.new.τ G.new.t (G.n-a)

def candidates : Set ℕ := {a | G.Pass a}

theorem Pass.newTests {a : ℕ} (h : G.Pass a) : G.new.tests G.P G.right (G.n-a) :=
  (G.new.tests_iff G.P h.newAddr).mpr h.newPass

theorem pass_of_allowedAt {a : ℕ} (hle : a ≤ G.n) (ho : G.old.atAddr G.P a)
    (hn : G.new.atAddr G.P (G.n-a)) (h : G.P.allowedAt G.old.τ G.old.t a)
    (h' : G.P.allowedAt G.new.τ G.new.t (G.n-a)) : G.Pass a :=
  ⟨hle, ho, hn, fun e he => (G.old.tests_iff G.P ho).mpr h e (Finset.mem_sdiff.mp he).1, h'⟩

theorem candidates_finite : G.candidates.Finite := (Set.finite_Iic G.n).subset fun _ h => h.le

abbrev Chart := Fin 2 × (G.V → Pose G.P G.w)
def chart (a : ℕ) : G.Chart := (trueBit a (G.n-a) G.top, fun j => pose G.P (G.slot j) a (G.n-a))

theorem card_chart : Fintype.card G.Chart = 2 * (16 * wrappers G.P G.w)^G.N := by
  simp [Chart, Pose, wrappers]
  ring_nf

def fiber (c : G.Chart) := {a ∈ G.candidates | G.chart a = c}
theorem fiber_finite (c : G.Chart) : (G.fiber c).Finite := G.candidates_finite.sep _

def pair (j : G.V) (a : ℕ) : Raw G.w × Raw G.w := (read (G.slot j) a, read (G.slot j) (G.n-a))

variable {G} {c : G.Chart} {a b : ℕ}
theorem fiber_pose (ha : a ∈ G.fiber c) (j : G.V) : pose G.P (G.slot j) a (G.n-a) = c.2 j :=
  congrFun (congrArg Prod.snd ha.2) j

theorem fiber_sum (ha : a ∈ G.fiber c) (j : G.V) :
    (G.pair j a).1.val + (G.pair j a).2.val = total (G.slot j) G.n (c.2 j) :=
  (fiber_pose ha j) ▸ pose_total G.P (G.slot j) (Nat.add_sub_of_le ha.1.le)

theorem fiber_field (ha : a ∈ G.fiber c) (j : G.V) :
    digit G.P (G.pair j a).1 + digit G.P (G.pair j a).2 = target G.P (G.slot j) G.n (c.2 j) :=
  (fiber_pose ha j) ▸ pose_digits G.P (G.slot j) (Nat.add_sub_of_le ha.1.le)

theorem fiber_wrapper (ha : a ∈ G.fiber c) (j : G.V) : wrapper G.P (G.pair j a).1 = (c.2 j).2.2.2.2 :=
  congrArg (fun z : Pose G.P G.w => z.2.2.2.2) (fiber_pose ha j)

theorem fiber_above (ha : a ∈ G.fiber c) (hb : b ∈ G.fiber c) (s : Slot) (hs : G.top ≤ s.start) :
    read s a = read s b ∧ read s (G.n-a) = read s (G.n-b) := by
  have hq : a/2^G.top = b/2^G.top := ha.1.oldAddr.1.trans hb.1.oldAddr.1.symm
  have he : trueBit a (G.n-a) G.top = trueBit b (G.n-b) G.top := congrArg Prod.fst (ha.2.trans hb.2.symm)
  have h1 := div_sum a (G.n-a) G.top
  have h2 := div_sum b (G.n-b) G.top
  rw [Nat.add_sub_of_le ha.1.le, he, hq] at h1
  rw [Nat.add_sub_of_le hb.1.le] at h2
  exact ⟨read_eq_of_above s hs hq, read_eq_of_above s hs (by omega)⟩

/-- Equality of all grid readings, together with the fixed old macro, separates candidates. -/
theorem eq_of_grid (hfit : G.top ≤ G.N*G.w) (ha : G.Pass a) (hb : G.Pass b)
    (h : ∀ j, (G.pair j a).1 = (G.pair j b).1) : a=b := by
  have low (k) (hk : k ≤ G.N) : a % 2^(k*G.w) = b % 2^(k*G.w) := by
    induction k with
    | zero => simp [Nat.mod_one]
    | succ k ih =>
      let s := G.slot ⟨k,hk⟩
      have hs : s.stop = (k+1)*G.w := (Nat.succ_mul k G.w).symm
      rw [← hs, prefix_step s a, prefix_step s b, show a%2^s.start = b%2^s.start from ih (by omega),
        show s.value a = s.value b from congrArg Fin.val (h ⟨k,hk⟩)]
  have hq : a/2^G.top = b/2^G.top := ha.oldAddr.1.trans hb.oldAddr.1.symm
  have he := congrArg (· % (2^G.top)) (low G.N le_rfl)
  simp only [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 hfit)] at he
  change a % 2^G.top = b % 2^G.top at he
  calc
    a = _ := (Nat.mod_add_div a (2^G.top)).symm
    _ = _ := by rw [he, hq]
    _ = b := Nat.mod_add_div b (2^G.top)

end Comparison
end E66PhysicalGraph
