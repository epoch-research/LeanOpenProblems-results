import Submission.WorldBranch
import Submission.CircleExpand

/-! # Periodic tables for a pair of eras

The full table is scaled untrimmed graph membership. The rare table is its product
with the sum of the zero-or-one observed-mask witness tests on the common slots.
Both are scalar-residue tables on the ordinary circle of size the larger upper period.
-/
namespace Erdos66.WorldPeriod
open SyncedCarry SyncedCarry.Marked Finset
noncomputable section
set_option linter.style.openClassical false
open scoped Classical

def q (G : World) (i k : ℕ) := max (G.U i) (G.U k)

def rawPass (G : World) (i x : ℕ) := ∀ j∈G.activeSlots i, G.digit x j∈(G.D j).raw ((G.D j).tag (G.port x j))

def both (G : World) (i k n u : ℕ) := rawPass G i u ∧ rawPass G k (mate (q G i k) (n % q G i k) u)

def full (G : World) (i k n u : ℕ) : ℝ := if both G i k n u then (G.scale i : ℝ)*G.scale k else 0

def stamp (G : World) (n u v j : ℕ) : ℕ := heavy (G.D j) (G.digit n j)
  (G.port u j, G.digit u j) (G.port v j, G.digit v j)

def tally (G : World) (i k n u v : ℕ) : ℕ := ∑ j∈G.activeSlots i∩G.activeSlots k, stamp G n u v j

def rare (G : World) (i k n u : ℕ) : ℝ := full G i k n u * tally G i k n u (mate (q G i k) (n%q G i k) u)

/-- At the actual operand eras the immutable tags are read below their low cutoffs. -/
def PortsBelow (G : World) (i : ℕ) := ∀ j∈G.activeSlots i, j/2<G.lo i

lemma q_eq (G : World) (i k : ℕ) : q G i k = G.P (max (G.hi i) (G.hi k)) :=
  (G.radix.period_mono.map_max ..).symm
lemma q_pos (G : World) (i k : ℕ) : 0 < q G i k := by rw [q_eq]; exact G.radix.width_pos ..
lemma full_nonneg (G : World) (i k n u : ℕ) : 0 ≤ full G i k n u := by unfold full; split <;> positivity
lemma rare_nonneg (G : World) (i k n u : ℕ) : 0 ≤ rare G i k n u := mul_nonneg (full_nonneg ..) (Nat.cast_nonneg _)

private lemma port_mod (G : World) (x j H : ℕ) (hj : j/2 < H) : G.port (x%G.P H) j = G.port x j := by
  have hd : (G.P (j/2) * G.p (j/2) ^ (j%2))*G.p (j/2) ∣ G.P H := by
    apply dvd_trans (b:=G.P (j/2+1)) _ (G.radix.period_dvd hj)
    change _ ∣ G.radix.period (j/2+1)
    rw [G.radix.period_succ]
    change _ ∣ G.P (j/2)*G.p (j/2)^2
    rw [Nat.mul_assoc,←pow_succ]; exact Nat.mul_dvd_mul_left _ (pow_dvd_pow _ (by omega))
  unfold World.port; rw [←Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ hd,Nat.mod_mul_right_div_self]

private lemma digit_mod (G : World) (x j H : ℕ) (hj : j<H) : G.digit (x%G.P H) j = G.digit x j := by
  have hd := G.radix.period_dvd (show j+1 ≤ H by omega)
  rw [G.radix.period_succ] at hd
  exact (Nat.mod_mul_right_div_self ..).symm.trans ((congrArg (· / G.P j) (Nat.mod_mod_of_dvd x hd)).trans (Nat.mod_mul_right_div_self ..))

lemma rawPass_mod (G : World) (i x H : ℕ) (hi : G.hi i≤H) : rawPass G i (x%G.P H) ↔ rawPass G i x := by
  unfold rawPass; apply forall_congr'; intro j; apply forall_congr'; intro hj
  have hj' := (mem_Ico.mp hj).2
  rw [digit_mod G _ _ _ (by omega),port_mod G _ _ _ (by omega)]

lemma stamp_mod (G : World) (n u v j H : ℕ) (hj : j<H) : stamp G n (u%G.P H) (v%G.P H) j = stamp G n u v j := by
  simp only [stamp,digit_mod G _ _ _ hj,port_mod G _ _ _ (show j/2<H by omega)]

lemma mate_mod {n x y q : ℕ} (hq : 0<q) (h : x+y=n) : mate q (n%q) (x%q) = y%q := by
  apply (mate_iff (Nat.mod_lt _ hq) (Nat.mod_lt _ hq) (Nat.mod_lt _ hq)).mp
  rw [←Nat.add_mod,h]

lemma rawPass_ctx (G : World) (x : ℕ) (hx : PortsBelow G (G.ctx x).era) : rawPass G (G.ctx x).era x ↔ G.passes (G.ctx x) x := by
  unfold rawPass World.passes; apply forall_congr'; intro j; apply forall_congr'; intro hj
  change _ ↔ G.digit x j∈(G.D j).raw ((G.D j).tag (G.port (x%G.P (G.lo (G.ctx x).era)) j))
  rw [port_mod G x j _ (hx j hj)]

lemma stamp_one_iff (G : World) {n x y j : ℕ} (hx : j/2<G.lo (G.ctx x).era) (hy : j/2<G.lo (G.ctx y).era) :
    stamp G n x y j = 1 ↔ G.admitsDouble (G.ctx x) (G.ctx y) n x y j := by
  change bit (Marked.admHeavy _ _ _ _) = 1 ↔ Marked.admHeavy (G.D j) (G.digit n j)
    (G.port (x%G.P (G.lo (G.ctx x).era)) j,G.digit x j) (G.port (y%G.P (G.lo (G.ctx y).era)) j,G.digit y j)
  rw [port_mod G x j _ hx,port_mod G y j _ hy]; simp [bit]

lemma full_actual (G : World) {i k n x y : ℕ} (h : x+y=n) (hi : (G.ctx x).era=i) (hk : (G.ctx y).era=k)
    (hb₁ : PortsBelow G i) (hb₂ : PortsBelow G k) :
    full G i k n (x%q G i k) = if G.passes (G.ctx x) x ∧ G.passes (G.ctx y) y then (G.scale i:ℝ)*G.scale k else 0 := by
  subst i; subst k; unfold full both
  rw [mate_mod (q_pos ..) h,q_eq,rawPass_mod _ _ _ _ (le_max_left ..),rawPass_mod _ _ _ _ (le_max_right ..),
      rawPass_ctx G x hb₁,rawPass_ctx G y hb₂]
  split_ifs <;> rfl

lemma rare_actual (G : World) {i k n x y : ℕ} (h : x+y=n) (hi : (G.ctx x).era=i) (hk : (G.ctx y).era=k)
    (hb₁ : PortsBelow G i) (hb₂ : PortsBelow G k) :
    rare G i k n (x%q G i k) = (if G.passes (G.ctx x) x ∧ G.passes (G.ctx y) y then (G.scale i:ℝ)*G.scale k else 0) * tally G i k n x y := by
  rw [rare,full_actual G h hi hk hb₁ hb₂,mate_mod (q_pos ..) h,q_eq]
  congr 2
  apply sum_congr rfl; intro j hj
  exact stamp_mod G _ _ _ _ _ ((mem_Ico.mp (mem_inter.mp hj).1).2.trans_le (le_max_left ..))

/-- Every heavy representation in its observed pair has at least one mark. -/
lemma one_le_tally (G : World) {x y n : ℕ} (hx : 0<x) (hy : 0<y) (hs : x+y=n)
    (hxp : G.passes (G.ctx x) x) (hyp : G.passes (G.ctx y) y)
    (hb₁ : PortsBelow G (G.ctx x).era) (hb₂ : PortsBelow G (G.ctx y).era)
    (hm : 1<G.frameWeight n (G.ctx x) (G.ctx y) (G.observed (G.ctx x) x) (G.observed (G.ctx y) y)) :
    1 ≤ tally G (G.ctx x).era (G.ctx y).era n x y := by
  have hyx (z : ℕ) (hz : 0<z) (hp : G.passes (G.ctx z) z) : z∈G.fullFiber (G.ctx z) := by
    change z ∈ (G.fullTab _).fiber _ _ _ _
    rw [(G.fullTab _).fiber_iff] <;> try exact (G.layout.ctx_valid hz).1
    exact ⟨rfl,fun j h₁ h₂ ↦ hp j (mem_Ico.mpr ⟨h₁,h₂⟩),rfl⟩
  have hp : (x,y)∈G.fullReps n (G.ctx x) (G.ctx y) := mem_filter.mpr ⟨mem_product.mpr ⟨hyx x hx hxp, hyx y hy hyp⟩,hs⟩
  obtain ⟨j,hj,hM⟩ := G.mark_of_weight (G.layout.ctx_valid hx) (G.layout.ctx_valid hy) hp hm
  have h₁ := (stamp_one_iff G (hb₁ j (mem_inter.mp hj).1) (hb₂ j (mem_inter.mp hj).2)).mpr ((G.admitsDouble_iff_of_sum hs _ _ _).mpr hM)
  exact h₁ ▸ single_le_sum (f:=stamp G n x y) (fun _ _ ↦ Nat.zero_le _) hj

end
end Erdos66.WorldPeriod
