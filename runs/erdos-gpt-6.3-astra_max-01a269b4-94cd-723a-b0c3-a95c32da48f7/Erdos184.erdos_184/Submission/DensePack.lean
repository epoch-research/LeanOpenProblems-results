import Submission.Navigate
import Submission.Cuts
import Submission.Scale

/-!
## The dense packing estimate

Here we choose powers for the parameters of the preceding lemmas. On
`n ≤ t^(a+151)` vertices we can remove at most `n` cycles leaving at most
`n * t^(a+148)` edges. This is the power-saving step of the argument of
Conlon--Fox--Sudakov. The large offsets in the exponents are just to keep all
the estimates integral.
-/
namespace EG
open Finset
variable {V : Type*} [DecidableEq V] {G : ES V} {U : Finset V} {a t : ℕ}

namespace Powers

lemma min_degree (ht : 32 ≤ t) (hu : t^(a+145) < U.card) (d : Dense G U (t^6)) :
    ∀ x ∈ U, 2 * t^(a+138) ≤ deg G x := by
  intro x hx
  have pos : 0 < t := by omega
  have h := d.min_bound hx
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.pow_pos (n := 6) pos)
  have he : t^6 * (2 * t^(a+138)) ≤ t^(a+145) := by
    rw [Nat.mul_left_comm,← Nat.pow_add]
    exact pow_pad pos (by omega) (by omega)
  omega

lemma growth (ht : 32 ≤ t) {n : ℕ} (hu : n ≤ t^(a+151)) :
    t^6 * (2 * n * t^(a+116)) < t^(a+138) * t^(a+138) := by
  calc
    _ ≤ t^6 * (2 * t^(a+151) * t^(a+116)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hu))
    _ < _ := by
      rw [Nat.mul_assoc 2,Nat.mul_left_comm,← Nat.pow_add,← Nat.pow_add,← Nat.pow_add]
      exact pow_pad_lt (by omega) (by omega)

lemma capacity (ht : 32 ≤ t) {n : ℕ} (hu : n ≤ t^(a+151)) :
    2 * (n * (t^36+2)) ≤ t^(a+102) * t^(a+102) := by
  have pos : 0 < t := by omega
  have p : t^36 + 2 ≤ 3 * t^36 := by have := Nat.pow_pos (n := 36) pos; omega
  calc
    _ ≤ 2 * (t^(a+151) * (3 * t^36)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hu p)
    _ ≤ _ := by
      rw [Nat.mul_left_comm (t^_),← Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add]
      exact pow_pad pos (by omega) (by omega)

lemma count (ht : 32 ≤ t) {n : ℕ} (hu : n ≤ t^(a+151)) (hp : t^(3*(a+150)) ≤ 2^t) :
    4 * (n * n * (t^36+1)) * (4*t^(a+102)) ≤ 2^(t^6) := by
  have pos : 0 < t := by omega
  have p : t^36 + 1 ≤ 2 * t^36 := by have := Nat.pow_pos (n := 36) pos; omega
  calc
    _ ≤ 4 * (t^(a+151) * t^(a+151) * (2 * t^36)) * (4 * t^(a+102)) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul hu hu) p))
    _ = 32 * ((t^(a+151) * t^(a+151) * t^36) * t^(a+102)) := by
      change _ = (4 * 2 * 4) * _
      ac_rfl
    _ ≤ t^(3*(a+150)) := by
      rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]
      exact pow_pad pos ht (by omega)
    _ ≤ 2^t := hp
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.le_self_pow (by decide) _)

lemma dense_pack (ht : 32 ≤ t) (hp : t^(3*(a+150)) ≤ 2^t)
    (g : On G U) (hu : U.card ≤ t^(a+151)) (d : Dense G U (t^6)) :
    Reduce G U.card (U.card * t^(a+147)) := by
  have pos : 0 < t := by omega
  by_cases sm : U.card ≤ t^(a+145)
  · exact Reduce.of_card (g.card.trans (Nat.mul_le_mul_left _
      (sm.trans (Nat.pow_le_pow_right pos (by omega)))))
  have hd := min_degree ht (lt_of_not_ge sm) d
  have hs : t^(a+116) ≤ t^(a+138) := Nat.pow_le_pow_right pos (by omega)
  have hk : U.card < t^36 * t^(a+116) := by
    rw [← Nat.pow_add]
    exact hu.trans_lt ((Nat.pow_lt_pow_iff_right (by omega : 1 < t)).mpr (by omega))
  have fs := d.full g hd hs (growth ht hu) hk
  have hq : 2 ≤ t^6 := (show 2 ≤ t by omega).trans (Nat.le_self_pow (by decide) _)
  have sz : 4 * t^(a+102) * (t^6)^2 ≤ t^(a+116) := by
    rw [Nat.mul_assoc,← Nat.pow_mul,← Nat.pow_add]
    exact pow_pad pos (by omega) (by omega)
  obtain ⟨H,_,hc,hit⟩ := exists_hits g (t^36) hq (count ht hu hp) sz
  have hL : 2 ≤ t^(a+102) := (show 2 ≤ t by omega).trans (Nat.le_self_pow (by omega) _)
  have routes := hit.routes g hL (capacity ht hu) (fun x hx =>
    hs.trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans (hd x hx))) fs
  apply (routes.reduce g).weaken le_rfl
  have hb : H.card + 1 ≤ t^(a+147) := by
    refine Nat.le_of_mul_le_mul_right ?_ (Nat.pow_pos (n := 6) pos)
    have h1 := Nat.mul_le_mul_left 4 hu
    have h2 : t^6 ≤ t^(a+151) := Nat.pow_le_pow_right pos (by omega)
    rw [Nat.add_mul,Nat.one_mul,← Nat.pow_add]
    apply le_trans _ (pow_pad pos (by omega : 5 ≤ t) (show a+151 < a+147+6 by omega))
    omega
  rw [Nat.mul_comm H.card] -- factor out the order
  simpa [Nat.mul_add] using Nat.mul_le_mul_left U.card (show 1 + H.card ≤ t^(a+147) by omega)
end Powers

/-- The estimate including the cost of discarded sparse cuts. -/
lemma dense_reduction (ht : 32 ≤ t) (hp : t^(3*(a+150)) ≤ 2^t)
    (g : On G U) (hu : U.card ≤ t^(a+151)) :
    Reduce G U.card (U.card * t^(a+148)) := by
  obtain ⟨r,h,hr⟩ := reduce_cuts (p := t^6) (Powers.dense_pack ht hp) g hu
  have pos : 0 < t := by omega
  apply h.weaken le_rfl
  refine Nat.le_of_mul_le_mul_right (hr.trans ?_) (Nat.pow_pos pos)
  rw [Nat.mul_assoc, ← Nat.mul_add, Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add]
  apply Nat.mul_le_mul_left
  have ha : U.card ≤ t^(a+147+6) := hu.trans (Nat.pow_le_pow_right pos (by omega))
  exact (show _ ≤ 2*t^(a+147+6) by omega).trans (pow_pad pos (by omega) (by omega))
end EG
