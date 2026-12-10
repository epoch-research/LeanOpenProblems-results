import Submission.OrientedCore8
import Submission.CoreRows8
import Submission.PacketCore31

/-! Integration of the selected oriented core with the packet counting lemmas. -/

namespace Erdos713.PacketCoreBridge8

open Finset OrientedCore PacketCore

section Translation

variable {A B : Type*} (R : A → B → Prop) [DecidableRel R]

/-- Packet and row filters need not use the same `Decidable` instance. -/
theorem N_eq_filter [Fintype B] (x : A) : N R x = univ.filter (R x) := by
  ext y; simp [N]

theorem P_eq_filter [Fintype A] (y : B) : P R y = univ.filter (fun x : A ↦ R x y) := by
  ext x; simp [P]

variable [Fintype A] [Fintype B]

/-- The diagonal inserted by `badX` is the equality disjunct in `high_rows_cols`. -/
theorem badX_eq_filter [DecidableEq A] (z : ℕ) (x : A) :
    badX R z x = univ.filter (fun p : A ↦ p = x ∨
      z < (univ.filter fun u : B ↦ R x u ∧ R p u).card) := by
  have hcn (p : A) : cnX R x p = univ.filter (fun u : B ↦ R x u ∧ R p u) := by
    ext u; simp
  ext p; simp [hcn]

/-- The corresponding identification for columns, with the relation in its original orientation. -/
theorem badY_eq_filter [DecidableEq B] (z : ℕ) (y : B) :
    badY R z y = univ.filter (fun q : B ↦ q = y ∨
      z < (univ.filter fun v : A ↦ R v y ∧ R v q).card) := by
  have hcn (q : B) : cnY R y q = univ.filter (fun v : A ↦ R v y ∧ R v q) := by
    ext v; simp
  ext q; simp [hcn]

end Translation

variable {V : Type*}

/-- A selected arc is an adjacency of the physical vertices, not merely of their side types. -/
theorem coreRel_adj {G : SimpleGraph V} {E : Finset (V × V)} {X Y : Finset V}
    (hE : ∀ e ∈ E, G.Adj e.1 e.2) (x : X) (y : Y) (h : coreRel E X Y x y) :
    G.Adj x.val y.val := hE (x.val, y.val) h

variable [Fintype V] [DecidableEq V]

/-- The same witnesses and retained mass as `exists_core_rows`, in packet degree notation. -/
theorem exists_packet_core_rows (G : SimpleGraph V) [DecidableRel G.Adj]
    (E : Finset (V × V)) (d D : ℕ) (hE : ∀ e ∈ E, G.Adj e.1 e.2)
    (he : 0 < E.card) (hd : 8 * (d * Fintype.card V) ≤ E.card) (hD : ∀ v, G.degree v ≤ D) :
    ∃ X Y : Finset V, Disjoint X Y ∧ X.Nonempty ∧ Y.Nonempty ∧
      (∀ x : X, d ≤ (N (coreRel E X Y) x).card ∧ (N (coreRel E X Y) x).card ≤ D) ∧
      (∀ y : Y, d ≤ (P (coreRel E X Y) y).card ∧ (P (coreRel E X Y) y).card ≤ D) ∧
      E.card ≤ 8 * (arcs E X Y).card ∧ E.card ≤ 8 * (X.card * D) ∧ E.card ≤ 8 * (Y.card * D) := by
  simpa only [N_eq_filter, P_eq_filter] using exists_core_rows G E d D hE he hd hD

/-- The host's `K` high-codegree partners give packet bounds of `K + 1` on both sides. -/
theorem core_bad_bounds (G : SimpleGraph V) [DecidableRel G.Adj]
    (E : Finset (V × V)) (X Y : Finset V) (hE : ∀ e ∈ E, G.Adj e.1 e.2) (z K : ℕ)
    (hK : ∀ v : V, (univ.filter fun w : V ↦ z <
      (univ.filter fun a : V ↦ G.Adj v a ∧ G.Adj w a).card).card ≤ K) :
    (∀ x : X, (badX (coreRel E X Y) z x).card ≤ K + 1) ∧
    (∀ y : Y, (badY (coreRel E X Y) z y).card ≤ K + 1) := by
  simpa only [badX_eq_filter, badY_eq_filter] using
    high_rows_cols (coreRel E X Y) G (coreRel_adj hE) z K hK

end Erdos713.PacketCoreBridge8
