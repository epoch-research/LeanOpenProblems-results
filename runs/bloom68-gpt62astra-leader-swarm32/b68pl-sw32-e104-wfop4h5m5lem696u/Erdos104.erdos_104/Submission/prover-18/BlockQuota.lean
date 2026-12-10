import Submission.RealizedTiles
import Submission.MarkedTiles
import Submission.AdditiveStatic

/-! A uniform finite obstruction to sparse visited-block partitions of a dense
marked frame.  A single ordinary field and a literal-static quota suffice: the
rostering and genuine center capacities still refer to the original sites.
-/
namespace Erdos104.BlockQuota
noncomputable section
open Finset BlockTiles StaticGerms MarkedTiles

/-- A uniform finite number of replicas suffices for an actually occurring tile
with a static realization. This finite formulation is useful because the label
types of prospective source scenes need not be fixed in advance. -/
theorem replicas (R : Type*) [Field R] (w h : ℕ) (c : Fin 3) : ∃ t : ℕ,
    ∀ Q : Fin t → Tile R w h, (∀ i i', (Q i).pts c = (Q i').pts c) →
    (∀ i i', i ≠ i' → ∀ r, r ≠ c → Disjoint ((Q i).pts r) ((Q i').pts r)) →
    ∃ i, Nonempty ((Q i).Realization (Scalar R) c) := by
  classical
  by_contra! bad
  choose Q same apart fail using bad
  obtain ⟨t,i,_,hi⟩ := actual_tiles (fun t : ℕ => (univ : Finset (Fin t))) Q c
    (fun m => ⟨m,by simp⟩) (fun t b _ b' _ => same t b b')
    (fun t b _ b' _ hbb => apart t b b' hbb)
  exact (fail t i).elim hi.some

/-- Exact thresholds for blocking dense replicated actual tiles. `k` is chosen
before both the row and the size of its ambient site family. -/
theorem no_replicas (R : Type*) [Field R] (HQ : AdditiveStatic.StaticQuota R)
    (T W d : ℕ) (hW : 0 < W) : ∃ k t : ℕ, 0 < k ∧
    ∀ Q : Fin t → Tile R (W*k) (d*k^2), (∀ i i', (Q i).pts 2 = (Q i').pts 2) →
    (∀ i i', i ≠ i' → ∀ r, r ≠ 2 → Disjoint ((Q i).pts r) ((Q i').pts r)) →
    (∀ i, k^2 ≤ T*(Q i).centers.card) → False := by
  obtain ⟨w₀,hw₀⟩ := HQ (T*(W^2+1))
  let k := w₀+1
  have hk : 0 < k := Nat.succ_pos _
  obtain ⟨t,hit⟩ := replicas R (W*k) (d*k^2) 2
  refine ⟨k,t,hk,?_⟩
  intro Q same apart mass
  obtain ⟨i,hi⟩ := hit Q same apart
  have up := hw₀ _ ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left k hW)) _ (Q i) hi
  have lo := Nat.mul_le_mul_left (W^2+1) (mass i)
  have hp := Nat.pow_pos hk (n:=2)
  nlinarith only [up,lo,hp]

variable {R E : Type*} [Field R] {A : Fin 3 → Type*} (F : Frame R E A)

/-- All site coordinates in different roles are different, and each mark
really hits the three selected sites. Both properties are hereditary. -/
structure Proper : Prop where
  units : ∀ e r, UnitPair (F.center e) (F.site r (F.mark e r))
  separate : ∀ r s (i : A r) (j : A s), F.site r i = F.site s j → r=s

variable {U V : Type*} (u : A 1 → U) (v : A 2 → V)

def tagged : Marks E (A 0) (A 1) (A 2) U V :=
  ⟨fun e => F.mark e 0, fun e => F.mark e 1, fun e => F.mark e 2, u, v⟩

variable {F u v} {t k T d : ℕ} (P : Proper F) (B : (tagged F u v).Repeated t k T d)

def roster (i : Fin t) : (r : Fin 3) → Finset (A r) :=
  Fin.cases (B.rosterA i) (Fin.cases (B.rosterB i) (Fin.cases B.fixedC (fun i => Fin.elim0 i)))

/-- A block on exact original mark, owner, partner labels, transported without
filling in any other centers or triples. -/
def block (i : Fin t) : F.Block ((T*d+1)*k) (d*k^2) where
  X := B.retained i
  G := roster B i
  width := by
    have ha : T*d*k ≤ (T*d+1)*k := Nat.mul_le_mul_right _ (Nat.le_succ _)
    have hb : k ≤ (T*d+1)*k := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    intro r; fin_cases r
    · exact (B.sizeA i).trans ha
    · exact (B.sizeB i).trans hb
    · exact B.sizeC.trans hb
  height := B.upper i
  covers := by intro e he r; have h := B.flag i e he; fin_cases r; exact h.1; exact h.2.1; exact h.2.2
  units := fun e _ => P.units e
  roles := fun r s i _ j _ => P.separate r s i j

/-- Lift both combinatorial disjointness conditions using the unchanged, injective
actual site maps; the common `C` block may include inactive sites. -/
theorem fresh (P : Proper F) (B : (tagged F u v).Repeated t k T d) (i j : Fin t) (h : i ≠ j)
    (r : Fin 3) (hr : r ≠ 2) : Disjoint (((block P B i).tile).pts r) (((block P B j).tile).pts r) := by
  change Disjoint (map _ _) (map _ _)
  apply (disjoint_map _).mpr
  fin_cases r
  · exact B.disjointA h
  · exact B.disjointB h
  · exact (hr rfl).elim

/-- Uniform ordinary frame sparsity from a visited-block budget and `StaticQuota`.
The two integers `k,N` are chosen solely from the field quota, `c,d,j`, not
from any of the finite site/mark types, placements or types of the block names. -/
theorem threshold (R : Type*) [Field R] (HQ : AdditiveStatic.StaticQuota R) (c d j : ℕ) :
    ∃ k N : ℕ, 0<k ∧ ∀ n ≥ N, ∀ {E : Type*} {A : Fin 3 → Type*} {U V : Type*}
      [Fintype E] [∀ r, Fintype (A r)] (F : Frame R E A) (u : A 1 → U) (v : A 2 → V),
      Proper F → ¬ (tagged F u v).BlockCount n k c d j := by
  let T := BlockTiles.threshold (2*c) j
  obtain ⟨k,t,hk,ban⟩ := no_replicas R HQ T (T*d+1) d (Nat.succ_pos _)
  let H := 2*j*d*k*(2*c)*(t * degree T d k)
  refine ⟨k,max k (H+1),hk,?_⟩
  intro n hn E A U V _ _ F u v P C
  have hkn := (le_max_left ..).trans hn
  have hH : H < n := (le_max_right ..).trans hn
  obtain ⟨B⟩ := C.repeated hk hkn t hH
  exact ban (fun i => (block P B i).tile) (fun _ _ => rfl) (fresh P B)
    (fun i => by rw [Frame.Block.tile_mass]; exact B.lower i)

end
end Erdos104.BlockQuota
