import Submission.StarWindowRoutingData
import Submission.StarWindowBridgeScheduleProbability

/-!
# The actual survivor request at each adaptive closing slot

`BulkData` consists exclusively of finite graph/numerical margins. Every
request and mixing datum below is rebuilt on the full realized taboo.
-/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
set_option maxRecDepth 4000
open scoped BigOperators Classical
noncomputable section
namespace StarWindowBridgeSchedule
open SimpleGraph StarWindow StarWindowRouting StarWindowInduced StarWindowBridge
open StarWindowTaboo StarWindowPuncture StarWindowFiniteKernel FiniteLaw
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (H : SimpleGraph V) [DecidableRel H.Adj]

/-- An actual current second reservoir. No bridge or law is a field. -/
structure BulkData (U T : Finset V) (rdeg : V → ℝ) (N d g : ℝ) (cap : ℕ) : Prop where
  N_pos : 0 < N
  d_pos : 0 < d
  g_pos : 0 < g
  order : (Fintype.card V : ℝ) ≤ N
  nonempty : U.Nonempty
  disjoint : Disjoint U T
  minimum : ∀ v : Vertex U, d / 8 ≤ ((graph H U).degree v : ℝ)
  gap : HasGap (graph H U) (g / 16384)
  terminal_minimum : ∀ t ∈ T, d ≤ rdeg t
  access : ∀ t ∈ T, rdeg t / 8 ≤ (degreeWithin H U t : ℝ)
  taboo_gap : (cap : ℝ) * (ell N g d + 1) ≤ g / 32768
  taboo_degree : (cap : ℝ) * (ell N g d + 1) ≤ d / 16

/-- Distinct exposed endpoints, each used by exactly one closing slot. -/
structure Slots (T : Finset V) (n : ℕ) where
  left : Fin n → V
  right : Fin n → V
  left_mem : ∀ i, left i ∈ T
  right_mem : ∀ i, right i ∈ T
  injective : Function.Injective (fun ib : Fin n × Bool => if ib.2 then right ib.1 else left ib.1)

namespace Slots
variable {T : Finset V} {n : ℕ} (S : Slots T n)
lemma distinct (i : Fin n) : S.left i ≠ S.right i := by
  intro h
  have he : (i, false) = (i, true) := S.injective h
  exact Bool.noConfusion (congrArg Prod.snd he)

/-- At most one bridge slot is incident to a given original terminal. -/
lemma incident_unique {a : V} {i j : Fin n}
    (hi : a = S.left i ∨ a = S.right i) (hj : a = S.left j ∨ a = S.right j) : i = j := by
  rcases hi with hi | hi <;> rcases hj with hj | hj
  · have he : (i, false) = (j, false) := S.injective (hi.symm.trans hj)
    exact congrArg Prod.fst he
  · have he : (i, false) = (j, true) := S.injective (hi.symm.trans hj)
    exact congrArg Prod.fst he
  · have he : (i, true) = (j, false) := S.injective (hi.symm.trans hj)
    exact congrArg Prod.fst he
  · have he : (i, true) = (j, true) := S.injective (hi.symm.trans hj)
    exact congrArg Prod.fst he
end Slots

/-- The old reservoir embedding is an actual current-graph homomorphism. -/
def bulkHom (U : Finset V) : graph H U →g H where
  toFun := Subtype.val
  map_rel' := fun h => h

variable {H} {U T : Finset V} {rdeg : V → ℝ} {N d g : ℝ} {cap n : ℕ}
variable (B : BulkData H U T rdeg N d g cap) (S : Slots T n)
namespace BulkData
include B
lemma outside (u : Vertex U) {t : V} (ht : t ∈ T) : (u : V) ≠ t := by
  intro he
  exact Finset.disjoint_left.mp B.disjoint u.2 (he.symm ▸ ht)
lemma reference_pos {t : V} (ht : t ∈ T) : 0 < rdeg t := B.d_pos.trans_le (B.terminal_minimum t ht)
lemma bulk_order : (Fintype.card (Vertex U) : ℝ) ≤ N := by
  exact (show (Fintype.card (Vertex U) : ℝ) ≤ (Fintype.card V : ℝ) by
    exact_mod_cast Fintype.card_le_of_injective (Subtype.val : Vertex U → V) Subtype.val_injective).trans B.order
lemma bulk_max (v : Vertex U) : ((graph H U).degree v : ℝ) ≤ N := by
  exact (show ((graph H U).degree v : ℝ) ≤ Fintype.card (Vertex U) by
    exact_mod_cast (graph H U).degree_lt_card_verts v |>.le).trans B.bulk_order
lemma access_nonempty {t : V} (ht : t ∈ T) : (StarWindowInduced.access H U t).Nonempty := by
  apply Finset.card_pos.mp
  have hr := B.reference_pos ht
  have ha := B.access t ht
  rw [← access_card] at ha
  exact_mod_cast (show (0 : ℝ) < (StarWindowInduced.access H U t).card by linarith)
end BulkData

/-- The pre-taboo request uses the FULL actual access rows in U2. -/
def baseRequest (i : Fin n) : Request (graph H U) (bulkHom H U) (S.left i) (S.right i) where
  leftAccess := StarWindowInduced.access H U (S.left i)
  rightAccess := StarWindowInduced.access H U (S.right i)
  left_nonempty := B.access_nonempty (S.left_mem i)
  right_nonempty := B.access_nonempty (S.right_mem i)
  left_adj := fun u hu => (mem_access H U (S.left i) u).mp hu
  right_adj := fun u hu => (mem_access H U (S.right i) u).mp hu
  injective := Subtype.val_injective
  left_external := fun u => B.outside u (S.left_mem i)
  right_external := fun u => B.outside u (S.right_mem i)
  distinct := S.distinct i

/-- Guard needed only at unreachable histories; supported histories satisfy it. -/
def Small {j : ℕ} (h : History (PathAlphabet H) j) : Prop :=
  ∀ i, (alphabetInterior H (h i)).card ≤ ell N g d + 1

/-- ALL previous physical interiors are pulled back, not only their ends. -/
def taboo {j : ℕ} (h : History (PathAlphabet H) j) : Finset (Vertex U) :=
  physicalTaboo (graph H U) (bulkHom H U) (fullTaboo (fun i => alphabetInterior H (h i)))

lemma taboo_card {j : ℕ} (h : History (PathAlphabet H) j) (hs : Small (N := N) (g := g) (d := d) h) :
    (taboo (U := U) h).card ≤ j * (ell N g d + 1) :=
  physical_history_card (graph H U) (bulkHom H U) Subtype.val_injective _ hs

namespace BulkData
include B
lemma taboo_bound {j : ℕ} (h : History (PathAlphabet H) j) (hj : j ≤ cap)
    (hs : Small (N := N) (g := g) (d := d) h) :
    ((taboo (U := U) h).card : ℝ) ≤ g / 32768 ∧
      ((taboo (U := U) h).card : ℝ) ≤ d / 16 := by
  have hc : ((taboo (U := U) h).card : ℝ) ≤ (cap : ℝ) * (ell N g d + 1) := by
    exact_mod_cast (taboo_card h hs).trans (Nat.mul_le_mul_right _ hj)
  exact ⟨hc.trans B.taboo_gap, hc.trans B.taboo_degree⟩
lemma minimum_margin {j : ℕ} (h : History (PathAlphabet H) j) (hj : j ≤ cap)
    (hs : Small (N := N) (g := g) (d := d) h) (v : Vertex U) :
    d / 16 + ((taboo (U := U) h).card : ℝ) ≤ ((graph H U).degree v : ℝ) := by
  linarith [(B.taboo_bound h hj hs).2, B.minimum v]
lemma gap_margin {j : ℕ} (h : History (PathAlphabet H) j) (hj : j ≤ cap)
    (hs : Small (N := N) (g := g) (d := d) h) :
    g / 32768 ≤ g / 16384 - ((taboo (U := U) h).card : ℝ) := by
  linarith [(B.taboo_bound h hj hs).1]
lemma access_margin {j : ℕ} (h : History (PathAlphabet H) j) (hj : j ≤ cap)
    (hs : Small (N := N) (g := g) (d := d) h) {t : V} (ht : t ∈ T) :
    rdeg t / 16 + ((taboo (U := U) h).card : ℝ) ≤ ((StarWindowInduced.access H U t).card : ℝ) := by
  have hd := B.terminal_minimum t ht
  have ha := B.access t ht
  rw [← access_card] at ha
  linarith [(B.taboo_bound h hj hs).2]
lemma access_alive {j : ℕ} (h : History (PathAlphabet H) j) (hj : j ≤ cap)
    (hs : Small (N := N) (g := g) (d := d) h) {t : V} (ht : t ∈ T) :
    ((taboo (U := U) h).card : ℝ) < ((StarWindowInduced.access H U t).card : ℝ) := by
  linarith [B.access_margin h hj hs ht, B.reference_pos ht]
end BulkData

/-- Actual new current minimum, gap, and time; all graph inputs are derived. -/
def mixing {j : ℕ} (h : History (PathAlphabet H) j) (hj : j ≤ cap)
    (hs : Small (N := N) (g := g) (d := d) h) : MixingData (survivorGraph (graph H U) (taboo h)) :=
  windowData (graph H U) (taboo h) B.N_pos B.g_pos B.d_pos B.bulk_order B.bulk_max
    (B.minimum_margin h hj hs) B.gap (B.gap_margin h hj hs)

@[simp] lemma mixing_length {j : ℕ} (h : History (PathAlphabet H) j) (hj : j ≤ cap)
    (hs : Small (N := N) (g := g) (d := d) h) : (mixing B h hj hs).length = ell N g d := rfl

/-- Both access sets are rebuilt on precisely the same realized survivor. -/
def request {j : ℕ} (h : History (PathAlphabet H) j) (hj : j ≤ cap)
    (hs : Small (N := N) (g := g) (d := d) h) (i : Fin n) :
    Request (survivorGraph (graph H U) (taboo h))
      (survivorHom (graph H U) (bulkHom H U) (taboo h)) (S.left i) (S.right i) :=
  afterTaboo (graph H U) (baseRequest B S i) (taboo h)
    (B.access_alive h hj hs (S.left_mem i)) (B.access_alive h hj hs (S.right_mem i))

lemma request_left {j : ℕ} (h : History (PathAlphabet H) j) (hj : j ≤ cap)
    (hs : Small (N := N) (g := g) (d := d) h) (i : Fin n) :
    rdeg (S.left i) / 16 ≤ ((request B S h hj hs i).leftAccess.card : ℝ) := by
  have hh := survivorAccess_lower (taboo (U := U) h) (StarWindowInduced.access H U (S.left i))
  have ha := B.access_margin h hj hs (S.left_mem i)
  change _ ≤ ((survivorAccess (taboo h) (StarWindowInduced.access H U (S.left i))).card : ℝ)
  linarith
lemma request_right {j : ℕ} (h : History (PathAlphabet H) j) (hj : j ≤ cap)
    (hs : Small (N := N) (g := g) (d := d) h) (i : Fin n) :
    rdeg (S.right i) / 16 ≤ ((request B S h hj hs i).rightAccess.card : ℝ) := by
  have hh := survivorAccess_lower (taboo (U := U) h) (StarWindowInduced.access H U (S.right i))
  have ha := B.access_margin h hj hs (S.right_mem i)
  change _ ≤ ((survivorAccess (taboo h) (StarWindowInduced.access H U (S.right i))).card : ℝ)
  linarith

/-- A normalized, edge-free fallback; it is never used at a reachable live slot. -/
def idle : PathAlphabet H := ⟨B.nonempty.choose, B.nonempty.choose, ⟨.nil, .nil⟩⟩

/-- The requested ADAPTIVE process. The alphabet does not change with the
survivor subtype. No already-drawn path law is conditioned on avoidance. -/
def kernel (hn : n ≤ cap) (j : ℕ) (h : History (PathAlphabet H) j) : Distribution (PathAlphabet H) :=
  if hj : j < n then
    if hs : Small (N := N) (g := g) (d := d) h then
      (request B S h (hj.le.trans hn) hs ⟨j,hj⟩).alphabetLaw (mixing B h (hj.le.trans hn) hs)
    else Distribution.pointMass (idle B)
  else Distribution.pointMass (idle B)

end StarWindowBridgeSchedule
