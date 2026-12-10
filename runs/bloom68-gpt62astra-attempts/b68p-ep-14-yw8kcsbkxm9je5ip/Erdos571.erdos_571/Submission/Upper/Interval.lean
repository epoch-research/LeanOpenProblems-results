import Submission.Upper.IntervalFees
import Submission.Upper.IntervalInterface
import Submission.Upper.IntervalTree
import Submission.Upper.BatchState

/-! # Concrete interval batch cuts — public entry point

Work in `Erdos571.Hub.Interval`. Supply `B : Hub.Interval h` (fields `l`,
`r`, `le`), terminal counts `a : Hub.Hubs h → ℕ`, and `hk : 2 ≤ k`.

* **Physical drawing:** `B.shape hk : Batch.Shape (B.graph hk) (B.Out a) k`.
  `place` embeds the nominal short/terminal, hub and link-internal slots in
  `Hub.Role a k`. `shortName`, `termName`, `wire`, `origin` and `stop` are the
  physical names. `drawn` enumerates precisely the forward edges. The
  restriction `treeGraph` to the represented roles is a tree (`isTree`).
  `next_iff` and `private_iff` expose its component geometry without walks.
* **Interfaces:** `leftCap`/`rightCap` are predicates by original role, not
  just hub sets. `caps_disjoint`, `left_overlap`, `right_overlap` and
  `miss_right_disjoint` give their exact contact with the batch. In the
  two-cap singleton, `zeroTerm` is the replaced terminal, if there is one;
  `same_borrower` shows that the released hub can only be borrowed by
  that very original terminal slot, even across different cuts.
* **Bins:** `B.rowKey hk` reads all of `B.frozen hk`; `pinned` decodes any
  frozen coordinate. `B.mult hk O b t` counts **all** originals in bin `b`
  of batch support `t`. `bounds` gives a single `extensionFee` for all these
  fibres. `fee` bounds the actual key count times `maxMult` by
  `feeConst k s * n^(1+B.Y a) * D^(b a k - (k*B.Y a+B.u))`, `n = |V|`.
  Here `z = #internal + #terms`, `Y = z + U₀`, `u = #inside`. `edge_account`
  has the untruncated additive identity. All degree exponents and starts
  come from constructed exposure scripts, including in a terminal-free gap.
* **Hand-off:** `cutOfLayout` and `codes` add the physical cut and paid-for
  exposure combinatorics to *your* layout function. No layout, old component
  certificate, ledger, or growth test is assumed by the geometry or counts.
-/

namespace Erdos571.Hub.Interval
open Finset SimpleGraph Batch
variable {h k : ℕ} (B : Interval h) {a : Hubs h → ℕ} (hk : 2 ≤ k)
variable {V : Type} {G : SimpleGraph V}

@[simp] theorem card_batchSupport (f : Row a k G) : (B.batchSupport hk f).card = k*B.z a+B.u+1 := by
  classical
  exact (card_image_of_injective (B.roles (a:=a) hk) f.injective).trans (B.card_roles hk)

/-- Root freezing premise in the form used by `Batch.Shape.uniform_resolved`. -/
theorem roots_pinned (O : Finset (Row a k G)) (b : ↥(B.frozen (a:=a) hk) → V) {v} (hv : v ∈ (B.shape hk).roots) :
    Pinned (binAt O (B.rowKey hk) b) (fun f ↦ ⇑f) v :=
  B.pinned hk O _ b ((B.mem_frozen hk).mpr (Or.inl hv))

theorem cap_pinned (O : Finset (Row a k G)) (b : ↥(B.frozen (a:=a) hk) → V) {v : Role a k}
    (hv : v ∈ B.leftCap ∨ v ∈ B.rightCap) : Pinned (binAt O (B.rowKey hk) b) (fun f ↦ ⇑f) v :=
  B.pinned hk O _ b ((B.mem_frozen hk).mpr (Or.inr hv))

/-- The only absent field of the cut is the downstream join layout. -/
def cutOfLayout (layout : ∀ C, (B.shape (a:=a) hk).Eligible C → Layout (B.shape hk) C) :
    Cut (template a k) (Row a k G) k where
  Bin := ↥(B.frozen (a:=a) hk) → V
  Link := B.Out a
  J := B.graph hk
  physical := B.physical hk
  shape := B.shape hk
  key := B.rowKey hk
  layout := layout

variable (layout : ∀ C, (B.shape (a:=a) hk).Eligible C → Layout (B.shape hk) C)

/-- Drop-in `Cut.Codes` for this layout, with no host-dependent choices. -/
noncomputable def codes (O : Finset (Row a k G)) : (B.cutOfLayout hk layout).Codes O (fun f ↦ ⇑f) where
  bins := (B.binReads hk).ops
  legalBins := (B.binReads hk).legal
  binCode _ _ _ _ he := (B.key_eq_iff hk).mpr (fun r hr ↦ he r ((B.binReads hk).covers hr))
  frozen := ↑(B.frozen (a:=a) hk)
  pinned b r hr := B.pinned hk O (fun f ↦ ⇑f) b hr
  ext := (B.extReads hk).ops
  legalExt := by
    change Read.Legal ((↑(B.frozen (a:=a) hk) : Set (Role a k)) ∪ (↑(B.roles (a:=a) hk) : Set (Role a k))) _
    rw [← coe_union]; exact (B.extReads hk).legal
  extCode := by
    intro f _ g _ _ he; apply Copy.ext; intro r; apply he r
    change r ∈ Read.finalRoles ((↑(B.frozen (a:=a) hk) : Set (Role a k)) ∪ (↑(B.roles (a:=a) hk) : Set (Role a k))) _
    rw [← coe_union]; exact (B.extReads hk).covers (Set.mem_univ r)
  short n p hm := (hm.elim ((B.binReads hk).length_eq n p) ((B.extReads hk).length_eq n p)).le

/-- The two concrete scripts as used by `Batch.pay_from_scripts`. The
additional `flowerCost P #roles` in that theorem is the classification
cost, not part of the cost of an original extension. -/
theorem codes_product (O : Finset (Row a k G)) (n D s : ℕ) :
    ((B.codes hk layout O).bins.map (Read.cost n D s)).prod * ((B.codes hk layout O).ext.map (Read.cost n D s)).prod ≤
    feeConst k s * n^(1+B.Y a) * D^(b a k-(k*B.Y a+B.u)) := B.script_product hk n D s

end Erdos571.Hub.Interval
