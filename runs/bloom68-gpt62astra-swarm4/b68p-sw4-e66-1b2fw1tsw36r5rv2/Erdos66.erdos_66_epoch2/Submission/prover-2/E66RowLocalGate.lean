import Submission.E66RowLocal
import Submission.E66BiGate

/-! # Actual frozen rows for far and two-address gates

A physical row is extended to a shift without extending it to a common master table:
the two scalar arguments in `E66BiGate.Cap` remain independent even when their
addresses coincide. No cardinality assumption appears among the inputs.
-/
noncomputable section
namespace E66RowLocal
open E66Layout E66Layout.SitePlan E66Incidence E66Far E66BiGate
open scoped Classical

def coord (d : Address) (τ : Shift) : E66PhysicalGraph.Row := ⟨d.1,d.2.1,d.2.2,τ⟩

/-- Actual native units/wrappers and signed-cycle products. The two zero shift fields
are immaterial: slopes only depend on the link and its own row tag. -/
structure Arith (P : SitePlan) (d e : Address) (U : ℕ) : Prop where
  native : NativeBounds P (coord d 0) (coord e 0) U
  products : Products P (coord d 0) (coord e 0)

/-- Placement, legal erasures and concrete arithmetic on a pair of addresses. -/
structure Pair (P : SitePlan) (d e : Address) (D : Finset Link) (U : ℕ) : Prop extends Arith P d e U where
  frame : Frame P d.1 e.1 U
  pos : 0 < U
  erase : Erasable (P.layout d.1) (P.layout e.1) D

def rowShift (P : SitePlan) (d : Address) (r : P.Row d) : Shift := fun _ _ _ l =>
  if h : l ∈ (P.layout d.1).links then (r ⟨l,h⟩).val else 0

theorem atAddr_of_eq {P : SitePlan} {a : ℕ} {d : Address} (τ : Shift) (ad : P.addr a = d) :
    (coord d τ).atAddr P a := by subst d; exact ⟨rfl,rfl⟩

theorem tests_of_frozen {P : SitePlan} {d : Address} {a : ℕ} {D : Finset Link} {r : P.Row d}
    (ad : P.addr a = d) (h : P.FrozenPass d.1 a D r) :
    (coord d (rowShift P d r)).tests P ((P.layout d.1).links \ D) a := by
  obtain ⟨_,tag⟩ := atAddr_of_eq (rowShift P d r) ad
  change P.tag d.1 a = d.2.2 at tag
  intro l hl; obtain ⟨hl,hn⟩ := Finset.mem_sdiff.mp hl
  have sat := h ⟨l,hl⟩ (by simp [hn])
  change P.denom l d.2.2 * P.dat l.ys a ≡ (P.dat l.xs a)^2 + P.denom l d.2.2 *
    (if l ∈ P.active d.1 then rowShift P d r d.1 d.2.1 d.2.2 l else 0) [MOD P.prime l.bits]
  simpa only [rowShift,dif_pos hl,SitePlan.LinkPass,tag] using sat

theorem allowed_of_pass {P : SitePlan} {d : Address} {a : ℕ} {r : P.Row d}
    (h : P.PassAt d.1 a r) : P.allowedAt (rowShift P d r) d.1 a := by
  intro l hl; simpa only [SitePlan.curve, SitePlan.offset, rowShift, dif_pos hl] using h ⟨l,hl⟩

/-- One literal f96 cell after deleting tests on the LEFT. No deletion nor units are
silently imposed on the right. The conventional cap with no erasures takes `D = ∅`. -/
theorem cell_frozen_le {P : SitePlan} {n U : ℕ} {S : Finset ℕ} {d e : Address} {D : Finset Link}
    (h : Pair P d e D U) (le : ∀ a ∈ cell P n S d e, a ≤ n) (r : P.Row d) (u : P.Row e) :
    frozenCount P d.1 D (rightSites P n S d e u) r ≤ bound P d.1 U := by
  unfold frozenCount
  apply card_cell (o := coord d (rowShift P d r)) (r := coord e (rowShift P e u)) (v := n)
    h.frame h.pos h.erase ⟨h.native.left,h.native.right⟩ h.products
  intro a ha; obtain ⟨hrs,old⟩ := Finset.mem_filter.mp ha
  obtain ⟨hc,newp⟩ := Finset.mem_filter.mp hrs
  obtain ⟨_,ad,ae⟩ := Finset.mem_filter.mp hc
  exact ⟨le a hc, atAddr_of_eq _ ad, atAddr_of_eq _ ae, tests_of_frozen ad old, allowed_of_pass newp⟩

/-- A possibly different wrapper budget on each occupied cell. Pairs of addresses which
do not occur in `S` have zero candidates and need neither a frame nor native data. -/
theorem cap_of_pairs {P : SitePlan} {n : ℕ} {S : Finset ℕ} {del : Address → Address → Finset Link}
    {C : Address → Address → ℕ} (le : ∀ a ∈ S, a ≤ n)
    (sup : ∀ a ∈ S, ∃ U, Pair P (P.addr a) (P.addr (n-a)) (del (P.addr a) (P.addr (n-a))) U ∧
      bound P (P.era a) U ≤ C (P.addr a) (P.addr (n-a))) : Cap P n S del C := by
  intro d _ e _ r u
  by_cases hn : (cell P n S d e).Nonempty
  · obtain ⟨a,ha⟩ := hn
    obtain ⟨ha,ad,ae⟩ := Finset.mem_filter.mp ha
    obtain ⟨U,data,lim⟩ := sup a ha
    subst d; subst e
    exact (cell_frozen_le data (fun b hb => le b (Finset.mem_filter.mp hb).1) r u).trans lim
  · simp only [frozenCount,rightSites,Finset.not_nonempty_iff_eq_empty.mp hn,Finset.filter_empty,Finset.card_empty,Nat.zero_le]

theorem units_of_arith {P : SitePlan} {n : ℕ} {S : Finset ℕ} (del : Address → Address → Finset Link)
    (sup : ∀ a ∈ S, ∃ U, Arith P (P.addr a) (P.addr (n-a)) U) : Units P n S del := by
  intro a ha l hl hz
  obtain ⟨U,data⟩ := sup a ha
  have phys := (Finset.mem_inter.mp (Finset.mem_inter.mp hl).2).1
  apply (data.native.left l phys).1
  exact (ZMod.natCast_eq_zero_iff ..).mpr (Nat.dvd_of_mod_eq_zero hz)

/-- Checks for a fixed left row and one right-era piece. `arith` is required only at
represented addresses of that piece, not at unused high/low tags, nor at all integers. -/
structure RowInput (P : SitePlan) (n : ℕ) (d : Address) (t : ℕ) (D : Finset Link) (S : Finset ℕ) (U : ℕ) : Prop where
  frame : Frame P d.1 t U
  pos : 0 < U
  erase : Erasable (P.layout d.1) (P.layout t) D
  period : (P.layout d.1).period ≤ (P.layout t).period
  tag : 0 < P.tagMod t
  sites : ∀ a ∈ S, P.addr a = d → a ≤ n ∧ P.era (n-a) = t ∧ Arith P d (P.addr (n-a)) U

/-- Pointwise f87 old-row bound with a general common tag divisor. -/
theorem row_frozen_le_reduced {P : SitePlan} {F : Batch} {n g t U m : ℕ} {d : Address}
    (inp : RowInput P n d t (F.del d g) (F.piece g) U) (hm : 0 < m) (left : m ∣ P.tagMod d.1)
    (right : m ∣ P.tagMod t) (y : P.Master) (r : P.Row d) :
    frozenCount P d.1 (F.del d g) (F.right P n d g y) r ≤ 2*(P.tagMod t / m)*bound P d.1 U := by
  unfold frozenCount
  apply card_row_reduced (o := coord d (rowShift P d r)) (τ := P.shift y) (v := n)
    inp.period inp.tag hm left right inp.frame inp.pos inp.erase
  · intro a ha
    obtain ⟨hr,_⟩ := Finset.mem_filter.mp ha
    obtain ⟨hs,ad,_⟩ := Finset.mem_filter.mp hr
    obtain ⟨_,era,ar⟩ := inp.sites a hs ad
    have ae : P.addr (n-a) = (t,P.idx t (n-a),P.tag t (n-a)) := by rw [addr,era]; rfl
    rw [ae] at ar; exact ⟨⟨ar.native.left,ar.native.right⟩,ar.products⟩
  · intro a ha
    obtain ⟨hr,old⟩ := Finset.mem_filter.mp ha
    obtain ⟨hs,ad,newp⟩ := Finset.mem_filter.mp hr
    obtain ⟨le,era,_⟩ := inp.sites a hs ad
    exact ⟨le,atAddr_of_eq _ ad,tests_of_frozen ad old,era ▸ newp⟩

/-- Unrelated pitches: there are at most `2*m_new` represented right addresses. -/
theorem row_frozen_le {P : SitePlan} {F : Batch} {n g t U : ℕ} {d : Address}
    (inp : RowInput P n d t (F.del d g) (F.piece g) U) (y : P.Master) (r : P.Row d) :
    frozenCount P d.1 (F.del d g) (F.right P n d g y) r ≤ 2*P.tagMod t*bound P d.1 U := by
  simpa only [Nat.div_one] using row_frozen_le_reduced inp (m := 1) (by decide) (one_dvd _) (one_dvd _) y r

/-- The local f87 `Geometry` field itself. The caller can use `m=1`, the common tag
pitch, or their gcd. Data for an empty left-address/piece pair are not demanded. -/
theorem geometry {F : Batch} {P : SitePlan} {n : ℕ}
    (sup : ∀ d ∈ F.old P, ∀ g ∈ F.kinds, (∃ a ∈ F.piece g, P.addr a = d) →
      ∃ t U m, RowInput P n d t (F.del d g) (F.piece g) U ∧ 0 < m ∧ m ∣ P.tagMod d.1 ∧
        m ∣ P.tagMod t ∧ 2*(P.tagMod t / m)*bound P d.1 U ≤ F.limit d g) : F.Geometry P n := by
  intro d hd g hg y r
  by_cases occ : ∃ a ∈ F.piece g, P.addr a = d
  · obtain ⟨_,_,_,inp,hm,hl,hr,lim⟩ := sup d hd g hg occ
    exact (row_frozen_le_reduced inp hm hl hr y r).trans lim
  · have empty : F.right P n d g y = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro a ha; obtain ⟨ha,ad,_⟩ := Finset.mem_filter.mp ha; exact occ ⟨a,ha,ad⟩
    simp only [empty,frozenCount,Finset.filter_empty,Finset.card_empty,Nat.zero_le]

end E66RowLocal
