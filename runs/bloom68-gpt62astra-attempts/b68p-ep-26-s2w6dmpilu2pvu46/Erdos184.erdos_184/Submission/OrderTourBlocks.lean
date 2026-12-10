import Submission.Words

/-! Two coordinates for an incidence: an edge and endpoint, or a two-neighbor block
and position in the block. Hall's theorem balances the two positions in every block. -/
namespace EG.OrderTourAux

open Finset

/-- Hall's condition by counting the incidences above a set of edges. -/
private theorem blockSDR {A B : Type*} [Fintype A] [DecidableEq B]
    (blocks : A → Finset B) (hA : ∀ e, (blocks e).card = 2)
    (hB : ∀ b, (univ.filter (fun e => b ∈ blocks e)).card ≤ 2) :
    ∃ f : A → B, Function.Injective f ∧ ∀ e, f e ∈ blocks e := by
  classical
  apply (Finset.all_card_le_biUnion_card_iff_existsInjective' blocks).mp
  intro s
  let t := s.biUnion blocks
  let r := fun e b => b ∈ blocks e
  have h : s.card * 2 ≤ t.card * 2 := Finset.card_mul_le_card_mul r (fun e he => by
    have hs : blocks e ⊆ t := fun b hb => mem_biUnion.mpr ⟨e,he,hb⟩
    have eq : t.bipartiteAbove r e = blocks e := by ext b; simp [Finset.bipartiteAbove, r]; tauto
    rw [eq,hA]) (fun b _ => by
      refine (Finset.card_le_card ?_).trans (hB b)
      intro e he; exact mem_filter.mpr ⟨mem_univ _, (Finset.mem_filter.mp he).2⟩)
  change s.card ≤ t.card
  omega

/-- A perfect matching of edges to blocks; the complementary choices also give
    a perfect matching, since there are exactly two incidences per block. -/
theorem matchEnds {A B : Type*} [Fintype A] [Fintype B]
    (m : A × Bool ≃ B × Bool) (hne : ∀ e, (m (e,false)).1 ≠ (m (e,true)).1) :
    ∃ t : A → Bool, Function.Bijective (fun e => (m (e,t e)).1) ∧
      Function.Bijective (fun e => (m (e,!(t e))).1) := by
  classical
  let blocks (e : A) : Finset B := {(m (e,false)).1, (m (e,true)).1}
  have memB (e : A) (b : B) : b ∈ blocks e ↔ ∃ s : Bool, (m (e,s)).1 = b := by
    simp [blocks, Bool.exists_bool, eq_comm]
  have cap (b : B) : (univ.filter (fun e => b ∈ blocks e)).card ≤ 2 := by
    let back (s : Bool) := (m.symm (b,s)).1
    suffices hs : univ.filter (fun e => b ∈ blocks e) ⊆ univ.image back from
      (card_le_card hs).trans ((card_image_le).trans_eq (by simp))
    intro e he
    obtain ⟨s, hs⟩ := (memB e b).mp (mem_filter.mp he).2
    apply mem_image.mpr
    refine ⟨(m (e,s)).2, mem_univ _, ?_⟩
    simp [back, ← hs]
  obtain ⟨f,hf,hmem⟩ := blockSDR blocks (fun e => by simp [blocks, hne e]) cap
  choose t ht using fun e => (memB e (f e)).mp (hmem e)
  have hc : Fintype.card A = Fintype.card B := by
    have h := Fintype.card_congr m
    simp only [Fintype.card_prod, Fintype.card_bool] at h
    omega
  have bf := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,hc⟩
  refine ⟨t, by simpa only [ht] using bf, (Fintype.bijective_iff_surjective_and_card _).mpr ⟨?_,hc⟩⟩
  intro b
  obtain ⟨a, ha⟩ := bf.surjective b
  let z := (m (a,t a)).2
  obtain ⟨⟨e,s⟩, hs⟩ := m.surjective (b,!z)
  have hb : (m (e,s)).1 = b := congrArg Prod.fst hs
  have hn : s ≠ t e := by
    intro he
    subst s
    have hsame : e = a := hf (((ht e).symm.trans hb).trans ha.symm)
    subst e
    have hz : z = !z := congrArg Prod.snd hs
    exact (show ∀ b : Bool, b ≠ !b by decide) z hz
  have hc' : (!t e) = s := (show ∀ a b : Bool, a ≠ b → (!b) = a by decide) _ _ hn
  exact ⟨e, by simpa only [hc'] using hb⟩

variable {E : ES} {S : VS}

abbrev Inc (E : ES) (S : VS) := Σ x : S, ↥(nb E S x)
abbrev Block (E : ES) (S : VS) := Σ x : S, Fin ((nb E S x).card / 2)

/-- Splitting a sorted row of even length into full blocks of size two. -/
def twoIdx (n : ℕ) (hn : Even n) : Fin (n / 2) × Bool ≃ Fin n where
  toFun q := ⟨2 * q.1.val + q.2.toNat, by
    have hi := q.1.isLt
    cases q.2 <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega⟩
  invFun i := ⟨⟨i.val / 2, by obtain ⟨k,hk⟩ := hn; have hi := i.isLt; omega⟩,
    decide (i.val % 2 = 1)⟩
  left_inv := by rintro ⟨i,b⟩; cases b <;> simp [Prod.ext_iff, Fin.ext_iff]; omega
  right_inv := by
    intro i
    apply Fin.ext
    change 2 * (i.val / 2) + (decide (i.val % 2 = 1)).toNat = i.val
    by_cases hi : i.val % 2 = 1 <;> simp [hi] <;> omega

def row (hev : ∀ x ∈ S, Even (nb E S x).card) (x : S) :
    Fin ((nb E S x).card / 2) × Bool ≃ ↥(nb E S x) :=
  (twoIdx _ (hev _ x.2)).trans ((nb E S x).orderIsoOfFin rfl).toEquiv

def slots (hev : ∀ x ∈ S, Even (nb E S x).card) : Block E S × Bool ≃ Inc E S :=
  (Equiv.sigmaProdDistrib _ _).trans (Equiv.sigmaCongrRight (row hev))

/-- Low and high endpoint of a simple, canonically written edge. -/
def endpoint (e : Edge) : Bool → ℕ
  | false => e.1
  | true => e.2

theorem ed_ends {e : Edge} (he : e.1 < e.2) (s : Bool) :
    ed (endpoint e s) (endpoint e (!s)) = e := by
  cases s <;> simp [endpoint, ed, min_eq_left he.le, max_eq_right he.le,
    min_eq_right he.le, max_eq_left he.le]

/-- For either endpoint, the other endpoint is in its neighbor row. -/
def atEnd (h : On E S) (e : E) (s : Bool) : Inc E S :=
  ⟨⟨endpoint e s, by cases s <;> first | exact (h _ e.2).2.1 | exact (h _ e.2).2.2⟩,
   ⟨endpoint e (!s), Finset.mem_filter.mpr ⟨by cases s <;> first | exact (h _ e.2).2.1 | exact (h _ e.2).2.2,
     by rw [ed_ends (h _ e.2).1]; exact e.2⟩⟩⟩

private theorem inc_ext {q r : Inc E S} (hv : q.1.val = r.1.val) (hn : q.2.val = r.2.val) : q = r := by
  rcases q with ⟨x,y⟩; rcases r with ⟨x',y'⟩
  obtain rfl : x = x' := Subtype.ext hv
  exact congrArg (Sigma.mk x) (Subtype.ext hn)

/-- Two incidences for each edge, expressed as positions in neighbor rows. -/
def ends (h : On E S) : ↥E × Bool ≃ Inc E S where
  toFun q := atEnd h q.1 q.2
  invFun q := (⟨ed q.1 q.2, (Finset.mem_filter.mp q.2.2).2⟩, decide (q.2.val < q.1.val))
  left_inv := by
    rintro ⟨e,s⟩
    apply Prod.ext
    · exact Subtype.ext (ed_ends (h _ e.2).1 s)
    · have he := (h _ e.2).1
      cases s <;> simp [atEnd, endpoint, he, not_lt_of_ge he.le]
  right_inv := by
    rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩
    have hne := (h.ed (Finset.mem_filter.mp hy).2).1
    rcases lt_or_gt_of_ne hne with hxy | hyx
    · apply inc_ext <;> simp [atEnd, endpoint, ed, min_eq_left hxy.le, max_eq_right hxy.le, not_lt_of_ge hxy.le]
    · apply inc_ext <;> simp [atEnd, endpoint, ed, min_eq_right hyx.le, max_eq_left hyx.le, hyx]

/-- The block and local slot belonging to a given endpoint of an edge. -/
def coords (h : On E S) (hev : ∀ x ∈ S, Even (nb E S x).card) :
    ↥E × Bool ≃ Block E S × Bool := (ends h).trans (slots hev).symm

theorem coord_center (h : On E S) (hev : ∀ x ∈ S, Even (nb E S x).card) (e : E) (s : Bool) :
    ((coords h hev (e,s)).1.1 : ℕ) = endpoint e s := rfl

theorem coord_neighbor (h : On E S) (hev : ∀ x ∈ S, Even (nb E S x).card) (e : E) (s : Bool) :
    (row hev (coords h hev (e,s)).1.1 ((coords h hev (e,s)).1.2, (coords h hev (e,s)).2) : ℕ) =
      endpoint e (!s) := by
  have hq : slots hev (coords h hev (e,s)) = ends h (e,s) := (slots hev).apply_symm_apply _
  exact congrArg (fun q : Inc E S => q.2.val) hq

/-- Orient by the matching. Both the outgoing and the incoming blocks index edges bijectively. -/
theorem orientation (h : On E S) (hev : ∀ x ∈ S, Even (nb E S x).card) :
    ∃ t : ↥E → Bool, Function.Bijective (fun e => (coords h hev (e,t e)).1) ∧
      Function.Bijective (fun e => (coords h hev (e,!(t e))).1) := by
  apply matchEnds
  intro e eq
  have hh := congrArg (fun b : Block E S => b.1.val) eq
  exact (Nat.ne_of_lt (h _ e.2).1) hh

end EG.OrderTourAux
