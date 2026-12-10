import Submission.Base
import Submission.Mode

/-!
# The two-coordinate graph

A vertex has a binary branch and a mode. At a labeled first split, the lower
vertex must have the designated mode, the upper vertex must lie on the designated
line, and the two modes must differ first in the designated source direction.
-/

namespace Erdos595.Comb

universe u
open SimpleGraph Set

private abbrev Vertex (L M : Type u) := (L → Bool) × M

private structure Data (I L M : Type u) where
  R : I → M → M → Prop
  src : L → I
  dst : L → I
  fixedMode : L → M
  line : L → Set M

private structure Arc {I L M : Type u} [LT I] [LT L] (D : Data I L M)
    (a : L) (x y : Vertex L M) : Prop where
  before : ∀ t < a, x.1 t = y.1 t
  zero : x.1 a = false
  one : y.1 a = true
  fixed_eq : x.2 = D.fixedMode a
  mem : y.2 ∈ D.line a
  isLine : (D.line a).Pairwise (D.R (D.dst a))
  rel : D.R (D.src a) x.2 y.2
  inc : D.src a < D.dst a

private def graph {I L M : Type u} [LT I] [LT L] (D : Data I L M) : SimpleGraph (Vertex L M) where
  Adj x y := ∃ a, Arc D a x y ∨ Arc D a y x
  symm := ⟨fun _ _ ⟨a,h⟩ => ⟨a, h.symm⟩⟩
  loopless := ⟨by
    rintro x ⟨a, h|h⟩ <;> exact Bool.false_ne_true (h.zero.symm.trans h.one)⟩

private theorem mode_ne {I L M : Type u} [LT I] [LT L] {D : Data I L M}
    (irr : ∀ {i p q}, D.R i p q → p ≠ q) {x y : Vertex L M} (e : (graph D).Adj x y) :
    x.2 ≠ y.2 := by
  rcases e with ⟨a, h | h⟩
  · exact irr h.rel
  · exact (irr h.rel).symm

/-- At its earliest split, any nontrivial finite clique has exactly one point on
its lower side; all the others land on a single mode line. -/
private theorem layer {I L M : Type u} [LinearOrder I] [LinearOrder L] (D : Data I L M)
    (irr : ∀ {i p q}, D.R i p q → p ≠ q) (s : Finset (Vertex L M))
    (hs : (graph D).IsClique s) (hsize : 1 < s.card) :
    ∃ x ∈ s, ∃ y ∈ s, ∃ a : L, Arc D a x y ∧ ∀ v ∈ s, v ≠ x → v.2 ∈ D.line a := by
  classical
  obtain ⟨u, v, hu, hv, huv⟩ := Finset.one_lt_card_iff.mp hsize
  have e0 := hs hu hv huv
  let lev (x y : Vertex L M) : L := if e : (graph D).Adj x y then e.choose else e0.choose
  have hlev (x y) (e : (graph D).Adj x y) : Arc D (lev x y) x y ∨ Arc D (lev x y) y x := by
    simpa only [lev, dif_pos e] using e.choose_spec
  obtain ⟨⟨x0,y0⟩, hxy0, hmin⟩ := s.offDiag.exists_min_image
    (fun p => lev p.1 p.2) ⟨(u,v), Finset.mem_offDiag.mpr ⟨hu,hv,huv⟩⟩
  obtain ⟨hx0,hy0,hne0⟩ := Finset.mem_offDiag.mp hxy0
  let a := lev x0 y0
  have cross (x y : Vertex L M) (hx : x ∈ s) (hy : y ∈ s)
      (h0 : x.1 a = false) (h1 : y.1 a = true) : Arc D a x y := by
    have hne : x ≠ y := fun he => by subst y; simp_all
    have hlow : a ≤ lev x y := hmin _ (Finset.mem_offDiag.mpr ⟨hx, hy, hne⟩ : (x,y) ∈ s.offDiag)
    have he := hlev _ _ (hs hx hy hne)
    have eq : a = lev x y := hlow.eq_of_not_lt (by
      intro hlt
      rcases he with h|h
      · exact Bool.false_ne_true (h0.symm.trans ((h.before a hlt).trans h1))
      · exact Bool.false_ne_true (h0.symm.trans ((h.before a hlt).symm.trans h1)))
    rw [← eq] at he
    rcases he with h|h
    · exact h
    · exact (Bool.false_ne_true (h.zero.symm.trans h1)).elim
  obtain ⟨x, hx, y, hy, A⟩ : ∃ x ∈ s, ∃ y ∈ s, Arc D a x y := by
    rcases hlev x0 y0 (hs hx0 hy0 hne0) with A|A
    · exact ⟨x0, hx0, y0, hy0, A⟩
    · exact ⟨y0, hy0, x0, hx0, A⟩
  refine ⟨x,hx,y,hy,a,A,?_⟩
  intro w hw hne
  cases e : w.1 a with
  | false =>
    have B := cross w y hw hy e A.one
    exact (mode_ne irr (hs hw hx hne) (B.fixed_eq.trans A.fixed_eq.symm)).elim
  | true => exact (cross x w hx hw A.zero e).mem

private theorem k4free {I L M : Type u} [LinearOrder I] [LinearOrder L] (D : Data I L M)
    (uniq : ∀ {i j p q}, D.R i p q → D.R j p q → i = j)
    (irr : ∀ {i p q}, D.R i p q → p ≠ q) : (graph D).CliqueFree 4 := by
  classical
  intro s hs
  obtain ⟨x,hx,y,hy,a,A,hline⟩ := layer D irr s hs.isClique (by rw [hs.card_eq]; decide)
  let t := s.erase x
  have ht : (graph D).IsNClique 3 t := hs.erase_of_mem hx
  have hA (w : Vertex L M) (hw : w ∈ t) : w.2 ∈ D.line a :=
    hline _ (Finset.mem_of_mem_erase hw) (Finset.ne_of_mem_erase hw)
  obtain ⟨z,hz,w,hw,b,B,hline'⟩ := layer D irr t ht.isClique (by rw [ht.card_eq]; decide)
  have hsrc := uniq B.rel (A.isLine (hA z hz) (hA w hw) (irr B.rel))
  let r := t.erase z
  have hr : (graph D).IsNClique 2 r := ht.erase_of_mem hz
  obtain ⟨u,v,hu,hv,hne⟩ := (Finset.one_lt_card_iff (s := r)).mp (show 1 < r.card by rw [hr.card_eq]; decide)
  have hB (w : Vertex L M) (hw : w ∈ r) : w.2 ∈ D.line b :=
    hline' _ (Finset.mem_of_mem_erase hw) (Finset.ne_of_mem_erase hw)
  have huv := mode_ne irr (hr.isClique hu hv hne)
  have hdst := uniq (B.isLine (hB u hu) (hB v hv) huv)
    (A.isLine (hA u (Finset.mem_of_mem_erase hu)) (hA v (Finset.mem_of_mem_erase hv)) huv)
  exact B.inc.ne (hsrc.trans hdst.symm)

private structure BigIndex : Type u where
  value : Set (Set (Set ℕ))

/-- The two scales interact through a line used *both* in the descriptor of a
base exit and in the color-matching test for modes. -/
theorem exists_graph : ∃ (V : Type u) (_ : Infinite V) (G : SimpleGraph V),
    G.CliqueFree 4 ∧ ∀ c : V → V → ℕ, ∃ a b z : V,
      G.Adj a b ∧ G.Adj a z ∧ G.Adj b z ∧ c a b = c a z ∧ c a z = c b z := by
  classical
  let I := BigIndex.{u}
  let : Nonempty I := ⟨⟨∅⟩⟩
  let : LinearOrder I := IsWellOrder.linearOrder WellOrderingRel
  let : WellFoundedLT I := ⟨WellOrderingRel.isWellOrder.wf⟩
  have big (g : I → Set (Set ℕ)) : ¬ Function.Injective g := fun hg =>
    Function.cantor_injective (fun a => g ⟨a⟩) (fun _ _ h => congrArg BigIndex.value (hg h))
  obtain ⟨M, R, unique, distinct, hm⟩ := Erdos595.Mask.exists_modes big
  let : Nonempty M := by
    obtain ⟨_,_,_,_,_,p,_⟩ := hm (fun _ _ _ _ _ => 0)
    exact ⟨p⟩
  let T := I × M × Set M
  let : LinearOrder T := IsWellOrder.linearOrder WellOrderingRel
  let : WellFoundedLT T := ⟨WellOrderingRel.isWellOrder.wf⟩
  let J := I ×ₗ T
  let desc (h i : I) (p : M) (U : Set M) : J := toLex (i,h,p,U)
  obtain ⟨L, ordL, lab, hb⟩ := Erdos595.Base.exists_base J (M → M → ℕ)
  let : LinearOrder L := ordL
  let D : Data I L M := ⟨R, fun t => (ofLex (lab t)).2.1, fun t => (ofLex (lab t)).1,
    fun t => (ofLex (lab t)).2.2.1, fun t => (ofLex (lab t)).2.2.2⟩
  let G := graph D
  have arrow (c : Vertex L M → Vertex L M → ℕ) :
      ∃ a b t, G.Adj a b ∧ G.Adj a t ∧ G.Adj b t ∧ c a b = c a t ∧ c a t = c b t := by
    let matrix (w v : L → Bool) (p q : M) := c (w,p) (v,q)
    obtain ⟨Z,X,l,hl,hsplit,hmat⟩ := hb matrix
    let d (h i : I) (p q : M) (U : Set M) := c (X (desc h i p U),p) (Z,q)
    obtain ⟨h,i,j,hhi,hij,p,q,z,U,V,hpq,hpz,hqz,hU,hV,hqU,hzU,hzV,hcol,hcol'⟩ := hm d
    let a := desc h i p U
    let b := desc i j q V
    have hab : a < b := Prod.Lex.left _ _ hij
    have build (s t : I) (v w : M) (W : Set M) (y : L → Bool)
        (hst : s < t) (hv : R s v w) (hW : W.Pairwise (R t)) (hw : w ∈ W)
        (pref : ∀ k < l (desc s t v W), y k = Z k) (high : y (l (desc s t v W)) = true) :
        G.Adj (X (desc s t v W),v) (y,w) := by
      let k := desc s t v W
      obtain ⟨hk, hpre, hz, _⟩ := hsplit k
      refine ⟨l k, Or.inl ⟨(fun a ha => (hpre a ha).trans (pref a ha).symm),
        hz, high, ?_, ?_, ?_, ?_, ?_⟩⟩
      · simp [D, hk, k, desc]
      · simpa [D, hk, k, desc] using hw
      · simpa [D, hk, k, desc] using hW
      · simpa [D, hk, k, desc] using hv
      · simpa [D, hk, k, desc] using hst
    have llt := hl hab
    refine ⟨(X a,p), (X b,q), (Z,z), build h i p q U (X b) hhi hpq hU hqU ?_ ?_,
      build h i p z U Z hhi hpz hU hzU (fun _ _ => rfl) (hsplit a).2.2.2,
      build i j q z V Z hij hqz hV hzV (fun _ _ => rfl) (hsplit b).2.2.2,
      ((congrFun (congrFun (hmat a b hab) p) q).trans hcol), hcol'⟩
    · exact fun k hk => (hsplit b).2.1 k (hk.trans llt)
    · exact ((hsplit b).2.1 (l a) llt).trans (hsplit a).2.2.2
  have hinf : Infinite (Vertex L M) := by
    apply not_finite_iff_infinite.mp
    intro h
    let : Finite (Vertex L M) := h
    obtain ⟨g, hg⟩ := Countable.exists_injective_nat (Vertex L M)
    obtain ⟨a,b,z,hab,_,_,_,he⟩ := arrow (fun a _ => g a)
    exact hab.ne (hg he)
  exact ⟨Vertex L M, hinf, G, k4free D unique distinct, arrow⟩

end Erdos595.Comb
