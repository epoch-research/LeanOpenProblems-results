import Submission.Stage

/-!
# Edges within a slice

Earlier layers keep their exact link description. In a putative triangle in a
slice, the edges to the latest vertex force the two earlier histories to agree
at the middle level, ruling out the edge between them.
-/

namespace Erdos595.Construction

universe u

variable {I : Type u} [LinearOrder I] {B : Base I} {U : Arena B} [Nonempty U.V]
  {c : U.V → U.V → ℕ} {j : I} (F : Past U j) (ok : Sound c F)

include ok

/-- The link at level `k`, expressed in terms of the vertices and records of the full past. -/
theorem past_link {i k : I} (hik : i < k) (hkj : k < j) {w z : Hist B}
    (hw : live F w) (hd : record F w = record F z) :
    (U.g.Adj (old F i w) (old F k z) ↔ B.p k w.1 = B.q k z.1) ∧
    (B.p k w.1 = B.q k z.1 → c (old F i w) (old F k z) = (F k hkj).h w i) := by
  rw [old_of_lt F (hik.trans hkj), old_of_lt F hkj]
  exact (ok k hkj).link i hik w z (live_before F hkj hw) (record_before F hkj hd) (hw k hkj)

/-- The vertices selected by a single slice span no triangle. -/
theorem slice_tri : ∀ t i w k z l v, slice F t i w → slice F t k z → slice F t l v →
    U.g.Adj (old F i w) (old F k z) → U.g.Adj (old F i w) (old F l v) →
    U.g.Adj (old F k z) (old F l v) → False := by
  intro t i w k z l v hi hk hl eik eil ekl
  -- Order the first pair, then insert the third vertex into that order.
  wlog! hik : i ≤ k generalizing i w k z l v
  · exact this k z i w l v hk hi hl eik.symm ekl eil hik.le
  wlog! hkl : k ≤ l generalizing i w k z l v
  · rcases le_total i l with hil | hli
    · exact this i w l v k z hi hl hk eil eik ekl.symm hil hkl.le
    · exact this l v i w k z hl hi hk eil.symm ekl.symm eik hli hik
  -- Adjacent vertices cannot have equal levels.
  have strict {a b : I} {x y : Hist B} (hab : a ≤ b) (ha : a < j) (hb : b < j)
      (e : U.g.Adj (old F a x) (old F b y)) : a < b := by
    refine lt_of_le_of_ne hab fun he => U.horiz _ _ ?_ e
    simpa only [old_of_lt F ha, old_of_lt F hb, (ok a ha).lev, (ok b hb).lev] using he
  have hik' := strict hik hi.1 hk.1 eik
  have hkl' := strict hkl hk.1 hl.1 ekl
  have key {a b : I} {x y : Hist B} (hab : a < b) (hx : slice F t a x) (hy : slice F t b y)
      (e : U.g.Adj (old F a x) (old F b y)) : B.p b x.1 = B.q b y.1 :=
    (past_link F ok hab hy.1 hx.2.1 (hx.2.2.1.trans hy.2.2.1.symm)).1.mp e
  -- Both earlier histories have the same p-key at l, hence also at k.
  have pil := key (hik'.trans hkl') hi hl eil
  have pkl := key hkl' hk hl ekl
  have agree := (B.res hkl' (pil.trans pkl.symm)).1
  exact B.ne k z.1 (agree.symm.trans (key hik' hi hk eik))

end Erdos595.Construction
