import Submission.TwoPath
import Submission.ChainStitch

/-! # Applying the dense-two-path test to the guarded skeleton

`Chain.Layout` supplies the parity decomposition (`ChainCaps`, `ChainForest`):
even stretches use successive two-edge caps; odd stretches retain pendant
stubs and cap at the primary on the observed side. Here the two *actual*
residual forests and all (slice,cap) requests are embedded simultaneously,
and `Stitch` turns them back into a side-prescribed copy of the ordinary power.
-/
namespace E571.Chain
open SimpleGraph Finset Piece TwoPath Erdos571Clean
noncomputable section
namespace Layout
variable {k : ℕ}

/-- Includes the capacity to insert one private middle per slice and cap. -/
def testThreshold (L : Layout k) (S : Piece) (t K den : ℕ) : ℕ :=
  let a := #(L.forestVerts S t false); let b := #(L.forestVerts S t true)
  max (threshold K den a b) (a+b+Fintype.card (L.Requests S t))

/-- Valid for *all* finite pieces, not just connected words. The group bit
is not a host colour: both forests' end roles land on `L.seen`. -/
theorem copy_of_dense_twoPath (L : Layout k) (S : Piece) (t : ℕ) {n d M K den : ℕ} (H : Host n)
    (hn : 0 < n) (hd : 0 < d) (reg : H.Regular d K) (ab : Abundant H L.seen M d den)
    (large : L.testThreshold S t K den ≤ M) :
    ∃ f : (S.Power k (Permanent k) t).Copy H.G, ∀ v, H.side (f v) = side k L.base (rootForget v).val := by
  classical
  let W (b : Bool) := ↥(L.forestVerts S t b)
  let bit (b : Bool) (v : W b) := decide (side k L.base (name v.val).2 = L.seen)
  have alt (b : Bool) {x y : W b} (ha : (L.forest S t b).Adj x y) : bit b x ≠ bit b y := by
    have hh := L.residual_le (show (L.residual S t).Adj x.val y.val from ha)
    obtain ⟨i,u,v,hu,hx,hy⟩ := hh
    have neq : side k L.base (name x.val).2 ≠ side k L.base (name y.val).2 := by
      simpa only [← hx,← hy,name_slice,stamp_snd] using side_adj L.base hu
    exact (show ∀ a b s : Bool, a ≠ b → decide (a=s) ≠ decide (b=s) by decide) _ _ _ neq
  have count : threshold K den (Fintype.card (W false)) (Fintype.card (W true)) ≤ M :=
    by simpa only [W,Fintype.card_coe] using (le_max_left .. : _ ≤ L.testThreshold S t K den).trans large
  obtain ⟨F⟩ := dense_heavy_forests (L.forest S t false) (L.forest S t true) (L.forest_acyclic _) (L.forest_acyclic _)
    (bit false) (bit true) (alt false) (alt true) H L.seen hn hd reg ab count
  let cp : (b : Bool) → (L.forest S t b).Copy H.G
    | false => F.left
    | true => F.right
  have apart : ∀ {a b}, a ≠ b → ∀ (x : W a) (y : W b), cp a x ≠ cp b y := by
    intro a b h x y; cases a <;> cases b <;> first | contradiction | exact F.apart x y | exact (F.apart y x).symm
  have used (b : Bool) (x : W b) : cp b x ∈ F.used := by
    cases b; exacts [F.left_used _,F.right_used _]
  have align (b : Bool) (x : W b) : H.side (cp b x) = side k L.base (name x.val).2 := by
    have eqn : H.side (cp b x) = if bit b x then L.seen else !L.seen := by
      cases b; exacts [F.left_side _,F.right_side _]
    rw [eqn]; exact (show ∀ u s : Bool, (if decide (u=s) then s else !s) = u by decide) _ _
  have cross (a b : Bool) (neq : a ≠ b) (x : W a) (y : W b) (hx : bit a x = true) (hy : bit b y = true) :
      M ≤ #(middles H (cp a x) (cp b y)) := by
    cases a <;> cases b
    · exact (neq rfl).elim
    · exact F.common x y hx hy
    · rw [middles_comm]; exact F.common y x hy hx
    · exact (neq rfl).elim
  have space : #F.used + Fintype.card (L.Requests S t) ≤ M := by
    apply (Nat.add_le_add_right F.used_card _).trans
    change Fintype.card (W false) + Fintype.card (W true) + Fintype.card (L.Requests S t) ≤ M
    simpa only [W,Fintype.card_coe] using (le_max_right .. : _ ≤ L.testThreshold S t K den).trans large
  obtain ⟨z,hz,hpath⟩ := privateMiddles (H := H) (fun p : L.Requests S t => cp _ p.leftEnd)
    (fun p => cp _ p.rightEnd) F.used (fun p => space.trans (cross _ _ p.crosses _ _
      (decide_eq_true p.ends_seen.1) (decide_eq_true p.ends_seen.2)))
  let stitch : Stitch H.G L S t := ⟨cp,apart,z,fun p b x h => hz p (h ▸ used b x),hpath⟩
  exact ⟨stitch.toCopy,stitch.oriented align⟩

end Layout
namespace Word

/-- One bound for all allowable pairs (prescribed orientation, observed side). -/
def twoPathThreshold (W : Word) (t K den : ℕ) : ℕ :=
  (univ : Finset (Bool × Bool)).sup fun p => if h : W.k%2=0 → p.1 = p.2 then
    (Layout.mk W.hk p.1 p.2 h).testThreshold W.shape t K den else 0

/-- On odd stretches `base` is arbitrary. On even stretches use the
candidate with `base = seen`. No transfer to the opposite end side. -/
theorem occurs_of_dense_twoPath (W : Word) (t : ℕ) (base seen : Bool) (align : W.k%2=0 → base=seen)
    {n d M K den : ℕ} (H : Host n) (hn : 0 < n) (hd : 0 < d) (reg : H.Regular d K)
    (ab : Abundant H seen M d den) (large : W.twoPathThreshold t K den ≤ M) : W.Occurs H base t := by
  let L := Layout.mk W.hk base seen align
  apply L.copy_of_dense_twoPath W.shape t H hn hd reg ab
  apply le_trans _ large
  unfold twoPathThreshold
  have h := Finset.le_sup (s := (univ : Finset (Bool × Bool))) (f := fun p => if h : W.k%2=0 → p.1=p.2 then
    (Layout.mk W.hk p.1 p.2 h).testThreshold W.shape t K den else 0) (mem_univ (base,seen))
  simpa only [dif_pos align] using h

/-- An odd-stretch observation on either side forces the individually
prescribed orientation, without changing the observed side in the count. -/
theorem odd_dense_twoPath (W : Word) (odd : Odd W.k) (base : Bool) (t : ℕ)
    {n d M K den : ℕ} (H : Host n) (hn : 0 < n) (hd : 0 < d) (reg : H.Regular d K)
    (ab : ∃ s, Abundant H s M d den) (large : W.twoPathThreshold t K den ≤ M) : W.Occurs H base t := by
  obtain ⟨s,hs⟩ := ab
  exact W.occurs_of_dense_twoPath t base s (by obtain ⟨j,hj⟩ := odd; omega) H hn hd reg hs large

/-- The opposite-orientation two-candidate test, in particular for even
stretches. The words and powers need not be equal. -/
theorem either_dense_twoPath (W F : Word) (t q : ℕ) {n d M K den : ℕ} (H : Host n)
    (hn : 0 < n) (hd : 0 < d) (reg : H.Regular d K) (ab : ∃ s, Abundant H s M d den)
    (large : max (W.twoPathThreshold t K den) (F.twoPathThreshold q K den) ≤ M) :
    W.Occurs H false t ∨ F.Occurs H true q := by
  obtain ⟨s,hs⟩ := ab; cases s
  · exact Or.inl (W.occurs_of_dense_twoPath t false false (fun _ => rfl) H hn hd reg hs ((le_max_left ..).trans large))
  · exact Or.inr (F.occurs_of_dense_twoPath q true true (fun _ => rfl) H hn hd reg hs ((le_max_right ..).trans large))

end Word
end
end E571.Chain
