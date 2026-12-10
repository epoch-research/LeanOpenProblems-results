import Submission.LightRoute
import Submission.RowRoles

/-! Application to the extracted packet in the anchored subdivision bound. -/
namespace Erdos571.Light
open SimpleGraph Fintype Finset

noncomputable def ofClean {X : Type*} {G : SimpleGraph X} {k : ℕ} {v w : X} (C : Seq.CleanRows G k v w) :
    Selected G k where
  z := v
  w := w
  χ := C.exists_fullRoles.choose
  P := C.rows
  proper := C.exists_fullRoles.choose_spec
  ends₀ := fun p hp => (C.anchors p hp).1
  ends₁ := fun p hp => (C.anchors p hp).2
  walk := fun p hp => (C.valid p hp).1
  injPair := C.pair_inj
  privateInterior := fun _ hp _ hq i j he => C.privateInterior hp hq i j he

/-- Either `F` lifts with anchors and private interiors, or our packet of paths has
at most `extremalNumber m F` members, where the number of branches is at most `2*K*d`. -/
theorem clean_routes_or_bound {X V E : Type*} [Fintype X]
    {G : SimpleGraph X} [DecidableRel G.Adj]
    (F : SimpleGraph V) (hF : F.Connected) (col : V → Bool)
    (hcol : ∀ {x y}, F.Adj x y → col x ≠ col y)
    (src dst : E → V) (hsrc : ∀ e, col (src e) = false)
    (hadj : ∀ e, F.Adj (src e) (dst e))
    (hsimple : Function.Injective (fun e => (src e,dst e)))
    {k d K : ℕ} (hk : 0 < k) (hdeg : ∀x, G.degree x ≤ K*d)
    {v w : X} (C : Seq.CleanRows G k v w) :
    Nonempty (AnchoredRoutes G src dst col k) ∨
      ∃ m ≤ 2*K*d, C.rows.card ≤ extremalNumber m F := by
  classical
  let S := ofClean C
  let m := card (Subtype S.A) + card (Subtype S.B)
  by_cases hl : S.P.card ≤ extremalNumber m F
  · exact Or.inr ⟨m, by simpa only [mul_assoc] using S.card_sides_le hdeg,hl⟩
  · let hlt := Nat.lt_of_not_ge hl
    obtain ⟨f,flip,he⟩ := exists_shadowCopy col hcol hF S.edgePairs (by simpa only [S.card_edgePairs] using hlt)
    have hP : S.P.Nonempty := Finset.card_pos.mp (Nat.zero_lt_of_lt hlt)
    exact Or.inl ⟨S.anchoredRoutes hP hk f src dst col hsrc hadj hsimple flip he⟩

end Erdos571.Light
