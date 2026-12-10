import Submission.Light.PLBlockMiddle
import Submission.Light.PLFlatCut

/-! # The genuine unshortened interval test plan from its pin classification -/
namespace PP.PL.Block
open Finset
noncomputable section
open Classical
variable {T U : Page} (I : Block T) {P : Pin T} {h : T.lo<T.hi} (hk : T.k=2)

def Pins (P : Pin T) := ∀ x∈I.M, x∈P.val ↔ x∈I.O ∨ x∈I.X

lemma hubM : Pos.hub I.a∈I.M := I.fromC ((has_hub ..).mpr (mem_Ico.mpr ⟨le_rfl,I.pos⟩))
lemma hubFree (pins : I.Pins P) : Pos.hub I.a∉P.val := by
  intro hh; have h := (pins _ I.hubM).mp hh; have := I.pos; pp_unblock

def foot (pins : I.Pins P) : Foot T P where
  dom := I.M
  leaves := I.M.filter (·∈P.val)
  sub := I.msub hk
  lsub := filter_subset ..
  pinned := fun _ h => (mem_filter.mp h).2
  free := by intro x hx; obtain ⟨hx,hn⟩ := mem_sdiff.mp hx; exact mem_sdiff.mpr ⟨I.msub hk hx,fun h => hn (mem_filter.mpr ⟨hx,h⟩)⟩
  nonempty := ⟨.hub I.a,mem_sdiff.mpr ⟨I.hubM,fun hh => I.hubFree pins (mem_filter.mp hh).2⟩⟩
  f := I.M.card-1
  edges_le := by have hh := card_le_card (I.msub hk); have e := size_page (T := T) (I.lo.trans_lt (I.pos.trans_le I.hi)) (by omega : 0<T.k); omega

def flat (pins : I.Pins P) : Flat (I.foot hk pins) (I.middle hk) where
  Q := I.Q
  M := rfl
  sub := I.qsub
  fixed := I.fixed
  leaves := by intro x hx; change x∈I.M at hx; exact (show x∈I.M.filter (·∈P.val) ↔ x∈I.O ∨ x∈I.X by simp [hx,pins x hx])
  inT := filter_subset ..
  conn := I.mConn hk
  connQ := I.qConn hk
  count := rfl

lemma program (pins : I.Pins P) (D : Tail T U) (K t : ℕ) : TestPlan (h := h) D K t (I.foot hk pins) := by
  let W := I.foot hk pins; let A := I.flat hk pins
  have hk' : 0<T.k := by omega
  have hq : 0<I.Q.card := card_pos.mpr ⟨_,I.fixed I.pinX⟩
  have cf : W.f=I.M.card-1 := rfl
  have cut x (hx : x∈I.M) (ho : x∈I.O) := I.cuts x hx ho
  have cov x (hx : x∈I.M) (hn : x∉I.Q) : (I.lc ∧ x=.hub (I.a-1)) ∨ I.rc ∧ x=.hub I.b := by simpa only [M,plus_mem,or_assoc,or_false,hn] using hx
  have hlH (hl : I.lc) : I.a-1∈(I.leftExt hl).page.hubs := by change I.a-1∈Ico T.lo I.a; change T.lo<I.a at hl; exact mem_Ico.mpr ⟨by omega,by omega⟩
  have hrH (hr : I.rc) : I.b∈(I.rightExt hr).page.hubs := mem_Ico.mpr ⟨le_rfl,hr⟩
  have cz : I.z∉I.X := by pp_unblock
  have cy : I.y∉I.X := by pp_unblock
  have cL (hl : I.lc) := I.zAdj hk hl
  have cR (hr : I.rc) := I.yAdj hk hr
  have ms := I.Msize
  by_cases hl : I.lc <;> by_cases hr : I.rc
  · simp [hl,hr] at ms
    have ct : W.f=(I.Q.card-1)+2 := by omega
    have lay : (I.middle hk).Pair (I.leftExt hl).page (I.rightExt hr).page (I.a-1) I.b := ⟨rfl,I.disj,Subset.rfl,fun x hx h => (cut x hx h).imp And.right And.right,hlH hl,hrH hr⟩
    apply TestPlan.two _ _ _ _ _ (I.Q.card-1) 0 (by simpa using ct) lay
    exact A.two hk' _ _ ⟨_,I.leftQ hl⟩ ⟨_,I.rightQ hr⟩ cz cy (by change I.z≠I.y; have := I.pos; change T.lo<I.a at hl; pp_unblock)
      (I.leftM hl) (I.rightM hr) (cL hl).1 (cR hr).1 (fun x hx hn => (cov x hx hn).imp And.right And.right) lay.2.2.2.1 ct
  · simp [hl,hr] at ms
    have ct : W.f=(I.Q.card-1)+1 := by omega
    have n := I.noRight hr
    have cut' x (hx : x∈I.M) (ho : x∈I.O) : x=.hub (I.a-1) := ((cut x hx ho).resolve_right (fun h => hr h.1)).2
    apply TestPlan.one (I.middle hk) (I.leftExt hl) (I.a-1) (I.Q.card-1) 0 (hlH hl) (by simpa using ct) (show I.L.vertices∪I.R.vertices=I.L.vertices by simp [n.1]) (show I.L.edges∪I.R.edges⊆I.L.edges by simp [n.2]) cut'
    exact A.one hk' _ ⟨_,I.leftQ hl⟩ cz (I.leftM hl) (cL hl).1 (fun x hx hn => ((cov x hx hn).resolve_right (fun h => hr h.1)).2) cut' ct
  · simp [hl,hr] at ms
    have ct : W.f=(I.Q.card-1)+1 := by omega
    have n := I.noLeft hl
    have cut' x (hx : x∈I.M) (ho : x∈I.O) : x=.hub I.b := ((cut x hx ho).resolve_left (fun h => hl h.1)).2
    apply TestPlan.one (I.middle hk) (I.rightExt hr) I.b (I.Q.card-1) 0 (hrH hr) (by simpa using ct) (show I.L.vertices∪I.R.vertices=I.R.vertices by simp [n.1]) (show I.L.edges∪I.R.edges⊆I.R.edges by simp [n.2]) cut'
    exact A.one hk' _ ⟨_,I.rightQ hr⟩ cy (I.rightM hr) (cR hr).1 (fun x hx hn => ((cov x hx hn).resolve_left (fun h => hl h.1)).2) cut' ct
  · have no : (I.middle hk).O=∅ := by change I.L.vertices∪I.R.vertices=∅; simp [(I.noLeft hl).1,(I.noRight hr).1]
    have hcard : 1<I.M.card := by
      have hs : {Pos.hub I.a,Pos.direct I.a}⊆I.M := insert_subset I.hubM (singleton_subset_iff.mpr (I.qsub (I.fixed I.pinX)))
      have H := card_le_card hs; change 2≤I.M.card; simpa using H
    exact .zero (I.middle hk) (by change 0<I.M.card-1; omega) no (A.zero hk' no)

end
end PP.PL.Block
