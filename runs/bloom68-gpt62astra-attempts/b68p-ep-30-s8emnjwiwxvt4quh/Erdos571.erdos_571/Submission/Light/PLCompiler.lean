import Submission.Light.PLCompileCore
import Submission.Light.PLRunTest

/-! # Compile every pin at every link length k≥2 -/
namespace PP.PL
open Finset
noncomputable section
open Classical
variable {T U : Page} {P : Pin T}

lemma Shape.plan (B : Shape P) {h : T.lo< T.hi} (D : Tail T U) (K t : ℕ) : TestPlan (h := h) D K t B.foot := by
  let I := B.I
  let M := I.bigMiddle B.pos
  have hL (hl : I.lc) : I.a-1∈(I.leftExt hl).page.hubs := by change I.a-1∈Ico T.lo I.a; change T.lo< I.a at hl; exact mem_Ico.mpr ⟨by omega,by omega⟩
  have hR (hr : I.rc) : I.b∈(I.rightExt hr).page.hubs := mem_Ico.mpr ⟨le_rfl,hr⟩
  have count := B.count_id; rw [B.cut_count] at count
  change B.foot.f=B.Q.card-1+B.extras.card+((if I.lc then 1 else 0)+(if I.rc then 1 else 0)) at count
  by_cases hl : I.lc <;> by_cases hr : I.rc
  · have layout : M.Pair (I.leftExt hl).page (I.rightExt hr).page (I.a-1) I.b := ⟨rfl,I.disj,Subset.rfl,fun x hx ho => (I.fullCut B.pos hx ho).imp And.right And.right,hL hl,hR hr⟩
    exact .two M _ _ _ _ _ _ (by simpa [hl,hr] using count) layout (B.dualPeel hl hr (by simpa [hl,hr] using count))
  · have ct : B.foot.f=B.Q.card-1+B.extras.card+1 := by simpa [hl,hr] using count
    have cut x (hx : x∈I.full) (ho : x∈I.O) : x=.hub (I.a-1) := ((I.fullCut B.pos hx ho).resolve_right (fun h => hr h.1)).2
    have n := I.noRight hr
    exact .one M (I.leftExt hl) (I.a-1) _ _ (hL hl) ct (show I.L.vertices∪I.R.vertices=I.L.vertices by simp [n.1]) (show I.L.edges∪I.R.edges⊆I.L.edges by simp [n.2]) cut
      (B.soloPeel .left (I.rLeft.mpr hl) (Or.inl rfl) (fun p hp cc => cc.resolve_right (fun e => hr (I.rRight.mp (e ▸ hp)))) cut ct)
  · have ct : B.foot.f=B.Q.card-1+B.extras.card+1 := by simpa [hl,hr] using count
    have cut x (hx : x∈I.full) (ho : x∈I.O) : x=.hub I.b := ((I.fullCut B.pos hx ho).resolve_left (fun h => hl h.1)).2
    have n := I.noLeft hl
    exact .one M (I.rightExt hr) I.b _ _ (hR hr) ct (show I.L.vertices∪I.R.vertices=I.R.vertices by simp [n.1]) (show I.L.edges∪I.R.edges⊆I.R.edges by simp [n.2]) cut
      (B.soloPeel .right (I.rRight.mpr hr) (Or.inr rfl) (fun p hp cc => cc.resolve_left (fun e => hl (I.rLeft.mp (e ▸ hp)))) cut ct)
  · have no : I.O=∅ := by simp [Block.O,(I.noRight hr).1,(I.noLeft hl).1]
    have hg : Pos.hub I.a∈I.base.vertices := (has_hub ..).mpr (mem_Ico.mpr ⟨le_rfl,I.pos⟩)
    have hs : {Pos.hub I.a,Pos.direct I.a}⊆B.dom := insert_subset (I.model_base hg) (singleton_subset_iff.mpr (I.model_base B.pinBase))
    have h₂ : 2≤ B.dom.card := by simpa using card_le_card hs
    exact .zero M (by change 0< B.dom.card-1; omega) no (B.noPeel no)

/-- No placeholders for the worker API: one completed witness program at
every pin. Path tests precede the maximal-run branch selection. -/
theorem support_all (k : ℕ) : Support k := by
  intro T U h _ hk D len K t _ _
  have make (P : Pin T) : ∃ W : Foot T P, W.f+1≤ W.dom.card ∧ TestPlan (h := h) D K t W := by
    by_cases ok : Nonempty (Run P)
    · obtain ⟨R⟩ := ok; exact R.plan h D len K t
    obtain ⟨I,guard⟩ := classify_pin hk ok
    let B : Shape P := ⟨I,hk,guard⟩
    exact ⟨B.foot,B.size.le,B.plan D K t⟩
  choose W size plans using make
  exact ⟨⟨W,plans,size⟩⟩

end
end PP.PL
