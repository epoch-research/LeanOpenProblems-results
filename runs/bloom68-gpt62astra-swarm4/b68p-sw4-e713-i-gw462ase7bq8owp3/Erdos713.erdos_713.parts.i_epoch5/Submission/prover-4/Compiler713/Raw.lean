import Submission.Compiler713.FiniteCor
import Submission.Compiler713.PinnedDefs

/-! # Open, rather than robust, pinned-square embeddings for the bare compiler
The hard vertex list includes the two actual corners of every bus. Fresh
noncorner labels are reserved only after every one of these choices. -/

open Finset SimpleGraph
open scoped Classical
namespace Compiler713.Bare

variable {V : Type*}

private abbrev Raw := Slots ⊕ (Port × Bool)
private abbrev Soft := Option (Bool × Fin 57)

private def soft : Soft → Bus 57
  | none => .helper
  | some (false,k) => .midL k
  | some (true,k) => .midP k

private theorem soft_inj : Function.Injective soft := by
  rintro (_|⟨(_|_),i⟩) (_|⟨(_|_),j⟩) h <;> simp_all [soft]

private lemma no_corner (i : Soft) (t : Bool) : soft i ≠ .corner t := by
  rcases i with _|⟨(_|_),_⟩ <;> simp [soft]

private def sf (c : Bool → V) (w : Soft → V) : Bus 57 → V
  | .corner i => c i
  | .helper => w none
  | .midL i => w (.some (false,i))
  | .midP i => w (.some (true,i))

private def rawPos : Node Point Line Port 14 57 → Raw ⊕ (Port × Soft)
  | .hub p => .inl (.inl (.inl (.inl p)))
  | .port p => .inl (.inl (.inl (.inr p)))
  | .line l k => .inl (.inl (.inr (l,k)))
  | .bus p (.corner i) => .inl (.inr (p,i))
  | .bus p .helper => .inr (p,none)
  | .bus p (.midL k) => .inr (p,some (false,k))
  | .bus p (.midP k) => .inr (p,some (true,k))

private lemma rawPos_inj : Function.Injective rawPos := by
  rintro x y h; cases x <;> cases y
  all_goals try casesm* Bus _
  all_goals simp_all [rawPos]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
theorem contains_of_kernels (G : SimpleGraph V) (a : Raw → V) (hi : Function.Injective a)
    (edges : ∀ {p l k}, LineFlag H p l k → G.Adj (a (.inl (.inl (.inr p)))) (a (.inl (.inr (l,k)))))
    (ker : ∀ p, OpenKernel G 57 5000 (a (.inl (.inl (.inl (group p))))) (a (.inl (.inl (.inr p))))
      (a (.inr (p,false))) (a (.inr (p,true)))) : S ⊑ G := by
  classical
  let C := univ.image a
  let Good (p : Port) (v : Soft → V) := BusFlags G (a (.inl (.inl (.inl (group p))))) (a (.inl (.inl (.inr p))))
    (sf (fun i => a (.inr (p,i))) v)
  have supply (p : Port) (Z : Finset V) (hz : Z.card≤C.card+Fintype.card Port*Fintype.card Soft) :
      ∃ v, Good p v ∧ Function.Injective v ∧ ∀ i,v i∉Z := by
    let r := a (.inr (p,false))
    let s := a (.inr (p,true))
    let T := Z \ {r,s}
    have hC : C.card ≤ Fintype.card Raw := card_image_le.trans_eq card_univ
    have hTot : Fintype.card Raw + Fintype.card Port*Fintype.card Soft ≤ 5000 := by decide
    have ht : T.card ≤ 5000 := (card_le_card sdiff_subset).trans (hz.trans ((Nat.add_le_add_right hC _).trans hTot))
    obtain ⟨w,hw,wi,wr,ws,wn⟩ := (ker p).2 T ht (by simp [T,r]) (by simp [T,s])
    let v := w ∘ soft
    have eval : sf (fun i => a (.inr (p,i))) v=w := by
      funext b; cases b with
      | corner i => cases i <;> first | exact wr.symm | exact ws.symm
      | _ => rfl
    refine ⟨v,?_,wi.comp soft_inj,?_⟩
    · dsimp only [Good]; rw [eval]; exact hw
    intro i hz'
    apply (wn (soft i)).1
    apply mem_sdiff.mpr; refine ⟨hz',?_⟩
    simp only [mem_insert,mem_singleton,not_or]
    constructor
    · exact fun he => no_corner i false (wi (he.trans wr.symm))
    · exact fun he => no_corner i true (wi (he.trans ws.symm))
  obtain ⟨b,hb,hbi,hbn⟩ := greedy_reservations C Good supply
  let g := Sum.elim a (Function.uncurry b)
  have gi : Function.Injective g := by
    rintro (i|p) (j|q) h
    · exact congrArg Sum.inl (hi h)
    · change a i=b q.1 q.2 at h; exact (hbn q.1 q.2 (h ▸ mem_image_of_mem _ (mem_univ i))).elim
    · change b p.1 p.2=a j at h; exact (hbn p.1 p.2 (h.symm ▸ mem_image_of_mem _ (mem_univ j))).elim
    · exact congrArg Sum.inr (hbi h)
  let f := g ∘ rawPos
  have fi {x y} (h : flag H x y) : G.Adj (f x) (f y) := by
    cases x <;> cases y
    all_goals try casesm* Bus _
    all_goals try casesm* Bool
    all_goals simp only [flag] at h
    all_goals try rcases h with ⟨rfl,rfl⟩
    all_goals first | exact edges h | exact (hb _).xr _ | exact (hb _).yr _ | exact (hb _).wr | exact (hb _).wM _ | exact (hb _).zM _ | exact (hb _).zs _
  exact ⟨⟨⟨f,fun h => h.elim (fun he => fi he) (fun he => (fi he).symm)⟩,gi.comp rawPos_inj⟩⟩

abbrev KernelJob := Job ⊕ (Fin 3 × Bool)

/-- Three different logical point groups at each line (the unused third slot
at a 2-point line is harmless). -/
def pointAt : Line → Fin 3 → Point
  | .abp => ![.A,.B,.P]
  | .cdp => ![.C,.P,.D]
  | .acq => ![.A,.C,.Q]
  | .bdq => ![.D,.Q,.B]
  | .adr => ![.D,.R,.A]
  | .bcr => ![.B,.R,.C]
  | .pq => ![.P,.Q,.A]
  | .pr => ![.P,.R,.A]

theorem pointAt_inj (l) : Function.Injective (pointAt l) := by decide +revert
private lemma pointAt_idx (p : Port) : pointAt (portIndex p).1 (portIndex p).2 = group p := by cases p <;> rfl

private def tag : Raw → Point ⊕ (Line × KernelJob)
  | .inl (.inl (.inl p)) => .inl p
  | .inl (.inl (.inr z)) => .inr ((portIndex z).1, .inl (.inl (portIndex z).2))
  | .inl (.inr (l,k)) => .inr (l,.inl (.inr k))
  | .inr (z,i) => .inr ((portIndex z).1,.inr ((portIndex z).2,i))

private theorem tag_inj : Function.Injective tag := by
  have ip : Function.Injective portIndex := by decide
  rintro (((p|z)|⟨l,k⟩)|⟨v,i⟩) (((q|w)|⟨m,j⟩)|⟨t,s⟩) h <;> simp [tag] at h ⊢
  · exact h
  · exact ip (Prod.ext h.1 h.2)
  · exact h
  · exact ⟨ip (Prod.ext h.1 h.2.1),h.2.2⟩

structure RawFlags (G : SimpleGraph V) (π : Point → V) (l : Line) (w : KernelJob → V) : Prop where
  adj : ∀ i j, i.val<2 ∨ j=0 → G.Adj (w (.inl (.inl i))) (w (.inl (.inr j)))
  openK : ∀ i, OpenKernel G 57 5000 (π (pointAt l i)) (w (.inl (.inl i)))
      (w (.inr (i,false))) (w (.inr (i,true)))

set_option maxRecDepth 16000 in
/-- Bounded hitting set at some logical line in any S-free host. Change the
fresh pool *after* the hitting set has been chosen. -/
theorem raw_cover (G : SimpleGraph V) (free : S.Free G) (π : Point ↪ V) :
    ∃ l : Line, ∃ Z : Finset V, Z.card≤199 ∧ ∀ w : KernelJob → V, RawFlags G π l w → Function.Injective w → ∃ k,w k∈Z := by
  classical
  by_contra! bad
  let C := (univ : Finset Point).image π
  have hC : C.card=7 := (card_image_of_injective _ π.injective).trans (by decide)
  have hc : C.card+Fintype.card Line*Fintype.card KernelJob≤199 := by rw [hC]; decide
  obtain ⟨w,hw,hi,hn⟩ := greedy_reservations C (RawFlags G π)
    (fun l Z h => by simpa [and_assoc] using bad l Z (h.trans hc))
  let g := Sum.elim (π : Point → V) (Function.uncurry w)
  have gi : Function.Injective g := by
    rintro (i|p) (j|q) h
    · exact congrArg Sum.inl (π.injective h)
    · change π i=w q.1 q.2 at h; exact (hn q.1 q.2 (h ▸ mem_image_of_mem _ (mem_univ i))).elim
    · change w p.1 p.2=π j at h; exact (hn p.1 p.2 (h.symm ▸ mem_image_of_mem _ (mem_univ j))).elim
    · exact congrArg Sum.inr (hi h)
  apply free; apply contains_of_kernels G (g ∘ tag) (gi.comp tag_inj)
  · intro p l k h
    have idx : ∀ (p : Port) (l : Line) (k : Fin 15), LineFlag H p l k → (portIndex p).1=l ∧ ((portIndex p).2.val<2 ∨ k=0) := by unfold LineFlag; decide
    obtain ⟨he,hk⟩ := idx _ _ _ h
    change G.Adj (w (portIndex p).1 (.inl (.inl (portIndex p).2))) (w l (.inl (.inr k)))
    rw [he]; exact (hw l).adj _ _ hk
  · intro p
    have h := (hw (portIndex p).1).openK (portIndex p).2
    rw [pointAt_idx] at h; exact h

end Compiler713.Bare
