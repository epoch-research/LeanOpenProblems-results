import Submission.Light.PLBlock
import Submission.Light.PLLeader

/-! # Selecting a short test, or a maximal consecutive free hub interval -/
namespace PP.PL
open Finset
noncomputable section
open Classical
variable {T : Page} (P : Pin T)

lemma pins_in : P.val⊆T.vertices := mem_powerset.mp (mem_filter.mp P.prop).1
lemma roots_in : T.roots⊆P.val := (mem_filter.mp P.prop).2.1.subset
lemma pin_strict : P.val⊂T.vertices := (mem_filter.mp P.prop).2.2

def Tri := ∃ x b z : Pos, x∈P.val ∧ z∈P.val ∧ b∈T.vertices ∧ b∉P.val ∧ x≠z ∧ Touch T x b ∧ Touch T b z

theorem Tri.test (tri : Tri P) (hk : 0<T.k) (h : T.lo<T.hi) {U : Page} (D : Tail T U) (K t : ℕ) :
    ∃ W : Foot T P, W.f+1≤W.dom.card ∧ TestPlan (h := h) D K t W := by
  obtain ⟨x,b,z,hx,hz,hb,hf,ne,ab,bc⟩ := tri
  have xb : x≠b := fun e => hf (e ▸ hx)
  have bz : b≠z := fun e => hf (e ▸ hz)
  let S : Finset Pos := {x,b,z}
  have ss : S ⊆ T.vertices := by intro a ha; simp only [S,mem_insert,mem_singleton] at ha; rcases ha with rfl|rfl|rfl; exacts [pins_in P hx,hb,pins_in P hz]
  have sz : S.card=3 := by simp [S,ne,xb,bz]
  let W : Foot T P := { dom := S, leaves := {x,z}, sub := ss, lsub := by intro a ha; simp only [mem_insert,mem_singleton] at ha; rcases ha with rfl|rfl <;> simp [S], pinned := by intro a ha; rcases mem_insert.mp ha with rfl|hh; exacts [hx,(mem_singleton.mp hh) ▸ hz],
                        free := by intro p hp; obtain ⟨hS,hl⟩ := mem_sdiff.mp hp; have he : p=b := by simp only [S,mem_insert,mem_singleton] at hS hl; tauto
                                   exact mem_sdiff.mpr ⟨ss hS,he ▸ hf⟩,
                        nonempty := ⟨b,by simp [S,xb.symm,bz]⟩, f := 2, edges_le := by have := card_le_card ss; have := size_page h hk; omega }
  have path : TwoSlots W := { a := ⟨x,by simp [W,S]⟩, b := ⟨b,by simp [W,S]⟩, c := ⟨z,by simp [W,S]⟩,
                              ac := fun h => ne (congrArg Subtype.val h), la := by simp [W], lc := by simp [W], free := by simp [W,xb.symm,bz], ab := ab,bc := bc,
                              all := by intro a; have ha := a.prop; simp only [W,S,mem_insert,mem_singleton] at ha; rcases ha with e|e|e; exacts [Or.inl (Subtype.ext e),Or.inr (Or.inl (Subtype.ext e)),Or.inr (Or.inr (Subtype.ext e))], length := rfl }
  exact ⟨W,sz.ge,.short path⟩

def Link.index : Link→ℕ | .arm i _ | .spine i => i
lemma first_hub (l : Link) : l.start=.hub (Link.index l) := by cases l <;> rfl
lemma first_index {l : Link} (hl : l∈T.links) : Link.index l∈T.hubs := by
  cases l with
  | arm i j => exact ((has_arm ..).mp hl).1
  | spine i => have h := (has_spine ..).mp hl; exact mem_Ico.mpr ⟨h.1,by dsimp [Link.index]; omega⟩
lemma tip_or_hub {l : Link} (hl : l∈T.links) : (∃ i∈T.hubs, l.stop=.hub i) ∨ l.stop∈T.roots := by
  cases l with
  | spine i => have h := (has_spine ..).mp hl; exact Or.inl ⟨i+1,mem_Ico.mpr ⟨by omega,by omega⟩,rfl⟩
  | arm i j => obtain ⟨hi,hj⟩ := (has_arm ..).mp hl; exact Or.inr (mem_union_right _ (mem_biUnion.mpr ⟨i,hi,mem_image_of_mem _ (mem_range.mpr hj)⟩))
lemma touches (hk : T.k=2) {l : Link} (hl : l∈T.links) : Touch T l.start (.mid l 1) ∧ Touch T (.mid l 1) l.stop := by
  constructor <;> apply Or.inl <;> apply mem_union_right _ <;> apply mem_biUnion.mpr <;> refine ⟨l,hl,mem_image.mpr ?_⟩
  · exact ⟨0,by simp [hk],by simp [hk,Link.atPos]⟩
  · exact ⟨1,by simp [hk],by simp [hk,Link.atPos]⟩
lemma directTouch {u : ℕ} (hu : u∈T.hubs) : Touch T (.direct u) (.hub u) := Or.inr (mem_union_left _ (mem_image_of_mem _ hu))
lemma directPin {u : ℕ} (hu : u∈T.hubs) : Pos.direct u∈P.val := roots_in P (mem_union_left _ (mem_image_of_mem _ hu))

lemma free_hub (hk : T.k=2) (no : ¬Tri P) : ∃ u∈T.hubs, Pos.hub u∉P.val := by
  by_contra! allPin; obtain ⟨x,hx,hnot⟩ := Finset.exists_of_ssubset (pin_strict P)
  have noRoot : ¬x.Root := fun hr => hnot (roots_in P (root_memroots hx hr))
  cases x with
  | hub i => exact hnot (allPin i ((has_hub ..).mp hx))
  | direct i | tip i j => exact noRoot trivial
  | mid l s =>
    obtain ⟨hl,hs,hs'⟩ := (has_mid ..).mp hx; have he : s=1 := by omega
    subst s
    apply no; refine ⟨l.start,.mid l 1,l.stop,?_,?_,hx,hnot,?_,(touches hk hl).1,(touches hk hl).2⟩
    · rw [first_hub]; exact allPin _ (first_index hl)
    · rcases tip_or_hub hl with ⟨i,hi,e⟩|hr
      · exact e ▸ allPin _ hi
      · exact roots_in P hr
    · cases l <;> simp

lemma run_of_free (someFree : ∃ u∈T.hubs, Pos.hub u∉P.val) : ∃ I : Block T,
    (∀ i∈I.C.hubs, Pos.hub i∉P.val) ∧ (I.lc → Pos.hub (I.a-1)∈P.val) ∧ (I.rc → Pos.hub I.b∈P.val) := by
  let S := T.hubs.filter fun u => Pos.hub u∉P.val
  obtain ⟨u,hu,hu'⟩ := someFree
  have ne : S.Nonempty := ⟨u,mem_filter.mpr ⟨hu,hu'⟩⟩
  let a := S.min' ne
  have ha := mem_filter.mp (min'_mem S ne); change a∈T.hubs ∧ _ at ha
  obtain ⟨lo,hi⟩ := mem_Ico.mp ha.1
  let E := insert T.hi (T.hubs.filter fun j => a < j ∧ Pos.hub j∈P.val)
  have e : E.Nonempty := insert_nonempty ..
  let b := E.min' e
  have memB : b∈E := min'_mem E e
  have a_lt : a<b := by rcases mem_insert.mp memB with ee|h; exacts [ee ▸ hi,(mem_filter.mp h).2.1]
  have b_le : b≤T.hi := min'_le _ _ (mem_insert_self ..)
  let I : Block T := ⟨a,b,lo,a_lt,b_le⟩
  refine ⟨I,?_,?_,?_⟩
  · intro j hj hmem; obtain ⟨hj₁,hj₂⟩ := mem_Ico.mp hj; change a ≤ j at hj₁; change j<b at hj₂
    by_cases he : a=j
    · subst j; exact ha.2 hmem
    have hv : j∈E := mem_insert_of_mem (mem_filter.mpr ⟨mem_Ico.mpr ⟨lo.trans hj₁,hj₂.trans_le b_le⟩,by omega,hmem⟩)
    exact Nat.not_lt_of_ge (min'_le _ _ hv) hj₂
  · intro hl; change T.lo<a at hl; by_contra hh
    have hp : a-1∈S := mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,hh⟩
    have H : a≤a-1 := min'_le _ _ hp; omega
  · intro hr; change b<T.hi at hr; exact (mem_filter.mp ((mem_insert.mp memB).resolve_left hr.ne)).2.2

end
end PP.PL
