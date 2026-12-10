import Submission.Light.PLPinTwo
import Submission.Light.PLBlockCase

/-! # Full k=2 hereditary light estimate, any hub interval and any arm counts -/
namespace PP.PL
open Finset
noncomputable section
open Classical
variable {T : Page} {P : Pin T}

/-- If no two-path works, an internal k=2 midpoint touching a free hub
cannot be pinned: the direct root at that hub would finish a two-path. -/
private theorem midUnpinned (no : ¬Tri P) {u : ℕ} (hu : u∈T.hubs) (hf : Pos.hub u∉P.val) {l s}
    (near : Touch T (.hub u) (.mid l s)) : Pos.mid l s∉P.val := fun h => no ⟨.direct u,.hub u,.mid l s,directPin P hu,h,(has_hub ..).mpr hu,hf,by simp,directTouch hu,near⟩

theorem pins_two (hk : T.k=2) (no : ¬Tri P) : ∃ I : Block T, I.Pins P := by
  obtain ⟨I,free,left,right⟩ := run_of_free P (free_hub P hk no)
  have sub : I.C.hubs⊆T.hubs := Ico_subset_Ico I.lo I.hi
  have hubIn : I.a∈I.C.hubs := mem_Ico.mpr ⟨le_rfl,I.pos⟩
  have hubEnd : I.b-1∈I.C.hubs := by have := I.pos; apply mem_Ico.mpr; change I.a≤I.b-1 ∧ I.b-1<I.b; omega
  have pL (hl : I.lc) : I.z∉P.val := midUnpinned no (sub hubIn) (free _ hubIn) (I.zAdj hk hl).2
  have pR (hr : I.rc) : I.y∉P.val := midUnpinned no (sub hubEnd) (free _ hubEnd) (I.yAdj hk hr).2
  have core x (hx : x∈I.C.vertices) (hp : x∈P.val) : x∈I.X := by
    by_cases hr : x.Root
    · exact root_memroots hx hr
    cases x with
    | direct _ | tip _ _ => exact (hr trivial).elim
    | hub i => exact (free _ ((has_hub ..).mp hx) hp).elim
    | mid l s =>
      obtain ⟨hl,h₁,h₂⟩ := (has_mid ..).mp hx; change s<T.k at h₂
      have hs : s=1 := by omega
      subst s
      have hC := first_index hl
      have had : Touch T (.hub (Link.index l)) (.mid l 1) := by
        have h := (touches (show I.C.k=2 from hk) hl).1
        rw [first_hub] at h; rcases h with h|h; exacts [Or.inl (sub_edges I.lo I.hi h),Or.inr (sub_edges I.lo I.hi h)]
      exact (midUnpinned no (sub hC) (free _ hC) had hp).elim
  have ol (hl : I.lc) : Pos.hub (I.a-1)∈I.O := by apply mem_union_left _; apply (has_hub ..).mpr; apply mem_Ico.mpr; change T.lo<I.a at hl; change T.lo≤I.a-1 ∧ I.a-1<I.a; omega
  have or' (hr : I.rc) : Pos.hub I.b∈I.O := mem_union_right _ ((has_hub ..).mpr (mem_Ico.mpr ⟨le_rfl,hr⟩))
  refine ⟨I,fun x hx => ⟨?_,?_⟩⟩
  · intro hp; simp only [Block.M,Block.Q,Block.plus_mem] at hx
    rcases hx with ⟨hl,rfl⟩|⟨hr,rfl⟩|⟨hl,rfl⟩|⟨hr,rfl⟩|hx
    · exact Or.inl (ol hl)
    · exact Or.inl (or' hr)
    · exact (pL hl hp).elim
    · exact (pR hr hp).elim
    · exact Or.inr (core x hx hp)
  · rintro (ho|hX)
    · rcases I.cuts x hx ho with ⟨hl,rfl⟩|⟨hr,rfl⟩; exacts [left hl,right hr]
    · exact roots_in P (root_memroots (I.msub hk hx) (I.xRoot hX))

/-- No PR/PG/PS parameter in this support proof. It covers both colours,
including the two-cut case with distinct, independently placed subpages. -/
theorem support_two : Support 2 := by
  intro T U h hk _ D _ K t _ _
  have make (P : Pin T) : ∃ W : Foot T P, W.f+1≤W.dom.card ∧ TestPlan (h := h) D K t W := by
    by_cases hh : Tri P
    · exact hh.test P (by omega) h D K t
    obtain ⟨I,pins⟩ := pins_two hk hh
    refine ⟨I.foot hk pins,?_,I.program hk pins D K t⟩
    change I.M.card-1+1≤I.M.card; have ne := card_pos.mpr ⟨_,I.hubM⟩; omega
  choose W size plan using make
  exact ⟨⟨W,plan,size⟩⟩

theorem light_k_two (T : Page) (h : T.lo<T.hi) (hk : T.k=2) (β : ℝ) (hb : 0<β)
    (hβ : β*(T.k:ℝ)<1) (hB : T.Budget β) : LightBound T β :=
  light_of_support hb T h (by omega) hβ hB (hk ▸ support_two)

end
end PP.PL
