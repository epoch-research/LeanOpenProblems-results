import Submission.NearGeomDegree

/-! Same-key loops in the actual, ordered pool. No density or stage-stability
assumption is used in this estimate. -/
noncomputable section
namespace Erdos66.Geom.Layout
open Finset

/-- Only equal-label, equal-code pairs at a fixed outgoing bit have to be counted. -/
def loopClass (A : Layout) (f i d c o : ℕ) :=
  (A.fiber f i i d c).filter fun z => A.code f i z.1 = A.code f i z.2 ∧ (z.1+z.2+c)/A.M f = o

def LoopCellBound (A : Layout) (B : ℕ) := ∀ f i d c o, c ≤ 1 → o ≤ 1 → (A.loopClass f i d c o).card ≤ B

def loops (A : Layout) (s t n : ℕ) := by
  classical exact (A.edges s t n).filter fun z => A.keyAt s z.1 = A.keyAt t z.2

variable {A : Layout} {s t n : ℕ}
/-- With the first repeat fixed by equality to its mate, an entry and exit
carry specify at most `B` local continuations. There are just two exits. -/
theorem loops_bound (h : A.Near s t) {B : ℕ} (hb : A.LoopCellBound B) :
    (A.loops s t n).card ≤ 2*(2*B)^(A.highEd s-A.lowEd s) := by
  classical
  by_cases est : s=t
  · subst t
    let X := A.loops s s n
    let L := A.lowEd s
    let H := A.highEd s
    have memX {z} (hz : z ∈ X) : z ∈ A.edges s s n ∧ A.keyAt s z.1=A.keyAt s z.2 := mem_filter.mp hz
    have hs {z} (hz : z ∈ X) := (A.mem_edges.mp (memX hz).1).1
    have bot {z} (hz : z ∈ X) : z.1 % P A.M L = z.2 % P A.M L := congrArg Key.bottom (memX hz).2
    have top {z} (hz : z ∈ X) : z.1 / P A.M H = z.2 / P A.M H := congrArg Key.top (memX hz).2
    apply prefix_tree (X:=X) (q:=A.M) (L:=L) (H:=H)
    · let bit := fun (p : ℕ × ℕ) => (p.1+p.2)/P A.M L
      calc
        _ ≤ (range 2).card := by
          apply card_le_card_of_injOn bit
          · intro p hp; obtain ⟨z,_,rfl⟩ := mem_image.mp hp
            exact mem_range.mpr (Nat.lt_succ_of_le (carry_le_one A.hM L z))
          · intro p hp r hr e
            obtain ⟨w,hw,rfl⟩ := mem_image.mp hp; obtain ⟨z,hz,rfl⟩ := mem_image.mp hr
            let D := P A.M L
            have eqn {a : ℕ × ℕ} (ha : a ∈ X) : a.1 % D + a.2 % D = n % D + D*bit (pref A.M L a) := by
              have ea : (a.1 % D+a.2 % D)%D = n%D := by rw [←Nat.add_mod,hs ha]
              exact (Nat.mod_add_div (a.1 % D+a.2 % D) D) |>.symm.trans (by rw [ea]; rfl)
            have ed := (eqn hw).trans ((congrArg (fun k => n%D+D*k) e).trans (eqn hz).symm)
            have b₁ : w.1%D=w.2%D := bot hw; have b₂ : z.1%D=z.2%D := bot hz
            exact Prod.ext (show w.1%D=z.1%D by omega) (show w.2%D=z.2%D by omega)
        _ = _ := card_range _
    · intro f hl hr z hz
      let i := digit A.K f z.1
      let d := digit A.M f n
      let c := carry A.M f z
      let T := A.loopClass f i d c
      refine ⟨T 0 ∪ T 1, (card_union_le ..).trans ?_, ?_⟩
      · have hc := carry_le_one A.hM f z
        have hl₀ : (T 0).card ≤ B := hb _ _ _ _ _ hc (by decide)
        have hl₁ : (T 1).card ≤ B := hb _ _ _ _ _ hc (by decide)
        omega
      · intro w hw ep
        have hf := h.hidden_common hl hr
        have htag := h.tag_dvd (lt_of_lt_of_le hf.1.2 (le_max_left ..)) (g:=L) (by
          have := h.ws; unfold L lowEd; omega)
        have iw : digit A.K f w.1 = i := congrArg Prod.fst (h.labels_of_pref (lt_of_lt_of_le hf.1.2 (le_max_left ..)) hl ep)
        have jw : digit A.K f w.2 = i := (digit_eq_of_mod htag (bot hw)).symm.trans iw
        have ce : carry A.M f w = c := carry_of_pref ep
        have hm := digs_mem_fiber (memX hw).1 hf
        rw [iw,jw,ce] at hm
        have ec := congrArg (fun v : Key => v.code f) (memX hw).2
        simp only [code_active hf.1,iw,jw] at ec
        let o := carry A.M (f+1) w
        have ho : digs A.M f w ∈ T o := by
          refine mem_filter.mpr ⟨hm,ec,?_⟩
          dsimp only [digs]; rw [←ce]; exact digit_out A.hM (hs hw)
        have eo : o ≤ 1 := carry_le_one A.hM _ _
        rcases (show o=0 ∨ o=1 by omega) with e|e
        · exact mem_union_left _ (e ▸ ho)
        · exact mem_union_right _ (e ▸ ho)
    · intro z hz w hw ep
      have ep' := pref_shrink (show H ≤ L+(H-L) by omega) ep
      let D := P A.M H
      have es {a : ℕ × ℕ} (ha : a ∈ X) : n/D = a.1/D+a.2/D+carry A.M H a := by
        rw [←hs ha]; exact sum_div _ _ _ (P_pos A.hM H)
      have ez := es hz; have ew := es hw; have ec := carry_of_pref ep'
      have e₁ : z.1/D=z.2/D := top hz; have e₂ : w.1/D=w.2/D := top hw
      have eq₁ : z.1=w.1 := by
        simpa only [Nat.mod_add_div] using
          congrArg₂ (fun a b => a+D*b) (show z.1%D=w.1%D from congrArg Prod.fst ep') (show z.1/D=w.1/D by omega)
      have sz := hs hz; have sw := hs hw; exact Prod.ext eq₁ (by omega)
  · have hempty : A.loops s t n = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz; exact est (congrArg Key.stage (mem_filter.mp hz).2)
    simp [hempty]

theorem loops_le_two_mul_32_pow (h : A.Near s t) (hb : A.LoopCellBound 16) :
    (A.loops s t n).card ≤ 2*32^(A.highEd s-A.lowEd s) := loops_bound h hb
end Erdos66.Geom.Layout
