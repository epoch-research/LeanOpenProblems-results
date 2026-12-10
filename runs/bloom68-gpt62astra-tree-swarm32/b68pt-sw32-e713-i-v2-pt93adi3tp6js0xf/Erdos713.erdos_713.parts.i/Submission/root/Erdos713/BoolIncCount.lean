import Submission.Erdos713.BoolCountKit
import Submission.Erdos713.BoolGridData

namespace Erdos713.BoolNet.IncCount
open Classical Finset
open scoped Classical

structure Frame (X : Type*) where
  l : X
  v : X
  h : X
  d : X
  r : X
  c : X
  deriving DecidableEq, Fintype

variable {X : Type*} [Fintype X] (G : SimpleGraph X)

noncomputable def neigh (u : X) := G.neighborFinset u
noncomputable def common (u v : X) := neigh G u ∩ neigh G v
noncomputable def cnt (u v : X) := (common G u v).card
noncomputable def bad := univ.filter fun p : X × X => p.1 ≠ p.2 ∧ cnt G p.1 p.2 ≠ 1
noncomputable def badwt := ∑ b ∈ bad G, cnt G b.1 b.2

structure Base (f : Frame X) : Prop where
  lv : G.Adj f.l f.v
  lh : G.Adj f.l f.h
  ld : G.Adj f.l f.d
  vr : G.Adj f.v f.r
  hc : G.Adj f.h f.c
  vh : f.v ≠ f.h
  vd : f.v ≠ f.d
  hd : f.h ≠ f.d
  lr : f.l ≠ f.r
  lc : f.l ≠ f.c

@[simp] lemma mem_neigh {x y : X} : y ∈ neigh G x ↔ G.Adj x y := by simp [neigh]
@[simp] lemma mem_common {x y z : X} : z ∈ common G x y ↔ G.Adj x z ∧ G.Adj y z := by simp [common]

lemma uniq {x y a b : X} (hc : cnt G x y = 1)
    (xa : G.Adj x a) (ya : G.Adj y a) (xb : G.Adj x b) (yb : G.Adj y b) : a = b := by
  apply Finset.card_le_one.mp (show (common G x y).card ≤ 1 by rw [←hc]; rfl) a ((mem_common G).mpr ⟨xa,ya⟩) b ((mem_common G).mpr ⟨xb,yb⟩)

noncomputable def meet [Inhabited X] (u v : X) : X := if h : (common G u v).Nonempty then h.choose else default
lemma meet_mem [Inhabited X] {x y : X} (hc : cnt G x y = 1) : meet G x y ∈ common G x y := by
  have h : (common G x y).Nonempty := Finset.card_pos.mp (show 0 < cnt G x y by omega)
  simpa [meet,h] using Classical.choose_spec h

/-- An optional grid corner, then its parallel-class symbol. -/
noncomputable abbrev zed [Inhabited X] (f : Frame X) := meet G f.r f.c
noncomputable abbrev symb [Inhabited X] (f : Frame X) := meet G f.d (zed G f)

variable [Inhabited X]

noncomputable def stage_lr := (univ : Finset (Frame X)).filter fun f => Base G f ∧ cnt G f.l f.r ≠ 1

lemma bound_lr (B : ℕ) (hb : ∀ x, (neigh G x).card ≤ B) :
    (stage_lr G).card ≤ badwt G * (B * B * B) := by
  classical
  let g (f : Frame X) := (f.l,f.r)
  let w (b : X × X) : ℕ := cnt G b.1 b.2
  let u (f : Frame X) : ℕ := slot (common G f.l f.r) f.v
  let tag (f : Frame X) : Fin 3 → ℕ := ![slot (neigh G f.l) f.h,slot (neigh G f.l) f.d,slot (neigh G f.h) f.c]
  let lim : Fin 3 → ℕ := ![B,B,B]
  have hg := card_le_codec (stage_lr G) (bad G) g w u lim tag
  have bd₀ : (stage_lr G).card ≤ (∑ b ∈ bad G, w b) * ∏ i, lim i := by
    apply hg
    · intro f hf
      obtain ⟨bbf,hfbad⟩ := (mem_filter.mp hf).2
      apply mem_filter.mpr
      refine ⟨mem_univ _, ?_, hfbad⟩
      exact bbf.lr
    · intro f hf
      obtain ⟨bbf,hfbad⟩ := (mem_filter.mp hf).2
      exact slot_lt ((mem_common G).mpr ⟨bbf.lv,bbf.vr.symm⟩)
    · intro f hf i
      obtain ⟨bbf,hfbad⟩ := (mem_filter.mp hf).2
      fin_cases i
      · exact (slot_lt ((mem_neigh G).mpr (bbf.lh))).trans_le (hb _)
      · exact (slot_lt ((mem_neigh G).mpr (bbf.ld))).trans_le (hb _)
      · exact (slot_lt ((mem_neigh G).mpr (bbf.hc))).trans_le (hb _)
    · intro x hx y hy ee eu tgeq
      obtain ⟨bbx,hxbad⟩ := (mem_filter.mp hx).2
      obtain ⟨bby,hybad⟩ := (mem_filter.mp hy).2
      have el : x.l = y.l := congrArg Prod.fst ee
      have er : x.r = y.r := congrArg Prod.snd ee
      have ev : x.v = y.v := by
        apply eq_of_slot (S := common G x.l x.r) ((mem_common G).mpr ⟨bbx.lv,bbx.vr.symm⟩)
        · simpa only [el,er] using ((mem_common G).mpr ⟨bby.lv,bby.vr.symm⟩)
        · have hh := eu
          simpa [tag,u,←el,←er] using hh
      have eh : x.h = y.h := by
        apply eq_of_slot (S := neigh G x.l) ((mem_neigh G).mpr (bbx.lh))
        · simpa only [el] using ((mem_neigh G).mpr (bby.lh))
        · have hh := tgeq 0
          simpa [tag,u,←el] using hh
      have ed : x.d = y.d := by
        apply eq_of_slot (S := neigh G x.l) ((mem_neigh G).mpr (bbx.ld))
        · simpa only [el] using ((mem_neigh G).mpr (bby.ld))
        · have hh := tgeq 1
          simpa [tag,u,←el] using hh
      have ec : x.c = y.c := by
        apply eq_of_slot (S := neigh G x.h) ((mem_neigh G).mpr (bbx.hc))
        · simpa only [eh] using ((mem_neigh G).mpr (bby.hc))
        · have hh := tgeq 2
          simpa [tag,u,←eh] using hh
      cases x; cases y; congr <;> assumption
  simpa [w,lim,Fin.prod_univ_succ,badwt,mul_assoc] using bd₀
noncomputable def stage_lc := (univ : Finset (Frame X)).filter fun f => Base G f ∧ cnt G f.l f.c ≠ 1

lemma bound_lc (B : ℕ) (hb : ∀ x, (neigh G x).card ≤ B) :
    (stage_lc G).card ≤ badwt G * (B * B * B) := by
  classical
  let g (f : Frame X) := (f.l,f.c)
  let w (b : X × X) : ℕ := cnt G b.1 b.2
  let u (f : Frame X) : ℕ := slot (common G f.l f.c) f.h
  let tag (f : Frame X) : Fin 3 → ℕ := ![slot (neigh G f.l) f.v,slot (neigh G f.l) f.d,slot (neigh G f.v) f.r]
  let lim : Fin 3 → ℕ := ![B,B,B]
  have hg := card_le_codec (stage_lc G) (bad G) g w u lim tag
  have bd₀ : (stage_lc G).card ≤ (∑ b ∈ bad G, w b) * ∏ i, lim i := by
    apply hg
    · intro f hf
      obtain ⟨bbf,hfbad⟩ := (mem_filter.mp hf).2
      apply mem_filter.mpr
      refine ⟨mem_univ _, ?_, hfbad⟩
      exact bbf.lc
    · intro f hf
      obtain ⟨bbf,hfbad⟩ := (mem_filter.mp hf).2
      exact slot_lt ((mem_common G).mpr ⟨bbf.lh,bbf.hc.symm⟩)
    · intro f hf i
      obtain ⟨bbf,hfbad⟩ := (mem_filter.mp hf).2
      fin_cases i
      · exact (slot_lt ((mem_neigh G).mpr (bbf.lv))).trans_le (hb _)
      · exact (slot_lt ((mem_neigh G).mpr (bbf.ld))).trans_le (hb _)
      · exact (slot_lt ((mem_neigh G).mpr (bbf.vr))).trans_le (hb _)
    · intro x hx y hy ee eu tgeq
      obtain ⟨bbx,hxbad⟩ := (mem_filter.mp hx).2
      obtain ⟨bby,hybad⟩ := (mem_filter.mp hy).2
      have el : x.l = y.l := congrArg Prod.fst ee
      have ec : x.c = y.c := congrArg Prod.snd ee
      have eh : x.h = y.h := by
        apply eq_of_slot (S := common G x.l x.c) ((mem_common G).mpr ⟨bbx.lh,bbx.hc.symm⟩)
        · simpa only [el,ec] using ((mem_common G).mpr ⟨bby.lh,bby.hc.symm⟩)
        · have hh := eu
          simpa [tag,u,←el,←ec] using hh
      have ev : x.v = y.v := by
        apply eq_of_slot (S := neigh G x.l) ((mem_neigh G).mpr (bbx.lv))
        · simpa only [el] using ((mem_neigh G).mpr (bby.lv))
        · have hh := tgeq 0
          simpa [tag,u,←el] using hh
      have ed : x.d = y.d := by
        apply eq_of_slot (S := neigh G x.l) ((mem_neigh G).mpr (bbx.ld))
        · simpa only [el] using ((mem_neigh G).mpr (bby.ld))
        · have hh := tgeq 1
          simpa [tag,u,←el] using hh
      have er : x.r = y.r := by
        apply eq_of_slot (S := neigh G x.v) ((mem_neigh G).mpr (bbx.vr))
        · simpa only [ev] using ((mem_neigh G).mpr (bby.vr))
        · have hh := tgeq 2
          simpa [tag,u,←ev] using hh
      cases x; cases y; congr <;> assumption
  simpa [w,lim,Fin.prod_univ_succ,badwt,mul_assoc] using bd₀
noncomputable def stage_rc := (univ : Finset (Frame X)).filter fun f => Base G f ∧ cnt G f.l f.r = 1 ∧ cnt G f.l f.c = 1 ∧ cnt G f.r f.c ≠ 1

lemma bound_rc (B : ℕ) (hb : ∀ x, (neigh G x).card ≤ B) :
    (stage_rc G).card ≤ (bad G).card * (Fintype.card X * B) := by
  classical
  let g (f : Frame X) := (f.r,f.c)
  let w (b : X × X) : ℕ := 1
  let u (f : Frame X) : ℕ := 0
  let tag (f : Frame X) : Fin 2 → ℕ := ![slot (univ : Finset X) f.l,slot (neigh G f.l) f.d]
  let lim : Fin 2 → ℕ := ![Fintype.card X,B]
  have hg := card_le_codec (stage_rc G) (bad G) g w u lim tag
  have bd₀ : (stage_rc G).card ≤ (∑ b ∈ bad G, w b) * ∏ i, lim i := by
    apply hg
    · intro f hf
      obtain ⟨bbf,hflr,hflc,hfbad⟩ := (mem_filter.mp hf).2
      apply mem_filter.mpr
      refine ⟨mem_univ _, ?_, hfbad⟩
      change f.r ≠ f.c
      intro h
      apply bbf.vh
      apply uniq G hflr bbf.lv bbf.vr.symm bbf.lh
      simpa [h] using bbf.hc.symm
    · intro f hf
      obtain ⟨bbf,hflr,hflc,hfbad⟩ := (mem_filter.mp hf).2
      decide
    · intro f hf i
      obtain ⟨bbf,hflr,hflc,hfbad⟩ := (mem_filter.mp hf).2
      fin_cases i
      · simpa [tag,lim] using slot_lt (mem_univ f.l)
      · exact (slot_lt ((mem_neigh G).mpr (bbf.ld))).trans_le (hb _)
    · intro x hx y hy ee eu tgeq
      obtain ⟨bbx,hxlr,hxlc,hxbad⟩ := (mem_filter.mp hx).2
      obtain ⟨bby,hylr,hylc,hybad⟩ := (mem_filter.mp hy).2
      have er : x.r = y.r := congrArg Prod.fst ee
      have ec : x.c = y.c := congrArg Prod.snd ee
      have el : x.l = y.l := by
        apply eq_of_slot (S := univ) (mem_univ _)
        · exact mem_univ _
        · have hh := tgeq 0
          simpa [tag,u] using hh
      have ed : x.d = y.d := by
        apply eq_of_slot (S := neigh G x.l) ((mem_neigh G).mpr (bbx.ld))
        · simpa only [el] using ((mem_neigh G).mpr (bby.ld))
        · have hh := tgeq 1
          simpa [tag,u,←el] using hh
      have ev : x.v = y.v := by
        apply uniq G hxlr (bbx.lv) (bbx.vr.symm)
        · simpa only [el] using (bby.lv)
        · simpa only [er] using (bby.vr.symm)
      have eh : x.h = y.h := by
        apply uniq G hxlc (bbx.lh) (bbx.hc.symm)
        · simpa only [el] using (bby.lh)
        · simpa only [ec] using (bby.hc.symm)
      cases x; cases y; congr <;> assumption
  simpa [w,lim,Fin.prod_univ_succ,badwt,mul_assoc] using bd₀
noncomputable def stage_vz := (univ : Finset (Frame X)).filter fun f => Base G f ∧ cnt G f.l f.r = 1 ∧ cnt G f.l f.c = 1 ∧ cnt G f.r f.c = 1 ∧ cnt G f.v (zed G f) ≠ 1

lemma bound_vz (B : ℕ) (hb : ∀ x, (neigh G x).card ≤ B) :
    (stage_vz G).card ≤ badwt G * (B * B * B) := by
  classical
  let g (f : Frame X) := (f.v,(zed G f))
  let w (b : X × X) : ℕ := cnt G b.1 b.2
  let u (f : Frame X) : ℕ := slot (common G f.v (zed G f)) f.r
  let tag (f : Frame X) : Fin 3 → ℕ := ![slot (neigh G f.v) f.l,slot (neigh G (zed G f)) f.c,slot (neigh G f.l) f.d]
  let lim : Fin 3 → ℕ := ![B,B,B]
  have hg := card_le_codec (stage_vz G) (bad G) g w u lim tag
  have bd₀ : (stage_vz G).card ≤ (∑ b ∈ bad G, w b) * ∏ i, lim i := by
    apply hg
    · intro f hf
      obtain ⟨bbf,hflr,hflc,hfrc,hfbad⟩ := (mem_filter.mp hf).2
      apply mem_filter.mpr
      refine ⟨mem_univ _, ?_, hfbad⟩
      change f.v ≠ zed G f
      intro he
      have hlz : G.Adj f.l (zed G f) := he ▸ bbf.lv
      have ev := uniq G hflr bbf.lv bbf.vr.symm hlz (mem_common G |>.mp (meet_mem G (hc := hfrc))).1
      have eh := uniq G hflc bbf.lh bbf.hc.symm hlz (mem_common G |>.mp (meet_mem G (hc := hfrc))).2
      exact bbf.vh (ev.trans eh.symm)
    · intro f hf
      obtain ⟨bbf,hflr,hflc,hfrc,hfbad⟩ := (mem_filter.mp hf).2
      exact slot_lt ((mem_common G).mpr ⟨bbf.vr,(mem_common G |>.mp (meet_mem G (hc := hfrc))).1.symm⟩)
    · intro f hf i
      obtain ⟨bbf,hflr,hflc,hfrc,hfbad⟩ := (mem_filter.mp hf).2
      fin_cases i
      · exact (slot_lt ((mem_neigh G).mpr (bbf.lv.symm))).trans_le (hb _)
      · exact (slot_lt ((mem_neigh G).mpr ((mem_common G |>.mp (meet_mem G (hc := hfrc))).2.symm))).trans_le (hb _)
      · exact (slot_lt ((mem_neigh G).mpr (bbf.ld))).trans_le (hb _)
    · intro x hx y hy ee eu tgeq
      obtain ⟨bbx,hxlr,hxlc,hxrc,hxbad⟩ := (mem_filter.mp hx).2
      obtain ⟨bby,hylr,hylc,hyrc,hybad⟩ := (mem_filter.mp hy).2
      have ev : x.v = y.v := congrArg Prod.fst ee
      have ez : (zed G x) = (zed G y) := congrArg Prod.snd ee
      have er : x.r = y.r := by
        apply eq_of_slot (S := common G x.v (zed G x)) ((mem_common G).mpr ⟨bbx.vr,(mem_common G |>.mp (meet_mem G (hc := hxrc))).1.symm⟩)
        · simpa only [ev,ez] using ((mem_common G).mpr ⟨bby.vr,(mem_common G |>.mp (meet_mem G (hc := hyrc))).1.symm⟩)
        · have hh := eu
          simpa [tag,u,←ev,←ez] using hh
      have el : x.l = y.l := by
        apply eq_of_slot (S := neigh G x.v) ((mem_neigh G).mpr (bbx.lv.symm))
        · simpa only [ev] using ((mem_neigh G).mpr (bby.lv.symm))
        · have hh := tgeq 0
          simpa [tag,u,←ev] using hh
      have ec : x.c = y.c := by
        apply eq_of_slot (S := neigh G (zed G x)) ((mem_neigh G).mpr ((mem_common G |>.mp (meet_mem G (hc := hxrc))).2.symm))
        · simpa only [ez] using ((mem_neigh G).mpr ((mem_common G |>.mp (meet_mem G (hc := hyrc))).2.symm))
        · have hh := tgeq 1
          simpa [tag,u,←ez] using hh
      have ed : x.d = y.d := by
        apply eq_of_slot (S := neigh G x.l) ((mem_neigh G).mpr (bbx.ld))
        · simpa only [el] using ((mem_neigh G).mpr (bby.ld))
        · have hh := tgeq 2
          simpa [tag,u,←el] using hh
      have eh : x.h = y.h := by
        apply uniq G hxlc (bbx.lh) (bbx.hc.symm)
        · simpa only [el] using (bby.lh)
        · simpa only [ec] using (bby.hc.symm)
      cases x; cases y; congr <;> assumption
  simpa [w,lim,Fin.prod_univ_succ,badwt,mul_assoc] using bd₀
noncomputable def stage_hz := (univ : Finset (Frame X)).filter fun f => Base G f ∧ cnt G f.l f.r = 1 ∧ cnt G f.l f.c = 1 ∧ cnt G f.r f.c = 1 ∧ cnt G f.h (zed G f) ≠ 1

lemma bound_hz (B : ℕ) (hb : ∀ x, (neigh G x).card ≤ B) :
    (stage_hz G).card ≤ badwt G * (B * B * B) := by
  classical
  let g (f : Frame X) := (f.h,(zed G f))
  let w (b : X × X) : ℕ := cnt G b.1 b.2
  let u (f : Frame X) : ℕ := slot (common G f.h (zed G f)) f.c
  let tag (f : Frame X) : Fin 3 → ℕ := ![slot (neigh G f.h) f.l,slot (neigh G (zed G f)) f.r,slot (neigh G f.l) f.d]
  let lim : Fin 3 → ℕ := ![B,B,B]
  have hg := card_le_codec (stage_hz G) (bad G) g w u lim tag
  have bd₀ : (stage_hz G).card ≤ (∑ b ∈ bad G, w b) * ∏ i, lim i := by
    apply hg
    · intro f hf
      obtain ⟨bbf,hflr,hflc,hfrc,hfbad⟩ := (mem_filter.mp hf).2
      apply mem_filter.mpr
      refine ⟨mem_univ _, ?_, hfbad⟩
      change f.h ≠ zed G f
      intro he
      have hlz : G.Adj f.l (zed G f) := he ▸ bbf.lh
      have ev := uniq G hflr bbf.lv bbf.vr.symm hlz (mem_common G |>.mp (meet_mem G (hc := hfrc))).1
      have eh := uniq G hflc bbf.lh bbf.hc.symm hlz (mem_common G |>.mp (meet_mem G (hc := hfrc))).2
      exact bbf.vh (ev.trans eh.symm)
    · intro f hf
      obtain ⟨bbf,hflr,hflc,hfrc,hfbad⟩ := (mem_filter.mp hf).2
      exact slot_lt ((mem_common G).mpr ⟨bbf.hc,(mem_common G |>.mp (meet_mem G (hc := hfrc))).2.symm⟩)
    · intro f hf i
      obtain ⟨bbf,hflr,hflc,hfrc,hfbad⟩ := (mem_filter.mp hf).2
      fin_cases i
      · exact (slot_lt ((mem_neigh G).mpr (bbf.lh.symm))).trans_le (hb _)
      · exact (slot_lt ((mem_neigh G).mpr ((mem_common G |>.mp (meet_mem G (hc := hfrc))).1.symm))).trans_le (hb _)
      · exact (slot_lt ((mem_neigh G).mpr (bbf.ld))).trans_le (hb _)
    · intro x hx y hy ee eu tgeq
      obtain ⟨bbx,hxlr,hxlc,hxrc,hxbad⟩ := (mem_filter.mp hx).2
      obtain ⟨bby,hylr,hylc,hyrc,hybad⟩ := (mem_filter.mp hy).2
      have eh : x.h = y.h := congrArg Prod.fst ee
      have ez : (zed G x) = (zed G y) := congrArg Prod.snd ee
      have ec : x.c = y.c := by
        apply eq_of_slot (S := common G x.h (zed G x)) ((mem_common G).mpr ⟨bbx.hc,(mem_common G |>.mp (meet_mem G (hc := hxrc))).2.symm⟩)
        · simpa only [eh,ez] using ((mem_common G).mpr ⟨bby.hc,(mem_common G |>.mp (meet_mem G (hc := hyrc))).2.symm⟩)
        · have hh := eu
          simpa [tag,u,←eh,←ez] using hh
      have el : x.l = y.l := by
        apply eq_of_slot (S := neigh G x.h) ((mem_neigh G).mpr (bbx.lh.symm))
        · simpa only [eh] using ((mem_neigh G).mpr (bby.lh.symm))
        · have hh := tgeq 0
          simpa [tag,u,←eh] using hh
      have er : x.r = y.r := by
        apply eq_of_slot (S := neigh G (zed G x)) ((mem_neigh G).mpr ((mem_common G |>.mp (meet_mem G (hc := hxrc))).1.symm))
        · simpa only [ez] using ((mem_neigh G).mpr ((mem_common G |>.mp (meet_mem G (hc := hyrc))).1.symm))
        · have hh := tgeq 1
          simpa [tag,u,←ez] using hh
      have ed : x.d = y.d := by
        apply eq_of_slot (S := neigh G x.l) ((mem_neigh G).mpr (bbx.ld))
        · simpa only [el] using ((mem_neigh G).mpr (bby.ld))
        · have hh := tgeq 2
          simpa [tag,u,←el] using hh
      have ev : x.v = y.v := by
        apply uniq G hxlr (bbx.lv) (bbx.vr.symm)
        · simpa only [el] using (bby.lv)
        · simpa only [er] using (bby.vr.symm)
      cases x; cases y; congr <;> assumption
  simpa [w,lim,Fin.prod_univ_succ,badwt,mul_assoc] using bd₀
noncomputable def stage_dz := (univ : Finset (Frame X)).filter fun f => Base G f ∧ cnt G f.l f.r = 1 ∧ cnt G f.l f.c = 1 ∧ cnt G f.r f.c = 1 ∧ cnt G f.v (zed G f) = 1 ∧ cnt G f.h (zed G f) = 1 ∧ cnt G f.d (zed G f) ≠ 1

lemma bound_dz (B : ℕ) (hb : ∀ x, (neigh G x).card ≤ B) :
    (stage_dz G).card ≤ (bad G).card * (B * B * B) := by
  classical
  let g (f : Frame X) := (f.d,(zed G f))
  let w (b : X × X) : ℕ := 1
  let u (f : Frame X) : ℕ := 0
  let tag (f : Frame X) : Fin 3 → ℕ := ![slot (neigh G f.d) f.l,slot (neigh G f.l) f.v,slot (neigh G f.l) f.h]
  let lim : Fin 3 → ℕ := ![B,B,B]
  have hg := card_le_codec (stage_dz G) (bad G) g w u lim tag
  have bd₀ : (stage_dz G).card ≤ (∑ b ∈ bad G, w b) * ∏ i, lim i := by
    apply hg
    · intro f hf
      obtain ⟨bbf,hflr,hflc,hfrc,hfvz,hfhz,hfbad⟩ := (mem_filter.mp hf).2
      apply mem_filter.mpr
      refine ⟨mem_univ _, ?_, hfbad⟩
      change f.d ≠ zed G f
      intro he
      have hlz : G.Adj f.l (zed G f) := he ▸ bbf.ld
      have ev := uniq G hflr bbf.lv bbf.vr.symm hlz (mem_common G |>.mp (meet_mem G (hc := hfrc))).1
      have eh := uniq G hflc bbf.lh bbf.hc.symm hlz (mem_common G |>.mp (meet_mem G (hc := hfrc))).2
      exact bbf.vh (ev.trans eh.symm)
    · intro f hf
      obtain ⟨bbf,hflr,hflc,hfrc,hfvz,hfhz,hfbad⟩ := (mem_filter.mp hf).2
      decide
    · intro f hf i
      obtain ⟨bbf,hflr,hflc,hfrc,hfvz,hfhz,hfbad⟩ := (mem_filter.mp hf).2
      fin_cases i
      · exact (slot_lt ((mem_neigh G).mpr (bbf.ld.symm))).trans_le (hb _)
      · exact (slot_lt ((mem_neigh G).mpr (bbf.lv))).trans_le (hb _)
      · exact (slot_lt ((mem_neigh G).mpr (bbf.lh))).trans_le (hb _)
    · intro x hx y hy ee eu tgeq
      obtain ⟨bbx,hxlr,hxlc,hxrc,hxvz,hxhz,hxbad⟩ := (mem_filter.mp hx).2
      obtain ⟨bby,hylr,hylc,hyrc,hyvz,hyhz,hybad⟩ := (mem_filter.mp hy).2
      have ed : x.d = y.d := congrArg Prod.fst ee
      have ez : (zed G x) = (zed G y) := congrArg Prod.snd ee
      have el : x.l = y.l := by
        apply eq_of_slot (S := neigh G x.d) ((mem_neigh G).mpr (bbx.ld.symm))
        · simpa only [ed] using ((mem_neigh G).mpr (bby.ld.symm))
        · have hh := tgeq 0
          simpa [tag,u,←ed] using hh
      have ev : x.v = y.v := by
        apply eq_of_slot (S := neigh G x.l) ((mem_neigh G).mpr (bbx.lv))
        · simpa only [el] using ((mem_neigh G).mpr (bby.lv))
        · have hh := tgeq 1
          simpa [tag,u,←el] using hh
      have eh : x.h = y.h := by
        apply eq_of_slot (S := neigh G x.l) ((mem_neigh G).mpr (bbx.lh))
        · simpa only [el] using ((mem_neigh G).mpr (bby.lh))
        · have hh := tgeq 2
          simpa [tag,u,←el] using hh
      have er : x.r = y.r := by
        apply uniq G hxvz (bbx.vr) ((mem_common G |>.mp (meet_mem G (hc := hxrc))).1.symm)
        · simpa only [ev] using (bby.vr)
        · simpa only [ez] using ((mem_common G |>.mp (meet_mem G (hc := hyrc))).1.symm)
      have ec : x.c = y.c := by
        apply uniq G hxhz (bbx.hc) ((mem_common G |>.mp (meet_mem G (hc := hxrc))).2.symm)
        · simpa only [eh] using (bby.hc)
        · simpa only [ez] using ((mem_common G |>.mp (meet_mem G (hc := hyrc))).2.symm)
      cases x; cases y; congr <;> assumption
  simpa [w,lim,Fin.prod_univ_succ,badwt,mul_assoc] using bd₀
noncomputable def stage_lt := (univ : Finset (Frame X)).filter fun f => Base G f ∧ cnt G f.l f.r = 1 ∧ cnt G f.l f.c = 1 ∧ cnt G f.r f.c = 1 ∧ cnt G f.v (zed G f) = 1 ∧ cnt G f.h (zed G f) = 1 ∧ cnt G f.d (zed G f) = 1 ∧ cnt G f.l (symb G f) ≠ 1

lemma bound_lt (B : ℕ) (hb : ∀ x, (neigh G x).card ≤ B) :
    (stage_lt G).card ≤ badwt G * (B * B * B) := by
  classical
  let g (f : Frame X) := (f.l,(symb G f))
  let w (b : X × X) : ℕ := cnt G b.1 b.2
  let u (f : Frame X) : ℕ := slot (common G f.l (symb G f)) f.d
  let tag (f : Frame X) : Fin 3 → ℕ := ![slot (neigh G (symb G f)) (zed G f),slot (neigh G f.l) f.v,slot (neigh G f.l) f.h]
  let lim : Fin 3 → ℕ := ![B,B,B]
  have hg := card_le_codec (stage_lt G) (bad G) g w u lim tag
  have bd₀ : (stage_lt G).card ≤ (∑ b ∈ bad G, w b) * ∏ i, lim i := by
    apply hg
    · intro f hf
      obtain ⟨bbf,hflr,hflc,hfrc,hfvz,hfhz,hfdz,hfbad⟩ := (mem_filter.mp hf).2
      apply mem_filter.mpr
      refine ⟨mem_univ _, ?_, hfbad⟩
      change f.l ≠ symb G f
      intro h
      have hlz : G.Adj f.l (zed G f) := by simpa [h] using (mem_common G |>.mp (meet_mem G (hc := hfdz))).2.symm
      have ev := uniq G hflr bbf.lv bbf.vr.symm hlz (mem_common G |>.mp (meet_mem G (hc := hfrc))).1
      have eh := uniq G hflc bbf.lh bbf.hc.symm hlz (mem_common G |>.mp (meet_mem G (hc := hfrc))).2
      exact bbf.vh (ev.trans eh.symm)
    · intro f hf
      obtain ⟨bbf,hflr,hflc,hfrc,hfvz,hfhz,hfdz,hfbad⟩ := (mem_filter.mp hf).2
      exact slot_lt ((mem_common G).mpr ⟨bbf.ld,(mem_common G |>.mp (meet_mem G (hc := hfdz))).1.symm⟩)
    · intro f hf i
      obtain ⟨bbf,hflr,hflc,hfrc,hfvz,hfhz,hfdz,hfbad⟩ := (mem_filter.mp hf).2
      fin_cases i
      · exact (slot_lt ((mem_neigh G).mpr ((mem_common G |>.mp (meet_mem G (hc := hfdz))).2.symm))).trans_le (hb _)
      · exact (slot_lt ((mem_neigh G).mpr (bbf.lv))).trans_le (hb _)
      · exact (slot_lt ((mem_neigh G).mpr (bbf.lh))).trans_le (hb _)
    · intro x hx y hy ee eu tgeq
      obtain ⟨bbx,hxlr,hxlc,hxrc,hxvz,hxhz,hxdz,hxbad⟩ := (mem_filter.mp hx).2
      obtain ⟨bby,hylr,hylc,hyrc,hyvz,hyhz,hydz,hybad⟩ := (mem_filter.mp hy).2
      have el : x.l = y.l := congrArg Prod.fst ee
      have et : (symb G x) = (symb G y) := congrArg Prod.snd ee
      have ed : x.d = y.d := by
        apply eq_of_slot (S := common G x.l (symb G x)) ((mem_common G).mpr ⟨bbx.ld,(mem_common G |>.mp (meet_mem G (hc := hxdz))).1.symm⟩)
        · simpa only [el,et] using ((mem_common G).mpr ⟨bby.ld,(mem_common G |>.mp (meet_mem G (hc := hydz))).1.symm⟩)
        · have hh := eu
          simpa [tag,u,←el,←et] using hh
      have ez : (zed G x) = (zed G y) := by
        apply eq_of_slot (S := neigh G (symb G x)) ((mem_neigh G).mpr ((mem_common G |>.mp (meet_mem G (hc := hxdz))).2.symm))
        · simpa only [et] using ((mem_neigh G).mpr ((mem_common G |>.mp (meet_mem G (hc := hydz))).2.symm))
        · have hh := tgeq 0
          simpa [tag,u,←et] using hh
      have ev : x.v = y.v := by
        apply eq_of_slot (S := neigh G x.l) ((mem_neigh G).mpr (bbx.lv))
        · simpa only [el] using ((mem_neigh G).mpr (bby.lv))
        · have hh := tgeq 1
          simpa [tag,u,←el] using hh
      have eh : x.h = y.h := by
        apply eq_of_slot (S := neigh G x.l) ((mem_neigh G).mpr (bbx.lh))
        · simpa only [el] using ((mem_neigh G).mpr (bby.lh))
        · have hh := tgeq 2
          simpa [tag,u,←el] using hh
      have er : x.r = y.r := by
        apply uniq G hxvz (bbx.vr) ((mem_common G |>.mp (meet_mem G (hc := hxrc))).1.symm)
        · simpa only [ev] using (bby.vr)
        · simpa only [ez] using ((mem_common G |>.mp (meet_mem G (hc := hyrc))).1.symm)
      have ec : x.c = y.c := by
        apply uniq G hxhz (bbx.hc) ((mem_common G |>.mp (meet_mem G (hc := hxrc))).2.symm)
        · simpa only [eh] using (bby.hc)
        · simpa only [ez] using ((mem_common G |>.mp (meet_mem G (hc := hyrc))).2.symm)
      cases x; cases y; congr <;> assumption
  simpa [w,lim,Fin.prod_univ_succ,badwt,mul_assoc] using bd₀
noncomputable def stage_rt := (univ : Finset (Frame X)).filter fun f => Base G f ∧ cnt G f.l f.r = 1 ∧ cnt G f.l f.c = 1 ∧ cnt G f.r f.c = 1 ∧ cnt G f.v (zed G f) = 1 ∧ cnt G f.h (zed G f) = 1 ∧ cnt G f.d (zed G f) = 1 ∧ cnt G f.l (symb G f) = 1 ∧ cnt G f.r (symb G f) ≠ 1

lemma bound_rt (B : ℕ) (hb : ∀ x, (neigh G x).card ≤ B) :
    (stage_rt G).card ≤ badwt G * (Fintype.card X * B) := by
  classical
  let g (f : Frame X) := (f.r,(symb G f))
  let w (b : X × X) : ℕ := cnt G b.1 b.2
  let u (f : Frame X) : ℕ := slot (common G f.r (symb G f)) (zed G f)
  let tag (f : Frame X) : Fin 2 → ℕ := ![slot (univ : Finset X) f.l,slot (neigh G f.l) f.h]
  let lim : Fin 2 → ℕ := ![Fintype.card X,B]
  have hg := card_le_codec (stage_rt G) (bad G) g w u lim tag
  have bd₀ : (stage_rt G).card ≤ (∑ b ∈ bad G, w b) * ∏ i, lim i := by
    apply hg
    · intro f hf
      obtain ⟨bbf,hflr,hflc,hfrc,hfvz,hfhz,hfdz,hflt,hfbad⟩ := (mem_filter.mp hf).2
      apply mem_filter.mpr
      refine ⟨mem_univ _, ?_, hfbad⟩
      change f.r ≠ symb G f
      intro h
      apply bbf.vd
      apply uniq G hflr bbf.lv bbf.vr.symm bbf.ld
      simpa [h] using (mem_common G |>.mp (meet_mem G (hc := hfdz))).1.symm
    · intro f hf
      obtain ⟨bbf,hflr,hflc,hfrc,hfvz,hfhz,hfdz,hflt,hfbad⟩ := (mem_filter.mp hf).2
      exact slot_lt ((mem_common G).mpr ⟨(mem_common G |>.mp (meet_mem G (hc := hfrc))).1,(mem_common G |>.mp (meet_mem G (hc := hfdz))).2.symm⟩)
    · intro f hf i
      obtain ⟨bbf,hflr,hflc,hfrc,hfvz,hfhz,hfdz,hflt,hfbad⟩ := (mem_filter.mp hf).2
      fin_cases i
      · simpa [tag,lim] using slot_lt (mem_univ f.l)
      · exact (slot_lt ((mem_neigh G).mpr (bbf.lh))).trans_le (hb _)
    · intro x hx y hy ee eu tgeq
      obtain ⟨bbx,hxlr,hxlc,hxrc,hxvz,hxhz,hxdz,hxlt,hxbad⟩ := (mem_filter.mp hx).2
      obtain ⟨bby,hylr,hylc,hyrc,hyvz,hyhz,hydz,hylt,hybad⟩ := (mem_filter.mp hy).2
      have er : x.r = y.r := congrArg Prod.fst ee
      have et : (symb G x) = (symb G y) := congrArg Prod.snd ee
      have ez : (zed G x) = (zed G y) := by
        apply eq_of_slot (S := common G x.r (symb G x)) ((mem_common G).mpr ⟨(mem_common G |>.mp (meet_mem G (hc := hxrc))).1,(mem_common G |>.mp (meet_mem G (hc := hxdz))).2.symm⟩)
        · simpa only [er,et] using ((mem_common G).mpr ⟨(mem_common G |>.mp (meet_mem G (hc := hyrc))).1,(mem_common G |>.mp (meet_mem G (hc := hydz))).2.symm⟩)
        · have hh := eu
          simpa [tag,u,←er,←et] using hh
      have el : x.l = y.l := by
        apply eq_of_slot (S := univ) (mem_univ _)
        · exact mem_univ _
        · have hh := tgeq 0
          simpa [tag,u] using hh
      have eh : x.h = y.h := by
        apply eq_of_slot (S := neigh G x.l) ((mem_neigh G).mpr (bbx.lh))
        · simpa only [el] using ((mem_neigh G).mpr (bby.lh))
        · have hh := tgeq 1
          simpa [tag,u,←el] using hh
      have ev : x.v = y.v := by
        apply uniq G hxlr (bbx.lv) (bbx.vr.symm)
        · simpa only [el] using (bby.lv)
        · simpa only [er] using (bby.vr.symm)
      have ec : x.c = y.c := by
        apply uniq G hxhz (bbx.hc) ((mem_common G |>.mp (meet_mem G (hc := hxrc))).2.symm)
        · simpa only [eh] using (bby.hc)
        · simpa only [ez] using ((mem_common G |>.mp (meet_mem G (hc := hyrc))).2.symm)
      have ed : x.d = y.d := by
        apply uniq G hxlt (bbx.ld) ((mem_common G |>.mp (meet_mem G (hc := hxdz))).1.symm)
        · simpa only [el] using (bby.ld)
        · simpa only [et] using ((mem_common G |>.mp (meet_mem G (hc := hydz))).1.symm)
      cases x; cases y; congr <;> assumption
  simpa [w,lim,Fin.prod_univ_succ,badwt,mul_assoc] using bd₀
noncomputable def stage_ct := (univ : Finset (Frame X)).filter fun f => Base G f ∧ cnt G f.l f.r = 1 ∧ cnt G f.l f.c = 1 ∧ cnt G f.r f.c = 1 ∧ cnt G f.v (zed G f) = 1 ∧ cnt G f.h (zed G f) = 1 ∧ cnt G f.d (zed G f) = 1 ∧ cnt G f.l (symb G f) = 1 ∧ cnt G f.c (symb G f) ≠ 1

lemma bound_ct (B : ℕ) (hb : ∀ x, (neigh G x).card ≤ B) :
    (stage_ct G).card ≤ badwt G * (Fintype.card X * B) := by
  classical
  let g (f : Frame X) := (f.c,(symb G f))
  let w (b : X × X) : ℕ := cnt G b.1 b.2
  let u (f : Frame X) : ℕ := slot (common G f.c (symb G f)) (zed G f)
  let tag (f : Frame X) : Fin 2 → ℕ := ![slot (univ : Finset X) f.l,slot (neigh G f.l) f.v]
  let lim : Fin 2 → ℕ := ![Fintype.card X,B]
  have hg := card_le_codec (stage_ct G) (bad G) g w u lim tag
  have bd₀ : (stage_ct G).card ≤ (∑ b ∈ bad G, w b) * ∏ i, lim i := by
    apply hg
    · intro f hf
      obtain ⟨bbf,hflr,hflc,hfrc,hfvz,hfhz,hfdz,hflt,hfbad⟩ := (mem_filter.mp hf).2
      apply mem_filter.mpr
      refine ⟨mem_univ _, ?_, hfbad⟩
      change f.c ≠ symb G f
      intro h
      apply bbf.hd
      apply uniq G hflc bbf.lh bbf.hc.symm bbf.ld
      simpa [h] using (mem_common G |>.mp (meet_mem G (hc := hfdz))).1.symm
    · intro f hf
      obtain ⟨bbf,hflr,hflc,hfrc,hfvz,hfhz,hfdz,hflt,hfbad⟩ := (mem_filter.mp hf).2
      exact slot_lt ((mem_common G).mpr ⟨(mem_common G |>.mp (meet_mem G (hc := hfrc))).2,(mem_common G |>.mp (meet_mem G (hc := hfdz))).2.symm⟩)
    · intro f hf i
      obtain ⟨bbf,hflr,hflc,hfrc,hfvz,hfhz,hfdz,hflt,hfbad⟩ := (mem_filter.mp hf).2
      fin_cases i
      · simpa [tag,lim] using slot_lt (mem_univ f.l)
      · exact (slot_lt ((mem_neigh G).mpr (bbf.lv))).trans_le (hb _)
    · intro x hx y hy ee eu tgeq
      obtain ⟨bbx,hxlr,hxlc,hxrc,hxvz,hxhz,hxdz,hxlt,hxbad⟩ := (mem_filter.mp hx).2
      obtain ⟨bby,hylr,hylc,hyrc,hyvz,hyhz,hydz,hylt,hybad⟩ := (mem_filter.mp hy).2
      have ec : x.c = y.c := congrArg Prod.fst ee
      have et : (symb G x) = (symb G y) := congrArg Prod.snd ee
      have ez : (zed G x) = (zed G y) := by
        apply eq_of_slot (S := common G x.c (symb G x)) ((mem_common G).mpr ⟨(mem_common G |>.mp (meet_mem G (hc := hxrc))).2,(mem_common G |>.mp (meet_mem G (hc := hxdz))).2.symm⟩)
        · simpa only [ec,et] using ((mem_common G).mpr ⟨(mem_common G |>.mp (meet_mem G (hc := hyrc))).2,(mem_common G |>.mp (meet_mem G (hc := hydz))).2.symm⟩)
        · have hh := eu
          simpa [tag,u,←ec,←et] using hh
      have el : x.l = y.l := by
        apply eq_of_slot (S := univ) (mem_univ _)
        · exact mem_univ _
        · have hh := tgeq 0
          simpa [tag,u] using hh
      have ev : x.v = y.v := by
        apply eq_of_slot (S := neigh G x.l) ((mem_neigh G).mpr (bbx.lv))
        · simpa only [el] using ((mem_neigh G).mpr (bby.lv))
        · have hh := tgeq 1
          simpa [tag,u,←el] using hh
      have eh : x.h = y.h := by
        apply uniq G hxlc (bbx.lh) (bbx.hc.symm)
        · simpa only [el] using (bby.lh)
        · simpa only [ec] using (bby.hc.symm)
      have er : x.r = y.r := by
        apply uniq G hxvz (bbx.vr) ((mem_common G |>.mp (meet_mem G (hc := hxrc))).1.symm)
        · simpa only [ev] using (bby.vr)
        · simpa only [ez] using ((mem_common G |>.mp (meet_mem G (hc := hyrc))).1.symm)
      have ed : x.d = y.d := by
        apply uniq G hxlt (bbx.ld) ((mem_common G |>.mp (meet_mem G (hc := hxdz))).1.symm)
        · simpa only [el] using (bby.ld)
        · simpa only [et] using ((mem_common G |>.mp (meet_mem G (hc := hydz))).1.symm)
      cases x; cases y; congr <;> assumption
  simpa [w,lim,Fin.prod_univ_succ,badwt,mul_assoc] using bd₀

end Erdos713.BoolNet.IncCount
namespace Erdos713.BoolNet.IncCount
open Finset
open scoped Classical
variable {X : Type*} [Fintype X] (G : SimpleGraph X)

lemma neigh_eq (x : X) : neigh G x = N G x := by ext v; simp [N]
lemma cnt_eq (x y : X) : cnt G x y = CoDg G x y := by simp [cnt, common, CoDg, neigh_eq]

noncomputable abbrev Dpair (b : X × X) : ℝ := if b.1 = b.2 then 0 else |(CoDg G b.1 b.2 : ℝ) - 1|
lemma defect_eq : defect G = ∑ b : X × X, Dpair G b := by rw [Fintype.sum_prod_type]; rfl
lemma dnonneg (b : X × X) : 0 ≤ Dpair G b := by dsimp [Dpair]; split <;> positivity
lemma badbounds : ((bad G).card : ℝ) ≤ defect G ∧ (badwt G : ℝ) ≤ 2 * defect G := by
  classical
  have h₁ (b : X × X) (hb : b ∈ bad G) : 1 ≤ Dpair G b ∧ (cnt G b.1 b.2 : ℝ) ≤ 2 * Dpair G b := by
    obtain ⟨hn, hc⟩ := (mem_filter.mp hb).2
    rw [cnt_eq] at hc ⊢
    simp only [Dpair, if_neg hn]
    by_cases hzero : CoDg G b.1 b.2 = 0
    · norm_num [hzero]
    · have hh : 2 ≤ CoDg G b.1 b.2 := by omega
      have hh' : (2:ℝ) ≤ CoDg G b.1 b.2 := by exact_mod_cast hh
      rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ CoDg G b.1 b.2 - 1)]
      constructor <;> linarith
  have hD : ∑ b ∈ bad G, Dpair G b ≤ defect G := by
    rw [defect_eq]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => dnonneg _ _
  constructor
  · calc
      _ = ∑ _b ∈ bad G, (1:ℝ) := by simp
      _ ≤ ∑ b ∈ bad G, Dpair G b := sum_le_sum fun b hb => (h₁ b hb).1
      _ ≤ _ := hD
  · dsimp [badwt]; push_cast
    calc
      _ ≤ ∑ b ∈ bad G, 2 * Dpair G b := sum_le_sum fun b hb => (h₁ b hb).2
      _ = _ := Finset.mul_sum .. |>.symm
      _ ≤ _ := by linarith

section
variable [Inhabited X]

def frame (p : (s : Seed G) × (fun _ : Seed G => X × X) s) : Frame X :=
  ⟨p.1.inf,p.1.v,p.1.h,p.1.d,p.2.1,p.2.2⟩

lemma frame_injective : Function.Injective (frame G) := by
  rintro ⟨⟨_,_,_,_,_,_,_,_,_,_⟩,_,_⟩ ⟨⟨_,_,_,_,_,_,_,_,_,_⟩,_,_⟩ he
  simp [frame] at he
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := he
  rfl

lemma unique_at {a b z : X} (h : cnt G a b = 1) (ha : G.Adj a z) (hb : G.Adj b z) : UniqueAt G a b z :=
  ⟨ha,hb,fun _ hc hd => uniq G h hc hd ha hb⟩

noncomputable def allstages := stage_lr G ∪ stage_lc G ∪ stage_rc G ∪ stage_vz G ∪ stage_hz G ∪ stage_dz G ∪ stage_lt G ∪ stage_rt G ∪ stage_ct G

lemma frame_mem_allstages (s : Seed G) (rc : X × X) (hf : rc ∈ gaps G s) : frame G ⟨s,rc⟩ ∈ allstages G := by
  classical
  let f := frame G ⟨s,rc⟩
  change f ∈ allstages G
  obtain ⟨hm, hn⟩ := (Finset.mem_filter.mp hf)
  obtain ⟨hr,hc⟩ := mem_product.mp hm
  have br := Finset.mem_erase.mp hr
  have bc := Finset.mem_erase.mp hc
  have hbase : Base G f := ⟨s.Iv.symm,s.Ih.symm,s.Id.symm,(mem_filter.mp br.2).2,
    (mem_filter.mp bc.2).2,s.neVH,s.neVD,s.neHD,br.1.symm,bc.1.symm⟩
  have hnines : ¬ (cnt G f.l f.r = 1 ∧ cnt G f.l f.c = 1 ∧ cnt G f.r f.c = 1 ∧
      cnt G f.v (zed G f) = 1 ∧ cnt G f.h (zed G f) = 1 ∧ cnt G f.d (zed G f) = 1 ∧
      cnt G f.l (symb G f) = 1 ∧ cnt G f.r (symb G f) = 1 ∧ cnt G f.c (symb G f) = 1) := by
    rintro ⟨hlr,hlc,hrc,hvz,hhz,hdz,hlt,hrt,hct⟩
    have hz := (mem_common G).mp (meet_mem G (hc := hrc))
    have ht := (mem_common G).mp (meet_mem G (hc := hdz))
    exact hn ⟨zed G f, symb G f, ⟨unique_at G hlr hbase.lv hbase.vr.symm,
        unique_at G hlc hbase.lh hbase.hc.symm, unique_at G hlt hbase.ld ht.1.symm,
        unique_at G hrc hz.1 hz.2, unique_at G hrt hz.1 ht.2.symm,
        unique_at G hct hz.2 ht.2.symm, unique_at G hvz hbase.vr hz.1.symm,
        unique_at G hhz hbase.hc hz.2.symm, unique_at G hdz ht.1 ht.2⟩⟩
  simp only [allstages,mem_union,stage_lr,stage_lc,stage_rc,stage_vz,stage_hz,
    stage_dz,stage_lt,stage_rt,stage_ct,mem_filter,mem_univ,true_and,hbase] 
  simp only [or_assoc]
  by_cases hlr : cnt G f.l f.r = 1
  swap
  · exact Or.inl hlr
  apply Or.inr
  by_cases hlc : cnt G f.l f.c = 1
  swap
  · exact Or.inl hlc
  apply Or.inr
  by_cases hrc : cnt G f.r f.c = 1
  swap
  · exact Or.inl ⟨hlr,hlc,hrc⟩
  apply Or.inr
  by_cases hvz : cnt G f.v (zed G f) = 1
  swap
  · exact Or.inl ⟨hlr,hlc,hrc,hvz⟩
  apply Or.inr
  by_cases hhz : cnt G f.h (zed G f) = 1
  swap
  · exact Or.inl ⟨hlr,hlc,hrc,hhz⟩
  apply Or.inr
  by_cases hdz : cnt G f.d (zed G f) = 1
  swap
  · exact Or.inl ⟨hlr,hlc,hrc,hvz,hhz,hdz⟩
  apply Or.inr
  by_cases hlt : cnt G f.l (symb G f) = 1
  swap
  · exact Or.inl ⟨hlr,hlc,hrc,hvz,hhz,hdz,hlt⟩
  apply Or.inr
  by_cases hrt : cnt G f.r (symb G f) = 1
  swap
  · exact Or.inl ⟨hlr,hlc,hrc,hvz,hhz,hdz,hlt,hrt⟩
  apply Or.inr
  by_cases hct : cnt G f.c (symb G f) = 1
  swap
  · exact ⟨hlr,hlc,hrc,hvz,hhz,hdz,hlt,hct⟩
  exact (hnines ⟨hlr,hlc,hrc,hvz,hhz,hdz,hlt,hrt,hct⟩).elim

lemma gaps_count (S : Finset (Seed G)) (B : ℕ) (hb : ∀ x, (neigh G x).card ≤ B) :
    (∑ s ∈ S, (gaps G s).card) ≤
      badwt G * (5 * B^3 + 2 * Fintype.card X * B) + (bad G).card * (B^3 + Fintype.card X * B) := by
  classical
  have hmap := card_le_card_of_injOn (t := allstages G) (s := S.sigma (gaps G)) (frame G)
    (fun a ha => frame_mem_allstages G a.1 a.2 (mem_sigma.mp ha).2) (frame_injective G).injOn
  rw [Finset.card_sigma] at hmap
  apply hmap.trans
  have hlr := bound_lr G B hb
  have hlc := bound_lc G B hb
  have hrc := bound_rc G B hb
  have hvz := bound_vz G B hb
  have hhz := bound_hz G B hb
  have hdz := bound_dz G B hb
  have hlt := bound_lt G B hb
  have hrt := bound_rt G B hb
  have hct := bound_ct G B hb
  unfold allstages
  have h : ∀ A B : Finset (Frame X), (A ∪ B).card ≤ A.card + B.card := card_union_le
  grw [h, h, h, h, h, h, h, h, hlr,hlc,hrc,hvz,hhz,hdz,hlt,hrt,hct]
  apply le_of_eq; ring
end

/-- Some eligible seed has few defective cells. All losses are measured in the original incidence graph. -/
theorem good_seed (S : Finset (Seed G)) (q : ℝ) (hq : 0 < q)
    (hn : (Fintype.card X : ℝ) ≤ 2 * q^2) (hdg : ∀ x, (Dg G x : ℝ) ≤ 2*q)
    (hdef : defect G ≤ q^4 / 10^60) (hS : q^5 ≤ 8 * (S.card : ℝ)) :
    ∃ s ∈ S, ((gaps G s).card : ℝ) ≤ q^2 / 10^31 := by
  classical
  have hpos : 0 < (S.card : ℝ) := by nlinarith [pow_pos hq 5]
  have h₀ : S.Nonempty := card_pos.mp (by exact_mod_cast hpos)
  obtain ⟨s₀, _⟩ := id h₀
  letI : Inhabited X := ⟨s₀.inf⟩
  let B := ⌊2*q⌋₊
  have hb' : (B:ℝ) ≤ 2*q := Nat.floor_le (by positivity)
  have hcap : ∀ x, (neigh G x).card ≤ B := by
    intro x; exact Nat.le_floor (by simpa [Dg,neigh_eq] using hdg x)
  have hc := gaps_count G S B hcap
  have hc' : (∑ s ∈ S, ((gaps G s).card : ℝ)) ≤
      (badwt G : ℝ) * (5 * (B:ℝ)^3 + 2 * (Fintype.card X:ℝ) * B) + ((bad G).card : ℝ) * ((B:ℝ)^3 + (Fintype.card X:ℝ) * B) := by exact_mod_cast hc
  obtain ⟨hb₁,hb₂⟩ := badbounds G
  have est : (∑ s ∈ S, ((gaps G s).card : ℝ)) ≤
      (2*(q^4/10^60))*(5*(2*q)^3 + 2*(2*q^2)*(2*q)) + (q^4/10^60)*((2*q)^3 + (2*q^2)*(2*q)) := by
    apply hc'.trans
    gcongr
    · exact hb₂.trans (by linarith)
    · exact hb₁.trans hdef
  by_contra! hneg
  have hh := Finset.sum_lt_sum_of_nonempty h₀ hneg
  simp only [Finset.sum_const,nsmul_eq_mul] at hh
  nlinarith only [hh,est, mul_le_mul_of_nonneg_right hS (sq_nonneg q), pow_pos hq 7]

end Erdos713.BoolNet.IncCount
