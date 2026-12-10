import Submission.Erdos713.BoolGridData
import Submission.Erdos713.BoolRect

/-! Latin entries obtained from uniquely incident cells of three pencils. -/
namespace Erdos713.BoolNet
open scoped Classical
variable {X : Type*} [Fintype X] {Q : SimpleGraph X} {s : Seed Q}

namespace UniqueAt
variable {a b z z' : X}
theorem value (h : UniqueAt Q a b z) (h' : UniqueAt Q a b z') : z = z' :=
  h'.2.2 z h.1 h.2.1

theorem cross_ne {a b c z w : X} (h : UniqueAt Q a b z) (h' : UniqueAt Q a c w)
    (hzw : z ≠ w) : b ≠ c := by
  rintro rfl; exact hzw (h.value h')
end UniqueAt

namespace Seed
noncomputable def directions (s : Seed Q) : Finset X := {s.v,s.h,s.d}
noncomputable def zone (s : Seed Q) : Finset X :=
  insert s.inf (((pencil Q s.v s.inf) ∪ (pencil Q s.h s.inf)) ∪ (pencil Q s.d s.inf))

theorem dir_not_inf (s : Seed Q) : s.inf ∉ s.directions := by
  simp [directions]; exact ⟨s.Iv.ne.symm, s.Ih.ne.symm, s.Id.ne.symm⟩

theorem line_pencil {s : Seed Q} {x dir : X} (h : UniqueAt Q s.inf x dir) :
    x ∈ pencil Q dir s.inf := by
  simp only [pencil, N, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨?_,h.2.1.symm⟩
  rintro rfl
  exact s.neVH ((h.2.2 s.v s.Iv.symm s.Iv.symm).trans
    (h.2.2 s.h s.Ih.symm s.Ih.symm).symm)
end Seed

def Safe (s : Seed Q) (r c z t : X) : Prop :=
  r ∉ s.directions ∧ c ∉ s.directions ∧ t ∉ s.directions ∧ z ∉ s.zone ∧ z ∉ s.directions

def Nice (s : Seed Q) (r c z t : X) : Prop := Clean Q s r c z t ∧ Safe s r c z t

/-- Distinct cells anywhere in the grid have distinct finite crossing points. -/
theorem clean_rc_of_same_z {r c r' c' z t t' : X}
    (h : Clean Q s r c z t) (h' : Clean Q s r' c' z t') : (r,c) = (r',c') :=
  Prod.ext (h.vz.value h'.vz) (h.hz.value h'.hz)

theorem clean_row_inj {r c c' z z' t : X} (w : Clean Q s r c z t)
    (w' : Clean Q s r c' z' t) : c = c' := by
  have h := w.rt.value w'.rt; subst z'; exact w.hz.value w'.hz

theorem clean_col_inj {r r' c z z' t : X} (w : Clean Q s r c z t)
    (w' : Clean Q s r' c z' t) : r = r' := by
  have h := w.ct.value w'.ct; subst z'; exact w.vz.value w'.vz

theorem clean_unique_val {r c z z' t t' : X} (w : Clean Q s r c z t)
    (w' : Clean Q s r c z' t') : t = t' := by
  have h := w.meet.value w'.meet; subst z'; exact w.dz.value w'.dz

namespace Seed
/-- The point and line names of an intercalate, before checking the incidence constraints. -/
def pointNames (s : Seed Q) (a b c d : X) : FPoint → X
  | .v => s.v | .h => s.h | .d => s.d | .p11 => a | .p12 => b | .p21 => c | .p22 => d

def lineNames (s : Seed Q) (a b c d e f g : X) : FLine → X
  | .inf => s.inf | .r1 => a | .r2 => b | .c1 => c | .c2 => d | .t0 => e | .t1 => f | .t2 => g
end Seed

-- generated role separation
set_option maxHeartbeats 3000000 in
theorem failure_of_nice_square {r1 r2 c1 c2 z11 z12 z21 z22 t0 t1 t2 : X}
    (hR : r1 ≠ r2) (hC : c1 ≠ c2) (hT : t1 ≠ t2)
    (h11 : Nice s r1 c1 z11 t1) (h12 : Nice s r1 c2 z12 t0)
    (h21 : Nice s r2 c1 z21 t0) (h22 : Nice s r2 c2 z22 t2) : HasStrongFailure Q := by
  let pp := s.pointNames z11 z12 z21 z22
  let ll := s.lineNames r1 r2 c1 c2 t0 t1 t2
  have swap11 : t0 ≠ t1 := by
    intro e; subst t1; exact hC (clean_row_inj h11.1 h12.1)
  have swAp22 : t0 ≠ t2 := by
    intro e; subst t2; exact hC (clean_row_inj h21.1 h22.1)
  have dirs := s.dir_not_inf
  simp only [Seed.directions, Finset.mem_insert, Finset.mem_singleton, not_or] at dirs
  have nm₁ := s.neVH
  have nm₂ := s.neVD
  have nm₃ := s.neHD
  have pen_r1 := Seed.line_pencil (s := s) h11.1.rv
  have ex_r1 : r1 ≠ s.inf := (Finset.mem_erase.mp pen_r1).1
  have zo_r1 : r1 ∈ s.zone := by simp [Seed.zone, pen_r1]
  have ex_r1_t0 : r1 ≠ t0 := h11.1.rv.cross_ne h12.1.td s.neVD
  have ex_r1_t1 : r1 ≠ t1 := h11.1.rv.cross_ne h11.1.td s.neVD
  have ex_r1_t2 : r1 ≠ t2 := h11.1.rv.cross_ne h22.1.td s.neVD
  have pen_r2 := Seed.line_pencil (s := s) h21.1.rv
  have ex_r2 : r2 ≠ s.inf := (Finset.mem_erase.mp pen_r2).1
  have zo_r2 : r2 ∈ s.zone := by simp [Seed.zone, pen_r2]
  have ex_r2_t0 : r2 ≠ t0 := h21.1.rv.cross_ne h12.1.td s.neVD
  have ex_r2_t1 : r2 ≠ t1 := h21.1.rv.cross_ne h11.1.td s.neVD
  have ex_r2_t2 : r2 ≠ t2 := h21.1.rv.cross_ne h22.1.td s.neVD
  have pen_c1 := Seed.line_pencil (s := s) h11.1.ch
  have ex_c1 : c1 ≠ s.inf := (Finset.mem_erase.mp pen_c1).1
  have zo_c1 : c1 ∈ s.zone := by simp [Seed.zone, pen_c1]
  have ex_c1_r1 : c1 ≠ r1 := h11.1.ch.cross_ne h11.1.rv s.neVH.symm
  have ex_c1_r2 : c1 ≠ r2 := h11.1.ch.cross_ne h21.1.rv s.neVH.symm
  have ex_c1_t0 : c1 ≠ t0 := h11.1.ch.cross_ne h12.1.td s.neHD
  have ex_c1_t1 : c1 ≠ t1 := h11.1.ch.cross_ne h11.1.td s.neHD
  have ex_c1_t2 : c1 ≠ t2 := h11.1.ch.cross_ne h22.1.td s.neHD
  have pen_c2 := Seed.line_pencil (s := s) h12.1.ch
  have ex_c2 : c2 ≠ s.inf := (Finset.mem_erase.mp pen_c2).1
  have zo_c2 : c2 ∈ s.zone := by simp [Seed.zone, pen_c2]
  have ex_c2_r1 : c2 ≠ r1 := h12.1.ch.cross_ne h11.1.rv s.neVH.symm
  have ex_c2_r2 : c2 ≠ r2 := h12.1.ch.cross_ne h21.1.rv s.neVH.symm
  have ex_c2_t0 : c2 ≠ t0 := h12.1.ch.cross_ne h12.1.td s.neHD
  have ex_c2_t1 : c2 ≠ t1 := h12.1.ch.cross_ne h11.1.td s.neHD
  have ex_c2_t2 : c2 ≠ t2 := h12.1.ch.cross_ne h22.1.td s.neHD
  have pen_t0 := Seed.line_pencil (s := s) h12.1.td
  have ex_t0 : t0 ≠ s.inf := (Finset.mem_erase.mp pen_t0).1
  have zo_t0 : t0 ∈ s.zone := by simp [Seed.zone, pen_t0]
  have pen_t1 := Seed.line_pencil (s := s) h11.1.td
  have ex_t1 : t1 ≠ s.inf := (Finset.mem_erase.mp pen_t1).1
  have zo_t1 : t1 ∈ s.zone := by simp [Seed.zone, pen_t1]
  have pen_t2 := Seed.line_pencil (s := s) h22.1.td
  have ex_t2 : t2 ≠ s.inf := (Finset.mem_erase.mp pen_t2).1
  have zo_t2 : t2 ∈ s.zone := by simp [Seed.zone, pen_t2]
  have zo_inf : s.inf ∈ s.zone := by simp [Seed.zone]
  have dis_z11_z12 : z11 ≠ z12 := by intro e; subst z12; exact hC (congrArg Prod.snd (clean_rc_of_same_z h11.1 h12.1))
  have dis_z11_z21 : z11 ≠ z21 := by intro e; subst z21; exact hR (congrArg Prod.fst (clean_rc_of_same_z h11.1 h21.1))
  have dis_z11_z22 : z11 ≠ z22 := by intro e; subst z22; exact hR (congrArg Prod.fst (clean_rc_of_same_z h11.1 h22.1))
  have dis_z12_z21 : z12 ≠ z21 := by intro e; subst z21; exact hR (congrArg Prod.fst (clean_rc_of_same_z h12.1 h21.1))
  have dis_z12_z22 : z12 ≠ z22 := by intro e; subst z22; exact hR (congrArg Prod.fst (clean_rc_of_same_z h12.1 h22.1))
  have dis_z21_z22 : z21 ≠ z22 := by intro e; subst z22; exact hC (congrArg Prod.snd (clean_rc_of_same_z h21.1 h22.1))
  obtain ⟨h11r, h11c, h11t, h11z, h11zdir⟩ := h11.2
  simp only [Seed.directions, Finset.mem_insert, Finset.mem_singleton, not_or] at h11r h11c h11t h11zdir
  obtain ⟨h12r, h12c, h12t, h12z, h12zdir⟩ := h12.2
  simp only [Seed.directions, Finset.mem_insert, Finset.mem_singleton, not_or] at h12r h12c h12t h12zdir
  obtain ⟨h21r, h21c, h21t, h21z, h21zdir⟩ := h21.2
  simp only [Seed.directions, Finset.mem_insert, Finset.mem_singleton, not_or] at h21r h21c h21t h21zdir
  obtain ⟨h22r, h22c, h22t, h22z, h22zdir⟩ := h22.2
  simp only [Seed.directions, Finset.mem_insert, Finset.mem_singleton, not_or] at h22r h22c h22t h22zdir
  refine ⟨pp,ll,?_,?_⟩
  · intro a b hh
    rcases a with a|a <;> rcases b with b|b
    · cases a <;> cases b <;> simp only [Sum.elim_inl, Sum.elim_inr, pp, ll, Seed.pointNames, Seed.lineNames] at hh
      · rfl
      · exact False.elim (nm₁ hh)
      · exact False.elim (nm₂ hh)
      · exact False.elim (h11zdir.1 hh.symm)
      · exact False.elim (h12zdir.1 hh.symm)
      · exact False.elim (h21zdir.1 hh.symm)
      · exact False.elim (h22zdir.1 hh.symm)
      · exact False.elim (nm₁ hh.symm)
      · rfl
      · exact False.elim (nm₃ hh)
      · exact False.elim (h11zdir.2.1 hh.symm)
      · exact False.elim (h12zdir.2.1 hh.symm)
      · exact False.elim (h21zdir.2.1 hh.symm)
      · exact False.elim (h22zdir.2.1 hh.symm)
      · exact False.elim (nm₂ hh.symm)
      · exact False.elim (nm₃ hh.symm)
      · rfl
      · exact False.elim (h11zdir.2.2 hh.symm)
      · exact False.elim (h12zdir.2.2 hh.symm)
      · exact False.elim (h21zdir.2.2 hh.symm)
      · exact False.elim (h22zdir.2.2 hh.symm)
      · exact False.elim (h11zdir.1 hh)
      · exact False.elim (h11zdir.2.1 hh)
      · exact False.elim (h11zdir.2.2 hh)
      · rfl
      · exact False.elim (dis_z11_z12 hh)
      · exact False.elim (dis_z11_z21 hh)
      · exact False.elim (dis_z11_z22 hh)
      · exact False.elim (h12zdir.1 hh)
      · exact False.elim (h12zdir.2.1 hh)
      · exact False.elim (h12zdir.2.2 hh)
      · exact False.elim (dis_z11_z12 hh.symm)
      · rfl
      · exact False.elim (dis_z12_z21 hh)
      · exact False.elim (dis_z12_z22 hh)
      · exact False.elim (h21zdir.1 hh)
      · exact False.elim (h21zdir.2.1 hh)
      · exact False.elim (h21zdir.2.2 hh)
      · exact False.elim (dis_z11_z21 hh.symm)
      · exact False.elim (dis_z12_z21 hh.symm)
      · rfl
      · exact False.elim (dis_z21_z22 hh)
      · exact False.elim (h22zdir.1 hh)
      · exact False.elim (h22zdir.2.1 hh)
      · exact False.elim (h22zdir.2.2 hh)
      · exact False.elim (dis_z11_z22 hh.symm)
      · exact False.elim (dis_z12_z22 hh.symm)
      · exact False.elim (dis_z21_z22 hh.symm)
      · rfl
    · cases a <;> cases b <;> simp only [Sum.elim_inl, Sum.elim_inr, pp, ll, Seed.pointNames, Seed.lineNames] at hh
      · exact False.elim (dirs.1 hh.symm)
      · exact False.elim (h11r.1 hh.symm)
      · exact False.elim (h21r.1 hh.symm)
      · exact False.elim (h11c.1 hh.symm)
      · exact False.elim (h12c.1 hh.symm)
      · exact False.elim (h12t.1 hh.symm)
      · exact False.elim (h11t.1 hh.symm)
      · exact False.elim (h22t.1 hh.symm)
      · exact False.elim (dirs.2.1 hh.symm)
      · exact False.elim (h11r.2.1 hh.symm)
      · exact False.elim (h21r.2.1 hh.symm)
      · exact False.elim (h11c.2.1 hh.symm)
      · exact False.elim (h12c.2.1 hh.symm)
      · exact False.elim (h12t.2.1 hh.symm)
      · exact False.elim (h11t.2.1 hh.symm)
      · exact False.elim (h22t.2.1 hh.symm)
      · exact False.elim (dirs.2.2 hh.symm)
      · exact False.elim (h11r.2.2 hh.symm)
      · exact False.elim (h21r.2.2 hh.symm)
      · exact False.elim (h11c.2.2 hh.symm)
      · exact False.elim (h12c.2.2 hh.symm)
      · exact False.elim (h12t.2.2 hh.symm)
      · exact False.elim (h11t.2.2 hh.symm)
      · exact False.elim (h22t.2.2 hh.symm)
      · exact False.elim (h11z (hh.symm ▸ zo_inf))
      · exact False.elim (h11z (hh.symm ▸ zo_r1))
      · exact False.elim (h11z (hh.symm ▸ zo_r2))
      · exact False.elim (h11z (hh.symm ▸ zo_c1))
      · exact False.elim (h11z (hh.symm ▸ zo_c2))
      · exact False.elim (h11z (hh.symm ▸ zo_t0))
      · exact False.elim (h11z (hh.symm ▸ zo_t1))
      · exact False.elim (h11z (hh.symm ▸ zo_t2))
      · exact False.elim (h12z (hh.symm ▸ zo_inf))
      · exact False.elim (h12z (hh.symm ▸ zo_r1))
      · exact False.elim (h12z (hh.symm ▸ zo_r2))
      · exact False.elim (h12z (hh.symm ▸ zo_c1))
      · exact False.elim (h12z (hh.symm ▸ zo_c2))
      · exact False.elim (h12z (hh.symm ▸ zo_t0))
      · exact False.elim (h12z (hh.symm ▸ zo_t1))
      · exact False.elim (h12z (hh.symm ▸ zo_t2))
      · exact False.elim (h21z (hh.symm ▸ zo_inf))
      · exact False.elim (h21z (hh.symm ▸ zo_r1))
      · exact False.elim (h21z (hh.symm ▸ zo_r2))
      · exact False.elim (h21z (hh.symm ▸ zo_c1))
      · exact False.elim (h21z (hh.symm ▸ zo_c2))
      · exact False.elim (h21z (hh.symm ▸ zo_t0))
      · exact False.elim (h21z (hh.symm ▸ zo_t1))
      · exact False.elim (h21z (hh.symm ▸ zo_t2))
      · exact False.elim (h22z (hh.symm ▸ zo_inf))
      · exact False.elim (h22z (hh.symm ▸ zo_r1))
      · exact False.elim (h22z (hh.symm ▸ zo_r2))
      · exact False.elim (h22z (hh.symm ▸ zo_c1))
      · exact False.elim (h22z (hh.symm ▸ zo_c2))
      · exact False.elim (h22z (hh.symm ▸ zo_t0))
      · exact False.elim (h22z (hh.symm ▸ zo_t1))
      · exact False.elim (h22z (hh.symm ▸ zo_t2))
    · cases a <;> cases b <;> simp only [Sum.elim_inl, Sum.elim_inr, pp, ll, Seed.pointNames, Seed.lineNames] at hh
      · exact False.elim (dirs.1 hh)
      · exact False.elim (dirs.2.1 hh)
      · exact False.elim (dirs.2.2 hh)
      · exact False.elim (h11z (hh.symm.symm ▸ zo_inf))
      · exact False.elim (h12z (hh.symm.symm ▸ zo_inf))
      · exact False.elim (h21z (hh.symm.symm ▸ zo_inf))
      · exact False.elim (h22z (hh.symm.symm ▸ zo_inf))
      · exact False.elim (h11r.1 hh)
      · exact False.elim (h11r.2.1 hh)
      · exact False.elim (h11r.2.2 hh)
      · exact False.elim (h11z (hh.symm.symm ▸ zo_r1))
      · exact False.elim (h12z (hh.symm.symm ▸ zo_r1))
      · exact False.elim (h21z (hh.symm.symm ▸ zo_r1))
      · exact False.elim (h22z (hh.symm.symm ▸ zo_r1))
      · exact False.elim (h21r.1 hh)
      · exact False.elim (h21r.2.1 hh)
      · exact False.elim (h21r.2.2 hh)
      · exact False.elim (h11z (hh.symm.symm ▸ zo_r2))
      · exact False.elim (h12z (hh.symm.symm ▸ zo_r2))
      · exact False.elim (h21z (hh.symm.symm ▸ zo_r2))
      · exact False.elim (h22z (hh.symm.symm ▸ zo_r2))
      · exact False.elim (h11c.1 hh)
      · exact False.elim (h11c.2.1 hh)
      · exact False.elim (h11c.2.2 hh)
      · exact False.elim (h11z (hh.symm.symm ▸ zo_c1))
      · exact False.elim (h12z (hh.symm.symm ▸ zo_c1))
      · exact False.elim (h21z (hh.symm.symm ▸ zo_c1))
      · exact False.elim (h22z (hh.symm.symm ▸ zo_c1))
      · exact False.elim (h12c.1 hh)
      · exact False.elim (h12c.2.1 hh)
      · exact False.elim (h12c.2.2 hh)
      · exact False.elim (h11z (hh.symm.symm ▸ zo_c2))
      · exact False.elim (h12z (hh.symm.symm ▸ zo_c2))
      · exact False.elim (h21z (hh.symm.symm ▸ zo_c2))
      · exact False.elim (h22z (hh.symm.symm ▸ zo_c2))
      · exact False.elim (h12t.1 hh)
      · exact False.elim (h12t.2.1 hh)
      · exact False.elim (h12t.2.2 hh)
      · exact False.elim (h11z (hh.symm.symm ▸ zo_t0))
      · exact False.elim (h12z (hh.symm.symm ▸ zo_t0))
      · exact False.elim (h21z (hh.symm.symm ▸ zo_t0))
      · exact False.elim (h22z (hh.symm.symm ▸ zo_t0))
      · exact False.elim (h11t.1 hh)
      · exact False.elim (h11t.2.1 hh)
      · exact False.elim (h11t.2.2 hh)
      · exact False.elim (h11z (hh.symm.symm ▸ zo_t1))
      · exact False.elim (h12z (hh.symm.symm ▸ zo_t1))
      · exact False.elim (h21z (hh.symm.symm ▸ zo_t1))
      · exact False.elim (h22z (hh.symm.symm ▸ zo_t1))
      · exact False.elim (h22t.1 hh)
      · exact False.elim (h22t.2.1 hh)
      · exact False.elim (h22t.2.2 hh)
      · exact False.elim (h11z (hh.symm.symm ▸ zo_t2))
      · exact False.elim (h12z (hh.symm.symm ▸ zo_t2))
      · exact False.elim (h21z (hh.symm.symm ▸ zo_t2))
      · exact False.elim (h22z (hh.symm.symm ▸ zo_t2))
    · cases a <;> cases b <;> simp only [Sum.elim_inl, Sum.elim_inr, pp, ll, Seed.pointNames, Seed.lineNames] at hh
      · rfl
      · exact False.elim (ex_r1 hh.symm)
      · exact False.elim (ex_r2 hh.symm)
      · exact False.elim (ex_c1 hh.symm)
      · exact False.elim (ex_c2 hh.symm)
      · exact False.elim (ex_t0 hh.symm)
      · exact False.elim (ex_t1 hh.symm)
      · exact False.elim (ex_t2 hh.symm)
      · exact False.elim (ex_r1 hh)
      · rfl
      · exact False.elim (hR hh)
      · exact False.elim (ex_c1_r1 hh.symm)
      · exact False.elim (ex_c2_r1 hh.symm)
      · exact False.elim (ex_r1_t0 hh)
      · exact False.elim (ex_r1_t1 hh)
      · exact False.elim (ex_r1_t2 hh)
      · exact False.elim (ex_r2 hh)
      · exact False.elim (hR hh.symm)
      · rfl
      · exact False.elim (ex_c1_r2 hh.symm)
      · exact False.elim (ex_c2_r2 hh.symm)
      · exact False.elim (ex_r2_t0 hh)
      · exact False.elim (ex_r2_t1 hh)
      · exact False.elim (ex_r2_t2 hh)
      · exact False.elim (ex_c1 hh)
      · exact False.elim (ex_c1_r1 hh)
      · exact False.elim (ex_c1_r2 hh)
      · rfl
      · exact False.elim (hC hh)
      · exact False.elim (ex_c1_t0 hh)
      · exact False.elim (ex_c1_t1 hh)
      · exact False.elim (ex_c1_t2 hh)
      · exact False.elim (ex_c2 hh)
      · exact False.elim (ex_c2_r1 hh)
      · exact False.elim (ex_c2_r2 hh)
      · exact False.elim (hC hh.symm)
      · rfl
      · exact False.elim (ex_c2_t0 hh)
      · exact False.elim (ex_c2_t1 hh)
      · exact False.elim (ex_c2_t2 hh)
      · exact False.elim (ex_t0 hh)
      · exact False.elim (ex_r1_t0 hh.symm)
      · exact False.elim (ex_r2_t0 hh.symm)
      · exact False.elim (ex_c1_t0 hh.symm)
      · exact False.elim (ex_c2_t0 hh.symm)
      · rfl
      · exact False.elim (swap11 hh)
      · exact False.elim (swAp22 hh)
      · exact False.elim (ex_t1 hh)
      · exact False.elim (ex_r1_t1 hh.symm)
      · exact False.elim (ex_r2_t1 hh.symm)
      · exact False.elim (ex_c1_t1 hh.symm)
      · exact False.elim (ex_c2_t1 hh.symm)
      · exact False.elim (swap11 hh.symm)
      · rfl
      · exact False.elim (hT hh)
      · exact False.elim (ex_t2 hh)
      · exact False.elim (ex_r1_t2 hh.symm)
      · exact False.elim (ex_r2_t2 hh.symm)
      · exact False.elim (ex_c1_t2 hh.symm)
      · exact False.elim (ex_c2_t2 hh.symm)
      · exact False.elim (swAp22 hh.symm)
      · exact False.elim (hT hh.symm)
      · rfl
  · have iv := s.Iv; have ih := s.Ih; have idd := s.Id
    have e11 := h11.1; have e12 := h12.1; have e21 := h21.1; have e22 := h22.1
    have e11_r1 := e11.vz.1; have e11_r2 := e11.vz.2.1
    have e11_c1 := e11.hz.1; have e11_c2 := e11.hz.2.1
    have e11_t1 := e11.dz.1; have e11_t2 := e11.dz.2.1
    have e12_r1 := e12.vz.1; have e12_r2 := e12.vz.2.1
    have e12_c1 := e12.hz.1; have e12_c2 := e12.hz.2.1
    have e12_t1 := e12.dz.1; have e12_t2 := e12.dz.2.1
    have e21_r1 := e21.vz.1; have e21_r2 := e21.vz.2.1
    have e21_c1 := e21.hz.1; have e21_c2 := e21.hz.2.1
    have e21_t1 := e21.dz.1; have e21_t2 := e21.dz.2.1
    have e22_r1 := e22.vz.1; have e22_r2 := e22.vz.2.1
    have e22_c1 := e22.hz.1; have e22_c2 := e22.hz.2.1
    have e22_t1 := e22.dz.1; have e22_t2 := e22.dz.2.1
    intro i j hij; cases i <;> cases j <;> simp [Inc] at hij <;> simp [pp,ll,Seed.pointNames,Seed.lineNames] <;> assumption

end Erdos713.BoolNet
