import Submission.Sector

/-! # Bounded representatives for the flags of a mesh

Use the same point to represent an entire group of vertices, edges or
faces, and an arbitrary nearby fallback where no junction is incident.
-/

namespace Erdos508.Parity
open Finset Sector
noncomputable section

variable {δ R : ℝ} {T : Type} [Fintype T]

open Classical in
def pick (r : Set ℂ) := if h : r.Nonempty then h.choose else 0

lemma pick_mem {r : Set ℂ} (h : r.Nonempty) : pick r ∈ r := by
  rw [pick,dif_pos h]
  exact h.choose_spec

namespace Patch
variable (P : Patch δ R T) {x y z : ℂ} {i j k : Color} {t : P.J}

def choose (r : Set P.J) : ℂ := pick (P.pt '' r)

lemma choose_mem {r : Set P.J} (h : t ∈ r) : ∃ u ∈ r, P.pt u = P.choose r :=
  pick_mem (r := P.pt '' r) ⟨_,t,h,rfl⟩

lemma choose_dist {r : Set P.J} (h : t ∈ r) (e : ∀ u ∈ r, P.data.near t u) :
    dist (P.pt t) (P.choose r) ≤ 1 := by
  obtain ⟨u,hu,he⟩ := P.choose_mem h
  rw [← he]
  exact e u hu

def atCell (i : Color) (r : Set ℂ) (t : P.J) : Prop := i ∈ P.data.pal t ∧ P.data.cell t i = r

open Classical in
def corner (i : Color) (r : Set ℂ) := if h : ∃ t, P.atCell i r t then
  P.choose (P.data.signature h.choose i) else pick r

def vertex (x : ℂ) := P.corner (P.f x) (P.reg x (P.f x))

lemma corner_eq {r : Set ℂ} (h : P.atCell i r t) :
    P.corner i r = P.choose (P.data.signature t i) := by
  have e : ∃ t, P.atCell i r t := ⟨_,h⟩
  rw [corner,dif_pos e,P.data.sig_cell e.choose_spec.1 h.1 (e.choose_spec.2.trans h.2.symm)]

lemma vertex_eq (dx : dist (P.pt t) x ≤ δ) (hx : P.f x ∈ P.data.pal t) :
    P.vertex x = P.choose (P.data.signature t (P.f x)) :=
  P.corner_eq ⟨hx,P.reg_same (P.site' dx) (by linarith [P.posδ]) rfl⟩

lemma vertex_dist (x : ℂ) : dist x (P.vertex x) ≤ 4 := by
  unfold vertex
  by_cases h : ∃ t, P.atCell (P.f x) (P.reg x (P.f x)) t
  · obtain ⟨u,hu⟩ := h
    rw [P.corner_eq hu]
    have d₁ := P.reg_bound rfl hu.2
    have d₂ := P.choose_dist (t := u) (r := P.data.signature u (P.f x))
      ⟨hu.1,P.data.refl _,rfl⟩ (fun _ e => e.2.1)
    linarith [dist_triangle_left x (P.choose (P.data.signature u (P.f x))) (P.pt u)]
  · rw [corner,dif_neg h]
    have e : (P.reg x (P.f x)).Nonempty := ⟨x,rfl,by simp⟩
    exact le_trans (pick_mem e).2 (by norm_num)

lemma vertex_rep (cl : ‖y‖ ≤ 80) (d : dist x y ≤ δ) (e : P.f x = P.f y) : P.vertex x = P.vertex y := by
  rw [vertex,vertex,e,P.reg_same cl (by linarith [P.posδ] : dist x y ≤ 3*δ) rfl]

/-- Test an entire vertex region against an occurrence. -/
def seen (x : ℂ) (u : P.J) := P.f x ∈ P.data.pal u ∧
  ∃ y, y ∈ P.reg x (P.f x) ∧ dist (P.pt u) y ≤ δ

lemma seen_eq {u : P.J} (dx : dist (P.pt t) x ≤ δ) :
    P.seen x u ↔ P.f x ∈ P.data.pal u ∧ P.data.near t u := by
  have h := P.posδ
  refine and_congr_right fun hx => ?_
  constructor
  · rintro ⟨y,⟨e,d⟩,dy⟩
    exact (P.compare (P.site' dx) e.symm (by linarith : dist (P.pt t) x ≤ 3*δ)
      (by linarith : dist (P.pt u) y ≤ 3*δ)).mpr d
  · intro hn
    obtain ⟨y,e,dy⟩ := P.pal_find hx
    exact ⟨y,⟨e,(P.compare (P.site' dx) e.symm (by linarith : dist (P.pt t) x ≤ 3*δ)
      (by linarith : dist (P.pt u) y ≤ 3*δ)).mp hn⟩,dy⟩

def shared (x y : ℂ) : Set P.J := {u | P.seen x u ∧ P.seen y u}

open Classical in
def edge (x y : ℂ) : ℂ := if (P.shared x y).Nonempty then P.choose (P.shared x y)
  else pick (P.reg x (P.f x) ∪ P.reg y (P.f y))

lemma edge_symm (x y : ℂ) : P.edge x y = P.edge y x := by
  have e : P.shared x y = P.shared y x := Set.ext fun _ => and_comm
  rw [edge,edge,e,Set.union_comm]

lemma edge_rep (cl : ‖y‖ ≤ 80) (d : dist x y ≤ δ) (e : P.f x = P.f y) (z : ℂ) : P.edge x z = P.edge y z := by
  have g := P.reg_same cl (by linarith [P.posδ] : dist x y ≤ 3*δ) rfl
  have eq : P.shared x z = P.shared y z := by
    unfold shared seen
    rw [e,g]
  rw [edge,edge,eq,e,g]

lemma edge_eq (dx : dist (P.pt t) x ≤ δ) (dy : dist (P.pt t) y ≤ δ)
    (hx : P.f x ∈ P.data.pal t) (hy : P.f y ∈ P.data.pal t) :
    P.edge x y = P.choose (P.data.profile t (P.f x) (P.f y)) := by
  have e : P.shared x y = P.data.profile t (P.f x) (P.f y) := by
    ext u
    change (P.seen x u ∧ P.seen y u) ↔ (_ ∧ _ ∧ _)
    rw [P.seen_eq dx,P.seen_eq dy]
    tauto
  rw [edge,e,if_pos (show (P.data.profile t (P.f x) (P.f y)).Nonempty from
    ⟨t,hx,hy,P.data.refl _⟩)]

lemma edge_dist (x y : ℂ) (d : dist x y ≤ δ) : dist x (P.edge x y) ≤ 4 := by
  rw [edge]
  split_ifs with h
  · obtain ⟨u,⟨⟨_,z,hz,dz⟩,_⟩,e⟩ := P.choose_mem h.choose_spec
    rw [← e]
    linarith [hz.2, dist_triangle_right x (P.pt u) z,P.small]
  · have a : (P.reg x (P.f x) ∪ P.reg y (P.f y)).Nonempty := ⟨x,Or.inl ⟨rfl,by simp⟩⟩
    let z := pick (P.reg x (P.f x) ∪ P.reg y (P.f y))
    rcases pick_mem a with b|b
    · exact le_trans b.2 (by norm_num)
    · linarith [b.2,dist_triangle x y z,P.small]

def form := broken P.vertex P.edge

lemma form_symm (x y : ℂ) : P.form x y = P.form y x :=
  broken_symm _ _ P.edge_symm x y

lemma form_same (cl : ‖y‖ ≤ 80) (d : dist x y ≤ δ) (e : P.f x = P.f y) : P.form x y = 0 ∧
    ∀ z, P.form x z = P.form y z := by
  unfold form broken
  rw [P.vertex_rep cl d e,Sector.symm (P.vertex y) (P.edge x y),F.add_eq_zero]
  refine ⟨rfl,fun z => ?_⟩
  rw [P.edge_rep cl d e]

lemma far_form {p x y : ℂ} (h : 60 < ‖p‖) (hx : dist p x ≤ δ) (hy : dist p y ≤ δ)
    (d : dist x y ≤ δ) : P.form x y = cut (P.vertex x) (P.vertex y) := by
  have e : flag (P.vertex x) (P.edge x y) (P.vertex y) = 0 := by
    by_contra hn
    apply (not_le.mpr (show 25 < ‖p‖ by linarith))
    apply Sector.small _ _ _ hn
    · linarith [P.vertex_dist x,dist_triangle p x (P.vertex x),P.small]
    · linarith [P.edge_dist x y d,dist_triangle p x (P.edge x y),P.small]
    · linarith [P.vertex_dist y,dist_triangle p y (P.vertex y),P.small]
  rw [flag,Sector.symm (P.vertex y)] at e
  change P.form x y + _ = 0 at e
  rw [← add_zero (P.form ..),← F.add_eq_zero (cut (P.vertex x) (P.vertex y)),← add_assoc,e,zero_add]

lemma zero_form (s : T) (hs : ¬ (P.inner s ∧ P.tri3 s)) : (P.tri s).bd P.form = 0 := by
  have d := P.fine s
  let a := (P.tri s).a
  let b := (P.tri s).b
  let c := (P.tri s).c
  have dab : dist a b ≤ δ := d.1
  have dac : dist a c ≤ δ := by rw [dist_comm]; exact d.2.2
  have daa : dist a a ≤ δ := by rw [dist_self]; exact P.posδ.le
  by_cases u : ‖a‖ ≤ 60
  case neg =>
    have h := lt_of_not_ge u
    unfold Face.bd
    rw [P.far_form h daa dab d.1,P.far_form h dab dac d.2.1,P.far_form h dac daa d.2.2]
    by_contra hn
    apply (not_le.mpr (show 25 < ‖a‖ by linarith))
    apply Sector.small _ _ _ hn
    · linarith [P.vertex_dist a]
    · linarith [P.vertex_dist b,dist_triangle a b (P.vertex b),P.small]
    · linarith [P.vertex_dist c,dist_triangle a c (P.vertex c),P.small]
  have hn : ¬Three (P.f a) (P.f b) (P.f c) := fun h => hs ⟨u,h.card⟩
  change P.form a b + P.form b c + P.form c a = 0
  rcases (show P.f a = P.f b ∨ P.f b = P.f c ∨ P.f c = P.f a by grind only [Three]) with h|h|h
  · obtain ⟨z,k⟩ := P.form_same (by linarith [offset a b,P.small] : ‖b‖ ≤ 80) d.1 h
    rw [z,zero_add,P.form_symm c a,k,F.add_eq_zero]
  · obtain ⟨z,k⟩ := P.form_same (by linarith [offset a c,P.small] : ‖c‖ ≤ 80) d.2.1 h
    rw [z,add_zero,P.form_symm a b,k,F.add_eq_zero]
  · obtain ⟨z,k⟩ := P.form_same (by linarith : ‖a‖ ≤ 80) d.2.2 h
    rw [z,add_zero,P.form_symm b c,k,F.add_eq_zero]

lemma odd_form : ∑ t : P.J, (P.tri t.val).bd P.form = 1 := by
  rw [← P.sum_junc P.form P.zero_form]
  exact P.odd_boundary _ _ P.edge_symm P.vertex_dist P.edge_dist

end Patch
end
end Erdos508.Parity
