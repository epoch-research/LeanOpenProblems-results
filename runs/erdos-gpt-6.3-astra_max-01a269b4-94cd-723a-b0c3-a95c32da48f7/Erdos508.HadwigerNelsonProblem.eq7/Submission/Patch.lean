import Submission.Flags
import Submission.Mesh
import Submission.Clip

/-! # Junction data of a fine sample

When distances in a small interval are forbidden, one need not construct
connected components: two sites of the same color belong to the same region
if they see the same sites of that color within unit distance.
-/

namespace Erdos508.Parity
open Finset

variable {δ R : ℝ} {T : Type} [Fintype T]

structure Patch (δ R : ℝ) (T : Type) [Fintype T] extends Mesh δ R T where
  f : ℂ → Color
  small : δ ≤ 1 / 100
  large : 100 ≤ R
  wide : 100 ≤ R * δ
  posδ : 0 < δ
  gap : ∀ x y, ‖x‖ ≤ 80 → f x = f y → dist x y < 1 - 10 * δ ∨ 1 + 10 * δ < dist x y

noncomputable def line (i j x y : Color) : F := bit (Diagram.hit i j x y)

lemma line_symm (i j x y : Color) : line i j x y = line i j y x :=
  congrArg bit (propext (by grind only [Diagram.hit]))

lemma line_diag {i j : Color} (h : i ≠ j) (x : Color) : line i j x x = 0 :=
  bit_neg (by grind only [Diagram.hit])

lemma line_triangle {i j : Color} (h : i ≠ j) (x y z : Color) :
    line i j x y + line i j y z + line i j z x =
      bit (Three x y z ∧ i ∈ ({x,y,z} : Finset Color) ∧ j ∈ ({x,y,z} : Finset Color)) := by
  rw [mem3,mem3]
  by_cases d : Three x y z
  · unfold line
    rw [← bit_or (by grind only [Three,Diagram.hit]), ← bit_or (by grind only [Three,Diagram.hit])]
    exact congrArg bit (propext (by grind only [Three,Diagram.hit]))
  · rw [bit_neg (by tauto)]
    rcases (show x = y ∨ y = z ∨ z = x by grind only [Three]) with rfl|rfl|rfl
    · rw [line_diag h,zero_add,line_symm i j z,F.add_eq_zero]
    · rw [line_diag h,add_zero,line_symm i j y,F.add_eq_zero]
    · rw [line_diag h,add_zero,line_symm i j y,F.add_eq_zero]

lemma six_cover {i j k : Color} (h : Three i j k) {q : Color} (hi : q ≠ i) (hj : q ≠ j)
    (hk : q ≠ k) {u v w : Color} (g : Three u v w)
    (du : u ∉ ({i,j,k} : Finset Color)) (dv : v ∉ ({i,j,k} : Finset Color))
    (dw : w ∉ ({i,j,k} : Finset Color)) : q ∈ ({u,v,w} : Finset Color) := by
  rw [mem3] at *
  have s : Six i j k u v w := by grind only [Three,Six]
  have := s.cases q
  grind

lemma Face.find {t : Face} {f : ℂ → Color} {x : Color} (d : t.Fine δ) (h : x ∈ t.pal f) :
    ∃ y, f y = x ∧ dist t.a y ≤ δ := by
  unfold pal at h
  rcases (mem3 _ _ _ _).mp h with e|e|e
  · exact ⟨_,e.symm,by rw [dist_self]; exact (dist_nonneg.trans d.1)⟩
  · exact ⟨_,e.symm,d.1⟩
  · exact ⟨_,e.symm,by rw [dist_comm]; exact d.2.2⟩

namespace Patch

variable (P : Patch δ R T) {s t : T} {p p' q q' : ℂ} {i j : Color}

abbrev tri3 (t : T) : Prop := ((P.tri t).pal P.f).card = 3

abbrev inner (s : T) := ‖(P.tri s).a‖ ≤ 60

abbrev J := {t : T // P.inner t ∧ P.tri3 t}

abbrev pt (t : P.J) := (P.tri t.val).a

abbrev pal (t : P.J) := (P.tri t.val).pal P.f

def reg (p : ℂ) (i : Color) : Set ℂ := {x | P.f x = i ∧ dist p x ≤ 1}

lemma pt_bound (t : P.J) : ‖P.pt t‖ ≤ 60 := t.property.1

lemma offset (x y : ℂ) : ‖y‖ ≤ ‖x‖ + dist x y := by
  rw [dist_comm,dist_eq_norm]; exact norm_le_insert' _ _

lemma site {t : P.J} (d : dist (P.pt t) q ≤ 1) : ‖q‖ ≤ 80 := by
  linarith [P.pt_bound t, offset (P.pt t) q]

lemma site' {t : P.J} (d : dist (P.pt t) q ≤ δ) : ‖q‖ ≤ 80 :=
  P.site (le_trans d (by linarith [P.small]))

lemma apart (a : ‖p‖ ≤ 80) (d : dist p q ≤ 1 + 10*δ) (d' : 1 - 10*δ ≤ dist p q) : P.f p ≠ P.f q := by
  intro e
  rcases P.gap _ _ a e with h | h <;> linarith

lemma compare (a' : ‖p'‖ ≤ 80) (e : P.f p' = P.f q') (hp : dist p p' ≤ 3*δ) (hq : dist q q' ≤ 3*δ) :
    dist p q ≤ 1 ↔ dist p' q' ≤ 1 := by
  have := P.posδ
  have a := dist_triangle4_right p' q' p q
  rw [dist_comm p' p,dist_comm q' q] at a
  have b := dist_triangle4_right p q p' q'
  rcases P.gap _ _ a' e with h | h <;> constructor <;> intro <;> linarith

lemma reg_same (a : ‖q‖ ≤ 80) (hp : dist p q ≤ 3*δ) (hq : P.f q = i) : P.reg p i = P.reg q i := by
  ext x
  change (_ ∧ _) ↔ (_ ∧ _)
  refine and_congr_right fun hx => P.compare a (hq.trans hx.symm) hp ?_
  rw [dist_self]; linarith [P.posδ]

lemma reg_bound (hq : P.f q = i) (e : P.reg p i = P.reg q i) : dist p q ≤ 1 := by
  have h : q ∈ P.reg q i := ⟨hq,by simp⟩
  rw [← e] at h
  exact h.2

lemma pal_find {t : P.J} (hi : i ∈ P.pal t) : ∃ y, P.f y = i ∧ dist (P.pt t) y ≤ δ :=
  Face.find (P.fine t.val) hi

lemma compare_pt {t u : P.J} (ht : i ∈ P.pal t) (_hu : i ∈ P.pal u)
    (hq : P.f q = i) (dq : dist (P.pt u) q ≤ δ) :
    dist (P.pt t) (P.pt u) ≤ 1 ↔ q ∈ P.reg (P.pt t) i := by
  obtain ⟨r,hr,dr⟩ := P.pal_find ht
  have hs := P.posδ
  change _ ↔ P.f q = i ∧ _
  rw [and_iff_right hq, P.compare (P.site' dr) (hr.trans hq.symm) (by linarith : dist (P.pt t) r ≤ 3*δ)
    (by linarith : dist (P.pt u) q ≤ 3*δ)]
  exact (P.compare (P.site' dr) (hr.trans hq.symm) (by linarith)
    (by rw [dist_self]; linarith : dist q q ≤ 3*δ)).symm

noncomputable def data : Diagram P.J (Set ℂ) where
  pal := P.pal
  card t := t.property.2
  cell t := P.reg (P.pt t)
  near t u := dist (P.pt t) (P.pt u) ≤ 1
  refl t := by simp
  symm h := by rwa [dist_comm]
  compat := by
    intro t u v i ht hu hv he
    obtain ⟨q,hq,dq⟩ := P.pal_find hv
    rw [P.compare_pt ht hv hq dq,P.compare_pt hu hv hq dq,he]

lemma clash {t : P.J} {u v w : ℂ} (hp : dist (P.pt t) p ≤ 2)
    (hu : dist p u ≤ 2*δ) (hv : dist p v ≤ 2*δ) (hw : dist p w ≤ 2*δ)
    (h3 : Three (P.f u) (P.f v) (P.f w)) :
    ¬Disjoint (P.pal t) {P.f u,P.f v,P.f w} := by
  obtain ⟨z,hz,hz'⟩ := unit_inter hp
  have ha : P.f z ∉ P.pal t := by
    intro h
    obtain ⟨a,ha,da⟩ := P.pal_find h
    apply P.apart (P.site' da) _ _ ha
    · linarith [P.posδ,dist_triangle_left a z (P.pt t)]
    · linarith [P.posδ,dist_triangle (P.pt t) a z]
  have g (x : ℂ) (d : dist p x ≤ 2*δ) : P.f z ≠ P.f x := by
    apply P.apart (P.site hz.le)
    · linarith [P.posδ,dist_triangle_left z x p]
    · linarith [P.posδ,dist_triangle_right p z x]
  intro hd
  have H : Three (P.f (P.tri t.val).a) (P.f (P.tri t.val).b) (P.f (P.tri t.val).c) :=
    three_of_card t.property.2
  change P.f z ∉ ({_,_,_} : Finset Color) at ha
  exact ha (six_cover h3 (g u hu) (g v hv) (g w hw) H
    (disjoint_left.mp hd (by simp [pal,Face.pal]))
    (disjoint_left.mp hd (by simp [pal,Face.pal]))
    (disjoint_left.mp hd (by simp [pal,Face.pal])))

lemma noclash {t u v : P.J} (h : P.data.near t u) (g : P.data.near t v) :
    ¬Disjoint (P.data.pal u) (P.data.pal v) := by
  change dist (P.pt t) (P.pt u) ≤ 1 at h
  change dist (P.pt t) (P.pt v) ≤ 1 at g
  have d : dist (P.pt u) (P.pt v) ≤ 2 := by linarith [dist_triangle_left (P.pt u) (P.pt v) (P.pt t)]
  have e := P.fine v.val
  have d' : dist (P.pt v) (P.tri v.val).c ≤ δ := by rw [dist_comm]; exact e.2.2
  have hs := P.posδ
  exact P.clash d (by rw [dist_self]; linarith) (by linarith [e.1]) (by linarith)
    (three_of_card v.property.2)

end Patch
end Erdos508.Parity
