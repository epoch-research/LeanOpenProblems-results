import Submission.Scratch.OccurrenceNames12
import Submission.OrdinaryRosterAPI29
/-! # A single faithful finite stencil for a named sample, tested against f558
Extra, otherwise untested line names bring along their anchor occurrences in the replay.
Nothing here imposes a cap or coefficient injectivity on the limiting picture. -/
noncomputable section
open Set Function
open scoped NNReal
namespace Erdos101.OccurrenceGrid
variable {M : ℝ≥0}

/-- Includes arbitrary extra target or seed names, not only the names in the designated rows.
The two injections land in the original finite rosters, before any affine rechart. -/
theorem named_replay {N : Type*} {h : ℝ} (hh : h ≠ 0) {d : N → Stencil M} {X : Book M}
    (H : X ∈ hull h d) (S : Finset Occ) (E : Finset Cell)
    (hS : ∀ a ∈ S, rep X a) (hE : ∀ c ∈ E, live X c) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : N) (v : Plane) (ls : S ↪ Fin (d n).n) (es : E ↪ Fin (d n).m),
      (∀ a, dist (rootLine v ((d n).line (ls a))) (coeff h X a) < ε) ∧
      (∀ c, dist ((d n).point (es c)-v) (pos h X c) < ε) ∧
      ∀ c k a, (d n).edge (es c) k = ls a ↔ parent X (c,k) = a := by
  classical
  let A := E ∪ S.image Prod.fst
  have ha : ∀ c ∈ A, live X c := by
    intro c hc; rcases Finset.mem_union.mp hc with hc|hc
    · exact hE c hc
    · obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hc; exact (hS a ha).1
  let fromE (c : E) : A := ⟨c,Finset.mem_union_left _ c.prop⟩
  let fromS (a : S) : A := ⟨a.val.1,Finset.mem_union_right _ (Finset.mem_image_of_mem _ a.prop)⟩
  obtain ⟨n,z,ev,hp,hl,hn⟩ := replay hh H A ha hε
  let ls (a : S) := (d n).edge (ev (fromS a)) a.val.2
  have hinj : Injective ls := by
    intro a b he; apply Subtype.ext
    exact eq_of_rep_of_same (equivalence_hull H) (hS _ a.prop) (hS _ b.prop)
      ((hn (fromS a) a.val.2 (fromS b) b.val.2).mp he)
  let fs : E ↪ A := ⟨fromE, fun _ _ he => Subtype.ext (congrArg (fun c : A => (c:Cell)) he)⟩
  refine ⟨n,origin h z,⟨ls,hinj⟩,fs.trans ev,fun a => hl (fromS a) _,fun c => (hp (fromE c)).2,?_⟩
  intro c k a
  have Hs := hS _ a.prop
  exact (hn (fromE c) k (fromS a) a.val.2).trans
    ((parent_eq_parent_iff (equivalence_hull H) (a := (c,k)) (b := a) (hE _ c.prop) Hs.1).symm.trans (by rw [Hs.2]))

open Erdos101.Ordinary29 (Sample DualCap OnLine)
def sample (h : ℝ) {X : Book M} (he : Equivalence (same X)) : Sample {a // rep X a} {c // live X c} where
  coeff a := coeff h X a
  pos c := pos h X c
  edge c k := ⟨parent X (c,k), rep_parent he (a := (c,k)) c.prop⟩

/-- The f558 covector cap is preserved under all re-rootings, including parallel lines. -/
theorem dualCap_root {I : Type*} {S : Finset I} {l : I → Plane} (hc : DualCap S l) (v : Plane) :
    DualCap S (rootLine v ∘ l) := by
  classical
  intro a b t hab
  have hnb : a+b*v.1 ≠ 0 ∨ b ≠ 0 := by by_cases hb : b = 0 <;> simp_all
  refine (Finset.card_le_card ?_).trans (hc (a+b*v.1) b (t+b*v.2) hnb)
  intro i hi; obtain ⟨hi,H⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨hi,by dsimp [rootLine] at H; linarith only [H]⟩

/-- Literal `Ordinary29.Sample.CapLift`, before or after discarding geometric duplicates.
A scalar lower bound on event separation is used upstream to keep all rows; point injectivity
of the finite drawings alone suffices for the faithful finite event witness here. -/
theorem capLift {N : Type*} {h : ℝ} (hh : h ≠ 0) {d : N → Stencil M} {X : Book M}
    (H : X ∈ hull h d) (hi : ∀ n, Injective (d n).line) (hp : ∀ n, Injective (d n).point)
    (hc : ∀ n, DualCap Finset.univ (d n).line) : (sample h (equivalence_hull H)).CapLift := by
  classical
  intro S F hcl ε hε
  let S' := S.image Subtype.val
  let E' := F.image Subtype.val
  have hS : ∀ a ∈ S', rep X a := by rintro _ hi; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hi; exact i.prop
  have hE : ∀ a ∈ E', live X a := by rintro _ hi; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hi; exact i.prop
  obtain ⟨n,v,ls,es,hl,he,hs⟩ := named_replay hh H S' E' hS hE hε
  let src (i : S) : Fin (d n).n := ls ⟨i.val.val,Finset.mem_image_of_mem _ i.prop⟩
  let ep (j : F) : Fin (d n).m := es ⟨j.val.val,Finset.mem_image_of_mem _ j.prop⟩
  have si : Injective src := fun _ _ hh => Subtype.ext (Subtype.ext (congrArg (fun a : S' => (a:Occ)) (ls.injective hh)))
  have ei : Injective ep := fun _ _ hh => Subtype.ext (Subtype.ext (congrArg (fun a : E' => (a:Cell)) (es.injective hh)))
  let Z (i : {a // rep X a}) := if H : i ∈ S then rootLine v ((d n).line (src ⟨i,H⟩)) else 0
  let W (j : {c // live X c}) := if H : j ∈ F then (d n).point (ep ⟨j,H⟩) - v else 0
  refine ⟨Z,W,?_,?_,?_,?_,?_,?_⟩
  · intro i hi; simp only [Z,dif_pos hi]; exact hl ⟨_,Finset.mem_image_of_mem _ hi⟩
  · intro j hj; simp only [W,dif_pos hj]; exact he ⟨_,Finset.mem_image_of_mem _ hj⟩
  · intro i hi j hj H; change i ∈ S at hi; change j ∈ S at hj; simp only [Z,dif_pos hi,dif_pos hj] at H
    exact congrArg Subtype.val (si ((‹∀ n, Injective (d n).line› n) ((rootLine_injective _) H)))
  · intro i hi j hj H; change i ∈ F at hi; change j ∈ F at hj; simp only [W,dif_pos hi,dif_pos hj] at H
    exact congrArg Subtype.val (ei (hp _ (sub_left_inj.mp H)))
  · intro j hj k; let i := (sample h (equivalence_hull H)).edge j k
    have hi : i ∈ S := hcl _ hj _
    have hij : (d n).edge (ep ⟨j,hj⟩) k = src ⟨i,hi⟩ :=
      (hs ⟨_,Finset.mem_image_of_mem _ hj⟩ k ⟨_,Finset.mem_image_of_mem _ hi⟩).mpr rfl
    change OnLine (Z i) (W j)
    simp only [Z,W,dif_pos hi,dif_pos hj,← hij]
    change _ * ((d n).point _ - v).1 + _ = ((d n).point _ - v).2
    dsimp [rootLine]; linarith only [(d n).incident (ep ⟨j,hj⟩) k]
  · intro a b t hab
    let T := S.filter (fun i => a*(Z i).1 + b*(Z i).2 = t)
    let U := Finset.univ.filter (fun j : Fin (d n).n => a*(rootLine v ((d n).line j)).1 + b*(rootLine v ((d n).line j)).2 = t)
    have aux (i : T) : i.val ∈ S := (Finset.mem_filter.mp i.prop).1
    let f (i : T) : U := ⟨src ⟨i.val,aux i⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      simpa only [Z,dif_pos (aux i)] using (Finset.mem_filter.mp i.prop).2⟩⟩
    have hinj : Injective f := fun i j H => Subtype.ext (congrArg (fun a : S => a.val) (si (congrArg (fun j : U => j.val) H)))
    have hTU : T.card ≤ U.card := by simpa only [Fintype.card_coe] using Fintype.card_le_of_injective _ hinj
    exact hTU.trans (dualCap_root (hc n) v a b t hab)

end Erdos101.OccurrenceGrid
