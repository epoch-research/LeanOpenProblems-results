import Submission.QuadMixedPackets

/-! A packet-independent branch on the shifted family. Each terminal envelope
has a separate, universal packet comparison for that upper mask. -/
namespace Erdos1020.Blocks.Mixed
open Finset Shift

def cap (d : Book) : List ℕ → ℕ
  | [] => d.top
  | e :: es => (d.row e).keep &&& cap d es

structure Box where
  w : ℕ
  exclude : List ℕ
  deriving Inhabited

/-- The remaining problem in a box involves only the *numerical upper mask*,
not a matching search or a quantifier over possible shifted ideals. -/
def BoxOK (d : Book) (b : Box) : Prop := ∀ a e f : ℕ, a < d.n → e < d.n → f < d.n →
  legal d 3 [b.w,a,e,f] → has (cap d b.exclude) a → has (cap d b.exclude) e → has (cap d b.exclude) f →
  let p := layers3 d a e f
  score d 3 (cap d b.exclude) p.2.1 p.2.2

lemma box_bound {d : Book} (g : Good d) {L C B : Family d.m} {W : Finset (Fin d.m)} {b : Box}
    (hl : Layers 4 3 L C) (hp : Packets 4 3 L C B W) (hw : b.w < d.n) (lw : linkAt d b.w)
    (eq : cell d b.w = W) (up : Upper d L C (cap d b.exclude)) (ok : BoxOK d b) : Target 3 L C B := by
  obtain ⟨x,y,z,hxy,hxz,hyz,hB⟩ := card_eq_three.mp hp.size
  have get (c : Finset (Fin d.m)) (h : c ∈ B) := cell_surj g (Or.inr (hl.coreSize c (hp.old h)))
  have hx : x ∈ B := by simp [hB]
  have hy : y ∈ B := by simp [hB]
  have hz : z ∈ B := by simp [hB]
  obtain ⟨a,ha,rfl⟩ := get x hx; obtain ⟨e,he,rfl⟩ := get y hy; obtain ⟨f,hf,rfl⟩ := get z hz
  have cs := @cells_disjoint d g
  have hwa := (cs hw).mp (eq ▸ hp.avoid _ hx); have hwe := (cs hw).mp (eq ▸ hp.avoid _ hy)
  have hwf := (cs hw).mp (eq ▸ hp.avoid _ hz)
  have hae := (cs ha).mp (hp.apart hx hy hxy); have haf := (cs ha).mp (hp.apart hx hz hxz)
  have hef := (cs he).mp (hp.apart hy hz hyz)
  have leg : legal d 3 [b.w,a,e,f] := by
    simp [legal,hw,lw,ha,he,hf,core_of_block g hl hp ha hx,core_of_block g hl hp he hy,
      core_of_block g hl hp hf hz,hwa,hwe,hwf,hae,haf,hef]
  have hh := ok _ _ _ ha he hf leg (up _ ha (select_upper g hl hp ha hx))
    (up _ he (select_upper g hl hp he hy)) (up _ hf (select_upper g hl hp hf hz))
  have sp := @widths_correct d g B a e f ha he hf (by simp [hxy,hxz,hyz]) hB
  exact score_sound g hl up (fun i hi => (sp hi).2.2) (fun i hi => (sp hi).2.1) hh

inductive Cmd where
  | dead
  | leaf (b : ℕ)
  | cut (q next : ℕ)
  | split (i no yes : ℕ)
  deriving Inhabited

def forest (d : Book) (nb nq : ℕ) (boxes : ℕ → Box) (qs : ℕ → List ℕ) (pg : ℕ → Cmd) (w : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0,_,_,_ => false
  | k+1,R,I,node => match pg node with
    | .dead => !sub R I
    | .leaf b => b < nb && (boxes b).w == w && sub I (cap d (boxes b).exclude)
    | .cut q next => q < nq && forest d nb nq boxes qs pg w k R (I &&& envelope d R (qs q)) next
    | .split i no yes => i < d.n && forest d nb nq boxes qs pg w k R (I &&& (d.row i).keep) no &&
        forest d nb nq boxes qs pg w k (R ||| mark i) I yes

lemma forest_sound {d : Book} (g : Good d) {L C B : Family d.m} {W : Finset (Fin d.m)} {nb nq : ℕ}
    (hl : Layers 4 3 L C) (hp : Packets 4 3 L C B W) {qs : ℕ → List ℕ} (good : ∀ q < nq, legal d 3 (qs q))
    {boxes : ℕ → Box} (ok : ∀ b < nb, BoxOK d (boxes b)) {pg : ℕ → Cmd} {k w I R node : ℕ}
    (hw : w < d.n) (lw : linkAt d w) (eq : cell d w = W) (up : Upper d L C I) (lo : Lower d L C R)
    (h : forest d nb nq boxes qs pg w k R I node) : Target 3 L C B := by
  induction k generalizing I R node with
  | zero => contradiction
  | succ k ih =>
    rw [forest] at h; split at h
    next => simp [interval_sub lo up] at h
    next b _ =>
      simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
      obtain ⟨⟨hb,rfl⟩,hsub⟩ := h
      exact box_bound g hl hp hw lw eq (fun j hj pp => sub_has hsub (up j hj pp)) (ok _ hb)
    next q n _ =>
      obtain ⟨hq,hh⟩ := Bool.and_eq_true_iff.mp h
      exact ih (fun j hj p => has_and.mpr ⟨up _ hj p,envelope_upper g hl lo (good q (of_decide_eq_true hq)) _ hj p⟩) lo hh
    next i no yes _ =>
      simp only [Bool.and_eq_true,decide_eq_true_eq] at h
      by_cases pp : Present d L C i
      · exact ih up (lower_add lo h.1.1 pp) h.2
      · exact ih (cut_upper g hl up h.1.1 pp) lo h.1.2

def forestRoot (d : Book) (nb nq : ℕ) (boxes : ℕ → Box) (qs : ℕ → List ℕ) (pg : ℕ → Cmd)
    (w : ℕ) (es : List (ℕ × ℕ)) (depth node : ℕ) : Bool := es.all (earlyOK d w) &&
  forest d nb nq boxes qs pg w depth (keys es) (d.row w).keep node

lemma from_forest {d : Book} (g : Good d) {nb nq : ℕ} {qs : ℕ → List ℕ} (good : ∀ q < nq, legal d 3 (qs q))
    {boxes : ℕ → Box} (ok : ∀ b < nb, BoxOK d (boxes b)) {pg : ℕ → Cmd}
    (checked : ∀ w < d.n, linkAt d w → ∃ es depth node, forestRoot d nb nq boxes qs pg w es depth node)
    (L C B : Family d.m) (W : Finset (Fin d.m)) (hl : Layers 4 3 L C) (hp : Packets 4 3 L C B W) : Target 3 L C B := by
  obtain ⟨w,hw,eq⟩ := cell_surj g (Or.inl hp.defectSize)
  have hsize : (cell d w).card = 3 := eq ▸ hp.defectSize
  rw [cell_size g hw] at hsize; have hwl : linkAt d w := by split at hsize <;> simp_all
  obtain ⟨es,k,node,h⟩ := checked w hw hwl
  obtain ⟨he,hr⟩ := Bool.and_eq_true_iff.mp h
  have hm : ¬Present d L C w := by simpa [Present,hwl,eq] using hp.missing
  exact forest_sound g hl hp good ok hw hwl eq (keep_upper g hl hw hm) (early_lower g hp eq he) hr

end Erdos1020.Blocks.Mixed
