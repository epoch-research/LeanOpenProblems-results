import Submission.E66NearMeta

/-!
# Local good and bad records of an actual integer host

The guards, colors, and carries are deterministic predicates of the *sites*, independent
of the final random shift table. A fully observed physical link never needs a branch test.
-/

noncomputable section
namespace E66NearKey
open E66Layout E66NearMeta E66NearRow Finset
open scoped E66NearRow

/-- Both physical slots are exactly readable from this endpoint's own key. -/
def Raw (P : SitePlan) (s : ℕ) (e : Link) : Prop :=
  CoveredBy (P.extra s) e.xs ∧ CoveredBy (P.extra s) e.ys

/-- Links whose hidden data must be recovered by branch separation. -/
def protect (P : SitePlan) (s : ℕ) : Finset Link :=
  open Classical in ((P.layout s).links).filter (fun e ↦ ¬Raw P s e)

@[simp] theorem mem_protect {P : SitePlan} {s : ℕ} {e : Link} :
    e ∈ protect P s ↔ e ∈ (P.layout s).links ∧ ¬Raw P s e := by
  classical simp [protect]

/-- The deterministic test on one of two ordered summands. -/
def Side (P : SitePlan) (n a b : ℕ) : Prop :=
  Guarded P (P.era a) n a ∧ ∀ e ∈ protect P (P.era a),
    ¬collisionAt P e (P.era a) (P.era b) n a b

/-- Only root/pad-repeat guards; no era, interval, order, or carrier test is hidden here. -/
def Smooth (P : SitePlan) (n a : ℕ) : Prop := Side P n a (n-a) ∧ Side P n (n-a) a

/-- Input mask applied before intersecting with the (randomly shifted) carrier pool. -/
def mainClip (P : SitePlan) (n : ℕ) (S : Finset ℕ) : Finset ℕ :=
  open Classical in S.filter (Smooth P n)

def badClip (P : SitePlan) (n : ℕ) (S : Finset ℕ) : Finset ℕ :=
  open Classical in S.filter (fun a ↦ ¬Smooth P n a)

@[simp] theorem mem_mainClip {P : SitePlan} {n a : ℕ} {S : Finset ℕ} :
    a ∈ mainClip P n S ↔ a ∈ S ∧ Smooth P n a := by classical simp [mainClip]

@[simp] theorem mem_badClip {P : SitePlan} {n a : ℕ} {S : Finset ℕ} :
    a ∈ badClip P n S ↔ a ∈ S ∧ ¬Smooth P n a := by classical simp [badClip]

@[simp] theorem union_clips (P : SitePlan) (n : ℕ) (S : Finset ℕ) :
    mainClip P n S ∪ badClip P n S = S := by
  classical ext; simp only [mem_union, mem_mainClip, mem_badClip]; tauto

/-- Near geometry in the direction in which the key is read. No oracle for matching,
counts, or endpoint values. The single bottom read can come from any physical link. -/
structure Frame (P : SitePlan) (s t : ℕ) : Prop where
  regular : (P.layout s).Regular
  bottom : ∃ u, Bottom P s u (P.tagMod t)
  left : protect P s ⊆ (P.layout s).links \ P.active s
  right : protect P s ⊆ (P.layout t).links \ P.active t
  units : ∀ e ∈ protect P s, ∀ i < P.tagMod s, ∀ j < P.tagMod t,
    slope P e i ≠ 0 ∧ slope P e j ≠ 0 ∧ slope P e i + slope P e j ≠ 0

variable {P : SitePlan} {τ : Shift} {s t a b n : ℕ}

theorem Frame.actual_units (h : Frame P s t) (hs : 0 < P.tagMod s) {e : Link}
    (he : e ∈ protect P s) (a b : ℕ) :
    slope P e (P.tag s a) ≠ 0 ∧ slope P e (P.tag t b) ≠ 0 ∧
      slope P e (P.tag s a) + slope P e (P.tag t b) ≠ 0 :=
  h.units e he _ (Nat.mod_lt _ hs) _ (Nat.mod_lt _ h.bottom.choose_spec.pos)

theorem Frame.unshifted (h : Frame P s t) (hs : 0 < P.tagMod s) {e : Link}
    (he : e ∈ protect P s) (ha : P.allowedAt τ s a) (hb : P.allowedAt τ t b) :
    AtUnshifted P τ e s a ∧ AtUnshifted P τ e t b := by
  obtain ⟨hA,hB,_⟩ := h.actual_units hs he a b
  obtain ⟨hL,hL'⟩ := mem_sdiff.mp (h.left he)
  obtain ⟨hR,hR'⟩ := mem_sdiff.mp (h.right he)
  exact ⟨⟨ha,hL,by simp [SitePlan.offset,hL'],hA⟩,⟨hb,hR,by simp [SitePlan.offset,hR'],hB⟩⟩
end E66NearKey
