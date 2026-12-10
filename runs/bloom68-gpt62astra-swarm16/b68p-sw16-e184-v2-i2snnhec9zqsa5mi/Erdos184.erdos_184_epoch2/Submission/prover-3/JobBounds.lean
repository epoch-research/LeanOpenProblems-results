import Submission.Jobs

/-! # Adapters from filtered endpoint counts and pairwise support constraints. -/
namespace EGJobs
open Finset SimpleGraph
open scoped Classical
variable {V I β : Type*} [Fintype I]

lemma Family.load_eq (f : Family V I β) (v : V) : f.load v =
    (univ.filter (fun i : I ↦ f.src i = v)).card + (univ.filter (fun i : I ↦ f.dst i = v)).card := by
  unfold Family.load; rw [sum_add_distrib, card_filter, card_filter]

lemma Family.batchCard_eq (f : Family V I β) (z : β) : f.batchCard z =
    (univ.filter (fun i : I ↦ f.batch i = z)).card := by
  rw [Family.batchCard, card_filter]

omit [Fintype I] in
lemma Family.compatible_iff (f : Family V I β) : f.Compatible ↔
    ∀ ⦃i j⦄, i ≠ j → f.batch i = f.batch j →
    Disjoint ({f.src i, f.dst i} : Finset V) {f.src j, f.dst j} := by
  classical
  unfold Family.Compatible
  apply forall₂_congr; intro i j
  apply forall₂_congr; intro _ _
  constructor
  · rintro ⟨ha,hb,hc,hd⟩; rw [Finset.disjoint_left]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    grind
  · intro h
    simp [Finset.disjoint_left] at h
    grind

/-- Build the simple zero-mask interfacing object from raw maps and counts. -/
lemma limits_raw {a b : I → V} {col : I → β} {num srcCap dstCap w : ℕ}
    (hc : Fintype.card I ≤ num) (ha : ∀ v, (univ.filter fun i : I ↦ a i = v).card ≤ srcCap)
    (hb : ∀ v, (univ.filter fun i : I ↦ b i = v).card ≤ dstCap)
    (hc' : ∀ z, (univ.filter fun i : I ↦ col i = z).card ≤ w) :
    Limits (Family.mk a b col fun _ ↦ ∅) num (srcCap + dstCap) w 0 :=
  ⟨hc, fun v ↦ (Family.load_eq _ _).trans_le (add_le_add (ha v) (hb v)),
    fun z ↦ (Family.batchCard_eq _ _).trans_le (hc' z), fun _ ↦ by simp⟩

/-- One job per batch (internal path closure and proxy-cycle connection). -/
lemma limits_private {a b : I → V} {num srcCap dstCap : ℕ}
    (hc : Fintype.card I ≤ num) (ha : ∀ v, (univ.filter fun i : I ↦ a i = v).card ≤ srcCap)
    (hb : ∀ v, (univ.filter fun i : I ↦ b i = v).card ≤ dstCap) :
    Limits (Family.mk a b id fun _ ↦ ∅) num (srcCap + dstCap) 1 0 :=
  limits_raw hc ha hb (by
    classical
    intro z
    exact (Finset.card_le_card (t := {z}) (fun i h ↦ Finset.mem_singleton.mpr (Finset.mem_filter.mp h).2)).trans (by simp))

omit [Fintype I] in
lemma compatible_private {a b : I → V} : (Family.mk a b id fun _ ↦ ∅).Compatible :=
  fun _ _ h hn ↦ (h hn).elim

/-- The three kinds of jobs in a contraction step. Their batch bounds do not add. -/
lemma limits_triple {J K γ δ : Type*} [Fintype J] [Fintype K]
    {f : Family V I β} {g : Family V J γ} {h : Family V K δ}
    {ni ne np d c : ℕ} (hi : Limits f ni 8 1 0) (he : Limits g ne (2*d) c 0)
    (hp : Limits h np (2*d) 1 0) (hc : 0<c) :
    Limits ((f.sum g).sum h) (ni+ne+np) (8+4*d) c 0 :=
  ((hi.sum he).sum hp).mono le_rfl (by omega) (by omega) (by simp)

variable {G H : SimpleGraph V} {U : Set V} {f : Family V I β}

/-- After routing one may forget that the working graph was smaller. -/
def Schedule.mapLe (s : Schedule G f U) (hle : G ≤ H) : Schedule H f U where
  path i := (s.path i).mapLe hle
  isPath i := (s.isPath i).mapLe hle
  disjEdges _ _ hn := by simpa only [Walk.edgeSet_mapLe_eq_edgeSet] using s.disjEdges hn
  disjSameBatch _ _ hn hb := by simpa using s.disjSameBatch hn hb
  avoids i := by simpa using s.avoids i
  uses i := by simpa using s.uses i
end EGJobs
