import Submission.DesignTrim713

/-!
# Counting ordered frames by reconstruction

A short reconstruction program reveals vertex labels, missing ordered pairs,
numbered neighbors, or forced joins/meets.  The last operation costs nothing:
in a linear graph, two *distinct* labels have at most one common neighbor.
Copying an already revealed label is also free (used for cross-part collisions).
The key of a frame records only the non-forced choices.  There need not be a
unique witness for the frame: we choose one, and prove the key determines the
four original corners.  All costs are valid even for empty vertex sets/pencils.
-/

noncomputable section
namespace FrameLower713
open Finset Function QuadrangleLatin713 DesignTrim713
open scoped Classical

abbrev Lab := Fin 15
abbrev Frame (V : Type*) := Fin 4 → V

/-- `near a b` records the pencil number of `b` at `a`; `cross a b c`
reconstructs `c` as the unique common neighbor of `a,b`. -/
inductive Cmd where
  | free (i : Lab)
  | miss (i j : Lab)
  | near (i j : Lab)
  | cross (i j k : Lab)
  | copy (i j : Lab)
  deriving Repr, DecidableEq

namespace Cmd

def cost (n D M : ℕ) : Cmd → ℕ
  | free _ => n
  | miss _ _ => M
  | near _ _ => D
  | cross .. | copy .. => 1

def need : Cmd → Finset Lab
  | free _ | miss .. => ∅
  | near i _ | copy i _ => {i}
  | cross i j _ => {i,j}

def give : Cmd → Finset Lab
  | free i => {i}
  | miss i j => {i,j}
  | near _ j | copy _ j => {j}
  | cross _ _ k => {k}

variable {V : Type*} [Fintype V] (G : SimpleGraph V) (L : Lab → V)

def Holds : Cmd → Prop
  | free _ => True
  | miss i j => (L i, L j) ∈ missingPairs G
  | near i j => G.Adj (L i) (L j)
  | cross i j k => L i ≠ L j ∧ G.Adj (L i) (L k) ∧ G.Adj (L j) (L k)
  | copy i j => L i = L j

variable {G L} {D : ℕ} (e : PencilNumbering G D)

def key : (c : Cmd) → c.Holds G L → Fin (c.cost (Fintype.card V) D (missingCount G))
  | free i, _ => Fintype.equivFin V (L i)
  | miss i j, h => Fintype.equivFinOfCardEq (Fintype.card_coe (missingPairs G)) ⟨(L i,L j),h⟩
  | near i j, h => e (L i) ⟨L j,h⟩
  | cross .., _ | copy .., _ => (0 : Fin 1)

/-- Correctness of one decoding instruction, comparing two realizations. -/
theorem agree (hl : Linear G) (c : Cmd) {L L' : Lab → V}
    (h : c.Holds G L) (h' : c.Holds G L') (hk : key e c h = key e c h')
    (hr : ∀ i ∈ c.need, L i = L' i) : ∀ i ∈ c.give, L i = L' i := by
  cases c with
  | free i =>
    exact fun _ hi => (mem_singleton.mp hi) ▸ (Fintype.equivFin V).injective hk
  | miss i j =>
    have hpair := congrArg Subtype.val ((Fintype.equivFinOfCardEq (Fintype.card_coe (missingPairs G))).injective hk)
    intro k hk'; simp only [give, mem_insert, mem_singleton] at hk'
    rcases hk' with rfl | rfl
    · exact congrArg Prod.fst hpair
    · exact congrArg Prod.snd hpair
  | near i j =>
    have hij := hr i (by simp [need])
    have aux {a a' b b' : V} (ha : G.Adj a b) (ha' : G.Adj a' b')
        (he : a = a') (hk' : e a ⟨b,ha⟩ = e a' ⟨b',ha'⟩) : b = b' := by
      subst a'; exact congrArg Subtype.val ((e a).injective hk')
    intro k hk'; rw [mem_singleton.mp hk']; exact aux h h' hij hk
  | cross i j k =>
    obtain ⟨hne,ha,hb⟩ := h
    obtain ⟨_,ha',hb'⟩ := h'
    rw [← hr i (by simp [need])] at ha'
    rw [← hr j (by simp [need])] at hb'
    intro u hu; rw [mem_singleton.mp hu]; exact hl hne ha hb ha' hb'
  | copy i j =>
    intro k hk'; rw [mem_singleton.mp hk']; exact h.symm.trans ((hr i (by simp [need])).trans h')

end Cmd

/-- Kernel-decidable schedule check: all prerequisites have already been
revealed, and at the end all four corners have been recovered. -/
def covers (s : Finset Lab) : List Cmd → Bool
  | [] => decide (∀ i : Fin 4, cornerLabel i ∈ s)
  | c :: cs => decide (c.need ⊆ s) && covers (s ∪ c.give) cs

/-- Number of possible keys. -/
def cost (n D M : ℕ) (cs : List Cmd) : ℕ := (cs.map (Cmd.cost n D M)).prod

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- There is a realization of these instructions with prescribed original frame. -/
def Admits (cs : List Cmd) (f : Frame V) : Prop := ∃ L : Lab → V,
  (∀ i, L (cornerLabel i) = f i) ∧ ∀ c ∈ cs, c.Holds G L

def count (P : Frame V → Prop) : ℕ := (univ.filter P).card

variable {G} {D : ℕ}

private def Keys (n D M : ℕ) : List Cmd → Type
  | [] => Unit
  | c :: cs => Fin (c.cost n D M) × Keys n D M cs

@[instance_reducible] private def keyFinite (n D M : ℕ) : (cs : List Cmd) → Fintype (Keys n D M cs)
  | [] => inferInstanceAs (Fintype Unit)
  | _ :: cs => @instFintypeProd _ _ inferInstance (keyFinite n D M cs)

private theorem keyCard (n D M : ℕ) (cs : List Cmd) :
    @Fintype.card _ (keyFinite n D M cs) = cost n D M cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    let := keyFinite n D M cs
    change Fintype.card (Fin _ × Keys n D M cs) = _
    rw [Fintype.card_prod, Fintype.card_fin, ih]; rfl

private def keys (e : PencilNumbering G D) {L : Lab → V} :
    (cs : List Cmd) → (∀ c ∈ cs, c.Holds G L) → Keys (Fintype.card V) D (missingCount G) cs
  | [], _ => ()
  | c :: cs, h => (c.key e (h c List.mem_cons_self),
      keys e cs (fun a ha => h a (.tail _ ha)))

private theorem recover (hl : Linear G) (e : PencilNumbering G D) (cs : List Cmd)
    {L L' : Lab → V} (h : ∀ c ∈ cs, c.Holds G L) (h' : ∀ c ∈ cs, c.Holds G L')
    (hk : keys e cs h = keys e cs h') (s : Finset Lab) (hc : covers s cs)
    (hs : ∀ i ∈ s, L i = L' i) : ∀ j : Fin 4, L (cornerLabel j) = L' (cornerLabel j) := by
  induction cs generalizing s with
  | nil => exact fun j => hs _ (of_decide_eq_true hc j)
  | cons c cs ih =>
    obtain ⟨hneed,ht⟩ := Bool.and_eq_true_iff.mp hc
    have hnew := c.agree e hl (h c List.mem_cons_self) (h' c List.mem_cons_self)
      (congrArg Prod.fst hk) (fun i hi => hs i (of_decide_eq_true hneed hi))
    apply ih _ _ (congrArg Prod.snd hk) _ ht
    intro i hi; exact (mem_union.mp hi).elim (hs i) (hnew i)

/-- A program covering the four corners bounds the number of frames admitting
it.  No distinctness is used except at actual `cross` instructions. -/
theorem count_admits_le (hl : Linear G) (e : PencilNumbering G D) {cs : List Cmd}
    (hc : covers ∅ cs) : count (Admits G cs) ≤ cost (Fintype.card V) D (missingCount G) cs := by
  let S := univ.filter (Admits G cs)
  have hw (f : S) := (mem_filter.mp f.property).2
  choose L hf hh using hw
  let := keyFinite (Fintype.card V) D (missingCount G) cs
  let k (f : S) := keys e cs (hh f)
  rw [← keyCard]
  change S.card ≤ _
  rw [← Fintype.card_coe]
  apply Fintype.card_le_of_injective k
  intro f f' he
  apply Subtype.ext; funext j
  exact (hf f j).symm.trans ((recover hl e cs _ _ he ∅ hc (by simp) j).trans (hf f' j))

end FrameLower713
