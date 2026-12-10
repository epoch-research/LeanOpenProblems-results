import Submission.E66Layer
import Submission.TagPort
import Submission.WindowProfile

/-!
# A sparse conditional signature for one shared field digit

The key is one scalar tag, two raw carries, and two field-block carries. Its
row has at most four points before masking. Recording their (pairs of) marks
suffices to recover every masked kernel for a compatible pair of tags.
-/

namespace Erdos66.DigitProfile

open Finset Layer TagPort
noncomputable section

section Slots
variable {α C : Type*}

/-- Compress any small marked finset to a fixed-length vector of optional marks. -/
private lemma pack_exists (s : Finset α) (mark : α → C) : ∀ M : ℕ, s.card ≤ M →
    ∃ z : Fin M → Option C, ∀ f : C → ℕ, ∑ i, (z i).elim 0 f = ∑ x ∈ s, f (mark x) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro M _; exact ⟨fun _ ↦ none, by simp⟩
  | @insert a s ha ih =>
    rintro (_|M) h
    · simp [card_insert_of_notMem ha] at h
    · obtain ⟨z,hz⟩ := ih M (by simpa only [card_insert_of_notMem ha, Nat.succ_le_succ_iff] using h)
      refine ⟨Fin.cons (some (mark a)) z, ?_⟩
      intro f
      simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,Option.elim_some,hz,sum_insert ha]

/-- If the row is unexpectedly large, this may return only empty slots. The
construction of the signature is total and does not depend on goodness proofs. -/
def slots (M : ℕ) (s : Finset α) (mark : α → C) : Fin M → Option C :=
  if h : s.card ≤ M then (pack_exists s mark M h).choose else fun _ ↦ none

def readSlots {M : ℕ} (v : Fin M → Option C) (f : C → ℕ) : ℕ :=
  ∑ i, (v i).elim 0 f

lemma read_slots {M : ℕ} (s : Finset α) (mark : α → C) (h : s.card ≤ M) (f : C → ℕ) :
    readSlots (slots M s mark) f = ∑ x ∈ s, f (mark x) := by
  simpa [slots,readSlots,h] using (pack_exists s mark M h).choose_spec f
end Slots

lemma count_card (p : ℕ) (A B : Finset ℕ) (n : ℕ) (i o : Fin 2) :
    count p A B n i o = ((A ×ˢ B).filter (fun xy ↦ xy.1+xy.2+(i:ℕ)=n+p^2*(o:ℕ))).card := by
  rw [card_filter,sum_product]; rfl

/-- Underlying unmasked graph pair solving this scalar carry condition. -/
def pairs (D : Family) (a b : Fin D.t) (n : ℕ) (i o : Fin 2) : Finset (ℕ × ℕ) :=
  ((D.raw a ×ˢ D.raw b).filter (fun xy ↦ xy.1+xy.2+(i:ℕ)=n+D.p^2*(o:ℕ)))

def pairMark (D : Family) (a b : Fin D.t) (xy : ℕ × ℕ) : Fin D.K × Fin D.K :=
  (D.mark a xy.1,D.mark b xy.2)

lemma trim_card (D : Family) (a b : Fin D.t) (k l : Fin D.K) (n : ℕ) (i o : Fin 2) :
    D.trimCount a b k l n i o = ((pairs D a b n i o).filter (fun xy ↦ pairMark D a b xy = (k,l))).card := by
  rw [Family.trimCount,count_card]
  congr 1
  ext xy
  simp only [pairs,pairMark,mem_filter,mem_product,Family.mem_cell,Prod.mk.injEq]
  tauto

abbrev Bits := Fin 2 × Fin 2
abbrev Key (D : Family) := Fin D.t × Bits × Bits
abbrev Mark (D : Family) := Fin D.K × Fin D.K
abbrev Code (D : Family) := Key D → Fin 4 → Option (Mark D)

/-- Encodes a literal digit `n` conditional on the scalar at the old raw `P` having
target extracted from `ext`. The latter is the known full low exterior of the target. -/
def code (D : Family) (P : Port) (ext n : ℕ) : Code D := fun ⟨a,(ci,co),(i,o)⟩ ↦
  let b := P.mate D.t ext a ci co
  slots 4 (pairs D a b n i o) (pairMark D a b)

/-- A single read retrieves the exact count for all two-sided masks. -/
lemma trim_from_code (D : Family) {err rare : ℝ} (hD : D.Good err rare) (P : Port) (ext n : ℕ)
    (a : Fin D.t) (k l : Fin D.K) (ci co i o : Fin 2) :
    D.trimCount a (P.mate D.t ext a ci co) k l n i o =
    readSlots (code D P ext n (a,(ci,co),(i,o))) (fun m ↦ if m=(k,l) then 1 else 0) := by
  let b := P.mate D.t ext a ci co
  have hrow : (pairs D a b n i o).card ≤ 4 := by
    rw [pairs,← count_card]; exact hD.raw_count ..
  rw [trim_card, card_filter,code, read_slots _ _ hrow]

/-- The conditional code collision controls every realized local transfer kernel provided
the tags are compatible. No equality of raw digit targets is required. -/
lemma same_trim (D : Family) {err rare : ℝ} (hD : D.Good err rare) (P : Port)
    {en em n m : ℕ} (he : en=em) (hc : code D P en n = code D P em m)
    (a b : Fin D.t) (k l : Fin D.K) (cmp : ∃ ci co : Fin 2, b=P.mate D.t en a ci co)
    (i o : Fin 2) : D.trimCount a b k l n i o = D.trimCount a b k l m i o := by
  subst em
  obtain ⟨ci,co,rfl⟩ := cmp
  rw [trim_from_code D hD P en n, trim_from_code D hD P en m, hc]

theorem card_code (D : Family) : Fintype.card (Code D) = (D.K^2+1)^(64*D.t) := by
  simp only [Code,Key,Bits,Mark,Fintype.card_fun,Fintype.card_option,Fintype.card_prod,Fintype.card_fin,
    ← pow_mul,sq]
  ring_nf

theorem log_card_code (D : Family) : Real.log (Fintype.card (Code D)) =
    64*(D.t:ℝ)*Real.log ((D.K:ℝ)^2+1) := by
  rw [card_code]
  push_cast
  rw [Real.log_pow]
  push_cast
  ring

end
end Erdos66.DigitProfile
