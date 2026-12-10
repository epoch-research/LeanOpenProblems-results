import Mathlib

/-! Unique decoding of a permutation assembled in parent-first order. Each child's
label follows a block of nonneighbors of its parent. Knowing the root image and
the traversal therefore recovers all role images, all blocks, and the final tail. -/

namespace CyclicTips

variable {R V : Type*}

private theorem cut_unique {P : V → Prop} (B D : List V) (b d : V) (s t : List V)
    (hB : ∀ v ∈ B, ¬ P v) (hD : ∀ v ∈ D, ¬ P v) (hb : P b) (hd : P d)
    (h : B ++ b :: s = D ++ d :: t) : B = D ∧ b = d ∧ s = t := by
  induction B generalizing D with
  | nil =>
    cases D with
    | nil => simpa using h
    | cons c D =>
      have hbc : b = c := (List.cons.inj h).1
      exact False.elim (hD c (by simp) (hbc ▸ hb))
  | cons a B ih =>
    cases D with
    | nil =>
      have had : a = d := (List.cons.inj h).1
      exact False.elim (hB a (by simp) (had.symm ▸ hd))
    | cons c D =>
      obtain ⟨hac,hs⟩ := List.cons.inj h
      obtain ⟨hBD,hbd,hst⟩ := ih D (fun v hv => hB v (by simp [hv]))
        (fun v hv => hD v (by simp [hv])) hs
      exact ⟨by rw [hac,hBD],hbd,hst⟩

/-- Each query's parent is already known when its child is read. -/
def Ready (known : Set R) : List (R × R) → Prop
  | [] => True
  | (p,c) :: slots => p ∈ known ∧ Ready (insert c known) slots

/-- The suffix after the initial root label. -/
def spell (f : R → V) (B : R → List V) (tail : List V) : List (R × R) → List V
  | [] => tail
  | (_,c) :: slots => B c ++ f c :: spell f B tail slots

/-- All skipped labels fail the test at this particular slot's parent. -/
def Valid (adj : V → V → Prop) (f : R → V) (B : R → List V) (slots : List (R × R)) : Prop :=
  ∀ e ∈ slots, adj (f e.1) (f e.2) ∧ ∀ a ∈ B e.2, ¬ adj (f e.1) a

private theorem suffix_unique {adj : V → V → Prop} {f g : R → V} {B D : R → List V}
    {s t : List V} (slots : List (R × R)) (known : Set R) (hr : Ready known slots)
    (heq : ∀ a ∈ known, f a = g a) (hf : Valid adj f B slots) (hg : Valid adj g D slots)
    (hw : spell f B s slots = spell g D t slots) :
    s = t ∧ ∀ e ∈ slots, f e.2 = g e.2 ∧ B e.2 = D e.2 := by
  induction slots generalizing known with
  | nil => exact ⟨hw, by simp⟩
  | cons e slots ih =>
    obtain ⟨p,c⟩ := e
    have hp : f p = g p := heq p hr.1
    have h1 := hf (p,c) (by simp)
    have h2 := hg (p,c) (by simp)
    have h2' : adj (f p) (g c) ∧ ∀ a ∈ D c, ¬ adj (f p) a := by simpa [hp] using h2
    obtain ⟨hB,hc,hrest⟩ := cut_unique (P := adj (f p)) _ _ _ _ _ _ h1.2 h2'.2 h1.1 h2'.1 hw
    obtain ⟨hst,H⟩ := ih (insert c known) hr.2 (by
      intro a ha
      rcases Set.mem_insert_iff.mp ha with rfl|ha
      · exact hc
      · exact heq a ha)
      (fun u hu => hf u (List.mem_cons_of_mem _ hu))
      (fun u hu => hg u (List.mem_cons_of_mem _ hu)) hrest
    refine ⟨hst, ?_⟩
    intro u hu
    rcases List.mem_cons.mp hu with rfl|hu
    · exact ⟨hc,hB⟩
    · exact H u hu

structure Record (adj : V → V → Prop) (r : R) (slots : List (R × R)) where
  f : R → V
  B : R → List V
  tail : List V
  root_empty : B r = []
  valid : Valid adj f B slots

def encode {adj : V → V → Prop} {r : R} {slots : List (R × R)} (a : Record adj r slots) :
    List V := a.f r :: spell a.f a.B a.tail slots

theorem encode_injective {adj : V → V → Prop} {r : R} {slots : List (R × R)}
    (hr : Ready {r} slots) (cover : ∀ v, v = r ∨ ∃ p, (p,v) ∈ slots) :
    Function.Injective (encode (adj := adj) (r := r) (slots := slots)) := by
  rintro ⟨f,B,s,hBr,hF⟩ ⟨g,D,t,hDr,hG⟩ hw
  obtain ⟨hroot,hsuf⟩ := List.cons.inj hw
  obtain ⟨hst,H⟩ := suffix_unique slots {r} hr (by simpa using hroot) hF hG hsuf
  have hfg : f = g := by
    funext a
    rcases cover a with rfl|⟨p,hp⟩
    · exact hroot
    · exact (H (p,a) hp).1
  have hBD : B = D := by
    funext a
    rcases cover a with rfl|⟨p,hp⟩
    · exact hBr.trans hDr.symm
    · exact (H (p,a) hp).2
  subst hst; subst hfg; subst hBD; rfl

end CyclicTips
