import Submission.RichTree
import Submission.RichLinks

/-! The prefix template, with the true side on the remainder arms. Both stalks are
represented in the template; in the odd-quotient case the left stalk is simply unused.
In the even case `j ≥ 2` makes the left hub a non-root vertex. -/

namespace E571.RichFrame
open Finset SimpleGraph

variable (F : Pattern)

def rightV (e : F.E) : F.V := if F.side (F.src e) then F.src e else F.dst e
def leftV (e : F.E) : F.V := if F.side (F.src e) then F.dst e else F.src e

@[simp] theorem side_right (e : F.E) : F.side (rightV F e) = true := by
  have := F.opposite e
  cases hs : F.side (F.src e) <;> cases ht : F.side (F.dst e) <;> simp_all [rightV]

@[simp] theorem side_left (e : F.E) : F.side (leftV F e) = false := by
  have := F.opposite e
  cases hs : F.side (F.src e) <;> cases ht : F.side (F.dst e) <;> simp_all [leftV]

/-- Vertex at distance `c` along a stalk, including its starting vertex. -/
def tip {T : Type} {m : ℕ} (z : T) (u : Fin m → T) (c : ℕ) (hc : c ≤ m) : T :=
  if h : c = 0 then z else u ⟨c-1,by omega⟩

/-- Named slots in the frame: the two hubs, old vertices, and the private remainder arms. -/
abbrev Slot (i : ℕ) := Bool ⊕ (F.V ⊕ (F.E × Fin i))

def armAt {i : ℕ} (e : F.E) (c : ℕ) (hc : c ≤ i) : Slot F i :=
  tip (.inr (.inl (rightV F e))) (fun p ↦ .inr (.inr (e,p))) c hc

/-- The marked vertices at which the long rich legs will be attached. -/
structure Frame {V : Type} (G : SimpleGraph V) (R Y : Finset V) (i n : ℕ) where
  f : Slot F i ↪ V
  spoke : ∀ v, G.Adj (f (.inl (F.side v))) (f (.inr (.inl v)))
  inBin : ∀ e, f (.inr (.inl (leftV F e))) ∈ RichLinks.bin R Y n
  inY : ∀ e, f (armAt F e i le_rfl) ∈ Y
  armStep : ∀ e (p : Fin i), G.Adj (f (armAt F e p p.isLt.le)) (f (.inr (.inr (e,p))))

inductive Twig (j i : ℕ) where
  | root
  | rStem (p : Fin (j-i-1))
  | lStem (p : Fin (j-1))
  | right (v : F.V)
  | left (v : F.V)
  | arm (e : F.E) (p : Fin i)
  deriving Fintype

variable {F} {j i : ℕ}

private def rhub : Twig F j i := tip .root .rStem (j-i-1) le_rfl
private def lhub : Twig F j i := tip .root .lStem (j-1) le_rfl

private def parent : Twig F j i → Twig F j i
  | .root => .root
  | .rStem p => tip .root .rStem p p.isLt.le
  | .lStem p => tip .root .lStem p p.isLt.le
  | .right _ => rhub
  | .left _ => lhub
  | .arm e p => tip (.right (rightV F e)) (.arm e) p p.isLt.le

private def depth : Twig F j i → ℕ
  | .root => 0
  | .rStem p => p.val+1
  | .lStem p => p.val+1
  | .right _ => j-i
  | .left _ => j
  | .arm _ p => j-i+(p.val+1)

private theorem parent_depth (hi : i < j) (t : Twig F j i) (ht : t ≠ .root) :
    depth (parent t)+1 = depth t := by
  cases t with
  | root => contradiction
  | rStem p | lStem p =>
    simp only [parent,tip]; split <;> simp_all [depth]; omega
  | right v => simp only [parent,rhub,tip]; split <;> simp_all [depth] <;> omega
  | left v => simp only [parent,lhub,tip]; split <;> simp_all [depth] <;> omega
  | arm e p => simp only [parent,tip]; split <;> simp_all [depth]; omega

private theorem depth_le (t : Twig F j i) (hi : i < j) : depth t ≤ j := by
  cases t with
  | rStem p | lStem p | arm _ p => have := p.isLt; simp only [depth]; omega
  | _ => simp [depth]

private def tag (n : ℕ) : Slot F i → Twig F j i ⊕ (Unit ⊕ F.V)
  | .inl true => .inl rhub
  | .inl false => if n%2 = 0 then .inl lhub else .inr (.inl ())
  | .inr (.inl v) => if F.side v then .inl (.right v)
      else if n%2 = 0 then .inl (.left v) else .inr (.inr v)
  | .inr (.inr (e,p)) => .inl (.arm e p)

private theorem tag_inj (hj : 2 ≤ j) (n : ℕ) : Function.Injective (tag (F := F) (j := j) (i := i) n) := by
  have hl : j-1 ≠ 0 := by omega
  rintro (s | (v | ⟨e,p⟩)) (t | (w | ⟨f,q⟩)) h
  all_goals try cases s
  all_goals try cases t
  all_goals simp only [tag,rhub,lhub,tip,dif_neg hl] at h
  all_goals repeat' split at h
  all_goals simp_all

private theorem tag_armAt (n : ℕ) (e : F.E) (c : ℕ) (h : c ≤ i) :
    tag (j := j) n (armAt F e c h) = .inl (tip (.right (rightV F e)) (.arm e) c h) := by
  by_cases hc : c = 0 <;> simp [armAt, tip, tag, hc]

variable (F) in
/-- A uniform bound for the number of excluded labels in every viable step. -/
def branching (j i : ℕ) := Fintype.card (Unit ⊕ F.V) + 1 + Fintype.card (Twig F j i)

/-- Realize the frame, reserving only a bounded number of vertices of `R` (which
itself may be much larger than the stipulated reservoir size). -/
theorem build {V : Type} {G : SimpleGraph V} {Y R : Finset V} {B : ℕ} (v : V)
    (hR : Fintype.card (Unit ⊕ F.V) ≤ R.card) (hadj : ∀ x ∈ R, G.Adj v x)
    (hviable : ∀ x ∈ R, RichTree.Viable G Y B j x) (hj : 2 ≤ j) (hi : i < j)
    (hB : branching F j i ≤ B) (n : ℕ) : Nonempty (Frame F G R Y i n) := by
  classical
  obtain ⟨r,hr⟩ := Function.Embedding.exists_of_card_le_finset hR
  have hrR (a : Unit ⊕ F.V) : r a ∈ R := hr ⟨a,rfl⟩
  have hva (a : Unit ⊕ F.V) : v ≠ r a := (hadj _ (hrR a)).ne
  let Z := insert v (univ.image r)
  have hrZ (a : Unit ⊕ F.V) : r a ∈ Z := mem_insert_of_mem (mem_image_of_mem _ (mem_univ _))
  have hsize : Z.card + Fintype.card (Twig F j i) ≤ B := by
    have h := card_insert_le v (univ.image r)
    have h' : (univ.image r).card ≤ Fintype.card (Unit ⊕ F.V) := card_image_le
    unfold branching at hB; dsimp [Z]; omega
  obtain ⟨t,hroot,hpar,hleaf⟩ := RichTree.embed G Y B (Twig.root : Twig F j i) parent depth rfl
    (parent_depth hi) (fun t ↦ depth_le t hi) Z hsize _ (hviable _ (hrR (.inl ())))
  let other : Unit ⊕ F.V → V := Sum.elim (fun _ ↦ v) (fun x ↦ r (.inr x))
  have ho : Function.Injective other := Sum.elim_injective.mpr
    ⟨fun _ _ _ ↦ Subsingleton.elim ..,fun _ _ h ↦ Sum.inr.inj (r.injective h),fun _ x ↦ hva (.inr x)⟩
  have sep (u : Twig F j i) (a : Unit ⊕ F.V) : t u ≠ other a := by
    by_cases hu : u = .root
    · subst u; rw [hroot]
      cases a with
      | inl => exact (hva _).symm
      | inr x =>
        intro h
        have he : (Sum.inl () : Unit ⊕ F.V) = .inr x := r.injective h
        cases he
    · intro h
      apply (hpar u hu).1
      rw [h]; cases a with
      | inl => exact mem_insert_self ..
      | inr x => exact hrZ (.inr x)
  let both : (Twig F j i ⊕ (Unit ⊕ F.V)) ↪ V :=
    ⟨Sum.elim t other,Sum.elim_injective.mpr ⟨t.injective,ho,sep⟩⟩
  let fr : Slot F i ↪ V := ⟨fun a ↦ both (tag n a), both.injective.comp (tag_inj hj n)⟩
  have ap (e : F.E) (c : ℕ) (hc : c ≤ i) :
      fr (armAt F e c hc) = t (tip (.right (rightV F e)) (.arm e) c hc) := by
    change both (tag n _) = _; rw [tag_armAt]; rfl
  refine ⟨⟨fr,?_,?_,?_,?_⟩⟩
  · intro x
    cases hs : F.side x with
    | true => simpa [fr,tag,hs,both,parent] using (hpar (.right x) (by simp)).2
    | false =>
      by_cases hn : n%2 = 0
      · simpa [fr,tag,hs,hn,both,parent] using (hpar (.left x) (by simp)).2
      · simpa [fr,tag,hs,hn,both,other] using hadj _ (hrR (.inr x))
  · intro e
    by_cases hn : n%2 = 0
    · simpa [fr,tag,hn,both,RichLinks.bin] using hleaf (.left (leftV F e)) rfl
    · simpa [fr,tag,hn,both,other,RichLinks.bin] using hrR (.inr (leftV F e))
  · intro e
    rw [ap]
    apply hleaf
    unfold tip; split <;> simp_all [depth]; omega
  · intro e p
    rw [ap]
    exact (hpar (.arm e p) (by simp)).2

end E571.RichFrame
