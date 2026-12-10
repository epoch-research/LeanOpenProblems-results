import Submission.OddSpineLayout

/-! # Thinning every slot by the same layer injection -/

namespace Erdos571.OddSpine
open Function Finset SimpleGraph OddStep
noncomputable section
variable {V : Type*} {G K : SimpleGraph V} {S : Finset V} {R R' : V → V → Prop}
variable {b d q M t r : ℕ}

/-- Index zero is a shared tooth, not a layer. -/
def thinStar (ι : Fin t ↪ Fin M) : Fin (t+1) ↪ Fin (M+1) :=
  Fin.Embedding.cons (ι.trans (Fin.succEmb M)) (a := 0) (by rintro ⟨z,h⟩; exact (ι z).succ_ne_zero h)
@[simp] theorem thinStar_zero (ι : Fin t ↪ Fin M) : thinStar ι 0 = 0 := rfl
@[simp] theorem thinStar_succ (ι : Fin t ↪ Fin M) (i) : thinStar ι i.succ = (ι i).succ := rfl

def thinPlace (ι : Fin t ↪ Fin M) : Place t q ↪ Place M q :=
  (thinStar ι).sumMap ((thinStar ι).sumMap (.refl _))
def thinN (ι : Fin t ↪ Fin M) : NakedSlot t r ↪ NakedSlot M r :=
  (Function.Embedding.refl _).sumMap (ι.prodMap (.refl _))
def thinP (ι : Fin t ↪ Fin M) : PairSlot q t r ↪ PairSlot q M r :=
  (thinPlace ι).sumMap ((ι.prodMap (.refl _)).prodMap (.refl _))
def thinSlot (ι : Fin t ↪ Fin M) : Slot b d q t r ↪ Slot b d q M r :=
  (thinStar ι).sumMap (((Function.Embedding.refl _).prodMap
    (((Function.Embedding.refl _).prodMap (thinN ι)).sumMap (thinP ι))).sumMap
    ((Function.Embedding.refl _).prodMap (thinN ι)))

namespace Table
def thin (T : Table b d q M r V) (ι : Fin t ↪ Fin M) : Table b d q t r V where
  seed := T.seed ∘ thinStar ι
  past k a := T.past k a ∘ thinN ι
  pair k := T.pair k ∘ thinP ι
  here a := T.here a ∘ thinN ι

theorem read_thin (T : Table b d q M r V) (ι : Fin t ↪ Fin M) :
    (T.thin ι).read = T.read ∘ thinSlot ι := by
  funext x; rcases x with z | (⟨k,⟨a,z⟩|z⟩|⟨a,z⟩) <;> rfl

theorem left_thin (T : Table b d q M r V) (ι : Fin t ↪ Fin M) (k : Fin (b+1)) :
    (T.thin ι).left k = T.left k ∘ thinStar ι := by cases k using Fin.cases <;> rfl
end Table

theorem Routed.mono {x y : V} {pos : Fin r → V} (h : Routed G R x y pos)
    (sub : G ≤ K) (red : ∀ a z, R a z → R' a z) : Routed K R' x y pos := by
  obtain ⟨p,hs,hp,hr⟩ := h
  exact ⟨⟨p.val,fun i => sub (p.prop i)⟩,hs,hp,red _ _ hr⟩

theorem Fits.thin {s : Fin (M+1) → V} (h : Fits G S s) (ι : Fin t ↪ Fin M) (sub : G ≤ K) :
    Fits K S (s ∘ thinStar ι) := ⟨fun i => sub (h.adj (ι i)), fun i => h.phase (ι i)⟩

theorem NakedOK.thin {s : Fin (M+1) → V} {f : NakedSlot M r → V} (h : NakedOK G R s f)
    (ι : Fin t ↪ Fin M) (sub : G ≤ K) (red : ∀ a z, R a z → R' a z) :
    NakedOK K R' (s ∘ thinStar ι) (f ∘ thinN ι) :=
  fun i => (h (ι i)).mono sub red

theorem PairOK.thin {s : Fin (M+1) → V} {f : PairSlot q M r → V} (h : PairOK G S R s f)
    (ι : Fin t ↪ Fin M) (sub : G ≤ K) (red : ∀ a z, R a z → R' a z) :
    PairOK K S R' (s ∘ thinStar ι) (f ∘ thinP ι) := by
  refine ⟨fun i => sub (h.right (ι i)),h.left.thin ι sub,?_⟩
  rintro ⟨i,a|a|z⟩
  · exact (h.route (ι i,.inl a)).mono sub red
  · exact (h.route (ι i,.inr (.inl a))).mono sub red
  · exact (h.route (ι i,.inr (.inr z))).mono sub red

/-- Simultaneous restriction/promotion of an entire partial embedding. Shared
labels are untouched, as are the actual paths of retained incidences. -/
def Partial.thin (P : Partial G S R b d q M r) (ι : Fin t ↪ Fin M)
    (sub : G ≤ K) (red : ∀ a z, R a z → R' a z) : Partial K S R' b d q t r where
  tab := P.tab.thin ι
  inj := by rw [Table.read_thin]; exact P.inj.comp (thinSlot ι).injective
  seed := P.seed.thin ι sub
  past k a := by rw [Table.left_thin]; exact (P.past k a).thin ι sub red
  pair k := by rw [Table.left_thin]; exact (P.pair k).thin ι sub red
  here a := by rw [Table.left_thin]; exact (P.here a).thin ι sub red

theorem Partial.used_thin (P : Partial G S R b d q M r) (ι : Fin t ↪ Fin M)
    (sub : G ≤ K) (red : ∀ a z, R a z → R' a z) : (P.thin ι sub red).used ⊆ P.used := by
  intro z hz
  obtain ⟨w,-,rfl⟩ := mem_map.mp hz
  change (P.tab.thin ι).read w ∈ P.used
  rw [Table.read_thin]; exact P.mem_used _

end
end Erdos571.OddSpine
