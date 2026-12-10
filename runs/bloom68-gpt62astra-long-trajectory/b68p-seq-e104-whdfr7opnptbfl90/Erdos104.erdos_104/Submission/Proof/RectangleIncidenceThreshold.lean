import Submission.Proof.RectangleIncidenceProjection
import Submission.Proof.RectangleIncidenceFiber

/-! # Bounded-format tests for large projected fibers

Repeat a sign chart `K+1` times, share only its anchor coordinates and require
pairwise distinct *measured pairs*. Thus existence in this new chart tests a
strict cardinality threshold in the continuum, even for infinite fibers. -/
namespace Audit104.RectangleIncidence
noncomputable section
open MvPolynomial PacketBlock Set
open scoped Classical

/-- A real sign chart. Keeping the index types of its slots and atoms explicit
makes the prices of iterated cardinality thresholds independent of coefficients. -/
structure Chart (v A : Type) (d : ℕ) where
  p : A → Pol v
  deg : ∀ i, (p i).totalDegree ≤ d
  ok : Pt v → Prop
  stable : ∀ u w, ok u → (∀ i, SignType.sign (eval w (p i)) = SignType.sign (eval u (p i))) → ok w

variable {v A B J : Type} {d : ℕ}

def Presentation.chart {k : Type} [Field k] [Algebra k ℝ] {S : ℝ → ℝ → ℝ → Prop}
    (P : Presentation k v S) (hd : ∀ p ∈ P.tests, p.totalDegree ≤ d) : Chart v P.tests d where
  p i := i.val.map (algebraMap k ℝ)
  deg i := (Finset.sup_mono (support_map_subset ..)).trans (hd i i.2)
  ok := P.Lift
  stable u w h e := P.stable u w h fun a ha ↦ by simpa only [eval_map,aeval_def] using e ⟨a,ha⟩

namespace Chart

def copies (C : Chart v A d) (I : Type) : Chart (I × v) (I × A) d where
  p s := rename (Prod.mk s.1) (C.p s.2)
  deg s := (totalDegree_rename_le ..).trans (C.deg s.2)
  ok w := ∀ i, C.ok (w ∘ Prod.mk i)
  stable u w h e i := C.stable _ _ (h i) fun a ↦ by simpa only [eval_rename] using e (i,a)

def meet (C : Chart v A d) (D : Chart v B d) : Chart v (A ⊕ B) d where
  p := Sum.elim C.p D.p
  deg := fun i ↦ by cases i with | inl j => exact C.deg j | inr j => exact D.deg j
  ok w := C.ok w ∧ D.ok w
  stable u w h e := ⟨C.stable _ _ h.1 fun i ↦ e (.inl i),D.stable _ _ h.2 fun i ↦ e (.inr i)⟩

private theorem eq_zero_iff {x y : ℝ} (h : SignType.sign x = SignType.sign y) : x = 0 ↔ y = 0 := by
  exact sign_eq_zero_iff.symm.trans ((congrArg (· = 0) h).to_iff.trans sign_eq_zero_iff)

def links (hd : 1 ≤ d) (f g : B → v) : Chart v B d where
  p i := X (f i) - X (g i)
  deg i := (totalDegree_sub ..).trans (by simpa using hd)
  ok w := ∀ i, w (f i) = w (g i)
  stable u w h e i := by simpa only [map_sub,eval_X,sub_eq_zero] using
      (eq_zero_iff (e i)).mpr (by simpa only [map_sub,eval_X,sub_eq_zero] using h i)

def pins (hd : 1 ≤ d) (f : B → v) (t : B → ℝ) : Chart v B d where
  p i := X (f i) - C (t i)
  deg i := (totalDegree_sub_C_le ..).trans (by simpa using hd)
  ok w := ∀ i, w (f i) = t i
  stable u w h e i := by simpa only [map_sub,eval_X,eval_C,sub_eq_zero] using
      (eq_zero_iff (e i)).mpr (by simpa only [map_sub,eval_X,eval_C,sub_eq_zero] using h i)

/-- An arbitrary fixed-parameter two-slot projection. Slots may coincide. -/
def fiber (C : Chart v A d) (f : B → v) (t : B → ℝ) (a b : v) : Set (ℝ × ℝ) :=
  {p | ∃ w, C.ok w ∧ (∀ i, w (f i) = t i) ∧ w a = p.1 ∧ w b = p.2}

def values (C : Chart v A d) (a : v) : Set ℝ := (fun w ↦ w a) '' {w | C.ok w}

theorem value_bound [Fintype v] [Fintype A] (C : Chart v A d) (a : v) (hc : (C.values a).Countable) :
    (C.values a).encard ≤ projectionPrice (Fintype.card v) (Fintype.card A) d := by
  apply encard_of_samples; intro T ht
  choose w hw using fun i : T ↦ ht i.2
  simpa using countable_projection C.p d C.deg C.ok C.stable a hc w (fun i ↦ (hw i).1)
    (fun i j e ↦ Subtype.ext (((hw i).2.symm.trans e).trans (hw j).2))

def slicePrice (v A B d : ℕ) := projectionPrice v (A+B) d ^ 2

theorem fiber_bound [Fintype v] [Fintype A] [Fintype B] (C : Chart v A d) (hd : 1 ≤ d)
    (f : B → v) (t : B → ℝ) (a b : v) (hc : (C.fiber f t a b).Countable) :
    (C.fiber f t a b).encard ≤ slicePrice (Fintype.card v) (Fintype.card A) (Fintype.card B) d := by
  let D := C.meet (pins hd f t)
  have hl : (D.values a).Countable := by
    apply (hc.image Prod.fst).mono; rintro _ ⟨w,h,e⟩
    exact ⟨(w a,w b),⟨w,h.1,h.2,rfl,rfl⟩,e⟩
  have hr : (D.values b).Countable := by
    apply (hc.image Prod.snd).mono; rintro _ ⟨w,h,e⟩
    exact ⟨(w a,w b),⟨w,h.1,h.2,rfl,rfl⟩,e⟩
  have sub : C.fiber f t a b ⊆ D.values a ×ˢ D.values b := by
    rintro p ⟨w,h,hf,ha,hb⟩; exact ⟨⟨w,⟨h,hf⟩,ha⟩,⟨w,⟨h,hf⟩,hb⟩⟩
  exact (encard_mono sub).trans (Set.encard_prod.le.trans (by simpa only [slicePrice,Fintype.card_sum,sq,Nat.cast_mul] using
      (mul_le_mul (D.value_bound a hl) (D.value_bound b hr) zero_le zero_le)))

abbrev Sample (K : ℕ) := Fin (K+1)
abbrev ManyTest (K : ℕ) (A B : Type) := (Sample K × A) ⊕ ((Sample K × B) ⊕ ((Sample K × Sample K) × Bool))

def distinct (hd : 1 ≤ d) (a b : v) (I : Type) : Chart (I × v) ((I × I) × Bool) d where
  p s := let c := if s.2 then a else b; X (s.1.1,c) - X (s.1.2,c)
  deg i := (totalDegree_sub ..).trans (by simpa using hd)
  ok w := Function.Injective fun i ↦ (w (i,a), w (i,b))
  stable u w hu e := by
    intro i j hh; apply hu; apply Prod.ext
    · simpa [sub_eq_zero] using (eq_zero_iff (e ((i,j),true))).mp
        (by simpa [sub_eq_zero] using congrArg Prod.fst hh)
    · simpa [sub_eq_zero] using (eq_zero_iff (e ((i,j),false))).mp (by simpa [sub_eq_zero] using congrArg Prod.snd hh)

def many (C : Chart v A d) (hd : 1 ≤ d) (K : ℕ) (f : B → v) (a b : v) :
    Chart (Sample K × v) (ManyTest K A B) d :=
  (C.copies _).meet <| (links hd (fun i : Sample K × B ↦ (i.1,f i.2)) (fun i ↦ (0,f i.2))).meet (distinct hd a b _)

theorem many_spec (C : Chart v A d) (hd : 1 ≤ d) (K : ℕ) (f : B → v) (a b : v) (t : B → ℝ) :
    (∃ w, (C.many hd K f a b).ok w ∧ ∀ i, w (0,f i) = t i) ↔ K < (C.fiber f t a b).encard := by
  let E := C.fiber f t a b
  have size : (Set.univ : Set (Sample K)).encard = (K : ℕ∞)+1 := by simp [Sample]
  constructor
  · rintro ⟨w,⟨hw,hf,hi⟩,ht⟩
    have mem : Set.MapsTo (fun i ↦ (w (i,a),w (i,b))) univ E := fun i _ ↦
      ⟨w ∘ Prod.mk i, hw i,fun j ↦ (hf (i,j)).trans (ht j),rfl,rfl⟩
    have h := encard_le_encard_of_injOn mem hi.injOn; rw [size] at h
    exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self K : (K:ℕ∞) < K+1) h
  · intro h; have le : (Set.univ : Set (Sample K)).encard ≤ E.encard := size ▸ Order.add_one_le_of_lt h
    obtain ⟨p,hp,hi⟩ := (Set.finite_univ : (Set.univ : Set (Sample K)).Finite).exists_injOn_of_encard_le le
    choose u hu ht ha hb using fun i ↦ hp (Set.mem_univ i)
    refine ⟨fun s ↦ u s.1 s.2,⟨hu,fun s ↦ (ht s.1 s.2).trans (ht 0 s.2).symm,?_⟩,ht 0⟩
    intro i j e; apply hi (mem_univ i) (mem_univ j)
    exact (Prod.ext (ha i) (hb i)).symm.trans (e.trans (Prod.ext (ha j) (hb j)))

end Chart
end
end Audit104.RectangleIncidence
