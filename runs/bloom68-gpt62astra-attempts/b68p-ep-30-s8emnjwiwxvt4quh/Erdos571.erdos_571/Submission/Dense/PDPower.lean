import Submission.Dense.PDPage
import Submission.Dense.PDJoin
import Submission.Algebraic.BCFold

/-! The trimmed rooted power embeds in the *full* attachment of the old
ordinary power. The root indexing does not depend on the power index. -/
namespace PP.PD
open BC SimpleGraph
noncomputable section
open Classical
variable {r R a : ℕ} {Z : Type} (e : Fin r ⊕ Z ≃ Fin R)

@[simp] theorem slot_old {t : ℕ} (i : Fin t) (v : Vertex r a) : slot i (old e v)=old e (slot i v) := by cases v <;> rfl
@[simp] theorem slot_fresh {t : ℕ} (i : Fin t) (b : Z) : slot (a:=a) i (fresh e b)=fresh e b := rfl

def slotCopy (T : SimpleGraph (Vertex r a)) {t : ℕ} (i : Fin t) : Copy T (power T t) :=
  ⟨⟨slot i,fun {u v} h => ⟨i,u,v,h,rfl,rfl⟩⟩,(slot i).injective⟩

theorem slot_surjective {t : ℕ} (ht : 0 < t) (w : Vertex r (t*a)) : ∃ i : Fin t, ∃ v, slot i v=w := by
  cases w with
  | inl k => exact ⟨⟨0,ht⟩,.inl k,rfl⟩
  | inr k => obtain ⟨⟨i,n⟩,rfl⟩ := finProdFinEquiv.surjective k; exact ⟨i,.inr n,rfl⟩

theorem power_connected {T : SimpleGraph (Vertex r a)} (hT : T.Connected) {t : ℕ} (ht : 0 < t) (hr : 0 < r) :
    (power T t).Connected := by
  apply (connected_iff_exists_forall_reachable _).mpr; refine ⟨.inl ⟨0,hr⟩,fun w => ?_⟩
  obtain ⟨i,v,rfl⟩ := slot_surjective ht w
  exact (hT (.inl ⟨0,hr⟩) v).map (slotCopy T i).toHom

variable {T : SimpleGraph (Vertex r a)} {c : Vertex r a → Bool} {z : Fin a → Z}
variable (shade : Z ↪ Bool) (hz : ∀ n, shade (z n)=c (.inr n))

def stepColour (c : Vertex r a → Bool) : Vertex R a → Bool := Sum.elim c (fun b => !(shade b)) ∘ decode e

@[simp] theorem decode_nonroot (n : Fin a) : decode e (Sum.inr n)=.inl (Sum.inr n) := rfl

include hz
theorem step_proper (hc : Proper T c) : Proper (step e z T) (stepColour e shade c) := by
  intro u v h
  rcases step_cases e z T h with ⟨x,y,hxy,rfl,rfl⟩|⟨n,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · simpa [stepColour] using hc hxy
  · simp [stepColour,hz]
  · simp [stepColour,hz]

/-- This is ordinary (not induced) containment. In particular we do *not*
require any edge between two new roots, or between a new and an old root,
in the graph used for the BC lower bound. -/
theorem step_power_le_join (T : SimpleGraph (Vertex r a)) (t : ℕ) :
    power (step e z T) t ⊑ join (power T t) (c ∘ foldVertex) := by
  let f : Vertex R (t*a) → Vertex r (t*a) ⊕ Bool := Sum.map id shade ∘ decode e
  have ho (i : Fin t) (v : Vertex r a) : f (slot i (old e v))=.inl (slot i v) := by simp [f]
  have hn (i : Fin t) (n : Fin a) : f (slot i (.inr n))=.inl (slot (r:=r) i (.inr n)) := ho i (.inr n)
  have hf (i : Fin t) (b : Z) : f (slot i (fresh (m:=a) e b))=.inr (shade b) := by simp [f]
  refine ⟨⟨⟨f,?_⟩,(Sum.map_injective.mpr ⟨Function.injective_id,shade.injective⟩).comp (decode_injective e)⟩⟩
  rintro _ _ ⟨i,x,y,h,rfl,rfl⟩
  rcases step_cases e z T h with ⟨x,y,hxy,rfl,rfl⟩|⟨n,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · rw [ho,ho]; exact (show (power T t).Adj _ _ from ⟨i,x,y,hxy,rfl,rfl⟩)
  · rw [hn,hf]; change c (foldVertex (slot i (.inr n)))=shade (z n); rw [fold_slot,hz]
  · rw [hn,hf]; change c (foldVertex (slot i (.inr n)))=shade (z n); rw [fold_slot,hz]

end
end PP.PD
