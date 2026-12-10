import Submission.Erdos713.HubTemplate

/-! Projection from a uniform blowup forces the original incidence pattern. -/

namespace E713
namespace Pattern

/-- A C4-free host, expressed in terms of common neighbors. -/
def UniqueJoin {W : Type*} (B : SimpleGraph W) : Prop :=
  ∀ ⦃a b p q : W⦄, a ≠ b → B.Adj a p → B.Adj a q → B.Adj b p → B.Adj b q → p = q

/-- The uniform blowup; each fibre has exactly `t` labels. -/
def clones {W : Type*} (B : SimpleGraph W) (t : ℕ) : SimpleGraph (W × Fin t) := B.comap Prod.fst

variable {W : Type*} {B : SimpleGraph W} {t : ℕ}

theorem square_folds (hB : UniqueJoin B) {x y p q : W} (hxy : B.Adj x y)
    (hxp : B.Adj x p) (hpq : B.Adj p q) (hqy : B.Adj q y) : x = q ∨ y = p := by
  by_cases h : x = q
  · exact .inl h
  · exact .inr (hB h hxy hxp hqy hpq.symm)

private theorem cap_fibers {A I J : Type*} [Fintype I] [Fintype J]
    (f : A → W × Fin t) (hf : Function.Injective f) (p : I → A) (hp : Function.Injective p)
    (S : J → W) (h : ∀ i, ∃ j, (f (p i)).1 = S j) : Fintype.card I ≤ Fintype.card J * t := by
  classical
  choose j hj using h
  let g (i : I) : J × Fin t := (j i, (f (p i)).2)
  have hg : Function.Injective g := by
    intro a b h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    apply hp; apply hf; apply Prod.ext
    · exact (hj a).trans <| (congrArg S h₁).trans (hj b).symm
    · exact h₂
  simpa using Fintype.card_le_of_injective g hg

variable {F : Pattern} {k : ℕ}

namespace Capacity

variable (f : SimpleGraph.Copy (F.graph k t) (clones B t))

private def P (c : Core F k) : W := (f (.core c)).1

private theorem send {x y : Vertex F k t} (h : Arc F k t x y) : B.Adj (f x).1 (f y).1 :=
  f.toHom.map_rel' h.adj

private theorem choose_point (hB : UniqueJoin B) (b : Book F k) (i : Fin (b.length t)) :
    ∃ s, (f (.ear b i s)).1 = P f b.left ∨ (f (.ear b i s)).1 = P f b.right := by
  rcases square_folds hB (send f (.book b)) (send f (.earL b i)) (send f (.earM b i))
    (send f (.earR b i)) with h|h
  · exact ⟨true, .inl h.symm⟩
  · exact ⟨false, .inr h.symm⟩

private theorem ear_sep {A : Type*} {tag : A → Book F k} {idx : ∀ i, Fin ((tag i).length t)}
    (h : Function.Injective (fun i => (⟨tag i, idx i⟩ : Σ b : Book F k, Fin (b.length t))))
    (sign : A → Bool) : Function.Injective (fun i => Vertex.ear (tag i) (idx i) (sign i)) := by
  intro a b he
  apply h
  have hx := congrArg (fun v : Vertex F k t => match v with
    | .ear t j _ => some (⟨t,j⟩ : Σ t : Book F k, Fin (t.length _))
    | _ => none) he
  exact Option.some.inj hx

private theorem slots {I J : Type*} [Fintype I] [Fintype J]
    (tag : I → Book F k) (idx : ∀ i, Fin ((tag i).length t))
    (h : Function.Injective (fun i => (⟨tag i, idx i⟩ : Σ b : Book F k, Fin (b.length t))))
    (S : J → W) (hL : ∀ i, ∃ j, P f (tag i).left = S j)
    (hR : ∀ i, ∃ j, P f (tag i).right = S j) (hB : UniqueJoin B) :
    Fintype.card I ≤ Fintype.card J * t := by
  classical
  choose sign hs using (fun i => choose_point f hB (tag i) (idx i))
  refine cap_fibers f f.injective _ (ear_sep h sign) S ?_
  intro i
  rcases hs i with ha|ha
  · exact (hL i).imp fun _ hj => ha.trans hj
  · exact (hR i).imp fun _ hj => ha.trans hj

private theorem wing_ne (hB : UniqueJoin B) (e : F.IEdge) (j : Fin k) :
    P f (.atCell e j (.wing false)) ≠ P f (.atCell e j (.wing true)) := by
  classical
  intro hw
  let tag (i : Bool × Fin (t+1)) : Book F k := .tester e j i.1
  let idx (i : Bool × Fin (t+1)) : Fin ((tag i).length t) := i.2
  let S (b : Bool) := if b then P f (.atCell e j (.wing true)) else P f (.atCell e j .center)
  have h := slots f tag idx (by
    rintro ⟨a,i⟩ ⟨b,i'⟩ he
    have hab : a=b := by
      have ht := congrArg Sigma.fst he
      simpa [tag] using ht
    subst b
    simp only [Prod.mk.injEq, true_and]
    apply Fin.ext
    exact congrArg (fun a : (Σ b : Book F k, Fin (b.length t)) => a.2.val) he) S (by intro i; exact ⟨false,rfl⟩) (by
      rintro ⟨b,i⟩; exact ⟨true, by cases b <;> first | exact hw | rfl⟩) hB
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] at h
  omega

private theorem old_eq_new (hB : UniqueJoin B) (e : F.IEdge) (j : Fin k) :
    P f (.prev e j) = P f (.atCell e j .value) :=
  hB (wing_ne f hB e j) (send f (.oldWing e j false)).symm (send f (.newWing e j false)).symm
    (send f (.oldWing e j true)).symm (send f (.newWing e j true)).symm

private theorem val_eq (hB : UniqueJoin B) (e : F.IEdge) (x : ℕ) (hx : x < k) :
    P f (.atCell e ⟨x,hx⟩ .value) = P f (.role (.inr (F.right e))) := by
  induction x with
  | zero => exact (old_eq_new f hB e ⟨0,hx⟩).symm
  | succ x ih =>
    exact (old_eq_new f hB e ⟨x+1,hx⟩).symm.trans (ih (by omega))

private theorem last_eq (hB : UniqueJoin B) (e : F.IEdge) :
    P f (.last k e) = P f (.role (.inr (F.right e))) := by
  unfold Core.last
  split
  · rfl
  · apply val_eq f hB

private theorem role_inj (hB : UniqueJoin B) : Function.Injective (fun r : F.Role => P f (.role r)) := by
  classical
  intro a b hab; by_contra h
  let σ (z : Bool) := if z then a else b
  have hσ : Function.Injective σ := by
    rintro (_|_) (_|_) he <;> simp_all [σ]
  let tag (i : Bool × Fin ((8*t)/5+1)) : Book F k := .role (σ i.1)
  let idx (i : Bool × Fin ((8*t)/5+1)) : Fin ((tag i).length t) := i.2
  let S (q : Option Bool) := q.elim (P f (.role a)) fun q => P f (.mate (σ q))
  have hh := slots f tag idx (by
    rintro ⟨a,i⟩ ⟨b,i'⟩ he
    have hab' : a=b := by
      apply hσ
      have ht := congrArg Sigma.fst he
      simpa [tag] using ht
    subst b
    simp only [Prod.mk.injEq, true_and]
    apply Fin.ext
    exact congrArg (fun a : (Σ b : Book F k, Fin (b.length t)) => a.2.val) he) S (by
      rintro ⟨z,i⟩; exact ⟨none, by cases z <;> first | exact hab.symm | rfl⟩) (by
      intro i; exact ⟨some i.1,rfl⟩) hB
  simp [Fintype.card_prod, Fintype.card_option] at hh
  omega

include f in
/-- Projecting a decorated configuration through a clone cover gives a copy of the original
incidence pattern in every base with unique pairwise joins. -/
theorem occurs_of_copy (hB : UniqueJoin B) : F.Occurs B := by
  refine ⟨_, role_inj f hB, ?_⟩
  intro e
  have h : B.Adj (P f (.last k e)) (P f (.role (.inl (F.left e)))) := send f (.cross e)
  rw [last_eq f hB e] at h
  exact h.symm

end Capacity
end Pattern
end E713
