import Submission.HeavyMain
import Submission.Regular
import Submission.UpperStep
import Submission.MarkLower

/-!
# Realisation of the rational exponents

Start with a single rooted edge, whose powers are stars. From a presented power with marked
private vertices and edge indices of sizes `a,b`, form the `h`-subdivision and attach a common
neighbor to each old side. The marked counts become `(a + h*b, (h+1)*b + a)`. The heavy-path
and spread lemmas give the matching upper bound and the marked-vertex lower bound applies
uniformly at sufficiently large multiplicity. The parameter step reaches every positive coprime
pair `a ≤ b`.
-/

namespace Erdos571.Realize
open Template Function SimpleGraph Fintype Filter

/-- The `t`-leaf star, considered as a power with one root. -/
private def seed (t : ℕ) : Model (Unit ⊕ Fin t) (Fin t) where
  left _ := .inl ()
  right := Sum.inr
  side := Sum.isRight
  side_left _ := rfl
  side_right _ := rfl
  simple := by intro e f z; exact Sum.inr.inj (congrArg Prod.snd z)

private theorem seed_rigid (t : ℕ) : (seed t).Rigid := by
  intro c hc
  by_cases q : c (.inl ()) = false
  · left
    rintro (⟨⟩|j)
    · exact q
    · have h : c (.inl ()) ≠ c (.inr j) := hc j
      simpa [q,seed] using h
  · right
    have q' : c (.inl ()) = true := Bool.eq_true_of_not_eq_false q
    rintro (⟨⟩|j)
    · exact q'
    · have h : c (.inl ()) ≠ c (.inr j) := hc j
      simpa [q',seed] using h

private def seed_marks (t : ℕ) : Marks (seed t) Unit Unit Unit t where
  vertex := ⟨Sum.map id Prod.fst, Sum.map_injective.mpr ⟨injective_id, fun ⟨i,⟨⟩⟩ ⟨j,⟨⟩⟩ hij => by
    simpa using hij⟩⟩
  edge := ⟨Prod.fst, fun ⟨i,⟨⟩⟩ ⟨j,⟨⟩⟩ hij => by simpa using hij⟩
  left_on _ _ := ⟨.inl (),rfl⟩
  right_on _ _ := ⟨.inr (),rfl⟩

private theorem seed_sub_of_degree {t : ℕ} {W : Type} [Fintype W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (v : W) (hv : t ≤ G.degree v) : (seed t).graph ⊑ G := by
  classical
  obtain ⟨e⟩ : Nonempty (Fin t ↪ G.neighborSet v) :=
    Embedding.nonempty_of_card_le (by simpa only [card_fin, card_neighborSet_eq_degree] using hv)
  let f : Unit ⊕ Fin t → W := Sum.elim (fun _ => v) (fun i => (e i).1)
  refine ⟨⟨⟨f, ?_⟩, ?_⟩⟩
  · intro a b h
    rcases h.2 with ⟨i,rfl,rfl⟩ | ⟨i,rfl,rfl⟩
    · exact (e i).2
    · exact ((e i).2 : G.Adj v _).symm
  · rintro (⟨⟩|i) (⟨⟩|j) h
    · rfl
    · exact ((e j).2.ne h).elim
    · exact ((e i).2.ne h.symm).elim
    · exact congrArg Sum.inr (e.injective (Subtype.ext h))

private theorem seed_upper (t : ℕ) : (seed t).Upper 1 1 := by
  classical
  apply Asymptotics.IsBigO.of_bound (t : ℝ)
  apply Eventually.of_forall
  intro n
  have hg : extremalNumber (card (Fin n)) (seed t).graph ≤ t*n := by
    apply (extremalNumber_le_iff _ _).mpr
    intro G _ free
    have hd (v : Fin n) : G.degree v ≤ t := by
      by_contra! q; exact free (seed_sub_of_degree G v q.le)
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun v _ => hd v)
    rw [G.sum_degrees_eq_twice_card_edges] at hs
    simp only [Finset.sum_const, Finset.card_univ, card_fin, smul_eq_mul] at hs
    rw [Nat.mul_comm]; omega
  simp only [card_fin] at hg
  norm_num only [Nat.cast_one, div_one, sub_self, show (2:ℝ)-1=1 by norm_num,
    Real.rpow_one, Real.norm_natCast]
  exact_mod_cast hg

/-- A whole family of models, indexed by multiplicity, with uniform marked types but not
necessarily a uniform upper-bound constant. -/
private def Family (a b : ℕ) : Prop :=
  ∃ (R A B : Type) (_ : Fintype R) (_ : Fintype A) (_ : Fintype B),
    card A = a ∧ card B = b ∧ ∀ t : ℕ, 0 < t →
    ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (F : Model V E),
      Nonempty E ∧ Nonempty (Marks F R A B t) ∧ F.Rigid ∧ F.Upper a b

private theorem family_seed : Family 1 1 := by
  refine ⟨Unit,Unit,Unit,inferInstance,inferInstance,inferInstance,card_unique,card_unique,?_⟩
  intro t ht
  exact ⟨Unit ⊕ Fin t,Fin t,inferInstance,inferInstance,seed t,⟨⟨0,ht⟩⟩,⟨seed_marks t⟩,
    seed_rigid t,seed_upper t⟩

private theorem family_child (a b h : ℕ) (ha : 0 < a) (hab : a ≤ b) :
    Family a b → Family (a+h*b) ((h+1)*b+a) := by
  rintro ⟨R, A, B, _, _, _, hA, hB, all⟩
  refine ⟨Bool ⊕ R,A ⊕ B × Fin h,(B × Fin (h+1)) ⊕ A,inferInstance,inferInstance,inferInstance,
    by simp [hA,hB,Nat.mul_comm], by simp [hA,hB,Nat.mul_comm], ?_⟩
  intro t ht
  obtain ⟨V,E,_,_,F,_,⟨M⟩,hr,hu⟩ := all t ht
  refine ⟨ChildV V E h, ChildE V E h, inferInstance, inferInstance, F.child h, ?_, ⟨M.child h⟩,
    F.child_rigid h, ?_⟩
  · exact (inferInstance : Nonempty E).map (fun e => Sum.inr (e,0))
  · exact F.upper_child_of h ha hab Heavy.heavy_main
      (Regular.isBigO_extremalNumber_of_almost_regular _) hr hu

/-- Realisation at a given reduced pair. -/
private theorem family_theta (a b : ℕ) (ha : 0<a) (hab : a≤b) (hfam : Family a b) :
    ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
      Asymptotics.IsTheta atTop (fun n : ℕ => (extremalNumber n G : ℝ))
        (fun n : ℕ => (n : ℝ) ^ (2-(a : ℝ)/b)) := by
  classical
  obtain ⟨R,A,B,_,_,_,rfl,rfl,f⟩ := hfam
  obtain ⟨t₀, lower⟩ := Marks.uniform_lower R A B ha hab
  obtain ⟨V,E,_,_,F,_,⟨M⟩,_,hu⟩ := f (t₀+1) (by omega)
  let e := equivFin V
  refine ⟨card V, F.graph.map e, F.bipartite.map e.toEmbedding, ?_⟩
  have eqn (n : ℕ) : extremalNumber n (F.graph.map e) = extremalNumber n F.graph :=
    (extremalNumber_congr_right (Iso.map e F.graph)).symm
  simp only [eqn]
  exact ⟨hu, lower _ (by omega) F M⟩

theorem rational (α : ℚ) (ha : 1 ≤ α) (hb : α < 2) :
    ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
      Asymptotics.IsTheta atTop (fun n : ℕ => (extremalNumber n G : ℝ))
        (fun n : ℕ => (n : ℝ) ^ (α : ℝ)) := by
  obtain ⟨a,b,hpos,hbpos,hle,hc,heq⟩ := Parameters.exists_coprime_parameters α ha hb
  rw [heq]
  apply family_theta a b hpos hle
  exact Parameters.coprime_pairs Family family_seed (fun m p h hm hmp _ => family_child m p h hm hmp)
    b hbpos a hpos hle hc

end Erdos571.Realize
