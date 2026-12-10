import Submission.Proof.PatchRank29
import Submission.Proof.PolarScreenMask24

/-! .                                                                    

                                                                                     
                                                                                           
                                                                                       
                                                                                            
                                                                   
-/

open Set Finset MvPolynomial
open scoped Classical Topology
noncomputable section
namespace Erdos1083.RegularScreen29
open Strat Strat.Block Safe26 Polar24.SplitScreen

variable {n m D F s δ θ : ℕ} {A B : Type*}

/-- .                                                                                       
                                                                          -/
structure Shore (A B : Type*) (n D : ℕ) where
  b : Block (Fin n) ℝ
  U : Set (Pt n)
  nonempty : U.Nonempty
  regular : ∀ x ∈ U, b.PatchAt (RingHom.id ℝ) U x
  guard : b.guardedComplexity ≤ D
  p : A → Pt n
  Q : B → Finset (Poly n)
  degree : ∀ y, ∀ q ∈ Q y, q.totalDegree ≤ D

namespace Shore
variable (X : Shore A B n D)

abbrev h := n-X.b.k
def fiber (v : B) := X.U ∩ queryZeros (X.Q v) (RingHom.id ℝ)
def t (v : B) := min (X.h-1) (RealRank.dim (X.fiber v))
def full (u : A) (v : B) := X.b.ZeroGerm (X.Q v) (RingHom.id ℝ) (X.p u)

theorem injective : Function.Injective X.b.col := (X.regular _ X.nonempty.choose_spec).1.injective

def free : Fin X.h ↪ Fin n := X.b.freeEmbedding X.injective

theorem range_free : Set.range X.free = (Set.range X.b.col)ᶜ := X.b.range_freeEmbedding _

def loc (u : A) : Pt X.h := X.p u ∘ X.free

theorem dim_U : RealRank.dim X.U = X.h := le_antisymm
  (X.b.dim_le_of_subset_regLocus _ fun x hx => (X.regular x hx).1)
  (X.regular _ X.nonempty.choose_spec).projGE.dim_le

theorem ge_of_mem {u : A} {v : B} (hz : X.p u ∈ X.fiber v) : ProjGE (X.fiber v) (X.t v) :=
  projGE_iff.mpr ⟨⟨_,hz⟩, min_le_right ..⟩

/-- .                                                                                  
                                                   -/
theorem pos_of_proper {u : A} {v : B} (hz : X.p u ∈ X.fiber v) (hn : ¬X.full u v) :
    0 < X.h := by
  obtain ⟨_,_,c⟩ := X.b.cutDescription_finset (X.Q v) (RingHom.id ℝ) X.guard (X.degree v)
  obtain ⟨_,hm,_⟩ := c.proper_patch (X.regular (X.p u) hz.1) hz.2 hn
  have hr := c.rank _ hm
  simp only [Fintype.card_fin] at hr
  unfold h
  omega

theorem t_lt {u : A} {v : B} (hz : X.p u ∈ X.fiber v) (hn : ¬X.full u v) : X.t v < X.h :=
  (min_le_left ..).trans_lt (Nat.sub_lt (X.pos_of_proper hz hn) Nat.one_pos)

theorem t_le (v : B) : X.t v ≤ RealRank.dim (X.fiber v) := min_le_right ..

/-- .                                                                       -/
def relationPrice (n D : ℕ) := (range (n+1)).sup fun r => properProbeBound n r (max 1 D)

/-- .                                                                                        
                                                                                     -/
theorem relations {I : Type*} (E : Finset I) (src : I → A) (dst : I → B)
    (hs : ∀ z ∈ E, X.p (src z) ∈ X.fiber (dst z) ∧ ¬X.full (src z) (dst z)) (v : B) :
    Relations (probe E src dst X.loc v) (X.t v) (relationPrice n D) := by
  have hd : n-X.b.k ≤ X.t v+1 ∨ ProjLE (X.fiber v) (X.t v) := by
    by_cases h : X.h-1 ≤ RealRank.dim (X.fiber v)
    · left; rw [t,min_eq_left h]; change X.h ≤ _; omega
    · right; rw [t,min_eq_right (le_of_not_ge h)]; exact projLE_of_dim_le le_rfl
  have hpoint (x) (hx : x ∈ probe E src dst X.loc v) :
      ∃ y, X.b.PatchAt (RingHom.id ℝ) X.U y ∧ y ∈ queryZeros (X.Q v) (RingHom.id ℝ) ∧
        ¬X.b.ZeroGerm (X.Q v) (RingHom.id ℝ) y ∧ x = y ∘ X.free := by
    obtain ⟨z,hm,rfl⟩ := mem_image.mp hx
    obtain ⟨hE,hv⟩ := mem_filter.mp hm
    subst v
    obtain ⟨hy,hp⟩ := hs z hE
    exact ⟨X.p (src z),X.regular _ hy.1,hy.2,hp,rfl⟩
  have rel := X.b.proper_coordinateRelations (RingHom.id ℝ) X.guard X.U (X.Q v) (X.degree v)
    X.free hd _ hpoint
  have hb : X.t v < n+1 := by
    have ht := (min_le_left (X.h-1) (RealRank.dim (X.fiber v))).trans (Nat.sub_le X.h 1)
    exact Nat.lt_succ_of_le (ht.trans (Nat.sub_le n X.b.k))
  intro f
  obtain ⟨q,hn,hq,hv⟩ := rel f
  exact ⟨q,hn,hq.trans (le_sup (f := fun r => properProbeBound n r (max 1 D)) (mem_range.mpr hb)),hv⟩

/-- .                                                                          -/
def wall (g : Poly X.h) : Set (Pt n) := X.U ∩ {x | eval (x ∘ X.free) g = 0}

@[simp] theorem mem_wall {g : Poly X.h} {x : Pt n} : x ∈ X.wall g ↔ x ∈ X.U ∧ eval (x ∘ X.free) g = 0 := Iff.rfl

theorem wall_dim {g : Poly X.h} (hn : g ≠ 0) (he : (X.wall g).Nonempty) : RealRank.dim (X.wall g) < X.h := by
  let Q : Finset (Poly n) := {rename X.free g}
  have eq : X.wall g = X.U ∩ queryZeros Q (RingHom.id ℝ) := by
    ext x; simp [Q,wall,queryZeros,eval₂_id,eval_rename]
  rw [eq] at he ⊢
  refine X.b.dim_lt_of_everywhere_proper (RingHom.id ℝ) Q (fun x hx => (X.regular x hx).1) he ?_
  intro x hx
  exact X.b.not_zeroGerm_rename_of_map_ne_zero _ (X.regular x hx).1 X.free X.range_free g ((map_ne_zero_iff _ (MvPolynomial.map_injective _ Function.injective_id)).mpr hn)

theorem wall_format {C M : ℕ} (hf : RQE.HasFormat (RingHom.id ℝ) X.U C)
    (g : Poly X.h) (hg : g.totalDegree ≤ M) : RQE.HasFormat (RingHom.id ℝ) (X.wall g) (max (C+1) M) := by
  obtain ⟨T,hT⟩ := hf
  let q := rename X.free g
  have hq : q.totalDegree ≤ M := (totalDegree_rename_le ..).trans hg
  refine ⟨insert q T, ⟨(card_insert_le ..).trans (by have := hT.card_le; omega), ?_, ?_⟩⟩
  · intro p hp
    rcases mem_insert.mp hp with rfl | hp
    · exact hq.trans (le_max_right ..)
    · exact (hT.degree_le p hp).trans (by omega)
  · intro x y hm
    have hc := hT.controls x y fun p hp => hm p (mem_insert_of_mem hp)
    have hs := hm q (mem_insert_self ..)
    have h0 : eval (x ∘ X.free) g = 0 ↔ eval (y ∘ X.free) g = 0 := by
      simpa [q,eval₂_rename,eval₂_id] using Iff.of_eq (congrArg (· = (0 : SignType)) hs)
    exact and_congr hc h0

end Shore

/-- .                                              -/
def residual (X : Shore A B n D) (Y : Shore B A m F) (E : Finset (A × B)) :=
  E.filter fun z => ¬X.full z.1 z.2 ∧ ¬Y.full z.2 z.1

/-- .                                                                                        
                                                                                             -/
def screen (mode : Mode) (X : Shore A B n D) (Y : Shore B A m F) (E : Finset (A × B))
    (hs : ∀ z ∈ E, X.p z.1 ∈ X.fiber z.2 ∧ Y.p z.2 ∈ Y.fiber z.1)
    (ha : ∀ z ∈ E, RealRank.dim (X.fiber z.2) ≤ s-1-θ ∧ RealRank.dim (Y.fiber z.1) ≤ s-1-δ) :
    Mask A B mode s X.h Y.h δ θ where
  E := residual X Y E
  tx := X.t
  ty := Y.t
  bounds := by
    intro z hz
    obtain ⟨hm,hp,hq⟩ := mem_filter.mp hz
    exact ⟨⟨X.t_lt (hs z hm).1 hp, (X.t_le z.2).trans (ha z hm).1⟩,
      Y.t_lt (hs z hm).2 hq, (Y.t_le z.1).trans (ha z hm).2⟩

section Screen
variable (mode : Mode) (X : Shore A B n D) (Y : Shore B A m F) (E : Finset (A × B))
    (hs : ∀ z ∈ E, X.p z.1 ∈ X.fiber z.2 ∧ Y.p z.2 ∈ Y.fiber z.1)
    (ha : ∀ z ∈ E, RealRank.dim (X.fiber z.2) ≤ s-1-θ ∧ RealRank.dim (Y.fiber z.1) ≤ s-1-δ)
local notation "M" => screen mode X Y E hs ha

theorem highCol_geometry {z} (hz : z ∈ (M).highCol) : z ∈ E ∧
    Exceptional mode s X.h Y.h θ (X.t z.2) ∧ ProjGE (X.fiber z.2) (X.t z.2) := by
  have he := (mem_filter.mp ((M).mem_highCol.mp hz).1).1
  exact ⟨he,(M).exceptional_col hz,X.ge_of_mem (hs z he).1⟩

theorem highRow_geometry {z} (hz : z ∈ (M).highRow) : z ∈ E ∧
    Exceptional mode.rev s Y.h X.h δ (Y.t z.1) ∧ ProjGE (Y.fiber z.1) (Y.t z.1) := by
  have he := (mem_filter.mp ((M).mem_highRow.mp hz).1).1
  exact ⟨he,(M).exceptional_row hz,Y.ge_of_mem (hs z he).2⟩

theorem screen_low :
    (∀ v, Relations (probe (M).low Prod.fst Prod.snd X.loc v) (cap mode s X.h Y.h θ) (Shore.relationPrice n D)) ∧
    (∀ u, Relations (probe (M).low Prod.snd Prod.fst Y.loc u) (cap mode.rev s Y.h X.h δ) (Shore.relationPrice m F)) := by
  apply (M).low_relations
  · exact fun z _ => X.relations (M).E Prod.fst Prod.snd (fun z hz =>
      ⟨(hs z (mem_filter.mp hz).1).1,(mem_filter.mp hz).2.1⟩) z.2
  · exact fun z _ => Y.relations (M).E Prod.snd Prod.fst (fun z hz =>
      ⟨(hs z (mem_filter.mp hz).1).2,(mem_filter.mp hz).2.2⟩) z.1

end Screen

end Erdos1083.RegularScreen29
end
