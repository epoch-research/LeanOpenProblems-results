import Submission.MarkTemplate
import Submission.ClusterSlots
/-! # Book slots for lifting occurrences in an almost-complete blowup. -/
open SimpleGraph Finset
open scoped Classical
namespace Erdos713.MarkLift
open Erdos713.Mark
variable {U I W V : Type*} {ends : I → Bool → U}

def owner (ends : I → Bool → U) : Center U I → U
  | .unary u => u
  | .binary i s _ => ends i s

/-- Location of each core label in a cluster, given places for logical masters and satellites. -/
def loc (ends : I → Bool → U) (a : U → W) (sat : Center U I → W) : Core U I → W
  | .head u => a u
  | .tip u => sat (.unary u)
  | .anchor i s => a (ends i s)
  | .wit i s z => sat (.binary i s z)

/-- A page is either charged to its satellite or its logical cluster. -/
abbrev Slot (U I : Type*) (d : ℕ) := (c : Center U I) × Fin (pages d c)

def allot (d : ℕ) := d * 96 / 100

def store (d : ℕ) (p : Slot U I d) := if p.2.val < allot d then p.1.tip else p.1.root

def opp (d : ℕ) (p : Slot U I d) := if p.2.val < allot d then p.1.root else p.1.tip

private theorem rootLoc {a : U → W} {sat : Center U I → W} (c : Center U I) :
    loc ends a sat c.root = a (owner ends c) := by cases c <;> rfl

private theorem tipLoc {a : U → W} {sat : Center U I → W} (c : Center U I) :
    loc ends a sat c.tip = sat c := by cases c <;> rfl

lemma label_store (d : ℕ) (p : Slot U I d) (a : U → W) (sat : Center U I → W) :
    loc ends a sat (store d p) = ClusterSlots.place (pages d) (allot d) sat
      (fun c ↦ a (owner ends c)) p := by
  by_cases h : p.2.val < allot d <;> simp [store,ClusterSlots.place,h,tipLoc,rootLoc]

private theorem allot_le (d : ℕ) (c : Center U I) : allot d ≤ pages d c := by
  cases c <;> simp only [allot,pages] <;> omega

/-- We encode the bounded incidence degree by a direct finite fiber bound on the binary
centers; there are exactly two per incident half-edge. -/
def PortCap [DecidableEq I] [DecidableEq U] [Fintype I] [Fintype U] (ends : I → Bool → U) : Prop :=
  ∀ u : U, #{c : Center U I | owner ends c = u ∧ c ≠ .unary u} ≤ 8

/-- Uniform `.96d` maximum store-load, when each master is incident to at most four edges. -/
theorem stores_le [DecidableEq I] [DecidableEq U] [Fintype I] [Fintype U] (hcap : PortCap ends)
    (a : U ↪ W) (sat : Center U I ↪ W) (hdisj : ∀c u,sat c ≠ a u)
    {d : ℕ} (hd : 200 ≤ d) (w : W) :
    #{p : Slot U I d | loc ends a sat (store d p) = w} ≤ allot d := by
  classical
  simp_rw [label_store]
  rw [ClusterSlots.load_eq _ _ _ _ (allot_le d)]
  by_cases ha : ∃ u, a u = w
  · obtain ⟨u,rfl⟩ := ha
    simp only [hdisj, ↓reduceIte, sum_const_zero, zero_add, a.injective.eq_iff]
    let B : Finset (Center U I) := univ.filter fun c ↦ owner ends c = u ∧ c ≠ .unary u
    have inB (c : Center U I) : c ∈ B ↔ owner ends c = u ∧ c ≠ .unary u :=
      ⟨fun h ↦ (mem_filter.mp h).2, fun h ↦ mem_filter.mpr ⟨mem_univ _,h⟩⟩
    have hb : #B ≤ 8 := hcap u
    have hsum : (∑ c : Center U I, if owner ends c = u then pages d c - allot d else 0) =
        (d+d/2+1-allot d) + #B*(d-allot d) := by
      calc
        _ = ∑ c : Center U I,
            ((if c = .unary u then d+d/2+1-allot d else 0) +
              (if c ∈ B then d-allot d else 0)) := by
          refine sum_congr rfl fun c _ ↦ ?_
          simp only [inB]
          cases c with
          | unary a =>
            by_cases h : a = u <;> simp [pages,owner,h]
          | binary i t z =>
            by_cases h : ends i t = u <;> simp [pages,owner,h]
        _ = _ := by simp [sum_add_distrib]
    rw [hsum]
    have hm := Nat.mul_le_mul_right (d - allot d) hb
    unfold allot at *
    omega
  · have hna (u : U) : a u ≠ w := fun h ↦ ha ⟨u,h⟩
    simp only [hna, ↓reduceIte, sum_const_zero, add_zero]
    by_cases hs : ∃ c, sat c = w
    · obtain ⟨c,rfl⟩ := hs
      simp [sat.injective.eq_iff]
    · have hnc (c : Center U I) : sat c ≠ w := fun h ↦ hs ⟨c,h⟩
      simp [hnc]

/-- All the incidences needed between the finitely many core representatives. -/
def coreGraph (ends : I → Bool → U) : SimpleGraph (Core U I) :=
  (H ends 0).comap Sum.inl

lemma core_locs {Q : SimpleGraph W} (a : U → W) (sat : Center U I → W)
    (hadj : ∀ i, Q.Adj (a (ends i false)) (a (ends i true)))
    (hsat : ∀c, Q.Adj (a (owner ends c)) (sat c))
    {x y : Core U I} (hxy : (coreGraph ends).Adj x y) :
    Q.Adj (loc ends a sat x) (loc ends a sat y) := by
  have arc {x y : Core U I} (h : Arc ends 0 (.inl x) (.inl y)) :
      Q.Adj (loc ends a sat x) (loc ends a sat y) := by
    cases h with
    | mark c => rw [rootLoc,tipLoc]; exact hsat c
    | inc i s z => exact hsat (.binary i s z)
    | matching i => exact hadj i
  exact hxy.2.elim arc (fun h ↦ (arc h).symm)

lemma marked_adj (c : Center U I) : (coreGraph ends).Adj c.root c.tip :=
  (Arc.mark (ends:=ends) (d:=0) c).adj

lemma store_adj (d : ℕ) (p : Slot U I d) : (coreGraph ends).Adj (store d p) (opp d p) := by
  by_cases h : p.2.val < allot d
  · simpa [store,opp,h] using (marked_adj (ends:=ends) p.1).symm
  · simpa [store,opp,h] using (marked_adj (ends:=ends) p.1)

private def petTag (d : ℕ) (p : Petal U I d) : Slot U I d × Bool :=
  (⟨p.1,p.2.1⟩, if p.2.1.val < allot d then p.2.2 else !p.2.2)

private lemma petTag_inj (d : ℕ) : Function.Injective (petTag (U:=U) (I:=I) d) := by
  rintro ⟨c,j,s⟩ ⟨e,k,t⟩ he
  have hfst := congrArg Prod.fst he
  change (Sigma.mk c j : Slot U I d) = ⟨e,k⟩ at hfst
  cases hfst
  have hs := congrArg Prod.snd he
  by_cases h : j.val < allot d <;> simpa [petTag,h] using hs

/-- Assemble core representatives and the globally disjoint page labels. In this
interface `b (p,false)` is the stored clone of `a (store d p)` and `b (p,true)` is
the fresh common neighbor that completes the page. -/
def assemble {G : SimpleGraph V} (d : ℕ) (a : Core U I ↪ V) (b : Slot U I d × Bool ↪ V)
    (hdisj : ∀i j, a i ≠ b j)
    (hcore : ∀{x y}, (coreGraph ends).Adj x y → G.Adj (a x) (a y))
    (hpath : ∀p, G.Adj (a (store d p)) (b (p,true)) ∧ G.Adj (b (p,true)) (b (p,false)) ∧
          G.Adj (b (p,false)) (a (opp d p))) : (H ends d).Copy G := by
  let e : Petal U I d ↪ V := ⟨fun p ↦ b (petTag d p),b.injective.comp (petTag_inj d)⟩
  apply Mark.copy a e (fun i p ↦ hdisj i (petTag d p)) (fun c ↦ hcore (marked_adj c))
  · exact fun i s z ↦ hcore (show (coreGraph ends).Adj _ _ from
       (Arc.inc (ends:=ends) (d:=0) i s z).adj)
  · exact fun i ↦ hcore (show (coreGraph ends).Adj _ _ from (Arc.matching (ends:=ends) (d:=0) i).adj)
  · intro c j
    obtain ⟨h1,h2,h3⟩ := hpath ⟨c,j⟩
    by_cases h : j.val < allot d
    · simp [store,opp,h] at h1 h3
      simpa [e,petTag,h] using And.intro h3.symm ⟨h2.symm,h1.symm⟩
    · simp [store,opp,h] at h1 h3
      simpa [e,petTag,h] using And.intro h1 ⟨h2,h3⟩

end Erdos713.MarkLift
