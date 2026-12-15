import Submission.Erdos213ModelHierarchy

/-! Full 2-adic hierarchical colourings, not just large subsets. -/
namespace Erdos213TwoColoring
open Erdos213ParityResearch Erdos213ParityGap Erdos213ModelHierarchy
open scoped EuclideanGeometry

def HasColoring {α : Type*} (S : Set α) (d : α → α → ℤ) (k C : ℕ) : Prop :=
  ∃ color : α → Fin C, ∀ a ∈ S, ∀ b ∈ S,
    color a = color b → (2 : ℤ)^k ∣ d a b

lemma HasColoring.mono_cost {α : Type*} {S : Set α} {d : α → α → ℤ}
    {k C D : ℕ} (h : HasColoring S d k C) (hCD : C ≤ D) : HasColoring S d k D := by
  obtain ⟨c,hc⟩ := h
  refine ⟨fun a => Fin.castLE hCD (c a), ?_⟩
  intro a ha b hb he
  exact hc a ha b hb ((Fin.castLE_injective hCD) he)

/-- First colour by the coarse scale 2^j, then independently colour each
fibre at the quotient scale 2^k. -/
lemma compose_colorings {α : Type*} {S : Set α} {d : α → α → ℤ} (j k n C : ℕ)
    (c : α → Fin n)
    (hc : ∀ a ∈ S, ∀ b ∈ S, c a = c b → (2 : ℤ)^j ∣ d a b)
    (hnext : ∀ r : Fin n,
      HasColoring {x | x ∈ S ∧ c x = r} (fun a b => d a b/(2 : ℤ)^j) k C) :
    HasColoring S d (k+j) (n*C) := by
  classical
  choose next hnext using hnext
  refine ⟨fun a => finProdFinEquiv (c a, next (c a) a), ?_⟩
  intro a ha b hb he
  have hpairs := finProdFinEquiv.injective he
  have heHead : c a = c b := congrArg Prod.fst hpairs
  have heTail : next (c a) a = next (c b) b := congrArg Prod.snd hpairs
  have haF : a ∈ {x | x ∈ S ∧ c x = c a} := ⟨ha,rfl⟩
  have hbF : b ∈ {x | x ∈ S ∧ c x = c a} := ⟨hb,heHead.symm⟩
  have heTail' : next (c a) a = next (c a) b := by simpa [heHead] using heTail
  exact lift_power_division (d a b) k j (hc a ha b hb heHead)
    (hnext (c a) a haF b hbF heTail')

/-- Simultaneous complete colouring hierarchy: the exceptional first level
has cost 3; for k >= 2 the cost is 2^k.  If the odd graph is triangle-free,
the binary cost 2^k holds already at every k. -/
theorem two_power_coloring_pair {α : Type*} (k : ℕ) :
    (∀ (S : Set α) (d : α → α → ℤ), Model S d → HasColoring S d k (coveringCost k)) ∧
    (∀ (S : Set α) (d : α → α → ℤ), Model S d → ¬ OddTriangle S d →
      HasColoring S d k (2^k)) := by
  classical
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have hBinary : ∀ (S : Set α) (d : α → α → ℤ), Model S d →
        ¬ OddTriangle S d → HasColoring S d k (2^k) := by
      intro S d M hntri
      cases k with
      | zero =>
        refine ⟨fun _ => 0, ?_⟩
        intro a ha b hb he
        simp
      | succ m =>
        by_cases hedge : ∃ x ∈ S, ∃ y ∈ S, Odd (d x y)
        · obtain ⟨c,hc0⟩ := gram_two_color_triangle_free S d M.gram hntri
          have hc : ∀ a ∈ S, ∀ b ∈ S, c a = c b → (2 : ℤ)^1 ∣ d a b := by
            intro a ha b hb he
            simpa using even_iff_two_dvd.mp (hc0 a ha b hb he)
          have hnext : ∀ r : Fin 2,
              HasColoring {x | x ∈ S ∧ c x = r} (fun a b => d a b/(2 : ℤ)^1) m (2^m) := by
            intro r
            let T : Set α := {x | x ∈ S ∧ c x = r}
            have hTS : T ⊆ S := fun _ hx => hx.1
            have hdivT : ∀ a ∈ T, ∀ b ∈ T, (2 : ℤ) ∣ d a b := by
              intro a ha b hb
              exact even_iff_two_dvd.mp (hc0 a ha.1 b hb.1 (ha.2.trans hb.2.symm))
            let q : α → α → ℤ := fun a b => d a b/2
            have Mq : Model T q := (M.restrict hTS).divide 2 (by norm_num) hdivT
            have hnq : ¬ OddTriangle T q := no_triangle_after_division M hTS hdivT hedge
            have hres := (ih m (by omega)).2 T q Mq hnq
            simpa [T,q] using hres
          have hh := compose_colorings 1 m 2 (2^m) c hc hnext
          simpa [pow_succ, Nat.mul_comm] using hh
        · have hdivS : ∀ a ∈ S, ∀ b ∈ S, (2 : ℤ) ∣ d a b := by
            intro a ha b hb
            apply even_iff_two_dvd.mp
            apply Int.not_odd_iff_even.mp
            intro hh
            exact hedge ⟨a,ha,b,hb,hh⟩
          let q : α → α → ℤ := fun a b => d a b/2
          have Mq : Model S q := M.divide 2 (by norm_num) hdivS
          obtain ⟨c,hc⟩ := (ih m (by omega)).1 S q Mq
          have hcost := coveringCost_le_next_pow m
          refine ⟨fun a => Fin.castLE hcost (c a), ?_⟩
          intro a ha b hb he
          have he' := (Fin.castLE_injective hcost) he
          have hq : (2 : ℤ)^m ∣ d a b/2 := hc a ha b hb he'
          have hh := lift_power_division (d a b) m 1
            (by simpa using hdivS a ha b hb) (by simpa using hq)
          simpa using hh
    constructor
    · intro S d M
      by_cases htri : OddTriangle S d
      · cases k with
        | zero =>
          change HasColoring S d 0 1
          refine ⟨fun _ => 0, ?_⟩
          intro a ha b hb he
          simp
        | succ k =>
          obtain ⟨c,hc0⟩ := gram_three_colorable S d M.gram
          obtain ⟨a,ha,b,hb,z,hz,hab,haz,hbz⟩ := htri
          have hc8 : ∀ u ∈ S, ∀ v ∈ S, c u = c v → (8 : ℤ) ∣ d u v := by
            intro u hu v hv he
            exact gram_triangle_even_gap d M.symm M.gram ha hb hz hu hv hab haz hbz
              (hc0 u hu v hv he)
          cases k with
          | zero =>
            refine ⟨c, ?_⟩
            intro u hu v hv he
            exact dvd_trans (by norm_num : (2 : ℤ)^1 ∣ 8) (hc8 u hu v hv he)
          | succ k =>
            cases k with
            | zero =>
              have hc' : (3 : ℕ) ≤ coveringCost 2 := by norm_num [coveringCost]
              refine ⟨fun a => Fin.castLE hc' (c a), ?_⟩
              intro u hu v hv he
              exact dvd_trans (by norm_num : (2 : ℤ)^2 ∣ 8)
                (hc8 u hu v hv ((Fin.castLE_injective hc') he))
            | succ m =>
              have hc : ∀ u ∈ S, ∀ v ∈ S, c u = c v → (2 : ℤ)^3 ∣ d u v := by
                intro u hu v hv he
                simpa using hc8 u hu v hv he
              have hnext : ∀ r : Fin 3,
                  HasColoring {x | x ∈ S ∧ c x = r} (fun u v => d u v/(2 : ℤ)^3)
                    m (coveringCost m) := by
                intro r
                let T : Set α := {x | x ∈ S ∧ c x = r}
                have hTS : T ⊆ S := fun _ hx => hx.1
                have hdivT : ∀ u ∈ T, ∀ v ∈ T, (8 : ℤ) ∣ d u v := by
                  intro u hu v hv
                  exact hc8 u hu.1 v hv.1 (hu.2.trans hv.2.symm)
                let q : α → α → ℤ := fun u v => d u v/8
                have Mq : Model T q := (M.restrict hTS).divide 8 (by norm_num) hdivT
                have hh := (ih m (by omega)).1 T q Mq
                simpa [T,q] using hh
              have hcomp := compose_colorings 3 m 3 (coveringCost m) c hc hnext
              have hcost := coveringCost_three_step m
              have hh := HasColoring.mono_cost hcomp hcost
              simpa [Nat.add_assoc] using hh
      · exact HasColoring.mono_cost (hBinary S d M htri) (pow_le_coveringCost k)
    · exact hBinary

#print axioms compose_colorings
#print axioms two_power_coloring_pair
end Erdos213TwoColoring
