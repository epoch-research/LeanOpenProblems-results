import Submission.NearGeomTransport

/-! Interpolate from one target to another across the common hidden interval.
Only the two outside pieces and the compatible tables in `Layout.signature`
are used; no hidden target digit is assumed known. -/
noncomputable section
namespace Erdos66.Geom.Layout
open Finset
variable {A : Layout} {s t n n' : ℕ}

/-- The run of the digit substitutions preserves exact multiplicities AND the good flag. -/
theorem marked_eq_of_signature (near : A.Near s t) (ss : A.StageStable s) (st : A.StageStable t)
    (e : A.signature s t n = A.signature s t n') : A.marked s t n = A.marked s t n' := by
  let L := A.sigLo s t; let H := A.sigHi s t
  have lo : n % P A.M L = n' % P A.M L := congrArg Prod.fst e
  have hi : n / P A.M H = n' / P A.M H := congrArg (fun x => x.2.1) e
  by_cases hLH : L ≤ H
  · let u := fun g => mix A.M g n n'
    have start : u L = n := by simp only [u,mix,←lo,Nat.mod_add_div]
    have stop : u H = n' := by simp only [u,mix,hi,Nat.mod_add_div]
    have step (f) (hl : L ≤ f) (hh : f < H) : A.Step s t f (u f) (u (f+1)) := by
      refine ⟨near,hl,hh,outside_mix A.hM _ _ _,?_⟩
      have active := near.hidden_common ((le_max_left ..).trans hl) (hh.trans_le (min_le_left ..))
      have hlf : min (A.lo s) (A.lo t) ≤ L := le_trans (min_le_left ..) (le_trans
        (show A.lo s ≤ A.lowEd s by have := near.ws; unfold lowEd; omega) (le_max_left ..))
      have hd := near.tag_dvd (active.1.2.trans_le (le_max_left ..)) hlf
      have tagU (g) (hg : L ≤ g) : digit A.K f (u g) = digit A.K f n' :=
        digit_eq_of_mod (hd.trans (P_dvd hg)) (mix_mod ..)
      have d₁ : digit A.M f (u f) = digit A.M f n := digit_eq_of_div le_rfl (mix_div A.hM _ _ _)
      have d₂ : digit A.M f (u (f+1)) = digit A.M f n' := digit_eq_of_mod dvd_rfl (mix_mod ..)
      rw [(tagU f hl).trans (digit_eq_of_mod hd lo).symm,tagU (f+1) (by omega),d₁,d₂]
      have et := congrFun (congrArg (fun x => x.2.2) e) f
      simpa only [signature,if_pos (show A.sigLo s t ≤ f ∧ f < A.sigHi s t from ⟨hl,hh⟩)] using et
    have walk (g) (hg : L ≤ g) (hg' : g ≤ H) : A.marked s t n = A.marked s t (u g) := by
      induction g,hg using Nat.le_induction with
      | base => rw [start]
      | succ g hg ih => exact (ih (by omega)).trans ((step g hg (by omega)).marked_eq ss st)
    simpa only [stop] using walk H hLH le_rfl
  · have low' : n % P A.M H = n' % P A.M H := Nat.ModEq.of_dvd (P_dvd (by omega : H ≤ L)) lo
    have eqn : n = n' := by simpa only [Nat.mod_add_div] using congrArg₂ (fun a b => a + P A.M H*b) low' hi
    rw [eqn]

/-- In particular there is a bijection on actual natural pairs, preserving the
ordered pair of keys and the good predicate (not just cardinalities of simple graphs). -/
theorem edges_equiv_of_signature (near : A.Near s t) (ss : A.StageStable s) (st : A.StageStable t)
    (e : A.signature s t n = A.signature s t n') :
    ∃ φ : A.edges s t n ≃ A.edges s t n', ∀ z, A.mark s t n' (φ z) = A.mark s t n z :=
  equiv_of_map_eq (marked_eq_of_signature near ss st e)

def keyPairs (A : Layout) (s t : ℕ) (X : Finset (ℕ × ℕ)) := X.val.map (A.keyPair s t)

def badEdges (A : Layout) (s t n : ℕ) : Finset (ℕ × ℕ) := by
  classical exact (A.edges s t n).filter fun z => ¬ A.Good s t n z

lemma keyPairs_eq_map_marked : A.keyPairs s t (A.edges s t n) = (A.marked s t n).map Prod.fst := by
  simp only [keyPairs,marked,Multiset.map_map]; rfl

lemma keyPairs_good_eq_filter : A.keyPairs s t (A.goodEdges s t n) =
    ((A.marked s t n).filter (fun u => u.2=true)).map Prod.fst := by
  classical simp only [keyPairs,goodEdges,marked,Multiset.filter_map,Multiset.map_map,filter_val,
    Function.comp_def,mark,decide_eq_true_eq]

lemma keyPairs_bad_eq_filter : A.keyPairs s t (A.badEdges s t n) =
    ((A.marked s t n).filter (fun u => u.2=false)).map Prod.fst := by
  classical simp only [keyPairs,badEdges,marked,Multiset.filter_map,Multiset.map_map,filter_val,
    Function.comp_def,mark,decide_eq_false_iff_not]

theorem keyPairs_eq_of_signature (near : A.Near s t) (ss : A.StageStable s) (st : A.StageStable t)
    (e : A.signature s t n = A.signature s t n') :
    A.keyPairs s t (A.edges s t n) = A.keyPairs s t (A.edges s t n') ∧
    A.keyPairs s t (A.goodEdges s t n) = A.keyPairs s t (A.goodEdges s t n') ∧
    A.keyPairs s t (A.badEdges s t n) = A.keyPairs s t (A.badEdges s t n') := by
  simp only [keyPairs_eq_map_marked,keyPairs_good_eq_filter,keyPairs_bad_eq_filter,marked_eq_of_signature near ss st e,and_self]
end Erdos66.Geom.Layout
