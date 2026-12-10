import Submission.Compiler713.Excellent
import Submission.Compiler713.Paths

/-! # Low, open, and mesoscopic exceptions to macroscopic clique capture

For each ordered terminal pair count it just once, no matter how many of
its prescribed squares fail. If a pair with nonclique common set is neither
open nor in the bounded-corner error, it is witnessed by a nonexcellent
mesoscopic diagonal. For each such *corner* pair `(r,s)` the entire set of
possible terminal pairs has size at most `c(r,s)^2`. These are statements
in an arbitrary ordinary finite graph and for an arbitrary set of ports;
no UI, density, degree condition, freeness or asymptotic hypothesis here.
-/

open Finset SimpleGraph
open scoped Classical
namespace Compiler713

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The two counting APIs agree, also with a non-classical `DecidableEq V` on
the compiler side. Rely on membership rather than equality of instances. -/
theorem pinned_common_eq (r s : V) : Pinned.common G r s = common G r s := by
  ext z
  simp [Pinned.common,common]

theorem pinned_co_eq (c : V × V) : Pinned.co G c = co G c := congrArg Finset.card (pinned_common_eq G ..)

/-- Ordered, distinct terminal pairs into `X` with nonclique common set. -/
noncomputable def failedPairs (H m : ℕ) (X : Finset V) : Finset (V×V) :=
  univ.filter fun p => p.1 ≠ p.2 ∧ p.2 ∈ X ∧
    ¬(↑(common G p.1 p.2) : Set V).Pairwise (macroGraph G H m).Adj

@[simp] theorem mem_failedPairs {H m : ℕ} {X : Finset V} {p : V×V} : p ∈ failedPairs G H m X ↔
    p.1 ≠ p.2 ∧ p.2 ∈ X ∧ ¬(↑(common G p.1 p.2) : Set V).Pairwise (macroGraph G H m).Adj := by
  simp [failedPairs]

/-- Concrete witness form of the failure test, for transfer to other
formulations of the off-diagonal fail count. -/
theorem mem_failedPairs_exists {H m : ℕ} {X : Finset V} {p : V×V} : p ∈ failedPairs G H m X ↔
    p.1 ≠ p.2 ∧ p.2 ∈ X ∧ ∃ r s, r ≠ s ∧ G.Adj p.1 r ∧ G.Adj p.2 r ∧
      G.Adj p.1 s ∧ G.Adj p.2 s ∧ ¬(macroGraph G H m).Adj r s := by
  rw [mem_failedPairs]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_,?_⟩
  · intro bad
    unfold Set.Pairwise at bad
    push Not at bad
    obtain ⟨r,hr,s,hs,hrs,hJ⟩ := bad
    have har : G.Adj p.1 r ∧ G.Adj p.2 r := by simpa only [mem_coe,common,mem_inter,mem_neighborFinset] using hr
    have has : G.Adj p.1 s ∧ G.Adj p.2 s := by simpa only [mem_coe,common,mem_inter,mem_neighborFinset] using hs
    exact ⟨r,s,hrs,har.1,har.2,has.1,has.2,hJ⟩
  · rintro ⟨r,s,hrs,har,hbr,has,hbs,hJ⟩ cliq
    apply hJ
    apply cliq (x:=r) (y:=s) _ _ hrs
    · exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr har, (G.mem_neighborFinset _ _).mpr hbr⟩
    · exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr has, (G.mem_neighborFinset _ _).mpr hbs⟩

/-- An unweighted clique-capture bound, with the three terms disaggregated.
`m` is arbitrary: the bound remains valid when the mesoscopic range is empty. -/
theorem failedPairs_le (u B H m : ℕ) (X : Finset V) (room : B+5+2*u < H) :
    (failedPairs G H m X).card ≤ (Pinned.openPairs G u B X).card +
      (Pinned.lowNonopenPairs G u B (2*H) X).card + 2*H*m*(∑ v, G.degree v) := by
  classical
  let E := (univ : Finset (V×V)).filter fun c => c.1 ≠ c.2 ∧
    2*H ≤ co G c ∧ co G c ≤ m ∧ ¬excellent G H c.1 c.2
  let M := E.biUnion fun c => common G c.1 c.2 ×ˢ common G c.1 c.2
  have hM : M.card ≤ 2*H*m*(∑ v, G.degree v) := calc
    M.card ≤ ∑ c∈E, (common G c.1 c.2 ×ˢ common G c.1 c.2).card := card_biUnion_le
    _ = ∑ c∈E, (co G c)^2 := by simp [co,pow_two]
    _ ≤ _ := nonexcellent_meso_squares G H m E fun _ hc => (mem_filter.mp hc).2
  let O := Pinned.openPairs G u B X
  let L := Pinned.lowNonopenPairs G u B (2*H) X
  have cov : failedPairs G H m X ⊆ O ∪ L ∪ M := by
    intro p hp
    obtain ⟨hpne,hX,r,s,hrs,har,hbr,has,hbs,hJ⟩ := (mem_failedPairs_exists G).mp hp
    by_cases ho : OpenPair G u B p.1 p.2
    · exact mem_union_left _ (mem_union_left _ ((Pinned.mem_openPairs G).mpr ⟨hX,ho⟩))
    by_cases hl : Pinned.LowCorner G (2*H) p.1 p.2
    · exact mem_union_left _ (mem_union_right _ ((Pinned.mem_lowNonopenPairs G).mpr ⟨⟨hX,hl⟩,ho⟩))
    have sq : PinnedSquare G p.1 p.2 r s := ⟨hpne,hrs,har,hbr,has,hbs⟩
    have sq' : PinnedSquare G p.1 p.2 s r := ⟨hpne,hrs.symm,has,hbs,har,hbr⟩
    have nr : ¬excellent G H r s := fun ex => ho ⟨r,s,openKernel_of_excellent G sq ex room⟩
    have ns : ¬excellent G H s r := fun ex => ho ⟨s,r,openKernel_of_excellent G sq' ex room⟩
    have below : co G (r,s) < m := lt_of_not_ge fun h => hJ ⟨hrs,h,nr,ns⟩
    have above : 2*H ≤ co G (r,s) := by
      by_contra! small
      exact hl ⟨(r,s),sq,by rw [pinned_co_eq G]; exact small.le⟩
    have hc : (r,s) ∈ E := mem_filter.mpr ⟨mem_univ _,hrs,above,below.le,nr⟩
    have p1 : p.1 ∈ common G r s :=
      mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr har.symm,(G.mem_neighborFinset _ _).mpr has.symm⟩
    have p2 : p.2 ∈ common G r s :=
      mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hbr.symm,(G.mem_neighborFinset _ _).mpr hbs.symm⟩
    exact mem_union_right _ (mem_biUnion.mpr ⟨(r,s),hc,mem_product.mpr ⟨p1,p2⟩⟩)
  calc
    _ ≤ (O∪L∪M).card := card_le_card cov
    _ ≤ (O∪L).card + M.card := card_union_le ..
    _ ≤ _ := Nat.add_le_add (card_union_le O L) hM

/-- Upgrade an off-diagonal cardinality estimate to wedge mass with one
strict codegree tail at an arbitrary *terminal* cutoff `R`. -/
theorem mass_le_cut_add_tail (R : ℕ) (P : Finset (V×V)) (dist : ∀ p∈P, p.1 ≠ p.2) :
    (∑ p∈P, co G p) ≤ R*P.card + Pinned.tail G R := by
  classical
  let T := P.filter fun p => R < co G p
  let L := P \ T
  have sub : T ⊆ Pinned.highPairs G R := by
    intro p hp
    obtain ⟨h,hc⟩ := mem_filter.mp hp
    exact (Pinned.mem_highPairs G).mpr ⟨dist p h,by rwa [pinned_co_eq G]⟩
  have hT : (∑ p∈T, co G p) ≤ Pinned.tail G R := calc
    _ = ∑ p∈T, Pinned.co G p := sum_congr rfl fun _ _ => (pinned_co_eq G _).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
  have Lsub : L ⊆ P := sdiff_subset
  have hL : (∑ p∈L, co G p) ≤ R*P.card := calc
    _ ≤ ∑ _p∈L, R := sum_le_sum fun p hp => le_of_not_gt
      (fun hc => (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨(mem_sdiff.mp hp).1,hc⟩))
    _ ≤ _ := by simpa [mul_comm] using Nat.mul_le_mul_left R (card_le_card Lsub)
  have split : (∑ p∈L,co G p) + (∑ p∈T,co G p) = ∑ p∈P,co G p := by
    rw [←sum_union (sdiff_disjoint : Disjoint L T),sdiff_union_of_subset (filter_subset ..)]
  exact split ▸ Nat.add_le_add hL hT

/-- Weighted bound for the *same* failure set as in `failedPairs_le`. -/
theorem failedMass_le_cut (H m R : ℕ) (X : Finset V) :
    (∑ p∈failedPairs G H m X, co G p) ≤ R*(failedPairs G H m X).card + Pinned.tail G R :=
  mass_le_cut_add_tail G R _ fun _ hp => ((mem_failedPairs G).mp hp).1

end Compiler713
