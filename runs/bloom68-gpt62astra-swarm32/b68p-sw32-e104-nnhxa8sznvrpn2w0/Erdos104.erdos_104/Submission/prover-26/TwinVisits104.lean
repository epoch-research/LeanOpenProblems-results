import Submission.TwinCarrier104
import Submission.PolyRefine104
import Submission.CutVisit104

/-! # Linear-in-number-of-cells simultaneous visits by actual twin lenses -/
noncomputable section
open Set MvPolynomial RadicalSub104 Erdos104.SheetCells Erdos104.RadicalSign Erdos104.TwinCarrier
open Erdos104.PolyRefine (Refinement)
open scoped Classical
namespace Erdos104.TwinVisits

/-- Bound for one sheet, retaining all marks over lower-dimensional boundary strata. -/
theorem sheet_addresses {M : Type*} {P Q Z Z' : Finset Point} {p q : Poly} {k : ℕ}
    (A : Refinement P Z p k) (B : Refinement Q Z' q k) (s t : Bool) {c c' : Point}
    (hc : c ∈ Z') (hc' : c' ∈ Z') (marks : Finset M) (x : M → Point) (hx : ∀ m ∈ marks, x m ∈ P)
    (hd : ∀ m ∈ marks, x m ∈ dom c c') (hy : ∀ m ∈ marks, phi c c' s t (x m) ∈ Q) :
    (marks.image fun m => (A.address (x m), B.address (phi c c' s t (x m)))).card ≤
      (4+4*(12+2*p.totalDegree+1224*q.totalDegree))^2 + 4*(P.card/k+4*(Q.card/k)) := by
  classical
  let F := numer c c'
  let T := tests A.H B.H (R c) (R c') (den c c') F
  let owner := fun m : M => cell T (x m)
  let I := marks.image owner
  let φ := phi c c' s t
  let rep := fun C : Set Point => if h : C.Nonempty then h.choose else 0
  let α := fun C => cell A.H (rep C)
  let β := fun C => cell B.H (φ (rep C))
  let W := fun C => A.cuts (α C)
  let V := fun C => B.cuts (β C)
  let f := fun C (z : Point) => z (A.axis (α C))
  let g := fun C (z : Point) => φ z (B.axis (β C))
  have memT (m : M) : x m ∈ owner m := mem_cell T (x m)
  have domain' (C : Set Point) (hC : C ∈ I) : C ⊆ dom c c' := by
    obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hC
    exact (connectedComponentIn_subset _ _).trans (test_region A.H B.H F (hd m hm))
  have co (C : Set Point) (hC : C ∈ I) {z : Point} (hz : z ∈ C) :
      cell A.H z = α C ∧ cell B.H (φ z) = β C := by
    obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hC
    have hne : (owner m).Nonempty := ⟨x m, memT m⟩
    have hr : rep (owner m) ∈ owner m := by simp only [rep, dif_pos hne]; exact hne.choose_spec
    have hmaps := cell_maps A.H B.H F s t (hd m hm)
    exact ⟨(cell_eq_of_mem (hmaps.1 hz)).trans (cell_eq_of_mem (hmaps.1 hr)).symm,
      (cell_eq_of_mem (hmaps.2 hz)).trans (cell_eq_of_mem (hmaps.2 hr)).symm⟩
  have hpair : (I : Set (Set Point)).PairwiseDisjoint id := by
    rintro C hC D hD hne
    obtain ⟨m,_,rfl⟩ := Finset.mem_image.mp hC
    obtain ⟨n,_,rfl⟩ := Finset.mem_image.mp hD
    exact disjoint_left.mpr fun _ h1 h2 => hne ((cell_eq_of_mem h1).symm.trans (cell_eq_of_mem h2))
  let revf := fun y : Point => Finset.univ.image (fun st : Bool × Bool => phi c c' st.1 st.2 y)
  let Ω := A.cutPoints ∪ B.cutPoints.biUnion revf
  have hΩ : Ω.card ≤ P.card/k+4*(Q.card/k) := calc
    _ ≤ A.cutPoints.card + (B.cutPoints.biUnion revf).card := Finset.card_union_le ..
    _ ≤ A.cutPoints.card + ∑ b ∈ B.cutPoints, (revf b).card := Nat.add_le_add_left Finset.card_biUnion_le _
    _ ≤ A.cutPoints.card + ∑ _ ∈ B.cutPoints, 4 := Nat.add_le_add_left (Finset.sum_le_sum fun _ _ =>
      Finset.card_image_le.trans_eq (by decide)) _
    _ ≤ _ := by simp only [Finset.sum_const, Nat.nsmul_eq_mul, Nat.mul_comm B.cutPoints.card];
                exact Nat.add_le_add A.card_cutPoints_le (Nat.mul_le_mul_left 4 B.card_cutPoints_le)
  have boundary (C : Set Point) (hC : C ∈ I) (z : Point) (hz : z ∈ C) (hcut : f C z ∈ W C ∨ g C z ∈ V C) : z ∈ Ω := by
    obtain ⟨ha,hb⟩ := co C hC hz
    rcases hcut with h | h
    · exact Finset.mem_union_left _ ((A.mem_cutPoints_iff _).mpr (ha ▸ h))
    · have hbcut : φ z ∈ B.cutPoints := (B.mem_cutPoints_iff _).mpr (hb ▸ h)
      have hno := Finset.disjoint_left.mp B.disjoint_cutPoints hbcut
      have hbc : φ z ≠ c := fun h => hno (h ▸ Finset.mem_union_right _ hc)
      have hbc' : φ z ≠ c' := fun h => hno (h ▸ Finset.mem_union_right _ hc')
      obtain ⟨l,r,he⟩ := flip s t (domain' C hC hz) hbc hbc'
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨φ z,hbcut,
        Finset.mem_image.mpr ⟨(l,r),Finset.mem_univ _,he.symm⟩⟩)
  let label := fun m => (A.address (x m), B.address (φ (x m)))
  have hsplit : (marks.image label).card ≤ I.card+4*Ω.card := by
    refine CutVisit104.card_assembled_visits_le (T := id) (W := W) (V := V) (f := f) (g := g)
      I Ω marks owner x label hpair ?_ (fun _ _ => (continuous_apply _).continuousOn) ?_
      (fun _ hm => Finset.mem_image_of_mem _ hm) (fun m _ => memT m) ?_ boundary ?_
    · intro C hC
      obtain ⟨m,_,rfl⟩ := Finset.mem_image.mp hC
      exact preconnected_cell T _
    · intro C hC
      exact (continuous_apply _).comp_continuousOn ((continuousOn_sheet _ _ _ _ s t).mono (domain' C hC))
    · intro m hm
      exact ⟨A.avoids _ (Finset.mem_union_left _ (hx m hm)), B.avoids _ (Finset.mem_union_left _ (hy m hm))⟩
    · intro m hm n hn hown hkey
      obtain ⟨ham,hbm⟩ := co _ (Finset.mem_image_of_mem _ hm) (memT m)
      obtain ⟨han,hbn⟩ := co _ (Finset.mem_image_of_mem _ hn) (memT n)
      simp only [CutVisit104.markedRank, CutVisit104.rankPair, hown] at hkey
      apply Prod.ext
      · change A.address (x m) = A.address (x n)
        change (cell A.H (x m), _) = (cell A.H (x n), _)
        rw [ham,han,hown]
        exact Prod.ext rfl (congrArg (fun p : ℕ × ℕ => p.1) hkey)
      · change B.address (φ (x m)) = B.address (φ (x n))
        change (cell B.H (φ (x m)), _) = (cell B.H (φ (x n)), _)
        rw [hbm,hbn,hown]
        exact Prod.ext rfl (congrArg (fun p : ℕ × ℕ => p.2) hkey)
  have hI : I.card ≤ (4+4*(12+2*p.totalDegree+1224*q.totalDegree))^2 := by
    have he := SignCount.sign_labels_bound T marks x owner fun _ _ _ _ h => (cell_eq_of_mem h).symm
    refine he.trans (Nat.pow_le_pow_left (Nat.add_le_add_left (Nat.mul_le_mul_left 4 ?_) 4) 2)
    have h := totalDegree_tests A.H B.H (degree_R c) (degree_R c') (degree_den c c') (degree_numer c c')
    exact h.trans (by dsimp; have ha := A.degree_le; have hb := B.degree_le; omega)
  exact hsplit.trans (Nat.add_le_add hI (Nat.mul_le_mul_left 4 hΩ))

/-- Uniform cost per sheet when wall degrees obey the quadratic partition scale. -/
private theorem scale_bound (p q a b r : ℕ) (hr : 1 ≤ r) (hp : p^2 ≤ 256*r) (hq : q^2 ≤ 256*r)
    (ha : a ≤ r) (hb : b ≤ r) : (4+4*(12+2*p+1224*q))^2 + 4*(a+4*b) ≤ 6400000020*r := by
  let d := max 1 (max p q)
  have hpd : p ≤ d := (le_max_left p q).trans (le_max_right ..)
  have hqd : q ≤ d := (le_max_right p q).trans (le_max_right ..)
  have hd : 1 ≤ d := le_max_left ..
  have hs : d^2 ≤ 256*r := by
    unfold d
    rcases max_cases 1 (max p q) with h|h
    · rw [h.1]; omega
    · rw [h.1]; rcases max_cases p q with h|h <;> rw [h.1] <;> assumption
  have hc : 4+4*(12+2*p+1224*q) ≤ 5000*d := by omega
  have h1 := Nat.pow_le_pow_left hc 2
  rw [Nat.mul_pow] at h1
  linarith only [h1,hs,ha,hb]

/-- Signed sheets need not be disjoint to count labels on their union. -/
theorem hub_visits {M : Type*} {P Q Z Z' : Finset Point} {p q : Poly} {k n : ℕ}
    (A : Refinement P Z p k) (B : Refinement Q Z' q k) (c c' : Point) (hc : c ∈ Z') (hc' : c' ∈ Z')
    (marks : Finset M) (x y mid : M → Point) (hx : ∀ m ∈ marks, x m ∈ P) (hy : ∀ m ∈ marks, y m ∈ Q)
    (hproper : ∀ m ∈ marks, x m ≠ c ∧ x m ≠ c')
    (hunit : ∀ m ∈ marks, dist2 (mid m) (x m)=1 ∧ dist2 (mid m) c=1 ∧ dist2 (mid m) (y m)=1 ∧
      dist2 (x m+y m-mid m) c'=1) (hr : 1 ≤ n/k) (hP : P.card ≤ n) (hQ : Q.card ≤ n)
    (hp : p.totalDegree^2 ≤ 256*(n/k)) (hq : q.totalDegree^2 ≤ 256*(n/k)) :
    (marks.image fun m => (A.address (x m), B.address (y m))).card ≤ 25600000080*(n/k) := by
  classical
  let loc := fun m => (A.address (x m),B.address (y m))
  let S (st : Bool × Bool) := marks.filter (fun m => x m ∈ dom c c' ∧ y m = phi c c' st.1 st.2 (x m))
  have hs (st : Bool × Bool) : ((S st).image loc).card ≤ 6400000020*(n/k) := by
    have h (m) (hm : m ∈ S st) := (Finset.mem_filter.mp hm).2
    have heq : (S st).image loc = (S st).image (fun m => (A.address (x m),B.address (phi c c' st.1 st.2 (x m)))) :=
      Finset.image_congr fun m hm => by dsimp [loc]; rw [(h m hm).2]
    rw [heq]
    apply (sheet_addresses A B st.1 st.2 hc hc' _ x (fun m hm => hx m (Finset.mem_filter.mp hm).1)
      (fun m hm => (h m hm).1) (fun m hm => (h m hm).2 ▸ hy m (Finset.mem_filter.mp hm).1)).trans
    exact scale_bound _ _ _ _ _ hr hp hq (Nat.div_le_div_right hP) (Nat.div_le_div_right hQ)
  have hcov : marks.image loc ⊆ Finset.univ.biUnion (fun st => (S st).image loc) := by
    intro w hw
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨p1,p2⟩ := hproper m hm
    obtain ⟨u1,u2,u3,u4⟩ := hunit m hm
    obtain ⟨hm',s,t,hst⟩ := mark_on_sheet p1 p2 u1 u2 u3 u4
    exact Finset.mem_biUnion.mpr ⟨(s,t),Finset.mem_univ _,Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hm,hm',hst⟩)⟩
  exact ((Finset.card_le_card hcov).trans Finset.card_biUnion_le).trans ((Finset.sum_le_sum (fun st _ => hs st)).trans
    (by simp; omega))

/-- The precise wall-existence input; same total-degree scale as polynomial partitioning.
Small samples may use the constant wall `1` (see `wall_of_capacity`). -/
def WallExists : Prop := ∀ (P : Finset Point) (k : ℕ), 0 < k → k ≤ P.card →
    ∃ p : Poly, p ≠ 0 ∧ p.totalDegree^2 ≤ 256*(P.card/k) ∧ Erdos104.PolyRefine.PartitionCap P p k

theorem wall_of_capacity (hwall : WallExists) (P : Finset Point) {k : ℕ} (hk : 0 < k) :
    ∃ p : Poly, p ≠ 0 ∧ p.totalDegree^2 ≤ 256*(P.card/k) ∧ Erdos104.PolyRefine.PartitionCap P p k := by
  by_cases h : k ≤ P.card
  · exact hwall P k hk h
  · exact ⟨1, one_ne_zero, by simp, fun _ _ _ => (Finset.card_filter_le _ _).trans (by omega)⟩

abbrev Addr := Set Point × ℕ

/-- A pair of fixed endpoint partitions (independent of carrier), with at most `k` actual
points at each address, and `O(n/k)` product boxes visited per carrier. -/
theorem partitions (hwall : WallExists) (P Q Z' : Finset Point) {n k : ℕ}
    (hk : 0 < k) (hkn : k ≤ n) (hP : P.card ≤ n) (hQ : Q.card ≤ n) :
    ∃ a b : Point → Addr,
      (∀ C, (P.filter (fun z => a z = C)).card ≤ k) ∧
      (∀ D, (Q.filter (fun z => b z = D)).card ≤ k) ∧
      ∀ {M : Type} (marks : Finset M) (x y mid : M → Point) (c c' : Point), c ∈ Z' → c' ∈ Z' →
        (∀ m ∈ marks, x m ∈ P ∧ y m ∈ Q ∧ x m ≠ c ∧ x m ≠ c' ∧
          dist2 (mid m) (x m)=1 ∧ dist2 (mid m) c=1 ∧ dist2 (mid m) (y m)=1 ∧ dist2 (x m+y m-mid m) c'=1) →
        (marks.image fun m => (a (x m),b (y m))).card ≤ 25600000080*(n/k) := by
  classical
  obtain ⟨p,hp,hdp,hpc⟩ := wall_of_capacity hwall P hk
  obtain ⟨q,hq,hdq,hqc⟩ := wall_of_capacity hwall Q hk
  let A := Erdos104.PolyRefine.refineWall P ∅ hp hk hpc
  let B := Erdos104.PolyRefine.refineWall Q Z' hq hk hqc
  refine ⟨A.address,B.address,A.card_endpointCell_le,B.card_endpointCell_le,?_⟩
  intro M marks x y mid c c' hc hc' hall
  exact hub_visits A B c c' hc hc' marks x y mid (fun m h => (hall m h).1) (fun m h => (hall m h).2.1)
    (fun m h => ⟨(hall m h).2.2.1,(hall m h).2.2.2.1⟩) (fun m h => (hall m h).2.2.2.2) (Nat.div_pos hkn hk)
    hP hQ (hdp.trans (Nat.mul_le_mul_left _ (Nat.div_le_div_right hP)))
    (hdq.trans (Nat.mul_le_mul_left _ (Nat.div_le_div_right hQ)))

end Erdos104.TwinVisits
