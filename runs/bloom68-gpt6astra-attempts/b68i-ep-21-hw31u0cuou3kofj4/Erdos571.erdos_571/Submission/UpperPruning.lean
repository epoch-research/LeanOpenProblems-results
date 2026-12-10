import Submission.UpperBasics
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! Elementary finite density regularization tools, in directed-edge form.
The twice-edge mass is used so that deleting a vertex has an exact formula. -/
open scoped BigOperators
open SimpleGraph Finset
namespace UpperPruning

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def deg (S : Finset V) (v : V) : ℕ := (S.filter (G.Adj v)).card

def mass (S : Finset V) : ℕ := ∑ v ∈ S, deg G S v

lemma deg_le_card (S : Finset V) (v : V) : deg G S v ≤ S.card := card_filter_le _ _
lemma deg_mono {S T : Finset V} (h : S ⊆ T) (v : V) : deg G S v ≤ deg G T v :=
  card_le_card (filter_subset_filter _ h)
lemma mass_le_square (S : Finset V) : mass G S ≤ S.card*S.card := by
  calc
    _ ≤ ∑ v ∈ S, S.card := sum_le_sum (fun v _ => deg_le_card G S v)
    _ = _ := by simp

lemma deg_eq_sum (S : Finset V) (v : V) : deg G S v = ∑ w ∈ S, if G.Adj v w then 1 else 0 := by
  simp only [deg,card_eq_sum_ones,sum_filter]

lemma cross_symm (S T : Finset V) : (∑ v ∈ S, deg G T v) = ∑ v ∈ T, deg G S v := by
  simp only [deg_eq_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro v hv
  apply sum_congr rfl
  intro w hw
  simp only [G.adj_comm w v]

lemma cross_le_mass {S T R : Finset V} (hS : S ⊆ R) (hT : T ⊆ R) :
    (∑ v ∈ S, deg G T v) ≤ mass G R := by
  exact (sum_le_sum (fun v _ => deg_mono G hT v)).trans
    (sum_le_sum_of_subset_of_nonneg hS (by intros; exact Nat.zero_le _))

lemma deg_induce (S : Finset V) (v : S) : (G.induce (S : Set V)).degree v = deg G S v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  apply Finset.card_bij (fun w _ => w.val)
  · intro w hw
    exact mem_filter.mpr ⟨w.property,((G.induce (S : Set V)).mem_neighborFinset _ _).mp hw⟩
  · intro w _ z _ h
    exact Subtype.ext h
  · intro w hw
    exact ⟨⟨w,(mem_filter.mp hw).1⟩,((G.induce (S : Set V)).mem_neighborFinset _ _).mpr (mem_filter.mp hw).2,rfl⟩

lemma mass_induce (S : Finset V) : mass G S = 2*(G.induce (S : Set V)).edgeFinset.card := by
  rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
  simp only [deg_induce]
  exact (Finset.sum_coe_sort S (deg G S)).symm

lemma deg_insert {S : Finset V} {v : V} (hv : v ∉ S) (w : V) :
    deg G (insert v S) w = deg G S w + if G.Adj w v then 1 else 0 := by
  rw [deg_eq_sum, sum_insert hv,← deg_eq_sum]
  omega

lemma mass_insert {S : Finset V} {v : V} (hv : v ∉ S) :
    mass G (insert v S) = mass G S + 2*deg G S v := by
  unfold mass
  rw [sum_insert hv]
  simp only [deg_insert G hv,sum_add_distrib]
  have he : (∑ w ∈ S, if G.Adj w v then 1 else 0) = deg G S v := by
    rw [deg_eq_sum]
    apply sum_congr rfl
    intro w _
    simp only [G.adj_comm w v]
  rw [he]
  simp only [G.loopless.irrefl,ite_false,add_zero]
  omega

lemma mass_erase {S : Finset V} {v : V} (hv : v ∈ S) :
    mass G S = mass G (S.erase v) + 2*deg G S v := by
  have h := mass_insert G (Finset.notMem_erase v S)
  rw [insert_erase hv] at h
  have hd : deg G (S.erase v) v = deg G S v := by
    simp [deg,filter_erase]
  rwa [hd] at h

lemma deg_union_le (S T : Finset V) (v : V) :
    deg G (S ∪ T) v ≤ deg G S v + deg G T v := by
  simp only [deg,filter_union]
  exact card_union_le _ _

lemma mass_remove_le (S X : Finset V) (hX : X ⊆ S) :
    mass G S ≤ mass G (S \ X) + 2*∑ v ∈ X, deg G S v := by
  have he : S = X ∪ (S \ X) := (union_sdiff_of_subset hX).symm
  have hd : Disjoint X (S \ X) := disjoint_left.mpr (fun _ hv hw => (mem_sdiff.mp hw).2 hv)
  have hs : mass G S = (∑ v ∈ X,deg G S v) + ∑ v ∈ S \ X, deg G S v := by
    have hh := sum_union (f := deg G S) hd
    rw [← he] at hh
    exact hh
  have hcross : (∑ v ∈ S \ X, deg G X v) ≤ ∑ v ∈ X,deg G S v := by
    rw [cross_symm]
    exact sum_le_sum (fun v _ => deg_mono G sdiff_subset v)
  have hv : (∑ v ∈ S \ X, deg G S v) ≤ mass G (S \ X) + ∑ v ∈ S \ X, deg G X v := by
    calc
      _ ≤ ∑ v ∈ S \ X, (deg G (S \ X) v + deg G X v) := by
        apply sum_le_sum
        intro v hv
        conv_lhs => rw [he,union_comm]
        exact deg_union_le G _ _ v
      _ = _ := by rw [sum_add_distrib]; rfl
  omega

/-- A partition into `q` pieces of size at most `s`, requiring only the
cardinality inequality. The ambient vertex type need not be an interval. -/
lemma bounded_partition (S : Finset V) (q s : ℕ) (h : S.card ≤ q*s) :
    ∃ Q : Fin q → Finset V, (∀ i, Q i ⊆ S ∧ (Q i).card ≤ s) ∧
      ∀ v ∈ S, ∃ i, v ∈ Q i := by
  classical
  obtain ⟨f,hf⟩ := Reservoir.exists_embedding_mem S (univ : Finset (Fin q × Fin s))
    (by simpa using h)
  let Q (i : Fin q) := S.attach.filter (fun v => (f v).1=i)
  refine ⟨fun i => (Q i).image Subtype.val,?_,?_⟩
  · intro i
    constructor
    · intro v hv
      obtain ⟨w,_,rfl⟩ := mem_image.mp hv
      exact w.property
    · have hc : (Q i).card ≤ s := by
        have hh : (Q i).card ≤ (univ : Finset (Fin s)).card := by
          apply card_le_card_of_injOn (fun v : S => (f v).2) (fun _ _ => mem_univ _)
          intro v hv w hw h
          apply f.injective
          exact Prod.ext ((mem_filter.mp hv).2.trans (mem_filter.mp hw).2.symm) h
        simpa using hh
      exact card_image_le.trans hc
  · intro v hv
    exact ⟨(f ⟨v,hv⟩).1,mem_image.mpr ⟨⟨v,hv⟩,mem_filter.mpr ⟨mem_attach _ _,rfl⟩,rfl⟩⟩

lemma cross_le_cover {q : ℕ} (S X : Finset V) (Q : Fin q → Finset V)
    (hcover : ∀ v ∈ S, ∃ i, v ∈ Q i) :
    (∑ v ∈ X, deg G S v) ≤ ∑ i, mass G (X ∪ Q i) := by
  have hd (v : V) : deg G S v ≤ ∑ i, deg G (Q i) v := by
    have hsub : S.filter (G.Adj v) ⊆ univ.biUnion (fun i : Fin q => (Q i).filter (G.Adj v)) := by
      intro w hw
      obtain ⟨i,hi⟩ := hcover w (mem_filter.mp hw).1
      exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hi,(mem_filter.mp hw).2⟩⟩
    exact (card_le_card hsub).trans card_biUnion_le
  calc
    _ ≤ ∑ v ∈ X, ∑ i, deg G (Q i) v := sum_le_sum (fun v _ => hd v)
    _ = ∑ i, ∑ v ∈ X, deg G (Q i) v := sum_comm
    _ ≤ _ := sum_le_sum (fun i _ => cross_le_mass G subset_union_left subset_union_right)

/-- The high-degree set has small cardinality, with no rounding loss. -/
lemma high_card (S : Finset V) (q : ℕ) (hM : 0 < mass G S) :
    ((S.filter (fun v => q*mass G S ≤ S.card*deg G S v)).card)*q ≤ S.card := by
  let X := S.filter (fun v => q*mass G S ≤ S.card*deg G S v)
  have hb : X.card*q*mass G S ≤ S.card*mass G S := by
    calc
      _ = ∑ v ∈ X, q*mass G S := by simp; ring
      _ ≤ ∑ v ∈ X, S.card*deg G S v := sum_le_sum (fun v hv => (mem_filter.mp hv).2)
      _ = S.card*(∑ v ∈ X,deg G S v) := by rw [mul_sum]
      _ ≤ _ := Nat.mul_le_mul_left _ (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; omega))
  exact Nat.le_of_mul_le_mul_right hb hM

/-- Maximizing `mass - 2d|S|` is the elementary low-degree pruning argument. -/
lemma exists_min_degree (S : Finset V) (d : ℕ) (h : 2*d*S.card < mass G S) :
    ∃ T ⊆ S, T.Nonempty ∧ ∀ v ∈ T, d ≤ deg G T v := by
  classical
  let score (T : Finset V) : ℤ := (mass G T : ℤ)-2*d*T.card
  obtain ⟨T,hTS,hmax⟩ := exists_max_image S.powerset score ⟨∅,mem_powerset.mpr (empty_subset _)⟩
  have hT : T ⊆ S := mem_powerset.mp hTS
  have hscore : 0 < score T := by
    have hh := hmax S (mem_powerset.mpr Subset.rfl)
    have hs : 0 < score S := by
      dsimp [score]
      have hh : (2 : ℤ)*d*S.card < mass G S := by exact_mod_cast h
      omega
    exact hs.trans_le hh
  have hne : T.Nonempty := by
    by_contra hn
    have ht : T=∅ := not_nonempty_iff_eq_empty.mp hn
    simpa [score,ht,mass] using hscore
  refine ⟨T,hT,hne,?_⟩
  intro v hv
  have hm := hmax (T.erase v) (mem_powerset.mpr ((erase_subset _ _).trans hT))
  have he := mass_erase G hv
  have hc := card_erase_of_mem hv
  have hpos : 0 < T.card := card_pos.mpr ⟨v,hv⟩
  have he' : (mass G T : ℤ) = (mass G (T.erase v) : ℤ)+2*deg G T v := by exact_mod_cast he
  have hc' : (T.card : ℤ) = (T.erase v).card+1 := by exact_mod_cast (by omega : T.card=(T.erase v).card+1)
  dsimp [score] at hm
  rw [he',hc'] at hm
  have : (d : ℤ) ≤ deg G T v := by nlinarith
  exact_mod_cast this

/-- A scale depending only on the desired exponent. -/
lemma exists_scale (r : ℝ) (hr : 1 < r) :
    ∃ q : ℕ, 2 ≤ q ∧ (q : ℝ)*(3/(q : ℝ))^r ≤ 1/8 := by
  obtain ⟨q,hq⟩ := exists_nat_gt (max 2 ((8*(3:ℝ)^r)^((r-1)⁻¹)))
  have hq2 : 2 ≤ q := by have := (le_max_left _ _).trans_lt hq; exact_mod_cast this.le
  have hqpos : 0 < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hrpos : 0 < r-1 := by linarith
  have hp : (8*(3:ℝ)^r) ≤ (q : ℝ)^(r-1) := by
    have hh := Real.rpow_le_rpow (by positivity : (0:ℝ) ≤ (8*3^r)^((r-1)⁻¹))
      ((le_max_right _ _).trans hq.le) hrpos.le
    rwa [Real.rpow_inv_rpow (by positivity) (ne_of_gt hrpos)] at hh
  have he : (q : ℝ)*(3/(q : ℝ))^r = (3:ℝ)^r / (q : ℝ)^(r-1) := by
    rw [Real.div_rpow (by norm_num) hqpos.le,Real.rpow_sub hqpos,Real.rpow_one]
    field_simp
  refine ⟨q,hq2,?_⟩
  rw [he]
  apply (div_le_iff₀ (Real.rpow_pos_of_pos hqpos _)).mpr
  nlinarith

/-- A density-maximizing graph has a constant-ratio, positive-minimum-degree
induced subgraph. The ratio depends only on `r`, not on density or order. -/
lemma regular_piece (r : ℝ) (hr : 0 ≤ r) (q : ℕ) (hq : 2 ≤ q)
    (hsmall : (q : ℝ)*(3/(q : ℝ))^r ≤ 1/8)
    (S : Finset V) (hqS : q ≤ S.card)
    (hd : 1 ≤ mass G S / (16*S.card))
    (hmax : ∀ T ⊆ S, (mass G T : ℝ) ≤ (mass G S : ℝ)*((T.card : ℝ)/S.card)^r) :
    ∃ T ⊆ S, T.Nonempty ∧ ∀ v ∈ T,
      mass G S / (16*S.card) ≤ deg G T v ∧
      deg G T v ≤ (32*q)*(mass G S / (16*S.card)) := by
  classical
  let n := S.card
  let M := mass G S
  let d := M/(16*n)
  have hn : 0 < n := by dsimp [n]; omega
  have hM : 0 < M := by
    have hh := (Nat.le_div_iff_mul_le (by omega : 0 < 16*n)).mp hd
    change 1*(16*n) ≤ M at hh
    omega
  have hnr : 0 < (n : ℝ) := by exact_mod_cast hn
  have hqr : 0 < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  let X := S.filter (fun v => q*M ≤ n*deg G S v)
  have hX : X ⊆ S := filter_subset _ _
  have hXcard : X.card ≤ n/q := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < q)).mpr
    exact high_card G S q hM
  obtain ⟨Q,hQ,hcover⟩ := bounded_partition S q (n/q+1) (Nat.lt_mul_div_succ n (by omega : 0 < q)).le
  have hU (i : Fin q) : (X ∪ Q i).card*q ≤ 3*n := by
    have hqdiv : 1 ≤ n/q := (Nat.one_le_div_iff (by omega)).mpr hqS
    have hcard := (card_union_le X (Q i)).trans (Nat.add_le_add hXcard (hQ i).2)
    have hcard' : (X ∪ Q i).card ≤ 3*(n/q) := by omega
    calc
      _ ≤ (3*(n/q))*q := Nat.mul_le_mul_right _ hcard'
      _ = 3*((n/q)*q) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.div_mul_le_self n q)
  have hmassU (i : Fin q) : (mass G (X ∪ Q i) : ℝ) ≤ (M : ℝ)*(3/(q : ℝ))^r := by
    have hrat : ((X ∪ Q i).card : ℝ)/(n : ℝ) ≤ 3/(q : ℝ) := by
      apply (div_le_div_iff₀ hnr hqr).mpr
      exact_mod_cast hU i
    exact (hmax _ (union_subset hX (hQ i).1)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hrat hr) (by positivity))
  have hcross : ((∑ v ∈ X, deg G S v : ℕ) : ℝ) ≤ (M : ℝ)/8 := by
    have hh : ((∑ v ∈ X, deg G S v : ℕ) : ℝ) ≤ ∑ i, (mass G (X ∪ Q i) : ℝ) := by
      exact_mod_cast cross_le_cover G S X Q hcover
    calc
      _ ≤ ∑ i : Fin q, (M : ℝ)*(3/(q : ℝ))^r := hh.trans (sum_le_sum (fun i _ => hmassU i))
      _ = (M : ℝ)*((q : ℝ)*(3/(q : ℝ))^r) := by simp; ring
      _ ≤ (M : ℝ)*(1/8) := mul_le_mul_of_nonneg_left hsmall (by positivity)
      _ = _ := by ring
  let L := S \ X
  have hlow : (M : ℝ)/2 ≤ mass G L := by
    have hh : (M : ℝ) ≤ (mass G L : ℝ)+2*((∑ v ∈ X,deg G S v : ℕ) : ℝ) := by
      exact_mod_cast mass_remove_le G S X hX
    linarith
  have hdn : 16*n*d ≤ M := Nat.mul_div_le M (16*n)
  have hlcard : L.card ≤ n := card_le_card sdiff_subset
  have hprune : 2*d*L.card < mass G L := by
    have hh : (16 : ℝ)*n*d ≤ M := by exact_mod_cast hdn
    have hh' : (2 : ℝ)*d*L.card ≤ 2*d*n := by exact_mod_cast Nat.mul_le_mul_left (2*d) hlcard
    have hMr : 0 < (M : ℝ) := by exact_mod_cast hM
    exact_mod_cast (show (2 : ℝ)*d*L.card < mass G L by nlinarith)
  obtain ⟨T,hTL,hT,hmin⟩ := exists_min_degree G L d hprune
  have hTsub : T ⊆ S := hTL.trans sdiff_subset
  refine ⟨T,hTsub,hT,fun v hv => ⟨hmin v hv,?_⟩⟩
  have hvL := mem_sdiff.mp (hTL hv)
  have hvX : n*deg G S v < q*M := by
    have hh : ¬ q*M ≤ n*deg G S v := fun h => hvL.2 (mem_filter.mpr ⟨hvL.1,h⟩)
    omega
  have hMd : M < 32*n*d := by
    have hh := Nat.lt_mul_div_succ M (by omega : 0 < 16*n)
    change M < 16*n*(d+1) at hh
    have hd' : 1 ≤ d := hd
    have hmul := Nat.mul_le_mul_left (16*n) (show d+1 ≤ 2*d by omega)
    nlinarith
  have hmaxdeg : deg G S v ≤ (32*q)*d := by
    apply Nat.le_of_mul_le_mul_left (c := n) _ hn
    calc
      n*deg G S v ≤ q*M := hvX.le
      _ ≤ q*(32*n*d) := Nat.mul_le_mul_left _ hMd.le
      _ = n*((32*q)*d) := by ring
  exact (deg_mono G hTsub v).trans hmaxdeg

end UpperPruning
