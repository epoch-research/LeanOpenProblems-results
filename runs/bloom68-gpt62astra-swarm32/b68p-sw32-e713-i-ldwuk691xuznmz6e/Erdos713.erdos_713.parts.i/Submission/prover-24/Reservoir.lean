import FormalConjecturesUtil

/-! # Shared dummy reservoirs for the one-sided compiler

At a fixed anchor `a`, let `Z` be its neighbors, `X` a subset of candidate active neighbors,
`R x z` encode compatibility of active `x` and dummy `z`, and `W x z` be a selected collection of
witnesses. If each `x` sees many compatible `z`, then one can choose a common reservoir of `p`
dummies and a large subset of actives surviving all of it. Within each active any collision between
markers of different dummies or from any marker to a dummy is avoided; this does not require vertex
coloring or an estimate involving correlations between different anchors. -/

open Finset Function
open scoped Classical BigOperators

namespace Erdos713.Reservoir

variable {V : Type*}

/-- `x` supports a complete reservoir `D`: all selected lists are clean and disjoint as `z` varies. -/
def Clean (R : V → V → Prop) (W : V → V → Finset V) (x : V) (D : Finset V) : Prop :=
  x ∉ D ∧ (∀ z ∈ D, R x z ∧ Disjoint (W x z) D) ∧
    ∀ z ∈ D, ∀ z' ∈ D, z ≠ z' → Disjoint (W x z) (W x z')

private noncomputable def used (W : V → V → Finset V) (x : V) (D : Finset V) : Finset V :=
  D ∪ D.biUnion (W x)

private noncomputable def forbidden (R : V → V → Prop) (W : V → V → Finset V)
    (Z : Finset V) (x : V) (D : Finset V) : Finset V :=
  insert x (used W x D ∪ (used W x D).biUnion (fun w ↦ Z.filter (fun z ↦ R x z ∧ w ∈ W x z)))

private lemma card_used (W : V → V → Finset V) (x : V) (D : Finset V)
    {L : ℕ} (hW : ∀ z ∈ D, (W x z).card ≤ L) :
    (used W x D).card ≤ D.card * (L+1) := by
  have h : (D.biUnion (W x)).card ≤ D.card * L := by
    apply (Finset.card_biUnion_le).trans
    simpa using Finset.sum_le_sum hW
  exact (Finset.card_union_le ..).trans <| by rw [Nat.mul_succ]; omega

private lemma card_forbidden (R : V → V → Prop) (W : V → V → Finset V)
    (Z : Finset V) (x : V) (D : Finset V) {L e : ℕ}
    (hW : ∀ z ∈ D, (W x z).card ≤ L)
    (hload : ∀ w, (Z.filter (fun z ↦ R x z ∧ w ∈ W x z)).card ≤ e) :
    (forbidden R W Z x D).card ≤ 1 + D.card * (L+1) * (e+1) := by
  let S := used W x D
  have hS : S.card ≤ D.card * (L+1) := card_used W x D hW
  let hits (w : V) := Z.filter (fun z ↦ R x z ∧ w ∈ W x z)
  have hc : (S.biUnion hits).card ≤ S.card * e :=
    Finset.card_biUnion_le.trans <| by simpa using Finset.sum_le_sum (fun w (_ : w ∈ S) ↦ hload w)
  change (insert x (S ∪ S.biUnion hits)).card ≤ _
  have hi := Finset.card_insert_le x (S ∪ S.biUnion hits)
  have hu := Finset.card_union_le S (S.biUnion hits)
  calc
    _ ≤ 1 + S.card * (e+1) := by rw [Nat.mul_succ]; omega
    _ ≤ _ := by gcongr

private lemma extend_clean (R : V → V → Prop) (W : V → V → Finset V) {Z D : Finset V}
    {x z : V} (hD : Clean R W x D) (hz : z ∈ Z) (hr : R x z) (hzw : z ∉ W x z)
    (hne : z ∉ forbidden R W Z x D) : z ∉ D ∧ Clean R W x (insert z D) := by
  have hne' : z ≠ x ∧ z ∉ used W x D ∧
      ∀ w ∈ used W x D, ¬ (R x z ∧ w ∈ W x z) := by
    simpa [forbidden, hz] using hne
  rcases hne' with ⟨hzx, hzs, hw⟩
  have hd : z ∉ D := fun hz' ↦ hzs <| mem_union_left _ hz'
  have hnw : ∀ u ∈ D, z ∉ W x u := fun u hu h ↦ hzs <| mem_union_right _ <| mem_biUnion.mpr ⟨u,hu,h⟩
  have hdis : Disjoint (W x z) (used W x D) := Finset.disjoint_left.mpr (fun w hw' hs ↦ hw w hs ⟨hr,hw'⟩)
  have hdisD : Disjoint (W x z) D := hdis.mono_right (Finset.subset_union_left)
  have hdisW : ∀ u ∈ D, Disjoint (W x z) (W x u) := fun u hu ↦
    hdis.mono_right fun y hy ↦ mem_union_right _ <| mem_biUnion.mpr ⟨u,hu,hy⟩
  refine ⟨hd, ?_, ?_, ?_⟩
  · simp [hzx.symm, hD.1]
  · intro u hu
    rcases mem_insert.mp hu with rfl|hu
    · exact ⟨hr, Finset.disjoint_insert_right.mpr ⟨hzw, hdisD⟩⟩
    · exact ⟨(hD.2.1 u hu).1, Finset.disjoint_insert_right.mpr ⟨hnw u hu, (hD.2.1 u hu).2⟩⟩
  · intro u hu v hv huv
    rcases mem_insert.mp hu with huu|hu'
    · subst u; exact hdisW v ((mem_insert.mp hv).resolve_left (Ne.symm huv))
    · rcases mem_insert.mp hv with hvv|hv'
      · subst v; exact (hdisW u hu').symm
      · exact hD.2.2 u hu' v hv' huv

/-- Double counting: if every row contains `b` columns, some column contains at least a `b/Z.card`
    fraction of the rows, stated without division. -/
lemma exists_large_column {U Z : Finset V} (hZ : Z.Nonempty) (P : V → V → Prop) {b : ℕ}
    (hP : ∀ x ∈ U, b ≤ (Z.filter (P x)).card) :
    ∃ y ∈ Z, U.card * b ≤ Z.card * (U.filter (fun x ↦ P x y)).card := by
  obtain ⟨y, hy, hmax⟩ := Finset.exists_max_image Z (fun y ↦ (U.filter fun x ↦ P x y).card) hZ
  refine ⟨y,hy,?_⟩
  calc
    _ = ∑ _x ∈ U, b := by simp
    _ ≤ ∑ x ∈ U, (Z.filter (P x)).card := Finset.sum_le_sum hP
    _ = ∑ z ∈ Z, (U.filter (fun x ↦ P x z)).card := by
      simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
    _ ≤ _ := by simpa using Finset.sum_le_sum hmax

/-- Finite reservoir extraction. All constants appear explicitly, without asymptotics. Actives in `X`
    must have compatibility degree at least `b + 1 + p*(L+1)*(e+1)` in `Z`. `e` controls the load of
    a single witness for a fixed active as the dummy candidate ranges over `Z`. -/
theorem exists_reservoir {X Z : Finset V} (hX : X.Nonempty) (R : V → V → Prop)
    (W : V → V → Finset V) {p b L e : ℕ} (hb : 0 < b)
    (hW : ∀ x ∈ X, ∀ z ∈ Z, R x z → (W x z).card ≤ L ∧ z ∉ W x z)
    (hload : ∀ x ∈ X, ∀ w, (Z.filter (fun z ↦ R x z ∧ w ∈ W x z)).card ≤ e)
    (hdeg : ∀ x ∈ X, b + 1 + p * (L+1) * (e+1) ≤ (Z.filter (R x)).card) :
    ∃ D ⊆ Z, D.card = p ∧ ∃ U ⊆ X,
      X.card * b ^ p ≤ Z.card ^ p * U.card ∧ ∀ x ∈ U, Clean R W x D := by
  classical
  have hZ : Z.Nonempty := by
    obtain ⟨x,hx⟩ := hX
    have hpos : 0 < (Z.filter (R x)).card := by have := hdeg x hx; omega
    exact (Finset.card_pos.mp hpos).mono (Finset.filter_subset _ _)
  suffices ∀ j ≤ p, ∃ D ⊆ Z, D.card = j ∧ ∃ U ⊆ X,
      X.card * b ^ j ≤ Z.card ^ j * U.card ∧ ∀ x ∈ U, Clean R W x D from this p le_rfl
  intro j
  induction j with
  | zero =>
    intro _; refine ⟨∅, empty_subset _, rfl, X, Subset.rfl, by simp, ?_⟩
    simp [Clean]
  | succ j ih =>
    intro hj
    obtain ⟨D,hDZ,hjD,U,hUX,hc,hu⟩ := ih (by omega)
    have hUn : U.Nonempty := by
      apply card_pos.mp
      by_contra! h
      have hzero : U.card = 0 := by omega
      simp only [hzero, Nat.mul_zero, nonpos_iff_eq_zero, Nat.mul_eq_zero] at hc
      rcases hc with h|h
      · have := Finset.card_pos.mpr hX; omega
      · exact (Nat.pow_pos hb (n := j)).ne' h
    let P (x z : V) := R x z ∧ z ∉ forbidden R W Z x D
    have hP : ∀ x ∈ U, b ≤ (Z.filter (P x)).card := by
      intro x hx
      have hbound := card_forbidden R W Z x D (fun z hz ↦ (hW x (hUX hx) z (hDZ hz) ((hu x hx).2.1 z hz).1).1) (hload x (hUX hx))
      have hs : Z.filter (P x) = Z.filter (R x) \ forbidden R W Z x D := by ext; simp [P, and_assoc]
      rw [hs]
      have hcsub := Finset.le_card_sdiff (forbidden R W Z x D) (Z.filter (R x))
      rw [hjD] at hbound
      have hdeg' := hdeg x (hUX hx)
      have hp : j * (L+1) * (e+1) ≤ p * (L+1) * (e+1) := by gcongr; omega
      omega
    obtain ⟨z,hz,hcol⟩ := exists_large_column (U := U) hZ P (b := b) (fun x hx ↦ by convert! hP x hx using 2; ext; simp)
    let U' := U.filter (fun x ↦ P x z)
    have hcol' : U.card * b ≤ Z.card * U'.card := by
      convert! hcol using 3
      ext; simp [U']
    have hUn' : U'.Nonempty := by
      apply card_pos.mp
      by_contra! h
      have hzero : U'.card = 0 := by omega
      rw [hzero, Nat.mul_zero] at hcol'
      exact (Nat.mul_pos (card_pos.mpr hUn) hb).not_ge hcol'
    have hcl : ∀ x ∈ U', z ∉ D ∧ Clean R W x (insert z D) := by
      intro x hx
      obtain ⟨hx,hr,hf⟩ := mem_filter.mp hx
      exact extend_clean R W (hu x hx) hz hr (hW x (hUX hx) z hz hr).2 hf
    have hzD := (hcl _ hUn'.choose_spec).1
    refine ⟨insert z D, Finset.insert_subset hz hDZ, by simp [hzD,hjD], U',
      Subset.trans (filter_subset _ _) hUX, ?_, fun x hx ↦ (hcl x hx).2⟩
    calc
      X.card * b^(j+1) = (X.card * b^j) * b := by ring
      _ ≤ (Z.card ^ j * U.card) * b := Nat.mul_le_mul_right b hc
      _ = Z.card ^ j * (U.card * b) := Nat.mul_assoc ..
      _ ≤ Z.card ^ j * (Z.card * U'.card) := Nat.mul_le_mul_left _ hcol'
      _ = _ := by ring

private theorem sum_filter_le_good (Z : Finset V) (R : V → V → Prop) (Q t : ℕ) (hQ : Z.card ≤ Q) :
    ∑ x ∈ Z, (Z.filter (R x)).card ≤ Q*t + Q*(Z.filter (fun x ↦ t ≤ (Z.filter (R x)).card)).card := by
  let X := Z.filter (fun x ↦ t ≤ (Z.filter (R x)).card)
  have hp : ∀ x ∈ Z, (Z.filter (R x)).card ≤ t + if x ∈ X then Q else 0 := by
    intro x hx
    by_cases h : x ∈ X
    · simp only [if_pos h]
      exact (Finset.card_filter_le _ _).trans (by omega)
    · have ht : ¬ t ≤ (Z.filter (R x)).card := by intro ht; exact h (Finset.mem_filter.mpr ⟨hx,ht⟩)
      simp only [if_neg h,add_zero]; omega
  apply (Finset.sum_le_sum hp).trans
  rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.inter_eq_right.mpr (Finset.filter_subset _ _)]
  simp only [Finset.sum_const, Nat.nsmul_eq_mul]
  change Z.card * t + X.card * Q ≤ _
  rw [Nat.mul_comm X.card Q]
  gcongr

/-- Pools associated to several anchors (in a single vertex type). -/
structure Pools [Fintype V] (Z : V → Finset V) (R : V → V → V → Prop)
    (W : V → V → V → Finset V) (p : ℕ) where
  U : V → Finset V
  D : V → Finset V
  usub a : U a ⊆ Z a
  dsub a : D a ⊆ Z a
  dcard a : (U a).Nonempty → (D a).card = p
  clean a x : x ∈ U a → Clean (R a) (W a) x (D a)

/-- Total compatibility mass, with ordered pairs inside each anchor neighborhood. -/
noncomputable def richMass [Fintype V] (Z : V → Finset V) (R : V → V → V → Prop) : ℕ :=
  ∑ a, ∑ x ∈ Z a, ((Z a).filter (R a x)).card

/-- Weighted aggregate estimate controlling how many host incidences retain usable reservoirs. -/
theorem exists_pools [Fintype V] (Z : V → Finset V) (R : V → V → V → Prop)
    (W : V → V → V → Finset V) (p : ℕ) {b Q e L : ℕ} (hb : 0 < b) (hQ : ∀ a, (Z a).card ≤ Q)
    (hw : ∀ a, ∀ x ∈ Z a, ∀ z ∈ Z a, R a x z → (W a x z).card ≤ L ∧ z ∉ W a x z)
    (hl : ∀ a, ∀ x ∈ Z a, ∀ w, ((Z a).filter (fun z ↦ R a x z ∧ w ∈ W a x z)).card ≤ e) :
    ∃ S : Pools Z R W p, richMass Z R * b^p ≤
      Fintype.card V * Q * (b+1+p*(L+1)*(e+1)) * b^p + Q^(p+1) * ∑ a, (S.U a).card := by
  let t := b+1+p*(L+1)*(e+1)
  let X (a : V) := (Z a).filter (fun x ↦ t ≤ ((Z a).filter (R a x)).card)
  have hX (a : V) : X a ⊆ Z a := Finset.filter_subset _ _
  have hex (a : V) : ∃ (D U : Finset V), D ⊆ Z a ∧ U ⊆ X a ∧ (U.Nonempty → D.card = p) ∧
      (∀ x ∈ U, Clean (R a) (W a) x D) ∧ (X a).card * b^p ≤ Q^p * U.card := by
    by_cases h : (X a).Nonempty
    · obtain ⟨D,hDZ,hp,U,hUX,hc,hcl⟩ := exists_reservoir (Z := Z a) h (R a) (W a) hb
        (fun x hx ↦ hw a x (hX a hx)) (fun x hx ↦ hl a x (hX a hx))
        (fun _ hx ↦ (Finset.mem_filter.mp hx).2)
      exact ⟨D,U,hDZ,hUX,fun _ ↦ hp,hcl,hc.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (hQ a) p))⟩
    · have h := Finset.not_nonempty_iff_eq_empty.mp h
      exact ⟨∅,∅,by simp,by simp,by simp,by simp,by simp [h]⟩
  choose D U hDZ hUX hc hcl hsize using hex
  let S : Pools Z R W p := ⟨U,D,fun a ↦ (hUX a).trans (hX a),hDZ,hc,hcl⟩
  refine ⟨S,?_⟩
  have he (a : V) : (∑ x ∈ Z a, ((Z a).filter (R a x)).card) * b^p ≤ Q*t*b^p + Q^(p+1)*(U a).card := by
    have hbase := Nat.mul_le_mul_right (b^p) (sum_filter_le_good (Z a) (R a) Q t (hQ a))
    change _ ≤ (Q*t + Q*(X a).card) * b^p at hbase
    apply hbase.trans
    have hw := Nat.mul_le_mul_left Q (hsize a)
    rw [Nat.add_mul, Nat.mul_assoc]
    simpa [pow_succ, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using Nat.add_le_add_left hw (Q*t*b^p)
  simpa [richMass, S, t, ← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    Nat.mul_assoc] using Finset.sum_le_sum (s := Finset.univ) (fun a _ ↦ he a)

open SimpleGraph

/-- The exact fine residual test; `T a` is the macro-neighbor list including `a`. -/
noncomputable def commonList [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : V → Finset V) (a x z : V) : Finset V := (G.neighborFinset x ∩ G.neighborFinset z) \ T a

def Rich [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (T : V → Finset V)
    (a x z : V) : Prop := x ≠ z ∧ 5 ≤ (commonList G T a x z).card

private noncomputable def chooseFive (S : Finset V) : Finset V :=
  if h : 5 ≤ S.card then (Finset.exists_subset_card_eq h).choose else ∅
private lemma five_sub (S : Finset V) : chooseFive S ⊆ S := by
  unfold chooseFive; split_ifs with h
  · exact (Finset.exists_subset_card_eq h).choose_spec.1
  · simp
private lemma five_card (S : Finset V) (h : 5 ≤ S.card) : (chooseFive S).card = 5 := by
  simp [chooseFive, h, (Finset.exists_subset_card_eq h).choose_spec]

/-- All markers associated to a potential active `x` at one anchor. -/
noncomputable def mask (D : Finset V) (W : V → V → Finset V) (x : V) : Finset V := D.biUnion (W x)

/-- `a` has usable active pool, a dummy reservoir, and marker lists with bounded conflicts. -/
structure GraphPools [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (p u : ℕ) where
  U : V → Finset V
  D : V → Finset V
  W : V → V → V → Finset V
  usub a : U a ⊆ G.neighborFinset a
  dsub a : D a ⊆ G.neighborFinset a
  dcard a : (U a).Nonempty → (D a).card = p
  edges a x z w : w ∈ W a x z → G.Adj x w ∧ G.Adj z w
  five a x : x ∈ U a → ∀ z ∈ D a, (W a x z).card = 5
  clear a x : x ∈ U a → ∀ z ∈ D a, Disjoint (W a x z) (D a)
  within a x : x ∈ U a → ∀ z ∈ D a, ∀ z' ∈ D a, z ≠ z' → Disjoint (W a x z) (W a x z')
  conflict a x : x ∈ U a → ((U a).filter (fun y ↦ ¬ Disjoint (mask (D a) (W a) x) (mask (D a) (W a) y))).card ≤ u

/-- Graph-level finite certificate. Constants in the bound independent of the denominator scale `n`. -/
theorem graph_pools [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (T : V → Finset V)
    (p : ℕ) {b Q e : ℕ} (hb : 0 < b) (hQ : ∀ a, G.degree a ≤ Q)
    (hmacro : ∀ a w, w ∉ T a → (G.neighborFinset a ∩ G.neighborFinset w).card ≤ e) :
    ∃ S : GraphPools G p (p*5*e), richMass (fun a ↦ G.neighborFinset a) (Rich G T) * b^p ≤
      Fintype.card V * Q * (b+1+p*6*(e+1)) * b^p + Q^(p+1) * ∑ a, (S.U a).card := by
  let W (a x z : V) := chooseFive (commonList G T a x z)
  have hw (a x z w) (hw : w ∈ W a x z) : G.Adj x w ∧ G.Adj z w ∧ w ∉ T a := by
    obtain ⟨hw',hn⟩ := mem_sdiff.mp (five_sub _ hw)
    obtain ⟨hx,hz⟩ := mem_inter.mp hw'
    exact ⟨(G.mem_neighborFinset x w).mp hx, (G.mem_neighborFinset z w).mp hz, hn⟩
  have hload (a x w : V) : ((G.neighborFinset a).filter (fun z ↦ Rich G T a x z ∧ w ∈ W a x z)).card ≤ e := by
    by_cases hn : w ∈ T a
    · have he : (G.neighborFinset a).filter (fun z ↦ Rich G T a x z ∧ w ∈ W a x z) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro z hz; exact (hw a x z w (Finset.mem_filter.mp hz).2.2).2.2 hn
      simp [he]
    · apply (Finset.card_le_card ?_).trans (hmacro a w hn)
      intro z hz
      rcases Finset.mem_filter.mp hz with ⟨hz,_,hw'⟩
      exact mem_inter.mpr ⟨hz,(G.mem_neighborFinset w z).mpr (hw a x z w hw').2.1.symm⟩
  obtain ⟨S, hS⟩ := exists_pools (fun a ↦ G.neighborFinset a) (Rich G T) W p (L := 5) hb (fun a ↦ by simpa using hQ a)
    (fun a x _ z _ hz ↦ ⟨(five_card _ hz.2).le, fun h ↦ (hw a x z z h).2.1.ne rfl⟩)
    (fun a x _ ↦ hload a x)
  have hc (a x) (hx : x ∈ S.U a) : ((S.U a).filter (fun y ↦ ¬ Disjoint (mask (S.D a) (W a) x) (mask (S.D a) (W a) y))).card ≤ p*5*e := by
    let M := mask (S.D a) (W a) x
    have hM : M.card ≤ p*5 := by
      apply card_biUnion_le.trans
      have h (z) (hz : z ∈ S.D a) : (W a x z).card ≤ 5 := (five_card _ ((S.clean a x hx).2.1 z hz).1.2).le
      simpa [S.dcard a ⟨x,hx⟩] using sum_le_sum h
    let hits (w : V) := G.neighborFinset a ∩ G.neighborFinset w
    have hMload : ∀ w ∈ M, (hits w).card ≤ e := by
      intro w hw'
      obtain ⟨z,_,hz⟩ := mem_biUnion.mp hw'
      exact hmacro a w (hw a x z w hz).2.2
    apply (Finset.card_le_card (t := M.biUnion hits) ?_).trans
    · exact card_biUnion_le.trans <| (show (∑ w ∈ M, (hits w).card) ≤ M.card * e by simpa using Finset.sum_le_sum hMload).trans (Nat.mul_le_mul_right e hM)
    · intro y hy
      rcases mem_filter.mp hy with ⟨hy,hb'⟩
      rcases Finset.not_disjoint_iff.mp hb' with ⟨w,hwx,hwy⟩
      rcases mem_biUnion.mp hwy with ⟨z,_,hz⟩
      exact mem_biUnion.mpr ⟨w,hwx,mem_inter.mpr ⟨S.usub a hy, (G.mem_neighborFinset w y).mpr (hw a y z w hz).1.symm⟩⟩
  refine ⟨⟨S.U,S.D,W,S.usub,S.dsub,S.dcard,fun a x z w hw' ↦ ⟨(hw a x z w hw').1,(hw a x z w hw').2.1⟩,?_,?_,?_,hc⟩,?_⟩
  · exact fun a x hx z hz ↦ five_card _ ((S.clean a x hx).2.1 z hz).1.2
  · exact fun a x hx z hz ↦ ((S.clean a x hx).2.1 z hz).2
  · exact fun a x hx ↦ (S.clean a x hx).2.2
  · exact hS

open Filter

set_option maxHeartbeats 1200000 in
/-- Tuned extraction: large residual mass supplies a positive-density pool relation with conflict
    load `5*p*ceil(η*sqrt n)`. Its density constant `ν` is fixed **before** choosing `η`. -/
theorem eventual_graph_pools (p : ℕ) {K ε : ℝ} (hK : 0 < K) (hε : 0 < ε) :
    ∃ ν : ℝ, 0 < ν ∧ ∃ ηmax : ℝ, 0 < ηmax ∧ ∀ η : ℝ, 0 < η → η ≤ ηmax →
      ∀ᶠ n : ℕ in atTop, ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T : Fin n → Finset (Fin n)),
        (∀ a, (G.degree a : ℝ) ≤ K * Real.sqrt n) →
        (∀ a w, w ∉ T a → (G.neighborFinset a ∩ G.neighborFinset w).card ≤ ⌈η * Real.sqrt n⌉₊) →
        ε * (n : ℝ)^2 ≤ (richMass (fun a ↦ G.neighborFinset a) (Rich G T) : ℝ) →
        ∃ S : GraphPools G p (p*5*⌈η * Real.sqrt n⌉₊),
          ν * (n : ℝ) * Real.sqrt n ≤ ((∑ a, (S.U a).card : ℕ) : ℝ) := by
  let A := K+1
  let C := ε/(16*A)
  let r := A/C
  let B := A*r^p
  have hA : 0 < A := by dsimp [A]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hr : 0 < r := by dsimp [r]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨(ε/2)/B, by positivity, C/(6*(p:ℝ)+1), by positivity, ?_⟩
  intro η hη hηsmall
  have hq_inf : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hq_inf.eventually_ge_atTop 1, hq_inf.eventually_ge_atTop ((2+12*(p:ℝ))/C)] with n hn1 hn2
  let q : ℝ := Real.sqrt n
  change 1 ≤ q at hn1
  change (2+12*(p:ℝ))/C ≤ q at hn2
  have qpos : 0 < q := by linarith
  have qsq : q^2 = n := Real.sq_sqrt (by positivity)
  have nn : 0 ≤ (n:ℝ) := by positivity
  let b := ⌈C*q⌉₊
  let Q := ⌈K*q⌉₊
  let e := ⌈η*q⌉₊
  have hb1 : C*q ≤ (b:ℝ) := Nat.le_ceil _
  have hb0 : 0 < (b:ℝ) := (mul_pos hC qpos).trans_le hb1
  have hbr : (b:ℝ) ≤ C*q+1 := (Nat.ceil_lt_add_one (mul_nonneg hC.le qpos.le)).le
  have hQr : (Q:ℝ) ≤ A*q := by
    have := Nat.ceil_lt_add_one (mul_nonneg hK.le qpos.le)
    change (Q:ℝ) < _ at this
    dsimp [A]; nlinarith
  have her : (e:ℝ) ≤ η*q+1 := (Nat.ceil_lt_add_one (mul_nonneg hη.le qpos.le)).le
  have hηmul : 6*(p:ℝ)*η ≤ C := by
    have := (le_div_iff₀ (by positivity)).mp hηsmall
    nlinarith
  have hthresh : (b:ℝ)+1+(p:ℝ)*6*((e:ℝ)+1) ≤ 3*C*q := by
    have := (div_le_iff₀ hC).mp hn2
    nlinarith [mul_le_mul_of_nonneg_left her (by positivity : 0 ≤ (p:ℝ)*6),
      mul_le_mul_of_nonneg_right hηmul qpos.le]
  have hcoef : 3*C*A ≤ ε/2 := by
    have : C*(16*A)=ε := div_mul_cancel₀ ε (by positivity)
    nlinarith
  have hfirst : (n:ℝ)*Q*(b+1+p*(6:ℝ)*(e+1)) ≤ (ε/2)*(n:ℝ)^2 := calc
    _ ≤ (n:ℝ)*(A*q)*(3*C*q) := by gcongr
    _ = (3*C*A)*n*q^2 := by ring
    _ ≤ _ := by rw [qsq]; nlinarith [mul_le_mul_of_nonneg_right hcoef (sq_nonneg (n:ℝ))]
  have hQr' : (Q:ℝ) ≤ r*b := calc
    _ ≤ A*q := hQr
    _ = r*(C*q) := by dsimp [r]; field_simp
    _ ≤ _ := by gcongr
  have hQs : (Q:ℝ)^(p+1) ≤ B*q*(b:ℝ)^p := calc
    _ = (Q:ℝ)*(Q:ℝ)^p := by ring
    _ ≤ (A*q)*(r*b)^p := by gcongr
    _ = _ := by dsimp [B]; rw [mul_pow]; ring
  intro G _ T hd hm hmass
  obtain ⟨S,hcount⟩ := graph_pools G T p (e := e) (b := b) (by exact_mod_cast hb0)
    (Q := Q) (fun a ↦ (hd a).trans (Nat.le_ceil _) |> fun h ↦ by exact_mod_cast h)
    (fun a w h ↦ by convert! hm a w h using 2; ext; simp)
  refine ⟨S,?_⟩
  let mass : ℕ := richMass (fun a ↦ G.neighborFinset a) (Rich G T)
  let u : ℕ := ∑ a, (S.U a).card
  have hcount' : (mass:ℝ)*(b:ℝ)^p ≤ (n:ℝ)*Q*(b+1+p*(6:ℝ)*(e+1))*(b:ℝ)^p + (Q:ℝ)^(p+1)*u := by
    change mass * b^p ≤ Fintype.card (Fin n)*Q*(b+1+p*6*(e+1))*b^p + Q^(p+1)*u at hcount
    rw [Fintype.card_fin] at hcount
    exact_mod_cast hcount
  change ε*(n:ℝ)^2 ≤ (mass:ℝ) at hmass
  have hu : 0 ≤ (u:ℝ) := Nat.cast_nonneg u
  have hrem : (ε/2*(n:ℝ)^2)*(b:ℝ)^p ≤ (B*q*(u:ℝ))*(b:ℝ)^p := by
    nlinarith only [hcount',mul_le_mul_of_nonneg_right hmass (pow_nonneg hb0.le p),
      mul_le_mul_of_nonneg_right hfirst (pow_nonneg hb0.le p),
      mul_le_mul_of_nonneg_right hQs hu]
  have hm := (le_of_mul_le_mul_right hrem (pow_pos hb0 p))
  change ε/2/B*n*q ≤ (u:ℝ)
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hB]
  apply (mul_le_mul_iff_of_pos_right qpos).mp
  nlinarith only [hm,show ε/2*n*q*q = ε/2*(n:ℝ)^2 by linear_combination ε/2*n*qsq]

end Erdos713.Reservoir
