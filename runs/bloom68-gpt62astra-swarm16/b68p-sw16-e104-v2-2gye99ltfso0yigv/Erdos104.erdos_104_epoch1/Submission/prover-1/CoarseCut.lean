import Submission.CoarseFibers
noncomputable section
namespace Erdos104.Coarse.Layout
open Filter Topology MvPolynomial SignRadical CircleRadChart CoarseSigns MatchingWall E104Partition
open scoped BigOperators
attribute [local instance low] Classical.propDecidable
variable {E U V : Type*}
private abbrev signs {ι σ : Type*} (F : ι → RPoly σ) (x : σ → ℝ) : ι → SignType :=
  fun i ↦ SignType.sign (eval x (F i))
private theorem signs_strict {ι σ : Type*} [Fintype ι] {F : ι → RPoly σ} {x : σ → ℝ}
    (h : eval x (∏ i, F i) ≠ 0) (i : ι) : signs F x i ≠ 0 :=
  sign_ne_zero.mpr ((eval_wall_ne_zero_iff F x).mp h i)
private def signNeighborhood {R : ℕ} (P : Idx 2 R → RPoly (Fin 2)) (x : RP) : Set (RP × RP) :=
  {z | eval (vec x) (∏ i, P i) ≠ 0 → signs P (vec z.1) = signs P (vec x)}
private theorem signNeighborhood_mem {R : ℕ} (P : Idx 2 R → RPoly (Fin 2)) (x y : RP) :
    signNeighborhood P x ∈ 𝓝 (x, y) := by
  by_cases hx : eval (vec x) (∏ i, P i) ≠ 0
  · have hc : Continuous (fun z : RP × RP ↦ vec z.1) := by
      apply continuous_pi
      intro i
      fin_cases i
      · exact continuous_fst.fst
      · exact continuous_fst.snd
    have hs := locally_constant_signs P (vec x) ((eval_wall_ne_zero_iff P _).mp hx)
    exact ((hc.continuousAt (x := (x, y))).tendsto.eventually hs).mono fun _ hz _ ↦ hz
  · exact Eventually.of_forall fun _ h ↦ (hx h).elim
private theorem card_on_labels (S : Finset E) (a : E → Prop) [DecidablePred a] :
    (Finset.univ.filter fun e : S ↦ a (e : E)).card = (S.filter a).card := by
  rw [Finset.univ_eq_attach, Finset.filter_attach, Finset.card_map, Finset.card_attach]
private structure Motion (D : Layout E U V) (S : Finset E) {R : ℕ}
    (P : Idx 2 R → RPoly (Fin 2)) (N d : ℕ) where
  rowShift : U → RP
  colShift : V → RP
  q : E → RP × RP
  row_graph : ∀ e ∈ S, (q e).2 = (D.ucode (D.row e)).graph D.P D.Q (q e).1 + rowShift (D.row e)
  col_graph : ∀ e ∈ S, (q e).2 = (D.vcode (D.col e)).graph D.P D.Q (q e).1 + colShift (D.col e)
  stable : ∀ e ∈ S, eval (vec (D.anchor e)) (∏ i, P i) ≠ 0 →
    signs P (vec (q e).1) = signs P (vec (D.anchor e))
  wall : ∀ f : RPoly (Fin 4), f ≠ 0 → f.totalDegree ≤ d →
    (S.filter fun e ↦ eval (planePairHomeomorphFin4 (q e)) f = 0).card ≤ 2 * N * ((d+1)^4-1)
private theorem exists_motion [DecidableEq U] [DecidableEq V] (D : Layout E U V)
    (S : Finset E) {R N d : ℕ} (P : Idx 2 R → RPoly (Fin 2))
    (hu : ∀ u, (S.filter fun e ↦ D.row e = u).card ≤ N)
    (hv : ∀ v, (S.filter fun e ↦ D.col e = v).card ≤ N) : Nonempty (Motion D S P N d) := by
  classical
  obtain ⟨h, -, r, hg, hw⟩ := exists_shifted_graph_pairs
    (fun e : S ↦ D.row e) (fun e : S ↦ D.col e)
    (fun u ↦ (D.ucode u).graph D.P D.Q) (fun v ↦ (D.vcode v).graph D.P D.Q)
    (fun e ↦ D.anchor e) (D := d) (N := N)
    (fun u ↦ (card_on_labels S (fun e ↦ D.row e = u)).le.trans (hu u))
    (fun v ↦ (card_on_labels S (fun e ↦ D.col e = v)).le.trans (hv v))
    (fun e ↦ D.du e) (fun e ↦ D.dv e) (fun e ↦ D.root e) (fun e ↦ D.transverse e)
    (W := Set.univ) univ_mem (fun e ↦ signNeighborhood P (D.anchor e))
    (fun e ↦ signNeighborhood_mem P (D.anchor e) _)
  let q (e : E) : RP × RP := if he : e ∈ S then r ⟨e, he⟩ else 0
  have hq (e : S) : q e = r e := dif_pos e.property
  refine ⟨⟨h.1, h.2, q, ?_, ?_, ?_, ?_⟩⟩
  · intro e he
    simpa only [q, dif_pos he] using (hg ⟨e, he⟩).2.1
  · intro e he
    simpa only [q, dif_pos he] using (hg ⟨e, he⟩).2.2
  · intro e he hne
    simpa only [q, dif_pos he] using (hg ⟨e, he⟩).1 hne
  · intro f hf hd
    rw [← card_on_labels S (fun e ↦ eval (planePairHomeomorphFin4 (q e)) f = 0)]
    simpa only [hq] using hw f hf hd
private theorem half_off_walls (S : Finset E) (a b : E → Prop) [DecidablePred a] [DecidablePred b]
    (ha : 4 * (S.filter a).card ≤ S.card) (hb : 4 * (S.filter b).card ≤ S.card) :
    S.card ≤ 2 * (S.filter fun e ↦ ¬a e ∧ ¬b e).card := by
  classical
  let T := S.filter fun e ↦ ¬a e
  have h₁ : (S.filter a).card + T.card = S.card := Finset.card_filter_add_card_filter_not a
  have h₂ := Finset.card_filter_add_card_filter_not (s := T) b
  have h₃ : (T.filter b).card ≤ (S.filter b).card :=
    Finset.card_le_card (Finset.filter_subset_filter b (Finset.filter_subset _ _))
  have h : S.card ≤ 2 * (T.filter fun e ↦ ¬b e).card := by omega
  simpa only [T, Finset.filter_filter] using h
private theorem child_width_le {B : Bisector} {R p L : ℕ} {W : Finset RP} (x : RP)
    (hr : 1 ≤ R) (hW : W.card ≤ L * R^(p+2)) : (child B R W x).card ≤ L * R^p := by
  apply Nat.le_of_mul_le_mul_left (c := R^2) _ (Nat.pow_pos hr)
  calc
    _ ≤ W.card := child_size B R W x
    _ ≤ L * R^(p+2) := hW
    _ = R^2 * (L * R^p) := by rw [pow_add]; ac_rfl
private theorem strict_mass_le {R p L K m n : ℕ} (hr : 1 ≤ R) (hb : R^4 * m ≤ n)
    (h : n ≤ K * (L * R^(p+2))^2) : m ≤ K * L^2 * R^(2*p) := by
  apply Nat.le_of_mul_le_mul_left (c := R^4) _ (Nat.pow_pos hr)
  calc
    _ ≤ K * (L * R^(p+2))^2 := hb.trans h
    _ = R^4 * (K * L^2 * R^(2*p)) := by rw [pow_add, Nat.mul_comm 2 p, pow_mul]; ring
private abbrev Code (R : ℕ) := JointIdx R → SignType
private def windowFor {R : ℕ} (P : Idx 2 R → RPoly (Fin 2)) (W : Finset RP) (c : Code R) :
    Finset RP := W.filter fun y ↦ signs P (vec y) = fun i ↦ c (.inl i)
private theorem first_two (z : RP × RP) :
    (fun j : Fin 2 ↦ planePairHomeomorphFin4 z (Fin.castAdd 2 j)) = vec z.1 := by
  funext j
  fin_cases j <;> rfl
private theorem dictionary_at (B : Bisector) {R : ℕ} (W : Finset RP)
    (Q : Idx 4 R → RPoly (Fin 4)) (x : RP) (z : RP × RP) (c : Code R) :
    let P := unary B R vec W
    x ∈ W → eval (vec x) (∏ i, P i) ≠ 0 → signs P (vec z.1) = signs P (vec x) →
      signs (joint P Q) (planePairHomeomorphFin4 z) = c →
      x ∈ windowFor P W c ∧ child B R W x = windowFor P W c := by
  intro P hx hoff hs hc
  have hlabel : signs P (vec x) = fun i ↦ c (.inl i) := by
    rw [← hs, ← hc]
    funext i
    change _ = SignType.sign (eval _ (joint P Q (.inl i)))
    rw [joint_left, first_two]
  refine ⟨Finset.mem_filter.mpr ⟨hx, hlabel⟩, ?_⟩
  change (if ∀ i, signs P (vec x) i ≠ 0 then
    W.filter (fun y ↦ signs P (vec y) = signs P (vec x)) else ∅) = windowFor P W c
  rw [if_pos (signs_strict hoff), hlabel]
  rfl
private theorem strict_ambient_cap {R : ℕ} (P : Idx 2 R → RPoly (Fin 2))
    (Q : Idx 4 R → RPoly (Fin 4)) (z : E → Fin 4 → ℝ) (S g : Finset E)
    (hg : ∀ e ∈ g, e ∈ S ∧ eval (z e) (∏ j, Q j) ≠ 0)
    (hcap : ∀ τ : Idx 4 R → SignType, (∀ j, τ j ≠ 0) →
      R^4 * (S.filter fun e ↦ signs Q (z e) = τ).card ≤ S.card) :
    let code := fun e ↦ signs (joint P Q) (z e)
    ∀ c ∈ g.image code, R^4 * (g.filter fun e ↦ code e = c).card ≤ S.card := by
  intro code c hc
  let τ := fun j ↦ c (.inr j)
  have right {e : E} (he : code e = c) : signs Q (z e) = τ :=
    congrArg (fun s : Code R ↦ fun j ↦ s (.inr j)) he
  obtain ⟨e, he, hec⟩ := Finset.mem_image.mp hc
  have hn (j) : τ j ≠ 0 := by
    rw [← right hec]
    exact signs_strict (hg e he).2 j
  have hsub : (g.filter fun k ↦ code k = c) ⊆ S.filter fun k ↦ signs Q (z k) = τ := by
    intro k hk
    obtain ⟨hkg, hkc⟩ := Finset.mem_filter.mp hk
    exact Finset.mem_filter.mpr ⟨(hg k hkg).1, right hkc⟩
  exact (Nat.mul_le_mul_left _ (Finset.card_le_card hsub)).trans (hcap τ hn)
private theorem sum_endpoint_cards {C A : Type*} [DecidableEq A] (t : Finset C)
    (portion : C → Finset E) (a : E → A) (S : Finset E) {M : ℕ}
    (sub : ∀ c ∈ t, portion c ⊆ S)
    (visits : ∀ u ∈ S.image a, (t.filter fun c ↦ u ∈ (portion c).image a).card ≤ M) :
    (∑ c ∈ t, ((portion c).image a).card) ≤ (S.image a).card * M := by
  classical
  let active := S.image a
  let rel (c : C) (u : A) := u ∈ (portion c).image a
  have above (c) (hc : c ∈ t) : active.bipartiteAbove rel c = (portion c).image a := by
    ext u
    exact Finset.mem_bipartiteAbove rel |>.trans
      ⟨And.right, fun hu ↦ ⟨Finset.image_subset_image (sub c hc) hu, hu⟩⟩
  calc
    _ = ∑ c ∈ t, (active.bipartiteAbove rel c).card :=
      Finset.sum_congr rfl fun c hc ↦ congrArg Finset.card (above c hc).symm
    _ = ∑ u ∈ active, (t.bipartiteBelow rel u).card :=
      Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow rel
    _ ≤ active.card * M := active.sum_le_card_nsmul _ M fun u hu ↦ visits u hu
private abbrev sheetCap (R : ℕ) : ℕ := (4*70^8*6+7)^2 * (80*R)^2
private theorem flat_on_sheet {z : RP × RP} {b : Atom} {X Y : CP →ₗ[ℝ] ℝ} {s : RP}
    (hz : z.2 = b.graph X Y z.1 + s) :
    planePairHomeomorphFin4 z = sheet b.b b.d b.k b.l X Y s (vec z.1) := by
  calc
    planePairHomeomorphFin4 z = planePairHomeomorphFin4 (z.1, b.graph X Y z.1 + s) :=
      congrArg planePairHomeomorphFin4 (Prod.ext rfl hz)
    _ = _ := Atom_flat b X Y s z.1
private theorem endpoint_load {A : Type*} [DecidableEq A] {R : ℕ} (hr : 1 ≤ R)
    (P : Idx 2 R → RPoly (Fin 2)) (Q : Idx 4 R → RPoly (Fin 4))
    (hdP : (∑ i, (P i).totalDegree) ≤ 16 * (R-1))
    (hdQ : (∑ i, (Q i).totalDegree) ≤ 64 * (R-1))
    (a : E → A) (atom : A → Atom) (shift : A → RP) (X Y : CP →ₗ[ℝ] ℝ)
    (q : E → RP × RP) (S g : Finset E) (hsub : g ⊆ S)
    (onGraph : ∀ e ∈ S, (q e).2 = (atom (a e)).graph X Y (q e).1 + shift (a e)) :
    let code := fun e ↦ signs (joint P Q) (planePairHomeomorphFin4 (q e))
    let t := g.image code
    let portion := fun c ↦ g.filter fun e ↦ code e = c
    (∑ c ∈ t, ((portion c).image a).card) ≤ (S.image a).card * sheetCap R := by
  intro code t portion
  apply sum_endpoint_cards t portion a S (fun _ _ ↦ (Finset.filter_subset ..).trans hsub)
  intro u _
  let b := atom u
  apply card_realized_codes _ (fun x ↦ signs (joint P Q) (sheet b.b b.d b.k b.l X Y (shift u) x))
    ?_ (sheet_visits hr P Q hdP hdQ b.b b.d b.k b.l X Y (shift u))
  intro c hc
  obtain ⟨e, he, heu⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hc).2
  obtain ⟨heg, hec⟩ := Finset.mem_filter.mp he
  have hz := flat_on_sheet (onGraph e (hsub heg))
  rw [heu] at hz
  exact ⟨vec (q e).1, (congrArg (signs (joint P Q)) hz).symm.trans hec⟩
private theorem load_budget {u v R p L K : ℕ} (hu : u ≤ L * R^(p+2)) (hv : v ≤ L * R^(p+2)) :
    u * sheetCap R + v * sheetCap R ≤ coarseC K * L * R^(p+4) := by
  calc
    _ ≤ (L * R^(p+2)) * sheetCap R + (L * R^(p+2)) * sheetCap R :=
      Nat.add_le_add (Nat.mul_le_mul_right _ hu) (Nat.mul_le_mul_right _ hv)
    _ = (2 * (4*70^8*6+7)^2 * 80^2) * L * R^(p+4) := by
      rw [show p+4 = (p+2)+2 by omega, pow_add R (p+2) 2]
      unfold sheetCap
      ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by unfold coarseC; omega))
theorem exists_rawCut [DecidableEq E] [DecidableEq U] [DecidableEq V]
    (D : Layout E U V) (B : E104Partition.Bisector) {S : Finset E} {W : Finset RP} {R p L K : ℕ}
    (hr : 1 ≤ R) (hFit : D.Fits S W (L * R^(p+2))) (hpairs : D.Fibers S K)
    (hunary : D.SmallWall S R)
    (hroom : 4 * (2 * (K * (L * R^(p+2))) * ((64 * (R-1)+1)^4-1)) ≤ S.card) :
    Nonempty (D.RawCut B S W R p L K) := by
  classical
  let P := unary B R vec W
  obtain ⟨hnP, hdP, -⟩ := unary_spec B R vec W
  obtain ⟨m⟩ := exists_motion D S (d := 64 * (R-1)) P
    (hpairs.row_cap hFit.cols) (hpairs.col_cap hFit.rows)
  let z (e : E) := planePairHomeomorphFin4 (m.q e)
  obtain ⟨Q, hnQ, hdQ, hcapQ⟩ := exists_partition_signs B (k := 4) (by decide) R S z
  change (∑ i, (Q i).totalDegree) ≤ 64 * (R-1) at hdQ
  let onP (e : E) := eval (vec (D.anchor e)) (∏ i, P i) = 0
  let onQ (e : E) := eval (z e) (∏ i, Q i) = 0
  let g := S.filter fun e ↦ ¬onP e ∧ ¬onQ e
  have hg : g ⊆ S := Finset.filter_subset ..
  have keep : S.card ≤ 2 * g.card := by
    apply half_off_walls S onP onQ
    · obtain ⟨hf, hd⟩ := product_wall hnP
      exact hunary _ hf (hd.trans hdP)
    · obtain ⟨hf, hd⟩ := product_wall hnQ
      exact (Nat.mul_le_mul_left 4 (m.wall _ hf (hd.trans hdQ))).trans hroom
  let code (e : E) : Code R := signs (joint P Q) (z e)
  let t := g.image code
  let portion (c : Code R) := g.filter fun e ↦ code e = c
  have hom (c : Code R) {e : E} (he : e ∈ portion c) :
      D.anchor e ∈ windowFor P W c ∧ child B R W (D.anchor e) = windowFor P W c := by
    obtain ⟨heg, hec⟩ := Finset.mem_filter.mp he
    obtain ⟨hes, hn, -⟩ := Finset.mem_filter.mp heg
    exact dictionary_at B W Q (D.anchor e) (m.q e) c (hFit.mem e hes) hn (m.stable e hes hn) hec
  refine ⟨{ t := t, portion := portion, window := windowFor P W
            sub := fun _ _ ↦ (Finset.filter_subset ..).trans hg
            disj := ?_, hom := fun c _ _ he ↦ hom c he, width := ?_, pass := ?_,
            count := ?_, mass := ?_, load := ?_ }⟩
  · intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro e hi hj
    exact hij ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2)
  · intro c hc
    obtain ⟨e, he, hec⟩ := Finset.mem_image.mp hc
    rw [← (hom c (Finset.mem_filter.mpr ⟨he, hec⟩)).2]
    exact child_width_le _ hr hFit.width
  · exact keep.trans_eq (congrArg (2 * ·) (Finset.card_eq_sum_card_image code g))
  · calc
      t.card ≤ (320*(R-1)+11)^4 := ambient_codes P Q g z hdP hdQ
      _ ≤ (331*R)^4 := Nat.pow_le_pow_left (by omega) 4
      _ = 331^4 * R^4 := mul_pow ..
      _ ≤ _ := Nat.mul_le_mul_right _ (by unfold coarseC; omega)
  · intro c hc
    have hq := strict_ambient_cap P Q z S g
      (fun e he ↦ ⟨hg he, (Finset.mem_filter.mp he).2.2⟩) hcapQ c hc
    refine (strict_mass_le hr hq (hpairs.total hFit)).trans ?_
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by unfold coarseC; omega))
  · have hu := endpoint_load hr P Q hdP hdQ D.row D.ucode m.rowShift D.P D.Q m.q S g hg m.row_graph
    have hv := endpoint_load hr P Q hdP hdQ D.col D.vcode m.colShift D.P D.Q m.q S g hg m.col_graph
    rw [Finset.sum_add_distrib]
    exact (Nat.add_le_add hu hv).trans (load_budget hFit.rows hFit.cols)
end Erdos104.Coarse.Layout
