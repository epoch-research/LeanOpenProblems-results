import Submission.EGBase

/-! # A local heavy-cycle lemma for bounded-degree directed graphs

Charge a visited vertex by the reciprocal of its outdegree. A walk is grown
in blocks of small charge, keeping a multiplicative potential for the number
of hits on *each outneighborhood*. The additive baseline is only `M²`: at
most `M²` neighborhoods can be hit by the next step. Thus there is no
`log (card X)` in the hypothesis. This is a deterministic block variant of
the heavy-path idea of Knierim, Larcher, Martinsson and Noever.
-/

namespace EG.Thin
open Finset Real

variable {I : Type*} [DecidableEq I]

private def deg (N : I → Finset I) (v : I) : ℝ := (N v).card
private noncomputable def wt (N : I → Finset I) (v : I) := (deg N v)⁻¹
private def hits (N : I → Finset I) (C : Finset I) (v : I) : ℝ := (N v ∩ C).card
private noncomputable def score (N : I → Finset I) (k : ℝ) (C : Finset I) (v : I) : ℝ :=
  exp (k * hits N C v / deg N v)
private noncomputable def pot (X : Finset I) (N : I → Finset I) (k : ℝ) (M : ℕ) (C : Finset I) :=
  (M:ℝ)^2 + ∑ v ∈ X, (score N k C v - 1)

private theorem score_ge (N : I → Finset I) {k : ℝ} (hk : 0 ≤ k) (C : Finset I) (v : I) :
    1 ≤ score N k C v := by
  apply Real.one_le_exp; unfold hits deg; positivity

private theorem hit_small (X : Finset I) (N : I → Finset I) {k : ℝ} (hk : 0 < k) {M : ℕ}
    (hM : 1 ≤ M) (hM' : (M:ℝ)^2 ≤ exp (k/8)) (C : Finset I)
    (hpot : pot X N k M C ≤ (M:ℝ)^2 * exp (k/16)) {v : I} (hv : v ∈ X) (hd : 0 < deg N v) :
    4 * hits N C v ≤ deg N v := by
  have hsum := single_le_sum (s := X) (f := fun v ↦ score N k C v - 1)
    (fun v _ ↦ sub_nonneg.mpr (score_ge N hk.le C v)) hv
  have hm : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hvp : score N k C v ≤ pot X N k M C := by unfold pot; nlinarith [sq_nonneg ((M:ℝ)-1)]
  have h : exp (k * hits N C v / deg N v) ≤ exp (k/4) := calc
    _ ≤ _ := hvp.trans hpot
    _ ≤ exp (k/8) * exp (k/16) := mul_le_mul_of_nonneg_right hM' (exp_pos _).le
    _ ≤ exp (k/4) := by rw [← exp_add]; apply exp_le_exp.mpr; linarith
  have h' := (div_le_iff₀ hd).mp (exp_le_exp.mp h)
  exact le_of_not_gt (fun hh ↦ by nlinarith [mul_pos hk (sub_pos.mpr hh)])

private theorem score_insert (N : I → Finset I) {k : ℝ} (hk : 0 < k) (C : Finset I)
    {u v : I} (hf : u ∉ C) (hd : k ≤ deg N v) :
    score N k (insert u C) v - score N k C v ≤
      if u ∈ N v then 2*k * score N k C v / deg N v else 0 := by
  by_cases hu : u ∈ N v
  · have hi : N v ∩ insert u C = insert u (N v ∩ C) := by ext; simp; grind
    have hf' : u ∉ N v ∩ C := by simp [hf]
    have hs : hits N (insert u C) v = hits N C v + 1 := by simp [hits, hi, hf']
    have hpos : 0 < deg N v := hk.trans_le hd
    have hq : |k/deg N v| ≤ 1 := by rw [abs_of_nonneg (by positivity)]; exact (div_le_one hpos).mpr hd
    have hb := (le_abs_self (exp (k / deg N v)-1)).trans (Real.abs_exp_sub_one_le hq)
    rw [abs_of_nonneg (by positivity : 0 ≤ k/deg N v)] at hb
    rw [if_pos hu]; unfold score; rw [hs, mul_add, add_div, mul_one, exp_add]
    nlinarith [mul_le_mul_of_nonneg_left hb (exp_pos (k*hits N C v / deg N v)).le,
      (show 2*k*exp (k*hits N C v / deg N v)/deg N v =
        exp (k*hits N C v / deg N v)*(2*(k/deg N v)) by ring)]
  · have hi : N v ∩ insert u C = N v ∩ C := by ext; simp; grind
    simp [hu, score, hits, hi]

private theorem next_step (X : Finset I) (N : I → Finset I) {k : ℝ} (hk : 0 < k) {M : ℕ}
    (hdeg : ∀ v ∈ X, k ≤ deg N v) (hmax : ∀ v ∈ X, (N v).card ≤ M)
    (hind : ∀ u, (X.filter fun v ↦ u ∈ N v).card ≤ M)
    (C T : Finset I) {x : I} (hx : x ∈ X) (hT : T ⊆ N x) (hC : Disjoint T C)
    (hcard : deg N x ≤ 2*(T.card:ℝ)) :
    ∃ y ∈ T, pot X N k M (insert y C) ≤ pot X N k M C * exp (4*k*wt N x) := by
  classical
  let S := T.biUnion fun u ↦ X.filter fun v ↦ u ∈ N v
  have hSX : S ⊆ X := by intro v hv; obtain ⟨_, _, h⟩ := mem_biUnion.mp hv; exact (mem_filter.mp h).1
  have hSc : S.card ≤ M^2 := calc
    _ ≤ ∑ u ∈ T, (X.filter fun v ↦ u ∈ N v).card := card_biUnion_le
    _ ≤ ∑ _u ∈ T, M := sum_le_sum fun u _ ↦ hind u
    _ ≤ M^2 := by simp [pow_two]; exact Nat.mul_le_mul_right _ ((card_le_card hT).trans (hmax _ hx))
  have hall : ∑ v ∈ S, score N k C v ≤ pot X N k M C := by
    have hs := sum_le_sum_of_subset_of_nonneg hSX (f := fun v ↦ score N k C v-1)
      (fun v _ _ ↦ sub_nonneg.mpr (score_ge N hk.le C v))
    rw [sum_sub_distrib] at hs; simp only [sum_const, nsmul_eq_mul, mul_one] at hs
    unfold pot; have hh : (S.card:ℝ) ≤ (M:ℝ)^2 := by exact_mod_cast hSc
    linarith
  let a := fun v ↦ 2*k*score N k C v / deg N v
  have score_pos (v : I) : 0 < score N k C v := exp_pos _
  have row (v : I) (hv : v ∈ X) :
      (∑ u ∈ T, if u ∈ N v then a v else 0) ≤ if v ∈ S then 2*k*score N k C v else 0 := by
    rw [← sum_filter]; simp only [sum_const, nsmul_eq_mul]
    by_cases hvS : v ∈ S
    · rw [if_pos hvS]; have hd := hk.trans_le (hdeg v hv)
      have hc : ((T.filter fun u ↦ u ∈ N v).card:ℝ) ≤ deg N v := by
        unfold deg
        exact_mod_cast card_le_card (show (T.filter fun u ↦ u ∈ N v) ⊆ N v from fun u hu ↦ (mem_filter.mp hu).2)
      have hsp := score_pos v
      dsimp [a]; rw [← mul_div_assoc, div_le_iff₀ hd]; nlinarith [mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 2*k*score N k C v)]
    · have he : T.filter (fun u ↦ u ∈ N v) = ∅ := eq_empty_iff_forall_notMem.mpr (by
        intro u hu; obtain ⟨hu, hvu⟩ := mem_filter.mp hu; exact hvS (mem_biUnion.mpr ⟨u, hu, mem_filter.mpr ⟨hv,hvu⟩⟩))
      simp [hvS, he]
  have total : ∑ u ∈ T, (pot X N k M (insert u C) - pot X N k M C) ≤ 2*k*pot X N k M C := calc
    _ = ∑ u ∈ T, ∑ v ∈ X, (score N k (insert u C) v - score N k C v) := by
      apply sum_congr rfl; intro u _; simp [pot, sum_sub_distrib]
    _ ≤ ∑ u ∈ T, ∑ v ∈ X, if u ∈ N v then a v else 0 := sum_le_sum fun u hu ↦ sum_le_sum fun v hv ↦
      score_insert N hk C (disjoint_left.mp hC hu) (hdeg v hv)
    _ = _ := sum_comm
    _ ≤ ∑ v ∈ X, if v ∈ S then 2*k*score N k C v else 0 := sum_le_sum row
    _ = 2*k * ∑ v ∈ S, score N k C v := by
      rw [← sum_filter, ← mul_sum]; congr 2; ext; simp; grind
    _ ≤ _ := mul_le_mul_of_nonneg_left hall (by positivity)
  have hd := hk.trans_le (hdeg x hx)
  have hTn : T.Nonempty := card_pos.mp (by exact_mod_cast (show 0 < (T.card:ℝ) by linarith))
  have hp : 0 ≤ pot X N k M C := add_nonneg (sq_nonneg _) (sum_nonneg fun i _ ↦ sub_nonneg.mpr (score_ge N hk.le C i))
  have hfac : 2*k*pot X N k M C ≤ ∑ _u ∈ T, 4*k*wt N x*pot X N k M C := by
    simp only [sum_const, nsmul_eq_mul]; dsimp [wt]; field_simp [hd.ne']; nlinarith [mul_le_mul_of_nonneg_right hcard (show 0 ≤ 2*k*pot X N k M C by positivity)]
  obtain ⟨y,hy,hh⟩ := exists_le_of_sum_le hTn (total.trans hfac)
  refine ⟨y, hy, ?_⟩
  nlinarith [mul_le_mul_of_nonneg_right (Real.add_one_le_exp (4*k*wt N x)) hp]

private noncomputable def charge (N : I → Finset I) (l : List I) : ℝ := (l.map (wt N)).sum

omit [DecidableEq I] in
private theorem charge_nn (N : I → Finset I) (l : List I) : 0 ≤ charge N l := by
  induction l with
  | nil => simp [charge]
  | cons a l ih => simpa [charge, wt, deg] using add_nonneg (by positivity : 0 ≤ ((N a).card:ℝ)⁻¹) ih

omit [DecidableEq I] in
private theorem charge_append (N : I → Finset I) (a b : List I) : charge N (a++b) = charge N a + charge N b := by simp [charge]

/-- A cyclically ordered certificate (loops are allowed) with a positive reciprocal-outdegree charge. -/
def HeavyCircuit (X : Finset I) (N : I → Finset I) : Prop :=
  ∃ l : List I, l.Nodup ∧ (∀ v ∈ l, v ∈ X) ∧ List.Forall₂ (fun u v ↦ v ∈ N u) l (l.rotate 1) ∧
    (1/128:ℝ) ≤ ∑ v ∈ l.toFinset, ((N v).card:ℝ)⁻¹

private theorem grow (X : Finset I) (N : I → Finset I) (M : ℕ) (k : ℝ) (hk : 256 ≤ k)
    (hM : 1 ≤ M) (hM' : (M:ℝ)^2 ≤ exp (k/8)) (hsup : ∀ x ∈ X, N x ⊆ X)
    (hdeg : ∀ x ∈ X, k ≤ deg N x) (hmax : ∀ x ∈ X, (N x).card ≤ M)
    (hind : ∀ u, (X.filter fun v ↦ u ∈ N v).card ≤ M)
    (old prev cur : List I) (x : I) (hx : x ∈ X)
    (hn : (old ++ prev ++ cur).Nodup) (hm : ∀ a ∈ old ++ prev ++ cur, a ∈ X)
    (hc : (old ++ prev ++ cur).IsChain (fun a b ↦ b ∈ N a)) (hl : (old ++ prev ++ cur).getLast? = some x)
    (hprev : ∀ v ∈ X, 4 * hits N prev.toFinset v ≤ deg N v)
    (hpaid : old ≠ [] → 1/128 ≤ charge N prev) (hcur : charge N cur < 1/128)
    (hpot : pot X N k M cur.toFinset ≤ (M:ℝ)^2 * exp (4*k*(charge N cur + 1/256 - wt N x))) :
    HeavyCircuit X N := by
  classical
  have hk' : 0 < k := by linarith
  have hnw (u : I) : 0 ≤ wt N u := by unfold wt deg; positivity
  have hsw (u : I) (hu : u ∈ X) : wt N u ≤ 1/256 := by
    unfold wt; rw [inv_eq_one_div]; apply one_div_le_one_div_of_le (by norm_num); exact hk.trans (hdeg _ hu)
  have cap (l : List I) (v : I) (h : charge N l ≤ 3/256)
      (hh : pot X N k M l.toFinset ≤ (M:ℝ)^2 * exp (4*k*(charge N l + 1/256 - wt N v))) :
      ∀ z ∈ X, 4 * hits N l.toFinset z ≤ deg N z := by
    intro z hz
    apply hit_small X N hk' hM hM' _ _ hz (hk'.trans_le (hdeg z hz))
    refine hh.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (sq_nonneg _))
    nlinarith [mul_le_mul_of_nonneg_left h hk'.le, mul_nonneg hk'.le (hnw v)]
  let T := N x \ (prev.toFinset ∪ cur.toFinset)
  have hT : T ⊆ N x := sdiff_subset
  have hC : Disjoint T cur.toFinset := disjoint_left.mpr fun y hy hh ↦ (mem_sdiff.mp hy).2 (mem_union_right _ hh)
  have hf : deg N x ≤ 2*(T.card:ℝ) := by
    have h1 := hprev x hx
    have h2 := cap cur x (by linarith) hpot x hx
    have hh := card_sdiff_add_card_inter (N x) (prev.toFinset ∪ cur.toFinset)
    rw [inter_union_distrib_left] at hh
    have h3 := card_union_le (N x ∩ prev.toFinset) (N x ∩ cur.toFinset)
    dsimp [deg, hits] at h1 h2 ⊢
    dsimp [T]; exact_mod_cast (show (N x).card ≤ 2*(N x \ (prev.toFinset ∪ cur.toFinset)).card by
      have a : 4*(N x ∩ prev.toFinset).card ≤ (N x).card := by exact_mod_cast h1
      have b : 4*(N x ∩ cur.toFinset).card ≤ (N x).card := by exact_mod_cast h2
      omega)
  obtain ⟨y,hy,hnext⟩ := next_step X N hk' hdeg hmax hind cur.toFinset T hx hT hC hf
  have hxy := hT hy
  have hyX := hsup x hx hxy
  let A := old ++ prev ++ cur
  have hchain : (A ++ [y]).IsChain (fun a b ↦ b ∈ N a) := hc.append (by simp) (by rw [hl]; simpa using hxy)
  by_cases hrepeat : y ∈ old
  · have hheavy := hpaid (List.ne_nil_of_mem hrepeat)
    obtain ⟨a,b, he⟩ := List.append_of_mem hrepeat
    let tail := b ++ prev ++ cur
    have hA : A = a ++ (y :: tail) := by simp [A, tail, he, List.append_assoc]
    have hn' : (y::tail).Nodup := (hA ▸ (show A.Nodup from hn)).of_append_right
    refine ⟨y::tail, hn', fun v hv ↦ hm v (show v ∈ A by rw [hA]; exact List.mem_append_right _ hv), ?_, ?_⟩
    · rw [hA, List.append_assoc] at hchain
      simpa using List.isChain_cons_append_singleton_iff_forall₂.mp hchain.right_of_append
    · rw [List.sum_toFinset _ hn']; change 1/128 ≤ charge N (y::tail)
      change 1/128 ≤ wt N y + charge N (b++prev++cur)
      rw [charge_append, charge_append]; linarith [hnw y, charge_nn N b, charge_nn N cur]
  · have hfresh : y ∉ A := by simpa [A] using (show y ∉ old ∧ y ∉ prev ∧ y ∉ cur by
      have hh := (mem_sdiff.mp hy).2
      simp only [mem_union, List.mem_toFinset, not_or] at hh
      exact ⟨hrepeat,hh⟩)
    have hn' : (A ++ [y]).Nodup := List.nodup_append.mpr ⟨hn, by simp, by intro a ha b hb hab; exact hfresh ((hab.trans (List.mem_singleton.mp hb)) ▸ ha)⟩
    have hm' : ∀ v ∈ A ++ [y], v ∈ X := by simp only [List.forall_mem_append, List.mem_singleton, forall_eq]; exact ⟨hm,hyX⟩
    have hl' : (A++[y]).getLast? = some y := by simp
    have hchg : charge N (cur++[y]) = charge N cur + wt N y := by simp [charge]
    have hpot' : pot X N k M (cur++[y]).toFinset ≤ (M:ℝ)^2 * exp (4*k*(charge N (cur++[y])+1/256-wt N y)) := by
      have h1 := (hnext.trans (mul_le_mul_of_nonneg_right hpot (exp_pos _).le))
      rw [mul_assoc, ← exp_add] at h1
      rw [show 4*k*(charge N cur+1/256-wt N x)+4*k*wt N x = 4*k*(charge N cur+wt N y+1/256-wt N y) by ring] at h1
      simpa [hchg, union_comm] using h1
    have hlen : (A++[y]).length ≤ X.card := by
      rw [← List.toFinset_card_of_nodup hn']; exact card_le_card (fun z hz ↦ hm' z (List.mem_toFinset.mp hz))
    by_cases newBlock : 1/128 ≤ charge N (cur++[y])
    · have hn'' : (old++prev)++(cur++[y])++[] = A++[y] := by simp [A, List.append_assoc]
      exact grow X N M k hk hM hM' hsup hdeg hmax hind (old++prev) (cur++[y]) [] y hyX
        (hn'' ▸ hn') (hn'' ▸ hm') (hn'' ▸ hchain) (hn'' ▸ hl')
        (cap _ y (by rw [hchg]; linarith [hsw y hyX]) hpot') (fun _ ↦ newBlock) (by norm_num [charge]) (by
          simp [pot, score, hits, charge]; exact le_mul_of_one_le_right (sq_nonneg _) (Real.one_le_exp (by nlinarith [hsw y hyX, mul_nonneg hk'.le (sub_nonneg.mpr (hsw y hyX))])))
    · have hn'' : old++prev++(cur++[y]) = A++[y] := by simp [A, List.append_assoc]
      exact grow X N M k hk hM hM' hsup hdeg hmax hind old prev (cur++[y]) y hyX
        (hn'' ▸ hn') (hn'' ▸ hm') (hn'' ▸ hchain) (hn'' ▸ hl') hprev hpaid (lt_of_not_ge newBlock) hpot'
termination_by X.card - (old++prev++cur).length
decreasing_by all_goals simp only [A, List.length_append, List.length_nil, List.length_singleton] at *; omega

/-- **Heavy directed cycle.** Both degree bounds are local: the support can be arbitrarily
large. Every outdegree is at least `k ≥ 256`, both in- and outdegrees are at most `M`, and
`M² ≤ exp(k/8)`. There is a simple cycle of reciprocal-outdegree charge at least `1/128`. -/
theorem heavy_dicycle (X : Finset I) (N : I → Finset I) (M : ℕ) (k : ℝ)
    (hne : X.Nonempty) (hk : 256 ≤ k) (hpow : (M:ℝ)^2 ≤ exp (k/8))
    (hout : ∀ x ∈ X, N x ⊆ X ∧ k ≤ ((N x).card:ℝ) ∧ (N x).card ≤ M)
    (hind : ∀ u, (X.filter fun v ↦ u ∈ N v).card ≤ M) : HeavyCircuit X N := by
  classical
  obtain ⟨x,hx⟩ := hne
  obtain ⟨_,hd,hm⟩ := hout x hx
  have hdi : 256 ≤ (N x).card := by exact_mod_cast hk.trans hd
  have hM : 1 ≤ M := by omega
  refine grow X N M k hk hM hpow (fun v hv ↦ (hout v hv).1) (fun v hv ↦ (hout v hv).2.1)
    (fun v hv ↦ (hout v hv).2.2) hind [] [x] [] x hx (by simp) (by simpa) (by simp) (by simp) ?_
    (by simp) (by norm_num [charge]) ?_
  · intro v hv; have h := hk.trans (hout v hv).2.1
    have hs := card_le_card (inter_subset_right : N v ∩ {x} ⊆ {x}); simp only [card_singleton] at hs
    simp only [hits, deg, List.toFinset_cons, List.toFinset_nil, insert_empty_eq]; exact_mod_cast (show 4*(N v ∩ {x}).card ≤ (N v).card by
      have hh : 256 ≤ (N v).card := by exact_mod_cast h
      omega)
  · have hw : wt N x ≤ 1/256 := by unfold wt deg; rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) (hk.trans hd)
    simp [pot, score, hits, charge]; exact le_mul_of_one_le_right (sq_nonneg _) (Real.one_le_exp (by nlinarith))

end EG.Thin
