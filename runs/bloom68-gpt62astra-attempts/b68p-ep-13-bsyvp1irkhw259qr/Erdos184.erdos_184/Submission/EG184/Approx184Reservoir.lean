import Submission.EG184.Approx184Layers
import Submission.EG184.Approx184Sample

/-! # CFS robust reservoir
The first edge out of `x` and the last edge into `y` are both chosen through
`U`, even if `x` and `y` are adjacent. This avoids the direct-edge exception in
the cycle-closing step. -/
open SimpleGraph Filter
open scoped Classical

namespace EG184Work.CFS
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- Strong form of the return oracle, with a variable forbidden-vertex budget. -/
def RobustReturns (G : SimpleGraph V) (U : Finset V) (L B w : ℝ) : Prop :=
  ∀ (x y : V), x ∉ U → y ∉ U → x ≠ y →
    ∀ (W : Finset V), W ⊆ U → (W.card : ℝ) ≤ w → ∀ (E : Finset (Sym2 V)),
      (∀ e ∈ E, e ∈ G.edgeSet ∧ Internal U e) → (E.card : ℝ) ≤ B →
      ∃ p : G.Walk x y, Return p (U \ W) L ∧ ∀ e ∈ p.edges, e ∉ E

omit [Fintype V] in
theorem RobustReturns.toOracle {U : Finset V} {L B w : ℝ} (h : RobustReturns G U L B w)
    (h8 : 8 ≤ w) : ReturnOracle G U L B := fun x y hx hy hxy W hW hW8 ↦
  h x y hx hy hxy W hW ((by exact_mod_cast hW8 : (W.card : ℝ) ≤ 8).trans h8)

/-- Descend the predecessor layers, avoiding all high-forbidden-degree vertices.
The construction allows arbitrary sets `E` of internal edges, not just those
previously used by a cycle packing. -/
theorem robust_of_layers (U : Finset V) (m t : ℕ) (w d r L : ℝ) (hd : 0 < d)
    (cap : w + d + d ≤ r) (hlen : (t:ℝ) + 2 ≤ L)
    (ht : ∀ x, layers G m x t = Finset.univ)
    (neigh : ∀ z, r < ((U ∩ G.neighborFinset z).card : ℝ))
    (pred : ∀ x i, i < t → ∀ z ∈ newLayer G (layers G m x i) m,
      r < ((U ∩ predSet G z (layers G m x i)).card : ℝ)) : RobustReturns G U L (d^2/2) w := by
  classical
  intro x y hx hy hxy W _hWU hw E hE hcount
  let D := fromEdgeSet (E : Set (Sym2 V))
  let bad := Finset.univ.filter fun z ↦ d < (D.degree z : ℝ)
  have hsub : D.edgeFinset ⊆ E := by
    intro e he
    have h : e ∈ (fromEdgeSet (E : Set _)).edgeSet := mem_edgeFinset.mp he
    rw [edgeSet_fromEdgeSet] at h; exact h.1
  have hhand : ∑ v, D.degree v = 2 * D.edgeFinset.card := by
    simpa only [edgeFinset_card, Set.fintypeCard_eq_ncard] using D.sum_degrees_eq_twice_card_edges
  have hsum : ∑ v, (D.degree v : ℝ) ≤ d^2 := calc
    _ = 2 * (D.edgeFinset.card : ℝ) := by exact_mod_cast hhand
    _ ≤ 2 * (E.card : ℝ) := by gcongr
    _ ≤ _ := by linarith
  have hbad : (bad.card : ℝ) ≤ d := by
    apply le_of_mul_le_mul_right (a := d) _ hd
    calc
      _ = ∑ _z ∈ bad, d := by simp
      _ ≤ ∑ z ∈ bad, (D.degree z : ℝ) := Finset.sum_le_sum fun z hz ↦ (Finset.mem_filter.mp hz).2.le
      _ ≤ ∑ z, (D.degree z : ℝ) := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by intros; positivity)
      _ ≤ _ := by simpa [pow_two] using hsum
  have pick (T F : Finset V) (hT : r < ((U ∩ T).card : ℝ)) (hF : (F.card : ℝ) ≤ d) :
      ∃ u ∈ U, u ∈ T ∧ u ∉ W ∧ u ∉ bad ∧ u ∉ F := by
    have hcu : (W ∪ bad ∪ F).card ≤ W.card + bad.card + F.card :=
      (Finset.card_union_le ..).trans (Nat.add_le_add_right (Finset.card_union_le ..) _)
    have hcl : ((W ∪ bad ∪ F).card : ℝ) < (U ∩ T).card := calc
      _ ≤ (W.card:ℝ) + bad.card + F.card := by exact_mod_cast hcu
      _ ≤ w + d + d := by linarith
      _ < _ := cap.trans_lt hT
    obtain ⟨u, hu, hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card (Nat.cast_lt.mp hcl)
    simp only [Finset.mem_union, not_or] at hnot
    exact ⟨u, (Finset.mem_inter.mp hu).1, (Finset.mem_inter.mp hu).2, hnot.1.1, hnot.1.2, hnot.2⟩
  have exterior (v z : V) (hv : v ∉ U) : s(v,z) ∉ E :=
    fun hh ↦ hv ((hE _ hh).2 v (Sym2.mem_mk_left ..))
  have reach (i : ℕ) (hi : i ≤ t) : ∀ z ∈ layers G m x i, z ∈ U → z ∉ W → z ∉ bad →
      ∃ p : G.Walk x z, p.length ≤ i+1 ∧
        (∀ v ∈ p.support, v = x ∨ v ∈ U \ W) ∧ ∀ e ∈ p.edges, e ∉ E := by
    induction i with
    | zero =>
      intro z hz hzU hzW _
      have hxz := (G.mem_neighborFinset x z).mp hz
      refine ⟨hxz.toWalk, by simp, ?_, ?_⟩
      · simp [Adj.toWalk, Finset.mem_sdiff, hzU, hzW]
      · simpa [Adj.toWalk] using exterior x z hx
    | succ i ih =>
      intro z hz hzU hzW hzB
      rcases Finset.mem_union.mp hz with hz | hz
      · obtain ⟨p, hl, hs, he⟩ := ih (by omega) z hz hzU hzW hzB
        exact ⟨p, by omega, hs, he⟩
      · have hdeg : (D.degree z : ℝ) ≤ d := le_of_not_gt fun h ↦ hzB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        obtain ⟨v, hvU, hv, hvW, hvB, hvF⟩ := pick _ (D.neighborFinset z) (pred x i (by omega) z hz)
          (by simpa using hdeg)
        obtain ⟨hvX, hzv⟩ := Finset.mem_filter.mp hv
        obtain ⟨p, hl, hs, he⟩ := ih (by omega) v hvX hvU hvW hvB
        have hvz : s(v,z) ∉ E := fun he ↦ hvF ((D.mem_neighborFinset z v).mpr
          ((fromEdgeSet_adj _).mpr ⟨Sym2.eq_swap ▸ he, hzv.ne⟩))
        refine ⟨p.concat hzv.symm, by simpa using hl, ?_, ?_⟩
        · intro a ha
          simp only [Walk.support_concat, List.mem_append, List.mem_singleton] at ha
          exact ha.elim (hs a) (fun eq ↦ .inr (eq ▸ Finset.mem_sdiff.mpr ⟨hzU,hzW⟩))
        · intro e he'
          simp only [Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton] at he'
          exact he'.elim (he e) (fun eq ↦ eq ▸ hvz)
  obtain ⟨z,hzU,hzy,hzW,hzB,_⟩ := pick _ ∅ (neigh y) (by simpa using hd.le)
  have hzy' := (G.mem_neighborFinset y z).mp hzy
  obtain ⟨p,hl,hs,he⟩ := reach t le_rfl z (ht x ▸ Finset.mem_univ _) hzU hzW hzB
  have hp (v) (hv : v ∈ p.bypass.support) := hs v (p.support_bypass_subset_support hv)
  have hy' : y ∉ p.bypass.support := fun hh ↦ (hp y hh).elim hxy.symm (fun hm ↦ hy (Finset.mem_sdiff.mp hm).1)
  have hpos := Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne (show x ≠ z from fun h ↦ hx (h ▸ hzU)) (p := p.bypass))
  let q := p.bypass.concat hzy'.symm
  have hlenq : q.length = p.bypass.length + 1 := Walk.length_concat ..
  refine ⟨q, ⟨p.bypass_isPath.concat hy' _, by omega, ?_, ?_⟩, ?_⟩
  · exact (by exact_mod_cast (show q.length ≤ t+2 by have := p.length_bypass_le_length; omega) : (q.length : ℝ) ≤ t+2).trans hlen
  · intro v hv hvx hvy
    simp only [q, Walk.support_concat, List.mem_append, List.mem_singleton] at hv
    exact (hp v (hv.resolve_right hvy)).resolve_left hvx
  · intro e hh
    simp only [q, Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton] at hh
    exact hh.elim (fun h ↦ he e (p.edges_bypass_subset_edges h)) (fun h ↦ h ▸ Sym2.eq_swap ▸ exterior y z hy)

/-- All predecessor and terminal-neighbor requirements are fixed *before* the
reservoir is sampled. For a non-entering vertex its test can be replaced by the
whole neighborhood, so there are at most `n²(t+1)` tests. -/
private theorem sample_layers (G : SimpleGraph V) (m t : ℕ) (p r : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hdeg : ∀ z, m ≤ (G.neighborFinset z).card)
    (tail : Real.exp (-2*p*Fintype.card V) +
       (Fintype.card V * ((t:ℝ)+1) * Fintype.card V) * Real.exp (r-p*m/2) < 1) :
    ∃ U : Finset V, (U.card : ℝ) < 4*p*Fintype.card V ∧
      (∀ z, r < ((U ∩ G.neighborFinset z).card : ℝ)) ∧
      ∀ x i, i < t → ∀ z ∈ newLayer G (layers G m x i) m,
        r < ((U ∩ predSet G z (layers G m x i)).card : ℝ) := by
  let I := V × Fin (t+1) × V
  let P (j : I) := predSet G j.2.2 (layers G m j.1 (j.2.1.val-1))
  let test (j : I) := if 0 < j.2.1.val ∧ m ≤ (P j).card then P j else G.neighborFinset j.2.2
  have htest (j) : m ≤ (test j).card := by dsimp [test]; split <;> first | exact ‹_ ∧ _›.2 | apply hdeg
  have htail : Real.exp (-2*p*Fintype.card V) +
      Fintype.card I * Real.exp (r-p*m/2) < 1 := by
    simpa [I, mul_assoc] using tail
  obtain ⟨U,hU,hT⟩ := exists_vertex_sample p r m test hp hp' (fun j ↦ by exact_mod_cast htest j) htail
  refine ⟨U, hU, fun z ↦ ?_, fun x i hi z hz ↦ ?_⟩
  · simpa [test] using hT (z, ⟨0, by omega⟩, z)
  · have hz' := (Finset.mem_filter.mp hz).2
    let j : I := (x, ⟨i+1, by omega⟩, z)
    have hc : 0 < j.2.1.val ∧ m ≤ (P j).card := ⟨Nat.succ_pos _, by simpa [j, P] using hz'⟩
    have h := hT j
    rw [show test j = P j from if_pos hc] at h
    simpa [j, P] using h

/-- An elementary polynomial tail check: the fourth Taylor term of `exp`
dominates the union bound over the `n²(t+1)` tests. We use `u=n^(1/9)` so all
powers in the check are ordinary integer powers. -/
private theorem tail_check {u : ℝ} {n m t : ℕ} (hu : 1 ≤ u) (hn : (n:ℝ) = u^9)
    (hm : u^7 ≤ m) (ht : (t:ℝ) ≤ 2*u^2) :
    Real.exp (-2*(64/u)*n) + ((n:ℝ)*(t+1)*n)*Real.exp (8*u^6-(64/u)*m/2) < 1 := by
  have hu0 : 0 < u := by linarith
  have hs : (64/u)*n = 64*u^8 := by rw [hn]; field_simp
  have small : Real.exp (-2*(64/u)*n) < 1/2 := by
    apply (Real.exp_le_exp.mpr ?_).trans_lt Real.exp_neg_one_lt_half
    rw [mul_assoc, hs]; nlinarith [one_le_pow₀ hu (n := 8)]
  have hpm : 64*u^6 ≤ (64/u)*m := calc
    _ = (64/u)*u^7 := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hm (by positivity)
  have hI : (n:ℝ)*(t+1)*n ≤ 3*u^20 := calc
    _ ≤ u^9 * (3*u^2) * u^9 := by rw [hn]; gcongr; nlinarith [one_le_pow₀ hu (n := 2)]
    _ = _ := by ring
  have h4 := Real.pow_div_factorial_le_exp (24*u^6) (by positivity) 4
  norm_num [Nat.factorial] at h4
  have hbig : 2*(3*u^20) ≤ Real.exp (24*u^6) := by
    have h24 : u^20 ≤ u^24 := pow_le_pow_right₀ hu (by decide)
    nlinarith [pow_nonneg hu0.le 24]
  have small' : ((n:ℝ)*(t+1)*n)*Real.exp (8*u^6-(64/u)*m/2) ≤ 1/2 := calc
    _ ≤ (3*u^20)*Real.exp (-(24*u^6)) := by gcongr; linarith
    _ ≤ _ := by rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]; linarith
  linarith

/-- **Sampled reservoir for CFS cut expanders.** For large orders this proves
the full `2√n` forbidden-vertex guarantee and the `n^(4/3)/2` internal-edge
guarantee, including the non-direct return requirement. -/
theorem exists_cfs_reservoir : ∃ N : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V),
    let n := Fintype.card V
    N ≤ n → CutExpansion G (16 * (n:ℝ)^(8/9:ℝ)) →
    ∃ U : Finset V, (U.card : ℝ) ≤ 256 * (n:ℝ)^(8/9:ℝ) ∧
      RobustReturns G U (256*(n:ℝ)^(2/9:ℝ)) ((n:ℝ)^(4/3:ℝ)/2) (2*Real.sqrt n) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/9)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 64)
  refine ⟨max N 2, fun {V} inst G hn hG ↦ ?_⟩
  let n := Fintype.card V
  let u := (n:ℝ)^(1/9:ℝ)
  have hu64 : 64 ≤ u := hN n ((le_max_left ..).trans hn)
  have hu : 1 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  have hn2 : 2 ≤ n := (le_max_right ..).trans hn
  have splitPow (k : ℕ) : (n:ℝ)^(k/9:ℝ) = u^k := by
    dsimp [u]; rw [← Real.rpow_mul_natCast (by positivity)]; congr 1; ring
  have hn9 : (n:ℝ) = u^9 := by simpa using splitPow 9
  have hn8 : (n:ℝ)^(8/9:ℝ) = u^8 := splitPow 8
  have hn2' : (n:ℝ)^(2/9:ℝ) = u^2 := splitPow 2
  have hn12 : (n:ℝ)^(4/3:ℝ) = u^12 := by convert splitPow 12 using 2; norm_num
  let m := ⌈u^7⌉₊
  let t := ⌈u^2⌉₊
  have hup (j : ℕ) : (⌈u^j⌉₊ : ℝ) ≤ 2*u^j := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ u^j by positivity)
    linarith [one_le_pow₀ hu (n := j)]
  have hm : u^7 ≤ m := Nat.le_ceil _
  have ht : u^2 ≤ t := Nat.le_ceil _
  have hm' : (m:ℝ) ≤ 2*u^7 := hup _
  have ht' : (t:ℝ) ≤ 2*u^2 := hup _
  have hG' : CutExpansion G (16*u^8) := hn8 ▸ hG
  have hms : (m:ℝ) ≤ (16*u^8)/2 := by nlinarith [pow_le_pow_right₀ hu (show 7 ≤ 8 by decide)]
  have hedge : 2*(m:ℝ)*n < (16*u^8)*((16*u^8)/2) := calc
    _ ≤ 2*(2*u^7)*u^9 := by rw [hn9]; gcongr
    _ < _ := by nlinarith [pow_pos hu0 16]
  have htm : n ≤ t*m := by
    exact_mod_cast (show (n:ℝ) ≤ (t:ℝ)*m from hn9.le.trans ((by ring : u^9 = u^2 * u^7) ▸
      mul_le_mul ht hm (by positivity) (by positivity)))
  have hgdeg (z) : m ≤ (G.neighborFinset z).card := by
    exact_mod_cast (hms.trans (by linarith [pow_nonneg hu0.le 8] : (16*u^8)/2 ≤ 16*u^8)).trans
      (neighbors_of_expansion G hG' hn2 z)
  obtain ⟨U, hU, hNbr, hPred⟩ := sample_layers G m t (64/u) (8*u^6) (by positivity)
    ((div_le_one hu0).mpr hu64) hgdeg (tail_check hu hn9 hm ht')
  have hsize : (U.card:ℝ) ≤ 256*u^8 := hU.le.trans_eq (by change 4*(64/u)*(n:ℝ) = _; rw [hn9]; field_simp; ring)
  have hroot : Real.sqrt n ≤ u^6 := calc
    _ = (n:ℝ)^(1/2:ℝ) := Real.sqrt_eq_rpow _
    _ ≤ (n:ℝ)^(6/9:ℝ) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
    _ = _ := splitPow 6
  have hfull := robust_of_layers U m t (2*Real.sqrt n) (u^6) (8*u^6) (256*u^2) (by positivity)
    (by nlinarith [pow_nonneg hu0.le 6]) (by nlinarith [one_le_pow₀ hu (n := 2)])
    (layers_exhaust G m t (by positivity) hG' hn2 hms hedge htm) hNbr hPred
  change ∃ U : Finset V, (U.card:ℝ) ≤ 256*(n:ℝ)^(8/9:ℝ) ∧ _
  refine ⟨U, hn8 ▸ hsize, ?_⟩
  change RobustReturns G U (256*(n:ℝ)^(2/9:ℝ)) ((n:ℝ)^(4/3:ℝ)/2) (2*Real.sqrt n)
  rw [hn2', hn12, show u^12=(u^6)^2 by ring]; exact hfull

/-- The precise input consumed by `approx_of_inputs`. -/
theorem cfs_sampled : SampledReservoir 16 := by
  obtain ⟨N, hr⟩ := exists_cfs_reservoir
  refine ⟨256, max N 16, fun {V} inst G h hG ↦ ?_⟩
  obtain ⟨U,hU,hO⟩ := hr G ((le_max_left ..).trans h) hG
  have hn : (16:ℝ) ≤ Fintype.card V := by exact_mod_cast ((le_max_right ..).trans h : 16 ≤ Fintype.card V)
  exact ⟨U, hU, hO.toOracle (by nlinarith [Real.sqrt_le_sqrt hn, show Real.sqrt 16 = 4 by norm_num])⟩

end EG184Work.CFS
