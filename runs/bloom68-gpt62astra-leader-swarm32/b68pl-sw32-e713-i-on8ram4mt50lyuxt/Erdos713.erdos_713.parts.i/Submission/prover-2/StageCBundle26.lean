import FormalConjecturesUtil
import Submission.MacroBlocks14
import Submission.BookCount12
import Submission.BookStability11
import Submission.ChartCore28
import Submission.Gadget22
import Submission.ClusterAPI4
import Submission.Peak18
import Submission.QuotientPrep25

/-! # Structural-quotient postprocessing for the binary midpoint obstruction -/

/- # Normalizations for passing to the large core of a finite quotient -/

namespace Erdos713.QuotientPost

open Filter

/-- Renormalize the three extremal-graph bounds after removing at most `3a` of a quotient.
    The ambient lower and upper vertex-mass bounds refer to the *original* host order `n`. -/
lemma core_scale {n N M b D E e a : ℝ} (hn : 0 ≤ n) (hN : 0 ≤ N) (_hm : 0 ≤ M)
    (hb : 0 ≤ b) (ha : 0 ≤ a) (hae : 10*a ≤ e) (he : e ≤ 1/100)
    (hmlo : (1-3*a)*N ≤ M) (hmhi : M ≤ N)
    (hlo : (1-a)*n ≤ N*b) (hhi : N*b ≤ (1+a)*n)
    (hE : (1-2*a)*N*Real.sqrt N ≤ E) (hD : D ≤ (1+a)*Real.sqrt N) :
    (1-e)*n ≤ M*b ∧ M*b ≤ (1+e)*n ∧
      (1-e)*M*Real.sqrt M ≤ E ∧ D ≤ (1+e)*Real.sqrt M := by
  have he0 : 0 ≤ e := by linarith
  have ha1 : 0 ≤ 1-3*a := by linarith
  have hm2 : ((1-3*a)*Real.sqrt N)^2 ≤ M := by
    calc
      _ = (1-3*a)^2 * N := by rw [mul_pow,Real.sq_sqrt hN]
      _ ≤ (1-3*a)*N := (mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg ha ha1]) hN)
      _ ≤ M := hmlo
  have hs : (1-3*a)*Real.sqrt N ≤ Real.sqrt M := Real.le_sqrt_of_sq_le hm2
  have hs' : Real.sqrt M ≤ Real.sqrt N := Real.sqrt_le_sqrt hmhi
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc
      (1-e)*n ≤ (1-3*a)*((1-a)*n) := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg a]) hn
      _ ≤ (1-3*a)*(N*b) := mul_le_mul_of_nonneg_left hlo ha1
      _ ≤ M*b := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hmlo hb
  · exact (mul_le_mul_of_nonneg_right hmhi hb).trans <| hhi.trans
      (mul_le_mul_of_nonneg_right (by linarith) hn)
  · calc
      (1-e)*M*Real.sqrt M ≤ (1-e)*N*Real.sqrt N := by gcongr <;> first | positivity | linarith | exact mul_nonneg (by linarith) hN
      _ ≤ (1-2*a)*N*Real.sqrt N := by gcongr; linarith
      _ ≤ E := hE
  · calc
      D ≤ (1+a)*Real.sqrt N := hD
      _ ≤ (1+e)*((1-3*a)*Real.sqrt N) := by
        rw [← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
        nlinarith [mul_nonneg ha (sub_nonneg.mpr he)]
      _ ≤ (1+e)*Real.sqrt M := mul_le_mul_of_nonneg_left hs (by linarith)

/-- At fixed positive tolerance and growth in `n`, any integer order `N` within a
    `(1-a)`-fraction of `n/b` has enough degree-scale to pay a fixed peeling cost. -/
lemma eventually_peel_budget (a : ℝ) (ha : 0 < a) (haa : a ≤ 1/100) (b k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, (1-a)*(n:ℝ) ≤ (N:ℝ)*b →
      0 < Real.sqrt N ∧ 2*(k:ℝ) ≤ a*Real.sqrt N := by
  obtain ⟨m, hm⟩ := exists_nat_gt ((1+2*k/a)^2 * (b+1:ℝ)/(1-a))
  filter_upwards [eventually_ge_atTop m] with n hn N hmass
  have hn' : (((1+2*k/a)^2 * (b+1:ℝ))/(1-a)) < n :=
    lt_of_lt_of_le hm (Nat.cast_le.mpr hn)
  have h' := (div_lt_iff₀ (by linarith : 0 < 1-a)).mp hn'
  have hnN : (0:ℝ) ≤ N := Nat.cast_nonneg _
  have hkb : (0:ℝ) ≤ b := Nat.cast_nonneg _
  have hk : (0:ℝ) ≤ k := Nat.cast_nonneg _
  have hp : 0 < (1+2*(k:ℝ)/a) := by positivity
  have hlarge : ((1+2*(k:ℝ)/a)^2) < N := by
    by_contra! hc
    have := mul_le_mul_of_nonneg_right hc hkb
    nlinarith [sq_pos_of_pos hp]
  have hx := Real.le_sqrt_of_sq_le hlarge.le
  refine ⟨hp.trans_le hx, ?_⟩
  have hle : 2*(k:ℝ)/a ≤ Real.sqrt N := by linarith
  exact (by simpa only [mul_comm] using (div_le_iff₀ ha).mp hle)

end Erdos713.QuotientPost

/- C4 exclusion on the peeled induced graph of a good quotient. -/
namespace Erdos713.QuotientPost
open scoped Classical

/-- Apply the f-108 large-width bound directly to the surviving clusters. -/
theorem baseLinear_induce_of_goodQuotient {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {Q : SimpleGraph W} {cell : W → Finset V} {b C : ℕ} {ε : ℝ}
    (hq : BookStability.GoodQuotient G Q cell b ε) (s : Finset W)
    (hb : 100 + 8 * C ≤ b) (hε : ε ≤ 1/20000)
    (hdeg : ∀ i, 6 ≤ (Q.induce (s : Set W)).degree i)
    (hbook : BookCount.BookFree G (2*b+C)) : Chart28.BaseLinear (Q.induce (s : Set W)) := by
  exact MacroBlocks.linear_of_dense_blocks G (Q.induce (s : Set W)) (fun i ↦ cell i.1)
    (fun _ _ hij ↦ hq.disjoint (Set.mem_univ _) (Set.mem_univ _) (Subtype.val_injective.ne hij))
    b C hb ε hε (fun i ↦ ⟨hq.size_lo i.1, hq.size_hi i.1⟩)
    (fun _ _ hij ↦ hq.dense hij) hdeg
    (MacroBlocks.not_hasBook_of_packing_bound G (2*b+C)
      (fun x y hxy P hp hs ↦ hbook x y hxy P ⟨hp, hs⟩))

end Erdos713.QuotientPost

/- Direct comparison of the collar incidence graph with the chart rows. -/
namespace Erdos713.Chart28

/-- If every incidence in the collared pattern is a chart incidence, any chart witness
    would give a (not necessarily induced) copy of the pattern. -/
theorem avoidNF_of_pat_free {V I : Type*} (X : I → Fin 7) (Y : I → Fin 9)
    (rows : ∀ e, X e ∈ Rows (Y e)) {Q : SimpleGraph V}
    (free : (Collar.pat X Y).Free Q) : AvoidNF Q := by
  intro p l hp hl hdis hadj
  refine free ⟨⟨⟨Sum.elim p l, ?_⟩, Sum.elim_injective.mpr ⟨hp, hl, hdis⟩⟩⟩
  rintro s t ⟨_, h | h⟩
  · cases h with | wire e => exact hadj _ _ (rows e)
  · cases h with | wire e => exact (hadj _ _ (rows e)).symm

end Erdos713.Chart28

/- Non-Fano exclusion on an induced subgraph of a good quotient. -/
namespace Erdos713.QuotientPost
open scoped Classical

noncomputable section

/-- Inverse defect parameter for the concrete binary incidence pattern. -/
abbrev denom26 : ℕ := DenseLift.denom (Fin 7) (Fin 9) BinaryStage.I

/-- Peeling threshold sufficient for both C4 exclusion and the collared lift. -/
abbrev coreDeg26 : ℕ := max 6 (4 * Fintype.card (Collar.Ctr (Fin 7) (Fin 9) BinaryStage.I) + 1)

/-- A retained non-Fano configuration would lift through the corresponding cells to a copy
of `BinaryStage.H b` in the host. No nonemptiness assumption on `s` is needed. -/
theorem avoidNF_induce_of_goodQuotient {V W : Type*} [Fintype V] [Nonempty V] [Fintype W]
    {G : SimpleGraph V} (Q : SimpleGraph W) {cell : W → Finset V} {b : ℕ} {a : ℝ}
    (hq : BookStability.GoodQuotient G Q cell b a) (s : Finset W)
    (hb : denom26 ≤ b) (ha : 0 ≤ a) (haa : a ≤ 1 / 10)
    (htiny : a * (64 * (denom26 : ℝ)^2) ≤ 1)
    (hdeg : ∀ i, coreDeg26 ≤ (Q.induce (s : Set W)).degree i)
    (hfree : (BinaryStage.H b).Free G) : Chart28.AvoidNF (Q.induce (s : Set W)) := by
  apply Chart28.avoidNF_of_pat_free BinaryStage.X BinaryStage.Y (fun e ↦ e.property)
  refine DenseLift.pat_free_of_cells BinaryStage.X BinaryStage.Y G (Q.induce (s : Set W))
    (fun i ↦ cell i.val) b a ?_ hb ha haa htiny (fun i ↦ hq.size_lo i.val)
    (fun i ↦ hq.size_hi i.val) (fun {_ _} hij ↦ hq.dense hij) ?_ hfree inferInstance
  · intro i _ j _ hij
    exact hq.disjoint (Set.mem_univ _) (Set.mem_univ _) (Subtype.val_injective.ne hij)
  · intro i
    exact Nat.lt_of_succ_le ((le_max_right 6 _).trans (hdeg i))

end
end Erdos713.QuotientPost

/- # Relabeling a peeled quotient, with the bounds needed by the endgame -/

noncomputable section
open scoped Classical Finset
open SimpleGraph
namespace Erdos713.QuotientPost

private lemma reindex_avoidNF {V W : Type*} (F : V ↪ W) (Q : SimpleGraph W)
    (h : Chart28.AvoidNF Q) : Chart28.AvoidNF (Q.comap F) := by
  intro p l hp hl hdis hAdj
  exact h (F ∘ p) (F ∘ l) (F.injective.comp hp) (F.injective.comp hl)
    (fun i j hij => hdis i j (F.injective hij)) hAdj

private lemma reindex_linear {V W : Type*} (F : V ↪ W) (Q : SimpleGraph W)
    (h : Chart28.BaseLinear Q) : Chart28.BaseLinear (Q.comap F) := by
  intro x y z w xy xz yz xw yw
  exact F.injective (h (F.injective.ne xy) xz yz xw yw)

/-- A concrete quotient on `Fin N`, after the degree peel and tolerance loss. -/
theorem post_core {n N b C k : ℕ} {Q : SimpleGraph (Fin N)} {G : SimpleGraph (Fin n)}
    {cl : Fin N → Finset (Fin n)} {a e : ℝ}
    (hq : BookStability.GoodQuotient G Q cl b a)
    (hbook : BookCount.BookFree G (2*b+C)) (hb : 100+8*C ≤ b) (hk : 6 ≤ k)
    (ha : 0 ≤ a) (ha' : a ≤ 1/20000) (hae : 10*a ≤ e) (he : e ≤ 1/100)
    (hN : 0 < Real.sqrt N) (hcost : 2*(k:ℝ) ≤ a*Real.sqrt N)
    (havoid : ∀ s : Finset (Fin N), (∀ i, k ≤ (Q.induce (s : Set (Fin N))).degree i) →
      Chart28.AvoidNF (Q.induce (s : Set (Fin N)))) :
    ∃ (m : ℕ) (J : SimpleGraph (Fin m)),
        (1-e)*n ≤ (m:ℝ)*b ∧ (m:ℝ)*b ≤ (1+e)*n ∧
          (Chart28.BaseLinear J ∧ Chart28.AvoidNF J) ∧
          (1-e)*m*Real.sqrt m ≤ 2*(J.edgeFinset.card : ℝ) ∧
          ∀ v, (J.degree v : ℝ) ≤ (1+e)*Real.sqrt m := by
  classical
  have hLo := hq.edges_lo
  have hHi := hq.degree_hi
  have hMass := hq.mass_lo
  have hMass' := hq.mass_hi
  simp only [Fintype.card_fin] at hLo hHi hMass hMass'
  obtain ⟨s, hs, hsD, hsn, hse⟩ := QuotientPrep.exists_pruned_dense Q k hN ha
    (by simpa only [Fintype.card_fin] using hLo) hHi hcost
  simp only [Fintype.card_fin] at hsn hse
  let U := (s : Set (Fin N))
  let R := Q.induce U
  let m := Fintype.card U
  have hm_eq : m = s.card := Fintype.card_coe _
  let F : Fin m ≃ U := (Fintype.equivFin U).symm
  let J := R.comap F
  let iso : J ≃g R := Iso.comap F R
  have hlinR : Chart28.BaseLinear R := baseLinear_induce_of_goodQuotient hq s hb ha'
    (fun i => hk.trans (hs i)) hbook
  have hNFR : Chart28.AvoidNF R := havoid s hs
  have hmn : m ≤ N := by rw [hm_eq]; simpa only [Fintype.card_fin] using s.card_le_univ
  have hmlo : (1-3*a)*(N:ℝ) ≤ m := by rw [hm_eq]; exact hsn
  have hD0 : (0:ℝ) ≤ (1+a)*Real.sqrt N := by positivity
  have bounds (D : ℝ) (hD : D ≤ (1+a)*Real.sqrt N) :=
    core_scale (E := 2*(R.edgeFinset.card:ℝ)) (Nat.cast_nonneg n) (Nat.cast_nonneg N)
      (Nat.cast_nonneg m) (Nat.cast_nonneg b) ha hae he hmlo (Nat.cast_le.mpr hmn)
      hMass hMass' hse hD
  obtain ⟨hm₁,hm₂,hE,_⟩ := bounds 0 hD0
  refine ⟨m, J, hm₁, hm₂, ⟨reindex_linear F.toEmbedding R hlinR,
    reindex_avoidNF F.toEmbedding R hNFR⟩, ?_, ?_⟩
  · exact hE.trans_eq (congrArg (fun t : ℕ => 2*(t:ℝ)) iso.card_edgeFinset_eq.symm)
  · intro x
    apply le_trans (Nat.cast_le.mpr ((iso.degree_eq x).symm.le))
    exact (bounds _ (hsD (iso x))).2.2.2

end Erdos713.QuotientPost
end

/- # The block-quotient stability conclusion implies the actual linear, non-Fano-free
    quotient required at the midpoint. The peeling cost is uniform as `n → ∞` for each `b`. -/

noncomputable section
open Filter
open scoped Classical Finset
namespace Erdos713.QuotientPost

/-- Stage C through the block decomposition: no structural hereditary property is assumed
    of the quotient except the density and Hamming stability conclusion `GoodQuotient`. -/
abbrev ClusterStage (C : ℕ) : Prop :=
  ∀ a : ℝ, 0 < a → a ≤ 1/100 → ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/100 ∧
    ∀ᶠ b : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
      BookCount.BookFree G (2*b+C) → (1-δ)*(Real.sqrt ((b:ℝ)*n)*n) ≤
        2*(G.edgeFinset.card:ℝ) →
      ∃ (N : ℕ) (Q : SimpleGraph (Fin N)) (cell : Fin N → Finset (Fin n)),
        BookStability.GoodQuotient G Q cell b a

/-- Stage C after peeling and the two block lifts, on exactly the graph types of stage E. -/
theorem stageC_of_clusters (C : ℕ) (hclusters : ClusterStage C) :
    ∀ e : ℝ, 0 < e → e ≤ 1/100 → ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/100 ∧
    ∀ᶠ b : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
      (BinaryStage.H b).Free G → BookCount.BookFree G (2*b+C) →
      (1-δ)*(Real.sqrt ((b:ℝ)*n)*n) ≤ 2*(G.edgeFinset.card:ℝ) →
      ∃ (N : ℕ) (Q : SimpleGraph (Fin N)),
        (1-e)*n ≤ (N:ℝ)*b ∧ (N:ℝ)*b ≤ (1+e)*n ∧
        (Chart28.BaseLinear Q ∧ Chart28.AvoidNF Q) ∧
        (1-e)*N*Real.sqrt N ≤ 2*(Q.edgeFinset.card:ℝ) ∧
        ∀ v, (Q.degree v : ℝ) ≤ (1+e)*Real.sqrt N := by
  classical
  intro e he he'
  let M : ℝ := 64*(denom26:ℝ)^2
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hM' : 0 < M+1 := by linarith
  let a := min (e/10) (min (1/20000:ℝ) (1/(M+1)))
  have ha : 0 < a := by dsimp only [a]; exact lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  have hae : 10*a ≤ e := by have h : a ≤ e/10 := min_le_left ..; linarith
  have haa : a ≤ 1/20000 := (min_le_right ..).trans (min_le_left ..)
  have ht : a*(64*(denom26:ℝ)^2) ≤ 1 := by
    have h : a ≤ 1/(M+1) := (min_le_right ..).trans (min_le_right ..)
    have ht := (le_div_iff₀ hM').mp h
    change a*M ≤ 1
    linarith
  have ha01 : a ≤ 1/100 := by linarith
  obtain ⟨δ,hδ,hδ',hC⟩ := hclusters a ha ha01
  refine ⟨δ,hδ,hδ',?_⟩
  filter_upwards [hC,eventually_ge_atTop (100+8*C),eventually_ge_atTop denom26] with b hC hb hb'
  filter_upwards [hC,eventually_peel_budget a ha ha01 b coreDeg26,eventually_ge_atTop 1] with n hC hpeel hn
  have : NeZero n := ⟨by omega⟩
  intro G hf hbook hE
  obtain ⟨N,Q,cell,hq⟩ := hC G hbook hE
  have hmass := hq.mass_lo
  simp only [Fintype.card_fin] at hmass
  obtain ⟨hN,hcost⟩ := hpeel N hmass
  apply post_core hq hbook hb (le_max_left 6 _) ha.le haa hae he' hN hcost
  intro s hdeg
  exact avoidNF_induce_of_goodQuotient Q hq s hb' ha.le (by linarith) ht hdeg hf

end Erdos713.QuotientPost
end
