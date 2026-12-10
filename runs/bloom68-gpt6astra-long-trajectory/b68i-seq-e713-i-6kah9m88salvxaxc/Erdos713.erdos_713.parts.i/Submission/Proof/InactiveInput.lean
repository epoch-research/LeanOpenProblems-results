import Submission.Proof.InactiveGreedy
import Submission.Proof.CoreBridgeEndpoint
import Submission.Proof.SingleWeakDefinitions

/-! All-root physical mesocap bounds, same-original-M funds, and a genuine
CURRENT low-edge-load peel producing every Retune713.Input field. The external
B is not identified with any relation later frozen internally by CoreBridge. -/
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace InactiveGrid
open Finset SimpleGraph Balance713
open scoped Classical
universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable
noncomputable section

/-- Definitional agreement with the NEW actual Gibbs square family. -/
lemma allowedSquares_eq_gibbs (G B : SimpleGraph V) :
    allowedSquares G B = Gibbs713.allowedSquares G B.edgeFinset := rfl

lemma pairCodegree_eq {G : SimpleGraph V} {x z : V} (hxz : x ≠ z) :
    pairCodegree G s(x,z) = WeakSector.codeg G x z := by
  unfold pairCodegree WeakSector.codeg
  rw [all_common_roots G hxz]
  congr 1
  ext y
  simp

/-- The sum uses every actual root of the pair, including zero-demand roots.
There is no positive-root reservoir normalizer. -/
lemma q_eq_all_roots {G : SimpleGraph V} (w : SquareWeight G) (p : Sym2 V) (y : V) :
    w.q p y = ∑ z ∈ roots G p, w.matrix p s(y,z) := by
  symm
  apply sum_subset (subset_univ _)
  intro z _ hz
  apply w.matrix_off
  intro hsq
  exact hz ((mem_roots G p z).mpr ((pair_actual_iff G p y z).mp hsq).2.1)

lemma q_le_physical_codegree {G : SimpleGraph V} (w : SquareWeight G) {b : ℝ}
    (hb : 0 ≤ b) (hcap : ∀ Q, w.weight Q ≤ b) (p : Sym2 V) (y : V) :
    w.q p y ≤ b*(pairCodegree G p:ℝ) := by
  rw [q_eq_all_roots]
  calc
    _ ≤ ∑ _z ∈ roots G p, b := by
      apply sum_le_sum
      intro z _
      unfold SquareWeight.matrix
      split_ifs <;> first | exact hcap _ | exact hb
    _ = _ := by simp [pairCodegree,mul_comm]

lemma q_zero_on_B {G B : SimpleGraph V} (w : SquareWeight G)
    (hoff : ∀ Q, Q ∉ allowedSquares G B → w.weight Q = 0)
    {p : Sym2 V} (hp : p ∈ B.edgeFinset) (y : V) : w.q p y = 0 := by
  apply sum_eq_zero
  intro z _
  unfold SquareWeight.matrix
  split_ifs
  · apply hoff
    intro h
    exact (mem_allowedSquares G B _ |>.mp h).2 p (Sym2.mem_mk_left _ _) hp
  · rfl

/-- The physical ambient cap applies to every proper off-B pair. Diagonal
pairs and B-pairs are zero, and all other root coordinates (even unused ones)
are bounded without a positivity hypothesis. -/
lemma all_root_bound {G R B : SimpleGraph V} (hRG : R ≤ G) (w : SquareWeight R)
    {k u : ℝ} (hk : 0 < k) (hu : 0 ≤ u) (hn : 0 < Fintype.card V)
    (hmeso : SingleWeak.OffBMesocap G (B.edgeFinset : Set (Sym2 V))
      (u*Real.sqrt (Fintype.card V)))
    (hcap : ∀ Q, w.weight Q ≤ k/Real.sqrt (Fintype.card V))
    (hoff : ∀ Q, Q ∉ allowedSquares R B → w.weight Q = 0) :
    ∀ p y, w.q p y ≤ k*u := by
  have hs : 0 < Real.sqrt (Fintype.card V) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hb : 0 ≤ k/Real.sqrt (Fintype.card V) := div_nonneg hk.le hs.le
  intro p y
  induction p using Sym2.inductionOn with
  | _ x z =>
    by_cases hxz : x = z
    · subst z
      rw [w.q_off (by simp)]
      exact mul_nonneg hk.le hu
    by_cases hp : s(x,z) ∈ B.edgeFinset
    · rw [q_zero_on_B w hoff hp]
      exact mul_nonneg hk.le hu
    · have hc : (pairCodegree R s(x,z):ℝ) ≤ u*Real.sqrt (Fintype.card V) := by
        calc
          _ ≤ (pairCodegree G s(x,z):ℝ) := Nat.cast_le.mpr (pairCodegree_mono hRG _)
          _ = (WeakSector.codeg G x z:ℝ) := by rw [pairCodegree_eq hxz]
          _ ≤ _ := hmeso x z hxz hp
      calc
        _ ≤ (k/Real.sqrt (Fintype.card V))*(pairCodegree R s(x,z):ℝ) :=
          q_le_physical_codegree w hb hcap _ _
        _ ≤ (k/Real.sqrt (Fintype.card V))*(u*Real.sqrt (Fintype.card V)) :=
          mul_le_mul_of_nonneg_left hc hb
        _ = k*u := by field_simp

lemma same_M_root_cap {G : SimpleGraph V} (w : SquareWeight G) {k u M : ℝ}
    (hk : 0 < k) (hM : 0 < M) (huM : u ≤ 2/(k*M))
    (hq : ∀ p y, w.q p y ≤ k*u) : ∀ p y, w.q p y/2 ≤ 1/M := by
  have hu := (le_div_iff₀ (mul_pos hk hM)).mp huM
  intro p y
  apply (le_div_iff₀ hM).mpr
  have h := mul_le_mul_of_nonneg_right (hq p y) hM.le
  nlinarith

/-- Actual tight q/2 funds at the original M, with all original wedge
coordinates and ONE shared physical activity. No reset of M occurs here. -/
def fundedAtOriginalM {G : SimpleGraph V} (w : SquareWeight G) (b k u M : ℝ)
    (hk : 0 < k) (hM : 0 < M) (huM : u ≤ 2/(k*M))
    (hoff : ∀ Q, Q ∉ squares G → w.weight Q = 0)
    (hcap : ∀ Q, w.weight Q ≤ b)
    (hq : ∀ p y, w.q p y ≤ k*u) (hload : ∀ e, w.edgeLoad e ≤ 1/2) :
    FundedPack G b M :=
  w.fundedBalanced b M hoff hcap (same_M_root_cap w hk hM huM hq)
    (fun e _ => by linarith [hload e])

lemma fundedAtOriginalM_spec {G : SimpleGraph V} (w : SquareWeight G) (b k u M : ℝ)
    (hk : 0 < k) (hM : 0 < M) (huM : u ≤ 2/(k*M))
    (hoff : ∀ Q, Q ∉ squares G → w.weight Q = 0)
    (hcap : ∀ Q, w.weight Q ≤ b)
    (hq : ∀ p y, w.q p y ≤ k*u) (hload : ∀ e, w.edgeLoad e ≤ 1/2) :
    let F := fundedAtOriginalM w b k u M hk hM huM hoff hcap hq hload
    F.pack = w ∧ F.Tight ∧ (∀ p y, F.mu (p,y) = w.q p y/2) ∧
      (∀ e, fundLoad G F.mu e = w.edgeLoad e) ∧
      (∀ e, activity F.pack F.mu e = 2*w.edgeLoad e ∧ activity F.pack F.mu e ≤ 1) := by
  exact ⟨rfl,w.balanced_tight,fun _ _ => rfl,w.balanced_load,
    fun e => ⟨w.balanced_activity e,by
      change activity w w.balanced e ≤ 1
      rw [w.balanced_activity]
      linarith [hload e]⟩⟩

lemma physical_edge_bound {G : SimpleGraph V} {D : ℝ}
    (hdeg : ∀ x, (G.degree x:ℝ) ≤ D*Real.sqrt (Fintype.card V)) :
    (G.edgeFinset.card:ℝ) ≤ D*Retune713.scale (Fintype.card V)/2 := by
  have h : (∑ x : V, (G.degree x:ℝ)) ≤ ∑ _x : V, D*Real.sqrt (Fintype.card V) :=
    sum_le_sum (fun x _ => hdeg x)
  have he : (∑ x : V, (G.degree x:ℝ)) = 2*(G.edgeFinset.card:ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  rw [he] at h
  simp only [sum_const,card_univ,nsmul_eq_mul] at h
  dsimp [Retune713.scale]
  nlinarith

/-- A closed mask supplied by an actual finite CURRENT peel. The input graph
and its original carrier do not change; X is only the set of fired triggers,
not the paid graph cut used in the final theorem. -/
structure Peeled {G B : SimpleGraph V} (w : SquareWeight G) (θ : ℝ) where
  mask : Finset (SquareKey V)
  subset : mask ⊆ squares G
  fired : Finset (Sym2 V)
  fired_subset : fired ⊆ G.edgeFinset
  closed : mask = (squares G).filter (fun Q => ∀ e ∈ fired, ¬Incident G Q e)
  loss : w.mass-θ*(G.edgeFinset.card:ℝ) ≤ (w.restrict mask).mass
  floor : ∀ e, 0 < (w.restrict mask).edgeLoad e → θ ≤ (w.restrict mask).edgeLoad e

lemma exists_current_peel {G B : SimpleGraph V} (w : SquareWeight G) {θ : ℝ} (hθ : 0 ≤ θ) :
    Nonempty (Peeled (B := B) w θ) := by
  obtain ⟨A,hA,X,hX,hclosed,hm,hfloor⟩ := w.prune_floor hθ
  exact ⟨⟨A,hA,X,hX,hclosed,hm,hfloor⟩⟩

/-- Every entry field is proved from the concrete capped weight, physical
mesocap, and the actual peel. The external B need not be locally clustered. -/
theorem input_of_current_peel {G R B : SimpleGraph V} (hRG : R ≤ G)
    (w : SquareWeight R) {D σ k u : ℝ}
    (hD : 0 < D) (hσ : 0 < σ) (hk : 0 < k) (hu : 0 ≤ u)
    (hn : 0 < Fintype.card V) (hf : F160.graph.Free G)
    (hdeg : ∀ x, (G.degree x:ℝ) ≤ D*Real.sqrt (Fintype.card V))
    (hmeso : SingleWeak.OffBMesocap G (B.edgeFinset : Set (Sym2 V))
      (u*Real.sqrt (Fintype.card V)))
    (huβ : u ≤ σ/(2240*D*k))
    (hcap : ∀ Q, w.weight Q ≤ k/Real.sqrt (Fintype.card V))
    (hoff : ∀ Q, Q ∉ allowedSquares R B → w.weight Q = 0)
    (hload : ∀ e, w.edgeLoad e ≤ 1/2)
    (hmass : σ*Retune713.scale (Fintype.card V) ≤ w.mass)
    (P : Peeled (B := B) w (σ/D)) :
    Retune713.Input R (w.restrict P.mask) D (σ/2) k (fun _ => 1) ∧
      (∀ p y, (w.restrict P.mask).q p y ≤ k*u) ∧
      (∀ p ∈ B.edgeFinset, ∀ y, (w.restrict P.mask).q p y = 0) ∧
      (w.mass-(w.restrict P.mask).mass ≤ (σ/2)*Retune713.scale (Fintype.card V)) := by
  let v := w.restrict P.mask
  have hv (Q : SquareKey V) : v.weight Q ≤ w.weight Q := w.restrict_le _ Q
  have hvload (e : Sym2 V) : v.edgeLoad e ≤ 1/2 := (w.edgeLoad_mono hv e).trans (hload e)
  have hvoff (Q : SquareKey V) (hQ : Q ∉ allowedSquares R B) : v.weight Q = 0 :=
    le_antisymm ((hv Q).trans_eq (hoff Q hQ)) (v.nonneg Q)
  have hvq : ∀ p y, v.q p y ≤ k*u :=
    all_root_bound hRG v hk hu hn hmeso (fun Q => (hv Q).trans (hcap Q)) hvoff
  have hdR (x : V) : (R.degree x:ℝ) ≤ D*Real.sqrt (Fintype.card V) :=
    (Nat.cast_le.mpr (SimpleGraph.degree_le_of_le hRG)).trans (hdeg x)
  have hEdge := physical_edge_bound hdR
  have hbill : (σ/D)*(R.edgeFinset.card:ℝ) ≤ (σ/2)*Retune713.scale (Fintype.card V) := by
    have h := mul_le_mul_of_nonneg_left hEdge (div_nonneg hσ.le hD.le)
    calc
      _ ≤ (σ/D)*(D*Retune713.scale (Fintype.card V)/2) := h
      _ = _ := by field_simp
  have hloss : w.mass-v.mass ≤ (σ/2)*Retune713.scale (Fintype.card V) := by
    linarith [P.loss]
  have hbeta : v.beta ≤ 1/2240 := by
    have h := v.beta_le_q_div (div_pos hσ hD) (mul_nonneg hk.le hu) P.floor hvq
    apply h.trans
    apply (div_le_iff₀ (div_pos hσ hD)).mpr
    have hu' := (le_div_iff₀ (by positivity : 0 < 2240*D*k)).mp huβ
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hD).mpr
    nlinarith
  refine ⟨{
    free := ?_
    degree := hdR
    density := ?_
    cap := fun Q => (hv Q).trans (hcap Q)
    off := fun Q hQ => hvoff Q (fun h => hQ ((mem_allowedSquares R B Q).mp h).1)
    load_cap := hvload
    activity := fun e => by linarith [hvload e]
    original_cap := fun _ => le_rfl
    beta := hbeta },hvq,?_,hloss⟩
  · rintro ⟨f⟩
    exact hf ⟨(SimpleGraph.Copy.ofLE R G hRG).comp f⟩
  · linarith
  · intro p hp y
    exact q_zero_on_B v hvoff hp y

/-- Full provenance of the one newly constructed input. In particular its
pack IS the peeled once-square scan, and its funds use the same original M. -/
structure GreedyEntry (R B : SimpleGraph V) (D σ k u M : ℝ)
    (hb : 0 ≤ k/Real.sqrt (Fintype.card V)) where
  peeling : Peeled (B := B) (greedyPack R B (k/Real.sqrt (Fintype.card V)) hb) (σ/D)
  funds : FundedPack R (k/Real.sqrt (Fintype.card V)) M
  pack_eq : funds.pack = (greedyPack R B (k/Real.sqrt (Fintype.card V)) hb).restrict peeling.mask
  input : Retune713.Input R funds.pack D (σ/2) k (fun _ => 1)
  balanced : ∀ p y, funds.mu (p,y) = funds.pack.q p y/2
  tight : funds.Tight
  root_cap : ∀ p y, funds.pack.q p y ≤ k*u
  B_zero : ∀ p ∈ B.edgeFinset, ∀ y, funds.pack.q p y = 0
  fund_load : ∀ e, fundLoad R funds.mu e = funds.pack.edgeLoad e
  one_activity : ∀ e, activity funds.pack funds.mu e = 2*funds.pack.edgeLoad e
  current_floor : ∀ e, 0 < funds.pack.edgeLoad e → σ/D ≤ funds.pack.edgeLoad e
  loss : (greedyPack R B (k/Real.sqrt (Fintype.card V)) hb).mass-funds.pack.mass ≤
    (σ/2)*Retune713.scale (Fintype.card V)

/-- Actual finite scan → actual current-load peel → same-M q/2 ledger →
ALL fixed-input fields. No positive-core premise or R114 entry is used. -/
theorem exists_greedy_entry {G R B : SimpleGraph V} (hRG : R ≤ G)
    {D σ k u M : ℝ} (hD : 0 < D) (hσ : 0 < σ) (hk : 0 < k)
    (hu : 0 ≤ u) (hM : 0 < M) (hn : 0 < Fintype.card V)
    (hf : F160.graph.Free G)
    (hdeg : ∀ x, (G.degree x:ℝ) ≤ D*Real.sqrt (Fintype.card V))
    (hmeso : SingleWeak.OffBMesocap G (B.edgeFinset : Set (Sym2 V))
      (u*Real.sqrt (Fintype.card V)))
    (huβ : u ≤ σ/(2240*D*k)) (huM : u ≤ 2/(k*M))
    (hb : 0 ≤ k/Real.sqrt (Fintype.card V))
    (hmass : σ*Retune713.scale (Fintype.card V) ≤
      (greedyPack R B (k/Real.sqrt (Fintype.card V)) hb).mass) :
    Nonempty (GreedyEntry R B D σ k u M hb) := by
  let w := greedyPack R B (k/Real.sqrt (Fintype.card V)) hb
  obtain ⟨P⟩ := exists_current_peel (B := B) w (div_nonneg hσ.le hD.le)
  obtain ⟨I,hq,hzero,hloss⟩ := input_of_current_peel hRG w hD hσ hk hu hn hf hdeg hmeso huβ
    (greedy_cap _ _ _ hb) (greedy_off _ _ _ hb) (greedy_load_cap _ _ _ hb) hmass P
  let v := w.restrict P.mask
  let F := fundedAtOriginalM v (k/Real.sqrt (Fintype.card V)) k u M hk hM huM
    I.off I.cap hq I.load_cap
  exact ⟨{
    peeling := P
    funds := F
    pack_eq := rfl
    input := I
    balanced := fun _ _ => rfl
    tight := v.balanced_tight
    root_cap := hq
    B_zero := hzero
    fund_load := v.balanced_load
    one_activity := v.balanced_activity
    current_floor := P.floor
    loss := hloss }⟩

end
end InactiveGrid
