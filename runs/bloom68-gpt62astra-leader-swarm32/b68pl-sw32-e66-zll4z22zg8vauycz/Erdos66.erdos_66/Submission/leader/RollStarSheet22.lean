import Submission.RollRate25
import Submission.RollStar22
import Submission.Control

/-! # Two-sided star bounds, uniform over all finite endpoint universes

Only the smaller-to-larger ordered address comparison uses the expensive occupancy
estimate. To reverse a sheet we transpose the entire candidate relation; this works for
an arbitrary (even asymmetric) `keep` predicate. -/

namespace Erdos66.Roll.Star22
open Finset Filter Real

/-- Both weighted neighbor sums, with no dependence on the global sampling horizon or
on the index universes used to form a bipartite graph. -/
def Below (M : Model) (r s : ℕ) (E : Finset (ℕ × ℕ)) (z : ℝ) : Prop :=
  (∀ i K, (∑ j ∈ K, M.rate j * M.edges r s E i j) ≤ z) ∧
  (∀ j K, (∑ i ∈ K, M.rate i * M.edges r s E i j) ≤ z)

theorem Below.mono {M : Model} {r s : ℕ} {E : Finset (ℕ × ℕ)} {z z' : ℝ}
    (h : Below M r s E z) (hzz : z ≤ z') : Below M r s E z' :=
  ⟨fun i K => (h.1 i K).trans hzz, fun j K => (h.2 j K).trans hzz⟩

def transpose (E : Finset (ℕ × ℕ)) := E.map (Equiv.prodComm _ _).toEmbedding

theorem transpose_sub (M : Model) {n r s : ℕ} {keep : ℕ → ℕ → Prop} {E : Finset (ℕ × ℕ)}
    (h : E ⊆ M.pairs n r s keep) : transpose E ⊆ M.pairs n s r (fun x y => keep y x) := by
  classical
  intro p hp
  obtain ⟨q,hq,rfl⟩ := mem_map.mp hp
  have H := h hq
  simp only [Model.pairs, mem_filter, HasAntidiagonal.mem_antidiagonal] at H ⊢
  change (q.2+q.1=n ∧ _)
  rw [Nat.add_comm q.2 q.1]
  exact ⟨H.1, H.2.2.2.1, H.2.2.2.2.1, H.2.1, H.2.2.1,
    H.2.2.2.2.2.2.1, H.2.2.2.2.2.1, H.2.2.2.2.2.2.2⟩

@[simp] theorem edges_transpose (M : Model) (r s : ℕ) (E : Finset (ℕ × ℕ)) (i j : Key) :
    M.edges s r (transpose E) j i = M.edges r s E i j := by
  classical
  unfold Model.edges transpose
  rw [filter_map, card_map]
  congr 1
  exact filter_congr (fun q _ => and_comm)

theorem Below.reverse {M : Model} {r s : ℕ} {E : Finset (ℕ × ℕ)} {z : ℝ}
    (h : Below M s r (transpose E) z) : Below M r s E z := by
  constructor
  · intro i K; simpa only [edges_transpose] using h.2 i K
  · intro j K; simpa only [edges_transpose] using h.1 j K

/-- Any filtered pairing of the two epochs with the given upper envelope on its brick size. -/
def Sheet (M : Model) (n r s d : ℕ) (z : ℝ) : Prop :=
  ∀ (keep : ℕ → ℕ → Prop) (E : Finset (ℕ × ℕ)), E ⊆ M.pairs n r s keep →
    (∀ i j, (M.edges r s E i j : ℝ) ≤ (2:ℝ)^d) → Below M r s E z

theorem Sheet.reverse {M : Model} {n r s d : ℕ} {z : ℝ} (h : Sheet M n r s d z) : Sheet M n s r d z := by
  intro keep E hE hW
  exact (h _ _ (transpose_sub M hE) (by simpa only [edges_transpose] using fun i j => hW j i)).reverse

theorem Sheet.mono {M : Model} {n r s d : ℕ} {z z' : ℝ} (h : Sheet M n r s d z) (hzz : z ≤ z') :
    Sheet M n r s d z' := fun keep E he hw => (h keep E he hw).mono hzz

/-- Only the two address-count cardinality lemmas are kept in the combinatorial input.
The tag function uses the literal count `∏ b_c² palette_c`. -/
def tags (M : Model) (t : ℕ) := ∏ c ∈ M.wall t, M.b c ^ 2 * M.palette c

def Occupancy (M : Model) (r s : ℕ) : Prop :=
  ∀ (n : ℕ) (keep : ℕ → ℕ → Prop) (E : Finset (ℕ × ℕ)), E ⊆ M.pairs n r s keep →
    (∀ j, ((oldKeys M r s E j).card : ℝ) ≤
      (routeConst M r s : ℝ)*(tags M r:ℝ)*sqrt ((M.N (r+1):ℝ)/(M.U r:ℝ)+2)) ∧
    (∀ i, ((newKeys M r s E i).card : ℝ) ≤ (3*(tags M s:ℝ))*((M.L s:ℝ)/(M.L r:ℝ)))

/-- The larger epoch is a neighbor of target epoch `v`, and the smaller epoch reaches
its lower prefix. This includes every non-tiny midremote graph. -/
def Reaches (M : Model) (v r s : ℕ) : Prop := r ≤ s ∧ s ≤ v ∧ v ≤ s+1 ∧ M.L s < M.N (r+1)

theorem reaches_near (M : Model) (hl : Monotone M.left) {v r s : ℕ}
    (hr : v ≤ r+1) (hrs : r ≤ s) (hs : s ≤ v) : Reaches M v r s := by
  refine ⟨hrs,hs,by omega,?_⟩
  have hLu : M.L s ≤ M.L (r+1) := M.L_mono hl (by omega)
  have hU : 1 < M.U (r+1) := by
    have hh : M.U r < M.U (r+1) := M.U_strictMono (Nat.lt_succ_self r)
    have := M.U_pos r
    omega
  exact hLu.trans_lt (by
    change M.L (r+1) < M.U (r+1)*M.L (r+1)
    simpa using Nat.mul_lt_mul_of_pos_right hU (M.L_pos (r+1)))

/-- The remaining geometric/numerical inputs are all deterministic and scoped to their
actual scales. Separating `M.meets` means no resampling or change of Model is required. -/
structure SliceData (M : Model) (v d j r s : ℕ) : Prop where
  width : s - M.left s ≤ d
  label : M.k s ≤ 2^(j+1)
  buffer : ∀ c ∈ Ico (max r (M.left s)) s, M.b c ≤ 2^(j+2)
  mesh : log (M.N (r+1):ℝ) - log (M.N r:ℝ) ≤ log (M.L r:ℝ)/4
  margin : log (M.N v:ℝ)/(16*(d:ℝ)) ≤ log (M.L r:ℝ)
  old_tag : (tags M r : ℝ) ≤ exp (log (M.N v:ℝ) / (200*((d:ℝ)+2)^10))
  new_tag : (tags M s : ℝ) ≤ exp (log (M.N v:ℝ) / (200*((d:ℝ)+2)^10))

theorem key_rate (M : Model) (n r : ℕ) : RateOn M M.rate n r (sqrt (log ((n:ℝ)+1))) :=
  fun _ ha _ hn => M.rate_key_le_sqrtLog_div_L ha hn

theorem rate_log_le (M : Model) {n v : ℕ} (hn : n < M.N (v+1))
    (hv : log (M.N (v+1):ℝ) ≤ 2*log (M.N v:ℝ)) :
    sqrt (log ((n:ℝ)+1)) ≤ sqrt (2*log (M.N v:ℝ)+1) := by
  apply sqrt_le_sqrt
  have h := log_le_log (by positivity : (0:ℝ)< n+1) (show ((n:ℝ)+1) ≤ M.N (v+1) by exact_mod_cast hn)
  linarith

theorem ordered_sheet (M : Model) {v d j n r s : ℕ} (hocc : Occupancy M r s)
    (hdata : SliceData M v d j r s) (hd : 0 < d) (hn : n < M.N (v+1))
    (hV : log (M.N (v+1):ℝ) ≤ 2*log (M.N v:ℝ))
    (hstage : stageGood routeCap d j (log (M.N v:ℝ))) : Sheet M n r s d (exp (-log (M.L r:ℝ)/8)) := by
  intro keep E he hw
  obtain ⟨ho,hn'⟩ := hocc n keep E he
  have G (I J : Finset Key) := roll_stars M E he I J id id Function.injective_id.injOn Function.injective_id.injOn
    M.rate (Nat.cast_nonneg (tags M r)) (Nat.cast_nonneg (tags M s))
    (show 0 ≤ (2:ℝ)^d by positivity) (sqrt_nonneg (log ((n:ℝ)+1)))
    (M.U_pos r) (M.L_pos r) (M.L_pos s) (M.N_pos (r+1)) (key_rate M n r) (key_rate M n s)
    hdata.mesh hdata.width hdata.label hdata.buffer hd hstage hdata.margin hdata.old_tag hdata.new_tag
    le_rfl (rate_log_le M hn hV) (fun i _ j' _ => hw i j') (fun j' _ => ho j') (fun i _ => hn' i)
  exact ⟨fun i K => (G {i} K).1 i (mem_singleton_self _), fun j K => (G K {j}).2 j (mem_singleton_self _)⟩

/-- Deterministic full-stage control; takes arbitrary subsets and all finite key pools,
including subsets of the finite Bernoulli horizon, and covers both near orientations. -/
def StarStage (M : Model) (v d : ℕ) : Prop := ∀ n < M.N (v+1),
  (∀ r s, v ≤ r+1 → r ≤ v → v ≤ s+1 → s ≤ v →
    Sheet M n r s d (exp (-log (M.L v:ℝ)/16))) ∧
  (∀ r s, Reaches M v r s → Sheet M n r s d (exp (-(log (M.N v:ℝ)/(128*(d:ℝ))))))

theorem StarStage.rawNear {M : Model} {v d : ℕ} (H : StarStage M v d)
    (hl : Monotone M.left) {n r s : ℕ} (hn : n < M.N (v+1))
    (h1 : v ≤ r+1) (h2 : r ≤ v) (h3 : v ≤ s+1) (h4 : s ≤ v) :
    Sheet M n r s d (exp (-(log (M.N v:ℝ)/(128*(d:ℝ))))) := by
  rcases le_total r s with h|h
  · exact (H n hn).2 r s (reaches_near M hl h1 h h4)
  · exact ((H n hn).2 s r (reaches_near M hl h3 h h2)).reverse

theorem stage_of_ordered (M : Model) {v d j : ℕ} (hl : Monotone M.left)
    (hocc : ∀ r s, Reaches M v r s → Occupancy M r s)
    (hdata : ∀ r s, Reaches M v r s → SliceData M v d j r s)
    (hd : 0 < d) (hmesh : log (M.N (v+1):ℝ) ≤ 2*log (M.N v:ℝ))
    (hprev : ∀ r ≤ v, v ≤ r+1 → log (M.L v:ℝ) ≤ 2*log (M.L r:ℝ))
    (hstage : stageGood routeCap d j (log (M.N v:ℝ))) : StarStage M v d := by
  intro n hn
  have G {r s : ℕ} (h : Reaches M v r s) := ordered_sheet M (hocc r s h) (hdata r s h) hd hn hmesh hstage
  constructor
  · have H {r s : ℕ} (h : r ≤ s) (h' : s ≤ v) (h'' : v ≤ r+1) :=
      (G (reaches_near M hl h'' h h')).mono (near_decay (hprev r (h.trans h') h'') le_rfl)
    intro r s h1 h2 h3 h4
    rcases le_total r s with hrs|hsr
    · exact H hrs h4 h1
    · exact (H hsr h2 h3).reverse
  · intro r s h
    exact (G h).mono (remote_decay (hdata r s h).margin le_rfl)

theorem eventual_stage (M : Model) (D J : ℕ → ℕ) (hl : Monotone M.left)
    (hocc : ∀ᶠ v in atTop, ∀ r s, Reaches M v r s → Occupancy M r s)
    (hdata : ∀ᶠ v in atTop, ∀ r s, Reaches M v r s → SliceData M v (D v) (J v) r s)
    (hd : ∀ᶠ v in atTop, 0 < D v) (hmesh : ∀ᶠ v in atTop, log (M.N (v+1):ℝ) ≤ 2*log (M.N v:ℝ))
    (hprev : ∀ᶠ v in atTop, ∀ r ≤ v, v ≤ r+1 → log (M.L v:ℝ) ≤ 2*log (M.L r:ℝ))
    (hmeets : M.meets D J (stageGood routeCap)) : ∀ᶠ v in atTop, StarStage M v (D v) := by
  have hg := M.meets_self hmeets (fun t => log (M.N t:ℝ)) <| Eventually.of_forall (fun t =>
    log_le_log (by exact_mod_cast M.U_pos _) (by exact_mod_cast (M.U_mono (by omega)).trans (M.U_le_N t)))
  filter_upwards [hocc,hdata,hd,hmesh,hprev,hg] with v ho hdata hd hmesh hprev hG
  exact stage_of_ordered M hl ho hdata hd hmesh hprev hG

end Erdos66.Roll.Star22
