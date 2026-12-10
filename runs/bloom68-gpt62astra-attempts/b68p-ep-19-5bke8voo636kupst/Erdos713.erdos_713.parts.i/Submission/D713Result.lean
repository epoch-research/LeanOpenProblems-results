import Submission.D713Binary
import Submission.D713Bad
import Submission.D713Complete
import Submission.D713Heavy
import Submission.D713Light
import Submission.D713PackExtract

/-! A single finite bipartite forbidden graph has incompatible square-scale
extremal numbers along two sequences of host orders. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace D713
open SimpleGraph Filter Asymptotics BookBounds
open scoped Classical Topology
noncomputable section

theorem encoded : Encodes Pack.kk := by
  apply Gadget.encodes_of_transfer
  apply Pack.transfer_of_noDeck
  intro c C hc hC
  obtain ⟨θ,hθ,hθ',finish⟩ := Pack.exists_completion_threshold
  filter_upwards [Pack.lightSite c C θ hc hC hθ hθ', Pack.heavySite c C θ hc hC hθ hθ'] with n hl hh
  intro G D hD
  apply finish n G D
  by_cases h : D.books.card ≤ 2*D.heavy.card
  · exact hh G D hD h
  · exact hl G D hD h

private abbrev expn := (3/2:ℝ)
private abbrev valAt {q : ℕ} (H : SimpleGraph (Fin q)) (n : ℕ) : ℝ :=
  (extremalNumber n H:ℝ)/(n:ℝ)^expn

private theorem realizes {q : ℕ} {H : SimpleGraph (Fin q)} (he : 2 ≤ H.edgeFinset.card) (n : ℕ) :
    ∃ G : SimpleGraph (Fin n), H.Free G ∧ score G = valAt H n := by
  have hn : H ≠ ⊥ := by
    intro hb
    rw [edgeFinset_eq_empty.mpr hb] at he
    contradiction
  obtain ⟨G,d,h⟩ := exists_isExtremal_free (V := Fin n) hn
  have eqd : d = (fun a b ↦ Classical.propDecidable (G.Adj a b)) := Subsingleton.elim ..
  subst d
  have hh := isExtremal_free_iff.mp h
  refine ⟨G,hh.1,?_⟩
  have hc : G.edgeFinset.card = extremalNumber n H := by simpa using hh.2
  simp only [score,Fintype.card_fin,valAt]
  congr 2

private theorem bound_high {q k : ℕ} {H : SimpleGraph (Fin q)} (hk : 0 < k)
    (he : 2 ≤ H.edgeFinset.card) (tr : Transfer H k) {u : ℝ} (hu : bkCoeff k < u) :
    ∀ᶠ n : ℕ in atTop, valAt H n < u := by
  let ε := (u-bkCoeff k)/2
  have hp : 0 < ε := by dsimp [ε]; linarith
  filter_upwards [tr ε hp, upperBook hk ε hp] with n ht hb
  obtain ⟨G,hf,hG⟩ := realizes he n
  obtain ⟨K,_,hkf,hK⟩ := ht G hf
  have := hb K hkf
  dsimp [ε] at *; linarith

private theorem extremal_blow_lower {m k q : ℕ} {H : SimpleGraph (Fin q)} (hk : 0 < k) (hm : 0 < m)
    (Q : SimpleGraph (Fin m)) (hf : H.Free (blow Q k)) :
    Real.sqrt k * score Q ≤ valAt H (m*k) := by
  have hcount := card_edgeFinset_le_extremalNumber hf
  simp only [Fintype.card_prod,Fintype.card_fin,card_blow_edges] at hcount
  have posk := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk : (0:ℝ)<k)
  have h := base_score (Nat.mul_pos hm hk) hm hk Q
  dsimp only at h
  rw [Nat.cast_mul,div_self (by positivity : (m:ℝ)*k ≠ 0),mul_one,Real.sqrt_one,mul_one] at h
  rw [h,mul_div_cancel₀ _ posk.ne']
  change _ ≤ (extremalNumber (m*k) H:ℝ)/((m*k:ℕ):ℝ)^expn
  rw [show ((m*k:ℕ):ℝ)^expn = ((m*k:ℕ):ℝ)*radius (m*k) by
    rw [show expn = 1+1/2 by norm_num [expn],Real.rpow_add (by positivity),Real.rpow_one,← Real.sqrt_eq_rpow]; rfl]
  rw [Nat.cast_mul]
  apply div_le_div_of_nonneg_right _ (by dsimp [BookBounds.radius]; positivity)
  exact_mod_cast hcount

private theorem high_limit {q k : ℕ} {H : SimpleGraph (Fin q)} (hk : 0 < k)
    (he : 2 ≤ H.edgeFinset.card) (test : TestsSplit H k) (tr : Transfer H k) :
    ∃ n : ℕ → ℕ, Tendsto n atTop atTop ∧ Tendsto (fun i ↦ valAt H (n i)) atTop (𝓝 (bkCoeff k)) := by
  obtain ⟨m,Q,hm,sq,free,hs⟩ := splitHigh
  have hn := tendsto_atTop_mono (fun i ↦ Nat.le_mul_of_pos_right (m i) hk) hm
  refine ⟨fun i ↦ m i*k,hn,tendsto_order.mpr ⟨?_,?_⟩⟩
  · intro b hb
    have lim := hs.const_mul (Real.sqrt k)
    rw [show Real.sqrt k*(1/2) = bkCoeff k by unfold bkCoeff; ring] at lim
    filter_upwards [hm.eventually (eventually_gt_atTop 0), lim.eventually_const_lt hb] with i hi hc
    exact hc.trans_le (extremal_blow_lower hk hi (Q i) fun h ↦ free i (test.1 _ _ (sq i) h))
  · intro b hb; exact hn.eventually (bound_high hk he tr hb)

private theorem raise_power {f : ℕ → ℝ} {n : ℕ → ℕ} {p r c : ℝ} (hpr : p < r)
    (hn : Tendsto n atTop atTop)
    (hf : Tendsto (fun i ↦ f (n i)/(n i:ℝ)^p) atTop (𝓝 c)) :
    Tendsto (fun i ↦ f (n i)/(n i:ℝ)^r) atTop (𝓝 0) := by
  have l := hf.mul ((tendsto_rpow_neg_atTop (sub_pos.mpr hpr)).comp (tendsto_natCast_atTop_atTop.comp hn))
  rw [mul_zero] at l
  apply l.congr'
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi
  have hp : 0 < (n i:ℝ) := Nat.cast_pos.mpr hi
  change f _ / _ * (n i:ℝ)^(-(r-p)) = _
  rw [neg_sub,Real.rpow_sub hp]
  field_simp [(Real.rpow_pos_of_pos hp p).ne']

private theorem forced_limit {q k : ℕ} {H : SimpleGraph (Fin q)} {a c : ℝ} (hk : 0 < k)
    (hc : 0<c) (equiv : IsEquivalent atTop (fun n ↦ (extremalNumber n H:ℝ)) (fun n ↦ c*(n:ℝ)^a))
    (hi : ∃ n : ℕ → ℕ, Tendsto n atTop atTop ∧ Tendsto (fun i ↦ valAt H (n i)) atTop (𝓝 (bkCoeff k))) :
    Tendsto (valAt H) atTop (𝓝 (bkCoeff k)) := by
  have nz : ∀ᶠ n : ℕ in atTop, c*(n:ℝ)^a ≠ 0 := (eventually_gt_atTop 0).mono fun n hn ↦
    mul_ne_zero hc.ne' (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _).ne'
  have hl := (isEquivalent_iff_tendsto_one nz).mp equiv
  change Tendsto (fun n : ℕ ↦ (extremalNumber n H:ℝ)/(c*(n:ℝ)^a)) atTop (𝓝 1) at hl
  simp_rw [mul_comm c, ← div_div] at hl
  have lim : Tendsto (fun n : ℕ ↦ (extremalNumber n H:ℝ)/(n:ℝ)^a) atTop (𝓝 c) := by
    simpa only [div_mul_cancel₀ _ hc.ne',one_mul] using hl.mul_const c
  obtain ⟨n,hn,hi⟩ := hi
  rcases lt_trichotomy a expn with ha|rfl|ha
  · have hz := raise_power (f := fun n ↦ (extremalNumber n H:ℝ)) ha hn (lim.comp hn)
    have eq := tendsto_nhds_unique hi hz
    exact False.elim ((show 0 < bkCoeff k by unfold bkCoeff; positivity).ne' eq)
  · exact (tendsto_nhds_unique (lim.comp hn) hi) ▸ lim
  · have hz := raise_power (f := fun n ↦ (extremalNumber n H:ℝ)) ha hn hi
    exact (hc.ne' (tendsto_nhds_unique (lim.comp hn) hz)).elim

private theorem bad_hosts {q k : ℕ} {H : SimpleGraph (Fin q)} (hk : 0<k) (he : 2 ≤ H.edgeFinset.card)
    (test : TestsSplit H k) (tr : Transfer H k) (lim : Tendsto (valAt H) atTop (𝓝 (bkCoeff k))) : False := by
  let ε (i : ℕ) : ℝ := 1/((i:ℝ)+1)
  have ep (i) : 0 < ε i := by dsimp [ε]; positivity
  have ez : Tendsto ε atTop (𝓝 0) := (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1:ℝ)))).const_div_atTop 1
  let b (j : ℕ) := 2*k*4^j
  have top : Tendsto b atTop atTop := tendsto_atTop_mono (fun j ↦ Nat.le_mul_of_pos_left _ (by omega : 0<2*k))
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (4:ℕ)))
  have pick (i : ℕ) : ∃ j ≥ i, ∃ K : SimpleGraph (Fin (b j)), H.Free K ∧ (bookCount k).Free K ∧
      score K ≤ valAt H (b j) ∧ valAt H (b j) ≤ score K + ε i := by
    obtain ⟨j,hj,ht⟩ := ((eventually_ge_atTop i).and (top.eventually (tr (ε i) (ep i)))).exists
    obtain ⟨G,hG,eq⟩ := realizes he (b j)
    obtain ⟨K,hK,bf,loss⟩ := ht G hG
    refine ⟨j,hj,K,(fun h ↦ hG (h.trans (IsContained.of_le hK))),bf,?_,?_⟩
    · rw [← eq]; exact score_mono hK
    · rwa [← eq]
  choose j hj K hf bf hle hge using pick
  have jt := tendsto_atTop_mono hj tendsto_id
  have hl := lim.comp (top.comp jt)
  have low := hl.sub ez
  rw [sub_zero] at low
  apply no_bad_limit hk test j jt K hf bf
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' low hl
    (.of_forall fun i ↦ sub_le_iff_le_add.mpr (hge i)) (.of_forall hle)

/-- The universal single-forbidden-graph assertion fails. -/
theorem result : ¬ (∀ (q : ℕ) (G : SimpleGraph (Fin q)), G.IsBipartite → 2 ≤ G.edgeFinset.card →
      ∃ α c : ℝ, α ∈ Set.Ico 1 2 ∧ 0 < c ∧
        Asymptotics.IsEquivalent atTop
          (fun n : ℕ => (extremalNumber n G : ℝ))
          (fun n : ℕ => c * (n : ℝ) ^ α)) := by
  intro h
  obtain ⟨q,H,hB,he,test,tr⟩ := encoded
  obtain ⟨α,c,_,hc,e⟩ := h q H hB he
  have hk : 0 < Pack.kk := Nat.zero_lt_succ _
  exact bad_hosts hk he test tr (forced_limit hk hc e (high_limit hk he test tr))

end
end D713
