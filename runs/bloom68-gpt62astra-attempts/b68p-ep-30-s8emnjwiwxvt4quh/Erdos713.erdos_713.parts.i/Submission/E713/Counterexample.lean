import Submission.E713.ClusterClean
import Submission.E713.Concentrated
import Submission.E713.Transport
import Submission.E713.LinkAssembly
import Submission.E713.LawWindow
import Submission.E713.Offscale

/-!
# Failure of a single-graph power asymptotic

On each successive degree window, a graph avoiding `H` must give the clean
alternative: the other alternative produces a copy of `H`, either by focusing
repeated certifications, or by transporting and joining two loaded relations.
At the orders `(3*2^k)^2`, diagonalizing the clean alternatives contradicts the
order restriction on near-extremal prism-free hosts.
-/
namespace E713
open SimpleGraph Finset Filter
open scoped Classical Topology
namespace Pack
variable {V : Type} [Fintype V] {G : SimpleGraph V} {R K L : ℕ}

private theorem relaxWindow (w : Window G R K) (h : K ≤ L) : Window G R L :=
  ⟨w.card_le, fun x => (w.max_deg x).trans (Nat.mul_le_mul_right _ h),
    fun x hx => (w.min_active x hx).trans (Nat.mul_le_mul_right _ h)⟩

private theorem relaxBottom {E : Bottom G} (e : E.Loaded G R K) (h : K ≤ L) : E.Loaded G R L :=
  ⟨e.many.trans (Nat.mul_le_mul_right _ h), fun z => (e.global z).trans (Nat.mul_le_mul_right _ h),
    fun d z hz => (e.row d z hz).trans (Nat.mul_le_mul_right _ h),
    fun d z hz => (e.col d z hz).trans (Nat.mul_le_mul_right _ h)⟩

private theorem relaxTop {E : Bottom G} {T : TopSupply G} (t : T.Loaded G E R K) (h : K ≤ L) :
    T.Loaded G E R L :=
  ⟨t.joined.trans (Nat.mul_le_mul_right _ h),
    fun d z hz => (t.row d z hz).trans (Nat.mul_le_mul_right _ h),
    fun d z hz => (t.col d z hz).trans (Nat.mul_le_mul_right _ h)⟩

private theorem cleanFree (K J : ℕ) : ∃ R₀ : ℕ, ∀ R ≥ R₀,
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V), Window G R K → H.Free G →
      ∃ (B : SimpleGraph V) (A : Finset V), B ≤ G ∧ Fan.FreeOn B A 9 ∧
        J * (G.edgeFinset.card - B.edgeFinset.card) ≤ R^3 ∧ J * Fan.outsideWedges B A ≤ R^4 := by
  obtain ⟨C,r₁,one⟩ := cluster_clean K J
  obtain ⟨L,r₂,two⟩ := concentrated K C
  obtain ⟨M,r₃,three⟩ := transport (max K L)
  obtain ⟨r₄,four⟩ := linkAssembly (max (max K L) M)
  refine ⟨r₁+r₂+r₃+r₄,?_⟩
  intro R hR V _ G win free
  rcases one R (by omega) V G win with done | ⟨cl,hcl⟩
  · exact done
  rcases two R (by omega) V G win cl hcl with bad | ⟨E,hE⟩
  · exact (free bad).elim
  have w' := relaxWindow win (le_max_left K L)
  have e' := relaxBottom hE (le_max_right K L)
  obtain ⟨T,hT⟩ := three R (by omega) V G w' free E e'
  exact (free (four R (by omega) V G (relaxWindow w' (le_max_left _ M)) E T
    (relaxBottom e' (le_max_left _ M)) (relaxTop hT (le_max_right _ _)))).elim

end Pack

private abbrev radius (k : ℕ) := 3 * 2 ^ k
private abbrev Carrier (k : ℕ) := Fin ((radius k)^2)

private theorem rate_sqOrder {r : ℕ} (G : SimpleGraph (Fin (r^2))) :
    rate G = 2*(G.edgeFinset.card : ℝ)/(r:ℝ)^3 := by
  rw [rate, Fintype.card_fin, Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg r), pow_succ (r:ℝ) 2]

private theorem clean_offorder {J k : ℕ} (hJ : J > 0)
    {G B : SimpleGraph (Carrier k)} (A : Finset (Carrier k)) (hBG : B ≤ G)
    (loss : J * (G.edgeFinset.card - B.edgeFinset.card) ≤ radius k ^ 3)
    (out : J * Fan.outsideWedges B A ≤ radius k ^ 4) :
    rate G - 2 / (J:ℝ) ≤ rate B ∧ rate B ≤ rate G ∧
    (Fan.outsideWedges B A : ℝ) / (Fan.order (Carrier k))^2 ≤ 1 / J := by
  let r := radius k
  have rpos : (0:ℝ) < r := by dsimp [r,radius]; positivity
  have pos : (0:ℝ) < J := by exact_mod_cast hJ
  have r3 : (0:ℝ) < (r:ℝ)^3 := by positivity
  have r4 : (0:ℝ) < (r:ℝ)^4 := by positivity
  have le := card_le_card (edgeFinset_mono hBG)
  have diff : (J:ℝ) * ((G.edgeFinset.card:ℝ) - B.edgeFinset.card) ≤ (r:ℝ)^3 := by
    rw [← Nat.cast_sub le]
    exact_mod_cast loss
  have hout : (J:ℝ) * (Fan.outsideWedges B A:ℝ) ≤ (r:ℝ)^4 := by exact_mod_cast out
  rw [rate_sqOrder,rate_sqOrder]
  change 2*_/(r:ℝ)^3-_ ≤ _ ∧ _ ≤ _ ∧ _
  refine ⟨?_, div_le_div_of_nonneg_right (by exact_mod_cast Nat.mul_le_mul_left 2 le) r3.le,?_⟩
  · apply (le_div_iff₀ r3).mpr
    rw [sub_mul,div_mul_cancel₀ _ r3.ne',div_mul_eq_mul_div]
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ pos]
    nlinarith only [diff]
  · simp only [Fan.order,Fintype.card_fin,Nat.cast_pow, ← pow_mul]
    change _ / (r:ℝ)^4 ≤ 1 / J
    apply (div_le_div_iff₀ r4 pos).mpr
    linarith only [hout, mul_comm (J:ℝ) (Fan.outsideWedges B A:ℝ)]

/-- For each tolerance choose a large enough order to run the finite packing
argument in the window supplied by the putative power law. -/
private theorem chooseClean
    (law : ∃ α c : ℝ, α ∈ Set.Ico 1 2 ∧ 0 < c ∧
      Asymptotics.IsEquivalent atTop (fun n : ℕ => (extremalNumber n H : ℝ))
        (fun n => c * (n : ℝ)^α)) (i : ℕ) :
    ∃ k : ℕ, ∃ (B : SimpleGraph (Carrier k)) (A : Finset (Carrier k)),
      i ≤ k ∧ H.Free B ∧ Fan.FreeOn B A 9 ∧
      Real.sqrt 5 - 3 / ((i:ℝ) + 1) ≤ rate B ∧ rate B ≤ Real.sqrt 5 ∧
      (Fan.outsideWedges B A : ℝ) / (Fan.order (Carrier k))^2 ≤ 1 / ((i:ℝ)+1) := by
  have hε : 0 < 1 / ((i:ℝ)+1) := by positivity
  obtain ⟨K,hK⟩ := law_window law _ hε
  obtain ⟨r,clean⟩ := Pack.cleanFree K (i+1)
  have rt : Tendsto radius atTop atTop :=
    tendsto_atTop_mono (fun k => by dsimp [radius]; omega)
      (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 2))
  obtain ⟨k, hk, hr, hG⟩ := ((eventually_ge_atTop i).and ((rt.eventually_ge_atTop r).and hK)).exists
  obtain ⟨G,hf,win,lo,hi⟩ := hG
  obtain ⟨B,A,sub,free,loss,out⟩ := clean (radius k) hr _ G win hf
  obtain ⟨h₁,h₂,h₃⟩ := clean_offorder (J := i+1) (k := k) (by omega) A sub loss out
  push_cast at h₁ h₃
  exact ⟨k,B,A,hk,(fun f => hf (f.trans (.of_le sub))),free,by simp only [div_eq_mul_inv] at lo h₁ ⊢; linarith only [lo,h₁],h₂.trans hi,h₃⟩

/-- The concrete bipartite graph `H` does not satisfy the asserted asymptotic. -/
theorem no_power_H : ¬ ∃ α c : ℝ, α ∈ Set.Ico 1 2 ∧ 0 < c ∧
      Asymptotics.IsEquivalent atTop (fun n : ℕ => (extremalNumber n H : ℝ))
        (fun n => c * (n : ℝ)^α) := by
  intro law
  choose k G A hk hf free lo hi out using chooseClean law
  have top : Tendsto k atTop atTop := tendsto_atTop_mono hk tendsto_id
  have hn : Tendsto (fun i => Fintype.card (Carrier (k i))) atTop atTop := by
    simp only [Fintype.card_fin]
    have rt : Tendsto radius atTop atTop :=
      tendsto_atTop_mono (fun j => by dsimp [radius]; omega)
        (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 2))
    exact (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp (rt.comp top)
  have ti : Tendsto (fun i : ℕ => (i:ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun _ => by simp) tendsto_natCast_atTop_atTop
  have ho : Tendsto (fun i => (Fan.outsideWedges (G i) (A i):ℝ)/(Fan.order (Carrier (k i)))^2)
      atTop (𝓝 0) :=
    squeeze_zero (fun i => by positivity) out (ti.const_div_atTop 1)
  have hr : Tendsto (fun i => rate (G i)) atTop (𝓝 (Real.sqrt 5)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le _ tendsto_const_nhds lo hi
    simpa using (tendsto_const_nhds (x := Real.sqrt 5)).sub (ti.const_div_atTop 3)
  obtain ⟨sub,fan,high⟩ := Fan.marked_reduction G A hn free ho hr
  exact offscale k top (fun i => Fan.markedGraph (G i) (A i))
    (fun i f => hf i (f.trans (.of_le (sub i)))) fan high

end E713
