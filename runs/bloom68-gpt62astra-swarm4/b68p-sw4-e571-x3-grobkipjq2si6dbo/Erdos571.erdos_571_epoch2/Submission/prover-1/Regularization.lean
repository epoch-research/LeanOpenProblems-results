import FormalConjecturesUtil

/-! # Almost-regular induced subgraphs at any superlinear power scale -/

namespace Erdos571.Regularization

open Finset SimpleGraph

/-- A subset of prescribed size capturing at least its fair share of a sum. -/
theorem exists_weighted_subset {V : Type*} (s : Finset V) (w : V → ℝ) {k : ℕ} (hk : k ≤ #s) :
    ∃ b ⊆ s, #b = k ∧ (k:ℝ) * (∑ x ∈ s, w x) ≤ (#s : ℝ) * (∑ x ∈ b, w x) := by
  classical
  obtain ⟨b,hb,hbest⟩ := (s.powersetCard k).exists_max_image (fun c => ∑ x ∈ c, w x)
    (powersetCard_nonempty.mpr hk)
  obtain ⟨hb,hk'⟩ := mem_powersetCard.mp hb
  refine ⟨b,hb,hk',?_⟩
  have hxy {x y : V} (hx : x ∈ b) (hy : y ∈ s \ b) : w y ≤ w x := by
    have hsyz := mem_sdiff.mp hy
    have hyer : y ∉ b.erase x := fun h => hsyz.2 (mem_of_mem_erase h)
    have hswap : insert y (b.erase x) ∈ powersetCard k s := by
      refine mem_powersetCard.mpr ⟨insert_subset hsyz.1 ((erase_subset ..).trans hb), ?_⟩
      rw [card_insert_of_notMem hyer, card_erase_of_mem hx]
      have := card_pos.mpr ⟨x, hx⟩
      omega
    have h := hbest _ hswap
    rw [sum_insert hyer] at h
    linarith [sum_erase_add b w hx]
  have hspl := sum_sdiff hb (f:=w)
  have hcard := card_sdiff_add_card_eq_card hb
  have hcross : ∑ y ∈ s \ b, (k : ℝ) * w y ≤ ∑ _ ∈ s \ b, ∑ x ∈ b, w x := by
    apply sum_le_sum
    intro y hy
    simpa [hk'] using sum_le_sum (s:=b) (f:=fun _ => w y) (g:=w) (fun x hx => hxy hx hy)
  rw [←mul_sum] at hcross
  simp only [sum_const, nsmul_eq_mul] at hcross
  have : (↑(#(s \ b)):ℝ) + k = #s := by rw [hk'] at hcard; exact_mod_cast hcard
  nlinarith [congrArg ((k:ℝ)*·) hspl, congrArg (·*(∑ x ∈ b,w x)) this]

/-- Adjacency indicator and regional edge counts; the latter count both orientations on a square. -/
noncomputable def adjI {V} (G : SimpleGraph V) (u v : V) : ℝ := open Classical in if G.Adj u v then 1 else 0
noncomputable def degOn {V} (G : SimpleGraph V) (s : Finset V) (v : V) : ℝ := ∑ u ∈ s, adjI G v u
noncomputable def edges {V} (G : SimpleGraph V) (s t : Finset V) : ℝ := ∑ v ∈ s, degOn G t v

section
variable {V : Type*} (G : SimpleGraph V)
lemma adjI_comm (u v : V) : adjI G u v = adjI G v u := by classical simp [adjI, adj_comm G u v]
@[simp] lemma adjI_self (u : V) : adjI G u u = 0 := by classical simp [adjI]
lemma adjI_nonneg (u v : V) : 0 ≤ adjI G u v := by classical unfold adjI; split <;> norm_num
lemma degOn_nonneg (s : Finset V) (u : V) : 0 ≤ degOn G s u := sum_nonneg (fun _ _ => adjI_nonneg ..)
lemma edges_nonneg (s t : Finset V) : 0 ≤ edges G s t := sum_nonneg (fun _ _ => degOn_nonneg ..)
lemma edges_comm (s t : Finset V) : edges G s t = edges G t s := by
  classical
  unfold edges degOn
  rw [sum_comm]; exact sum_congr rfl fun v _ => sum_congr rfl fun u _ => adjI_comm G u v
lemma degOn_mono {s t : Finset V} (h : s ⊆ t) (v : V) : degOn G s v ≤ degOn G t v :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => adjI_nonneg ..)
lemma edges_mono {s t s' t' : Finset V} (hs : s ⊆ s') (ht : t ⊆ t') : edges G s t ≤ edges G s' t' :=
  (sum_le_sum (fun v _ => degOn_mono G ht v)).trans (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => degOn_nonneg ..))
lemma edges_sdiff {s t : Finset V} [DecidableEq V] (h : t ⊆ s) (u : Finset V) :
    edges G (s \ t) u + edges G t u = edges G s u := sum_sdiff h

/-- For a sublinear-size exceptional set, capture a proportional share of its incident
edges in a square and use the density maximality of the main set. -/
private theorem thin_part_bound {A U : Finset V} (hu : U ⊆ A) (hA : A.Nonempty)
    {δ K : ℝ} (hδ : 0 < δ) (hK : 0 < K) (hK' : K ^ δ = 4 * (2 : ℝ)^(1+δ))
    (hsmall : (#U : ℝ) ≤ (#A : ℝ) / K)
    (hdense : ∀ B ⊆ A, edges G B B ≤ edges G A A * ((#B : ℝ)/(#A : ℝ)) ^ (1+δ)) :
    edges G U A ≤ edges G A A / 4 := by
  classical
  by_cases hU : U.Nonempty
  · have hp : (0:ℝ) < #U := by exact_mod_cast card_pos.mpr hU
    have hq : (0:ℝ) < #A := by exact_mod_cast card_pos.mpr hA
    let p : ℝ := (#U : ℝ)/(#A : ℝ)
    have hp' : 0 < p := div_pos hp hq
    have hpu : p ≤ K⁻¹ := by dsimp [p]; rw [div_le_iff₀ hq]; simpa [div_eq_mul_inv, mul_comm] using hsmall
    have he := edges_nonneg G A A
    obtain ⟨B,hBA,hB,hheavy⟩ := exists_weighted_subset A (degOn G U) (card_le_card hu)
    change (#U : ℝ) * edges G A U ≤ (#A : ℝ) * edges G B U at hheavy
    rw [edges_comm G A U, edges_comm G B U] at hheavy
    have hheavy' : p * edges G U A ≤ edges G U B := by
      dsimp [p]; rw [div_mul_eq_mul_div, div_le_iff₀ hq, mul_comm _ (#A : ℝ)]; exact hheavy
    have hsz : (↑(#(U ∪ B)) : ℝ)/(#A : ℝ) ≤ 2*p := by
      dsimp [p]; rw [←mul_div_assoc]; gcongr
      exact_mod_cast (by have := card_union_le U B; omega : #(U ∪ B) ≤ 2 * #U)
    have hcomp : edges G U B ≤ edges G (U ∪ B) (U ∪ B) := edges_mono G subset_union_left subset_union_right
    have hsum := hheavy'.trans (hcomp.trans ((hdense _ (union_subset hu hBA)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hsz (by positivity)) he)))
    have hfac : p ^ δ ≤ (4 * (2:ℝ)^(1+δ))⁻¹ := by
      rw [←hK', ←Real.inv_rpow hK.le]; exact Real.rpow_le_rpow hp'.le hpu hδ.le
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hp'.le, Real.rpow_add hp', Real.rpow_one] at hsum
    have hfac' : (2 : ℝ) ^ (1+δ) * p^δ ≤ 1 / 4 := by
      calc
        _ ≤ (2 : ℝ) ^ (1+δ) * (4 * (2:ℝ)^(1+δ))⁻¹ := mul_le_mul_of_nonneg_left hfac (by positivity)
        _ = _ := by field_simp
    apply le_of_mul_le_mul_left (a:=p) _ hp'
    calc p * edges G U A ≤ _ := hsum
         _ = p * (edges G A A * ((2 : ℝ) ^ (1+δ) * p^δ)) := by ring
         _ ≤ _ := by grw [hfac']; ring_nf; exact le_rfl
  · rw [not_nonempty_iff_eq_empty.mp hU]; simp [edges]; exact div_nonneg (edges_nonneg G A A) (by norm_num)

lemma erase_eq {s : Finset V} [DecidableEq V] {v} (h : v ∈ s) :
    edges G (s.erase v) (s.erase v) + 2 * degOn G s v = edges G s s := by
  have h₁ := sum_erase_add s (degOn G s) h
  change edges G (s.erase v) s + degOn G s v = edges G s s at h₁
  have h₂ := sum_erase_add s (degOn G (s.erase v)) h
  change edges G (s.erase v) (s.erase v) + degOn G (s.erase v) v = edges G s (s.erase v) at h₂
  have h₃ := sum_erase_add s (adjI G v) h
  simp only [adjI_self, add_zero] at h₃
  change degOn G (s.erase v) v = degOn G s v at h₃
  rw [edges_comm G s (s.erase v)] at h₂
  linarith

end

/-- Quantified version of near-regular extraction. `edges G S S` is the number of directed edges.
The lower degree `d` of the extracted set normalizes by its own cardinality. -/
theorem exists_almostRegular (δ : ℝ) (hδ : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {V : Type*} (G : SimpleGraph V) (S : Finset V), S.Nonempty →
      ∀ C : ℝ, 0 < C → 8 * C * (#S : ℝ)^(1+δ) ≤ edges G S S →
      ∃ W ⊆ S, W.Nonempty ∧ ∃ d : ℝ, C * (#W : ℝ)^δ ≤ d ∧
        ∀ v ∈ W, d ≤ degOn G W v ∧ degOn G W v ≤ K * d := by
  classical
  let κ : ℝ := (4 * (2:ℝ)^(1+δ)) ^ δ⁻¹
  have hk : 0 < κ := by dsimp [κ]; positivity
  have hk' : κ^δ = 4 * (2:ℝ)^(1+δ) := by
    dsimp [κ]; rw [←Real.rpow_mul (by positivity), inv_mul_cancel₀ hδ.ne', Real.rpow_one]
  refine ⟨8*κ, by positivity, ?_⟩
  intro V G S hS C hC hE
  let f (A : Finset V) := edges G A A / (#A:ℝ)^(1+δ)
  obtain ⟨A, hA₁, hA₂⟩ := S.powerset.exists_max_image f ⟨S,mem_powerset.mpr Subset.rfl⟩
  have hAS : A ⊆ S := mem_powerset.mp hA₁
  have hmS : (0:ℝ) < #S := by exact_mod_cast card_pos.mpr hS
  have hpos : 8*C ≤ f A := (le_div_iff₀ (Real.rpow_pos_of_pos hmS (1+δ))).2 hE |>.trans
    (hA₂ S (mem_powerset.mpr (Subset.rfl)))
  have hA : A.Nonempty := by
    by_contra! h
    have hz : A = ∅ := h
    simp [hz,f,edges] at hpos
    linarith
  have hm : (0:ℝ) < #A := by exact_mod_cast card_pos.mpr hA
  let m : ℝ := #A
  let E := edges G A A
  have hmax (B : Finset V) (hB : B ⊆ A) : edges G B B ≤ E * ((#B:ℝ)/m) ^ (1+δ) := by
    by_cases h : B.Nonempty
    · have hb : (0:ℝ) < #B := by exact_mod_cast card_pos.mpr h
      have hbest := hA₂ B (mem_powerset.mpr (hB.trans hAS))
      dsimp [f] at hbest
      rw [div_le_iff₀ (Real.rpow_pos_of_pos hb _)] at hbest
      calc edges G B B ≤ _ := hbest
           _ = _ := by dsimp [E,m]; rw [Real.div_rpow hb.le hm.le]; ring
    · have hz := not_nonempty_iff_eq_empty.mp h
      rw [hz]; simp only [edges, sum_empty]; exact mul_nonneg (edges_nonneg G A A) (Real.rpow_nonneg (by positivity) _)
  have hb : 8*C*m^(1+δ) ≤ E := (le_div_iff₀ (Real.rpow_pos_of_pos hm (1+δ))).mp hpos
  have he : 0 < E := lt_of_lt_of_le (by positivity : 0 < 8*C*m^(1+δ)) hb
  let U := A.filter (fun v => κ * E / m < degOn G A v)
  have huA : U ⊆ A := filter_subset ..
  have hu : (#U : ℝ) ≤ m / κ := by
    have hbig : (#U:ℝ) * (κ * E / m) ≤ edges G U A := by
      calc
        _ = ∑ _ ∈ U, (κ*E/m) := by simp
        _ ≤ _ := sum_le_sum fun v hv => (mem_filter.mp hv).2.le
    have hit := hbig.trans (edges_mono G huA Subset.rfl)
    change (#U:ℝ) * (κ*E/m) ≤ E at hit
    rw [←mul_div_assoc, div_le_iff₀ hm] at hit
    apply (le_div_iff₀ hk).2
    apply le_of_mul_le_mul_right (a:=E) _ he
    linarith only [show (#U:ℝ)*κ*E ≤ m*E by simpa [mul_assoc, mul_comm m E] using hit]
  have hthin := thin_part_bound G huA hA hδ hk hk' hu hmax
  let B := A \ U
  have hBA : B ⊆ A := sdiff_subset
  have hEB : E / 2 ≤ edges G B B := by
    have h₁ := edges_sdiff G huA A
    have h₂ := edges_sdiff G huA B
    have h₃ := edges_mono G (show U ⊆ U from Subset.rfl) hBA
    rw [edges_comm G A B] at h₂
    change edges G B A + edges G U A = E at h₁
    change edges G B B + edges G U B = edges G B A at h₂
    change edges G U A ≤ E / 4 at hthin
    linarith
  let d : ℝ := E/(8*m)
  have hd : 0 < d := div_pos he (by positivity)
  have hdm : d * m = E/8 := by dsimp [d]; field_simp [show m ≠ 0 from hm.ne']
  let Φ (s : Finset V) := edges G s s - 2 * d * (#s:ℝ)
  obtain ⟨W, hW, hΦ⟩ := B.powerset.exists_max_image Φ ⟨B,mem_powerset.mpr Subset.rfl⟩
  have hWB : W ⊆ B := mem_powerset.mp hW
  have hWA := hWB.trans hBA
  have hmB : (#B:ℝ) ≤ m := by dsimp [m]; exact_mod_cast card_le_card hBA
  have hgood := hΦ B (mem_powerset.mpr Subset.rfl)
  have hW₁ : W.Nonempty := by
    by_contra! h
    have hz : W = ∅ := h
    simp only [Φ, hz, edges, sum_empty, card_empty, Nat.cast_zero, mul_zero, sub_zero] at hgood
    change edges G B B - 2 * d * (#B:ℝ) ≤ 0 at hgood
    nlinarith [mul_le_mul_of_nonneg_left hmB hd.le]
  refine ⟨W, hWA.trans hAS, hW₁, d, ?_, ?_⟩
  · have hmW : (#W:ℝ) ≤ m := by dsimp [m]; exact_mod_cast card_le_card hWA
    calc C * (#W:ℝ)^δ ≤ C * m^δ := by gcongr
         _ ≤ d := by
           apply (le_div_iff₀ (by positivity : (0:ℝ) < 8*m)).2
           rw [Real.rpow_add hm, Real.rpow_one] at hb
           linarith only [show C*m^δ*(8*m) ≤ E by linarith only [hb]]
  · intro v hv
    constructor
    · have hbest := hΦ (W.erase v) (mem_powerset.mpr ((erase_subset ..).trans hWB))
      dsimp only [Φ] at hbest
      have her : (↑(#(W.erase v)):ℝ) + 1 = #W := by exact_mod_cast card_erase_add_one hv
      nlinarith [erase_eq G hv]
    · have hn : v ∉ U := (mem_sdiff.mp (hWB hv)).2
      have hl : degOn G A v ≤ κ * E / m := by
        by_contra! h
        exact hn (mem_filter.mpr ⟨hWA hv, h⟩)
      exact (degOn_mono G hWA v).trans (hl.trans_eq (by dsimp [d]; ring))

/-- Count directed edges in a full finite simple graph. -/
lemma edges_univ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    edges G univ univ = 2 * (#G.edgeFinset : ℝ) := by
  classical
  have h (v : V) : degOn G univ v = G.degree v := by
    simp only [degOn, adjI, ←card_neighborFinset_eq_degree, neighborFinset_eq_filter]
    convert! sum_boole (R:=ℝ) (G.Adj v) univ
  simpa [edges,h] using congrArg ((↑) : ℕ → ℝ) G.sum_degrees_eq_twice_card_edges

lemma degree_induced {V : Type*} [Fintype V] (G : SimpleGraph V) (s : Finset V)
    [DecidableRel (G.induce (s : Set V)).Adj] (v : s) :
    ((G.induce (s : Set V)).degree v : ℝ) = degOn G s v := by
  classical
  have h₀ : ∑ u : (s : Set V), adjI G v u = (G.induce (s : Set V)).degree v := by
    simp only [adjI, ←card_neighborFinset_eq_degree, neighborFinset_eq_filter]
    convert! sum_boole (R:=ℝ) (fun u : (s : Set V) => G.Adj v u) univ
  rw [←h₀]
  exact (sum_subtype s (fun _ => Iff.rfl) (adjI G v)).symm

open Filter in
/-- To prove an upper bound at the exponent `1+δ`, it suffices to prove embedding in
near-regular hosts at that same exponent. -/
theorem extremal_isBigO_of_almostRegular {δ : ℝ} (hδ : 0 < δ) {Z : Type*} (H : SimpleGraph Z)
    (bound : ∀ K : ℝ, 0 < K → ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj],
      ∀ d : ℝ, C * (Fintype.card V : ℝ)^δ ≤ d →
      (∀ v : V, d ≤ G.degree v ∧ (G.degree v : ℝ) ≤ K * d) → H ⊑ G) :
    Asymptotics.IsBigO atTop (fun n : ℕ => (extremalNumber n H : ℝ))
      (fun n : ℕ => (n:ℝ)^(1+δ)) := by
  classical
  obtain ⟨K,hK,h⟩ := exists_almostRegular.{0} δ hδ
  obtain ⟨C,hC,hbound⟩ := bound K hK
  apply Asymptotics.isBigO_iff.mpr
  refine ⟨4*C, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)]
  conv_lhs => rw [←Fintype.card_fin n]
  apply (extremalNumber_le_iff_of_nonneg _ (by positivity)).2
  intro G _ hfree
  by_contra! hh
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  obtain ⟨W,_,hW,d,hd,hv⟩ := h G univ univ_nonempty C hC (by
    rw [edges_univ, card_univ, Fintype.card_fin]; linarith)
  have : Nonempty (↑(W : Set (Fin n))) := hW.coe_sort
  apply hfree
  refine (hbound (G.induce (W : Set (Fin n))) d (by simpa using hd) ?_).trans ⟨Copy.induce G W⟩
  intro v
  simpa only [degree_induced] using hv v v.prop

end Erdos571.Regularization
